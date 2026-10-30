#!/usr/bin/env python3
"""Technical-debt dashboard generator for CFT_clean.

Scans the CFT tree for set_option occurrences, deliberate `sorry`s, and
defeq-bridging `erw` tactic sites, computes the import-dependency structure
(levels, blast radius, upstream debt), classifies each occurrence against the
pre-bump baseline, merges the curated annotations in dashboard/annotations.json,
and emits a self-contained interactive dashboard at dashboard/index.html.
Playbook, ledger, and campaign log: TechDebt.md.

Usage:
    python3 dashboard/generate.py            # regenerate index.html
    python3 dashboard/generate.py --json     # dump the scan data as JSON to stdout

Re-run after any cleanup lands; occurrences that disappear are reported as
resolved, new un-annotated ones as needing triage.
"""

from __future__ import annotations

import json
import re
import subprocess
from urllib.parse import quote
import sys
from datetime import date
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
CFT = REPO / "CFT"
BASELINE = "bc6ec4e"  # pre-bump merge (cleanup/foundations-linter-warnings)
ANNOTATIONS = Path(__file__).resolve().parent / "annotations.json"
ROADMAP = Path(__file__).resolve().parent / "roadmap.json"
OUTPUT = Path(__file__).resolve().parent / "index.html"
# The cft -> CFT_clean port (PORT_STANDARD.md rules 2-4): the definition ledger, the inherited-seam
# baseline and the per-slab totals. Read by port_seams(); nothing about them is stored here.
DEFINITIONS_DIR = Path(__file__).resolve().parent / "definitions"
DEFINITIONS_LEGACY = Path(__file__).resolve().parent / "definitions.json"
SEAM_BASELINE = Path(__file__).resolve().parent / "seam-baseline.json"
SLABS_DIR = Path(__file__).resolve().parent / "slabs"

# `set_option X V`, `set_option X V in`, `set_option X V in <tactic on the same line>`, each with
# an optional trailing `-- comment`.  The one-line tactic form (`set_option … in rw [...]`) was
# missed until a cross-check against `aftk tech-debt` (which reads elaborator info trees) found 2.
SET_OPTION_RE = re.compile(
    r"^(\s*)set_option\s+([\w.]+)\s+(\S+?)\s*(?:(in)\b.*|(?:--.*)?)$")
# Imports may carry module-system visibility modifiers after the module migration
# (`public import`, `private import`, `public meta import`); match them all, and a
# plain `import` for any pre-migration file.
IMPORT_RE = re.compile(r"^(?:public\s+|private\s+|meta\s+)*import\s+(CFT\.[\w.]+)")
DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?"
    r"(?:private\s+|protected\s+|scoped\s+|local\s+|noncomputable\s+|unsafe\s+|partial\s+)*"
    r"(def|theorem|lemma|instance|abbrev|structure|class|inductive|opaque|example)\b\s*"
    r"([^\s:({\[⦃]+)?"
)
# Linter suppressions are debt too, but they do not create the defeq pathology
# that forces bottom-up fixing, so they are excluded from dependency levels.
CORE_OPTIONS_PREFIXES = (
    "backward.",
    "maxHeartbeats",
    "synthInstance.maxHeartbeats",
    "maxRecDepth",
    "maxSynthPendingDepth",
)


def module_of(path: Path, rel_to: Path | None = None) -> str:
    return str(path.relative_to(rel_to or REPO)).removesuffix(".lean").replace("/", ".")


def is_core(option: str) -> bool:
    return option.startswith(CORE_OPTIONS_PREFIXES)


def severity_of(option: str, value: str, scope: str) -> str:
    if option == "backward.isDefEq.respectTransparency":
        if value == "true":
            return "high"  # shadows a file-level `false` — the end-of-bump trap
        return "high" if scope == "file" else "medium"
    if option == "backward.defeqAttrib.useBackward":
        return "medium"
    if option == "maxHeartbeats":
        try:
            return "medium" if int(value) >= 800000 else "low"
        except ValueError:
            return "medium"
    if option == "synthInstance.maxHeartbeats":
        return "medium"
    if option.startswith("linter."):
        return "low"
    return "low"  # maxRecDepth, maxSynthPendingDepth, pp.*, ...


OPEN = {"[": "]", "(": ")", "{": "}", "⟨": "⟩"}
CLOSE = {v: k for k, v in OPEN.items()}


def _mask_opaque(line: str) -> str:
    """Blank out string literals and inline `/- ... -/` comments, keeping length, so that
    `--` inside a string cannot truncate the line and brackets inside either cannot
    unbalance a parse. Length-preserving: column arithmetic stays valid."""
    line = re.sub(r'"(?:[^"\\]|\\.)*"', lambda m: " " * len(m.group()), line)
    prev = None
    while prev != line:
        prev = line
        line = re.sub(r"/-.*?-/", lambda m: " " * len(m.group()), line)
    return line


def parse_erw_call(lines: list[str], row: int, col: int) -> dict | None:
    """Parse the bracket list of an `erw` whose keyword ends at (row, col).

    Returns {"lemmas": [...], "at": str|None, "end_row": r, "end_col": c} with positions in
    0-based effective-line coordinates (the effective line is the raw line with its trailing
    `--` comment stripped - a prefix of the raw line, so splicing with raw[end_col:] is safe).
    None when no `[` follows; the caller falls back to a single site. Nesting of []/()/{}/
    angle brackets is respected, so `erw [foo (a := g [x, y])]` is one lemma; only a
    top-level comma separates lemmas."""
    def eff(r: str) -> str:
        return _mask_opaque(r).split("--")[0]
    line = eff(lines[row])
    i = col
    while True:  # skip blanks; the bracket may open on the next line
        while i < len(line) and line[i] in " \t":
            i += 1
        if i < len(line):
            break
        row += 1
        if row >= len(lines):
            return None
        line = eff(lines[row])
        i = 0
    if line[i] != "[":
        return None
    depth = 0
    lemmas, buf = [], []
    r, i0 = row, i
    while r < len(lines):
        line = eff(lines[r])
        i = i0
        while i < len(line):
            ch = line[i]
            if ch in OPEN:
                depth += 1
                if not (depth == 1 and ch == "["):
                    buf.append(ch)
            elif ch in CLOSE:
                depth -= 1
                if depth == 0 and ch == "]":
                    lemmas.append("".join(buf))
                    rest = line[i + 1:]
                    m = re.match(r"(\s*at\s+[^;<]*?)\s*(?:(?:;|<;>).*)?$", rest)
                    at = m.group(1).strip() if m else None
                    end_col = i + 1 + (len(m.group(1)) if m else 0)
                    if at is None and not rest.strip():
                        # an `at` clause on a continuation line would be silently
                        # re-associated by a split — refuse to parse such a call
                        for nxt in lines[r + 1:]:
                            e2 = eff(nxt)
                            if not e2.strip():
                                continue
                            if re.match(r"\s*at\b", e2):
                                return None
                            break
                    clean = [re.sub(r"\s+", " ", x).strip() for x in lemmas]
                    return {"lemmas": [x for x in clean if x], "at": at,
                            "end_row": r, "end_col": end_col}
                buf.append(ch)
            elif ch == "," and depth == 1:
                lemmas.append("".join(buf))
                buf = []
            else:
                buf.append(ch)
            i += 1
        buf.append(" ")
        r += 1
        i0 = 0
    return None


def find_covered_decl(lines: list[str], idx: int) -> str | None:
    """For a `set_option ... in` at lines[idx], find the declaration it covers."""
    i = idx + 1
    in_docstring = False
    while i < len(lines):
        line = lines[i]
        s = line.strip()
        if in_docstring:
            if "-/" in s:
                in_docstring = False
            i += 1
            continue
        if s.startswith("/--") or s.startswith("/-!"):
            if "-/" not in s:
                in_docstring = True
            i += 1
            continue
        if (
            not s
            or s.startswith("--")
            or s.startswith("set_option")
            or s.startswith("omit")
            or s.startswith("open")
            or s.startswith("attribute")
            or s.startswith("@[")
        ):
            i += 1
            continue
        m = DECL_RE.match(line)
        if m:
            name = m.group(2)
            kind = m.group(1)
            return name if name else f"<anonymous {kind}>"
        return s.split()[0] if s else None
    return None


def scan_files(root: Path | None = None) -> tuple[dict, list[dict], list[dict], list[dict], list[dict]]:
    """Return (imports per module, set_option occurrences, sorries, erw rewrites, change sites).

    `root` defaults to the working tree; pass an extracted commit tree to scan
    history (see `milestone_counts`)."""
    base = root or CFT
    rel_to = base.parent if root else REPO
    imports: dict[str, list[str]] = {}
    occurrences: list[dict] = []
    sorries: list[dict] = []
    erws: list[dict] = []
    changes: list[dict] = []
    for path in sorted(base.rglob("*.lean")):
        mod = module_of(path, rel_to)
        lines = path.read_text(encoding="utf-8").splitlines()
        imports[mod] = []
        in_block_comment = 0
        for i, line in enumerate(lines):
            # Block-comment tracking so commented-out code is not scanned; a line
            # that opens OR closes a block comment is itself skipped. `/-` only
            # counts as an opener at a token boundary — docstring prose like
            # "degrees -2/-1" contains the substring `/-` but is not a comment
            # opener (this repo's docstrings do this, and Lean tolerates it).
            was_in_block = in_block_comment > 0
            for m in re.finditer(r"/-|-/", line):
                if m.group() == "/-":
                    if m.start() == 0 or line[m.start() - 1] in " \t([{":
                        in_block_comment += 1
                elif in_block_comment > 0:
                    in_block_comment -= 1
            m = IMPORT_RE.match(line)
            if m:
                imports[mod].append(m.group(1))
                continue
            if was_in_block or in_block_comment > 0:
                continue
            m = SET_OPTION_RE.match(line)
            if m and m.group(4):
                one_line_tail = True  # `set_option … in <tactic>`: scan the tail too
            elif m:
                one_line_tail = False
            if m:
                indent, option, value, scoped = m.groups()
                scope = "scoped" if scoped else "file"
                decl = find_covered_decl(lines, i) if scoped else None
                lo, hi = max(0, i - 2), min(len(lines), i + 4)
                occurrences.append({
                    "module": mod,
                    "path": str(path.relative_to(rel_to)),
                    "line": i + 1,
                    "option": option,
                    "value": value,
                    "scope": scope,
                    "decl": decl,
                    "indent": len(indent),
                    "core": is_core(option),
                    "severity": severity_of(option, value, scope),
                    "context": "\n".join(lines[lo:hi]),
                })
                if not one_line_tail:
                    continue
            code = _mask_opaque(line).split("--")[0]
            hit_sorry = re.search(r"\bsorry\b", code)
            erw_hits = list(re.finditer(r"(?<![\w_'])erw\b", code))
            change_hits = list(re.finditer(r"(?<![\w_.'])change\b", code))
            if hit_sorry or erw_hits or change_hits:
                decl, decl_kind = None, None
                for j in range(i, -1, -1):
                    dm = DECL_RE.match(lines[j])
                    if dm:
                        decl = dm.group(2) or f"<anonymous {dm.group(1)}>"
                        decl_kind = dm.group(1)
                        break
                lo, hi = max(0, i - 2), min(len(lines), i + 3)
                site = {
                    "module": mod,
                    "path": str(path.relative_to(rel_to)),
                    "line": i + 1,
                    "decl": decl,
                    "context": "\n".join(lines[lo:hi]),
                }
                if hit_sorry:
                    # `sorry -- proof: <task-id>` (tracked, filled by that task) / `-- cited: <citation>` / MAJOR GAP
                    cm = re.search(r"--\s*(proof|cited|BUMP|MAJOR GAP)\s*:\s*(.*)$", line)
                    site["sorry_tag"] = cm.group(1) if cm else ""
                    site["sorry_note"] = (cm.group(2).strip() if cm else "")[:120]
                    sorries.append(site)
                # one debt item PER REWRITE, not per tactic call: `erw [l1, l2]` is two
                # defeq bridges (and one of them may demote to plain `rw` - see
                # dashboard/tools/sweep_erw.py, which reuses this parse)
                for hm in erw_hits:
                    call = parse_erw_call(lines, i, hm.end())
                    if call is None or not call["lemmas"]:
                        erws.append({**site, "stmt": code.strip(), "lemma": None, "k": 1,
                                     "n": 1, "col": hm.start(), "at_clause": None,
                                     "end_line": i + 1, "end_col": len(code),
                                     "decl_kind": decl_kind})
                        continue
                    n = len(call["lemmas"])
                    for k, lem in enumerate(call["lemmas"], 1):
                        erws.append({**site, "stmt": lem if n > 1 else f"erw [{lem}]",
                                     "lemma": lem, "k": k, "n": n, "col": hm.start(),
                                     "at_clause": call["at"],
                                     "end_line": call["end_row"] + 1,
                                     "end_col": call["end_col"],
                                     "decl_kind": decl_kind})
                # `change` restates the goal up to defeq — soft debt (recommended fix,
                # not strict): it works, but hides the same spelling mismatch erw does
                for cm in change_hits:
                    changes.append({**site, "stmt": code.strip()[:160], "col": cm.start(),
                                    "decl_kind": decl_kind})
    return imports, occurrences, sorries, erws, changes


def added_lines_since_baseline() -> dict[str, set[int]]:
    """(path -> set of line numbers in HEAD) added since the baseline commit."""
    out = subprocess.run(
        ["git", "diff", BASELINE, "HEAD", "-U0", "--", "CFT"],
        cwd=REPO, capture_output=True, text=True, check=True,
    ).stdout
    added: dict[str, set[int]] = {}
    current = None
    for line in out.splitlines():
        if line.startswith("+++ b/"):
            current = line[6:]
            added.setdefault(current, set())
        elif line.startswith("@@") and current:
            m = re.search(r"\+(\d+)(?:,(\d+))?", line)
            if m:
                start = int(m.group(1))
                count = int(m.group(2)) if m.group(2) is not None else 1
                added[current].update(range(start, start + count))
    return added


def transitive_closure(imports: dict[str, list[str]]) -> dict[str, set[str]]:
    """Full transitive import closure per module, computed in topological order
    (NOT cycle-guarded memoisation, which silently truncates on this graph)."""
    indeg = {m: 0 for m in imports}
    rev: dict[str, list[str]] = {m: [] for m in imports}
    for m, deps in imports.items():
        for d in deps:
            if d in indeg:
                indeg[m] += 1
                rev[d].append(m)
    queue = [m for m, d in indeg.items() if d == 0]
    order = []
    while queue:
        m = queue.pop()
        order.append(m)
        for n in rev[m]:
            indeg[n] -= 1
            if indeg[n] == 0:
                queue.append(n)
    if len(order) != len(imports):
        raise RuntimeError("import graph has a cycle or unresolved module")
    closure: dict[str, set[str]] = {}
    for m in order:
        c: set[str] = set()
        for d in imports[m]:
            if d in closure:
                c.add(d)
                c |= closure[d]
        closure[m] = c
    return closure


def compute_graph(imports: dict[str, list[str]], debt_files: set[str]) -> dict[str, dict]:
    closure = transitive_closure(imports)
    blast = {m: 0 for m in imports}
    for m, deps in closure.items():
        for d in deps:
            if d in blast:
                blast[d] += 1
    # dependency level among debt-carrying files: 0 = imports no debt file
    level: dict[str, int] = {}
    for m in sorted(debt_files, key=lambda x: len(closure.get(x, set()))):
        upstream = [d for d in closure.get(m, set()) if d in debt_files]
        level[m] = 0 if not upstream else 1 + max(level[d] for d in upstream)
    graph = {}
    for m in imports:
        # NB: the source is a set, so ties MUST be broken by name — otherwise the
        # order follows string hashing and the generator emits a different file on
        # every run, producing spurious git diffs.
        upstream_debt = sorted(
            (d for d in closure.get(m, set()) if d in debt_files and d != m),
            key=lambda d: (level.get(d, 0), -blast.get(d, 0), d),
        )
        graph[m] = {
            "blast": blast.get(m, 0),
            "level": level.get(m),
            "direct_imports": [d for d in imports[m] if d in imports],
            "upstream_debt": upstream_debt,
        }
    return graph


def occurrence_key(o: dict, seen: dict) -> str:
    base = f"{o['module']}::{o['option']}={o['value']}::{o['decl'] or 'file'}"
    n = seen.get(base, 0)
    seen[base] = n + 1
    return base if n == 0 else f"{base}::{n}"


def _comment_mask(text: str) -> list[bool]:
    """True where a character sits inside a comment. `/-` opens a block only at a
    token boundary — docstring prose like "degrees -2/-1" is not an opener."""
    mask = [False] * len(text)
    depth = 0
    i = 0
    n = len(text)
    while i < n:
        two = text[i:i + 2]
        if two == "/-" and (i == 0 or text[i - 1] in " \t\n([{"):
            depth += 1
            mask[i] = mask[i + 1] = True
            i += 2
        elif two == "-/" and depth > 0:
            depth -= 1
            mask[i] = mask[i + 1] = True
            i += 2
        elif depth > 0:
            mask[i] = True
            i += 1
        elif two == "--":
            j = text.find("\n", i)
            j = n if j < 0 else j
            for k in range(i, j):
                mask[k] = True
            i = j
        else:
            i += 1
    return mask


def count_alias_users(aliases: list[dict]) -> dict[str, dict]:
    """Count CODE occurrences of each alias name, comments excluded.

    Counts are never stored in roadmap.json — they are recomputed on every run, so
    the queue cannot go stale about numbers. The match pattern excludes a preceding
    dot (field access) and any surrounding word characters; that is what made the
    `cochainComplex` census honest (its apparent users were all `.cochainComplex`,
    an unrelated Mathlib field).
    """
    pats = {a["name"]: re.compile(rf"(?<![.\w]){re.escape(a['name'])}(?![\w])")
            for a in aliases}
    home = {a["name"]: a["module"] for a in aliases}
    out = {n: {"home": 0, "elsewhere": 0, "files": set()} for n in pats}
    for path in sorted(CFT.rglob("*.lean")):
        rel = str(path.relative_to(REPO))
        text = path.read_text(encoding="utf-8")
        mask = _comment_mask(text)
        for name, pat in pats.items():
            hits = sum(1 for m in pat.finditer(text) if not mask[m.start()])
            if not hits:
                continue
            if rel == home[name]:
                out[name]["home"] += hits
            else:
                out[name]["elsewhere"] += hits
                out[name]["files"].add(rel)
    for name in out:
        out[name]["files"] = len(out[name]["files"])
    return out


def milestone_counts(milestones: list[dict]) -> list[dict]:
    """Count debt at each milestone commit, by running THIS scanner over that
    commit's tree.  Nothing is stored: the numbers are recomputed every run, so
    they cannot drift (principle 10) and always use the current scanner's rules.
    Only the labels — which commits are worth marking — are curated."""
    import shutil
    import tempfile
    out = []
    for m in milestones:
        row = {"label": m["label"], "commit": m["commit"], "date": m.get("date", ""),
               "note": m.get("note", ""), "unavailable": None}
        tmp = Path(tempfile.mkdtemp(prefix="cft-milestone-"))
        try:
            proc = subprocess.run(["git", "archive", m["commit"], "CFT"],
                                  cwd=REPO, capture_output=True)
            if proc.returncode != 0:
                # A milestone is NEVER silently dropped: an unreachable commit
                # (shallow clone, rebase, squash) is reported as such, so a
                # shortened table can't be mistaken for a shorter history.
                row["unavailable"] = "commit not in this clone"
            else:
                tar = subprocess.run(["tar", "-x", "-C", str(tmp)], input=proc.stdout,
                                     capture_output=True)
                if tar.returncode != 0 or not (tmp / "CFT").exists():
                    row["unavailable"] = "could not extract tree"
                else:
                    _, occ, sorries, erws, changes = scan_files(tmp / "CFT")
                    row.update({
                        "set_options": len(occ),
                        "file_level": sum(1 for o in occ if o["scope"] == "file"),
                        "erw": len(erws), "sorry": len(sorries), "change": len(changes),
                    })
        finally:
            shutil.rmtree(tmp, ignore_errors=True)
        if row["unavailable"]:
            print(f"  WARNING: milestone {m['label']!r} ({m['commit']}): {row['unavailable']}")
        out.append(row)
    return out


def port_seams() -> dict:
    """PORT_STANDARD rules 2-4 for the cft -> CFT_clean port.

    A seam is a proof step that typechecks only because a `CFT.*` definition unfolds
    (dashboard/tools/seamcheck.py). The port's gate requires a verdict for every definition a
    declared seam needs; verdicts live one-per-file under dashboard/definitions/, read here exactly
    as scripts/port_gate_check.py load_ledger() reads them (the directory is merged over the legacy
    definitions.json dict; a directory file may also be a chunk-style dict of several records). The
    inherited hidden seams of pre-existing modules are baselined in seam-baseline.json (shrink-only);
    the launch snapshot is recomputed from the commit that added that file, never stored here, and
    it is also the denominator for "modules" and "cleared" (a module whose key was deleted when it
    hit zero counts as cleared, as the gate reads it). Each slab's finalize task writes
    dashboard/slabs/slab-NN.json with the slab's totals. Malformed or undecodable inputs are counted
    in `bad_files`, never fatal: the rest of the dashboard must still render."""
    from collections import Counter
    ledger: dict[str, dict] = {}
    bad = 0

    def add_record(name, rec) -> None:
        if isinstance(name, str) and name and not name.startswith("_") and isinstance(rec, dict):
            ledger[name] = rec if "definition" in rec else {"definition": name, **rec}

    if DEFINITIONS_LEGACY.exists():
        try:
            legacy = json.loads(DEFINITIONS_LEGACY.read_text(encoding="utf-8"))
            for name, rec in (legacy.items() if isinstance(legacy, dict) else []):
                add_record(name, rec)  # gate: every non-`_` key, verdict or not
        except (ValueError, OSError):  # ValueError covers JSONDecodeError and UnicodeDecodeError
            bad += 1
    if DEFINITIONS_DIR.is_dir():
        for f in sorted(DEFINITIONS_DIR.glob("*.json")):
            try:
                rec = json.loads(f.read_text(encoding="utf-8"))
            except (ValueError, OSError):
                bad += 1
                continue
            if isinstance(rec, dict) and "verdict" in rec:  # one verdict per file (the standard)
                name = rec.get("definition")
                ledger[name if isinstance(name, str) and name else f.stem] = rec
            elif isinstance(rec, dict):  # chunk-style dict, as the gate accepts it
                for name, sub in rec.items():
                    add_record(name, sub)
            else:
                bad += 1
    counts = Counter(str(r["verdict"]) if r.get("verdict") else "(missing)" for r in ledger.values())

    def one_line(x) -> str:
        return " ".join(str(x or "").split())

    difficult = sorted(
        ({"definition": n, "reason": one_line(r.get("reason")), "task": one_line(r.get("task")),
          "date": one_line(r.get("date"))} for n, r in ledger.items() if r.get("verdict") == "difficult"),
        key=lambda d: d["definition"])
    deferred = sorted(
        ({"definition": n, "task": one_line(r.get("task")), "date": one_line(r.get("date"))}
         for n, r in ledger.items() if r.get("verdict") == "deferred"),
        key=lambda d: d["definition"])

    baseline: dict = {}
    mods: dict = {}
    if SEAM_BASELINE.exists():
        try:
            mods = json.loads(SEAM_BASELINE.read_text(encoding="utf-8")).get("modules", {})
            if not isinstance(mods, dict):
                raise ValueError("seam-baseline.json: `modules` is not a dict")
            lists = [v for v in mods.values() if isinstance(v, list)]
            baseline = {"modules": len(mods), "remaining": sum(len(v) for v in lists),
                        "cleared": sum(1 for v in lists if not v)}
        except (ValueError, OSError, AttributeError):
            bad += 1
            mods = {}
        if baseline:  # the launch snapshot only when the current file parsed: never a half-populated baseline
            rel = SEAM_BASELINE.relative_to(REPO).as_posix()
            adds = subprocess.run(["git", "log", "--diff-filter=A", "--format=%h %ad", "--date=short", "--", rel],
                                  cwd=REPO, capture_output=True, text=True, errors="replace").stdout.strip().splitlines()
            parts = adds[-1].split() if adds else []  # oldest add = last line
            if len(parts) >= 2:
                sha, day = parts[:2]
                shown = subprocess.run(["git", "show", f"{sha}:{rel}"], cwd=REPO,
                                       capture_output=True, text=True, errors="replace")
                if shown.returncode == 0:
                    try:
                        m0 = json.loads(shown.stdout).get("modules", {})
                        if isinstance(m0, dict):
                            baseline["launch"] = sum(len(v) for v in m0.values() if isinstance(v, list))
                            baseline["launch_date"] = day
                            # Denominators must match the launch snapshot: a module whose key was deleted
                            # when it hit zero (commits before db1246339 did that) is as cleared as one
                            # left as [] -- the gate reads both as "nothing exempt".
                            baseline["modules"] = len(m0)
                            baseline["cleared"] = sum(
                                1 for k in m0 if not (isinstance(mods.get(k), list) and mods[k]))
                    except (ValueError, AttributeError):
                        pass

    slabs = []
    if SLABS_DIR.is_dir():
        for f in sorted(SLABS_DIR.glob("slab-*.json")):
            try:
                rec = json.loads(f.read_text(encoding="utf-8"))
            except (ValueError, OSError):
                bad += 1
                continue
            if isinstance(rec, dict) and "slab" in rec:
                slabs.append(rec)
            else:
                bad += 1
        # ints first by value; anything else after, by its text -- never a cross-type comparison
        slabs.sort(key=lambda r: (0, r["slab"], "") if isinstance(r["slab"], int) and not isinstance(r["slab"], bool)
                   else (1, 0, str(r["slab"])))
    return {"counts": dict(counts), "total": len(ledger), "difficult": difficult, "deferred": deferred,
            "baseline": baseline, "slabs": slabs, "bad_files": bad}


def clip(text: str, n: int = 220) -> str:
    """Cut a one-line text for a table cell at a word boundary, never inside a code span, marked."""
    if len(text) <= n:
        return text
    head = text[:n]
    cut = head[:head.rfind(" ")] if " " in head else head
    if cut.count("`") % 2:
        cut += "`"
    return cut + " …"


def render_seams_md(sm: dict) -> list[str]:
    """The Markdown twin of the port-seams tile."""
    if not sm or not (sm.get("total") or sm.get("baseline") or sm.get("slabs")):
        return []
    c = sm.get("counts", {}); b = sm.get("baseline", {})
    out = ["", "## Port seams — PORT_STANDARD rules 2–4", "",
           "A *seam* is a proof step that typechecks only because a `CFT.*` definition unfolds "
           "(`dashboard/tools/seamcheck.py`: stored proof terms re-checked at `.implicit` transparency). "
           "The port gate charges hidden `ours` seams (must be 0 in ported material) and requires a verdict for "
           "every definition a declared seam needs. Sources, all in this directory: `definitions/` (one verdict "
           "per definition; `definitions.json` is the legacy dict), `seam-baseline.json` (inherited hidden seams "
           "of pre-existing modules, shrink-only), `slabs/` (per-slab totals written by each slab's finalize task). "
           "Method and rules: [`PORT_STANDARD.md`](../PORT_STANDARD.md) §0–§3.", "",
           "| verdict | definitions |", "|---|---:|"]
    labels = [("tagged", "tagged `@[implicit_reducible]` — a transparent wrapper, seam removed at the definition"),
              ("api-lemma", "api-lemma — a read-off lemma replaces the unfolding"),
              ("restructured", "restructured — the definition itself was reshaped"),
              ("deferred", "deferred — fix verified, lands in a named task"),
              ("difficult", "**difficult — intrinsic: the construction roadmap**")]
    known = {k for k, _ in labels}
    for k, lbl in labels:
        n = c.get(k, 0)
        out.append(f"| {lbl} | {'**' + str(n) + '**' if k == 'difficult' else n} |")
    for k in sorted(k for k in c if k not in known):
        out.append(f"| {k} | {c[k]} |")
    out.append(f"| **total** | **{sm.get('total', 0)}** |")
    if b.get("remaining") is not None:
        launch = (f" of {b['launch']} when the baseline was created ({b.get('launch_date', '')})"
                  if b.get("launch") is not None else "")
        clear_word = "now clear" if b.get("launch") is not None else "listed as clear"
        out += ["", f"Inherited hidden `ours` seams in pre-existing modules: **{b.get('remaining', 0)}** "
                f"remaining{launch}, in {b.get('modules', 0)} baselined modules ({b.get('cleared', 0)} {clear_word}). "
                "The baseline only shrinks; the gate does not charge these seams to a PR."]
    if sm.get("bad_files"):
        out += ["", f"*{sm['bad_files']} input file(s) could not be read and are not counted.*"]
    if sm.get("difficult"):
        out += ["", "### Difficult definitions — construction problems to fix later", "",
                "| definition | why it is intrinsic | task | date |", "|---|---|---|---|"]
        for d in sm["difficult"]:
            why = clip(d["reason"]).replace("|", "\\|")
            rec = f"definitions/{quote(d['definition'] + '.json')}"
            out.append(f"| `{d['definition']}` | {why} ([record]({rec})) | `{d['task']}` | {d['date']} |")
    if sm.get("deferred"):
        out += ["", "### Deferred — fix verified, waiting on a task", "",
                "| definition | task | date |", "|---|---|---|"]
        for d in sm["deferred"]:
            out.append(f"| `{d['definition']}` | `{d['task']}` | {d['date']} |")
    if sm.get("slabs"):
        out += ["", "### Per slab (written by the finalize tasks)", "",
                "| slab | measured | modules | theorems checked | hidden `ours` charged | declared `ours` | tags landed | report | PR |",
                "|---|---|---:|---:|---:|---:|---:|---|---|"]
        for x in sm["slabs"]:
            rep_ = str(x.get("report") or "")
            repl = f"[{rep_.split('/')[-1]}](../{rep_})" if rep_ else ""
            pr = x.get("pr")
            prl = f"[#{pr}](https://github.com/mathlib-initiative/CFT_clean/pull/{pr})" if pr else ""
            cells = [x.get("slab"), x.get("date", ""), x.get("modules", ""), x.get("theorems_checked", ""),
                     x.get("hidden_ours_charged", ""), x.get("declared_ours", ""), x.get("tags_landed", "")]
            out.append("| " + " | ".join(str(v).replace("|", "\\|") for v in cells) + f" | {repl} | {prl} |")
    return out


def build_data() -> dict:
    imports, occurrences, sorries, erws, changes = scan_files()
    added = added_lines_since_baseline()
    # erw rewrites are debt occurrences too: default-transparency rewrites that
    # bridge statements which do not align syntactically. Auto-annotated here
    # (not stored in annotations.json) since the story is uniform.
    for e in erws:
        occurrences.append({
            "module": e["module"], "path": e["path"], "line": e["line"],
            "option": "erw", "value": "", "scope": "tactic",
            "decl": e["decl"], "indent": 0, "core": False, "severity": "low",
            "context": e["context"],
            "annotation": {
                "cause": "erw-defeq-bridge",
                "reason": ("`erw` rewrites with default-transparency kabstract: the goal "
                           "and the lemma's statement differ up to defeq (instance paths, "
                           "reducible unfoldings, reshape junctions), so plain `rw` cannot "
                           f"match. Rewrite {e.get('k', 1)}/{e.get('n', 1)} of the call: "
                           f"`{(e.get('lemma') or e['stmt'])[:140]}`"),
                "fix": ("Respell so plain `rw` fires: install a `show` of the reduced form, "
                        "restate the source lemma at the spelling the goal carries, or add "
                        "a @[simp] seam lemma. See TechDebt.md §10 (erw)."),
                "difficulty": "M", "test_now": False, "depends_on": [],
            },
        })
    # `change` sites are SOFT debt: recommended to fix, not strict — they compile fine
    # and are excluded from the strict total, but each one restates a goal up to defeq
    # and is exactly what the ChangeOfGroup campaign retired (dsimp only + rfl instead).
    for c in changes:
        occurrences.append({
            "module": c["module"], "path": c["path"], "line": c["line"],
            "option": "change", "value": "", "scope": "tactic",
            "decl": c["decl"], "indent": 0, "core": False, "severity": "soft",
            "context": c["context"],
            "annotation": {
                "cause": "change-defeq-restate",
                "reason": ("`change` restates the goal to a definitionally equal spelling: it "
                           "succeeds silently while hiding the same spelling mismatch that "
                           "erw bridges. Soft debt — recommended to fix, not strict. Site: "
                           f"`{c['stmt'][:120]}`"),
                "fix": ("Replace with `dsimp only [the definitional lemmas]` or a named seam/"
                        "`rfl` lemma so the respelling is explicit and robust (the "
                        "ChangeOfGroup pattern, TechDebt.md §C9); on Rep-level goals, never "
                        "`change`."),
                "difficulty": "S", "test_now": False, "depends_on": [],
            },
        })
    seen: dict[str, int] = {}
    for o in occurrences:
        o["key"] = occurrence_key(o, seen)
        o["added_by_bump"] = o["line"] in added.get(o["path"], set())
    for s in sorries:
        s["key"] = f"sorry::{s['module']}::{s['decl']}"
        s["severity"] = "critical"
    debt_files = {o["module"] for o in occurrences if o["core"]}
    graph = compute_graph(imports, debt_files)

    annotations = {}
    if ANNOTATIONS.exists():
        annotations = json.loads(ANNOTATIONS.read_text(encoding="utf-8"))
    ann_map = annotations.get("occurrences", {})
    matched = set()
    for o in occurrences + sorries:
        a = ann_map.get(o["key"])
        if a:
            matched.add(o["key"])
            o["annotation"] = a
            if a.get("severity"):
                o["severity"] = a["severity"]
    resolved = sorted(set(ann_map) - matched)

    roadmap = {}
    if ROADMAP.exists():
        roadmap = json.loads(ROADMAP.read_text(encoding="utf-8"))
        roadmap["milestone_counts"] = milestone_counts(roadmap.get("milestones", []))
        counts = count_alias_users(roadmap.get("aliases", []))
        for a in roadmap.get("aliases", []):
            a["users"] = counts.get(a["name"], {"home": 0, "elsewhere": 0, "files": 0})

    return {
        "generated": date.today().isoformat(),
        "roadmap": roadmap,
        "head": subprocess.run(
            ["git", "rev-parse", "--short", "HEAD"],
            cwd=REPO, capture_output=True, text=True,
        ).stdout.strip(),
        "baseline": BASELINE,
        "occurrences": occurrences,
        "sorries": sorries,
        "graph": graph,
        "resolved": resolved,
        "unannotated": sorted(
            o["key"] for o in occurrences if "annotation" not in o
        ),
        "seams": port_seams(),
    }


SUMMARY = Path(__file__).resolve().parent / "SUMMARY.md"


def render_summary(data: dict) -> str:
    """GitHub-rendered Markdown twin of the dashboard: anyone with repo read
    access can view it in the GitHub UI (the interactive index.html cannot be
    rendered there)."""
    p = build_payload(data)
    items = p["items"]
    graph = p["graph"]
    meta = p["meta"]
    url = meta["repoUrl"]

    def link(it):
        return f"[{it['path'].split('/')[-1]}:{it['line']}]({url}/{it['path']}#L{it['line']})"

    from collections import Counter
    groups = Counter(i["group"] for i in items)
    gfiles = {g: len({i["module"] for i in items if i["group"] == g}) for g in groups}
    sev = Counter(i["sev"] for i in items)

    out = [
        "# Technical debt — live summary",
        "",
        f"Generated **{meta['generated']}** at `{meta['head']}` · interactive dashboard: "
        "`dashboard/index.html` in your checkout (self-contained — just open it in a browser) · "
        "playbook, ledger & log: [`TechDebt.md`](../TechDebt.md)",
        "",
        "> This file is regenerated together with the dashboard "
        "(`python3 dashboard/generate.py`); GitHub renders it for everyone with read access.",
        "",
        "## Totals",
        "",
        "| class | open | files |",
        "|---|---:|---:|",
    ]
    for g, n in groups.most_common():
        soft = " *(soft)*" if g == "change" else ""
        out.append(f"| {g}{soft} | {n} | {gfiles[g]} |")
    ms = (p.get("roadmap") or {}).get("milestone_counts") or []
    trend = []
    if ms:
        trend = ["", "## How the debt has moved", "",
                 "Recomputed from each commit's tree on every run, never stored. The raw total is",
                 "**not** comparable across the scoping conversion — one file-level flag used to cover a",
                 "whole module — so `file-level` is the column that tracks progress.", "",
                 "| milestone | date | set_options | file-level | erw | sorry | change (soft) |",
                 "|---|---|---:|---:|---:|---:|---:|"]
        for m in ms:
            cells = ("| — | — | — | — | — |" if m.get("unavailable")
                     else f"| {m['set_options']} | {m['file_level']} | {m['erw']} | {m['sorry']} "
                          f"| {m.get('change', '—')} |")
            note = m.get("note", "")
            if m.get("unavailable"):
                note = (note + " — " if note else "") + f"**{m['unavailable']}**"
            trend.append(f"| **{m['label']}**{(' — ' + note) if note else ''} "
                         f"| {m.get('date','')} {cells}")
    strict = [i for i in items if i["sev"] != "soft"]
    rt = [i for i in items if i["group"] == "respectTransparency"]
    rt_mirrored = [i for i in rt if (i.get("ann") or {}).get("removable") is False]
    rt_removable = len(rt) - len(rt_mirrored)
    out += [
        f"| **total (strict)** | **{len(strict)}** | "
        f"**{len({i['module'] for i in strict})}** |",
        "",
        "Severity: " + " · ".join(f"{sev.get(s, 0)} {s}" for s in
                                  ("critical", "high", "medium", "low", "soft") if sev.get(s)),
        "",
        "*soft = recommended cleanup, not strict debt (`change` restates a goal up to defeq); "
        "excluded from the strict total.*",
        "",
        "### respectTransparency — removable vs. upstream-mirrored",
        "",
        f"Of the **{len(rt)}** strict `respectTransparency` flags, **{len(rt_mirrored)}** are "
        "**upstream-mirrored**: Mathlib itself guards the identical carrier with "
        "`set_option backward.isDefEq.respectTransparency false in` (4184 such flags across 1469 "
        "Mathlib files; see [`TechDebt.md`](../TechDebt.md) §G17). Those fail the sweep's own "
        "premise — they are standard Mathlib idiom, not removable CFT debt — so they are kept "
        "visible in source but **moved out of the removable count** (the strict total above still "
        "counts them).",
        "",
        "| respectTransparency | flags |",
        "|---|---:|",
        f"| strict total (in source) | {len(rt)} |",
        f"| — upstream-mirrored (not removable) | {len(rt_mirrored)} |",
        f"| — **removable** (open to honest removal) | **{rt_removable}** |",
        *trend,
        *render_seams_md(p.get("seams") or {}),
        "",
        "## Deliberate sorries",
        "",
    ]
    for it in (i for i in items if i["group"] == "sorry"):
        reason = (it.get("ann") or {}).get("reason", "")
        tag, note = it.get("sorry_tag", ""), it.get("sorry_note", "")
        if tag == "proof" and note:
            tid = note.split()[0]
            how = f"proof deferred to task [`{tid}`](../tasks/{tid}.yaml)"
        elif tag:
            how = f"{tag}: {note}" if note else tag
        else:
            how = "untagged"
        out.append(f"- {link(it)} `{it['decl']}` — {how}" + (f" — {reason[:160]}" if reason else ""))
    qws = [i for i in items if i.get("ann") and i["ann"].get("test_now")]
    out += [
        "",
        f"## Quick wins — {len(qws)} items worth a plain removal test",
        "",
        "| site | option | declaration |",
        "|---|---|---|",
    ]
    for it in sorted(qws, key=lambda i: (i["level"] if i["level"] is not None else 99,
                                         -i["blast"]))[:12]:
        out.append(f"| {link(it)} | `{it['option'].split('.')[-1]} {it['value']}` "
                   f"| `{(it['decl'] or 'file')[:60]}` |")
    if len(qws) > 12:
        out.append(f"\n…and {len(qws) - 12} more (⚡ filter in the dashboard).")

    core = [i for i in items if i["group"] not in ("sorry", "erw", "linter")]
    by_mod = {}
    for i in core:
        by_mod.setdefault(i["module"], []).append(i)
    mods = sorted(by_mod, key=lambda m: (graph[m]["level"] if graph.get(m, {}).get("level")
                                         is not None else 99, -graph.get(m, {}).get("blast", 0)))
    out += [
        "",
        "## Fix order — set_option debt, bottom-up by dependency level",
        "",
        "Level 0 imports no debt-carrying file; fix those first (blast = transitive importers).",
        "",
        "| L | module | open | blast | after |",
        "|---:|---|---:|---:|---|",
    ]
    open_mods = set(by_mod)
    for m in mods[:25]:
        g = graph[m]
        blockers = [b for b in g.get("upstream", []) if b in open_mods]
        after = ", ".join(b.split(".")[-1] for b in blockers[:3])
        if len(blockers) > 3:
            after += f" +{len(blockers) - 3}"
        lvl = g["level"] if g["level"] is not None else "–"
        out.append(f"| {lvl} | `{m.removeprefix('CFT.')}` | {len(by_mod[m])} "
                   f"| {g['blast']} | {after or '—'} |")
    if len(mods) > 25:
        out.append(f"\n…and {len(mods) - 25} more modules (see the dashboard).")
    out.append("\n`–` = no dependency level: the module carries no core `set_option` flag (its debt is `erw`, "
               "`change` or linter suppressions only), which does not propagate through imports.")

    erws = [i for i in items if i["group"] == "erw"]
    erw_files = Counter(i["module"].removeprefix("CFT.") for i in erws)
    out += [
        "",
        f"## erw defeq bridges — {len(erws)} sites in {len(erw_files)} files",
        "",
        "Each `erw` marks statements that differ up to defeq; removal recipe in "
        "[`TechDebt.md`](../TechDebt.md) §10. Densest files:",
        "",
        "| module | erw rewrites |",
        "|---|---:|",
    ]
    for mname, n in erw_files.most_common(10):
        out.append(f"| `{mname}` | {n} |")
    rm = p.get("roadmap") or {}
    if rm:
        aliases = sorted(rm.get("aliases", []),
                         key=lambda a: (a["users"]["elsewhere"], a["users"]["home"]))
        out += [
            "",
            "## Alias retirement queue",
            "",
            "Declarations that only rename a Mathlib declaration — no added hypotheses, no bundled",
            "data, nothing proved. Cheapest first. **Counts are recomputed on every run** from the",
            "tree (comments excluded); the judgement of what *is* a pure alias is curated in",
            "`dashboard/roadmap.json`. Method: [`TechDebt.md`](../TechDebt.md) §7 (retiring a thin alias).",
            "",
        ]
        if aliases:
            out += ["", "| alias | wraps | uses elsewhere | in own file | files | note |",
                    "|---|---|---:|---:|---:|---|"]
        if not aliases:
            out += ["", "**None outstanding** — every declaration previously identified as a pure",
                    "Mathlib alias has been retired. New candidates go in `dashboard/roadmap.json`;",
                    "the look-alikes below are deliberately kept."]
        for a in aliases:
            u = a["users"]
            out.append(f"| `{a['name']}` <br><sub>{a['module'].split('/')[-1]}</sub> "
                       f"| `{a['wraps']}` | {u['elsewhere']} | {u['home']} | {u['files']} "
                       f"| {a.get('note', '')} |")
        zero = [a for a in aliases if a["users"]["elsewhere"] == 0]
        if zero:
            out += ["", f"**{len(zero)} have no users outside their own file** — "
                        + ", ".join(f"`{a['name']}`" for a in zero) + "."]

        if rm.get("not_aliases"):
            out += ["", "### Look-alikes — do NOT delete these", "",
                    "| declaration | why it stays |", "|---|---|"]
            for a in rm["not_aliases"]:
                out.append(f"| `{a['name']}` <br><sub>{a['module'].split('/')[-1]}</sub> "
                           f"| {a['why']} |")

        if rm.get("exempt"):
            out += ["", "## Exempt — tracked but deliberately kept", "",
                    "| what | where | why |", "|---|---|---|"]
            for e in rm["exempt"]:
                out.append(f"| {e['what']} | {e['where']} | {e['why']} |")

        if rm.get("open_items"):
            out += ["", "## Open items", "", "| size | item |", "|---|---|"]
            for o in rm["open_items"]:
                out.append(f"| {o['size']} | **{o['title']}** — {o['detail']} |")

    out.append("")
    return "\n".join(out)


def main() -> None:
    data = build_data()
    if "--json" in sys.argv:
        json.dump(data, sys.stdout, indent=1, ensure_ascii=False)
        return
    html = render_html(data)  # defined in the second half of this file
    OUTPUT.write_text(html, encoding="utf-8")
    SUMMARY.write_text(render_summary(data), encoding="utf-8")
    n_erw = sum(1 for o in data["occurrences"] if o["option"] == "erw")
    n_change = sum(1 for o in data["occurrences"] if o["option"] == "change")
    n_opt = len(data["occurrences"]) - n_erw - n_change
    print(f"wrote {OUTPUT.relative_to(REPO)}: {n_opt} set_options, {n_erw} erw rewrites, "
          f"{n_change} change (soft), "
          f"{len(data['sorries'])} sorries, "
          f"{len(data['unannotated'])} unannotated, "
          f"{len(data['resolved'])} resolved")


REPO_URL = "https://github.com/mathlib-initiative/CFT_clean/blob/main"

OPTION_GROUPS = [
    ("backward.isDefEq.respectTransparency", "respectTransparency"),
    ("synthInstance.maxHeartbeats", "synth maxHeartbeats"),
    ("maxHeartbeats", "maxHeartbeats"),
    ("maxRecDepth", "maxRecDepth"),
    ("maxSynthPendingDepth", "maxSynthPending"),
    ("backward.defeqAttrib.useBackward", "defeqAttrib"),
    ("linter.", "linter"),
    ("sorry", "sorry"),
    ("erw", "erw"),
    ("change", "change"),
]


def option_group(option: str) -> str:
    for prefix, group in OPTION_GROUPS:
        if option.startswith(prefix):
            return group
    return "other"


def build_payload(data: dict) -> dict:
    items = []
    for o in data["occurrences"]:
        ann = o.get("annotation")
        items.append({
            "k": o["key"], "module": o["module"],
            "name": o["module"].removeprefix("CFT.").replace("Foundations.", "F/")
                .replace("ProfiniteCohomology.", "P/").replace("HomologicalAlgebra.", "H/"),
            "path": o["path"], "line": o["line"],
            "option": o["option"], "group": option_group(o["option"]),
            "value": o["value"], "scope": o["scope"], "decl": o.get("decl"),
            "sev": o["severity"],
            "origin": "bump" if o["added_by_bump"] else "port",
            "level": data["graph"][o["module"]]["level"],
            "blast": data["graph"][o["module"]]["blast"],
            "context": o["context"], "ann": ann,
        })
    for s in data["sorries"]:
        g = data["graph"].get(s["module"], {})
        items.append({
            "k": s["key"], "module": s["module"],
            "name": s["module"].removeprefix("CFT.").replace("Foundations.", "F/")
                .replace("ProfiniteCohomology.", "P/").replace("HomologicalAlgebra.", "H/"),
            "path": s["path"], "line": s["line"],
            "option": "sorry", "group": "sorry", "value": "", "scope": "scoped",
            "decl": s.get("decl"), "sev": "critical", "origin": "port",
            "level": g.get("level"), "blast": g.get("blast", 0),
            "context": s["context"], "ann": s.get("annotation"),
            "sorry_tag": s.get("sorry_tag", ""), "sorry_note": s.get("sorry_note", ""),
        })
    debt_modules = sorted({i["module"] for i in items})
    graph = {
        m: {
            "level": data["graph"][m]["level"],
            "blast": data["graph"][m]["blast"],
            "upstream": data["graph"][m]["upstream_debt"],
        }
        for m in debt_modules if m in data["graph"]
    }
    return {
        "meta": {
            "generated": data["generated"], "head": data["head"],
            "baseline": data["baseline"], "baselineTotal": 231,
            "totalModules": len(data["graph"]),
            "repoUrl": REPO_URL,
        },
        "items": items,
        "graph": graph,
        "resolved": data["resolved"],
        "roadmap": data.get("roadmap", {}),
        "seams": data.get("seams", {}),
    }


def render_html(data: dict) -> str:
    payload = json.dumps(build_payload(data), ensure_ascii=False)
    payload = payload.replace("</", "<\\/")
    return (
        TEMPLATE
        .replace("%%DATA%%", payload)
        .replace("%%GENERATED%%", data["generated"])
        .replace("%%HEAD%%", data["head"])
    )


TEMPLATE = r"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>CFT Technical Debt</title>
<style>
:root {
  color-scheme: light;
  --page: #f9f9f7; --surface: #fcfcfb;
  --ink: #0b0b0b; --ink2: #52514e; --muted: #898781;
  --grid: #e1e0d9; --axis: #c3c2b7; --border: rgba(11,11,11,0.10);
  --accent: #2a78d6; --accent-soft: #cde2fb;
  --sev-critical: #d03b3b; --sev-high: #ec835a; --sev-medium: #fab219; --sev-low: #898781;
  --sev-soft: #7d9fc0;
  --good: #006300; --chip: #f0efec; --wash: rgba(11,11,11,0.04);
}
@media (prefers-color-scheme: dark) {
  :root:not([data-theme="light"]) {
    color-scheme: dark;
    --page: #0d0d0d; --surface: #1a1a19;
    --ink: #ffffff; --ink2: #c3c2b7; --muted: #898781;
    --grid: #2c2c2a; --axis: #383835; --border: rgba(255,255,255,0.10);
    --accent: #3987e5; --accent-soft: #104281;
    --good: #0ca30c; --chip: #2c2c2a; --wash: rgba(255,255,255,0.06);
  }
}
:root[data-theme="dark"] {
  color-scheme: dark;
  --page: #0d0d0d; --surface: #1a1a19;
  --ink: #ffffff; --ink2: #c3c2b7; --muted: #898781;
  --grid: #2c2c2a; --axis: #383835; --border: rgba(255,255,255,0.10);
  --accent: #3987e5; --accent-soft: #104281;
  --good: #0ca30c; --chip: #2c2c2a; --wash: rgba(255,255,255,0.06);
}
* { box-sizing: border-box; }
body {
  margin: 0; background: var(--page); color: var(--ink);
  font: 14px/1.5 system-ui, -apple-system, "Segoe UI", sans-serif;
}
main { max-width: 1240px; margin: 0 auto; padding: 24px 20px 60px; }
h1 { font-size: 20px; font-weight: 650; margin: 0 0 2px; }
.sub { color: var(--ink2); font-size: 13px; margin-bottom: 20px; }
.sub code { font-size: 12px; }
code, pre { font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace; }
.card {
  background: var(--surface); border: 1px solid var(--border);
  border-radius: 10px; padding: 16px;
}
section { margin-bottom: 18px; }

/* stat tiles */
.tiles { display: grid; grid-template-columns: repeat(auto-fit, minmax(150px, 1fr)); gap: 10px; }
.tile .lbl { color: var(--ink2); font-size: 12px; }
.tile .val { font-size: 30px; font-weight: 600; line-height: 1.2; }
.tile .note { color: var(--muted); font-size: 12px; }
.tile.hero .val { font-size: 42px; }
.tile .val .dot { display: inline-block; width: 10px; height: 10px; border-radius: 50%; margin-left: 6px; vertical-align: 14px; }

/* filter row */
.filters { display: flex; flex-wrap: wrap; gap: 8px; align-items: center; padding: 12px 16px; }
.filters input[type=search], .filters select {
  background: var(--surface); color: var(--ink); border: 1px solid var(--axis);
  border-radius: 7px; padding: 6px 9px; font: inherit; font-size: 13px;
}
.filters input[type=search] { width: 220px; }
.filters label.cb { display: flex; gap: 6px; align-items: center; font-size: 13px; color: var(--ink2); cursor: pointer; }
.filters .spacer { flex: 1; }
.filters button {
  background: none; border: 1px solid var(--axis); color: var(--ink2);
  border-radius: 7px; padding: 6px 10px; font: inherit; font-size: 13px; cursor: pointer;
}
.filters button:hover { background: var(--wash); }
.fcount { color: var(--muted); font-size: 12.5px; }

/* charts */
.charts { display: grid; grid-template-columns: 3fr 2fr; gap: 10px; }
@media (max-width: 860px) { .charts { grid-template-columns: 1fr; } }
.chart h3 { margin: 0 0 2px; font-size: 13.5px; font-weight: 600; }
.chart .hint { color: var(--muted); font-size: 12px; margin-bottom: 12px; }
.legend { display: flex; gap: 14px; flex-wrap: wrap; margin-top: 10px; font-size: 12px; color: var(--ink2); }
.legend .key { display: inline-flex; align-items: center; gap: 5px; }
.legend .sw { width: 10px; height: 10px; border-radius: 3px; }
.cols { display: flex; align-items: flex-end; gap: 10px; height: 190px; padding-top: 18px; }
.col { flex: 1; max-width: 40px; display: flex; flex-direction: column; align-items: center; cursor: pointer; outline-offset: 3px; }
.col .stack { width: 100%; max-width: 24px; display: flex; flex-direction: column-reverse; }
.col .seg { width: 100%; }
.col .seg + .seg { margin-bottom: 2px; }  /* surface gap between segments */
.col .seg:last-child { border-radius: 4px 4px 0 0; }  /* rounded data-end, square baseline */
.col .cap { font-size: 11.5px; color: var(--ink2); margin-bottom: 3px; }
.col.dim { opacity: 0.35; }
.xaxis { display: flex; gap: 10px; border-top: 1px solid var(--axis); margin-top: 0; padding-top: 5px; }
.xaxis span { flex: 1; max-width: 40px; text-align: center; font-size: 11.5px; color: var(--muted); }
.hbars { display: flex; flex-direction: column; gap: 7px; margin-top: 6px; }
.hrow { display: grid; grid-template-columns: 150px 1fr; gap: 8px; align-items: center; cursor: pointer; }
.hrow .hlbl { font-size: 12.5px; color: var(--ink2); text-align: right; white-space: nowrap; overflow: hidden; text-overflow: ellipsis; }
.hrow .htrack { display: flex; align-items: center; gap: 6px; }
.hrow .hbar { height: 14px; background: var(--accent); border-radius: 0 4px 4px 0; min-width: 2px; }
.hrow .hval { font-size: 12px; color: var(--ink2); font-variant-numeric: tabular-nums; }
.hrow.dim { opacity: 0.35; }

/* fix order */
.levels { display: flex; flex-direction: column; gap: 14px; }
.lvl h3 { margin: 0 0 8px; font-size: 13px; font-weight: 600; color: var(--ink2); }
.lvl h3 .n { color: var(--muted); font-weight: 400; }
.fcards { display: grid; grid-template-columns: repeat(auto-fill, minmax(250px, 1fr)); gap: 8px; }
.fcard {
  border: 1px solid var(--border); border-radius: 8px; padding: 9px 11px;
  background: var(--surface); cursor: pointer; font-size: 12.5px;
}
.fcard:hover { background: var(--wash); }
.fcard.active { outline: 2px solid var(--accent); }
.fcard .fname { font-weight: 600; font-size: 13px; word-break: break-all; }
.fcard .fmeta { color: var(--muted); display: flex; gap: 10px; flex-wrap: wrap; margin-top: 2px; }
.fcard .sevdots { display: inline-flex; gap: 7px; }
.fcard .sevdots i { font-style: normal; display: inline-flex; align-items: center; gap: 3px; }
.fcard .sevdots .dot { width: 8px; height: 8px; border-radius: 50%; display: inline-block; }
.fcard .after { margin-top: 5px; color: var(--muted); font-size: 12px; }
.fcard .after .chip { cursor: pointer; }

/* chips */
.chip {
  display: inline-block; background: var(--chip); color: var(--ink2);
  border-radius: 6px; padding: 1px 7px; font-size: 11.5px; margin: 1px 2px 1px 0;
}
.sevchip { display: inline-flex; align-items: center; gap: 5px; font-size: 11.5px;
  border-radius: 6px; padding: 1px 7px; background: var(--chip); color: var(--ink2); white-space: nowrap; }
.sevchip .dot { width: 8px; height: 8px; border-radius: 50%; }
.qw { color: var(--good); font-weight: 600; }

/* table */
.tablecard { padding: 0; overflow: hidden; }
.tscroll { overflow-x: auto; }
table { border-collapse: collapse; width: 100%; font-size: 13px; }
th {
  text-align: left; font-size: 11.5px; text-transform: uppercase; letter-spacing: 0.4px;
  color: var(--muted); font-weight: 600; padding: 9px 10px; cursor: pointer; white-space: nowrap;
  border-bottom: 1px solid var(--axis); user-select: none; position: sticky; top: 0; background: var(--surface);
}
th .arr { font-size: 10px; }
td { padding: 7px 10px; border-bottom: 1px solid var(--grid); vertical-align: top; }
td.num { font-variant-numeric: tabular-nums; text-align: right; }
tr.row { cursor: pointer; }
tr.row:hover { background: var(--wash); }
tr.row.open { background: var(--wash); }
td .mod { font-weight: 600; }
td .decl { color: var(--ink2); font-size: 12px; word-break: break-all; }
tr.detail td { background: var(--wash); padding: 12px 16px 14px; }
.dgrid { display: grid; grid-template-columns: 110px 1fr; gap: 6px 12px; font-size: 13px; max-width: 980px; }
.dgrid .dl { color: var(--muted); font-size: 12px; padding-top: 1px; }
.dgrid pre {
  margin: 4px 0 0; padding: 10px 12px; font-size: 12px; line-height: 1.45;
  background: var(--surface); border: 1px solid var(--border); border-radius: 8px;
  overflow-x: auto; white-space: pre;
}
.dgrid a { color: var(--accent); text-decoration: none; }
.dgrid a:hover { text-decoration: underline; }
.unann { color: var(--muted); font-style: italic; }
.empty { color: var(--muted); padding: 28px; text-align: center; }

/* tooltip */
#tip {
  position: fixed; z-index: 10; pointer-events: none; display: none;
  background: var(--surface); border: 1px solid var(--border); border-radius: 8px;
  padding: 8px 11px; font-size: 12.5px; box-shadow: 0 4px 14px rgba(0,0,0,0.18); min-width: 130px;
}
#tip .t { color: var(--ink2); margin-bottom: 4px; }
#tip .r { display: flex; align-items: center; gap: 7px; justify-content: space-between; }
#tip .r .k { display: inline-flex; align-items: center; gap: 6px; color: var(--ink2); }
#tip .r .k i { width: 12px; height: 3px; border-radius: 2px; display: inline-block; }
#tip .r b { font-variant-numeric: tabular-nums; }
footer { color: var(--muted); font-size: 12px; margin-top: 26px; line-height: 1.6; }
footer code { font-size: 11.5px; }
</style>
</head>
<body>
<main>
  <h1>Technical debt — CFT_clean</h1>
  <div class="sub">
    set_option scaffolding, deliberate sorries, and defeq-bridging <code>erw</code>s to unwind.
    Playbook, ledger and campaign log: <code>TechDebt.md</code>.
    Generated <b>%%GENERATED%%</b> at <code>%%HEAD%%</code> · regenerate with
    <code>python3 dashboard/generate.py</code>
  </div>

  <section class="tiles" id="tiles"></section>

  <section class="card filters" id="filters">
    <input type="search" id="q" placeholder="Search module, decl, option, reason…">
    <select id="fgroup"></select>
    <select id="fsev"></select>
    <select id="fscope"></select>
    <select id="forigin"></select>
    <select id="flevel"></select>
    <label class="cb"><input type="checkbox" id="fqw"> quick wins</label>
    <span class="spacer"></span>
    <span class="fcount" id="fcount"></span>
    <button id="fclear">Clear</button>
  </section>

  <section class="charts">
    <div class="card chart">
      <h3>Open items by dependency level</h3>
      <div class="hint">Level 0 imports no debt-carrying file — fix those first. Click a column to filter.
        The last column, <b>no level</b>, holds items in modules with no core <code>set_option</code> flag
        (<code>erw</code>, <code>change</code>, linter suppressions): they do not propagate through imports,
        so they have no fix order.</div>
      <div id="levelchart"></div>
      <div class="legend" id="sevlegend"></div>
    </div>
    <div class="card chart">
      <h3>By option</h3>
      <div class="hint">Click a bar to filter.</div>
      <div class="hbars" id="optchart"></div>
    </div>
  </section>

  <section class="card" id="trendcard">
    <h3 style="margin:0 0 2px;font-size:13.5px">How the debt has moved</h3>
    <div class="hint" style="color:var(--muted);font-size:12px;margin-bottom:12px">
      Counts are recomputed from each commit's tree on every run, never stored.
      Note the raw total is not comparable across the scoping conversion: one file-level
      flag used to cover a whole module. <b>file-level</b> is the metric that tracks progress.
    </div>
    <div class="tscroll"><table id="trend"></table></div>
  </section>

  <section class="card">
    <h3 style="margin:0 0 2px;font-size:13.5px">Suggested fix order</h3>
    <div class="hint" style="color:var(--muted);font-size:12px;margin-bottom:12px">
      Bottom-up by dependency level; within a level, highest blast radius first.
      “after:” lists the nearest upstream debt files that should be cleaned before this one.
      Click a card to focus its module.
    </div>
    <div class="levels" id="fixorder"></div>
  </section>

  <section class="card tablecard">
    <div class="tscroll">
      <table id="tbl">
        <thead><tr id="thead"></tr></thead>
        <tbody id="tbody"></tbody>
      </table>
    </div>
    <div class="empty" id="tempty" style="display:none">No items match the current filters.</div>
  </section>

  <footer id="foot"></footer>
</main>
<div id="tip"></div>

<script id="data" type="application/json">%%DATA%%</script>
<script>
"use strict";
const DATA = JSON.parse(document.getElementById("data").textContent);
const ITEMS = DATA.items;
const SEV = ["critical", "high", "medium", "low", "soft"];
const SEVCOLOR = { critical: "var(--sev-critical)", high: "var(--sev-high)",
                   medium: "var(--sev-medium)", low: "var(--sev-low)", soft: "var(--sev-soft)" };
const SEVRANK = { critical: 4, high: 3, medium: 2, low: 1, soft: 0 };
const CAUSE_LABEL = {
  "monoidalgebra-refactor": "MonoidAlgebra refactor", "transparency-drift": "transparency drift",
  "port-defeq-debt": "port defeq debt", "perf-timeout": "perf timeout", "elab-depth": "elab depth",
  "linter-suppression": "linter suppression", "trap-strict-optin": "TRAP: strict opt-in",
  "deliberate-sorry": "deliberate sorry", "erw-defeq-bridge": "erw defeq bridge",
  "change-defeq-restate": "change (soft): defeq restate",
  "upstream-mirrored": "upstream · Mathlib-mirrored (not removable)",
  "unknown": "unknown",
};
const state = { q: "", group: "", sev: "", scope: "", origin: "", level: "", qw: false,
                module: "", sortKey: "priority", sortDir: 1, open: new Set() };

function el(tag, cls, text) {
  const e = document.createElement(tag);
  if (cls) e.className = cls;
  if (text !== undefined) e.textContent = text;
  return e;
}
function lvlLabel(l) { return l === null || l === undefined ? "–" : String(l); }
// Display name: modules with no core `set_option` flag (erw / change / linter-only) have no dependency
// level — nothing propagates through their imports, so there is no fix order for them.
function lvlName(l) { return l === "–" ? "no level (erw / change / linter only)" : "Level " + l; }
function isQuickWin(it) { return !!(it.ann && it.ann.test_now); }
function priority(it) {
  return SEVRANK[it.sev] * 1000 - (it.level === null ? 900 : it.level * 30) + it.blast;
}

function filtered() {
  const q = state.q.toLowerCase();
  return ITEMS.filter(it => {
    if (state.module && it.module !== state.module) return false;
    if (state.group && it.group !== state.group) return false;
    if (state.sev && it.sev !== state.sev) return false;
    if (state.scope && it.scope !== state.scope) return false;
    if (state.origin && it.origin !== state.origin) return false;
    if (state.level !== "" && lvlLabel(it.level) !== state.level) return false;
    if (state.qw && !isQuickWin(it)) return false;
    if (q) {
      const hay = (it.module + " " + (it.decl || "") + " " + it.option + " " +
        (it.ann ? it.ann.reason + " " + it.ann.fix + " " + it.ann.cause : "")).toLowerCase();
      if (!hay.includes(q)) return false;
    }
    return true;
  });
}

/* ---------- tooltip ---------- */
const tip = document.getElementById("tip");
function showTip(evt, title, rows) {
  tip.textContent = "";
  tip.appendChild(el("div", "t", title));
  for (const [label, val, color] of rows) {
    const r = el("div", "r");
    const k = el("span", "k");
    if (color) { const i = el("i"); i.style.background = color; k.appendChild(i); }
    k.appendChild(document.createTextNode(label));
    r.appendChild(k);
    r.appendChild(el("b", "", String(val)));
    tip.appendChild(r);
  }
  tip.style.display = "block";
  moveTip(evt);
}
function moveTip(evt) {
  const pad = 14;
  let x = evt.clientX + pad, y = evt.clientY + pad;
  const r = tip.getBoundingClientRect();
  if (x + r.width > innerWidth - 8) x = evt.clientX - r.width - pad;
  if (y + r.height > innerHeight - 8) y = evt.clientY - r.height - pad;
  tip.style.left = x + "px"; tip.style.top = y + "px";
}
function hideTip() { tip.style.display = "none"; }

/* ---------- tiles (global, above the filter row) ---------- */
function renderTiles() {
  const t = document.getElementById("tiles");
  t.textContent = "";
  const opts = ITEMS.filter(i => i.group !== "sorry" && i.group !== "erw");
  const sorries = ITEMS.filter(i => i.group === "sorry");
  const erws = ITEMS.filter(i => i.group === "erw");
  const fileLevel = opts.filter(i => i.scope === "file").length;
  const mk = (lbl, val, note, hero, dotColor) => {
    const c = el("div", "card tile" + (hero ? " hero" : ""));
    c.appendChild(el("div", "lbl", lbl));
    const v = el("div", "val", String(val));
    if (dotColor) { const d = el("span", "dot"); d.style.background = dotColor; v.appendChild(d); }
    c.appendChild(v);
    if (note) c.appendChild(el("div", "note", note));
    t.appendChild(c);
  };
  // NB: deliberately not a delta against the pre-bump count. Across the scoping
  // conversion the unit changed — one file-level flag covered a whole module —
  // so those totals are not comparable. What the shape is says more than how it moved.
  mk("Open set_options", opts.length,
     fileLevel === 0 ? "each scoped to one declaration · 0 file-level"
                     : fileLevel + " still file-level", true);
  const rtAll = opts.filter(i => i.group === "respectTransparency");
  const rtMirrored = rtAll.filter(i => i.ann && i.ann.removable === false).length;
  mk("respectTransparency", rtAll.length,
     (rtAll.length - rtMirrored) + " removable · " + rtMirrored + " upstream-mirrored");
  mk("Quick wins", ITEMS.filter(isQuickWin).length, "test plain removal now");
  mk("erw rewrites", erws.length,
     new Set(erws.map(i => i.module)).size + " files bridge defeq in proofs");
  mk("Deliberate sorries", sorries.length, "unproven mathematics", false, "var(--sev-critical)");
  mk("Files with debt", new Set(ITEMS.map(i => i.module)).size,
     "of " + DATA.meta.totalModules + " CFT modules");
  const unann = ITEMS.filter(i => !i.ann).length;
  mk("Needs triage", unann, unann ? "un-annotated items" : "all items annotated");
  if (DATA.resolved.length) mk("Resolved", DATA.resolved.length, "since last annotation pass");
  // The cft -> CFT_clean port (PORT_STANDARD rules 2-4): the definition ledger and the inherited-seam
  // baseline. Details are in dashboard/SUMMARY.md ("Port seams").
  const sm = DATA.seams || {};
  if (sm.total) {
    const b = sm.baseline || {}, nSlabs = (sm.slabs || []).length;
    const diff = (sm.counts || {}).difficult || 0;
    const inherited = (b.remaining === undefined ? "?" : b.remaining) + (b.launch === undefined ? "" : "/" + b.launch);
    mk("Port seams: difficult defs", diff,
       sm.total + " verdicts · inherited hidden ours " + inherited + " · " + nSlabs + (nSlabs === 1 ? " slab" : " slabs"),
       false, diff ? "var(--sev-medium)" : undefined);
  }
}

/* ---------- level chart ---------- */
function renderLevelChart(items) {
  const wrap = document.getElementById("levelchart");
  wrap.textContent = "";
  const levels = [...new Set(ITEMS.map(i => lvlLabel(i.level)))]
    .sort((a, b) => (a === "–") - (b === "–") || Number(a) - Number(b));
  const counts = {};
  for (const l of levels) counts[l] = { total: 0, critical: 0, high: 0, medium: 0, low: 0, soft: 0 };
  for (const it of items) { const c = counts[lvlLabel(it.level)]; c.total++; c[it.sev]++; }
  const max = Math.max(1, ...levels.map(l => counts[l].total));
  const H = 150;
  const cols = el("div", "cols");
  for (const l of levels) {
    const c = counts[l];
    const col = el("div", "col");
    col.tabIndex = 0;
    col.setAttribute("role", "img");
    col.setAttribute("aria-label", lvlName(l) + ": " + c.total + " items");
    if (state.level !== "" && state.level !== l) col.classList.add("dim");
    col.appendChild(el("div", "cap", c.total ? String(c.total) : ""));
    const stack = el("div", "stack");
    for (const s of ["soft", "low", "medium", "high", "critical"]) {  // bottom → top
      if (!c[s]) continue;
      const seg = el("div", "seg");
      seg.style.height = Math.max(2, Math.round((c[s] / max) * H)) + "px";
      seg.style.background = SEVCOLOR[s];
      stack.appendChild(seg);
    }
    col.appendChild(stack);
    const rows = SEV.filter(s => c[s]).map(s => [s, c[s], SEVCOLOR[s]]);
    col.addEventListener("pointermove", e => showTip(e, lvlName(l) + " — " + c.total + " open", rows));
    col.addEventListener("pointerleave", hideTip);
    col.addEventListener("focus", () => showTip({ clientX: 200, clientY: 200 }, lvlName(l) + " — " + c.total + " open", rows));
    col.addEventListener("blur", hideTip);
    const act = () => { state.level = state.level === l ? "" : l;
      document.getElementById("flevel").value = state.level; render(); };
    col.addEventListener("click", act);
    col.addEventListener("keydown", e => { if (e.key === "Enter" || e.key === " ") { e.preventDefault(); act(); } });
    cols.appendChild(col);
  }
  wrap.appendChild(cols);
  const xa = el("div", "xaxis");
  for (const l of levels) xa.appendChild(el("span", "", l === "–" ? "no level" : l));
  wrap.appendChild(xa);
  const leg = document.getElementById("sevlegend");
  leg.textContent = "";
  const all = { critical: 0, high: 0, medium: 0, low: 0, soft: 0 };
  for (const it of items) all[it.sev]++;
  for (const s of SEV) {
    const k = el("span", "key");
    const sw = el("span", "sw"); sw.style.background = SEVCOLOR[s];
    k.appendChild(sw);
    k.appendChild(document.createTextNode(s + " " + all[s]));
    leg.appendChild(k);
  }
}

/* ---------- option chart ---------- */
function renderOptChart(items) {
  const wrap = document.getElementById("optchart");
  wrap.textContent = "";
  const groups = {};
  for (const it of items) groups[it.group] = (groups[it.group] || 0) + 1;
  const entries = Object.entries(groups).sort((a, b) => b[1] - a[1]);
  const max = Math.max(1, ...entries.map(e => e[1]));
  for (const [g, n] of entries) {
    const row = el("div", "hrow");
    if (state.group && state.group !== g) row.classList.add("dim");
    row.appendChild(el("div", "hlbl", g));
    const track = el("div", "htrack");
    const bar = el("div", "hbar");
    bar.style.width = Math.max(2, Math.round((n / max) * 100)) + "%";
    track.appendChild(bar);
    track.appendChild(el("span", "hval", String(n)));
    row.appendChild(track);
    row.addEventListener("click", () => { state.group = state.group === g ? "" : g;
      document.getElementById("fgroup").value = state.group; render(); });
    row.addEventListener("pointermove", e => showTip(e, g, [["open items", n]]));
    row.addEventListener("pointerleave", hideTip);
    wrap.appendChild(row);
  }
}

/* ---------- fix order ---------- */
function renderFixOrder(items) {
  const wrap = document.getElementById("fixorder");
  wrap.textContent = "";
  const byMod = {};
  for (const it of items) (byMod[it.module] = byMod[it.module] || []).push(it);
  const mods = Object.keys(byMod);
  const byLevel = {};
  for (const m of mods) {
    const l = lvlLabel(DATA.graph[m] ? DATA.graph[m].level : null);
    (byLevel[l] = byLevel[l] || []).push(m);
  }
  const levels = Object.keys(byLevel)
    .sort((a, b) => (a === "–") - (b === "–") || Number(a) - Number(b));
  const openMods = new Set(ITEMS.map(i => i.module));
  for (const l of levels) {
    const modsL = byLevel[l].sort((a, b) => (DATA.graph[b] ? DATA.graph[b].blast : 0) - (DATA.graph[a] ? DATA.graph[a].blast : 0));
    const sec = el("div", "lvl");
    const nItems = modsL.reduce((s, m) => s + byMod[m].length, 0);
    const h = el("h3", "", l === "–" ? "No set_option dependency (linter/erw-only files) " : "Level " + l + (l === "0" ? " — fix first " : " "));
    h.appendChild(el("span", "n", modsL.length + " files · " + nItems + " items"));
    sec.appendChild(h);
    const grid = el("div", "fcards");
    for (const m of modsL) {
      const g = DATA.graph[m] || { blast: 0, upstream: [] };
      const its = byMod[m];
      const card = el("div", "fcard");
      if (state.module === m) card.classList.add("active");
      card.appendChild(el("div", "fname", m.replace("CFT.", "")));
      const meta = el("div", "fmeta");
      const sd = el("span", "sevdots");
      for (const s of SEV) {
        const n = its.filter(i => i.sev === s).length;
        if (!n) continue;
        const i = el("i");
        const d = el("span", "dot"); d.style.background = SEVCOLOR[s];
        i.appendChild(d); i.appendChild(document.createTextNode(String(n)));
        sd.appendChild(i);
      }
      meta.appendChild(sd);
      meta.appendChild(el("span", "", "blast " + g.blast));
      if (its.some(isQuickWin)) meta.appendChild(el("span", "qw", "⚡ quick win"));
      card.appendChild(meta);
      const blockers = (g.upstream || []).filter(u => openMods.has(u));
      if (blockers.length) {
        const near = [...blockers].sort((a, b) =>
          (DATA.graph[b] ? DATA.graph[b].level : 0) - (DATA.graph[a] ? DATA.graph[a].level : 0));
        const after = el("div", "after", "after: ");
        for (const b of near.slice(0, 4)) {
          const chip = el("span", "chip", b.split(".").pop());
          chip.addEventListener("click", e => { e.stopPropagation(); state.module = b; render(); });
          after.appendChild(chip);
        }
        if (near.length > 4) after.appendChild(el("span", "", " +" + (near.length - 4) + " more"));
        card.appendChild(after);
      }
      card.addEventListener("click", () => { state.module = state.module === m ? "" : m; render(); });
      grid.appendChild(card);
    }
    sec.appendChild(grid);
    wrap.appendChild(sec);
  }
}

/* ---------- table ---------- */
const COLS = [
  ["priority", "Sev"], ["module", "Module"], ["line", "Line"], ["option", "Option"],
  ["scope", "Scope"], ["origin", "Origin"], ["level", "L"], ["blast", "Blast"],
  ["difficulty", "Diff"], ["qw", "Quick win"],
];
function sortVal(it, key) {
  switch (key) {
    case "priority": return priority(it);
    case "module": return it.module + String(it.line).padStart(6, "0");
    case "line": return it.line;
    case "option": return it.option + it.value;
    case "scope": return it.scope;
    case "origin": return it.origin;
    case "level": return it.level === null ? 99 : it.level;
    case "blast": return it.blast;
    case "difficulty": return it.ann ? { S: 0, M: 1, L: 2 }[it.ann.difficulty] : 3;
    case "qw": return isQuickWin(it) ? 0 : 1;
    default: return 0;
  }
}
function renderTable(items) {
  const thead = document.getElementById("thead");
  thead.textContent = "";
  for (const [key, label] of COLS) {
    const th = el("th", "", label + " ");
    if (state.sortKey === key) {
      th.appendChild(el("span", "arr", state.sortDir > 0 ? "▲" : "▼"));
      th.setAttribute("aria-sort", state.sortDir > 0 ? "ascending" : "descending");
    }
    th.addEventListener("click", () => {
      if (state.sortKey === key) state.sortDir = -state.sortDir;
      else { state.sortKey = key; state.sortDir = key === "priority" || key === "blast" ? -1 : 1; }
      render();
    });
    thead.appendChild(th);
  }
  const rows = [...items].sort((a, b) => {
    const va = sortVal(a, state.sortKey), vb = sortVal(b, state.sortKey);
    return (va < vb ? -1 : va > vb ? 1 : 0) * state.sortDir;
  });
  const tbody = document.getElementById("tbody");
  tbody.textContent = "";
  document.getElementById("tempty").style.display = rows.length ? "none" : "block";
  for (const it of rows) {
    const tr = el("tr", "row" + (state.open.has(it.k) ? " open" : ""));
    const tdSev = el("td");
    const sc = el("span", "sevchip");
    const d = el("span", "dot"); d.style.background = SEVCOLOR[it.sev];
    sc.appendChild(d); sc.appendChild(document.createTextNode(it.sev));
    tdSev.appendChild(sc);
    tr.appendChild(tdSev);
    const tdMod = el("td");
    tdMod.appendChild(el("div", "mod", it.name));
    if (it.decl) tdMod.appendChild(el("div", "decl", it.decl));
    tr.appendChild(tdMod);
    const tdLine = el("td", "num", String(it.line)); tr.appendChild(tdLine);
    const tdOpt = el("td");
    const oc = el("code", "", it.option === "sorry" ? "sorry" : it.option.split(".").pop() + " " + it.value);
    tdOpt.appendChild(oc);
    tr.appendChild(tdOpt);
    tr.appendChild(el("td", "", it.scope));
    tr.appendChild(el("td", "", it.origin));
    tr.appendChild(el("td", "num", lvlLabel(it.level)));
    tr.appendChild(el("td", "num", String(it.blast)));
    tr.appendChild(el("td", "", it.ann ? it.ann.difficulty : "?"));
    tr.appendChild(el("td", it.ann && it.ann.test_now ? "qw" : "", it.ann && it.ann.test_now ? "⚡ yes" : ""));
    tr.addEventListener("click", () => {
      if (state.open.has(it.k)) state.open.delete(it.k); else state.open.add(it.k);
      render();
    });
    tbody.appendChild(tr);
    if (state.open.has(it.k)) tbody.appendChild(detailRow(it));
  }
}
function detailRow(it) {
  const tr = el("tr", "detail");
  const td = el("td");
  td.colSpan = COLS.length;
  const g = el("div", "dgrid");
  const add = (label, node) => { g.appendChild(el("div", "dl", label)); g.appendChild(node); };
  const loc = el("div");
  const a = el("a", "", it.path + ":" + it.line);
  a.href = DATA.meta.repoUrl + "/" + it.path + "#L" + it.line;
  a.target = "_blank"; a.rel = "noopener";
  loc.appendChild(a);
  add("Location", loc);
  if (it.ann) {
    add("Cause", el("div", "", CAUSE_LABEL[it.ann.cause] || it.ann.cause));
    add("Why it exists", el("div", "", it.ann.reason));
    add("How to fix", el("div", "", it.ann.fix));
    const meta = el("div");
    meta.appendChild(el("span", "chip", "difficulty " + it.ann.difficulty));
    if (it.ann.test_now) meta.appendChild(el("span", "chip", "⚡ test removal now"));
    add("Effort", meta);
    if (it.ann.depends_on && it.ann.depends_on.length) {
      const dep = el("div");
      for (const m of it.ann.depends_on) {
        const chip = el("span", "chip", m.split(".").pop());
        chip.style.cursor = "pointer";
        chip.addEventListener("click", e => { e.stopPropagation(); state.module = m; render(); });
        dep.appendChild(chip);
      }
      add("Fix first", dep);
    }
  } else {
    add("Analysis", el("div", "unann", "Not yet annotated — re-run the annotation pass."));
  }
  const ctx = el("div");
  const pre = el("pre", "", it.context);
  ctx.appendChild(pre);
  add("Context", ctx);
  add("Key", el("code", "", it.k));
  td.appendChild(g);
  tr.appendChild(td);
  return tr;
}

/* ---------- filters ---------- */
function fillSelect(id, label, values, fmt) {
  const s = document.getElementById(id);
  s.textContent = "";
  const o0 = el("option", "", label);
  o0.value = "";
  s.appendChild(o0);
  for (const v of values) {
    const o = el("option", "", fmt ? fmt(v) : v);
    o.value = v;
    s.appendChild(o);
  }
}
function initFilters() {
  fillSelect("fgroup", "option: all",
    [...new Set(ITEMS.map(i => i.group))].sort());
  fillSelect("fsev", "severity: all", SEV);
  fillSelect("fscope", "scope: all", ["file", "scoped", "tactic"],
    v => v === "file" ? "file-level" : v === "scoped" ? "scoped (in)" : "tactic (erw/change)");
  fillSelect("forigin", "origin: all", ["bump", "port"], v => v === "bump" ? "bump-added" : "pre-existing (port)");
  fillSelect("flevel", "level: all",
    [...new Set(ITEMS.map(i => lvlLabel(i.level)))]
      .sort((a, b) => (a === "–") - (b === "–") || Number(a) - Number(b)),
    v => v === "–" ? "no level (erw / change / linter only)" : "level " + v);
  const on = (id, ev, fn) => document.getElementById(id).addEventListener(ev, fn);
  on("q", "input", e => { state.q = e.target.value; render(); });
  on("fgroup", "change", e => { state.group = e.target.value; render(); });
  on("fsev", "change", e => { state.sev = e.target.value; render(); });
  on("fscope", "change", e => { state.scope = e.target.value; render(); });
  on("forigin", "change", e => { state.origin = e.target.value; render(); });
  on("flevel", "change", e => { state.level = e.target.value; render(); });
  on("fqw", "change", e => { state.qw = e.target.checked; render(); });
  on("fclear", "click", () => {
    Object.assign(state, { q: "", group: "", sev: "", scope: "", origin: "", level: "", qw: false, module: "" });
    document.getElementById("q").value = "";
    for (const id of ["fgroup", "fsev", "fscope", "forigin", "flevel"]) document.getElementById(id).value = "";
    document.getElementById("fqw").checked = false;
    render();
  });
}

function renderTrend() {
  const ms = (DATA.roadmap && DATA.roadmap.milestone_counts) || [];
  const card = document.getElementById("trendcard");
  if (!ms.length) { card.style.display = "none"; return; }
  const tbl = document.getElementById("trend");
  tbl.textContent = "";
  const head = el("tr");
  for (const h of ["milestone", "date", "set_options", "file-level", "erw", "sorry"]) {
    const th = el("th", "", h);
    th.style.cursor = "default";
    head.appendChild(th);
  }
  tbl.appendChild(head);
  ms.forEach((m, k) => {
    const prev = k ? ms[k - 1] : null;
    const tr = el("tr");
    const name = el("td");
    name.appendChild(el("div", "mod", m.label));
    if (m.note) name.appendChild(el("div", "decl", m.note));
    if (m.unavailable) {
      const w = el("div", "decl", "not computable here: " + m.unavailable);
      w.style.color = "var(--sev-serious)";
      name.appendChild(w);
    }
    tr.appendChild(name);
    tr.appendChild(el("td", "", m.date || ""));
    for (const key of ["set_options", "file_level", "erw", "sorry"]) {
      if (m.unavailable) { tr.appendChild(el("td", "num", "—")); continue; }
      const td = el("td", "num", String(m[key]));
      if (prev && !prev.unavailable) {
        const d = m[key] - prev[key];
        if (d !== 0) {
          const s = el("span", "chip", (d > 0 ? "+" : "") + d);
          // only a fall in file-level is unambiguously good; the raw total is not
          if (key === "file_level") s.style.color = d < 0 ? "var(--good)" : "var(--sev-serious)";
          td.appendChild(document.createTextNode(" "));
          td.appendChild(s);
        }
      }
      tr.appendChild(td);
    }
    tbl.appendChild(tr);
  });
}

function render() {
  const items = filtered();
  const parts = [];
  if (state.module) parts.push("module " + state.module.replace("CFT.", ""));
  document.getElementById("fcount").textContent =
    items.length + " / " + ITEMS.length + " items" + (parts.length ? " · " + parts.join(", ") : "");
  renderLevelChart(items);
  renderOptChart(items);
  renderFixOrder(items);
  renderTable(items);
}

renderTiles();
renderTrend();
initFilters();
render();
document.getElementById("foot").textContent =
  "Levels: 0 = imports no set_option-carrying file (fix first); a file's level is 1 + max level of "
  + "its debt-carrying imports. Blast = number of CFT modules that transitively import the file. "
  + "set_option does not propagate through imports — the ordering matters because the defeq pathology "
  + "originates in upstream definitions. Baseline " + DATA.meta.baseline + " = pre-bump merge. "
  + "Severity: critical = sorry, high = file-level respectTransparency (+ the strict-opt-in trap), "
  + "medium = scoped transparency / large heartbeats, low = small heartbeats, recursion depth, "
  + "linter suppressions, and erw defeq bridges (tracked per rewrite); soft = change sites — "
  + "recommended cleanup, not strict debt, excluded from the strict total.";
</script>
</body>
</html>
"""


if __name__ == "__main__":
    main()
