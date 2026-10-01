#!/usr/bin/env python3
"""Sorry census and gate.

WHY THIS EXISTS. A module containing `sorry` builds, so the cheapest way to make a module "green" is to hole
the proof out; nothing else in the toolchain counts sorries (the build warning that would is exempted by the
port gate, see port_gate_check.py cmd_warnings). Without this check the reward gradient points straight at
gutting the library. Written for the Mathlib master bump (`bump_status.py`, `bump-gate.sh`); the port keeps it
as its sorry gate under Edison's rule of 2026-09-30 (ff-core's convention), reviewed and hardened the same day.

POLICY
  bare `sorry`                        never, anywhere
  `admit`, `stop`, `sorryAx`          never (they ARE `sorry`: core macros / the axiom `sorry` elaborates to; a
                                      tag does not license them -- a hole is spelled `sorry`). `admit` and `stop`
                                      are also legal identifiers (`def stop : Nat`, a binder `(stop : Nat)`,
                                      `r.stop`), so they count only in TACTIC position: after `by`, `;`, `·`,
                                      `<;>`, `|`, `=>`, `first`/`try`/`repeat`/`focus`/`all_goals`/`any_goals`/
                                      `classical`/`with_reducible`/`with_unfolding_all`/
                                      `iterate N`, at the start of a line or after the period bullet `. `;
                                      `sorryAx` counts anywhere, `!sorry` and `!sorryAx` too. A
                                      spelling the census misses in a changed file is caught by its build
                                      warning (port_gate_check.py cmd_warnings).
  `axiom` declaration                 never, anywhere on a line (`open X in axiom`, `set_option .. in axiom`,
                                      `unsafe axiom` are caught; `Foo.axiom` and `«axiom»` are identifiers)
  symlinks under CFT/                 never (nor CFT or CFT.lean itself): lake follows a symlinked directory
                                      (`CFT/Extra -> ../Extra` builds `CFT.Extra.*`, measured 2026-09-30), rglob
                                      lists the link without descending and port-gate.sh's changed-file list
                                      drops it (`[[ -f ]]`), so a module behind it is built and never censused,
                                      warning-checked or sigdiff'ed; modules are plain files
  `{` inside a string literal         never under CFT/ (counted as a hole, `[string{]`): an interpolated string
                                      embeds CODE between the braces -- `s!"{..}"`, and with NO adjacent `!` also
                                      `s! "..."`, `throwError "..."`, `dbg_trace "..."`, `trace[..] "..."`,
                                      `println! "..."` and whatever else a package declares as taking an
                                      interpolatedStr -- and a literal or comment token inside them (`{"--"}`,
                                      `{«a"b»}`, `{1 -- "`, `{1 /- " -/}`, `{r#"a"b"#}`) desynced this scanner for
                                      the rest of the file: an `axiom` behind one passed --check (third review,
                                      2026-09-30). Refusing the brace at the first `{` -- before anything the brace
                                      content could do to the lexer -- closes the class without re-implementing
                                      Lean's term parser. The tree's 21 code-position string literals are
                                      `notation` names without braces; a mathematics library needs no
                                      interpolation. Notation names must not contain a brace either.
  `sorry -- proof: <task-id>`         a substantive proof deferred to a follow-up task filed in the SAME
                                      contribution: the task must exist under tasks/, be `status: open`,
                                      name the module as a whole token (dotted or as a path) in its
                                      title/summary/description, not be a slab finalize (that task BLOCKS on
                                      tracked sorries; it can never fill one), have `depends_on: []` (a fill
                                      task must be dispatchable at once: depending on a later slab's task stalls
                                      the hole, on a later finalize closes a cycle through the finalize chain,
                                      since every finalize N depends on N-1), and must NOT already exist at
                                      the merge base (`--base`, default $PORT_GATE_BASE as exported by
                                      port-gate.sh, else `git merge-base HEAD port/cft`) -- unless a `proof:`
                                      sorry already pointed at it there (a hole carried across contributions
                                      until its task is dispatched). Tracked, never counted as licensed. It
                                      may live on port/cft but never enters a slab PR: every slab finalize
                                      blocks until `--tracked-json` prints `[]`.
  `sorry -- BUMP: <why> (<task-id>)`  RETIRED for the port (2026-09-30): the bump form only checked that the
                                      task existed -- not that it is open or about this module -- and neither
                                      PORT_STANDARD rule 5 nor the agent prompts name it. Any occurrence fails
                                      the gate; write `sorry -- proof: <task-id>`.
  any other tagged sorry              allowed only where the baseline records one for that module
  the baseline itself                 FROZEN against the merge base: a contribution may only REMOVE an entry,
                                      and only when the module's sorry count really fell (a `cited` ->
                                      `proof:` retag is not a discharge; an entry whose module is not in the
                                      tree yet is reserved for that module's slab). `--discharge MODULE TAG`
                                      makes exactly that edit and applies the same test first (the module must
                                      hold fewer holes of ANY tag than at the merge base, so a contribution that
                                      proves the licensed sorry and adds a `proof:` hole in the same module is
                                      refused here, not later at --check); `--update` refuses to add or
                                      increase an entry without `--allow-add` (operator only).

Why the merge base: tend merges a tasks/-only diff WITHOUT running this gate, so a task that some worker's
earlier worktree could close must never be the one a new tracked sorry names; and the baseline file lives in
the tree, so comparing the tree with the file alone lets `--update` or a hand edit launder a new hole into it.

The scanner follows Lean's lexer for every token kind that can hide code from a naive scan (2026-09-30 reviews):
nested block comments; string literals, raw (`r#"..."#`) and interpolated (`s!"{"--"}"`, `s!"{'"'}"` -- the code
between `{` and `}` may hold nested string and char literals); char literals (`'"'`, `'-'`, `'\\n'`); and guillemet
identifiers (`«a/-b»`, `«a--b»`, `«a"b»` are ONE name each, not a comment or string opener). Each was a
demonstrated bypass: a shim such as `def «x/-» := 0` made everything after it invisible to the census, and an
`axiom` placed there has no build warning at all.

The baseline is keyed by (module, tag), NOT by line number: repairs move lines around constantly and a
line-keyed baseline would false-positive on every contribution. Two licensed sorries in the same module with
the same tag are recorded as a count.

    sorry_check.py --check                 # gate mode, exit 1 on violation (port-gate.sh runs this)
    sorry_check.py --discharge MODULE TAG  # remove ONE licensed entry after its sorry is proved (the only
                                           #   baseline edit a worker makes; refuses unless the module lost a hole)
    sorry_check.py --tracked-json          # the `proof:` (and any retired BUMP:) holes as JSON; `[]` if none
    sorry_check.py --list                  # show the current census
    sorry_check.py --update [--allow-add]  # operator: regenerate the baseline (keeps entries whose module is
                                           #   not in the tree; refuses to add without --allow-add)
"""

from __future__ import annotations

import argparse
import json
import os
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
BASELINE_DEFAULT = ROOT / "scripts" / "sorry-baseline.json"
TASKS_DIR = ROOT / "tasks"
LEAN_PATHSPEC = ("CFT", "CFT.lean")

# `sorry` as a token, not as a prefix of `sorryAx` or a suffix of `my_sorry`.
# The optional `!` is Lean's prefix `Bool.not` (`notation "!" b:40`) applied to the hole (`def b : Bool := !sorry`
# builds and warns like `sorry`); the lookbehind still keeps `get!sorry` out (at the `!` it sees `t`, at the `s` it
# sees `!`), so only an operator-position bang matches (third review, 2026-09-30).
SORRY = re.compile(r"(?<![A-Za-z0-9_'!?.])!?sorry(?![A-Za-z0-9_'!?])")
# Lean core spells the same hole three more ways, and each builds and warns exactly like `sorry`: `admit` (a
# core macro for the tactic `sorry`), `stop` (`repeat sorry`) and `sorryAx`, the axiom `sorry` elaborates to
# (usable directly as a term, also as `_root_.sorryAx`, so `.` may precede it). A census that sees only the
# token `sorry` reports `0 bare` on all three (measured 2026-09-30). They are counted as BARE whatever comment
# follows. Unlike `sorry`, `admit` and `stop` are NOT reserved words: `def stop : Nat := 3`, a binder
# `(stop : Nat)`, `r.stop` all compile (measured 2026-09-30 on v4.35.0-rc3), so matching the bare word failed
# sorry-free code as "4 bare". They count only in TACTIC position: preceded (after optional whitespace) by the
# start of the code, `by`, `;`, the bullet `·`, `<;>`, `|`, `=>`, or a combinator (`first`, `try`, `repeat`,
# `focus`, `all_goals`, `any_goals`, `classical`, `with_reducible`, `with_unfolding_all`, `iterate N`), or after the ASCII period bullet at the start of a line (`. admit`, Lean's alternative to `·`).
# A spelling this misses (`(admit)`, `then admit` -- not added: `if c then stop else start` with an identifier
# `stop` would be a false positive) still warns
# at build time and port_gate_check.py cmd_warnings fails a changed file whose sorry warning the census cannot
# account for. At the START of a line the word is a tactic unless what follows reads as a term or a binder
# (`stop : Nat` as a structure field, `stop = start := h.symm` on a continuation line, `stop⟩`, `stop + 1`,
# `stop.succ`); `<;>`, `;`, `)` or a following tactic word keep it a tactic. Residual: an identifier `stop`
# APPLIED at line start (`stop x`) reads as the tactic followed by another -- rename the binder. `sorryAx` is
# a term and a constant name: anywhere.
SORRY_ALIAS = re.compile(
    r"(?:\bby|;|·|<;>|\||=>|\b(?:first|try|repeat|focus|all_goals|any_goals|classical|with_reducible"
    r"|with_unfolding_all|iterate\s+\d+))"
    r"\s*(?P<alias>admit|stop)(?![A-Za-z0-9_'!?])"
    r"|^\s*(?P<alias0>admit|stop)(?![A-Za-z0-9_'!?])(?!\s*(?:[:=+*/,.⟩→↦∘×∈∉≤≥≠>∣•⁻^∧∨↔¬∀∃\-]|<(?!;>)))"
    r"|^\s*\.\s+(?P<alias3>admit|stop)(?![A-Za-z0-9_'!?])"
    r"|(?<![A-Za-z0-9_'!?])!?(?P<alias2>sorryAx)(?![A-Za-z0-9_'!?])")
# `axiom` as a keyword token anywhere in the CODE part of a line. Anchoring it at line start after the
# modifiers let `open Nat in axiom foo : False`, `set_option ... in axiom ...`, `variable ... in axiom ...`
# and `unsafe axiom ...` through as "0 axioms" (2026-09-30 review): Lean's `cmd in cmd` combinator accepts
# any command and lake emits no warning for a user axiom. `axiom` is a reserved word, so any occurrence
# outside comments and strings that is not a dotted-name component (`Foo.axiom`) or a guillemet identifier
# («axiom») is a declaration.
AXIOM = re.compile(r"(?:^|[^A-Za-z0-9_'!?.«])axiom(?![A-Za-z0-9_'!?»])")
# The tag is whatever the trailing `--` comment says, normalized to its first word: `-- cited: Serre LF VII`
# -> `cited`. `-- BUMP: ... (task-id)` keeps its task id separately (retired; reported, always a failure).
BUMP_TAG = re.compile(r"--\s*BUMP:\s*.*?\(([^)]+)\)")
# `sorry -- proof: <task-id>` (ff-core convention): the id is the first word after the colon.
PROOF_TAG = re.compile(r"--\s*proof:\s*([A-Za-z0-9][A-Za-z0-9_.-]*)")
TAG_WORD = re.compile(r"--\s*([A-Za-z][A-Za-z-]*)")
TRACKED_TAGS = ("BUMP", "proof")

_IDENT = frozenset("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_'!?.")
_RAW_OPEN = re.compile(r'r#*"')


def _ident_char(c: str) -> bool:
    """Could `c` end an identifier (so that a following `'` is a prime and `r"` is not a raw string)? The ASCII
    identifier characters plus any Unicode letter, digit or subscript (`α'`, `h₁'`)."""
    return c in _IDENT or c.isalnum()


def _skip_char(text: str, i: int) -> int:
    """`i` is at a `'` that is NOT an identifier's prime; the index just past the closing `'` of the char literal
    starting here (`'a'`, `'"'`, `'-'`, `'\\n'`, `'\\x22'`, `'\\u{1F600}'`), or -1 when no char literal does."""
    n = len(text)
    if i + 2 < n and text[i + 1] == "\\":
        k = text.find("'", i + 3)
        return k + 1 if 0 <= k <= i + 12 else -1
    if i + 2 < n and text[i + 2] == "'" and text[i + 1] not in "'\n":
        return i + 3
    return -1


def _skip_string(text: str, i: int, found: list | None = None) -> int:
    """`i` is at the opening `"` of a string literal (or at the `r` of a raw `r#"..."#`);
    return the index just past its closing quote (`len(text)` if unterminated).

    An interpolated string (`s!"..."`, `m!"..."`: an identifier, `!`, `"`) embeds CODE between `{` and `}`, and
    that code may hold string and char literals of its own: in `s!"{"--"}"` or `s!"{'"'}"` the inner quote is
    not the closing one. Ending the string there exposed `--` as a line comment, or swallowed real code up to
    the next `"` in the file (2026-09-30 reviews). A plain `!` before a string (`!"x".isEmpty`) is not one.

    `found`, when given, receives the offset of every `{` met inside a string body (plain, interpolated or raw):
    the census refuses them all (POLICY). Interpolation openers with no adjacent `!` (`s! "..."`, `throwError`,
    `dbg_trace`, `trace[..]`) are lexed here as PLAIN strings, and the brace content of a real interpolation is
    lexed only for { } " ' -- both are wrong in general and both are harmless once the first `{` is a failure
    (third review, 2026-09-30).
    """
    n = len(text)
    if text[i] == "r":                       # raw string: no escapes; closed by `"` + the same number of `#`
        j = i + 1
        while j < n and text[j] == "#":
            j += 1
        close = '"' + "#" * (j - i - 1)
        k = text.find(close, j + 1)
        end = n if k < 0 else k + len(close)
        b = text.find("{", j + 1, end)
        if found is not None and b >= 0:
            found.append(b)
        return end
    interpolated = i >= 2 and text[i - 1] == "!" and _ident_char(text[i - 2])
    j, depth = i + 1, 0
    while j < n:
        c = text[j]
        if depth == 0:
            if c == "\\":
                j += 2
            elif c == '"':
                return j + 1
            elif c == "{":
                if found is not None:
                    found.append(j)          # refused whatever the string is (POLICY: `{` inside a string literal)
                if interpolated:
                    depth = 1
                j += 1
            else:
                j += 1
        else:                                # inside `{...}`: code, possibly with literals of its own
            if c == "{":
                depth, j = depth + 1, j + 1
            elif c == "}":
                depth, j = depth - 1, j + 1
            elif c == '"':
                j = _skip_string(text, j, found)
            elif c == "'" and not _ident_char(text[j - 1]) and _skip_char(text, j) > 0:
                j = _skip_char(text, j)
            else:
                j += 1
    return n


def strip_comments(text: str, found: list | None = None, *, keep_literals: bool = False) -> str:
    """Blank out Lean comments AND string-literal contents, preserving line structure and column offsets.

    Lean block comments nest, so a depth counter is required -- a regex for `/-.*?-/` would end the outer
    comment at the first inner `-/` and expose commented-out code as live. Characters are replaced with
    spaces rather than deleted so that line numbers and columns survive for error reporting.

    String literals are blanked too: `"--"` is not a line comment and `"/-"` is not a block-comment opener
    (a `"/-"` treated as one would blank the REST OF THE FILE and hide every sorry after it), and a `"sorry"`
    message is not a hole. So are char literals (`'"'` must not open a string, `'-'` not a comment) and
    guillemet identifiers (`«a/-b»`, `«a--b»`, `«a"b»`: one name each, up to the closing `»`); interpolated
    strings are skipped with their embedded code (see _skip_string).

    `keep_literals=True` (for scripts/port_gate_check.py `sig_items`, which reads statements and must see a
    string or char literal that a statement contains) still skips literals and guillemet identifiers as units --
    so their content can neither open nor close a comment -- but leaves their text in place; only comments are
    blanked. Column offsets are the same in both modes, so the two views line up character for character.
    """
    out = list(text)
    i, n, depth = 0, len(text), 0
    while i < n:
        if depth == 0 and (text[i] == '"' or _RAW_OPEN.match(text, i) and (i == 0 or not _ident_char(text[i - 1]))):
            j = _skip_string(text, i, found)
            for k in range(i, j if not keep_literals else i):
                if text[k] != "\n":
                    out[k] = " "
            i = j
        elif depth == 0 and text[i] == "'" and (i == 0 or not _ident_char(text[i - 1])) and _skip_char(text, i) > 0:
            # A char literal (`'"'`, `'\"'`, `'-'`, `'/'`): its content must not open a string or a comment.
            j = _skip_char(text, i)
            for k in range(i, j if not keep_literals else i):
                out[k] = " "
            i = j
        elif depth == 0 and text[i] == "«":
            # Guillemet identifier `«...»`: Lean's lexer takes EVERYTHING up to the closing `»` as one name, so
            # `«a/-b»`, `«a--b»` and `«a"b»` are identifiers, not a comment opener, a line comment or a string.
            # Blank the whole span (read as code, `def «shim/-» := 0` hid the rest of the file, 2026-09-30).
            k = text.find("»", i + 1)
            j = n if k < 0 else k + 1
            for k in range(i, j if not keep_literals else i):
                if text[k] != "\n":
                    out[k] = " "
            i = j
        elif depth == 0 and text.startswith("/-", i):
            depth = 1
            out[i] = out[i + 1] = " "
            i += 2
        elif depth > 0:
            if text.startswith("/-", i):
                depth += 1
                out[i] = out[i + 1] = " "
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                out[i] = out[i + 1] = " "
                i += 2
            else:
                if text[i] != "\n":
                    out[i] = " "
                i += 1
        elif text.startswith("--", i):
            # Line comment: LEFT INTACT on purpose. The tag that licenses a sorry lives here
            # (`sorry -- cited: ...`), so it has to survive. Callers must split each line at `--` and search
            # for the token only in the code part -- CFT's prose discusses "sorry" constantly ("proved
            # sorry-free", "the tagged sorry"), and counting those would report 53 sorries where there are 7.
            while i < n and text[i] != "\n":
                i += 1
        else:
            i += 1
    return "".join(out)


def split_code_comment(line: str) -> tuple[str, str]:
    """`foo := sorry -- cited: X` -> (`foo := sorry `, `-- cited: X`)."""
    idx = line.find("--")
    return (line, "") if idx < 0 else (line[:idx], line[idx:])


def scan_source(text: str) -> tuple[list[dict], list[dict]]:
    """Every hole and every axiom in one Lean source: ([{line, tag, task, text[, alias]}], [{line, text}])."""
    holes: list[dict] = []
    axioms: list[dict] = []
    braces: list[int] = []
    stripped = strip_comments(text, braces)
    if braces:
        raw_lines = text.split("\n")
        for off in braces:
            line_no = text.count("\n", 0, off) + 1
            holes.append({"line": line_no, "tag": "", "task": None, "alias": "string{",
                          "text": raw_lines[line_no - 1].strip()[:160]})
    # `\n` only: str.splitlines() also breaks at U+2028/U+2029, NEL, a lone CR, FF and VT, so a line comment holding
    # one was cut and its tail censused as code -- a false `bare sorry` with shifted line numbers (third review).
    for line_no, line in enumerate(stripped.split("\n"), start=1):
        code, comment = split_code_comment(line)
        shown = line.strip()[:160]
        if AXIOM.search(code):
            axioms.append({"line": line_no, "text": shown})
        for _ in SORRY.finditer(code):
            bump = BUMP_TAG.search(comment)
            proof = PROOF_TAG.search(comment)
            if bump:
                tag, task = "BUMP", bump.group(1).strip()
            elif proof:
                tag, task = "proof", proof.group(1).strip()
            else:
                tw = TAG_WORD.search(comment)
                tag, task = (tw.group(1) if tw else ""), None
            holes.append({"line": line_no, "tag": tag, "task": task, "text": shown})
        for m in SORRY_ALIAS.finditer(code):
            holes.append({"line": line_no, "tag": "", "task": None,
                          "alias": m.group("alias") or m.group("alias0") or m.group("alias3") or m.group("alias2"),
                          "text": shown})
    holes.sort(key=lambda h: h["line"])
    return holes, axioms


def lean_files() -> list[pathlib.Path]:
    files = sorted((ROOT / "CFT").rglob("*.lean"))
    if (ROOT / "CFT.lean").exists():
        files.append(ROOT / "CFT.lean")
    return files


def module_of(rel: str) -> str:
    return rel[:-5].replace("/", ".")


def module_path(module: str) -> str:
    return module.replace(".", "/") + ".lean"


def census() -> tuple[dict[str, int], list[dict], list[dict]]:
    """Returns (counts keyed `module\ttag`, every occurrence, axiom violations)."""
    counts: dict[str, int] = {}
    occurrences: list[dict] = []
    axioms: list[dict] = []
    for f in lean_files():
        rel = f.relative_to(ROOT).as_posix()
        module = module_of(rel)
        # bytes -> str without newline translation (a lone CR is whitespace to Lean, not a line break; third review)
        holes, axs = scan_source(f.read_bytes().decode("utf-8", errors="replace"))
        for a in axs:
            axioms.append({"module": module, "file": rel, **a})
        for h in holes:
            occurrences.append({"module": module, "file": rel, **h})
            if h["tag"] not in TRACKED_TAGS:   # tracked holes are not licensed debt (aliases count as bare)
                key = f"{module}\t{h['tag']}"
                counts[key] = counts.get(key, 0) + 1
    return counts, occurrences, axioms


def known_task_ids() -> set[str]:
    if not TASKS_DIR.is_dir():
        return set()
    return {p.stem for p in TASKS_DIR.glob("*.yaml")}


_STATUS_RE = re.compile(r"^status:\s*[\"']?([A-Za-z]+)", re.M)


def open_task_ids() -> set[str]:
    """Tasks under tasks/ whose `status:` is `open` (a tracked sorry may only point at one of these)."""
    out: set[str] = set()
    if not TASKS_DIR.is_dir():
        return out
    for p in TASKS_DIR.glob("*.yaml"):
        try:
            m = _STATUS_RE.search(p.read_text(encoding="utf-8", errors="replace"))
        except OSError:
            continue
        if m and m.group(1) == "open":
            out.add(p.stem)
    return out


def task_depends_on(task_text: str) -> list:
    """The task's `depends_on` list ([] when absent or the file is not parseable YAML -- then
    `port_gate_check.py tasks` fails the gate anyway)."""
    try:
        import yaml
        d = yaml.safe_load(task_text)
        return list(d.get("depends_on") or []) if isinstance(d, dict) else []
    except Exception:
        return []


def mentions_module(task_text: str, module: str, rel: str) -> bool:
    """The task names the module as a whole token (dotted or as a path) in title/summary/description.

    Whole token: `CFT.Cup.DiagonalDifferential` must not be satisfied by `CFT.Cup.DiagonalDifferentialPos` (a
    real module pair), nor `CFT.Foundations` by `CFT.Foundations.Annihilation`. Notes do not count: a session
    log mentioning the module in passing is not a task ABOUT the hole. Falls back to the whole text when the
    file is not parseable YAML (then `port_gate_check.py tasks` fails the gate anyway).
    """
    fields = task_text
    try:
        import yaml  # PyYAML is in the tend environment; port_gate_check.py relies on it too
        d = yaml.safe_load(task_text)
        if isinstance(d, dict):
            fields = "\n".join(str(d.get(k) or "") for k in ("title", "summary", "description"))
    except Exception:
        pass
    dotted = re.compile(r"(?<![A-Za-z0-9_.])" + re.escape(module) + r"(?![A-Za-z0-9_]|\.[A-Za-z0-9_])")
    return bool(dotted.search(fields)) or rel in fields


# ---------------------------------------------------------------- git: the merge base this contribution is charged against
def _git(*args: str) -> tuple[int, str]:
    """(exit code, stdout) of `git <args>` run at ROOT; (127, "") when git is absent."""
    try:
        r = subprocess.run(["git", *args], cwd=ROOT, capture_output=True)
    except OSError:
        return 127, ""
    return r.returncode, r.stdout.decode("utf-8", errors="replace")   # no newline translation (see census)


def git_show(rev: str, path: str) -> str | None:
    """Contents of `path` at `rev`, or None when the path does not exist there (or git cannot answer)."""
    rc, out = _git("show", f"{rev}:{path}")
    return out if rc == 0 else None


def contribution_base(explicit: str) -> tuple[str | None, str | None]:
    """(commit this contribution is charged against, error).

    `explicit` (from --base / $PORT_GATE_BASE, exported by port-gate.sh) must resolve, else `error` is set and
    the gate fails: a configured base that is wrong is a broken gate, not a hand run. Without it: the merge base
    with the integration branch (PORT_TARGET_BRANCH, default port/cft), then main. (None, None) outside a git
    checkout or without those refs: the base-dependent rules are then undecidable and skipped with a NOTE.
    """
    if explicit:
        rc, out = _git("rev-parse", "--verify", "--quiet", f"{explicit}^{{commit}}")
        if rc != 0 or not out.strip():
            return None, f"--base {explicit!r} is not a commit in this repository"
        return out.strip(), None
    for ref in (os.environ.get("PORT_TARGET_BRANCH", "port/cft"), "main"):
        rc, out = _git("merge-base", "HEAD", ref)
        if rc == 0 and out.strip():
            return out.strip(), None
    return None, None


def proof_refs_at(base: str) -> dict[str, int] | None:
    """task id -> number of `sorry -- proof:` holes naming it in the Lean tree at `base` (read from git, never
    from the working tree, so a moved line or a renamed module is not mistaken for a new hole). None when git
    cannot answer (then nothing is grandfathered)."""
    rc, out = _git("grep", "-l", "-E", "-e", r"--[[:space:]]*proof:", base, "--", *LEAN_PATHSPEC)
    if rc == 1:
        return {}
    if rc != 0:
        return None
    refs: dict[str, int] = {}
    for line in out.splitlines():
        path = line.split(":", 1)[1] if ":" in line else line
        src = git_show(base, path)
        if src is None:
            continue
        for h in scan_source(src)[0]:
            if h["tag"] == "proof" and h["task"]:
                refs[h["task"]] = refs.get(h["task"], 0) + 1
    return refs


def holes_at(base: str, module: str) -> int:
    """Number of holes (every tag, tracked and aliases included) in `module` at `base`; 0 if absent there."""
    src = git_show(base, module_path(module))
    return 0 if src is None else len(scan_source(src)[0])


def load_baseline(path: pathlib.Path) -> dict[str, int]:
    return json.loads(path.read_text(encoding="utf-8")).get("licensed", {})


def write_baseline(path: pathlib.Path, licensed: dict[str, int]) -> None:
    path.write_text(json.dumps({"licensed": licensed}, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--baseline", default=str(BASELINE_DEFAULT))
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--update", action="store_true")
    ap.add_argument("--allow-add", action="store_true",
                    help="operator only: let --update add or increase a baseline entry (the list is frozen otherwise)")
    ap.add_argument("--discharge", nargs=2, metavar=("MODULE", "TAG"),
                    help="remove ONE licensed entry (module, tag) from the baseline after its sorry is proved; "
                         "refuses if the sorry is still present, the module is not in the tree, or the module "
                         "holds no fewer holes (of any tag) than at the merge base. The only permitted baseline "
                         "edit during the port.")
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--tracked-json", action="store_true",
                    help="print the `proof:` tracked sorries (and any retired BUMP: hole) as JSON "
                         "(module, file, line, tag, task) and exit 0; `[]` when there are none")
    ap.add_argument("--base", default=os.environ.get("PORT_GATE_BASE", ""),
                    help="merge base of this contribution (default $PORT_GATE_BASE, set by port-gate.sh; else "
                         "`git merge-base HEAD port/cft`): a `proof:` task must be absent there unless the same "
                         "tracked sorry already named it there, and the baseline may only shrink against it")
    args = ap.parse_args()

    counts, occurrences, axioms = census()
    baseline_path = pathlib.Path(args.baseline)

    if args.list:
        for o in sorted(occurrences, key=lambda o: (o["file"], o["line"])):
            mark = f"[{o['alias']}] " if o.get("alias") else ""
            print(f"{o['tag'] or 'BARE':18} {o['file']}:{o['line']}  {mark}{o['text']}")
        print(f"total {len(occurrences)} sorries, {len(axioms)} axioms")

    if args.discharge:
        mod, tag = args.discharge
        key = f"{mod}\t{tag}"
        if not baseline_path.is_file():
            print(f"sorry discharge: no baseline at {baseline_path}")
            return 1
        lic = load_baseline(baseline_path)
        if key not in lic:
            print(f"sorry discharge REFUSED: no baseline entry for {mod} tag={tag}")
            return 1
        if not (ROOT / module_path(mod)).is_file():
            print(f"sorry discharge REFUSED: {module_path(mod)} is not in the tree -- that entry is reserved for "
                  "the slab that ports the module; leave it")
            return 1
        present = counts.get(key, 0)
        if present >= lic[key]:
            print(f"sorry discharge REFUSED: {mod} tag={tag} still has {present} sorr(y/ies) in the tree "
                  f"(baseline {lic[key]}) -- prove it first")
            return 1
        # Mirror --check's freeze rule EXACTLY before writing: after this edit the entry has dropped by `drop`
        # against the merge base, so the module must hold at least `drop` fewer holes OF ANY TAG than it did
        # there (tracked `proof:` holes and aliases included; a module absent at the base may only lose its
        # reserved entry when it arrives hole-free). Without this, a contribution that proved the licensed sorry
        # and added a `sorry -- proof:` hole in the same module was discharged here (the per-tag count fell) and
        # then failed --check with "restore the entry", while the task text promised --discharge refuses
        # anything the gate rejects (2026-09-30 review).
        base, err = contribution_base(args.base)
        if err:
            print(f"sorry discharge REFUSED: {err}")
            return 1
        if base is None:
            print("sorry discharge NOTE: no merge base (not a git checkout, or no port/cft / main ref) -- the "
                  "module's hole count is not compared with the base here (--check cannot compare it either)")
        else:
            try:
                baseline_rel = baseline_path.resolve().relative_to(ROOT).as_posix()
            except ValueError:
                baseline_rel = None
            base_text = git_show(base, baseline_rel) if baseline_rel else None
            base_lic: dict[str, int] = json.loads(base_text).get("licensed", {}) if base_text else {}
            drop = max(1, base_lic.get(key, lic[key]) - (lic[key] - 1))
            ht = sum(1 for o in occurrences if o["module"] == mod)
            at_base = git_show(base, module_path(mod)) is not None
            bt = holes_at(base, mod) if at_base else 0
            if (ht > bt - drop) if at_base else (ht != 0):
                print(f"sorry discharge REFUSED: {mod} holds {ht} hole(s) of any tag now and held {bt} at the merge "
                      f"base {base[:10]} -- the entry may only go once the module has LOST that sorry (baseline "
                      f"{base_lic.get(key, lic[key])} -> {lic[key] - 1} would need at most {bt - drop} hole(s) left); "
                      "retagging it, or adding a `sorry -- proof:` hole in the same module, is not a discharge -- a "
                      "new tracked hole here belongs in a separate contribution")
                return 1
        lic[key] -= 1
        if lic[key] == 0:
            del lic[key]
        write_baseline(baseline_path, lic)
        print(f"sorry baseline: discharged {mod} tag={tag}; {sum(lic.values())} licensed entries remain -> "
              f"{baseline_path}")
        return 0

    if args.update:
        old: dict[str, int] = load_baseline(baseline_path) if baseline_path.is_file() else {}
        new = dict(counts)
        # An entry whose module is not in the tree yet (still to be ported) is the operator's license, which
        # the census cannot see: keep it, so that a regeneration never drops a reserved entry.
        for k, v in old.items():
            if k not in new and not (ROOT / module_path(k.split("\t")[0])).is_file():
                new[k] = v
        added = sorted(k for k, v in new.items() if v > old.get(k, 0))
        if added and not args.allow_add:
            print(f"sorry baseline NOT updated: {len(added)} entr(y/ies) would be added or increased -- the "
                  "licensed list is frozen (PORT_STANDARD rule 5); a new hole must be a `sorry -- proof: <task-id>` "
                  "hole naming its task, not a baseline edit. Operator override: --allow-add.")
            for k in added[:20]:
                mod, tag = k.split("\t")
                print(f"  {mod}  tag={tag or 'BARE'}  {old.get(k, 0)} -> {new[k]}")
            return 1
        write_baseline(baseline_path, new)
        print(f"sorry baseline updated: {sum(new.values())} licensed sorries "
              f"in {len({k.split(chr(9))[0] for k in new})} modules -> {baseline_path}")

    if args.tracked_json:
        print(json.dumps([{k: o[k] for k in ("module", "file", "line", "tag", "task", "text")}
                          for o in occurrences if o["tag"] in TRACKED_TAGS], indent=1))
        return 0

    if args.check:
        ok = True
        if baseline_path.is_file():
            licensed = load_baseline(baseline_path)
        else:
            print(f"SORRY GATE FAIL: no baseline at {baseline_path}")
            return 1

        base, err = contribution_base(args.base)
        if err:
            print(f"SORRY GATE FAIL: {err}")
            return 1
        if base is None:
            print("SORRY GATE NOTE: no merge base (not a git checkout, or no port/cft / main ref) -- the "
                  "same-contribution rule for `proof:` tasks and the baseline freeze are not checked here")

        # Symlinks. lake follows a symlinked directory under CFT/ (measured 2026-09-30 with this lakefile's
        # `globs = ["CFT.+"]`: `CFT/Extra -> ../Extra` built `CFT.Extra.Cheat`), but rglob lists the link without
        # descending, and port-gate.sh's changed-file list drops it (`[[ -f ]]`): a module behind it is built and
        # never censused, warning-checked or sigdiff'ed. A symlinked file is read through, but its target lives
        # outside the tree the gate reasons about. Modules are plain files; the tree has no symlink today.
        links = [p for p in (ROOT / "CFT", ROOT / "CFT.lean") if p.is_symlink()]
        if (ROOT / "CFT").is_dir():
            links += sorted(p for p in (ROOT / "CFT").rglob("*") if p.is_symlink())
        if links:
            print(f"SORRY GATE FAIL: {len(links)} symlink(s) under CFT/ (or CFT / CFT.lean itself) -- lake follows "
                  "them, the census and port-gate.sh's changed-file list do not; modules are plain files:")
            for p in links[:20]:
                print(f"  {p.relative_to(ROOT).as_posix()} -> {os.readlink(p)}")
            ok = False

        braced = [o for o in occurrences if o.get("alias") == "string{"]
        if braced:
            print(f"SORRY GATE FAIL: {len(braced)} string literal(s) holding a brace under CFT/ -- never permitted: an "
                  "interpolated string (`s!\"..\"`; also `s! \"..\"`, `throwError`, `dbg_trace`, `trace[..]` with no "
                  "adjacent `!`) embeds code between its braces, and a literal or comment token there hides the rest "
                  "of the file from this census; a mathematics library needs no interpolation, and a `notation` name "
                  "must not contain a brace:")
            for o in braced[:20]:
                print(f"  {o['file']}:{o['line']}  {o['text']}")
            ok = False

        bare = [o for o in occurrences if not o["tag"] and o.get("alias") != "string{"]
        if bare:
            print(f"SORRY GATE FAIL: {len(bare)} bare `sorry` (no tag) -- never permitted"
                  + (" (`admit`, `stop` and `sorryAx` ARE `sorry`: spell the hole `sorry -- proof: <task-id>`)"
                     if any(o.get("alias") for o in bare) else "") + ":")
            for o in bare[:20]:
                print(f"  {o['file']}:{o['line']}  " + (f"[{o['alias']}]  " if o.get("alias") else "") + o["text"])
            ok = False

        if axioms:
            print(f"SORRY GATE FAIL: {len(axioms)} `axiom` declaration(s) -- never permitted:")
            for a in axioms[:20]:
                print(f"  {a['file']}:{a['line']}  {a['text']}")
            ok = False

        bumps = [o for o in occurrences if o["tag"] == "BUMP"]
        if bumps:
            print(f"SORRY GATE FAIL: {len(bumps)} legacy `sorry -- BUMP:` hole(s) -- that form is retired for the "
                  "port (it only checked that the task existed, not that it is open or about this module); "
                  "write `sorry -- proof: <task-id>` with the follow-up task filed in this contribution:")
            for o in bumps[:20]:
                print(f"  {o['file']}:{o['line']}  task={o['task']!r}  {o['text']}")
            ok = False

        ids = known_task_ids()
        open_ids = open_task_ids()
        head_refs: dict[str, int] = {}
        for o in occurrences:
            if o["tag"] == "proof" and o["task"]:
                head_refs[o["task"]] = head_refs.get(o["task"], 0) + 1
        base_refs = proof_refs_at(base) if (base and head_refs) else None

        def proof_problem(o) -> str | None:
            tid = o["task"] or ""
            if tid not in ids:
                return "missing"
            if tid not in open_ids:
                return "not open"
            if tid.endswith("-finalize"):
                # A slab finalize BLOCKS on tracked sorries; it can never be the task that fills one (it would
                # have to depend on itself, and tend rejects the cycle). File a fill task instead.
                return "names a slab finalize, not a fill task"
            # The task must be ABOUT this hole: it names the module (dotted or as a path) in its
            # title/summary/description. Pointing a `proof:` tag at some unrelated open task would otherwise
            # satisfy the letter of the rule.
            try:
                text = (TASKS_DIR / f"{tid}.yaml").read_text(encoding="utf-8", errors="replace")
            except OSError:
                return "unreadable"
            if not mentions_module(text, o["module"], o["file"]):
                return "does not name this module in title/summary/description"
            # A fill task must be dispatchable NOW. With `depends_on` on a later slab's task the hole blocks this
            # slab's finalize (which must add the task to its own depends_on) while the task waits for that
            # slab; a dependency on any later finalize closes a cycle through the finalize chain (every finalize
            # N depends on N-1), which `port_gate_check.py tasks` rejects, so the finalize cannot even commit
            # its remedy: a hole that is never filled and a PR that is never cut (2026-09-30 review).
            if task_depends_on(text):
                return "has depends_on (a fill task must be dispatchable at once: depends_on: [])"
            # "Filed in the same contribution", enforced (not just reviewed): the task must not exist at the
            # merge base. Every slab's finalize is open and lists all of its modules, and the four sorry-*
            # tasks name their modules, so without this a worker could point a new hole at any of them; and a
            # worker whose worktree predates this sorry could close a pre-existing task with a tasks/-only
            # diff, which tend merges WITHOUT running this gate, leaving port/cft with a hole pointing at a
            # closed task that fails every later contribution's gate. The one legitimate pre-existing target
            # is a task some tracked sorry ALREADY named at the base (a hole carried across contributions), and
            # only for as many holes as the base had (tree-wide, so a moved or renamed module still passes and
            # an ADDITIONAL hole pointed at an old task does not).
            if base is not None and base_refs is not None and head_refs.get(tid, 0) > base_refs.get(tid, 0) \
                    and git_show(base, f"tasks/{tid}.yaml") is not None:
                return (f"task pre-dates this contribution (exists at {base[:10]}; {base_refs.get(tid, 0)} tracked "
                        f"hole(s) named it there, {head_refs.get(tid, 0)} now)")
            return None

        bad_proof = [(o, proof_problem(o)) for o in occurrences if o["tag"] == "proof"]
        bad_proof = [(o, why) for o, why in bad_proof if why]
        if bad_proof:
            print(f"SORRY GATE FAIL: {len(bad_proof)} `sorry -- proof: <task-id>` whose task does not exist under "
                  "tasks/, is not `status: open`, is a slab finalize, does not name the module in its "
                  "title/summary/description, has a non-empty `depends_on`, or already existed before this "
                  "contribution -- file a NEW follow-up task in the same contribution (title 'Fill the sorry in "
                  "<Module>: <decl>'; `depends_on: []`; an actionable description: the statement, why it resisted, "
                  "what was tried, how to do it) and keep it open until the proof lands:")
            for o, why in bad_proof[:20]:
                print(f"  {o['file']}:{o['line']}  task={o['task']!r} ({why})  {o['text']}")
            ok = False

        grown = sorted(k for k, v in counts.items() if v > licensed.get(k, 0))
        if grown:
            print(f"SORRY GATE FAIL: {len(grown)} (module, tag) pair(s) gained sorries over the "
                  "baseline -- the licensed list is frozen; a new hole must be `sorry -- proof: <task-id>` with "
                  "its task filed in this contribution (PORT_STANDARD rule 5):")
            for k in grown[:20]:
                mod, tag = k.split("\t")
                print(f"  {mod}  tag={tag or 'BARE'}  {licensed.get(k, 0)} -> {counts[k]}")
            ok = False

        # The licensed list is FROZEN (PORT_STANDARD rule 5). `grown` only compares the tree with the baseline
        # FILE, and that file is in the tree: `--update` or a hand edit launders a new `cited` hole into it, and
        # retagging a licensed line as `sorry -- proof: ...` shrinks it with nothing discharged. So compare the
        # file with its version at the merge base: entries may only go away, and only when the module lost a hole.
        if base is not None:
            try:
                baseline_rel = baseline_path.resolve().relative_to(ROOT).as_posix()
            except ValueError:
                baseline_rel = None
            base_text = git_show(base, baseline_rel) if baseline_rel else None
            if base_text is None:
                print(f"SORRY GATE NOTE: no baseline at {base[:10]} -- baseline freeze vs the merge base not checked")
            else:
                base_licensed: dict[str, int] = json.loads(base_text).get("licensed", {})
                added = sorted(k for k, v in licensed.items() if v > base_licensed.get(k, 0))
                if added:
                    print(f"SORRY GATE FAIL: {len(added)} baseline entr(y/ies) added or increased vs the merge base "
                          f"{base[:10]} -- the licensed list is frozen; a new hole must be a `sorry -- proof: <task-id>` "
                          "hole with its task filed in this contribution, never a baseline edit:")
                    for k in added[:20]:
                        mod, tag = k.split("\t")
                        print(f"  {mod}  tag={tag or 'BARE'}  {base_licensed.get(k, 0)} -> {licensed[k]}")
                    ok = False
                head_total: dict[str, int] = {}
                for o in occurrences:
                    head_total[o["module"]] = head_total.get(o["module"], 0) + 1
                undischarged = []
                for k, bv in sorted(base_licensed.items()):
                    drop = bv - licensed.get(k, 0)
                    if drop <= 0:
                        continue
                    mod = k.split("\t")[0]
                    bt = holes_at(base, mod)
                    ht = head_total.get(mod, 0)
                    # Every hole in the module counts here, tracked ones included, so a retag cannot pass. A
                    # module absent at the base counts 0 there, so a reserved entry cannot be dropped -- unless
                    # the module arrives in this contribution already hole-free (its entry is then moot).
                    arrived_clean = (git_show(base, module_path(mod)) is None and (ROOT / module_path(mod)).is_file()
                                     and ht == 0)
                    if ht > bt - drop and not arrived_clean:
                        undischarged.append((k, bv, licensed.get(k, 0), bt, ht))
                if undischarged:
                    print(f"SORRY GATE FAIL: {len(undischarged)} baseline entr(y/ies) removed or decreased vs the "
                          f"merge base {base[:10]} without the module losing that many sorries -- retagging a "
                          "licensed line as `proof:`, or dropping an entry whose module is not in the tree, is not "
                          "a discharge; restore the entry (`--discharge MODULE TAG` is the only baseline edit, and "
                          "it refuses while the sorry is present):")
                    for k, bv, hv, bt, ht in undischarged[:20]:
                        mod, tag = k.split("\t")
                        print(f"  {mod}  tag={tag or 'BARE'}  baseline {bv} -> {hv}; sorries in module {bt} -> {ht}")
                    ok = False

        if ok:
            n_proof = sum(1 for o in occurrences if o["tag"] == "proof")
            total_licensed = sum(counts.values())
            print(f"SORRY GATE PASS: {total_licensed} licensed sorries (baseline "
                  f"{sum(licensed.values())}), {n_proof} tracked `proof:` sorries, 0 bare, 0 axioms")
        return 0 if ok else 1

    return 0


if __name__ == "__main__":
    sys.exit(main())
