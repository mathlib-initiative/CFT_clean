#!/usr/bin/env python3
"""
apply_reshape.py — the MECHANICAL applier for the reshape mapping.

Two passes, deliberately separable (Lean decouples file path from in-file namespace):

  PATH pass (default)         move each module to its new Mathlib-style path and rewrite
                              every `import CFT.OLD` -> `import CFT.NEW` tree-wide.
                              Namespaces/decls untouched => the tree stays GREEN.
                              This is the whole "mimic the filing system" half.

  --with-namespaces           additionally rewrite `namespace/open/end/variable in <old_ns>`
                              and fully-qualified `<old_ns>.` references to the content
                              namespace, for NON-flagged modules only. This is the
                              judgment-coupled "match the naming convention" half; it is
                              atomic across the tree and forces a full rebuild to validate.

Both passes are whole-tree-ATOMIC by nature: moving one module or renaming one namespace
breaks every importer/referencer, so they cannot be applied to a 4-file subset in isolation.

--dry-run   report file-move / import-rewrite / namespace-rewrite COUNTS, write nothing.
--apply     actually perform it (uses `git mv` when --git, else os.rename).
--target D  run against tree rooted at D (default: repo root). Use a throwaway worktree.

Usage:
  python3 scripts/reshape/apply_reshape.py --dry-run
  python3 scripts/reshape/apply_reshape.py --apply --git [--with-namespaces]
"""
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))

IMPORT_RE = re.compile(r"^(import\s+)(CFT(?:\.[A-Za-z0-9_']+)+)(\s*)$")


def load_mapping(target):
    with open(os.path.join(target, "reshape-mapping.json"), encoding="utf-8") as fh:
        return json.load(fh)


def ns_rewriters(mapping, only_parts=None):
    r"""Return the ordered [(old_prefix, new_ns)] namespace rewrite rules.

    only_parts: if given, a set of bare part names (e.g. {"ClassFormations",
    "FiniteReciprocity"}); ONLY those parts' namespaces are rewritten and every
    other part is left as `CFT.*`. Used to stage the hybrid migration — migrate the
    clash-free class-field parts into their NEW (empty-in-Mathlib) namespaces while
    the cohomology substrate stays `CFT.*`, so the clash-free half can be proven green
    in isolation (no masking from the cohomology-into-live-Mathlib-namespace clashes).

    The rule set MUST be a true FUNCTION of the namespace token — each `CFT.<Part>`
    maps to exactly ONE content namespace everywhere it appears. It is keyed on the
    part (the module's 2nd dotted segment = its directory), NOT on each file's first
    `namespace` line: the same namespace (e.g. `CFT.ProfiniteCohomology`) is opened
    from files living in several parts, and a global token rewrite would corrupt those
    cross-part references if the same token had two targets (that bug sent a
    ContinuousCohomology `δ` into TateCohomology and broke sub-namespace self-refs).

    Applied as a PREFIX-PRESERVING rewrite via the regex below:
      CFT.ProfiniteCohomology                      -> ContinuousCohomology
      CFT.ProfiniteCohomology.CompactBoundedExponent -> ContinuousCohomology.CompactBoundedExponent
    i.e. only the `CFT.<Part>` head is swapped; any sub-namespace tail is kept, so
    sub-namespace-qualified references keep resolving and same-leaf names in distinct
    sub-namespaces do not collapse together.

    Flagged parts (mixed ns="" like Duality, ForMathlib) and the bare root `CFT` are
    NEVER *CFT-prefix* migration rules: they keep their `CFT.*` namespaces for the later
    judgment pass. They DO still get a bare cross-part rule (see below) so that other
    migrated files can refer to them by their now-fully-qualified `CFT.<Part>` name.

    Returns [(old, new, is_bare)] where is_bare marks a BARE `<Part>` cross-part rule:

      CFT-prefix rules (is_bare=False): `CFT.<Part>` -> content ns. Matched with a word
      boundary so the `namespace CFT.<Part>` header itself is rewritten.

      bare cross-part rules (is_bare=True): `<Part>` -> the part's FINAL fully-qualified
      namespace. CFT code pervasively refers to sibling parts by the ambient-`CFT` SHORT
      name (`Foundations.foo`, `ProfiniteCohomology.bar`) which only resolved because every
      file sat inside `namespace CFT.*`. The moment a file's namespace leaves the `CFT`
      root (e.g. -> `ClassFieldTheory`), those short refs dangle. So every bare `<Part>.`
      is rewritten to the part's final name: a MIGRATED part -> its content ns, a STAYING
      part -> `CFT.<Part>` (explicit, so it resolves from anywhere). Matched with a
      REQUIRED following dot (`(?=\.)`) so the English words "Foundations"/"Duality"/… in
      prose and docstrings are never touched — only genuine `<Part>.ident` references.
    """
    # one representative (new_ns, flagged) per part
    part_info = {}
    for m, v in mapping.items():
        segs = m.split(".")
        if len(segs) < 2:
            continue
        part_info.setdefault(segs[1], (v["new_ns"], v["flagged"]))

    rules = []  # (old_token, new_ns, is_bare)
    for part, (new_ns, flagged) in part_info.items():
        if only_parts is not None:
            migrated = part in only_parts
        else:
            migrated = (not flagged) and bool(new_ns) and not new_ns.startswith("CFT")
        final_ns = new_ns if migrated else ("CFT." + part)
        cft_tok = "CFT." + part
        if final_ns != cft_tok:                       # CFT.<Part> migration rule
            rules.append((cft_tok, final_ns, False))
            # issue 6: `_root_.CFT.<Part>.x` absolute refs. The plain CFT-prefix rule's
            # lookbehind refuses to fire after the `.` of `_root_.`, so emit an explicit
            # longer rule (sorts first) that strips CFT but keeps the `_root_.` anchor.
            rules.append(("_root_." + cft_tok, "_root_." + final_ns, False))
        rules.append((part, final_ns, True))          # bare cross-part rule (always)
    # longest token first so _root_.CFT.<Part> / CFT.<Part> / ProfiniteCohomology fire first
    return sorted(rules, key=lambda p: -len(p[0]))


def part_final_map(mapping, only_parts=None):
    """part -> its FINAL fully-qualified namespace (migrated -> content ns; else CFT.<Part>).
    Shared by the token rules and the structural namespace/end rewriter so both agree."""
    part_info = {}
    for m, v in mapping.items():
        segs = m.split(".")
        if len(segs) >= 2:
            part_info.setdefault(segs[1], (v["new_ns"], v["flagged"]))
    out = {}
    for part, (new_ns, flagged) in part_info.items():
        if only_parts is not None:
            migrated = part in only_parts
        else:
            migrated = (not flagged) and bool(new_ns) and not new_ns.startswith("CFT")
        out[part] = new_ns if migrated else ("CFT." + part)
    return out


NSLINE_RE = re.compile(r"^(\s*)namespace\s+([A-Za-z0-9_.']+)\s*(?:--.*)?$")
# SECLINE: allow a leading `noncomputable ` modifier; the section name (if any) is a SINGLE
# identifier; a trailing line-comment is tolerated. Deliberately strict on the tail so a
# block-comment line that merely STARTS with the word "section" (e.g. `section is short
# exact. -/`) is NOT mistaken for a real `section` opener. (Comment-awareness below is the
# primary guard; this strictness is defence-in-depth.)
SECLINE_RE = re.compile(r"^(\s*)(?:noncomputable\s+)?section(?:\s+([A-Za-z0-9_']+))?\s*(?:--.*)?$")
ENDLINE_RE = re.compile(r"^(\s*)end\b(\s+[A-Za-z0-9_.']+)?\s*(?:--.*)?$")

# decl openers whose leaf-name may be referenced as `CFT.<name>` (for root-decl ref homing).
DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:protected\s+|private\s+|noncomputable\s+|scoped\s+|local\s+|partial\s+|unsafe\s+)*"
    r"(?:theorem|lemma|def|abbrev|instance|structure|inductive|class|opaque)\s+"
    r"([A-Za-z_][A-Za-z0-9_'!?]*)")


def _line_liveness(lines):
    r"""Return list[bool]: for each line, is its START column OUTSIDE any block comment?
    Lean block comments `/- ... -/` nest and `/-- ... -/` is a doc block; `--` starts a
    line comment to EOL (and, at depth 0, suppresses any `/-` after it on that line).
    The skeleton tracker consults this so a comment line beginning with
    `namespace`/`section`/`end` is never taken for a real keyword line. String-embedded
    `/-`/`-/` are not modelled (rare here); the per-file balance self-check is the backstop."""
    live = []
    depth = 0
    for ln in lines:
        live.append(depth == 0)
        i, n = 0, len(ln)
        while i < n:
            two = ln[i:i + 2]
            if depth == 0 and two == "--":
                break
            if two == "/-":
                depth += 1
                i += 2
                continue
            if two == "-/":
                if depth > 0:
                    depth -= 1
                i += 2
                continue
            i += 1
    return live


def collect_root_decls(lines):
    r"""Set of decl leaf-names declared DIRECTLY in the bare `namespace CFT` root
    (enclosing ns-path == ['CFT'] exactly), comment-aware. These are exactly the decls
    bare-root homing lifts out of `CFT`; every explicit `CFT.<name>` reference to one must
    be re-pointed to `<home-ns>.<name>` or it dangles (the `CFT.profiniteAbelianization`
    notation-body failure class). Stack logic mirrors rewrite_ns_skeleton's exactly."""
    live = _line_liveness(lines)
    stack = []  # ('ns', seg) | ('sec', label)
    names = set()

    def nspath():
        return [seg for k, seg in stack if k == "ns"]

    for idx, ln in enumerate(lines):
        if not live[idx]:
            continue
        m = NSLINE_RE.match(ln)
        if m:
            for seg in m.group(2).split("."):
                stack.append(("ns", seg))
            continue
        s = SECLINE_RE.match(ln)
        if s:
            stack.append(("sec", (s.group(2) or "").strip()))
            continue
        e = ENDLINE_RE.match(ln)
        if e:
            label = (e.group(2) or "").strip()
            if stack and stack[-1][0] == "sec" and (not label or stack[-1][1] == label):
                stack.pop()
                continue
            npop = len(label.split(".")) if label else 1
            cnt = 0
            while stack and cnt < npop and stack[-1][0] == "ns":
                stack.pop()
                cnt += 1
            continue
        d = DECL_RE.match(ln)
        if d and nspath() == ["CFT"]:
            names.add(d.group(1))
    return names


def _map_ns_path(orig_segs, part_final, bare_root=None):
    """Map a full ORIGINAL namespace path to its full NEW path (whole-path, not per-scope).
      ['CFT','ClassFormations','Sub'] -> migrated:     ['ClassFieldTheory','Sub']
      ['CFT','Foundations']           -> not-migrated: ['CFT','Foundations']
      ['CFT']  -> [bare_root...] when bare_root is given (home this file's bare-root decls into
                 its part's content namespace, per the "no declaration in namespace CFT" rule);
                 else ['CFT'] (standalone root kept, for not-yet-homed flagged-part files).
    When bare_root is given, the root only disappears as the *prefix* of a migrated part via the
    per-scope attribution in rewrite_ns_skeleton — never by re-mapping ['CFT'] on close."""
    if not orig_segs or orig_segs[0] != "CFT":
        return list(orig_segs)
    rest = orig_segs[1:]
    if not rest:
        return [bare_root] if bare_root else ["CFT"]   # standalone `namespace CFT`
    part = rest[0]
    final = part_final.get(part, "CFT." + part)
    if final == "CFT." + part:
        # `part` is not a known content part. In a MIGRATED file (bare_root set) this is a
        # module-scoped `namespace CFT.<ModuleName>`, which must not keep the `CFT` root (the
        # "no namespace CFT" rule): flatten it into the part's content ns, dropping the
        # module-name segment (verified collision-free). In a not-yet-homed flagged-part file
        # (bare_root None) keep `CFT.<X>` verbatim for the later judgment pass.
        if bare_root:
            return [bare_root] + rest[1:]
        return list(orig_segs)
    return final.split(".") + rest[1:]             # migrated: strip CFT, map the part head


def _attribute(delta_new, n_scopes):
    """Distribute the NEW segments a `namespace` line introduces across its ORIGINAL scopes,
    RIGHT-ALIGNED: the innermost new segment attaches to the innermost original scope, etc.
    A collapse (fewer new than orig, e.g. CFT.<Part> -> <Ns>) leaves the outer scope(s) empty,
    so their closing `end`s drop; an identity path gives one segment per scope, so split `end`s
    are preserved verbatim (non-migrated files are untouched). Overflow (new > orig, rare) piles
    onto the outermost scope. Returns a list[n_scopes] of segment-lists."""
    per = [[] for _ in range(n_scopes)]
    for k in range(len(delta_new)):
        seg = delta_new[-1 - k]
        if k < n_scopes:
            per[n_scopes - 1 - k].append(seg)
        else:
            per[0].insert(0, seg)                  # overflow -> outermost
    for p in per:
        p.reverse()                                # we filled right-to-left
    return per


def rewrite_ns_skeleton(lines, part_final, bare_root=None):
    r"""Stack-aware rewrite of the namespace/end SKELETON (issue 5).

    bare_root: if given, this file's bare `namespace CFT` decls are homed into that content
    namespace (the "no declaration in namespace CFT" rule); if None, `namespace CFT` is kept
    (used for not-yet-homed flagged-part files).

    A dotted `namespace CFT.<Part>` opens two scopes but may be closed by the SPLIT form
    `end <Part>` / `end CFT` (two lines) rather than `end CFT.<Part>`. Collapsing the open to a
    single-scope `namespace <content-ns>` then leaves the two split closers unbalanced; a
    per-token rewrite cannot fix it (it would have to DELETE the now-redundant `end CFT` line).

    This tracks the real namespace+section stack. At each `namespace` line it records, PER
    original scope, the NEW segments that scope contributes (right-aligned via `_attribute`),
    and emits the introduced segments. At each `end` it pops the matching scope(s) and re-emits
    `end` for exactly their recorded new segments (outermost-first) — nothing when a scope
    contributes none (the eliminated `CFT` root). `section`s are tracked so a section-closing
    `end` is never mis-attributed. Non-migrated files map identity -> byte-identical output.
    Comment-aware (via _line_liveness): a block-comment line beginning with a keyword word
    is passed through untouched. Returns (new_lines, changed, ok) where ok is True iff the
    namespace/section stack returns to empty at EOF (a False means a tooling desync — the
    caller aborts rather than emit a structurally-broken tree)."""
    live = _line_liveness(lines)
    stack = []          # ('ns', orig_seg, [new_segs]) | ('sec', label)
    out = []
    changed = False

    def nspath():
        return [seg for k, seg, *_ in stack if k == "ns"]

    for idx, ln in enumerate(lines):
        if not live[idx]:
            out.append(ln)
            continue
        m = NSLINE_RE.match(ln)
        if m:
            segs = m.group(2).split(".")
            before = _map_ns_path(nspath(), part_final, bare_root)
            after = _map_ns_path(nspath() + segs, part_final, bare_root)
            delta_new = after[len(before):]
            per = _attribute(delta_new, len(segs))
            for seg, newsegs in zip(segs, per):
                stack.append(("ns", seg, newsegs))
            newln = f"namespace {'.'.join(delta_new)}\n" if delta_new else None
            if newln != ln:
                changed = True
            if newln is not None:
                out.append(newln)
            continue
        s = SECLINE_RE.match(ln)
        if s:
            stack.append(("sec", (s.group(2) or "").strip()))
            out.append(ln)
            continue
        e = ENDLINE_RE.match(ln)
        if e:
            label = (e.group(2) or "").strip()
            if stack and stack[-1][0] == "sec" and (not label or stack[-1][1] == label):
                stack.pop()                          # section close (named or anonymous)
                out.append(ln)
                continue
            npop = len(label.split(".")) if label else 1
            popped = []
            while stack and len(popped) < npop and stack[-1][0] == "ns":
                popped.append(stack.pop())           # innermost-first
            # re-emit the popped scopes' new segments, OUTERMOST-first
            new_end = []
            for _, _, newsegs in reversed(popped):
                new_end.extend(newsegs)
            newln = f"end {'.'.join(new_end)}\n" if new_end else None
            if newln != ln:
                changed = True
            if newln is not None:
                out.append(newln)
            continue
        out.append(ln)
    return out, changed, (len(stack) == 0)


def main():
    args = sys.argv[1:]
    dry = "--dry-run" in args or "--apply" not in args
    use_git = "--git" in args
    with_ns = "--with-namespaces" in args
    target = ROOT
    if "--target" in args:
        target = os.path.abspath(args[args.index("--target") + 1])
    only_parts = None
    if "--ns-parts" in args:
        only_parts = set(args[args.index("--ns-parts") + 1].split(","))

    mapping = load_mapping(target)
    mod2new = {m: v["new_module"] for m, v in mapping.items() if v["new_module"] != m}
    ns_pairs = ns_rewriters(mapping, only_parts) if with_ns else []
    pfinal = part_final_map(mapping, only_parts) if with_ns else {}
    cft = os.path.join(target, "CFT")

    # PRE-PASS (issue: homed bare-root decls leave `CFT.<name>` refs dangling, e.g. the
    # `scoped notation ... => CFT.profiniteAbelianization` body). Scan every MIGRATED-part
    # file for decls in the bare `namespace CFT` root and map each leaf-name to its home ns,
    # then emit prefix-preserving `CFT.<name>` -> `<home>.<name>` rules (+ a `_root_.` variant).
    # Module-path refs `CFT.RepresentationTheory.*` are never touched — they are directory
    # paths, never decl names, so they can't appear in this map.
    # Also collects module-scoped `namespace CFT.<ModuleName>` (X not a content part): these
    # flatten into the part's content ns (see _map_ns_path), so their `CFT.<X>.foo` refs must
    # be rewritten to `<home>.foo` (the `.X` segment is dropped — flat, per Option A).
    root_decl_home = {}
    modns_home = {}
    if with_ns:
        known_parts = set(pfinal)
        for dp, _, files in os.walk(cft):
            for f in files:
                if not f.endswith(".lean"):
                    continue
                ap = os.path.join(dp, f)
                mod = os.path.relpath(ap, target)[:-5].replace(os.sep, ".")
                fparts = mod.split(".")
                if len(fparts) < 3:
                    continue
                home = pfinal.get(fparts[1])
                if not home or home.startswith("CFT"):   # only migrated parts
                    continue
                with open(ap, encoding="utf-8") as fh:
                    flines = fh.readlines()
                for nm in collect_root_decls(flines):
                    root_decl_home[nm] = home
                for ln in flines:
                    mns = NSLINE_RE.match(ln)
                    if mns:
                        segs = mns.group(2).split(".")
                        if len(segs) >= 2 and segs[0] == "CFT" and segs[1] not in known_parts:
                            modns_home[segs[1]] = home
        extra = []
        for nm, home in root_decl_home.items():
            extra.append(("CFT." + nm, home + "." + nm, False))
            extra.append(("_root_.CFT." + nm, "_root_." + home + "." + nm, False))
        for x, home in modns_home.items():                # CFT.<ModuleName> -> content ns (flat)
            extra.append(("CFT." + x, home, False))
            extra.append(("_root_.CFT." + x, "_root_." + home, False))
        ns_pairs = sorted(ns_pairs + extra, key=lambda p: -len(p[0]))

    # whole-namespace `open <Part>` / `export <Part>` rewrite: a part head with NO following
    # dot (e.g. `open Foundations`) is missed by the dot-anchored bare cross-part rule, and
    # the bare part namespace ceases to exist once the part migrates -> "unknown namespace".
    # Only migrated parts; applied solely on open/export lines so a bare part word can never
    # hit prose. Dotted opens (`open Foundations.Sub`) are already handled by the bare rule.
    open_whole = []
    if with_ns:
        for P, F in pfinal.items():
            if F and not F.startswith("CFT") and F != "CFT." + P:
                open_whole.append(
                    (re.compile(r"(?<![A-Za-z0-9_.'])" + re.escape(P) + r"(?![A-Za-z0-9_'.])"), F))

    # Precompile the ns-token rules ONCE (not per line) and keep the raw `o` for a cheap
    # substring prefilter — with ~hundreds of rules over ~1268 files a per-line recompile is
    # the dominant cost. `if o not in ln: continue` skips the regex for the vast majority.
    compiled_ns = [
        (o, re.compile(r"(?<![A-Za-z0-9_.'])" + re.escape(o) + (r"(?=\.)" if bare else r"(?=\.|\b)")), n)
        for (o, n, bare) in ns_pairs
    ]

    if with_ns:
        print(f"[ns rules active ({len(ns_pairs)}), {len(root_decl_home)} root-decl refs, "
              f"{len(modns_home)} module-ns flattens, {len(open_whole)} open-whole rules, "
              f"only_parts={sorted(only_parts) if only_parts else 'ALL'}]")

    n_moves = n_imports = n_ns = 0
    moves = []  # (old_abs, new_abs)
    unbalanced = []  # modules whose ns/section stack didn't close (tooling desync)

    # walk current (old) tree
    for dp, _, files in os.walk(cft):
        for f in files:
            if not f.endswith(".lean"):
                continue
            ap = os.path.join(dp, f)
            mod = os.path.relpath(ap, target)[:-5].replace(os.sep, ".")
            with open(ap, encoding="utf-8") as fh:
                lines = fh.readlines()
            changed = False
            for i, ln in enumerate(lines):
                m = IMPORT_RE.match(ln)
                if m and m.group(2) in mod2new:
                    lines[i] = m.group(1) + mod2new[m.group(2)] + m.group(3) + "\n"
                    n_imports += 1
                    changed = True
            if with_ns:
                # structural pass FIRST (issue 5): collapse split `end`s for migrated dotted
                # namespaces so the per-token pass below only sees balanced, final skeletons.
                # bare_root: home this file's bare `namespace CFT` decls into its part's content
                # namespace (the "no declaration in namespace CFT" rule) when that part migrates.
                fparts = mod.split(".")
                ftgt = pfinal.get(fparts[1]) if len(fparts) > 2 else None
                bare_root = ftgt if (ftgt and not ftgt.startswith("CFT")) else None
                new_lines, sk_changed, sk_ok = rewrite_ns_skeleton(lines, pfinal, bare_root)
                if not sk_ok:
                    unbalanced.append(mod)
                if sk_changed:
                    lines = new_lines
                    n_ns += 1
                    changed = True
                for i, ln in enumerate(lines):
                    # CFT.<Part> rules use \b (rewrite the `namespace CFT.<Part>` header too);
                    # bare cross-part rules REQUIRE a following dot so prose words like
                    # "Duality"/"Foundations" in docstrings are never rewritten. (Both baked
                    # into the precompiled patterns; the `o not in ln` gate skips the rest.)
                    for o, pat, n in compiled_ns:
                        if o not in ln:
                            continue
                        new = pat.sub(n, ln)
                        if new != ln:
                            n_ns += 1
                            ln = new
                    st = ln.lstrip()
                    if st.startswith("open ") or st.startswith("export "):
                        for pat, F in open_whole:
                            new = pat.sub(F, ln)
                            if new != ln:
                                n_ns += 1
                                ln = new
                    if ln != lines[i]:
                        lines[i] = ln
                        changed = True
            new_path_rel = mapping.get(mod, {}).get("new_path")
            will_move = new_path_rel and os.path.join(target, new_path_rel) != ap
            if will_move:
                n_moves += 1
                moves.append((ap, os.path.join(target, new_path_rel), "".join(lines)))
            elif changed and not dry:
                with open(ap, "w", encoding="utf-8") as fh:
                    fh.writelines(lines)

    if with_ns and unbalanced:
        print(f"ABORT: {len(unbalanced)} file(s) left an UNBALANCED namespace/section stack "
              f"(tooling desync — not applying):")
        for u in unbalanced[:30]:
            print("    ", u)
        if len(unbalanced) > 30:
            print(f"     ... +{len(unbalanced) - 30} more")
        sys.exit(2)

    if dry:
        print(f"[dry-run] file moves:        {n_moves}")
        print(f"[dry-run] import lines fixed: {n_imports}")
        if with_ns:
            print(f"[dry-run] namespace/ref rewrites: {n_ns}")
        print(f"[dry-run] (target={target}, with_namespaces={with_ns})")
        return

    # apply moves (content already rewritten in-memory)
    for old_abs, new_abs, content in moves:
        os.makedirs(os.path.dirname(new_abs), exist_ok=True)
        with open(old_abs, "w", encoding="utf-8") as fh:  # write rewritten content first
            fh.write(content)
        if use_git:
            subprocess.run(["git", "-C", target, "mv", old_abs, new_abs], check=True)
        else:
            os.rename(old_abs, new_abs)
    # prune now-empty old part dirs left behind by the moves (git mv removes files, not dirs).
    # Bottom-up so nested empties collapse; stop at CFT/ itself.
    cft_root = os.path.join(target, "CFT")
    n_pruned = 0
    for dp, _, _ in sorted(os.walk(cft_root), key=lambda t: -len(t[0])):
        if dp == cft_root:
            continue
        try:
            if not os.listdir(dp):
                os.rmdir(dp)
                n_pruned += 1
        except OSError:
            pass
    # second pass: rewrite imports/ns in files that did NOT move but reference moved ones
    # (already handled above for non-moving files when not dry)
    print(f"applied: {n_moves} moves, {n_imports} import rewrites, "
          f"{n_ns} ns rewrites, {n_pruned} empty dirs pruned")


if __name__ == "__main__":
    main()
