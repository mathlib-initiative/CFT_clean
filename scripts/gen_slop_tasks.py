#!/usr/bin/env python3
"""Generate fresh slop-port task YAMLs for the in-scope remainder of cft.

Scope = (content modules at `port-source`) - (modules already present on `slop/cft`) - (retired).
Dependency graph is restricted to in-scope modules (aggregator imports `import CFT.<Part>` are
expanded to their in-scope members); level = 1 + max(dep levels); chunks = (part, level) sliced to
CHUNK_SIZE; one final `slop-aggregators` task depends on every chunk and drops the retired import.

Usage (run from the clone root, branch slop/cft):
    python3 scripts/gen_slop_tasks.py            # stats only, writes nothing
    python3 scripts/gen_slop_tasks.py --emit     # also write tasks/slop-*.yaml
"""
import re, subprocess, sys, collections, datetime
from pathlib import Path

EMIT       = "--emit" in sys.argv
REPO       = Path.cwd()
T          = REPO / "tasks"
SRC_REF    = "port-source"
TREE_REF   = "slop/cft"
CHUNK_SIZE = 4
RETIRED    = {"CFT.ProfiniteCohomology.ContinuousCohomologyBasic"}
TODAY      = datetime.date.today().isoformat()

def sh(*a):
    return subprocess.run(a, capture_output=True, text=True, check=True).stdout

def mod_of(path):            # CFT/Part/Module.lean -> CFT.Part.Module ; CFT.lean -> CFT
    return path[:-5].replace("/", ".")
def path_of(m):
    return m.replace(".", "/") + ".lean"

# ---- module sets --------------------------------------------------------------
src_files = [f for f in sh("git", "ls-tree", "-r", "--name-only", SRC_REF, "CFT", "CFT.lean").split() if f.endswith(".lean")]
src_mods  = [mod_of(f) for f in src_files]
present   = {mod_of(f) for f in sh("git", "ls-tree", "-r", "--name-only", TREE_REF, "CFT", "CFT.lean").split() if f.endswith(".lean")}

aggregators = {m for m in src_mods if m.count(".") <= 1}            # CFT, CFT.<Part>
content     = [m for m in src_mods if m.count(".") >= 2]
toport      = sorted(set(content) - present - RETIRED)
toportset   = set(toport)

# ---- imports at source (one cat-file --batch pass) ----------------------------
batch = subprocess.run(["git", "cat-file", "--batch"],
                       input=("\n".join(f"{SRC_REF}:{f}" for f in src_files) + "\n").encode(),
                       capture_output=True, check=True).stdout
imports, loc = {}, {}
pos = 0
for f, m in zip(src_files, src_mods):
    nl = batch.index(b"\n", pos); size = int(batch[pos:nl].split()[-1])
    body = batch[nl+1:nl+1+size].decode("utf-8", "replace"); pos = nl+1+size+1
    imports[m] = re.findall(r"^import\s+(CFT(?:\.[A-Za-z0-9_']+)*)\s*$", body, re.M)
    loc[m] = body.count("\n")

# ---- in-scope dependency edges (expand aggregator imports to in-scope members) -
def expand(m, seen=None):
    seen = seen or set(); out = set()
    for i in imports.get(m, []):
        if i in toportset:
            out.add(i)
        elif i in aggregators and i not in seen:
            seen.add(i); out |= expand(i, seen)        # follow the aggregator's own imports
        # imports that are present/retired contribute no edge
    out.discard(m)
    return out
deps = {m: expand(m) for m in toport}

# ---- level (= longest in-scope dependency chain ending at m) -------------------
level = {}
def lv(m, stack=()):
    if m in level: return level[m]
    if m in stack: raise SystemExit(f"module cycle at {m}: {' -> '.join(stack + (m,))}")
    level[m] = 1 + max((lv(d, stack + (m,)) for d in deps[m]), default=0)
    return level[m]
for m in toport: lv(m)
DEPTH = max(level.values(), default=0)

# ---- chunks: group by (part, level), slice to CHUNK_SIZE ----------------------
part = lambda m: m.split(".")[1]
groups = collections.defaultdict(list)
for m in toport: groups[(part(m), level[m])].append(m)
owner, members = {}, collections.OrderedDict()
for (pt, L), ms in sorted(groups.items()):
    ms = sorted(ms)
    for i in range(0, len(ms), CHUNK_SIZE):
        idx = i // CHUNK_SIZE + 1
        cid = f"slop-{pt.lower()}-l{L:02d}-{idx}"
        members[cid] = (pt, L, ms[i:i+CHUNK_SIZE])
        for m in ms[i:i+CHUNK_SIZE]: owner[m] = cid

def chunk_deps(cid, ms):
    out = {owner[d] for m in ms for d in deps[m]}
    out.discard(cid)
    return sorted(out)

# ---- stats --------------------------------------------------------------------
print(f"source content modules : {len(content)}")
print(f"already present (slop/cft): {len(present)}")
print(f"retired (excluded)     : {sorted(RETIRED)}")
print(f"IN-SCOPE to port       : {len(toport)}")
print(f"CRITICAL-PATH DEPTH    : {DEPTH}  (longest in-scope dependency chain)")
print(f"chunks                 : {len(members)}  (size {CHUNK_SIZE})")
print(f"aggregators (final task): {sorted(aggregators)}")
bylvl = collections.Counter(level[m] for m in toport)
print("modules per level      : " + ", ".join(f"L{L}:{bylvl[L]}" for L in sorted(bylvl)))
print("widest levels          : " + ", ".join(f"L{L}:{n}" for L,n in collections.Counter({L:bylvl[L] for L in bylvl}).most_common(5)))

if not EMIT:
    print("\n(stats only; re-run with --emit to write tasks/slop-*.yaml)")
    sys.exit(0)

# ---- emit task files ----------------------------------------------------------
written = 0
for cid, (pt, L, ms) in members.items():
    names   = ", ".join(m.split(".")[-1] for m in ms)
    modlines= "\n".join(f"    - `{path_of(m)}` ({loc[m]} lines)" for m in ms)
    aggs    = sorted({i for m in ms for i in imports[m] if i in aggregators})
    aggnote = ("\n  NOTE: some modules `import CFT.<Part>` (a part aggregator). Rewrite that to the concrete\n"
               "  modules the file actually uses (all present once this task's dependencies have landed).\n") if aggs else ""
    ddeps = ", ".join(chunk_deps(cid, ms))
    yaml = f'''schema_version: "1"
id: {cid}
title: "Slop-port {len(ms)} CFT.{pt} module(s), import level {L}: {names}"
status: open
priority: default
depends_on: [{ddeps}]
summary: "Copy {len(ms)} module(s) of CFT.{pt} from `port-source` (cft main 79bc17893) into CFT_clean on Lean v4.35.0-rc3 and make them BUILD GREEN as real proofs. Slop track: no cleanup, only honesty (zero sorry/axiom) + build. See prompts/worker.md."
description: |
  Slop chunk `{cid}` · import level {L}. Every dependency is already in this repository or in a chunk
  this task depends on. Follow `prompts/worker.md`: copy each module from `port-source`, make it build
  green by any honest means (no sorry/admit/axiom), run `scripts/slop-gate.sh`.
{aggnote}
  ## Modules (copy from `port-source`, then make them build)
{modlines}
notes: |
  Generated {TODAY} by scripts/gen_slop_tasks.py (slop track).
'''
    (T / f"{cid}.yaml").write_text(yaml); written += 1

# final aggregators task: port only the MISSING part aggregators; re-wire the present CFT.lean; leave present ones alone
allchunks     = ", ".join(members.keys())
missing_aggs  = sorted(aggregators - present)                 # the part aggregators not yet in the tree
present_aggs  = sorted((aggregators | {"CFT"}) & present)     # e.g. CFT.lean, CFT.Foundations — do NOT clobber
agg_paths = "\n".join(f"    - `{path_of(m)}`" for m in missing_aggs)
(T / "slop-aggregators.yaml").write_text(f'''schema_version: "1"
id: slop-aggregators
title: "Slop-port the {len(missing_aggs)} missing part aggregators and wire CFT.lean (final task)"
status: open
priority: default
depends_on: [{allchunks}]
summary: "Port the {len(missing_aggs)} missing part-aggregator modules from `port-source` (dropping the retired import) and re-wire CFT.lean to import every part, after every slop chunk has landed. Build green, census 0."
description: |
  Runs last (depends on every slop chunk). For each MISSING aggregator below: `git show port-source:<path> > <path>`,
  then DROP any `import` line for the retired module `CFT.ProfiniteCohomology.ContinuousCohomologyBasic`
  (Mathlib #41144, never ported). Do NOT recreate the retired module.

  Then RE-WIRE the already-present `CFT.lean` (it currently imports only `CFT.ForMathlib` + `CFT.Foundations`)
  to additionally `import` every part aggregator ({", ".join("CFT."+a.split(".")[-1] for a in missing_aggs)}).

  LEAVE the already-present aggregators as-is — do NOT overwrite them from source: {present_aggs}.

  Full `lake build` green; `python3 scripts/sorry_check.py --list | tail -1` = `total 0 sorries, 0 axioms`;
  `scripts/slop-gate.sh` = SLOP GATE PASS.

  ## Missing part aggregators (copy from `port-source`)
{agg_paths}
notes: |
  Generated {TODAY} by scripts/gen_slop_tasks.py (slop track). Drops retired {sorted(RETIRED)}.
  Already present (do not clobber): {present_aggs}.
''')
written += 1
print(f"\nWROTE {written} task files to {T}/slop-*.yaml")
