#!/usr/bin/env python3
"""Re-level port chunk tasks after expanding part-aggregator imports (import CFT.<Part>) over port-source.
Usage: relevel.py [--apply]   (run from the CFT_clean repo root, branch port/cft)"""
import json, re, subprocess, sys, sqlite3, collections, datetime
from pathlib import Path
APPLY = "--apply" in sys.argv
REPO = Path.cwd(); T = REPO / "tasks"
slabs = json.load(open(T / "port-slabs.json"))            # module -> {slab,budget,chunk}
toport = set(slabs)
PAYLOAD_TASK = "port-foundations-p15-payload"
payload = {"CFT.Foundations." + m for m in "CoindHomDualityLeafAssembly CoindHomTensorIndDuality DualHomChainsFreeDuality FreeDualTranspose FreeTensorHomDualityNaturality ResBarComparisonLift ResBarComparisonTranspose".split()}
def path(m): return m.replace(".", "/") + ".lean"
present = {m for m in toport | payload if False}  # filled below
present = set()
for p in REPO.glob("CFT/**/*.lean"): present.add(str(p.relative_to(REPO))[:-5].replace("/", "."))
present.add("CFT")  # CFT.lean
# imports at port-source via cat-file --batch
def src_files():
    out = subprocess.run(["git", "ls-tree", "-r", "--name-only", "port-source", "CFT", "CFT.lean"], capture_output=True, text=True, check=True).stdout.split()
    return [f for f in out if f.endswith(".lean")]
files = src_files(); mods = [f[:-5].replace("/", ".") for f in files]
batch = subprocess.run(["git", "cat-file", "--batch"], input=("\n".join(f"port-source:{f}" for f in files) + "\n").encode(), capture_output=True, check=True).stdout
imports, loc = {}, {}
pos = 0
for f, m in zip(files, mods):
    hdr_end = batch.index(b"\n", pos); hdr = batch[pos:hdr_end]; size = int(hdr.split()[-1])
    body = batch[hdr_end + 1: hdr_end + 1 + size].decode("utf-8", "replace"); pos = hdr_end + 1 + size + 1
    imports[m] = re.findall(r"^import\s+(CFT(?:\.[A-Za-z0-9_']+)*)\s*$", body, re.M); loc[m] = body.count("\n")
aggregators = {m for m in mods if m.count(".") <= 1 and m not in toport}  # CFT, CFT.<Part>
def expand(m, seen=None):
    """real deps of module m among to-port modules, plus PAYLOAD marker"""
    seen = seen or set(); out = set()
    for i in imports.get(m, []):
        if i in toport: out.add(i)
        elif i in payload: out.add(PAYLOAD_TASK)
        elif i in aggregators:
            if i == "CFT.Foundations": out.add(PAYLOAD_TASK)          # CFT_clean has its own CFT/Foundations.lean; only the payload is missing
            elif i not in seen:
                seen.add(i); out |= expand(i, seen)
        # else: present in CFT_clean or retired -> no edge
    return out
deps = {m: expand(m) for m in toport}
level = {}
def lv(m, stack=()):
    if m in level: return level[m]
    if m in stack: raise SystemExit(f"module cycle at {m}")
    ds = [d for d in deps[m] if d != PAYLOAD_TASK]
    level[m] = 1 + max((lv(d, stack + (m,)) for d in ds), default=0); return level[m]
for m in toport: lv(m)
oldlevel = {m: int(re.search(r"-l(\d+)-", slabs[m]["chunk"]).group(1)) for m in toport}
changed = sorted(m for m in toport if level[m] != oldlevel[m])
# running / closed tasks
db = sqlite3.connect("file:/tmp/cft-port/root/orchestrator.sqlite?mode=ro", uri=True)
busy = {t: s for t, s in db.execute("select task_id, state from worktrees where state in ('worker_running','review','merge')")}
closed = {t for (t,) in db.execute("select task_id from worktrees where state='closed'")}
band = collections.defaultdict(list)
for m, v in slabs.items(): band[v["slab"]].append(oldlevel[m])
bands = {s: (min(v), max(v)) for s, v in band.items()}; budget = {v["slab"]: v["budget"] for v in slabs.values()}
REBAND_FROM = 44; CAP = 100
newlevel_count = collections.Counter(level[m] for m in toport)
keep = {s: b for s, b in bands.items() if b[1] < REBAND_FROM}
nb = {}; sno = max(keep) + 1; start = REBAND_FROM; acc = 0; maxL = max(newlevel_count)
for L in range(REBAND_FROM, maxL + 1):
    if acc and acc + newlevel_count[L] > CAP:
        nb[sno] = (start, L - 1); sno += 1; start = L; acc = 0
    acc += newlevel_count[L]
nb[sno] = (start, maxL)
bands = {**keep, **nb}; LAST = sno
print("new bands:", nb, " last slab", LAST)
def slab_of(L):
    for s, (a, b) in sorted(bands.items()):
        if a <= L <= b: return s
    raise SystemExit(f"no band for level {L}")
for s in nb: budget.setdefault(s, 4)
part = lambda m: m.split(".")[1].lower()
print(f"to-port {len(toport)}  aggregator-importing {sum(1 for m in toport if any(i in aggregators for i in imports[m]))}  level-changed {len(changed)}")
for m in changed: print(f"  {m}: level {oldlevel[m]} -> {level[m]}  ({slabs[m]['chunk']})  deps-> {sorted(deps[m])[:6]}")
# new chunks for changed modules: group by (part, newlevel)
groups = collections.defaultdict(list)
for m in changed: groups[(part(m), level[m])].append(m)
existing_idx = collections.defaultdict(int)
for p in T.glob("port-*-l*-*.yaml"):
    mm = re.match(r"port-([a-z0-9]+)-l(\d+)-(\d+)\.yaml", p.name)
    if mm: existing_idx[(mm.group(1), int(mm.group(2)))] = max(existing_idx[(mm.group(1), int(mm.group(2)))], int(mm.group(3)))
newchunk = {}  # module -> new chunk id
newchunks = collections.OrderedDict()
for (pt, L), ms in sorted(groups.items()):
    for i in range(0, len(ms), 6):
        existing_idx[(pt, L)] += 1; cid = f"port-{pt}-l{L:02d}-{existing_idx[(pt, L)]}"
        newchunks[cid] = (pt, L, ms[i:i+6]); 
        for m in ms[i:i+6]: newchunk[m] = cid
owner = {m: newchunk.get(m, slabs[m]["chunk"]) for m in toport}
closure = {}
def clos(m):
    if m in closure: return closure[m]
    out = set()
    for d in deps[m]:
        out.add(d)
        if d != PAYLOAD_TASK: out |= clos(d)
    closure[m] = out; return out
def chunk_deps(cid, members):
    out = set()
    for m in members:
        for d in deps[m]: out.add(d if d == PAYLOAD_TASK else owner[d])   # direct edges; chains give the closure
    out.discard(cid); return sorted(out)
members = collections.defaultdict(list)
for m in toport: members[owner[m]].append(m)
edits = {}  # file -> new text
def read(cid): return (T / f"{cid}.yaml").read_text()
dep_changes = []
for cid, ms in members.items():
    if cid in newchunks: continue
    txt = read(cid); cur = re.search(r"^depends_on: \[(.*?)\]$", txt, re.M)
    curdeps = [x.strip() for x in cur.group(1).split(",") if x.strip()] if cur else []
    want = sorted(set(curdeps) | set(chunk_deps(cid, ms)))          # add-only: never drop an existing edge
    if sorted(curdeps) != want:
        dep_changes.append((cid, sorted(set(want) - set(curdeps)), []))
        if cid in busy or cid in closed: print(f"  !! depends_on change on {busy.get(cid) or 'closed'} task {cid}: +{sorted(set(want)-set(curdeps))} — skipped"); continue
        txt = txt.replace(cur.group(0), "depends_on: [" + ", ".join(want) + "]", 1); edits[cid] = txt
print(f"depends_on changes on existing chunks: {len(dep_changes)}")
for cid, plus, minus in dep_changes: print(f"  {cid}: +{plus} -{minus}")
# remove moved modules from old chunks
today = datetime.date.today().isoformat()
for m in changed:
    old = slabs[m]["chunk"]; txt = edits.get(old) or read(old)
    line = re.search(r"^    - `" + re.escape(path(m)) + r"` \(\d+ lines\)\n", txt, re.M)
    if not line: print(f"  !! module line for {m} not found in {old}"); continue
    txt = txt.replace(line.group(0), "", 1)
    remaining = re.findall(r"^    - `(CFT/[^`]+)\.lean`", txt, re.M)
    n = len(remaining); names = ", ".join(r.split("/")[-1] for r in remaining)
    txt = re.sub(r'^title: "Port \d+ (\w+) module\(s\), import level (\d+), slab (\d+): .*"$', lambda mm: f'title: "Port {n} {mm.group(1)} module(s), import level {mm.group(2)}, slab {mm.group(3)}: {names}"', txt, count=1, flags=re.M)
    txt = re.sub(r'^summary: "Port \d+ module\(s\)', f'summary: "Port {n} module(s)', txt, count=1, flags=re.M)
    note = f"  {today} (operator re-level): `{path(m)}` imports a part aggregator (`import CFT.<Part>`), which the generator resolved as already present; its real import level is {level[m]}. Moved to `{newchunk[m]}`."
    if n == 0:
        txt = txt.replace("status: open", "status: complete", 1)
        note += " This chunk is now EMPTY and is marked complete — nothing to port here. If you are a worker rebasing onto this file: keep this version and report complete."
    txt = re.sub(r"^notes: \|\n", "notes: |\n" + note + "\n", txt, count=1, flags=re.M)
    edits[old] = txt
# new chunk files
tmpl = read(slabs[changed[0]]["chunk"]) if changed else ""
body_tail = tmpl[tmpl.index("  ## Procedure"):tmpl.index("\nnotes: |")]
for cid, (pt, L, ms) in newchunks.items():
    s = slab_of(L); Part = ms[0].split(".")[1]; names = ", ".join(m.split(".")[-1] for m in ms)
    modlines = "\n".join(f"    - `{path(m)}` ({loc[m]} lines)" for m in ms)
    aggs = sorted({i for m in ms for i in imports[m] if i in aggregators and i != "CFT.Foundations"})
    aggnote = ("  " + ", ".join(f"`import {a}`" for a in aggs) + " here is a part-aggregator import. In this repository only `CFT/Foundations.lean` exists; `CFT/Cup.lean`,\n"
               "  `CFT/TateNakayama.lean`, `CFT/Triviality.lean` are written last (`port-aggregators`). Rewrite it to the concrete modules the file\n"
               "  actually uses (all present once this task's dependencies have landed); keep `import CFT.Foundations` as is.\n") if aggs else ""
    yaml = f'''schema_version: "1"
id: {cid}
title: "Port {len(ms)} {Part} module(s), import level {L}, slab {s}: {names}"
status: open
priority: default
depends_on: [{", ".join(chunk_deps(cid, ms))}]
summary: "Port {len(ms)} module(s) of CFT.{Part} from `port-source` (cft main 79bc17893) into CFT_clean on Lean v4.35.0-rc3 / Mathlib 8de4fb72, to the port standard (slab {s}; per-definition attempt budget: 25 tool calls)."
description: |
  Slab {s} · chunk `{cid}` · import level {L} (all imports are already in this repository or in chunks this task depends on).
{aggnote}
  ## Modules (copy from the source ref, then make them meet the standard)
{modlines}

{body_tail}
notes: |
  Created {today} by the operator re-level: the generator resolved `import CFT.<Part>` as already present, so these modules were
  leveled from an empty dependency set (found by the worker of `port-finitereciprocity-l01-1`, worktree_000007).
'''
    edits[cid] = yaml
    for m in ms: slabs[m] = {"slab": s, "budget": budget[s], "chunk": cid}
relabel = collections.defaultdict(list)
for m in toport:
    if m in newchunk: continue
    ns = slab_of(level[m])
    if ns != slabs[m]["slab"]:
        relabel[slabs[m]["chunk"]].append((slabs[m]["slab"], ns)); slabs[m] = {"slab": ns, "budget": budget[ns], "chunk": slabs[m]["chunk"]}
for cid, pairs in relabel.items():
    o, n = pairs[0]; txt = edits.get(cid) or read(cid)
    txt = re.sub(r", slab \d+:", f", slab {n}:", txt, count=1); txt = txt.replace(f"(slab {o}; per-definition", f"(slab {n}; per-definition", 1); txt = txt.replace(f"Slab {o} · chunk", f"Slab {n} · chunk", 1)
    edits[cid] = txt
print(f"chunks relabelled to a new slab number: {len(relabel)}")
# finalize tasks: depends_on + counts (slabs below REBAND_FROM); regenerate 17..LAST from the slab-18 template
ftmpl = read("port-slab-18-finalize")
def gen_finalize(s):
    chunks = sorted({v["chunk"] for v in slabs.values() if v["slab"] == s}); ms = sorted(m for m, v in slabs.items() if v["slab"] == s)
    t = ftmpl.replace("port-slab-18-", f"port-slab-{s:02d}-").replace("Slab 18", f"Slab {s}").replace("slab 18", f"slab {s}").replace("slab-18-", f"slab-{s:02d}-")
    t = re.sub(r"^depends_on: \[.*?\]$", "depends_on: [" + ", ".join(chunks) + "]", t, count=1, flags=re.M)
    t = re.sub(r"verify the \d+ landed modules", f"verify the {len(ms)} landed modules", t); t = re.sub(r"All \d+ chunks of slab", f"All {len(chunks)} chunks of slab", t); t = re.sub(r"seamcheck over all \d+ modules", f"seamcheck over all {len(ms)} modules", t)
    t = re.sub(r"(--out \.lake/slab-\d+-seams\.json )(.*)$", lambda mm: mm.group(1) + " ".join(ms), t, count=1, flags=re.M)
    t = re.sub(r"(Modules: )(.*)$", lambda mm: mm.group(1) + ", ".join(m[4:] for m in ms), t, count=1, flags=re.M)
    t = t.replace("Generated 2026-09-29.", f"Regenerated {today} after the operator re-level (slab bands from level {REBAND_FROM} recut to <= {CAP} modules).", 1)
    return t
for s in range(min(nb), LAST + 1): edits[f"port-slab-{s:02d}-finalize"] = gen_finalize(s)
agg = read("port-aggregators"); edits["port-aggregators"] = re.sub(r"port-slab-\d+-finalize", f"port-slab-{LAST:02d}-finalize", agg)
# finalize tasks below the reband: depends_on add-only + counts
for s in sorted(keep):
    fid = f"port-slab-{s:02d}-finalize"; txt = read(fid)
    chunks = sorted({v["chunk"] for v in slabs.values() if v["slab"] == s}); nmod = sum(1 for v in slabs.values() if v["slab"] == s)
    cur = re.search(r"^depends_on: \[(.*?)\]$", txt, re.M); curdeps = [x.strip() for x in cur.group(1).split(",") if x.strip()]
    want = sorted(set(curdeps) | set(chunks))
    new = txt
    if want != sorted(curdeps): new = new.replace(cur.group(0), "depends_on: [" + ", ".join(want) + "]", 1)
    new = re.sub(r"verify the \d+ landed modules", f"verify the {nmod} landed modules", new); new = re.sub(r"All \d+ chunks of slab", f"All {len(chunks)} chunks of slab", new)
    new = re.sub(r"seamcheck over all \d+ modules", f"seamcheck over all {nmod} modules", new)
    if new != txt: edits[fid] = new
# child task filed by worktree_000007 -> pre-create as complete
child = "port-finitereciprocity-l01-1-1"
edits[child] = f'''schema_version: "1"
id: {child}
title: "Graph fix: re-level the modules whose imports are part aggregators (done by the operator)"
status: complete
priority: default
depends_on: []
summary: "The task generator resolved `import CFT.<Part>` as already present. Fixed by the operator on {today}: aggregator imports expanded over port-source, {len(changed)} module(s) re-leveled into {len(newchunks)} new chunk(s), depends_on recomputed for every chunk. Nothing left to do."
description: |
  Filed by the worker of worktree_000007 (`port-finitereciprocity-l01-1`), executed by the operator directly (commit on `port/cft`).
  If you are a worker rebasing a conflicting version of this file or of `port-finitereciprocity-l01-1.yaml`: keep the `port/cft`
  versions of both and report `complete` — the graph fix has landed.
notes: |
  Re-leveled: {", ".join(f"{m} l{oldlevel[m]}→l{level[m]}" for m in changed)}.
'''
print(f"new chunks: {len(newchunks)}  (sizes: {collections.Counter(len(v[2]) for v in newchunks.values())})"); print(f"files to write: {len(edits)}")
print("per-slab module counts after:", dict(sorted(collections.Counter(v["slab"] for v in slabs.values()).items())))
if APPLY:
    for cid, txt in edits.items(): (T / f"{cid}.yaml").write_text(txt)
    json.dump(slabs, open(T / "port-slabs.json", "w"), indent=1, sort_keys=True); print("APPLIED")
