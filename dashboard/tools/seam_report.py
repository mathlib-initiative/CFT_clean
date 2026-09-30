#!/usr/bin/env python3
"""Post-process seamcheck.py outputs into the numbers a port standard needs.

Inputs: JSON files from seamcheck.py for (a) a Mathlib sample -- defines the CONVENTION SET: constants
that Mathlib's own theorems must unfold at default transparency; (b) any number of CFT trees.

Per failing declaration (load-bearing set L, minimised):
  ours        -- some c ∈ L is a CFT.* definition           (fixable here: @[implicit_reducible] / API lemma)
  convention  -- L ⊆ convention set                         (Mathlib-grade; not debt)
  upstream    -- otherwise (non-CFT constants Mathlib-grade proofs do not unfold)  (roadmap / Mathlib PR)
  unknown     -- not captured / not minimised
Cross-cut with declared (visible marker on the declaration or file) vs hidden.

Usage: python3 dashboard/tools/seam_report.py --mathlib ml.json --tree NAME=path.json [--tree …] [--md out.md]
"""
import argparse, json
from collections import Counter, defaultdict

def load(p):
    return json.load(open(p))

import re
from pathlib import Path

_SRC_CACHE = {}
DECL_RE = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*(theorem|lemma)\s+(\S+)")
RFL_BODIES = ("rfl", "by rfl", "Iso.refl _", ".rfl", "Iff.rfl", "HEq.rfl", "le_rfl", "le_refl _", "by simp", "by simp;", "(rfl)")

def rfl_api(repo, module, name):
    """True when the theorem's source body is a bare definitional proof (`:= rfl`, `:= by rfl`, …):
    the intended unfolding point of a definition, not a seam to remove."""
    path = Path(repo) / (module.replace(".", "/") + ".lean")
    if path not in _SRC_CACHE:
        _SRC_CACHE[path] = path.read_text(encoding="utf-8", errors="ignore").split("\n") if path.exists() else []
    lines = _SRC_CACHE[path]
    short = name.split(".")[-1]
    for i, l in enumerate(lines):
        m = DECL_RE.match(l)
        if m and (m.group(2) == short or m.group(2).endswith("." + short)):
            j = i
            while j < len(lines) and not DECL_RE.match(lines[j]) if j > i else True:
                j += 1
                if j >= len(lines) or (j > i and DECL_RE.match(lines[j])):
                    break
            body = "\n".join(lines[i:j])
            k = body.rfind(":=")
            if k < 0:
                return False
            tail = re.sub(r"--.*", "", body[k + 2:]).strip()
            return tail in RFL_BODIES or tail.startswith("rfl\n") or tail == "by\n  rfl"
    return False

def ours_set(f):
    """`ours` by declaring module (seamcheck's `needs_ours`); the `CFT.` name prefix only for old JSON."""
    if isinstance(f.get("needs_ours"), list):
        return set(f["needs_ours"])
    return {c for c in (f.get("needs") or []) if c.startswith("CFT.") or c.startswith("_private.CFT.")}

def bucket(f, conv):
    L = f.get("needs") or []
    if not f.get("captured") or not L:
        return "unknown"
    if ours_set(f):
        return "ours"
    if all(c in conv for c in L):
        return "convention"
    return "upstream"

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mathlib", required=True)
    ap.add_argument("--tree", action="append", default=[], help="NAME=path.json")
    ap.add_argument("--md")
    ap.add_argument("--repo", action="append", default=[], help="NAME=repo-path (for rfl-api source lookup)")
    a = ap.parse_args()
    repos = dict(x.split("=", 1) for x in a.repo)
    ml = load(a.mathlib)
    conv = Counter()
    ml_checked = ml["summary"]["ok"] + ml["summary"]["fail"]
    for m in ml["modules"]:
        for f in m["fails"]:
            if f.get("captured"):
                for c in f["needs"]:
                    conv[c] += 1
    conv_set = set(conv)
    out = []
    P = out.append
    P(f"# Seam report\n")
    P(f"## Mathlib noise floor (convention set)\n")
    P(f"- modules {ml['summary']['modules']}, theorems checked {ml_checked}, failing strict check **{ml['summary']['fail']} ({ml['summary']['fail']/max(ml_checked,1):.1%})**, captured {ml['summary']['fail']-ml['summary'].get('not_captured',0)}")
    P(f"- convention set: **{len(conv_set)} constants** Mathlib-grade proofs unfold. Most frequent: " + ", ".join(f"`{c}`×{n}" for c, n in conv.most_common(15)) + "\n")
    tables = {}
    for spec in a.tree:
        name, path = spec.split("=", 1)
        d = load(path)
        s = d["summary"]
        checked = s["ok"] + s["fail"]
        B = Counter(); BH = Counter(); ours_consts = Counter(); upstream_consts = Counter(); rflapi = Counter()
        rows = []
        for m in d["modules"]:
            mb = Counter(); mbh = Counter()
            for f in m["fails"]:
                if name in repos and rfl_api(repos[name], m["module"], f["name"]):
                    rflapi["all"] += 1
                    if not f["declared"]:
                        rflapi["hidden"] += 1
                    b0 = bucket(f, conv_set); rflapi[b0] += 1
                    continue
                b = bucket(f, conv_set); B[b] += 1; mb[b] += 1
                if not f["declared"]:
                    BH[b] += 1; mbh[b] += 1
                if b == "ours":
                    for c in ours_set(f):
                        ours_consts[c] += 1
                if b == "upstream":
                    ours_f = ours_set(f)
                    for c in f["needs"]:
                        if c not in conv_set and c not in ours_f:
                            upstream_consts[c] += 1
            rows.append((m["module"].split(".")[-1], m["lines"], m["ok"] + m["fail"], m["fail"], m["fail_hidden"], mbh["ours"], mbh["upstream"], mbh["convention"], m["hb_timeout"]))
        lines = s["lines"]
        P(f"## {name}\n")
        P(f"- modules {s['modules']}, lines {lines}, theorems checked {checked}, HB-timeouts {s['hb_timeout']}, not captured {s.get('not_captured',0)}")
        P(f"- strict-check failures **{s['fail']} ({s['fail']/max(checked,1):.1%})** → declared {s['fail_declared']}, hidden {s['fail_hidden']}")
        P(f"- definitional API lemmas (`:= rfl`-style bodies; the intended unfolding points, excluded below): {rflapi['all']} (hidden {rflapi['hidden']}; of which ours {rflapi['ours']}, upstream {rflapi['upstream']})")
        P(f"- buckets (all remaining failures): ours **{B['ours']}**, upstream {B['upstream']}, convention {B['convention']}, unknown {B['unknown']}")
        P(f"- buckets (hidden only): ours **{BH['ours']}**, upstream {BH['upstream']}, convention {BH['convention']}, unknown {BH['unknown']}")
        if lines:
            P(f"- densities per 100 lines: hidden-ours **{100*BH['ours']/lines:.3f}**, hidden-upstream {100*BH['upstream']/lines:.3f}, hidden-convention {100*BH['convention']/lines:.3f}, all-hidden {100*s['fail_hidden']/lines:.3f}")
        P(f"- per 100 theorems: hidden-ours **{100*BH['ours']/max(checked,1):.1f}**, hidden-upstream {100*BH['upstream']/max(checked,1):.1f}")
        P(f"- top CFT definitions the proofs must unfold (implicit_reducible / API-lemma candidates): " + ", ".join(f"`{c}`×{n}" for c, n in ours_consts.most_common(15)))
        P(f"- top non-convention upstream constants: " + ", ".join(f"`{c}`×{n}" for c, n in upstream_consts.most_common(12)) + "\n")
        P("| module | lines | thms | fail | hidden | hid-ours | hid-upstream | hid-conv | HB-timeout |")
        P("|---|---:|---:|---:|---:|---:|---:|---:|---:|")
        for r in sorted(rows, key=lambda r: -r[5])[:25]:
            P("| " + " | ".join(str(x) for x in r) + " |")
        P("")
        tables[name] = dict(B=B, BH=BH, ours=ours_consts, checked=checked, lines=lines, s=s)
    text = "\n".join(out)
    print(text)
    if a.md:
        open(a.md, "w").write(text)

if __name__ == "__main__":
    main()
