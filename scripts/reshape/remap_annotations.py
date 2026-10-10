#!/usr/bin/env python3
"""Remap dashboard/annotations.json `occurrences` keys across the reshape.

The upstream-ready reshape (55b899244 -> HEAD) renamed almost every CFT module
file (Mathlib-mirror layout) and unfolded CFT/ForMathlib/. The dashboard's
curated per-occurrence analysis lives in annotations.json under `occurrences`,
keyed `module::option=value::decl`. Only the `module` component is a file-path
(dotted); `option`, `value` and `decl` are unchanged by the reshape. So we
rewrite each key's module prefix via git's rename map and leave the rest intact.

Ground truth for the map is `git diff -M --name-status <pre> HEAD` (actual moves),
not a guess. Keys whose old module has no detected rename are left as-is (they
stay reported as `resolved`, which is honest). Deterministic; prints a report.
"""
import json
import subprocess
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent.parent
ANN = REPO / "dashboard" / "annotations.json"
PRE = "55b899244"  # pre-reshape main tip (parent of the reshape commit)


def path_to_module(p: str) -> str:
    return p.removesuffix(".lean").replace("/", ".")


def rename_map() -> dict[str, str]:
    out = subprocess.run(
        ["git", "diff", "-M30%", "--name-status", PRE, "HEAD", "--", "CFT/", "CFT.lean"],
        cwd=REPO, capture_output=True, text=True, check=True,
    ).stdout
    m: dict[str, str] = {}
    for line in out.splitlines():
        parts = line.split("\t")
        if parts[0].startswith("R") and len(parts) == 3:
            old, new = parts[1], parts[2]
            if old.endswith(".lean") and new.endswith(".lean"):
                m[path_to_module(old)] = path_to_module(new)
    return m


def main() -> None:
    rmap = rename_map()
    print(f"rename map: {len(rmap)} module renames")
    data = json.loads(ANN.read_text(encoding="utf-8"))
    occ = data["occurrences"]
    new_occ: dict[str, dict] = {}
    remapped = unchanged_same = unmapped = collisions = 0
    unmapped_mods: set[str] = set()
    for key, val in occ.items():
        if "::" not in key:
            new_occ[key] = val
            continue
        mod, rest = key.split("::", 1)
        if mod in rmap:
            newmod = rmap[mod]
            newkey = f"{newmod}::{rest}"
            if newmod != mod:
                remapped += 1
            else:
                unchanged_same += 1
        else:
            newkey = key
            unmapped += 1
            unmapped_mods.add(mod)
        if newkey in new_occ:
            collisions += 1
            print(f"  COLLISION: {newkey} (from {key})")
        new_occ[newkey] = val
    print(f"occurrences: {len(occ)} -> {len(new_occ)}")
    print(f"  remapped (module changed): {remapped}")
    print(f"  module unchanged by reshape: {unchanged_same}")
    print(f"  unmapped (no rename found): {unmapped}")
    if unmapped_mods:
        print("  unmapped modules:")
        for mod in sorted(unmapped_mods):
            print(f"    {mod}")
    if collisions:
        sys.exit(f"ABORT: {collisions} key collisions after remap")
    if "--write" in sys.argv:
        data["occurrences"] = new_occ
        note = data.get("migration_note", "")
        add = ("; 2026-10-10 upstream-ready reshape: occurrences remapped "
               f"across {len(rmap)} module renames (55b899244->reshaped tree)")
        data["migration_note"] = note + add
        ANN.write_text(json.dumps(data, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
        print("WROTE", ANN.relative_to(REPO))
    else:
        print("(dry run; pass --write to apply)")


if __name__ == "__main__":
    main()
