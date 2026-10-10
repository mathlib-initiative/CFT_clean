#!/usr/bin/env python3
"""
gen_mapping.py — expand part_map.py into a complete, whole-tree module mapping.

Reads every CFT/**.lean module, applies PART_MAP + FILE_OVERRIDES, and emits
reshape-mapping.json: for each old dotted module name,
  { "old_path", "new_module", "new_path", "old_ns", "new_ns", "has_home", "flagged" }

"flagged" is True when the module needs per-module JUDGMENT (mixed part with namespace="",
or a ForMathlib file with no override yet) — the mechanical apply step SKIPS flagged
modules' namespace rewrite but still MOVES them to a provisional path, so nothing is lost
and the human/swarm sees exactly what still needs a decision.

Prints a coverage report: how many modules are auto-mapped vs flagged, per part.
Read-only; writes only reshape-mapping.json. No git, no builds.

Usage: python3 scripts/reshape/gen_mapping.py [--out reshape-mapping.json]
"""
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from part_map import PART_MAP, FILE_OVERRIDES  # noqa: E402

ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
CFT_DIR = os.path.join(ROOT, "CFT")

NS_RE = re.compile(r"^namespace\s+(CFT(?:\.[A-Za-z0-9_']+)*)\s*$")


def module_of(path):
    """CFT/TateNakayama/Theorem.lean -> CFT.TateNakayama.Theorem"""
    rel = os.path.relpath(path, ROOT)
    return rel[:-5].replace(os.sep, ".")


def primary_ns(path):
    """First `namespace CFT....` line in the file, or None."""
    with open(path, encoding="utf-8") as fh:
        for line in fh:
            m = NS_RE.match(line.rstrip())
            if m:
                return m.group(1)
    return None


def main():
    out = "reshape-mapping.json"
    if "--out" in sys.argv:
        out = sys.argv[sys.argv.index("--out") + 1]

    modules = []
    for dirpath, _, files in os.walk(CFT_DIR):
        for f in files:
            if f.endswith(".lean"):
                modules.append(os.path.join(dirpath, f))
    # include the top-level aggregators CFT/<Part>.lean (walk already does)

    mapping = {}
    per_part = {}  # part -> [auto, flagged]
    for path in sorted(modules):
        mod = module_of(path)
        parts = mod.split(".")
        # part = segment after "CFT"; aggregator files CFT.<Part> have len 2
        part = parts[1] if len(parts) >= 2 else "(root)"
        tail = ".".join(parts[2:])  # may be "" for an aggregator CFT.<Part>
        per_part.setdefault(part, [0, 0])

        override = FILE_OVERRIDES.get(mod)
        flagged = False
        if override is not None:
            home_prefix, new_ns = override
        elif part in PART_MAP:
            home_prefix, new_ns, _has = PART_MAP[part]
            if home_prefix is None:  # ForMathlib: needs per-file override
                flagged = True
                home_prefix = "ForMathlib"  # provisional, keep in place
                new_ns = ""
            if new_ns == "":  # mixed part: path moves, namespace deferred
                flagged = True
        else:
            flagged = True
            home_prefix, new_ns = part, ""  # unknown part: leave in place

        has_home = PART_MAP.get(part, (None, None, None))[2]
        new_module = "CFT." + home_prefix + (("." + tail) if tail else "")
        new_path = os.path.join("CFT", *new_module.split(".")[1:]) + ".lean"
        old_ns = primary_ns(path)

        mapping[mod] = {
            "old_path": os.path.relpath(path, ROOT),
            "new_module": new_module,
            "new_path": new_path,
            "old_ns": old_ns,
            "new_ns": new_ns or (old_ns or ""),
            "has_home": has_home,
            "flagged": flagged,
        }
        per_part[part][1 if flagged else 0] += 1

    with open(os.path.join(ROOT, out), "w", encoding="utf-8") as fh:
        json.dump(mapping, fh, indent=1, sort_keys=True)

    total = len(mapping)
    auto = sum(1 for v in mapping.values() if not v["flagged"])
    print(f"wrote {out}: {total} modules, {auto} auto-mapped, {total - auto} flagged")
    print(f"{'part':<22}{'auto':>6}{'flagged':>9}  home")
    for part in sorted(per_part):
        a, fl = per_part[part]
        home = PART_MAP.get(part, (None, None, None))
        tag = "existing" if home[2] else ("NEW" if home[2] is False else "per-file")
        print(f"  {part:<20}{a:>6}{fl:>9}  {tag}")


if __name__ == "__main__":
    main()
