#!/usr/bin/env python3
"""Self-test for `seamcheck.source_markers` (no Lean, no build): the source-marker side of the
seam checker, which decides `declared` vs `hidden` for rule 2.

Run:  python3 dashboard/tools/test_seamcheck_markers.py

Regression cases, all measured on real layouts in `CFT/ProfiniteCohomology/*.lean`
(task port-profinitecohomology-l01-2-3):

  * a `set_option … in` marker is attached to its declaration *above the docstring* (Lean requires
    that order), so a fixed 3-line window with a `^`-anchored, non-MULTILINE regex saw it only when
    the docstring happened to be exactly one line long;
  * the marker of declaration *n+1* must not be read as a marker of declaration *n* (its lines sit
    between the two);
  * prose in a docstring that quotes the marker is not a marker;
  * `change` / `erw` in a proof body are recorded, but they do not declare a transparency seam;
  * an `@[simp] theorem … := rfl` one-liner ends the upward walk of the declaration below it (its
    marker is its own; task port-slab-14-finalize-1).
"""
from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from seamcheck import source_markers  # noqa: E402

MARK = "set_option backward.isDefEq.respectTransparency false in"

SRC = f"""\
import CFT.Foundations.Basic

namespace CFT.Test

/-- Plain lemma, no marker. -/
theorem plain (n : \u2115) : n = n := rfl

-- A note about why the seam cannot be removed here.
{MARK}
/-- **Marked, long docstring.** Line two of the docstring.
Line three, so the marker is five lines above the `theorem` line \u2014 the natural layout
that the old fixed window could not see. -/
-- blueprint.tex foundations:x
@[simp]
theorem marked_after_docstring (n : \u2115) : n + 0 = n := by
  change n = n
  rfl

/-- No marker of its own: the marker above belongs to `marked_after_docstring`,
and the one below belongs to `marked_below`. -/
theorem unmarked_between (n : \u2115) : n = n := by
  have h : n = n := rfl
  erw [h]

set_option maxHeartbeats 400000 in
/-- Marker attached with a blank line in between. -/

theorem marked_below (n : \u2115) : n = n := rfl

/-- A docstring that merely quotes `{MARK}`
in prose is not a marker. -/
theorem quoted_only (n : \u2115) : n = n := rfl

{MARK}
@[simp] theorem oneliner (n : \u2115) : n = n := rfl
theorem after_oneliner (n : \u2115) : n = n := rfl

end CFT.Test
"""

FILE_LEVEL = "set_option maxHeartbeats 800000\n\ntheorem a : True := trivial\n"


def main() -> int:
    tmp = Path(__file__).resolve().parent.parent.parent / ".lake" / "seamcheck-markers-test.lean"
    tmp.parent.mkdir(parents=True, exist_ok=True)
    tmp.write_text(SRC, encoding="utf-8")
    m, file_core, _ = source_markers(tmp)
    bad = []

    def expect(name, core, change=None, erw=None):
        got = m.get(name)
        if got is None:
            bad.append(f"{name}: not found"); return
        if got["marker_core"] != core:
            bad.append(f"{name}: marker_core {got['marker_core']}, expected {core}")
        if change is not None and got["marker_change"] != change:
            bad.append(f"{name}: marker_change {got['marker_change']}, expected {change}")
        if erw is not None and got["marker_erw"] != erw:
            bad.append(f"{name}: marker_erw {got['marker_erw']}, expected {erw}")

    expect("plain", False, change=False, erw=False)
    expect("marked_after_docstring", True, change=True)         # marker above docstring + comment + attribute
    expect("unmarked_between", False, erw=True)                 # neighbours' markers must not leak in
    expect("marked_below", True)                                # blank line between marker and docstring
    expect("quoted_only", False)                                # prose is not a marker
    # task port-slab-14-finalize-1: an `@[…] theorem …` one-liner is a declaration, not an attribute line of the
    # next one -- walking past it leaked its own marker to `after_oneliner`
    expect("oneliner", True)
    expect("after_oneliner", False)
    if file_core:
        bad.append("file_core: True, expected False")

    tmp.write_text(FILE_LEVEL, encoding="utf-8")
    _, file_core2, _ = source_markers(tmp)
    if not file_core2:
        bad.append("file-level set_option not detected")
    tmp.unlink(missing_ok=True)

    if bad:
        print("FAIL:\n  " + "\n  ".join(bad))
        return 1
    print("OK: 8 marker-attachment cases")
    return 0


if __name__ == "__main__":
    sys.exit(main())
