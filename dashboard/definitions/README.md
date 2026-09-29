# Definition ledger (PORT_STANDARD.md rule 3)

One file per load-bearing `CFT.*` definition: `dashboard/definitions/<Fully.Qualified.Name>.json`, e.g.
`dashboard/definitions/CFT.Cyclic.augmentation.json`. One file per definition means two chunks ported in
parallel never edit the same file — the shared `dashboard/definitions.json` dict caused merge races and
is now legacy (still read by the gate, never extended).

```json
{"definition": "CFT.Part.Module.name",
 "verdict": "tagged" | "api-lemma" | "restructured" | "deferred" | "difficult",
 "tried": [{"fix": "...", "outcome": "...", "evidence": "..."}],
 "reason": "...", "task": "port-...", "date": "YYYY-MM-DD"}
```

`deferred` = the fix is verified but lands in another task (`task` required). `difficult` = the seam is intrinsic; needs a non-empty `tried` with `outcome` and `evidence` on every entry, and a `reason`.
Written once; later seams on the same definition cite the file and move on.
