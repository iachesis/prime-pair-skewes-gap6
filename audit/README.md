# Two ways to check the result

The [Lean report](formal/AxiomAudit.log) lists the axioms used by the proof.
The [numerical calculation](computational/README.md) counts the pairs
independently and encloses the discrepancy in rational intervals.

The finite and real theorems have the same 342 axiom names. Three are
`propext`, `Classical.choice` and `Quot.sound`. The other 339 come from
`native_decide`. The [inventory](formal/TCB_AUDIT.json) groups them by
calculation. Passing to real cutoffs adds no native equality.

Run `uv run --no-project python audit/check_tcb.py` from the repository
root to compare the report with the Lean imports and the inventory.
This reads the saved output. To run Lean itself, follow
[REPRODUCE.md](../REPRODUCE.md).
