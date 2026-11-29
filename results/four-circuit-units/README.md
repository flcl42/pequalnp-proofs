# Circuit results for four P vs NP desk units

| Desk unit | Posted bound | Result | Evidence |
| --- | --- | --- | --- |
| L-meta-54300 | At most 10 gates | Exactly 11 | Exhaustive search and an 11-gate witness |
| L-meta-53696 | At most 12 gates | Exactly 13 | Exhaustive search and a 13-gate witness |
| L-meta-54301 | At most 10 gates | Exactly 11 | Exhaustive search, an 11-gate witness, and a replayable SAT certificate for the reduced lower bound |
| L-meta-7290 | At least 63 gates | The minimum lies between 37 and 63, inclusive | Lean proofs of the lower bound of 37 and a construction attaining 63 |

The first three units concern AND/OR circuits on the 24 inputs that select one row and one column of a 4-by-6 graph. The verifier evaluates each witness on every input. To rule out a smaller circuit, it fixes necessary inputs to zero, accounting for a gate saved at each deletion, then exhausts the remaining circuit search. The search discards a state if its live wires cannot distinguish a required positive input from a negative one using monotone gates.

From this directory, run the Python checks with assertions enabled. The second command replays the included proof of unsatisfiability and requires no SAT solver.

```sh
python verify_graph_units.py
python check_54301.py --verify 54301-reduced-7.lrat.gz
```

For L-meta-7290 the final OR of the two designated wires is external to the gate count. The requested 63-gate lower bound remains open in this work. To check the two endpoints with the repository's pinned Lean toolchain and built dependencies, run the following commands from the repository's `lean` directory.

```sh
lake build PEqualNP.Defs
lake env lean ../results/four-circuit-units/Plane7290Partial.lean
lake env lean -j 1 ../results/four-circuit-units/Plane7290Upper.lean
```

The Python programs `check_7290.py` and `resynthesize_7290.py` also test local replacements in 63-gate constructions. These searches cover the indicated rewrites. The lower-bound proof adapts the branching argument from [L-meta-1484](../../lean/PEqualNP/Outside/L_meta_1484.lean).
