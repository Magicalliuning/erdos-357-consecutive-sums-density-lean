# Zero Lower Density for Sequences with Distinct Consecutive Sums (Erdos 357)

Unconditional pure-Mathlib Lean 4 formalization of `Erdos357.erdos_357.variants.infinite_set_lower_density` from `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/357.lean`).

## Proof Overview

Self-contained proof counting consecutive interval sums of lengths 1..K below X and deriving a contradiction with the divergence of the harmonic series whenever lower density is positive.

## Structure

- `Challenge.lean`: Exact problem definitions and statement.
- `Erdos357ConsecutiveSums.lean`: Self-contained pure-Mathlib proof.
- `Solution.lean`: Interface module matching `Challenge.lean` without `sorry`.
- `comparator.json` & `scripts/verify-comparator.sh`: Palomar Registry Comparator verification setup (Lean 4.35.0, NanoDa, `con-ron`).

## Verification

```bash
lake build
./scripts/verify-comparator.sh
```
