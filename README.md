# Rota's Basis Conjecture for Rank at Most 3 (`RotaBasisConjecture.rota_basis_conjecture.variants.rank_le_three`), in Lean 4

This repository contains a machine-checked Lean 4 proof of `RotaBasisConjecture.rota_basis_conjecture.variants.rank_le_three` from [`FormalConjectures/Wikipedia/RotaBasisConjecture.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/RotaBasisConjecture.lean) in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures):

- **`RotaBasisConjecture.rota_basis_conjecture.variants.rank_le_three`**: For every type `α`, every matroid `M : Matroid α` of rank `n ≤ 3` (`M.eRank = n`), and every family `B : Fin n → Set α` of `n` pairwise disjoint bases of `M`, there exists a family `C : Fin n → Set α` of `n` pairwise disjoint bases of `M` such that `(C i ∩ B j).ncard = 1` for all `i, j : Fin n` (Wendy Chan, 1995).

The target theorem statement in `Challenge.lean` matches `FormalConjectures/Wikipedia/RotaBasisConjecture.lean` (`8d74a57aadafa82413b97f04af34c2b363427eef`) character-for-character.

## Proof overview

1. **Ranks `n = 0, 1, 2` (`rota_rank2`)**: Rank `0` is vacuous via `Fin.elim0`; rank `1` takes `C = B`; rank `2` applies matroid basis exchange (`Matroid.IsBase.exchange`) across `B 0 = {a0, a1}` and `B 1 = {b0, b1}` to extract either the direct pairing `{a0, b0}, {a1, b1}` or the cross pairing `{a0, b1}, {a1, b0}`.
2. **3x3 Hall matching (`hall3_aux`, `hall3`, `initial_matching3`)**: On `Fin 3 × Fin 3`, if every row and column has at least one valid entry and no `2 × 2` zero submatrix exists, there is a bijection `σ : Fin 3 → Fin 3` selecting valid entries. Applying this to `M.Indep {a i, b j}` yields an initial independent matching between `B 0` and `B 1`.
3. **Rank 3 closure-line case analysis (`solve_from_distinct_no_common`, `solve_equal3_01`, `solve_distinct3_c2`, `rota_rank3`)**: If two matched pairs span the same rank-2 flat (`M.closure {a i, b (π i)}`), transposing those two indices produces three pairwise distinct rank-2 flats with no common element from `B 2`. If all three flats are distinct and share an element `c k ∈ B 2`, symmetry reduction (`perm_a`, `perm_b`, `perm_c`, `swap_ab`) and subcase analysis on `M.closure {c 2}` (`case_2c_01`, `case_2b_a0`, `case_2a_step`) construct a transversal basis triple via `hall3`.

## Scope and disclosure

- **Proved**: `RotaBasisConjecture.rota_basis_conjecture.variants.rank_le_three` in full generality over arbitrary `α : Type*` and `M : Matroid α`. Small constant index/cardinality checks on `Fin 2`, `Fin 3`, and `ℕ∞` (`(2 : ℕ∞) ≤ 1`, `(3 : ℕ∞) ≤ 2`, distinctness of `0, 1, 2`) use Lean's standard kernel `decide` (zero `native_decide`).
- **Not proved**: The open general conjecture `rota_basis_conjecture` for `n ≥ 4`, `rota_basis_conjecture.variants.vector_space`, and the higher-rank variants `prime_sub_one` and `halfway`.

## Layout

- `Challenge.lean`: verbatim target theorem statement with `sorry` and narrow `Mathlib.Combinatorics.Matroid.Rank.ENat` import.
- `Solution.lean` & `RotaBasisRank3.lean`: root solution modules exporting the proved declaration.
- `RotaBasisRank3/Chan1995.lean`: full unconditional proof of `RotaBasisConjecture.rota_basis_conjecture.variants.rank_le_three` (`1143` lines).
- `comparator.json`, `formalization.yaml`: [Palomar](https://palomar-registry.org/) configuration and v0.4 metadata.

## Checking

```text
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

Built with Lean `v4.37.0-rc1` and Mathlib pinned in `lake-manifest.json`. The theorem depends only on the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Provenance and disclosure

All Lean source code was written by AI coding agents and mechanically checked by Lean, NanoDa, and `con-ron` via `lake comparator`; no human edited the Lean source or reviewed the proof line by line. Full provenance metadata is recorded in `formalization.yaml`.

Palomar submissions go through <https://submit.palomar-registry.org/>.

## References

- W. Chan, *An exchange property of matroid*, Discrete Mathematics 146 (1995), no. 1–3, 299–302, <https://doi.org/10.1016/0012-365X(94)00071-3>.
