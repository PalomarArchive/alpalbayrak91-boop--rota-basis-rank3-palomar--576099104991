/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.Matroid.Rank.ENat

@[expose] public section

/-!
# Rota's Basis Conjecture for Rank at Most 3

The theorem statement is copied verbatim from
`FormalConjectures/Wikipedia/RotaBasisConjecture.lean` of
`google-deepmind/formal-conjectures` (`8d74a57aadafa82413b97f04af34c2b363427eef`).
-/

namespace RotaBasisConjecture

open Function

/-- Rota's basis conjecture holds for matroids of rank at most 3 [Cha95]. -/
theorem rota_basis_conjecture.variants.rank_le_three {α : Type*} (M : Matroid α) (n : ℕ)
    (hn : n ≤ 3) (hr : M.eRank = n) (B : Fin n → Set α) (hB : ∀ i, M.IsBase (B i))
    (hdisj : Pairwise (Disjoint on B)) :
    ∃ C : Fin n → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
      ∀ i j, (C i ∩ B j).ncard = 1 := by
  sorry

end RotaBasisConjecture
