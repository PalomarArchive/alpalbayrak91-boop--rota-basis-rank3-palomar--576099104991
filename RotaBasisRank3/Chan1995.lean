/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Combinatorics.Matroid.Closure
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Rota's Basis Conjecture for Rank <= 3

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Target: FormalConjectures/Wikipedia/RotaBasisConjecture.lean
Theorem: `RotaBasisConjecture.rota_basis_conjecture.variants.rank_le_three`
Reference: Wendy Chan (1995), "An exchange property of matroid", Discrete Mathematics 146, 299-302.

## What IS proved
This file proves `RotaBasisConjecture.rota_basis_conjecture.variants.rank_le_three` in full generality:
for EVERY type `α`, EVERY matroid `M : Matroid α`, EVERY `n ≤ 3` with `M.eRank = n`, and EVERY
family `B : Fin n → Set α` of `n` pairwise disjoint bases of `M`, there exists a family
`C : Fin n → Set α` of `n` pairwise disjoint bases of `M` such that `(C i ∩ B j).ncard = 1`
for all `i, j : Fin n`.

## What is NOT proved
This file does NOT prove the full Rota Basis Conjecture for general `n ≥ 4`, nor the variants
`vector_space`, `prime_sub_one`, or `halfway`.
-/

namespace RotaBasisConjecture

open Function

section Helpers

variable {α : Type*}

private lemma subset_of_sdiff_eq_empty {A B : Set α} (h : A \ B = ∅) : A ⊆ B := by
  intro x hx
  by_contra hxB
  exact Set.eq_empty_iff_forall_notMem.mp h x ⟨hx, hxB⟩

private lemma fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> simp

private lemma isBase_of_indep_encard {M : Matroid α} {I : Set α} {n : ℕ}
    (hr : M.eRank = n) (hI : M.Indep I) (hcard : I.encard = n) : M.IsBase I := by
  obtain ⟨B, hB, hIB⟩ := hI.exists_isBase_superset
  have h1 : (B \ I).encard + I.encard = B.encard := Set.encard_sdiff_add_encard_of_subset hIB
  rw [hcard, hB.encard_eq_eRank, hr] at h1
  have h2 : (B \ I).encard = 0 := by
    cases h : (B \ I).encard with
    | top => simp [h] at h1
    | coe k =>
      rw [h] at h1
      norm_cast at h1
      have hk : k = 0 := by omega
      simp [hk]
  have hBI : B ⊆ I := subset_of_sdiff_eq_empty (Set.encard_eq_zero.mp h2)
  exact (Set.Subset.antisymm hIB hBI) ▸ hB

private lemma encard_pair_of_ne {x y : α} (h : x ≠ y) : ({x, y} : Set α).encard = 2 := by
  rw [Set.encard_insert_of_notMem (by simpa), Set.encard_singleton]
  rfl

private lemma encard_triple_of_ne {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Set α).encard = 3 := by
  rw [Set.encard_insert_of_notMem (by simp [hxy, hxz]),
      Set.encard_insert_of_notMem (by simp [hyz]), Set.encard_singleton]
  rfl

private lemma indep_triple_of_notMem_closure {M : Matroid α} {x y z : α}
    (hxy : M.Indep {x, y}) (hzE : z ∈ M.E) (hz : z ∉ M.closure {x, y}) :
    M.Indep {x, y, z} := by
  have heq : ({x, y, z} : Set α) = insert z {x, y} := by
    ext w; simp [or_comm, or_left_comm]
  rw [heq]
  exact hxy.insert_indep_iff.mpr (Or.inl ⟨hzE, hz⟩)

private lemma isBase_triple_of_notMem_closure {M : Matroid α} (hr : M.eRank = 3) {x y z : α}
    (hxy : M.Indep {x, y}) (hxy_ne : x ≠ y) (hzE : z ∈ M.E) (hz : z ∉ M.closure {x, y}) :
    M.IsBase {x, y, z} := by
  have hzx : x ≠ z := by
    rintro rfl
    exact hz (M.subset_closure {x, y} hxy.subset_ground (by simp))
  have hzy : y ≠ z := by
    rintro rfl
    exact hz (M.subset_closure {x, y} hxy.subset_ground (by simp))
  exact isBase_of_indep_encard hr (indep_triple_of_notMem_closure hxy hzE hz)
    (encard_triple_of_ne hxy_ne hzx hzy)

private lemma closure_pair_eq_of_indep_subset {M : Matroid α} {x y u v : α}
    (huv : M.Indep {u, v}) (huv_ne : u ≠ v)
    (hu : u ∈ M.closure {x, y}) (hv : v ∈ M.closure {x, y}) :
    M.closure {u, v} = M.closure {x, y} := by
  have hsub : ({u, v} : Set α) ⊆ M.closure {x, y} := by
    intro w hw
    rcases hw with rfl | rfl <;> assumption
  obtain ⟨I, hI, huvI⟩ := huv.subset_isBasis_of_subset hsub (M.closure_subset_ground _)
  have hIcard_le : I.encard ≤ 2 := by
    calc I.encard = M.eRk (M.closure {x, y}) := hI.encard_eq_eRk
      _ = M.eRk {x, y} := M.eRk_closure_eq {x, y}
      _ ≤ ({x, y} : Set α).encard := M.eRk_le_encard {x, y}
      _ ≤ 2 := by
        by_cases h : x = y
        · subst h; simp
        · rw [encard_pair_of_ne h]
  have huv_card : ({u, v} : Set α).encard = 2 := encard_pair_of_ne huv_ne
  have hIcard_eq : I.encard = 2 := le_antisymm hIcard_le (huv_card ▸ Set.encard_le_encard huvI)
  have h1 : (I \ {u, v}).encard + ({u, v} : Set α).encard = I.encard :=
    Set.encard_sdiff_add_encard_of_subset huvI
  rw [huv_card, hIcard_eq] at h1
  have h2 : (I \ {u, v}).encard = 0 := by
    cases h : (I \ {u, v}).encard with
    | top => simp [h] at h1
    | coe k =>
      rw [h] at h1
      norm_cast at h1
      have hk : k = 0 := by omega
      simp [hk]
  have hIeq : ({u, v} : Set α) = I :=
    Set.Subset.antisymm huvI (subset_of_sdiff_eq_empty (Set.encard_eq_zero.mp h2))
  rw [hIeq, hI.closure_eq_closure, M.closure_closure]

private lemma closure_singleton_eq_of_mem {M : Matroid α} {x y : α}
    (hy : M.Indep {y}) (hym : y ∈ M.closure {x}) : M.closure {y} = M.closure {x} := by
  have hsub : ({y} : Set α) ⊆ M.closure {x} := Set.singleton_subset_iff.mpr hym
  obtain ⟨I, hI, hyI⟩ := hy.subset_isBasis_of_subset hsub (M.closure_subset_ground _)
  have hIcard_le : I.encard ≤ 1 := by
    calc I.encard = M.eRk (M.closure {x}) := hI.encard_eq_eRk
      _ = M.eRk {x} := M.eRk_closure_eq {x}
      _ ≤ ({x} : Set α).encard := M.eRk_le_encard {x}
      _ = 1 := Set.encard_singleton x
  have hy_card : ({y} : Set α).encard = 1 := Set.encard_singleton y
  have hIcard_eq : I.encard = 1 := le_antisymm hIcard_le (hy_card ▸ Set.encard_le_encard hyI)
  have h1 : (I \ {y}).encard + ({y} : Set α).encard = I.encard :=
    Set.encard_sdiff_add_encard_of_subset hyI
  rw [hy_card, hIcard_eq] at h1
  have h2 : (I \ {y}).encard = 0 := by
    cases h : (I \ {y}).encard with
    | top => simp [h] at h1
    | coe k =>
      rw [h] at h1
      norm_cast at h1
      have hk : k = 0 := by omega
      simp [hk]
  have hIeq : ({y} : Set α) = I :=
    Set.Subset.antisymm hyI (subset_of_sdiff_eq_empty (Set.encard_eq_zero.mp h2))
  rw [hIeq, hI.closure_eq_closure, M.closure_closure]

private lemma closure_singleton_at_most_one_of_indep {M : Matroid α} {x u v : α}
    (huv : M.Indep {u, v}) (huv_ne : u ≠ v)
    (hu : u ∈ M.closure {x}) (hv : v ∈ M.closure {x}) : False := by
  have hsub : ({u, v} : Set α) ⊆ M.closure {x} := by
    intro w hw; rcases hw with rfl | rfl <;> assumption
  have h1 : (2 : ℕ∞) ≤ 1 := by
    calc (2 : ℕ∞) = ({u, v} : Set α).encard := (encard_pair_of_ne huv_ne).symm
      _ = M.eRk {u, v} := huv.eRk_eq_encard.symm
      _ ≤ M.eRk (M.closure {x}) := M.eRk_mono hsub
      _ = M.eRk {x} := M.eRk_closure_eq {x}
      _ ≤ ({x} : Set α).encard := M.eRk_le_encard {x}
      _ = 1 := Set.encard_singleton x
  exact absurd h1 (by decide)

private lemma closure_pair_not_superset_base {M : Matroid α} (hr : M.eRank = 3)
    {x y : α} {C : Set α} (hC : M.IsBase C) (hsub : C ⊆ M.closure {x, y}) : False := by
  have h1 : (3 : ℕ∞) ≤ 2 := by
    calc (3 : ℕ∞) = M.eRank := hr.symm
      _ = C.encard := hC.encard_eq_eRank.symm
      _ = M.eRk C := hC.indep.eRk_eq_encard.symm
      _ ≤ M.eRk (M.closure {x, y}) := M.eRk_mono hsub
      _ = M.eRk {x, y} := M.eRk_closure_eq {x, y}
      _ ≤ ({x, y} : Set α).encard := M.eRk_le_encard {x, y}
      _ ≤ 2 := by
        by_cases h : x = y
        · subst h; simp
        · rw [encard_pair_of_ne h]
  exact absurd h1 (by decide)

private lemma indep_pair_iff_notMem_closure {M : Matroid α} {x y : α}
    (hxy : x ≠ y) (hx : M.Indep {x}) (hyE : y ∈ M.E) :
    M.Indep {x, y} ↔ y ∉ M.closure {x} := by
  have heq : ({x, y} : Set α) = insert y {x} := by ext w; simp [or_comm]
  rw [heq, hx.insert_indep_iff]
  constructor
  · rintro (⟨_, h⟩ | h)
    · exact h
    · exact False.elim (hxy (Set.mem_singleton_iff.mp h).symm)
  · intro h; exact Or.inl ⟨hyE, h⟩

/-! ### 3x3 Hall Matching Lemma -/

private lemma bij_id3 : Bijective (![0, 1, 2] : Fin 3 → Fin 3) :=
  ⟨fun x y h => by fin_cases x <;> fin_cases y <;> simp_all,
   fun y => by fin_cases y <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]⟩

private lemma bij_021 : Bijective (![0, 2, 1] : Fin 3 → Fin 3) :=
  ⟨fun x y h => by fin_cases x <;> fin_cases y <;> simp_all,
   fun y => by fin_cases y <;> [exact ⟨0, rfl⟩; exact ⟨2, rfl⟩; exact ⟨1, rfl⟩]⟩

private lemma bij_102 : Bijective (![1, 0, 2] : Fin 3 → Fin 3) :=
  ⟨fun x y h => by fin_cases x <;> fin_cases y <;> simp_all,
   fun y => by fin_cases y <;> [exact ⟨1, rfl⟩; exact ⟨0, rfl⟩; exact ⟨2, rfl⟩]⟩

private lemma bij_120 : Bijective (![1, 2, 0] : Fin 3 → Fin 3) :=
  ⟨fun x y h => by fin_cases x <;> fin_cases y <;> simp_all,
   fun y => by fin_cases y <;> [exact ⟨2, rfl⟩; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]⟩

private lemma bij_201 : Bijective (![2, 0, 1] : Fin 3 → Fin 3) :=
  ⟨fun x y h => by fin_cases x <;> fin_cases y <;> simp_all,
   fun y => by fin_cases y <;> [exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨0, rfl⟩]⟩

private lemma bij_210 : Bijective (![2, 1, 0] : Fin 3 → Fin 3) :=
  ⟨fun x y h => by fin_cases x <;> fin_cases y <;> simp_all,
   fun y => by fin_cases y <;> [exact ⟨2, rfl⟩; exact ⟨1, rfl⟩; exact ⟨0, rfl⟩]⟩

private lemma hall3_aux (P : Fin 3 → Fin 3 → Prop)
    (h00 : P 0 0)
    (hrow : ∀ i, ∃ j, P i j)
    (hcol : ∀ j, ∃ i, P i j)
    (h2 : ∀ i₁ i₂, i₁ ≠ i₂ → ∀ j₁ j₂, j₁ ≠ j₂ →
      ¬(¬P i₁ j₁ ∧ ¬P i₁ j₂ ∧ ¬P i₂ j₁ ∧ ¬P i₂ j₂)) :
    ∃ σ : Fin 3 → Fin 3, Bijective σ ∧ ∀ i, P i (σ i) := by
  by_cases h1122 : P 1 1 ∧ P 2 2
  · exact ⟨![0, 1, 2], bij_id3, fun i => by fin_cases i <;> [exact h00; exact h1122.1; exact h1122.2]⟩
  by_cases h1221 : P 1 2 ∧ P 2 1
  · exact ⟨![0, 2, 1], bij_021, fun i => by fin_cases i <;> [exact h00; exact h1221.1; exact h1221.2]⟩
  by_cases h1 : ¬P 1 1 ∧ ¬P 1 2
  · have h10 : P 1 0 := by
      obtain ⟨j, hj⟩ := hrow 1
      fin_cases j <;> [exact hj; exact absurd hj h1.1; exact absurd hj h1.2]
    have h2or : P 2 1 ∨ P 2 2 := by
      by_contra h; push Not at h
      exact h2 1 2 (by decide) 1 2 (by decide) ⟨h1.1, h1.2, h.1, h.2⟩
    rcases h2or with h21 | h22
    · by_cases h02 : P 0 2
      · exact ⟨![2, 0, 1], bij_201, fun i => by fin_cases i <;> [exact h02; exact h10; exact h21]⟩
      · have h22 : P 2 2 := by
          obtain ⟨i, hi⟩ := hcol 2
          fin_cases i <;> [exact absurd hi h02; exact absurd hi h1.2; exact hi]
        have h01 : P 0 1 := by
          by_contra h01
          exact h2 0 1 (by decide) 1 2 (by decide) ⟨h01, h02, h1.1, h1.2⟩
        exact ⟨![1, 0, 2], bij_102, fun i => by fin_cases i <;> [exact h01; exact h10; exact h22]⟩
    · by_cases h01 : P 0 1
      · exact ⟨![1, 0, 2], bij_102, fun i => by fin_cases i <;> [exact h01; exact h10; exact h22]⟩
      · have h21 : P 2 1 := by
          obtain ⟨i, hi⟩ := hcol 1
          fin_cases i <;> [exact absurd hi h01; exact absurd hi h1.1; exact hi]
        have h02 : P 0 2 := by
          by_contra h02
          exact h2 0 1 (by decide) 1 2 (by decide) ⟨h01, h02, h1.1, h1.2⟩
        exact ⟨![2, 0, 1], bij_201, fun i => by fin_cases i <;> [exact h02; exact h10; exact h21]⟩
  by_cases h2r : ¬P 2 1 ∧ ¬P 2 2
  · have h20 : P 2 0 := by
      obtain ⟨j, hj⟩ := hrow 2
      fin_cases j <;> [exact hj; exact absurd hj h2r.1; exact absurd hj h2r.2]
    have h1or : P 1 1 ∨ P 1 2 := by
      by_contra h; push Not at h
      exact h2 1 2 (by decide) 1 2 (by decide) ⟨h.1, h.2, h2r.1, h2r.2⟩
    rcases h1or with h11 | h12
    · by_cases h02 : P 0 2
      · exact ⟨![2, 1, 0], bij_210, fun i => by fin_cases i <;> [exact h02; exact h11; exact h20]⟩
      · have h12 : P 1 2 := by
          obtain ⟨i, hi⟩ := hcol 2
          fin_cases i <;> [exact absurd hi h02; exact hi; exact absurd hi h2r.2]
        have h01 : P 0 1 := by
          by_contra h01
          exact h2 0 2 (by decide) 1 2 (by decide) ⟨h01, h02, h2r.1, h2r.2⟩
        exact ⟨![1, 2, 0], bij_120, fun i => by fin_cases i <;> [exact h01; exact h12; exact h20]⟩
    · by_cases h01 : P 0 1
      · exact ⟨![1, 2, 0], bij_120, fun i => by fin_cases i <;> [exact h01; exact h12; exact h20]⟩
      · have h11 : P 1 1 := by
          obtain ⟨i, hi⟩ := hcol 1
          fin_cases i <;> [exact absurd hi h01; exact hi; exact absurd hi h2r.1]
        have h02 : P 0 2 := by
          by_contra h02
          exact h2 0 2 (by decide) 1 2 (by decide) ⟨h01, h02, h2r.1, h2r.2⟩
        exact ⟨![2, 1, 0], bij_210, fun i => by fin_cases i <;> [exact h02; exact h11; exact h20]⟩
  by_cases hc1 : ¬P 1 1 ∧ ¬P 2 1
  · have h12 : P 1 2 := by by_contra h; exact h1 ⟨hc1.1, h⟩
    have h22 : P 2 2 := by by_contra h; exact h2r ⟨hc1.2, h⟩
    have h01 : P 0 1 := by
      obtain ⟨i, hi⟩ := hcol 1
      fin_cases i <;> [exact hi; exact absurd hi hc1.1; exact absurd hi hc1.2]
    by_cases h10 : P 1 0
    · exact ⟨![1, 0, 2], bij_102, fun i => by fin_cases i <;> [exact h01; exact h10; exact h22]⟩
    · have h20 : P 2 0 := by
        by_contra h20
        exact h2 1 2 (by decide) 0 1 (by decide) ⟨h10, hc1.1, h20, hc1.2⟩
      exact ⟨![1, 2, 0], bij_120, fun i => by fin_cases i <;> [exact h01; exact h12; exact h20]⟩
  · have hc2 : ¬P 1 2 ∧ ¬P 2 2 := by
      constructor
      · intro h12
        have h21 : ¬P 2 1 := fun h => h1221 ⟨h12, h⟩
        have h11 : P 1 1 := by by_contra h; exact hc1 ⟨h, h21⟩
        have h22 : ¬P 2 2 := fun h => h1122 ⟨h11, h⟩
        exact h2r ⟨h21, h22⟩
      · intro h22
        have h11 : ¬P 1 1 := fun h => h1122 ⟨h, h22⟩
        have h21 : P 2 1 := by by_contra h; exact hc1 ⟨h11, h⟩
        have h12 : ¬P 1 2 := fun h => h1221 ⟨h, h21⟩
        exact h1 ⟨h11, h12⟩
    have h11 : P 1 1 := by by_contra h; exact h1 ⟨h, hc2.1⟩
    have h21 : P 2 1 := by by_contra h; exact h2r ⟨h, hc2.2⟩
    have h02 : P 0 2 := by
      obtain ⟨i, hi⟩ := hcol 2
      fin_cases i <;> [exact hi; exact absurd hi hc2.1; exact absurd hi hc2.2]
    by_cases h10 : P 1 0
    · exact ⟨![2, 0, 1], bij_201, fun i => by fin_cases i <;> [exact h02; exact h10; exact h21]⟩
    · have h20 : P 2 0 := by
        by_contra h20
        exact h2 1 2 (by decide) 0 2 (by decide) ⟨h10, hc2.1, h20, hc2.2⟩
      exact ⟨![2, 1, 0], bij_210, fun i => by fin_cases i <;> [exact h02; exact h11; exact h20]⟩

private lemma hall3 (P : Fin 3 → Fin 3 → Prop)
    (hrow : ∀ i, ∃ j, P i j)
    (hcol : ∀ j, ∃ i, P i j)
    (h2 : ∀ i₁ i₂, i₁ ≠ i₂ → ∀ j₁ j₂, j₁ ≠ j₂ →
      ¬(¬P i₁ j₁ ∧ ¬P i₁ j₂ ∧ ¬P i₂ j₁ ∧ ¬P i₂ j₂)) :
    ∃ σ : Fin 3 → Fin 3, Bijective σ ∧ ∀ i, P i (σ i) := by
  obtain ⟨j0, hj0⟩ := hrow 0
  fin_cases j0
  · exact hall3_aux P hj0 hrow hcol h2
  · let s : Fin 3 → Fin 3 := ![1, 0, 2]
    have hs : Bijective s := bij_102
    obtain ⟨τ, hτb, hτ⟩ := hall3_aux (fun i j => P i (s j)) hj0
      (fun i => let ⟨j, hj⟩ := hrow i; let ⟨k, hk⟩ := hs.2 j; ⟨k, hk.symm ▸ hj⟩)
      (fun j => hcol (s j))
      (fun i₁ i₂ hi j₁ j₂ hj => h2 i₁ i₂ hi (s j₁) (s j₂) (fun h => hj (hs.1 h)))
    exact ⟨s ∘ τ, hs.comp hτb, hτ⟩
  · let s : Fin 3 → Fin 3 := ![2, 1, 0]
    have hs : Bijective s := bij_210
    obtain ⟨τ, hτb, hτ⟩ := hall3_aux (fun i j => P i (s j)) hj0
      (fun i => let ⟨j, hj⟩ := hrow i; let ⟨k, hk⟩ := hs.2 j; ⟨k, hk.symm ▸ hj⟩)
      (fun j => hcol (s j))
      (fun i₁ i₂ hi j₁ j₂ hj => h2 i₁ i₂ hi (s j₁) (s j₂) (fun h => hj (hs.1 h)))
    exact ⟨s ∘ τ, hs.comp hτb, hτ⟩

/-! ### Rank 3 Rota Setup and Core Lemmas -/

private structure Rota3Data (M : Matroid α) where
  hr : M.eRank = 3
  a : Fin 3 → α
  b : Fin 3 → α
  c : Fin 3 → α
  ha : M.IsBase {a 0, a 1, a 2}
  hb : M.IsBase {b 0, b 1, b 2}
  hc : M.IsBase {c 0, c 1, c 2}
  ha_inj : Injective a
  hb_inj : Injective b
  hc_inj : Injective c
  hab : ∀ i j, a i ≠ b j
  hac : ∀ i j, a i ≠ c j
  hbc : ∀ i j, b i ≠ c j

private def Rota3Sol {M : Matroid α} (D : Rota3Data M) : Prop :=
  ∃ (π σ : Fin 3 → Fin 3), Bijective π ∧ Bijective σ ∧
    ∀ i, M.IsBase {D.a i, D.b (π i), D.c (σ i)}

private lemma triple_perm_eq (f : Fin 3 → α) (ρ : Fin 3 → Fin 3) (hρ : Bijective ρ) :
    ({f (ρ 0), f (ρ 1), f (ρ 2)} : Set α) = {f 0, f 1, f 2} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl)
    · rcases fin3_cases (ρ 0) with h | h | h <;> simp [h]
    · rcases fin3_cases (ρ 1) with h | h | h <;> simp [h]
    · rcases fin3_cases (ρ 2) with h | h | h <;> simp [h]
  · rintro (rfl | rfl | rfl)
    · obtain ⟨k, hk⟩ := hρ.2 0; rcases fin3_cases k with rfl | rfl | rfl <;> simp [hk]
    · obtain ⟨k, hk⟩ := hρ.2 1; rcases fin3_cases k with rfl | rfl | rfl <;> simp [hk]
    · obtain ⟨k, hk⟩ := hρ.2 2; rcases fin3_cases k with rfl | rfl | rfl <;> simp [hk]

private lemma Rota3Data.a_mem {M : Matroid α} (D : Rota3Data M) (i : Fin 3) : D.a i ∈ M.E :=
  D.ha.subset_ground (by fin_cases i <;> simp)

private lemma Rota3Data.b_mem {M : Matroid α} (D : Rota3Data M) (i : Fin 3) : D.b i ∈ M.E :=
  D.hb.subset_ground (by fin_cases i <;> simp)

private lemma Rota3Data.c_mem {M : Matroid α} (D : Rota3Data M) (i : Fin 3) : D.c i ∈ M.E :=
  D.hc.subset_ground (by fin_cases i <;> simp)

private lemma Rota3Data.a_indep_singleton {M : Matroid α} (D : Rota3Data M) (i : Fin 3) :
    M.Indep {D.a i} :=
  D.ha.indep.subset (by intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx; fin_cases i <;> simp)

private lemma Rota3Data.b_indep_singleton {M : Matroid α} (D : Rota3Data M) (i : Fin 3) :
    M.Indep {D.b i} :=
  D.hb.indep.subset (by intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx; fin_cases i <;> simp)

private lemma Rota3Data.c_indep_singleton {M : Matroid α} (D : Rota3Data M) (i : Fin 3) :
    M.Indep {D.c i} :=
  D.hc.indep.subset (by intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx; fin_cases i <;> simp)

private lemma Rota3Data.a_indep_pair {M : Matroid α} (D : Rota3Data M) (i j : Fin 3) :
    M.Indep {D.a i, D.a j} :=
  D.ha.indep.subset (by intro x hx; rcases hx with rfl | rfl <;> [fin_cases i <;> simp; fin_cases j <;> simp])

private lemma Rota3Data.b_indep_pair {M : Matroid α} (D : Rota3Data M) (i j : Fin 3) :
    M.Indep {D.b i, D.b j} :=
  D.hb.indep.subset (by intro x hx; rcases hx with rfl | rfl <;> [fin_cases i <;> simp; fin_cases j <;> simp])

private lemma Rota3Data.c_indep_pair {M : Matroid α} (D : Rota3Data M) (i j : Fin 3) :
    M.Indep {D.c i, D.c j} :=
  D.hc.indep.subset (by intro x hx; rcases hx with rfl | rfl <;> [fin_cases i <;> simp; fin_cases j <;> simp])

private def Rota3Data.perm_a {M : Matroid α} (D : Rota3Data M) (ρ : Fin 3 → Fin 3) (hρ : Bijective ρ) :
    Rota3Data M :=
  { hr := D.hr
    a := D.a ∘ ρ, b := D.b, c := D.c
    ha := by simpa [triple_perm_eq D.a ρ hρ] using D.ha
    hb := D.hb, hc := D.hc
    ha_inj := D.ha_inj.comp hρ.1, hb_inj := D.hb_inj, hc_inj := D.hc_inj
    hab := fun i j => D.hab (ρ i) j, hac := fun i j => D.hac (ρ i) j, hbc := D.hbc }

private def Rota3Data.perm_b {M : Matroid α} (D : Rota3Data M) (ρ : Fin 3 → Fin 3) (hρ : Bijective ρ) :
    Rota3Data M :=
  { hr := D.hr
    a := D.a, b := D.b ∘ ρ, c := D.c
    ha := D.ha
    hb := by simpa [triple_perm_eq D.b ρ hρ] using D.hb
    hc := D.hc
    ha_inj := D.ha_inj, hb_inj := D.hb_inj.comp hρ.1, hc_inj := D.hc_inj
    hab := fun i j => D.hab i (ρ j), hac := D.hac, hbc := fun i j => D.hbc (ρ i) j }

private def Rota3Data.perm_c {M : Matroid α} (D : Rota3Data M) (ρ : Fin 3 → Fin 3) (hρ : Bijective ρ) :
    Rota3Data M :=
  { hr := D.hr
    a := D.a, b := D.b, c := D.c ∘ ρ
    ha := D.ha, hb := D.hb
    hc := by simpa [triple_perm_eq D.c ρ hρ] using D.hc
    ha_inj := D.ha_inj, hb_inj := D.hb_inj, hc_inj := D.hc_inj.comp hρ.1
    hab := D.hab, hac := fun i j => D.hac i (ρ j), hbc := fun i j => D.hbc i (ρ j) }

private def Rota3Data.swap_ab {M : Matroid α} (D : Rota3Data M) : Rota3Data M :=
  { hr := D.hr, a := D.b, b := D.a, c := D.c
    ha := D.hb, hb := D.ha, hc := D.hc
    ha_inj := D.hb_inj, hb_inj := D.ha_inj, hc_inj := D.hc_inj
    hab := fun i j => (D.hab j i).symm, hac := D.hbc, hbc := D.hac }

private lemma Rota3Sol.of_perm_a {M : Matroid α} (D : Rota3Data M) (ρ : Fin 3 → Fin 3) (hρ : Bijective ρ)
    (h : Rota3Sol (D.perm_a ρ hρ)) : Rota3Sol D := by
  obtain ⟨π, σ, hπ, hσ, hbase⟩ := h
  let ρinv := Function.surjInv hρ.2
  have hρinv_r : ∀ i, ρ (ρinv i) = i := fun i => Function.surjInv_eq hρ.2 i
  have hρinv_b : Bijective ρinv := by
    refine ⟨fun x y hxy => ?_, fun y => ⟨ρ y, hρ.1 (hρinv_r (ρ y))⟩⟩
    calc x = ρ (ρinv x) := (hρinv_r x).symm
      _ = ρ (ρinv y) := by rw [hxy]
      _ = y := hρinv_r y
  refine ⟨π ∘ ρinv, σ ∘ ρinv, hπ.comp hρinv_b, hσ.comp hρinv_b, fun i => ?_⟩
  have := hbase (ρinv i)
  simpa [Rota3Data.perm_a, hρinv_r i] using this

private lemma Rota3Sol.of_perm_b {M : Matroid α} (D : Rota3Data M) (ρ : Fin 3 → Fin 3) (hρ : Bijective ρ)
    (h : Rota3Sol (D.perm_b ρ hρ)) : Rota3Sol D := by
  obtain ⟨π, σ, hπ, hσ, hbase⟩ := h
  exact ⟨ρ ∘ π, σ, hρ.comp hπ, hσ, hbase⟩

private lemma Rota3Sol.of_perm_c {M : Matroid α} (D : Rota3Data M) (ρ : Fin 3 → Fin 3) (hρ : Bijective ρ)
    (h : Rota3Sol (D.perm_c ρ hρ)) : Rota3Sol D := by
  obtain ⟨π, σ, hπ, hσ, hbase⟩ := h
  exact ⟨π, ρ ∘ σ, hπ, hρ.comp hσ, hbase⟩

private lemma Rota3Sol.of_swap_ab {M : Matroid α} (D : Rota3Data M)
    (h : Rota3Sol D.swap_ab) : Rota3Sol D := by
  obtain ⟨π, σ, hπ, hσ, hbase⟩ := h
  let πinv := Function.surjInv hπ.2
  have hπinv_r : ∀ i, π (πinv i) = i := fun i => Function.surjInv_eq hπ.2 i
  have hπinv_b : Bijective πinv := by
    refine ⟨fun x y hxy => ?_, fun y => ⟨π y, hπ.1 (hπinv_r (π y))⟩⟩
    calc x = π (πinv x) := (hπinv_r x).symm
      _ = π (πinv y) := by rw [hxy]
      _ = y := hπinv_r y
  refine ⟨πinv, σ ∘ πinv, hπinv_b, hσ.comp hπinv_b, fun i => ?_⟩
  have h1 := hbase (πinv i)
  have hset : ({D.b (πinv i), D.a (π (πinv i)), D.c (σ (πinv i))} : Set α) =
      {D.a i, D.b (πinv i), D.c (σ (πinv i))} := by
    rw [hπinv_r i]; ext x; simp [or_left_comm]
  simpa [Rota3Data.swap_ab, hset] using h1

private lemma solve_from_distinct_no_common {M : Matroid α} (D : Rota3Data M)
    (π : Fin 3 → Fin 3) (hπ : Bijective π)
    (hind : ∀ i, M.Indep {D.a i, D.b (π i)})
    (hdist : Pairwise (fun i₁ i₂ => M.closure {D.a i₁, D.b (π i₁)} ≠ M.closure {D.a i₂, D.b (π i₂)}))
    (hnocom : ∀ j, ∃ i, D.c j ∉ M.closure {D.a i, D.b (π i)}) :
    Rota3Sol D := by
  let L : Fin 3 → Set α := fun i => M.closure {D.a i, D.b (π i)}
  have hrow : ∀ i, ∃ j, D.c j ∉ L i := by
    intro i
    by_contra h; push Not at h
    exact closure_pair_not_superset_base D.hr D.hc (by
      intro x hx; rcases hx with rfl | rfl | rfl <;> [exact h 0; exact h 1; exact h 2])
  have h2 : ∀ i₁ i₂, i₁ ≠ i₂ → ∀ j₁ j₂, j₁ ≠ j₂ →
      ¬(¬(D.c j₁ ∉ L i₁) ∧ ¬(D.c j₂ ∉ L i₁) ∧ ¬(D.c j₁ ∉ L i₂) ∧ ¬(D.c j₂ ∉ L i₂)) := by
    rintro i₁ i₂ hi j₁ j₂ hj ⟨h11, h12, h21, h22⟩
    push Not at h11 h12 h21 h22
    have e1 := closure_pair_eq_of_indep_subset (D.c_indep_pair j₁ j₂) (fun h => hj (D.hc_inj h)) h11 h12
    have e2 := closure_pair_eq_of_indep_subset (D.c_indep_pair j₁ j₂) (fun h => hj (D.hc_inj h)) h21 h22
    exact hdist hi (e1.symm.trans e2)
  obtain ⟨σ, hσ, hP⟩ := hall3 (fun i j => D.c j ∉ L i) hrow hnocom h2
  exact ⟨π, σ, hπ, hσ, fun i => isBase_triple_of_notMem_closure D.hr (hind i)
    (D.hab i (π i)) (D.c_mem (σ i)) (hP i)⟩

private lemma solve_equal3_01 {M : Matroid α} (D : Rota3Data M)
    (π : Fin 3 → Fin 3) (hπ : Bijective π)
    (hind : ∀ i, M.Indep {D.a i, D.b (π i)})
    (heq : M.closure {D.a 0, D.b (π 0)} = M.closure {D.a 1, D.b (π 1)}) :
    Rota3Sol D := by
  let L := M.closure {D.a 0, D.b (π 0)}
  have ha0 : D.a 0 ∈ L := M.subset_closure _ (hind 0).subset_ground (by simp)
  have hb0 : D.b (π 0) ∈ L := M.subset_closure _ (hind 0).subset_ground (by simp)
  have ha1 : D.a 1 ∈ L := by
    change D.a 1 ∈ M.closure {D.a 0, D.b (π 0)}
    rw [heq]; exact M.subset_closure _ (hind 1).subset_ground (by simp)
  have hb1 : D.b (π 1) ∈ L := by
    change D.b (π 1) ∈ M.closure {D.a 0, D.b (π 0)}
    rw [heq]; exact M.subset_closure _ (hind 1).subset_ground (by simp)
  have ha2 : D.a 2 ∉ L := by
    intro h
    exact closure_pair_not_superset_base D.hr D.ha (by
      intro x hx; rcases hx with rfl | rfl | rfl <;> assumption)
  have hb2 : D.b (π 2) ∉ L := by
    intro h
    refine closure_pair_not_superset_base D.hr (x := D.a 0) (y := D.b (π 0)) D.hb ?_
    intro x hx
    have hmem : ∃ k : Fin 3, D.b (π k) = x := by
      rcases hx with rfl | rfl | rfl
      · obtain ⟨k, hk⟩ := hπ.2 0; exact ⟨k, by rw [hk]⟩
      · obtain ⟨k, hk⟩ := hπ.2 1; exact ⟨k, by rw [hk]⟩
      · obtain ⟨k, hk⟩ := hπ.2 2; exact ⟨k, by rw [hk]⟩
    obtain ⟨k, rfl⟩ := hmem
    fin_cases k <;> assumption
  let π' : Fin 3 → Fin 3 := π ∘ ![0, 2, 1]
  have hπ' : Bijective π' := hπ.comp bij_021
  have hind' : ∀ i, M.Indep {D.a i, D.b (π' i)} := by
    intro i; fin_cases i
    · exact hind 0
    · dsimp [π']
      rw [indep_pair_iff_notMem_closure (D.hab 1 (π 2)) (D.a_indep_singleton 1) (D.b_mem (π 2))]
      intro hm
      have hsub : M.closure {D.a 1} ⊆ L := by
        simpa [L] using M.closure_subset_closure_of_subset_closure (Set.singleton_subset_iff.mpr ha1)
      exact hb2 (hsub hm)
    · dsimp [π']
      have hcomm : ({D.a 2, D.b (π 1)} : Set α) = {D.b (π 1), D.a 2} := Set.pair_comm _ _
      rw [hcomm, indep_pair_iff_notMem_closure (D.hab 2 (π 1)).symm (D.b_indep_singleton (π 1)) (D.a_mem 2)]
      intro hm
      have hsub : M.closure {D.b (π 1)} ⊆ L := by
        simpa [L] using M.closure_subset_closure_of_subset_closure (Set.singleton_subset_iff.mpr hb1)
      exact ha2 (hsub hm)
  let L' : Fin 3 → Set α := fun i => M.closure {D.a i, D.b (π' i)}
  have h01 : L' 0 ≠ L' 1 := by
    intro h
    have : D.b (π 2) ∈ L' 0 := h ▸ M.subset_closure _ (hind' 1).subset_ground (by simp [π'])
    exact hb2 this
  have h02 : L' 0 ≠ L' 2 := by
    intro h
    have : D.a 2 ∈ L' 0 := h ▸ M.subset_closure _ (hind' 2).subset_ground (by simp [π'])
    exact ha2 this
  have h12 : L' 1 ≠ L' 2 := by
    intro h
    have ha1' : D.a 1 ∈ L' 1 := M.subset_closure _ (hind' 1).subset_ground (by simp [π'])
    have hb1' : D.b (π 1) ∈ L' 1 := h ▸ M.subset_closure _ (hind' 2).subset_ground (by simp [π'])
    have heq1 := closure_pair_eq_of_indep_subset (hind 1) (D.hab 1 (π 1)) ha1' hb1'
    exact h01 (heq.trans heq1)
  have hdist : Pairwise (fun i₁ i₂ => L' i₁ ≠ L' i₂) := by
    intro i₁ i₂ hij
    fin_cases i₁ <;> fin_cases i₂ <;> first | contradiction | exact h01 | exact Ne.symm h01 | exact h02 | exact Ne.symm h02 | exact h12 | exact Ne.symm h12
  have hnocom : ∀ j, ∃ i, D.c j ∉ L' i := by
    intro j
    by_contra h; push Not at h
    have hc0 : D.c j ∈ L := h 0
    have hc1 : D.c j ∈ L' 1 := h 1
    have hc2 : D.c j ∈ L' 2 := h 2
    have hca1 : D.c j ∈ M.closure {D.a 1} := by
      by_contra hnot
      have hind_ac : M.Indep {D.a 1, D.c j} :=
        (indep_pair_iff_notMem_closure (D.hac 1 j) (D.a_indep_singleton 1) (D.c_mem j)).mpr hnot
      have e1 := closure_pair_eq_of_indep_subset hind_ac (D.hac 1 j) ha1 hc0
      have e2 := closure_pair_eq_of_indep_subset hind_ac (D.hac 1 j)
        (M.subset_closure _ (hind' 1).subset_ground (by simp [π'])) hc1
      exact h01 (e1.symm.trans e2)
    have hcb1 : D.c j ∈ M.closure {D.b (π 1)} := by
      by_contra hnot
      have hind_bc : M.Indep {D.b (π 1), D.c j} :=
        (indep_pair_iff_notMem_closure (D.hbc (π 1) j) (D.b_indep_singleton (π 1)) (D.c_mem j)).mpr hnot
      have e1 := closure_pair_eq_of_indep_subset hind_bc (D.hbc (π 1) j) hb1 hc0
      have e2 := closure_pair_eq_of_indep_subset hind_bc (D.hbc (π 1) j)
        (M.subset_closure _ (hind' 2).subset_ground (by simp [π'])) hc2
      exact h02 (e1.symm.trans e2)
    have hcl_eq : M.closure {D.a 1} = M.closure {D.b (π 1)} :=
      (closure_singleton_eq_of_mem (D.c_indep_singleton j) hca1).symm.trans
        (closure_singleton_eq_of_mem (D.c_indep_singleton j) hcb1)
    have ha1_in_b1 : D.a 1 ∈ M.closure {D.b (π 1)} :=
      hcl_eq ▸ M.subset_closure {D.a 1} (D.a_indep_singleton 1).subset_ground (by simp)
    have hcomm : ({D.b (π 1), D.a 1} : Set α) = {D.a 1, D.b (π 1)} := Set.pair_comm _ _
    have := (indep_pair_iff_notMem_closure (D.hab 1 (π 1)).symm (D.b_indep_singleton (π 1)) (D.a_mem 1)).mp
      (hcomm ▸ hind 1)
    exact this ha1_in_b1
  exact solve_from_distinct_no_common D π' hπ' hind' hdist hnocom

private lemma try_matching3 {M : Matroid α} (D : Rota3Data M)
    (π : Fin 3 → Fin 3) (hπ : Bijective π)
    (hind : ∀ i, M.Indep {D.a i, D.b (π i)}) :
    Rota3Sol D ∨
      (Pairwise (fun i₁ i₂ => M.closure {D.a i₁, D.b (π i₁)} ≠ M.closure {D.a i₂, D.b (π i₂)}) ∧
       ∃ k : Fin 3, ∀ i, D.c k ∈ M.closure {D.a i, D.b (π i)}) := by
  let L : Fin 3 → Set α := fun i => M.closure {D.a i, D.b (π i)}
  by_cases h01 : L 0 = L 1
  · exact Or.inl (solve_equal3_01 D π hπ hind h01)
  by_cases h02 : L 0 = L 2
  · let ρ : Fin 3 → Fin 3 := ![0, 2, 1]
    have hsol := solve_equal3_01 (D.perm_a ρ bij_021) (π ∘ ρ) (hπ.comp bij_021)
      (fun i => hind (ρ i)) h02
    exact Or.inl (Rota3Sol.of_perm_a D ρ bij_021 hsol)
  by_cases h12 : L 1 = L 2
  · let ρ : Fin 3 → Fin 3 := ![1, 2, 0]
    have hsol := solve_equal3_01 (D.perm_a ρ bij_120) (π ∘ ρ) (hπ.comp bij_120)
      (fun i => hind (ρ i)) h12
    exact Or.inl (Rota3Sol.of_perm_a D ρ bij_120 hsol)
  have hdist : Pairwise (fun i₁ i₂ => L i₁ ≠ L i₂) := by
    intro i₁ i₂ hij
    fin_cases i₁ <;> fin_cases i₂ <;> first | contradiction | exact h01 | exact Ne.symm h01 | exact h02 | exact Ne.symm h02 | exact h12 | exact Ne.symm h12
  by_cases hcom : ∃ k : Fin 3, ∀ i, D.c k ∈ L i
  · exact Or.inr ⟨hdist, hcom⟩
  · push Not at hcom
    exact Or.inl (solve_from_distinct_no_common D π hπ hind hdist hcom)

private lemma indep_cross_of_distinct_c2 {M : Matroid α} (D : Rota3Data M)
    (hind : ∀ i, M.Indep {D.a i, D.b i})
    (hdist : Pairwise (fun i₁ i₂ => M.closure {D.a i₁, D.b i₁} ≠ M.closure {D.a i₂, D.b i₂}))
    (hc2 : ∀ i, D.c 2 ∈ M.closure {D.a i, D.b i})
    {i j : Fin 3} (hij : i ≠ j) (hbj : D.b j ∉ M.closure {D.c 2}) :
    M.Indep {D.a i, D.b j} := by
  rw [indep_pair_iff_notMem_closure (D.hab i j) (D.a_indep_singleton i) (D.b_mem j)]
  intro hmem
  have hbj_Li : D.b j ∈ M.closure {D.a i, D.b i} :=
    (M.closure_subset_closure (by simp : ({D.a i} : Set α) ⊆ {D.a i, D.b i})) hmem
  have hbj_Lj : D.b j ∈ M.closure {D.a j, D.b j} :=
    M.subset_closure _ (hind j).subset_ground (by simp)
  have hind_cb : M.Indep {D.c 2, D.b j} :=
    (indep_pair_iff_notMem_closure (D.hbc j 2).symm (D.c_indep_singleton 2) (D.b_mem j)).mpr hbj
  have e1 := closure_pair_eq_of_indep_subset hind_cb (D.hbc j 2).symm (hc2 i) hbj_Li
  have e2 := closure_pair_eq_of_indep_subset hind_cb (D.hbc j 2).symm (hc2 j) hbj_Lj
  exact hdist hij (e1.symm.trans e2)

private lemma case_2c_01 {M : Matroid α} (D : Rota3Data M)
    (hind : ∀ i, M.Indep {D.a i, D.b i})
    (hdist : Pairwise (fun i₁ i₂ => M.closure {D.a i₁, D.b i₁} ≠ M.closure {D.a i₂, D.b i₂}))
    (hc2 : ∀ i, D.c 2 ∈ M.closure {D.a i, D.b i})
    (ha0 : D.a 0 ∈ M.closure {D.c 2}) (hb1 : D.b 1 ∈ M.closure {D.c 2}) : Rota3Sol D := by
  have hb0 : D.b 0 ∉ M.closure {D.c 2} := fun h =>
    closure_singleton_at_most_one_of_indep (D.b_indep_pair 0 1) (fun e => by cases D.hb_inj e) h hb1
  have hb2 : D.b 2 ∉ M.closure {D.c 2} := fun h =>
    closure_singleton_at_most_one_of_indep (D.b_indep_pair 1 2) (fun e => by cases D.hb_inj e) hb1 h
  have ha2 : D.a 2 ∉ M.closure {D.c 2} := fun h =>
    closure_singleton_at_most_one_of_indep (D.a_indep_pair 0 2) (fun e => by cases D.ha_inj e) ha0 h
  let π : Fin 3 → Fin 3 := ![2, 0, 1]
  have hind' : ∀ i, M.Indep {D.a i, D.b (π i)} := by
    intro i; fin_cases i
    · dsimp [π]
      rw [indep_pair_iff_notMem_closure (D.hab 0 2) (D.a_indep_singleton 0) (D.b_mem 2),
          closure_singleton_eq_of_mem (D.a_indep_singleton 0) ha0]
      exact hb2
    · exact indep_cross_of_distinct_c2 D hind hdist hc2 (by decide) hb0
    · dsimp [π]
      have hcomm : ({D.a 2, D.b 1} : Set α) = {D.b 1, D.a 2} := Set.pair_comm _ _
      rw [hcomm, indep_pair_iff_notMem_closure (D.hab 2 1).symm (D.b_indep_singleton 1) (D.a_mem 2),
          closure_singleton_eq_of_mem (D.b_indep_singleton 1) hb1]
      exact ha2
  have hL0 : M.closure {D.a 0, D.b 2} = M.closure {D.a 2, D.b 2} := by
    have ha0_L2 : D.a 0 ∈ M.closure {D.a 2, D.b 2} :=
      (M.closure_subset_closure_of_subset_closure (Set.singleton_subset_iff.mpr (hc2 2))) ha0
    have hb2_L2 : D.b 2 ∈ M.closure {D.a 2, D.b 2} :=
      M.subset_closure _ (hind 2).subset_ground (by simp)
    exact closure_pair_eq_of_indep_subset (hind' 0) (D.hab 0 2) ha0_L2 hb2_L2
  have hL2 : M.closure {D.a 2, D.b 1} = M.closure {D.a 2, D.b 2} := by
    have ha2_L2 : D.a 2 ∈ M.closure {D.a 2, D.b 2} :=
      M.subset_closure _ (hind 2).subset_ground (by simp)
    have hb1_L2 : D.b 1 ∈ M.closure {D.a 2, D.b 2} :=
      (M.closure_subset_closure_of_subset_closure (Set.singleton_subset_iff.mpr (hc2 2))) hb1
    exact closure_pair_eq_of_indep_subset (hind' 2) (D.hab 2 1) ha2_L2 hb1_L2
  rcases try_matching3 D π bij_201 hind' with hsol | ⟨hdist', _⟩
  · exact hsol
  · exact False.elim (hdist' (by decide : (0 : Fin 3) ≠ 2) (hL0.trans hL2.symm))

private lemma case_2b_a0 {M : Matroid α} (D : Rota3Data M)
    (hind : ∀ i, M.Indep {D.a i, D.b i})
    (hdist : Pairwise (fun i₁ i₂ => M.closure {D.a i₁, D.b i₁} ≠ M.closure {D.a i₂, D.b i₂}))
    (hc2 : ∀ i, D.c 2 ∈ M.closure {D.a i, D.b i})
    (ha0 : D.a 0 ∈ M.closure {D.c 2}) (hb : ∀ j, D.b j ∉ M.closure {D.c 2}) : Rota3Sol D := by
  have ha1 : D.a 1 ∉ M.closure {D.c 2} := fun h =>
    closure_singleton_at_most_one_of_indep (D.a_indep_pair 0 1) (fun e => by cases D.ha_inj e) ha0 h
  let π : Fin 3 → Fin 3 := ![1, 0, 2]
  have hind' : ∀ i, M.Indep {D.a i, D.b (π i)} := by
    intro i; fin_cases i
    · dsimp [π]
      rw [indep_pair_iff_notMem_closure (D.hab 0 1) (D.a_indep_singleton 0) (D.b_mem 1),
          closure_singleton_eq_of_mem (D.a_indep_singleton 0) ha0]
      exact hb 1
    · exact indep_cross_of_distinct_c2 D hind hdist hc2 (by decide) (hb 0)
    · exact hind 2
  rcases try_matching3 D π bij_102 hind' with hsol | ⟨_, k, hk⟩
  · exact hsol
  · have hL0 : M.closure {D.a 0, D.b 1} = M.closure {D.a 1, D.b 1} := by
      have ha0_L1 : D.a 0 ∈ M.closure {D.a 1, D.b 1} :=
        (M.closure_subset_closure_of_subset_closure (Set.singleton_subset_iff.mpr (hc2 1))) ha0
      have hb1_L1 : D.b 1 ∈ M.closure {D.a 1, D.b 1} :=
        M.subset_closure _ (hind 1).subset_ground (by simp)
      exact closure_pair_eq_of_indep_subset (hind' 0) (D.hab 0 1) ha0_L1 hb1_L1
    by_cases hk2 : k = 2
    · subst hk2
      have hc2_in : D.c 2 ∈ M.closure {D.a 1, D.b 0} := hk 1
      have hind_cb0 : M.Indep {D.c 2, D.b 0} :=
        (indep_pair_iff_notMem_closure (D.hbc 0 2).symm (D.c_indep_singleton 2) (D.b_mem 0)).mpr (hb 0)
      have hind_ca1 : M.Indep {D.c 2, D.a 1} :=
        (indep_pair_iff_notMem_closure (D.hac 1 2).symm (D.c_indep_singleton 2) (D.a_mem 1)).mpr ha1
      have e0 := closure_pair_eq_of_indep_subset hind_cb0 (D.hbc 0 2).symm (hc2 0)
        (M.subset_closure _ (hind 0).subset_ground (by simp))
      have e0' := closure_pair_eq_of_indep_subset hind_cb0 (D.hbc 0 2).symm hc2_in
        (M.subset_closure _ (hind' 1).subset_ground (by simp [π]))
      have e1 := closure_pair_eq_of_indep_subset hind_ca1 (D.hac 1 2).symm (hc2 1)
        (M.subset_closure _ (hind 1).subset_ground (by simp))
      have e1' := closure_pair_eq_of_indep_subset hind_ca1 (D.hac 1 2).symm hc2_in
        (M.subset_closure _ (hind' 1).subset_ground (by simp [π]))
      exact False.elim (hdist (by decide : (0 : Fin 3) ≠ 1) (e0.symm.trans (e0'.trans (e1'.symm.trans e1))))
    · have hck1 : D.c k ∈ M.closure {D.a 1, D.b 1} := hL0 ▸ hk 0
      have hck2 : D.c k ∈ M.closure {D.a 2, D.b 2} := hk 2
      have e1 := closure_pair_eq_of_indep_subset (D.c_indep_pair k 2) (fun h => hk2 (D.hc_inj h)) hck1 (hc2 1)
      have e2 := closure_pair_eq_of_indep_subset (D.c_indep_pair k 2) (fun h => hk2 (D.hc_inj h)) hck2 (hc2 2)
      exact False.elim (hdist (by decide : (1 : Fin 3) ≠ 2) (e1.symm.trans e2))

private lemma case_2a_step {M : Matroid α} (D : Rota3Data M)
    (hind : ∀ i, M.Indep {D.a i, D.b i})
    (hdist : Pairwise (fun i₁ i₂ => M.closure {D.a i₁, D.b i₁} ≠ M.closure {D.a i₂, D.b i₂}))
    (hc2 : ∀ i, D.c 2 ∈ M.closure {D.a i, D.b i})
    (ha : ∀ i, D.a i ∉ M.closure {D.c 2}) (hb : ∀ j, D.b j ∉ M.closure {D.c 2})
    (π : Fin 3 → Fin 3) (hπ : Bijective π)
    (i₁ i₂ i₃ : Fin 3) (h12 : i₁ ≠ i₂) (hπ1 : π i₁ = i₂) (hπ3 : π i₃ = i₃) :
    Rota3Sol D ∨ ∃ k : Fin 3, k ≠ 2 ∧ D.c k ∈ M.closure {D.a i₃, D.b i₃} := by
  have hind' : ∀ i, M.Indep {D.a i, D.b (π i)} := by
    intro i
    by_cases h : i = π i
    · rw [← h]; exact hind i
    · exact indep_cross_of_distinct_c2 D hind hdist hc2 h (hb (π i))
  rcases try_matching3 D π hπ hind' with hsol | ⟨_, k, hk⟩
  · exact Or.inl hsol
  · by_cases hk2 : k = 2
    · subst hk2
      have hind12 : M.Indep {D.a i₁, D.b i₂} := by simpa [hπ1] using hind' i₁
      have hc2_in : D.c 2 ∈ M.closure {D.a i₁, D.b i₂} := by simpa [hπ1] using hk i₁
      have hind_ca : M.Indep {D.c 2, D.a i₁} :=
        (indep_pair_iff_notMem_closure (D.hac i₁ 2).symm (D.c_indep_singleton 2) (D.a_mem i₁)).mpr (ha i₁)
      have hind_cb : M.Indep {D.c 2, D.b i₂} :=
        (indep_pair_iff_notMem_closure (D.hbc i₂ 2).symm (D.c_indep_singleton 2) (D.b_mem i₂)).mpr (hb i₂)
      have e1 := closure_pair_eq_of_indep_subset hind_ca (D.hac i₁ 2).symm (hc2 i₁)
        (M.subset_closure _ (hind i₁).subset_ground (by simp))
      have e1' := closure_pair_eq_of_indep_subset hind_ca (D.hac i₁ 2).symm hc2_in
        (M.subset_closure _ hind12.subset_ground (by simp))
      have e2 := closure_pair_eq_of_indep_subset hind_cb (D.hbc i₂ 2).symm (hc2 i₂)
        (M.subset_closure _ (hind i₂).subset_ground (by simp))
      have e2' := closure_pair_eq_of_indep_subset hind_cb (D.hbc i₂ 2).symm hc2_in
        (M.subset_closure _ hind12.subset_ground (by simp))
      exact False.elim (hdist h12 (e1.symm.trans (e1'.trans (e2'.symm.trans e2))))
    · exact Or.inr ⟨k, hk2, by simpa [hπ3] using hk i₃⟩

private lemma solve_distinct3_c2 {M : Matroid α} (D : Rota3Data M)
    (hind : ∀ i, M.Indep {D.a i, D.b i})
    (hdist : Pairwise (fun i₁ i₂ => M.closure {D.a i₁, D.b i₁} ≠ M.closure {D.a i₂, D.b i₂}))
    (hc2 : ∀ i, D.c 2 ∈ M.closure {D.a i, D.b i}) : Rota3Sol D := by
  by_cases ha : ∃ i, D.a i ∈ M.closure {D.c 2}
  · obtain ⟨i₀, hi₀⟩ := ha
    by_cases hb : ∃ j, D.b j ∈ M.closure {D.c 2}
    · obtain ⟨j₀, hj₀⟩ := hb
      have hij : i₀ ≠ j₀ := by
        rintro rfl
        exact closure_singleton_at_most_one_of_indep (hind i₀) (D.hab i₀ i₀) hi₀ hj₀
      have hρ_ex : ∃ ρ : Fin 3 → Fin 3, Bijective ρ ∧ ρ 0 = i₀ ∧ ρ 1 = j₀ := by
        fin_cases i₀ <;> fin_cases j₀
        · contradiction
        · exact ⟨![0, 1, 2], bij_id3, rfl, rfl⟩
        · exact ⟨![0, 2, 1], bij_021, rfl, rfl⟩
        · exact ⟨![1, 0, 2], bij_102, rfl, rfl⟩
        · contradiction
        · exact ⟨![1, 2, 0], bij_120, rfl, rfl⟩
        · exact ⟨![2, 0, 1], bij_201, rfl, rfl⟩
        · exact ⟨![2, 1, 0], bij_210, rfl, rfl⟩
        · contradiction
      obtain ⟨ρ, hρ, hρ0, hρ1⟩ := hρ_ex
      let D' := (D.perm_a ρ hρ).perm_b ρ hρ
      have hsol : Rota3Sol D' := case_2c_01 D'
        (fun i => hind (ρ i))
        (fun x y hxy => hdist (fun h => hxy (hρ.1 h)))
        (fun i => hc2 (ρ i))
        (by simpa [D', Rota3Data.perm_a, Rota3Data.perm_b, hρ0] using hi₀)
        (by simpa [D', Rota3Data.perm_a, Rota3Data.perm_b, hρ1] using hj₀)
      exact Rota3Sol.of_perm_a D ρ hρ (Rota3Sol.of_perm_b (D.perm_a ρ hρ) ρ hρ hsol)
    · push Not at hb
      have hρ_ex : ∃ ρ : Fin 3 → Fin 3, Bijective ρ ∧ ρ 0 = i₀ := by
        fin_cases i₀
        · exact ⟨![0, 1, 2], bij_id3, rfl⟩
        · exact ⟨![1, 0, 2], bij_102, rfl⟩
        · exact ⟨![2, 1, 0], bij_210, rfl⟩
      obtain ⟨ρ, hρ, hρ0⟩ := hρ_ex
      let D' := (D.perm_a ρ hρ).perm_b ρ hρ
      have hsol : Rota3Sol D' := case_2b_a0 D'
        (fun i => hind (ρ i))
        (fun x y hxy => hdist (fun h => hxy (hρ.1 h)))
        (fun i => hc2 (ρ i))
        (by simpa [D', Rota3Data.perm_a, Rota3Data.perm_b, hρ0] using hi₀)
        (fun j => hb (ρ j))
      exact Rota3Sol.of_perm_a D ρ hρ (Rota3Sol.of_perm_b (D.perm_a ρ hρ) ρ hρ hsol)
  · push Not at ha
    by_cases hb : ∃ j, D.b j ∈ M.closure {D.c 2}
    · obtain ⟨j₀, hj₀⟩ := hb
      have hρ_ex : ∃ ρ : Fin 3 → Fin 3, Bijective ρ ∧ ρ 0 = j₀ := by
        fin_cases j₀
        · exact ⟨![0, 1, 2], bij_id3, rfl⟩
        · exact ⟨![1, 0, 2], bij_102, rfl⟩
        · exact ⟨![2, 1, 0], bij_210, rfl⟩
      obtain ⟨ρ, hρ, hρ0⟩ := hρ_ex
      let Ds := D.swap_ab
      let D' := (Ds.perm_a ρ hρ).perm_b ρ hρ
      have hcomm : ∀ i, ({D.b i, D.a i} : Set α) = {D.a i, D.b i} := fun i => Set.pair_comm _ _
      have hsol : Rota3Sol D' := case_2b_a0 D'
        (fun i => by simpa [D', Ds, Rota3Data.swap_ab, Rota3Data.perm_a, Rota3Data.perm_b, hcomm] using hind (ρ i))
        (fun x y hxy => by simpa [D', Ds, Rota3Data.swap_ab, Rota3Data.perm_a, Rota3Data.perm_b, hcomm] using hdist (fun h => hxy (hρ.1 h)))
        (fun i => by simpa [D', Ds, Rota3Data.swap_ab, Rota3Data.perm_a, Rota3Data.perm_b, hcomm] using hc2 (ρ i))
        (by simpa [D', Ds, Rota3Data.swap_ab, Rota3Data.perm_a, Rota3Data.perm_b, hρ0] using hj₀)
        (fun j => ha (ρ j))
      exact Rota3Sol.of_swap_ab D (Rota3Sol.of_perm_a Ds ρ hρ (Rota3Sol.of_perm_b (Ds.perm_a ρ hρ) ρ hρ hsol))
    · push Not at hb
      rcases case_2a_step D hind hdist hc2 ha hb ![1, 0, 2] bij_102 0 1 2 (by decide) rfl rfl with hsol | ⟨k2, hk2ne, hk2⟩
      · exact hsol
      rcases case_2a_step D hind hdist hc2 ha hb ![2, 1, 0] bij_210 0 2 1 (by decide) rfl rfl with hsol | ⟨k1, hk1ne, hk1⟩
      · exact hsol
      rcases case_2a_step D hind hdist hc2 ha hb ![0, 2, 1] bij_021 1 2 0 (by decide) rfl rfl with hsol | ⟨k0, hk0ne, hk0⟩
      · exact hsol
      have hpair : ∀ (i j : Fin 3), i ≠ j → ∀ (k : Fin 3), k ≠ 2 →
          D.c k ∈ M.closure {D.a i, D.b i} → D.c k ∈ M.closure {D.a j, D.b j} → False := by
        intro i j hij k hk hki hkj
        have e1 := closure_pair_eq_of_indep_subset (D.c_indep_pair k 2) (fun h => hk (D.hc_inj h)) hki (hc2 i)
        have e2 := closure_pair_eq_of_indep_subset (D.c_indep_pair k 2) (fun h => hk (D.hc_inj h)) hkj (hc2 j)
        exact hdist hij (e1.symm.trans e2)
      fin_cases k0 <;> fin_cases k1 <;> fin_cases k2
      · exact False.elim (hpair 0 1 (by decide) 0 (by decide) hk0 hk1)
      · exact False.elim (hpair 0 1 (by decide) 0 (by decide) hk0 hk1)
      · exact False.elim (hk2ne rfl)
      · exact False.elim (hpair 0 2 (by decide) 0 (by decide) hk0 hk2)
      · exact False.elim (hpair 1 2 (by decide) 1 (by decide) hk1 hk2)
      · exact False.elim (hk2ne rfl)
      · exact False.elim (hk1ne rfl)
      · exact False.elim (hk1ne rfl)
      · exact False.elim (hk1ne rfl)
      · exact False.elim (hpair 1 2 (by decide) 0 (by decide) hk1 hk2)
      · exact False.elim (hpair 0 2 (by decide) 1 (by decide) hk0 hk2)
      · exact False.elim (hk2ne rfl)
      · exact False.elim (hpair 0 1 (by decide) 1 (by decide) hk0 hk1)
      · exact False.elim (hpair 0 1 (by decide) 1 (by decide) hk0 hk1)
      · exact False.elim (hk2ne rfl)
      · exact False.elim (hk1ne rfl)
      · exact False.elim (hk1ne rfl)
      · exact False.elim (hk1ne rfl)
      · exact False.elim (hk0ne rfl)
      · exact False.elim (hk0ne rfl)
      · exact False.elim (hk0ne rfl)
      · exact False.elim (hk0ne rfl)
      · exact False.elim (hk0ne rfl)
      · exact False.elim (hk0ne rfl)
      · exact False.elim (hk0ne rfl)
      · exact False.elim (hk0ne rfl)
      · exact False.elim (hk0ne rfl)

private lemma initial_matching3 {M : Matroid α} (D : Rota3Data M) :
    ∃ π : Fin 3 → Fin 3, Bijective π ∧ ∀ i, M.Indep {D.a i, D.b (π i)} := by
  have hrow_at_most : ∀ i j₁ j₂, j₁ ≠ j₂ → ¬(¬M.Indep {D.a i, D.b j₁} ∧ ¬M.Indep {D.a i, D.b j₂}) := by
    rintro i j₁ j₂ hj ⟨h1, h2⟩
    rw [indep_pair_iff_notMem_closure (D.hab i j₁) (D.a_indep_singleton i) (D.b_mem j₁)] at h1
    rw [indep_pair_iff_notMem_closure (D.hab i j₂) (D.a_indep_singleton i) (D.b_mem j₂)] at h2
    push Not at h1 h2
    exact closure_singleton_at_most_one_of_indep (D.b_indep_pair j₁ j₂) (fun e => hj (D.hb_inj e)) h1 h2
  have hcol_at_most : ∀ j i₁ i₂, i₁ ≠ i₂ → ¬(¬M.Indep {D.a i₁, D.b j} ∧ ¬M.Indep {D.a i₂, D.b j}) := by
    rintro j i₁ i₂ hi ⟨h1, h2⟩
    have c1 : ({D.a i₁, D.b j} : Set α) = {D.b j, D.a i₁} := Set.pair_comm _ _
    have c2 : ({D.a i₂, D.b j} : Set α) = {D.b j, D.a i₂} := Set.pair_comm _ _
    rw [c1, indep_pair_iff_notMem_closure (D.hab i₁ j).symm (D.b_indep_singleton j) (D.a_mem i₁)] at h1
    rw [c2, indep_pair_iff_notMem_closure (D.hab i₂ j).symm (D.b_indep_singleton j) (D.a_mem i₂)] at h2
    push Not at h1 h2
    exact closure_singleton_at_most_one_of_indep (D.a_indep_pair i₁ i₂) (fun e => hi (D.ha_inj e)) h1 h2
  exact hall3 (fun i j => M.Indep {D.a i, D.b j})
    (fun i => by
      by_contra h; push Not at h
      exact hrow_at_most i 0 1 (by decide) ⟨h 0, h 1⟩)
    (fun j => by
      by_contra h; push Not at h
      exact hcol_at_most j 0 1 (by decide) ⟨h 0, h 1⟩)
    (fun i₁ _ _ j₁ j₂ hj ⟨h11, h12, _, _⟩ => hrow_at_most i₁ j₁ j₂ hj ⟨h11, h12⟩)

private lemma rota3_solve {M : Matroid α} (D : Rota3Data M) : Rota3Sol D := by
  obtain ⟨π₀, hπ₀, hind₀⟩ := initial_matching3 D
  let D1 := D.perm_b π₀ hπ₀
  have hsol1 : Rota3Sol D1 := by
    rcases try_matching3 D1 id bijective_id hind₀ with hsol | ⟨hdist, k, hk⟩
    · exact hsol
    · have hρ_ex : ∃ ρ : Fin 3 → Fin 3, Bijective ρ ∧ ρ 2 = k := by
        fin_cases k
        · exact ⟨![2, 1, 0], bij_210, rfl⟩
        · exact ⟨![0, 2, 1], bij_021, rfl⟩
        · exact ⟨![0, 1, 2], bij_id3, rfl⟩
      obtain ⟨ρ, hρ, hρ2⟩ := hρ_ex
      have hsol2 : Rota3Sol (D1.perm_c ρ hρ) := solve_distinct3_c2 (D1.perm_c ρ hρ) hind₀ hdist
        (by simpa [Rota3Data.perm_c, hρ2] using hk)
      exact Rota3Sol.of_perm_c D1 ρ hρ hsol2
  exact Rota3Sol.of_perm_b D π₀ hπ₀ hsol1

/-! ### Cases n = 0, 1, 2, 3 and Main Theorem -/

private lemma pair_sdiff_right {x y : α} (h : x ≠ y) : ({x, y} : Set α) \ {y} = {x} := by
  ext w; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right h2, fun hw => ⟨Or.inl hw, hw ▸ h⟩⟩

private lemma pair_sdiff_left {x y : α} (h : x ≠ y) : ({x, y} : Set α) \ {x} = {y} := by
  ext w; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨h1, h2⟩ => h1.resolve_left h2, fun hw => ⟨Or.inr hw, hw ▸ Ne.symm h⟩⟩

private lemma rota_rank2 {M : Matroid α} (hr : M.eRank = 2)
    (B : Fin 2 → Set α) (hB : ∀ i, M.IsBase (B i)) (hdisj : Pairwise (Disjoint on B)) :
    ∃ C : Fin 2 → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
      ∀ i j, (C i ∩ B j).ncard = 1 := by
  have h0 : (B 0).encard = 2 := by rw [(hB 0).encard_eq_eRank, hr]
  have h1 : (B 1).encard = 2 := by rw [(hB 1).encard_eq_eRank, hr]
  obtain ⟨a0, a1, ha_ne, hB0⟩ := Set.encard_eq_two.mp h0
  obtain ⟨b0, b1, hb_ne, hB1⟩ := Set.encard_eq_two.mp h1
  have h01 : Disjoint (B 0) (B 1) := hdisj (by decide : (0 : Fin 2) ≠ 1)
  have mk2 : ∀ {x0 x1 : α}, ({x0, x1} : Set α) = {b0, b1} → x0 ≠ x1 →
      M.IsBase {a0, x0} → M.IsBase {a1, x1} →
      ∃ C : Fin 2 → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
        ∀ i j, (C i ∩ B j).ncard = 1 := by
    intro x0 x1 hx hxne hC0 hC1
    have hx0B : x0 ∈ B 1 := by rw [hB1, ← hx]; simp
    have hx1B : x1 ∈ B 1 := by rw [hB1, ← hx]; simp
    have ha0x0 : a0 ≠ x0 := fun h => Set.disjoint_left.mp h01 (by simp [hB0]) (h ▸ hx0B)
    have ha0x1 : a0 ≠ x1 := fun h => Set.disjoint_left.mp h01 (by simp [hB0]) (h ▸ hx1B)
    have ha1x0 : a1 ≠ x0 := fun h => Set.disjoint_left.mp h01 (by simp [hB0]) (h ▸ hx0B)
    have ha1x1 : a1 ≠ x1 := fun h => Set.disjoint_left.mp h01 (by simp [hB0]) (h ▸ hx1B)
    refine ⟨![{a0, x0}, {a1, x1}], ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> [exact hC0; exact hC1]
    · intro i j hij
      have hd : Disjoint ({a0, x0} : Set α) {a1, x1} := by
        rw [Set.disjoint_left]; intro z hz1 hz2
        rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
        · exact ha_ne h
        · exact ha0x1 h
        · exact ha1x0 h.symm
        · exact hxne h
      fin_cases i <;> fin_cases j <;> first | contradiction | exact hd | exact hd.symm
    · intro i j
      fin_cases i <;> fin_cases j
      · have : ({a0, x0} ∩ B 0 : Set α) = {a0} := by
          rw [hB0]; ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl, h2⟩
            · rfl
            · rcases h2 with h2 | h2
              · exact False.elim (ha0x0 h2.symm)
              · exact False.elim (ha1x0 h2.symm)
          · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
        simp [this]
      · have : ({a0, x0} ∩ B 1 : Set α) = {x0} := by
          rw [hB1, ← hx]; ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl, h2⟩
            · rcases h2 with h2 | h2
              · exact False.elim (ha0x0 h2)
              · exact False.elim (ha0x1 h2)
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, Or.inl rfl⟩
        simp [this]
      · have : ({a1, x1} ∩ B 0 : Set α) = {a1} := by
          rw [hB0]; ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl, h2⟩
            · rfl
            · rcases h2 with h2 | h2
              · exact False.elim (ha0x1 h2.symm)
              · exact False.elim (ha1x1 h2.symm)
          · rintro rfl; exact ⟨Or.inl rfl, Or.inr rfl⟩
        simp [this]
      · have : ({a1, x1} ∩ B 1 : Set α) = {x1} := by
          rw [hB1, ← hx]; ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl, h2⟩
            · rcases h2 with h2 | h2
              · exact False.elim (ha1x0 h2)
              · exact False.elim (ha1x1 h2)
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, Or.inr rfl⟩
        simp [this]
  by_cases hgood : M.IsBase {a0, b0} ∧ M.IsBase {a1, b1}
  · exact mk2 rfl hb_ne hgood.1 hgood.2
  · have ha0_ex := (hB 0).exchange (hB 1) (e := a1) ⟨by simp [hB0], fun h => Set.disjoint_left.mp h01 (by simp [hB0]) h⟩
    obtain ⟨y, hy, hBy⟩ := ha0_ex
    have hyB1 : y ∈ ({b0, b1} : Set α) := by rw [← hB1]; exact hy.1
    have hB0_sdiff : B 0 \ {a1} = {a0} := hB0 ▸ pair_sdiff_right ha_ne
    rw [hB0_sdiff] at hBy
    have ha1_ex := (hB 0).exchange (hB 1) (e := a0) ⟨by simp [hB0], fun h => Set.disjoint_left.mp h01 (by simp [hB0]) h⟩
    obtain ⟨z, hz, hBz⟩ := ha1_ex
    have hzB1 : z ∈ ({b0, b1} : Set α) := by rw [← hB1]; exact hz.1
    have hB0_sdiff' : B 0 \ {a0} = {a1} := hB0 ▸ pair_sdiff_left ha_ne
    rw [hB0_sdiff'] at hBz
    have hcomm_y : insert y ({a0} : Set α) = {a0, y} := Set.pair_comm y a0
    have hcomm_z : insert z ({a1} : Set α) = {a1, z} := Set.pair_comm z a1
    rw [hcomm_y] at hBy; rw [hcomm_z] at hBz
    rcases hyB1 with hy0 | hy1 <;> rcases hzB1 with hz0 | hz1
    · rw [hy0] at hBy; rw [hz0] at hBz
      have hb1_ex := (hB 1).exchange (hB 0) (e := b0) ⟨by simp [hB1], fun h => Set.disjoint_left.mp h01 h (by simp [hB1])⟩
      obtain ⟨w, hw, hBw⟩ := hb1_ex
      have hwB0 : w ∈ ({a0, a1} : Set α) := by rw [← hB0]; exact hw.1
      have hB1_sdiff : B 1 \ {b0} = {b1} := hB1 ▸ pair_sdiff_left hb_ne
      rw [hB1_sdiff] at hBw
      rcases hwB0 with hw0 | hw1
      · rw [hw0] at hBw; exact mk2 (Set.pair_comm b1 b0) hb_ne.symm hBw hBz
      · rw [hw1] at hBw; exact False.elim (hgood ⟨hBy, hBw⟩)
    · rw [hy0] at hBy; rw [hz1] at hBz; exact False.elim (hgood ⟨hBy, hBz⟩)
    · rw [hy1] at hBy; rw [hz0] at hBz; exact mk2 (Set.pair_comm b1 b0) hb_ne.symm hBy hBz
    · rw [hy1] at hBy; rw [hz1] at hBz
      have hb0_ex := (hB 1).exchange (hB 0) (e := b1) ⟨by simp [hB1], fun h => Set.disjoint_left.mp h01 h (by simp [hB1])⟩
      obtain ⟨w, hw, hBw⟩ := hb0_ex
      have hwB0 : w ∈ ({a0, a1} : Set α) := by rw [← hB0]; exact hw.1
      have hB1_sdiff : B 1 \ {b1} = {b0} := hB1 ▸ pair_sdiff_right hb_ne
      rw [hB1_sdiff] at hBw
      rcases hwB0 with hw0 | hw1
      · rw [hw0] at hBw; exact False.elim (hgood ⟨hBw, hBz⟩)
      · rw [hw1] at hBw; exact mk2 (Set.pair_comm b1 b0) hb_ne.symm hBy hBw

private lemma rota_rank3 {M : Matroid α} (hr : M.eRank = 3)
    (B : Fin 3 → Set α) (hB : ∀ i, M.IsBase (B i)) (hdisj : Pairwise (Disjoint on B)) :
    ∃ C : Fin 3 → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
      ∀ i j, (C i ∩ B j).ncard = 1 := by
  obtain ⟨a0, a1, a2, ha01, ha02, ha12, hB0⟩ := Set.encard_eq_three.mp (by rw [(hB 0).encard_eq_eRank, hr])
  obtain ⟨b0, b1, b2, hb01, hb02, hb12, hB1⟩ := Set.encard_eq_three.mp (by rw [(hB 1).encard_eq_eRank, hr])
  obtain ⟨c0, c1, c2, hc01, hc02, hc12, hB2⟩ := Set.encard_eq_three.mp (by rw [(hB 2).encard_eq_eRank, hr])
  let a : Fin 3 → α := ![a0, a1, a2]
  let b : Fin 3 → α := ![b0, b1, b2]
  let c : Fin 3 → α := ![c0, c1, c2]
  have ha_mem : ∀ i, a i ∈ B 0 := fun i => by rw [hB0]; fin_cases i <;> simp [a]
  have hb_mem : ∀ i, b i ∈ B 1 := fun i => by rw [hB1]; fin_cases i <;> simp [b]
  have hc_mem : ∀ i, c i ∈ B 2 := fun i => by rw [hB2]; fin_cases i <;> simp [c]
  have ha_inj : Injective a := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [a]
  have hb_inj : Injective b := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [b]
  have hc_inj : Injective c := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [c]
  have hab : ∀ i j, a i ≠ b j := fun i j h =>
    Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 3) ≠ 1)) (ha_mem i) (h ▸ hb_mem j)
  have hac : ∀ i j, a i ≠ c j := fun i j h =>
    Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 3) ≠ 2)) (ha_mem i) (h ▸ hc_mem j)
  have hbc : ∀ i j, b i ≠ c j := fun i j h =>
    Set.disjoint_left.mp (hdisj (by decide : (1 : Fin 3) ≠ 2)) (hb_mem i) (h ▸ hc_mem j)
  let D : Rota3Data M :=
    { hr := hr, a := a, b := b, c := c
      ha := by simpa [a, hB0] using hB 0
      hb := by simpa [b, hB1] using hB 1
      hc := by simpa [c, hB2] using hB 2
      ha_inj := ha_inj, hb_inj := hb_inj, hc_inj := hc_inj
      hab := hab, hac := hac, hbc := hbc }
  obtain ⟨π, σ, hπ, hσ, hbase⟩ := rota3_solve D
  refine ⟨fun i => {a i, b (π i), c (σ i)}, hbase, ?_, ?_⟩
  · intro i j hij
    dsimp [Function.onFun]
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h
    · exact hij (ha_inj h)
    · exact hab i (π j) h
    · exact hac i (σ j) h
    · exact hab j (π i) h.symm
    · exact hij (hπ.1 (hb_inj h))
    · exact hbc (π i) (σ j) h
    · exact hac j (σ i) h.symm
    · exact hbc (π j) (σ i) h.symm
    · exact hij (hσ.1 (hc_inj h))
  · intro i j
    fin_cases j
    · have : ({a i, b (π i), c (σ i)} ∩ B 0 : Set α) = {a i} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl | rfl, hx⟩
          · rfl
          · exact False.elim (Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 3) ≠ 1)) hx (hb_mem (π i)))
          · exact False.elim (Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 3) ≠ 2)) hx (hc_mem (σ i)))
        · rintro rfl; exact ⟨Or.inl rfl, ha_mem i⟩
      simp [this]
    · have : ({a i, b (π i), c (σ i)} ∩ B 1 : Set α) = {b (π i)} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl | rfl, hx⟩
          · exact False.elim (Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 3) ≠ 1)) (ha_mem i) hx)
          · rfl
          · exact False.elim (Set.disjoint_left.mp (hdisj (by decide : (1 : Fin 3) ≠ 2)) hx (hc_mem (σ i)))
        · rintro rfl; exact ⟨Or.inr (Or.inl rfl), hb_mem (π i)⟩
      simp [this]
    · have : ({a i, b (π i), c (σ i)} ∩ B 2 : Set α) = {c (σ i)} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl | rfl, hx⟩
          · exact False.elim (Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 3) ≠ 2)) (ha_mem i) hx)
          · exact False.elim (Set.disjoint_left.mp (hdisj (by decide : (1 : Fin 3) ≠ 2)) (hb_mem (π i)) hx)
          · rfl
        · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hc_mem (σ i)⟩
      simp [this]

end Helpers

/-- Rota's basis conjecture holds for matroids of rank at most 3 (Wendy Chan 1995). -/
theorem rota_basis_conjecture.variants.rank_le_three {α : Type*} (M : Matroid α) (n : ℕ)
    (hn : n ≤ 3) (hr : M.eRank = n) (B : Fin n → Set α) (hB : ∀ i, M.IsBase (B i))
    (hdisj : Pairwise (Disjoint on B)) :
    ∃ C : Fin n → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
      ∀ i j, (C i ∩ B j).ncard = 1 := by
  match n, hn, hr, B, hB, hdisj with
  | 0, _, _, _, _, _ =>
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | 1, _, hr, B, hB, hdisj =>
    refine ⟨B, hB, hdisj, fun i j => ?_⟩
    fin_cases i; fin_cases j
    have hcard : (B 0).encard = 1 := by simpa using (hB 0).encard_eq_eRank.trans hr
    obtain ⟨x, hx⟩ := Set.encard_eq_one.mp hcard
    simp [hx]
  | 2, _, hr, B, hB, hdisj => exact rota_rank2 (by simpa using hr) B hB hdisj
  | 3, _, hr, B, hB, hdisj => exact rota_rank3 (by simpa using hr) B hB hdisj
  | _ + 4, hn, _, _, _, _ => omega


end RotaBasisConjecture
