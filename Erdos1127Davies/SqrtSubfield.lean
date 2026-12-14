/-
Copyright 2026 liuhua.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Countable
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Subfield of `ℝ` closed under square roots

For a subset `S : Set ℝ`, we construct the smallest subfield of `ℝ` containing `S` that is also
closed under `Real.sqrt`, by iterating one elementary step over `ℕ`. This preserves countability,
commutes with directed unions, and closes any quadratic equation over the subfield.
-/

namespace Davies

open Set

/-- One closure step adding `0`, `1`, field operations on existing elements, and `Real.sqrt`. -/
noncomputable def fieldSqrtStep (S : Set ℝ) : Set ℝ :=
  S ∪ {0, 1} ∪ Set.image2 (· + ·) S S ∪ (Neg.neg '' S) ∪
    Set.image2 (· * ·) S S ∪ (Inv.inv '' S) ∪ (Real.sqrt '' S)

theorem subset_fieldSqrtStep (S : Set ℝ) : S ⊆ fieldSqrtStep S := fun _ hx ↦
  Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl hx

theorem fieldSqrtStep_mono {S T : Set ℝ} (h : S ⊆ T) : fieldSqrtStep S ⊆ fieldSqrtStep T := by
  intro x hx
  rcases hx with (((((hx | hx) | ⟨a, ha, b, hb, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, b, hb, rfl⟩) |
      ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
  · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl (h hx)
  · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr hx
  · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨a, h ha, b, h hb, rfl⟩
  · exact Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨a, h ha, rfl⟩
  · exact Or.inl <| Or.inl <| Or.inr ⟨a, h ha, b, h hb, rfl⟩
  · exact Or.inl <| Or.inr ⟨a, h ha, rfl⟩
  · exact Or.inr ⟨a, h ha, rfl⟩

theorem fieldSqrtStep_iterate_set_mono (n : ℕ) {S T : Set ℝ} (h : S ⊆ T) :
    fieldSqrtStep^[n] S ⊆ fieldSqrtStep^[n] T := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro x hx
    rw [Function.iterate_succ_apply'] at hx ⊢
    exact fieldSqrtStep_mono ih hx

theorem countable_fieldSqrtStep {S : Set ℝ} (hS : S.Countable) : (fieldSqrtStep S).Countable :=
  ((((((hS.union (Set.toFinite ({0, 1} : Set ℝ)).countable).union
    (hS.image2 hS _)).union (hS.image _)).union (hS.image2 hS _)).union
    (hS.image _)).union (hS.image _))

/-- Cumulative union of `fieldSqrtStep^[n] S` over `n : ℕ`. -/
noncomputable def sqrtClosureSet (S : Set ℝ) : Set ℝ :=
  ⋃ n : ℕ, fieldSqrtStep^[n] S

theorem fieldSqrtStep_iterate_mono (S : Set ℝ) : Monotone fun n ↦ fieldSqrtStep^[n] S :=
  monotone_nat_of_le_succ fun n ↦ by
    simpa only [Function.iterate_succ_apply'] using subset_fieldSqrtStep (fieldSqrtStep^[n] S)

theorem mem_sqrtClosureSet_pair {S : Set ℝ} {x y : ℝ}
    (hx : x ∈ sqrtClosureSet S) (hy : y ∈ sqrtClosureSet S) :
    ∃ n, x ∈ fieldSqrtStep^[n] S ∧ y ∈ fieldSqrtStep^[n] S := by
  rw [sqrtClosureSet, Set.mem_iUnion] at hx hy
  obtain ⟨m, hm⟩ := hx
  obtain ⟨k, hk⟩ := hy
  exact ⟨max m k, fieldSqrtStep_iterate_mono S (le_max_left m k) hm,
    fieldSqrtStep_iterate_mono S (le_max_right m k) hk⟩

/-- The smallest subfield of `ℝ` containing `S` and closed under `Real.sqrt`. -/
noncomputable def sqrtClosure (S : Set ℝ) : Subfield ℝ where
  carrier := sqrtClosureSet S
  zero_mem' := Set.mem_iUnion.2 ⟨1, Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr (by simp)⟩
  one_mem' := Set.mem_iUnion.2 ⟨1, Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr (by simp)⟩
  add_mem' := fun {x y} hx hy ↦ by
    obtain ⟨n, hxn, hyn⟩ := mem_sqrtClosureSet_pair hx hy
    refine Set.mem_iUnion.2 ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨x, hxn, y, hyn, rfl⟩
  neg_mem' := fun {x} hx ↦ by
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.1 hx
    refine Set.mem_iUnion.2 ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨x, hxn, rfl⟩
  mul_mem' := fun {x y} hx hy ↦ by
    obtain ⟨n, hxn, hyn⟩ := mem_sqrtClosureSet_pair hx hy
    refine Set.mem_iUnion.2 ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact Or.inl <| Or.inl <| Or.inr ⟨x, hxn, y, hyn, rfl⟩
  inv_mem' := fun {x} hx ↦ by
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.1 hx
    refine Set.mem_iUnion.2 ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact Or.inl <| Or.inr ⟨x, hxn, rfl⟩

@[simp]
theorem mem_sqrtClosure {S : Set ℝ} {x : ℝ} : x ∈ sqrtClosure S ↔ x ∈ sqrtClosureSet S :=
  Iff.rfl

theorem subset_sqrtClosure (S : Set ℝ) : S ⊆ (sqrtClosure S : Set ℝ) := fun _ hx ↦
  Set.mem_iUnion.2 ⟨0, hx⟩

theorem sqrtClosure_mono {S T : Set ℝ} (h : S ⊆ T) : sqrtClosure S ≤ sqrtClosure T := by
  intro x hx
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
  exact Set.mem_iUnion.2 ⟨n, fieldSqrtStep_iterate_set_mono n h hn⟩

theorem sqrt_mem_sqrtClosure {S : Set ℝ} {x : ℝ} (hx : x ∈ sqrtClosure S) :
    Real.sqrt x ∈ sqrtClosure S := by
  obtain ⟨n, hxn⟩ := Set.mem_iUnion.1 hx
  refine Set.mem_iUnion.2 ⟨n + 1, ?_⟩
  rw [Function.iterate_succ_apply']
  exact Or.inr ⟨x, hxn, rfl⟩

theorem countable_sqrtClosure {S : Set ℝ} (hS : S.Countable) : (sqrtClosure S : Set ℝ).Countable := by
  refine Set.countable_iUnion fun n ↦ ?_
  induction n with
  | zero => exact hS
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact countable_fieldSqrtStep ih

/-- Any real root of a nontrivial quadratic equation over `sqrtClosure S` lies in `sqrtClosure S`. -/
theorem mem_sqrtClosure_of_quadratic {S : Set ℝ} {a b c x : ℝ}
    (ha : a ∈ sqrtClosure S) (hb : b ∈ sqrtClosure S) (hc : c ∈ sqrtClosure S)
    (ha0 : a ≠ 0) (hx : a * x ^ 2 + b * x + c = 0) :
    x ∈ sqrtClosure S := by
  have hsq : (2 * a * x + b) ^ 2 = Real.sqrt (b ^ 2 - 4 * a * c) ^ 2 := by
    have hnonneg : 0 ≤ b ^ 2 - 4 * a * c := by
      have : (2 * a * x + b) ^ 2 = b ^ 2 - 4 * a * c := by linear_combination 4 * a * hx
      rw [← this]
      exact sq_nonneg _
    rw [Real.sq_sqrt hnonneg]
    linear_combination 4 * a * hx
  have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha0
  have h2amem : (2 : ℝ) * a ∈ sqrtClosure S := mul_mem (ofNat_mem _ 2) ha
  have hdiscr : Real.sqrt (b ^ 2 - 4 * a * c) ∈ sqrtClosure S :=
    sqrt_mem_sqrtClosure (sub_mem (pow_mem hb 2) (mul_mem (mul_mem (ofNat_mem _ 4) ha) hc))
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
  · have hx_eq : x = (Real.sqrt (b ^ 2 - 4 * a * c) - b) / (2 * a) := by
      field_simp [h2a]
      linarith
    rw [hx_eq]
    exact div_mem (sub_mem hdiscr hb) h2amem
  · have hx_eq : x = (-Real.sqrt (b ^ 2 - 4 * a * c) - b) / (2 * a) := by
      field_simp [h2a]
      linarith
    rw [hx_eq]
    exact div_mem (sub_mem (neg_mem hdiscr) hb) h2amem

/-- Closure under `sqrtClosure` commutes with nonempty directed unions. -/
theorem mem_sqrtClosure_iUnion_of_directed {ι : Type*} [Nonempty ι] (T : ι → Set ℝ)
    (hdir : ∀ i j, ∃ k, T i ⊆ T k ∧ T j ⊆ T k) {x : ℝ}
    (hx : x ∈ sqrtClosure (⋃ i, T i)) :
    ∃ i, x ∈ sqrtClosure (T i) := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
  have hind : ∀ m y, y ∈ fieldSqrtStep^[m] (⋃ i, T i) → ∃ i, y ∈ fieldSqrtStep^[m] (T i) := by
    intro m
    induction m with
    | zero =>
      intro y hy
      exact Set.mem_iUnion.1 hy
    | succ m ih =>
      intro y hy
      rw [Function.iterate_succ_apply'] at hy
      have hstep : ∀ i j, ∃ k, fieldSqrtStep^[m] (T i) ⊆ fieldSqrtStep^[m] (T k) ∧
          fieldSqrtStep^[m] (T j) ⊆ fieldSqrtStep^[m] (T k) := by
        intro i j
        obtain ⟨k, hik, hjk⟩ := hdir i j
        exact ⟨k, fieldSqrtStep_iterate_set_mono m hik, fieldSqrtStep_iterate_set_mono m hjk⟩
      rcases hy with (((((hy | hy) | ⟨a, ha, b, hb, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, b, hb, rfl⟩) |
          ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
      · obtain ⟨i, hi⟩ := ih y hy
        exact ⟨i, by rw [Function.iterate_succ_apply']; exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl hi⟩
      · obtain ⟨i⟩ := ‹Nonempty ι›
        exact ⟨i, by rw [Function.iterate_succ_apply']; exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr hy⟩
      · obtain ⟨i, hi⟩ := ih a ha
        obtain ⟨j, hj⟩ := ih b hb
        obtain ⟨k, hik, hjk⟩ := hstep i j
        exact ⟨k, by rw [Function.iterate_succ_apply']; exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨_, hik hi, _, hjk hj, rfl⟩⟩
      · obtain ⟨i, hi⟩ := ih a ha
        exact ⟨i, by rw [Function.iterate_succ_apply']; exact Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨_, hi, rfl⟩⟩
      · obtain ⟨i, hi⟩ := ih a ha
        obtain ⟨j, hj⟩ := ih b hb
        obtain ⟨k, hik, hjk⟩ := hstep i j
        exact ⟨k, by rw [Function.iterate_succ_apply']; exact Or.inl <| Or.inl <| Or.inr ⟨_, hik hi, _, hjk hj, rfl⟩⟩
      · obtain ⟨i, hi⟩ := ih a ha
        exact ⟨i, by rw [Function.iterate_succ_apply']; exact Or.inl <| Or.inr ⟨_, hi, rfl⟩⟩
      · obtain ⟨i, hi⟩ := ih a ha
        exact ⟨i, by rw [Function.iterate_succ_apply']; exact Or.inr ⟨_, hi, rfl⟩⟩
  obtain ⟨i, hi⟩ := hind n x hn
  exact ⟨i, Set.mem_iUnion.2 ⟨n, hi⟩⟩

end Davies
