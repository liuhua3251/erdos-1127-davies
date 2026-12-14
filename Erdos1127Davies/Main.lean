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

public import Erdos1127Davies.Coloring
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Davies's theorem for `EuclideanSpace ℝ (Fin 2)`

Transfers `Davies.globalColor` along the coordinate map `(x 0, x 1)` to produce a countable
partition of `EuclideanSpace ℝ (Fin 2)` into sets with pairwise distinct distances.
-/

namespace Davies

open Cardinal
open scoped Cardinal

theorem dist_eq_sqDist (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y = Real.sqrt (sqDist (x 0, x 1) (y 0, y 1)) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs, sqDist]

theorem injective_coord : Function.Injective (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) := by
  intro x y h
  ext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

/-- Davies's theorem (1972): assuming `𝔠 = ℵ₁`, `ℝ²` can be partitioned into countably many
sets each having pairwise distinct distances. -/
theorem decomposable_two (hCH : 𝔠 = ℵ_ 1) :
    ∃ A : ℕ → Set (EuclideanSpace ℝ (Fin 2)),
      (⋃ i, A i) = Set.univ ∧
        ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, ∀ z ∈ A i, ∀ w ∈ A i,
          x ≠ y → z ≠ w → dist x y = dist z w → (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
  have hCH0 : (𝔠 : Cardinal.{0}) = ℵ_ 1 := by
    rw [← Cardinal.lift_inj, Cardinal.lift_continuum, Cardinal.lift_aleph, Ordinal.lift_one]
    exact hCH
  let e := rankEquiv hCH0
  let toPt : EuclideanSpace ℝ (Fin 2) → Pt := fun x ↦ (x 0, x 1)
  refine ⟨fun i ↦ {x | globalColor e (toPt x) = i}, ?_, ?_⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨globalColor e (toPt x), rfl⟩
  · intro i x hx y hy z hz w hw hxy hzw hdist
    have hx' : globalColor e (toPt x) = i := hx
    have hy' : globalColor e (toPt y) = i := hy
    have hz' : globalColor e (toPt z) = i := hz
    have hw' : globalColor e (toPt w) = i := hw
    have hpt_xy : toPt x ≠ toPt y := fun h ↦ hxy (injective_coord h)
    have hpt_zw : toPt z ≠ toPt w := fun h ↦ hzw (injective_coord h)
    have hsq : sqDist (toPt x) (toPt y) = sqDist (toPt z) (toPt w) := by
      rw [dist_eq_sqDist, dist_eq_sqDist] at hdist
      exact (Real.sqrt_inj (sqDist_nonneg _ _) (sqDist_nonneg _ _)).1 hdist
    rcases globalColor_distinct e (toPt x) (toPt y) (toPt z) (toPt w) hpt_xy hpt_zw
        (hx'.trans hy'.symm) (hx'.trans hz'.symm) (hx'.trans hw'.symm) hsq with
      ⟨hxz, hyw⟩ | ⟨hxw, hyz⟩
    · exact Or.inl ⟨injective_coord hxz, injective_coord hyw⟩
    · exact Or.inr ⟨injective_coord hxw, injective_coord hyz⟩

end Davies
