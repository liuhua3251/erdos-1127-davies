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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.SetTheory.Cardinal.Continuum

@[expose] public section

/-!
# Erdős Problem 1127: Davies's Theorem on Distinct-Distance Partitions of the Plane (statement)

Verbatim statement of `Erdos1127.erdos_1127.variants.davies` and `PairwiseDistinctDistances` from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/1127.lean` and
`FormalConjecturesForMathlib/Geometry/Metric.lean`).
-/

/-- A set `A` in a metric space has *pairwise distinct distances* if any two pairs of distinct
points of `A` realising the same distance are equal as unordered pairs: whenever
`x, y, z, w ∈ A` with `x ≠ y`, `z ≠ w` and `dist x y = dist z w`, then `{x, y} = {z, w}`. -/
def PairwiseDistinctDistances {X : Type*} [MetricSpace X] (A : Set X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ w ∈ A,
    x ≠ y → z ≠ w → dist x y = dist z w → (x = z ∧ y = w) ∨ (x = w ∧ y = z)

namespace Erdos1127

open Cardinal
open scoped Cardinal

/-- `Decomposable n` states that $\mathbb{R}^n$ can be decomposed into countably many
sets each of which has pairwise distinct distances (`PairwiseDistinctDistances`). -/
def Decomposable (n : ℕ) : Prop :=
  ∃ A : ℕ → Set (EuclideanSpace ℝ (Fin n)),
    (⋃ i, A i) = Set.univ ∧ ∀ i, PairwiseDistinctDistances (A i)

/-- Davies (1972) proved that, assuming the continuum hypothesis, the plane
$\mathbb{R}^2$ can be decomposed into countably many sets without repeated distances. -/
theorem erdos_1127.variants.davies (hCH : 𝔠 = ℵ_ 1) : Decomposable 2 := by
  sorry

end Erdos1127
