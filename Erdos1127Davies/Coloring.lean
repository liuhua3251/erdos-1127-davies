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

public import Erdos1127Davies.Geometry
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Data.Finset.Max
public import Mathlib.SetTheory.Cardinal.Continuum

@[expose] public section

/-!
# Transfinite construction of Davies's distinct-distance coloring under CH

Assuming `𝔠 = ℵ₁`, we filter `ℝ²` into an `ω₁`-chain of countable sets `M α = (K α)²` where
each `K α` is a square-root-closed subfield of `ℝ`. Along this chain we construct a coherent
coloring `stageColor α : Pt → ℕ` avoiding equal distances on each color class and maintaining
finitely many reflected same-color pairs across every `K α`-line.
-/

namespace Davies

open Cardinal Ordinal
open scoped Cardinal Classical

noncomputable section

/-- The first uncountable ordinal `ω₁`. -/
def omegaOne : Ordinal.{0} := (ℵ_ 1 : Cardinal.{0}).ord

theorem omegaOne_isSuccLimit : Order.IsSuccLimit omegaOne :=
  Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)

/-- Assuming CH, `ℝ` bijects with `omegaOne.ToType`. -/
def rankEquiv (hCH : 𝔠 = ℵ_ 1) : ℝ ≃ omegaOne.ToType :=
  Classical.choice <| Cardinal.eq.1 <| by
    rw [Cardinal.mk_real, hCH, omegaOne, Cardinal.mk_ord_toType]

/-- Ordinal rank `< ω₁` of a real number induced by `rankEquiv`. -/
def rk (e : ℝ ≃ omegaOne.ToType) (x : ℝ) : Ordinal.{0} :=
  (Ordinal.ToType.toOrd (e x)).1

theorem rk_lt_omegaOne (e : ℝ ≃ omegaOne.ToType) (x : ℝ) : rk e x < omegaOne :=
  (Ordinal.ToType.toOrd (e x)).2

/-- Countable square-root-closed subfield `K α` at stage `α`. -/
def K (e : ℝ ≃ omegaOne.ToType) (α : Ordinal.{0}) : Subfield ℝ :=
  sqrtClosure {x : ℝ | rk e x < α}

/-- Countable plane slice `M α = (K α)²`. -/
def M (e : ℝ ≃ omegaOne.ToType) (α : Ordinal.{0}) : Set Pt :=
  {p | InK (K e α) p}

theorem K_mono (e : ℝ ≃ omegaOne.ToType) {α β : Ordinal.{0}} (h : α ≤ β) : K e α ≤ K e β :=
  sqrtClosure_mono fun _ hx ↦ lt_of_lt_of_le hx h

theorem M_mono (e : ℝ ≃ omegaOne.ToType) {α β : Ordinal.{0}} (h : α ≤ β) : M e α ⊆ M e β :=
  fun _ hp ↦ ⟨K_mono e h hp.1, K_mono e h hp.2⟩

theorem exists_K_of_real (e : ℝ ≃ omegaOne.ToType) (x : ℝ) :
    ∃ α < omegaOne, x ∈ K e α := by
  refine ⟨rk e x + 1, Order.IsSuccLimit.succ_lt omegaOne_isSuccLimit (rk_lt_omegaOne e x), ?_⟩
  exact subset_sqrtClosure _ (show rk e x < rk e x + 1 from Order.lt_add_one_iff.2 le_rfl)

theorem exists_M_of_pt (e : ℝ ≃ omegaOne.ToType) (p : Pt) :
    ∃ α < omegaOne, p ∈ M e α := by
  obtain ⟨α₁, hα₁, hp₁⟩ := exists_K_of_real e p.1
  obtain ⟨α₂, hα₂, hp₂⟩ := exists_K_of_real e p.2
  refine ⟨max α₁ α₂, max_lt hα₁ hα₂, ?_⟩
  exact ⟨K_mono e (le_max_left α₁ α₂) hp₁, K_mono e (le_max_right α₁ α₂) hp₂⟩

theorem countable_K (e : ℝ ≃ omegaOne.ToType) {α : Ordinal.{0}} (hα : α < omegaOne) :
    (K e α : Set ℝ).Countable := by
  refine countable_sqrtClosure ?_
  let a₀ : omegaOne.ToType := Ordinal.ToType.mk ⟨α, hα⟩
  have heq : {x : ℝ | rk e x < α} = e ⁻¹' Set.Iio a₀ := by
    ext x
    change (Ordinal.ToType.toOrd (e x)).1 < α ↔ e x < a₀
    have hlt : (Ordinal.ToType.toOrd (e x)).1 < α ↔
        Ordinal.ToType.toOrd (e x) < ⟨α, hα⟩ := Iff.rfl
    rw [hlt, Ordinal.ToType.toOrd, ← OrderIso.lt_iff_lt Ordinal.ToType.mk,
      OrderIso.apply_symm_apply]
  rw [heq]
  have hmk : #(Set.Iio a₀) < ℵ_ 1 := by
    have h1 := Cardinal.mk_Iio_lt a₀ (by
      rw [omegaOne, Cardinal.mk_ord_toType, Ordinal.type_toType])
    simpa only [omegaOne, Cardinal.mk_ord_toType] using h1
  have hcb : (Set.Iio a₀).Countable :=
    Cardinal.le_aleph0_iff_set_countable.1 (Cardinal.lt_aleph_one_iff.1 hmk)
  exact hcb.preimage e.injective

theorem countable_M (e : ℝ ≃ omegaOne.ToType) {α : Ordinal.{0}} (hα : α < omegaOne) :
    (M e α).Countable :=
  ((countable_K e hα).prod (countable_K e hα)).mono fun _ hp ↦ Set.mem_prod.2 ⟨hp.1, hp.2⟩

theorem countable_kline (e : ℝ ≃ omegaOne.ToType) {α : Ordinal.{0}} (hα : α < omegaOne) :
    Countable (KLine (K e α)) := by
  have : Countable (K e α) := countable_K e hα
  let f : KLine (K e α) → (K e α) × (K e α) × (K e α) :=
    fun L ↦ (⟨L.a, L.ha⟩, ⟨L.b, L.hb⟩, ⟨L.c, L.hc⟩)
  refine Function.Injective.countable (f := f) fun L₁ L₂ h ↦ ?_
  cases L₁; cases L₂
  simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  rfl

theorem K_limit (e : ℝ ≃ omegaOne.ToType) {o : Ordinal.{0}} (ho : Order.IsSuccLimit o) {x : ℝ}
    (hx : x ∈ K e o) : ∃ α < o, x ∈ K e α := by
  have : Nonempty {α : Ordinal.{0} // α < o} := ⟨⟨0, ho.bot_lt⟩⟩
  let T : {α : Ordinal.{0} // α < o} → Set ℝ := fun α ↦ {y : ℝ | rk e y < α.1}
  have hsub : {y : ℝ | rk e y < o} ⊆ ⋃ α : {α : Ordinal.{0} // α < o}, T α := by
    intro y hy
    refine Set.mem_iUnion.2 ⟨⟨rk e y + 1, ho.succ_lt hy⟩, ?_⟩
    exact show rk e y < rk e y + 1 from Order.lt_add_one_iff.2 le_rfl
  have hdir : ∀ i j : {α : Ordinal.{0} // α < o}, ∃ k, T i ⊆ T k ∧ T j ⊆ T k := fun i j ↦
    ⟨⟨max i.1 j.1, max_lt i.2 j.2⟩,
      fun y (hy : rk e y < i.1) ↦ show rk e y < max i.1 j.1 from lt_of_lt_of_le hy (le_max_left _ _),
      fun y (hy : rk e y < j.1) ↦ show rk e y < max i.1 j.1 from lt_of_lt_of_le hy (le_max_right _ _)⟩
  obtain ⟨⟨α, hαo⟩, hmem⟩ := mem_sqrtClosure_iUnion_of_directed T hdir (sqrtClosure_mono hsub hx)
  exact ⟨α, hαo, hmem⟩

theorem kline_limit (e : ℝ ≃ omegaOne.ToType) {o : Ordinal.{0}} (ho : Order.IsSuccLimit o)
    (L : KLine (K e o)) : ∃ (α : Ordinal.{0}) (hα : α < o) (L₀ : KLine (K e α)),
      L₀.lift (K_mono e hα.le) = L := by
  obtain ⟨α₁, hα₁, ha⟩ := K_limit e ho L.ha
  obtain ⟨α₂, hα₂, hb⟩ := K_limit e ho L.hb
  obtain ⟨α₃, hα₃, hc⟩ := K_limit e ho L.hc
  let α := max α₁ (max α₂ α₃)
  have hα : α < o := max_lt hα₁ (max_lt hα₂ hα₃)
  refine ⟨α, hα, ⟨L.a, L.b, L.c, K_mono e (le_max_left _ _) ha,
    K_mono e ((le_max_left _ _).trans (le_max_right _ _)) hb,
    K_mono e ((le_max_right _ _).trans (le_max_right _ _)) hc, L.hne⟩, rfl⟩

/-! ### Stage invariant and base coloring -/

/-- Set of colors occurring on a non-fixed reflected pair `(a, L.reflect a)` inside `A`. -/
def ReflColors {K₀ : Subfield ℝ} (A : Set Pt) (L : KLine K₀) (χ : Pt → ℕ) : Set ℕ :=
  {k | ∃ a ∈ A, χ a = k ∧ L.reflect a ≠ a ∧ χ (L.reflect a) = k}

/-- Pairwise distinct distances on color classes in `M α`, and finitely many reflected same-color
pairs across every `K α`-line. -/
def Good (e : ℝ ≃ omegaOne.ToType) (α : Ordinal.{0}) (χ : Pt → ℕ) : Prop :=
  (∀ x ∈ M e α, ∀ y ∈ M e α, ∀ z ∈ M e α, ∀ w ∈ M e α,
    x ≠ y → z ≠ w → χ x = χ y → χ x = χ z → χ x = χ w →
      sqDist x y = sqDist z w → (x = z ∧ y = w) ∨ (x = w ∧ y = z)) ∧
  ∀ L : KLine (K e α), (ReflColors (M e α) L χ).Finite

/-- Base coloring injecting `M 0` into `ℕ`. -/
def baseColor (e : ℝ ≃ omegaOne.ToType) : Pt → ℕ :=
  Classical.choose ((Set.countable_iff_exists_injOn.1
    (countable_M e (Order.IsSuccLimit.bot_lt omegaOne_isSuccLimit))))

theorem baseColor_injOn (e : ℝ ≃ omegaOne.ToType) : Set.InjOn (baseColor e) (M e 0) :=
  Classical.choose_spec ((Set.countable_iff_exists_injOn.1
    (countable_M e (Order.IsSuccLimit.bot_lt omegaOne_isSuccLimit))))

theorem good_baseColor (e : ℝ ≃ omegaOne.ToType) : Good e 0 (baseColor e) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy _ _ _ _ hxy _ hcol _ _ _
    exact absurd (baseColor_injOn e hx hy hcol) hxy
  · intro L
    have hsub : ReflColors (M e 0) L (baseColor e) = ∅ := by
      ext k
      simp only [ReflColors, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨a, ha, rfl, hne, hcol⟩
      have ha' : L.reflect a ∈ M e 0 := L.reflect_inK ha
      exact hne (baseColor_injOn e ha' ha hcol)
    rw [hsub]
    exact Set.finite_empty

/-! ### Successor stage extension -/

/-- Layer of points added at stage `α + 1`. -/
def Layer (e : ℝ ≃ omegaOne.ToType) (α : Ordinal.{0}) : Type :=
  {p : Pt // p ∈ M e (α + 1) ∧ p ∉ M e α}

/-- `K (α + 1)`-lines not equal in locus to any `K α`-line. -/
def NewLines (e : ℝ ≃ omegaOne.ToType) (α : Ordinal.{0}) : Type :=
  {L : KLine (K e (α + 1)) // ∀ L₀ : KLine (K e α), L₀.locus ≠ L.locus}

theorem countable_layer (e : ℝ ≃ omegaOne.ToType) {α : Ordinal.{0}} (hα1 : α + 1 < omegaOne) :
    Countable (Layer e α) := by
  have : Countable (M e (α + 1)) := countable_M e hα1
  let f : Layer e α → M e (α + 1) := fun x ↦ ⟨x.1, x.2.1⟩
  exact Function.Injective.countable (f := f) fun x y h ↦
    Subtype.ext (congrArg (fun z : M e (α + 1) ↦ z.1) h)

theorem countable_newLines (e : ℝ ≃ omegaOne.ToType) {α : Ordinal.{0}} (hα1 : α + 1 < omegaOne) :
    Countable (NewLines e α) := by
  have : Countable (KLine (K e (α + 1))) := countable_kline e hα1
  exact inferInstanceAs (Countable {L : KLine (K e (α + 1)) // _})

/-- Enumeration of `Layer` into `ℕ` when `α + 1 < ω₁`. -/
def ptIdx (e : ℝ ≃ omegaOne.ToType) (α : Ordinal.{0}) (hα1 : α + 1 < omegaOne) :
    Layer e α → ℕ :=
  Classical.choose (@exists_injective_nat (Layer e α) (countable_layer e hα1))

theorem ptIdx_inj (e : ℝ ≃ omegaOne.ToType) (α : Ordinal.{0}) (hα1 : α + 1 < omegaOne) :
    Function.Injective (ptIdx e α hα1) :=
  Classical.choose_spec (@exists_injective_nat (Layer e α) (countable_layer e hα1))

/-- Enumeration of `NewLines` into `ℕ` when `α + 1 < ω₁`. -/
def lineIdx (e : ℝ ≃ omegaOne.ToType) (α : Ordinal.{0}) (hα1 : α + 1 < omegaOne) :
    NewLines e α → ℕ :=
  Classical.choose (@exists_injective_nat (NewLines e α) (countable_newLines e hα1))

theorem lineIdx_inj (e : ℝ ≃ omegaOne.ToType) (α : Ordinal.{0}) (hα1 : α + 1 < omegaOne) :
    Function.Injective (lineIdx e α hα1) :=
  Classical.choose_spec (@exists_injective_nat (NewLines e α) (countable_newLines e hα1))

/-- Finite forbidden-color set at index `m` in the successor construction. -/
def forbSet (e : ℝ ≃ omegaOne.ToType) (α : Ordinal.{0}) (hα1 : α + 1 < omegaOne)
    (χ : Pt → ℕ) (m : ℕ) (prev : ∀ j < m, ℕ) : Finset ℕ :=
  let prevCols : Finset ℕ :=
    (Finset.range m).attach.image fun j ↦ prev j.1 (Finset.mem_range.1 j.2)
  if hp : ∃ lp : Layer e α, ptIdx e α hα1 lp = m then
    let p : Pt := hp.choose.1
    let circleCols : Finset ℕ :=
      if hC : ∃ C : KCircle (K e α), p ∈ C.locus then
        {χ (hC.choose.cx, hC.choose.cy)}
      else ∅
    let lineCols : Finset ℕ :=
      if hL : ∃ L : KLine (K e α), p ∈ L.locus then
        if hfin : (ReflColors (M e α) hL.choose χ).Finite then hfin.toFinset else ∅
      else ∅
    let newReflCols : Finset ℕ :=
      (Finset.range m).biUnion fun j ↦
        if hJ : ∃ nL : NewLines e α, lineIdx e α hα1 nL = j ∧ nL.1.reflect p ∈ M e α then
          {χ (hJ.choose.1.reflect p)}
        else ∅
    prevCols ∪ circleCols ∪ lineCols ∪ newReflCols
  else
    prevCols

/-- Greedy color chooser on `ℕ` for stage `α + 1`. -/
def chooseColor (e : ℝ ≃ omegaOne.ToType) (α : Ordinal.{0}) (hα1 : α + 1 < omegaOne)
    (χ : Pt → ℕ) : ℕ → ℕ :=
  WellFounded.fix Nat.lt_wfRel.wf fun m prev ↦ (forbSet e α hα1 χ m prev).sup id + 1

theorem chooseColor_eq (e : ℝ ≃ omegaOne.ToType) (α : Ordinal.{0}) (hα1 : α + 1 < omegaOne)
    (χ : Pt → ℕ) (m : ℕ) :
    chooseColor e α hα1 χ m =
      (forbSet e α hα1 χ m (fun j _ ↦ chooseColor e α hα1 χ j)).sup id + 1 :=
  WellFounded.fix_eq Nat.lt_wfRel.wf _ m

theorem not_mem_forbSet_chooseColor (e : ℝ ≃ omegaOne.ToType) (α : Ordinal.{0})
    (hα1 : α + 1 < omegaOne) (χ : Pt → ℕ) (m : ℕ) :
    chooseColor e α hα1 χ m ∉ forbSet e α hα1 χ m (fun j _ ↦ chooseColor e α hα1 χ j) := by
  intro hmem
  have hle : chooseColor e α hα1 χ m ≤
      (forbSet e α hα1 χ m (fun j _ ↦ chooseColor e α hα1 χ j)).sup id :=
    Finset.le_sup (f := id) hmem
  rw [chooseColor_eq] at hle
  omega

theorem chooseColor_injective (e : ℝ ≃ omegaOne.ToType) (α : Ordinal.{0})
    (hα1 : α + 1 < omegaOne) (χ : Pt → ℕ) :
    Function.Injective (chooseColor e α hα1 χ) := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hm : chooseColor e α hα1 χ i ∈
        forbSet e α hα1 χ j (fun k _ ↦ chooseColor e α hα1 χ k) := by
      have hprev : chooseColor e α hα1 χ i ∈
          (Finset.range j).attach.image fun k ↦ chooseColor e α hα1 χ k.1 :=
        Finset.mem_image.2 ⟨⟨i, Finset.mem_range.2 hlt⟩, Finset.mem_attach _ _, rfl⟩
      unfold forbSet
      split_ifs <;> simp [hprev]
    rw [hij] at hm
    exact absurd hm (not_mem_forbSet_chooseColor e α hα1 χ j)
  · rfl
  · have hm : chooseColor e α hα1 χ j ∈
        forbSet e α hα1 χ i (fun k _ ↦ chooseColor e α hα1 χ k) := by
      have hprev : chooseColor e α hα1 χ j ∈
          (Finset.range i).attach.image fun k ↦ chooseColor e α hα1 χ k.1 :=
        Finset.mem_image.2 ⟨⟨j, Finset.mem_range.2 hgt⟩, Finset.mem_attach _ _, rfl⟩
      unfold forbSet
      split_ifs <;> simp [hprev]
    rw [← hij] at hm
    exact absurd hm (not_mem_forbSet_chooseColor e α hα1 χ i)

/-- Extension of `χ` from `M α` to `M (α + 1)`. -/
def extendSucc (e : ℝ ≃ omegaOne.ToType) (α : Ordinal.{0}) (χ : Pt → ℕ) (p : Pt) : ℕ :=
  if hα1 : α + 1 < omegaOne then
    if hp : p ∈ M e (α + 1) ∧ p ∉ M e α then
      chooseColor e α hα1 χ (ptIdx e α hα1 ⟨p, hp⟩)
    else χ p
  else χ p

theorem extendSucc_eq_of_mem (e : ℝ ≃ omegaOne.ToType) {α : Ordinal.{0}} (χ : Pt → ℕ)
    {p : Pt} (hp : p ∈ M e α) : extendSucc e α χ p = χ p := by
  unfold extendSucc
  split_ifs with hα1 hlayer
  · exact absurd hp hlayer.2
  · rfl
  · rfl

theorem extendSucc_eq_chooseColor (e : ℝ ≃ omegaOne.ToType) {α : Ordinal.{0}}
    (hα1 : α + 1 < omegaOne) (χ : Pt → ℕ) {p : Pt} (hp : p ∈ M e (α + 1) ∧ p ∉ M e α) :
    extendSucc e α χ p = chooseColor e α hα1 χ (ptIdx e α hα1 ⟨p, hp⟩) := by
  simp only [extendSucc, dite_eq_left hα1, dite_eq_left hp]

theorem extendSucc_injOn_layer (e : ℝ ≃ omegaOne.ToType) {α : Ordinal.{0}}
    (hα1 : α + 1 < omegaOne) (χ : Pt → ℕ) {p q : Pt}
    (hp : p ∈ M e (α + 1) ∧ p ∉ M e α) (hq : q ∈ M e (α + 1) ∧ q ∉ M e α)
    (heq : extendSucc e α χ p = extendSucc e α χ q) : p = q := by
  rw [extendSucc_eq_chooseColor e hα1 χ hp, extendSucc_eq_chooseColor e hα1 χ hq] at heq
  exact congrArg Subtype.val (ptIdx_inj e α hα1 (chooseColor_injective e α hα1 χ heq))

theorem extendSucc_ne_circle_center (e : ℝ ≃ omegaOne.ToType) {α : Ordinal.{0}}
    (hα1 : α + 1 < omegaOne) (χ : Pt → ℕ) {p : Pt} (hp : p ∈ M e (α + 1) ∧ p ∉ M e α)
    {C : KCircle (K e α)} (hpC : p ∈ C.locus) :
    extendSucc e α χ p ≠ χ (C.cx, C.cy) := by
  rw [extendSucc_eq_chooseColor e hα1 χ hp]
  set m := ptIdx e α hα1 ⟨p, hp⟩
  have hmem : χ (C.cx, C.cy) ∈
      forbSet e α hα1 χ m (fun j _ ↦ chooseColor e α hα1 χ j) := by
    have hex : ∃ lp : Layer e α, ptIdx e α hα1 lp = m := ⟨⟨p, hp⟩, rfl⟩
    have hlp : hex.choose = ⟨p, hp⟩ := ptIdx_inj e α hα1 hex.choose_spec
    have hp_eq : hex.choose.1 = p := congrArg Subtype.val hlp
    have hCex : ∃ C₀ : KCircle (K e α), hex.choose.1 ∈ C₀.locus := ⟨C, hp_eq ▸ hpC⟩
    have hcent : (hCex.choose.cx, hCex.choose.cy) = (C.cx, C.cy) :=
      unique_circle_center (isQuadClosed_sqrtClosure _) hp.2 (hp_eq ▸ hCex.choose_spec) hpC
    unfold forbSet
    simp only [dite_eq_left hex, Finset.mem_union, dite_eq_left hCex, Finset.mem_singleton]
    left; left; right
    rw [hcent]
  intro heq
  exact not_mem_forbSet_chooseColor e α hα1 χ m (heq ▸ hmem)

theorem extendSucc_not_mem_reflColors (e : ℝ ≃ omegaOne.ToType) {α : Ordinal.{0}}
    (hα1 : α + 1 < omegaOne) (χ : Pt → ℕ) (hχ : Good e α χ)
    {p : Pt} (hp : p ∈ M e (α + 1) ∧ p ∉ M e α)
    {L : KLine (K e α)} (hpL : p ∈ L.locus) {k : ℕ}
    (hk : k ∈ ReflColors (M e α) L χ) :
    extendSucc e α χ p ≠ k := by
  rw [extendSucc_eq_chooseColor e hα1 χ hp]
  set m := ptIdx e α hα1 ⟨p, hp⟩
  have hmem : k ∈ forbSet e α hα1 χ m (fun j _ ↦ chooseColor e α hα1 χ j) := by
    have hex : ∃ lp : Layer e α, ptIdx e α hα1 lp = m := ⟨⟨p, hp⟩, rfl⟩
    have hlp : hex.choose = ⟨p, hp⟩ := ptIdx_inj e α hα1 hex.choose_spec
    have hp_eq : hex.choose.1 = p := congrArg Subtype.val hlp
    have hLex : ∃ L₀ : KLine (K e α), hex.choose.1 ∈ L₀.locus := ⟨L, hp_eq ▸ hpL⟩
    have hloc : hLex.choose.locus = L.locus :=
      unique_line_locus hp.2 (hp_eq ▸ hLex.choose_spec) hpL
    have hrefl : hLex.choose.reflect = L.reflect := KLine.reflect_eq_of_locus_eq hloc
    have hfin₀ : (ReflColors (M e α) hLex.choose χ).Finite := hχ.2 hLex.choose
    have hk₀ : k ∈ ReflColors (M e α) hLex.choose χ := by
      simpa only [ReflColors, hrefl] using hk
    unfold forbSet
    simp only [dite_eq_left hex, Finset.mem_union, dite_eq_left hLex, dite_eq_left hfin₀,
      Set.Finite.mem_toFinset]
    left; right; exact hk₀
  intro heq
  exact not_mem_forbSet_chooseColor e α hα1 χ m (heq ▸ hmem)

theorem extendSucc_ne_newLine_reflect (e : ℝ ≃ omegaOne.ToType) {α : Ordinal.{0}}
    (hα1 : α + 1 < omegaOne) (χ : Pt → ℕ) {p : Pt} (hp : p ∈ M e (α + 1) ∧ p ∉ M e α)
    {nL : NewLines e α} (hj : lineIdx e α hα1 nL < ptIdx e α hα1 ⟨p, hp⟩)
    (hrefl : nL.1.reflect p ∈ M e α) :
    extendSucc e α χ p ≠ χ (nL.1.reflect p) := by
  rw [extendSucc_eq_chooseColor e hα1 χ hp]
  set m := ptIdx e α hα1 ⟨p, hp⟩
  have hmem : χ (nL.1.reflect p) ∈
      forbSet e α hα1 χ m (fun j _ ↦ chooseColor e α hα1 χ j) := by
    have hex : ∃ lp : Layer e α, ptIdx e α hα1 lp = m := ⟨⟨p, hp⟩, rfl⟩
    have hlp : hex.choose = ⟨p, hp⟩ := ptIdx_inj e α hα1 hex.choose_spec
    have hp_eq : hex.choose.1 = p := congrArg Subtype.val hlp
    have hJ : ∃ nL₀ : NewLines e α, lineIdx e α hα1 nL₀ = lineIdx e α hα1 nL ∧
        nL₀.1.reflect hex.choose.1 ∈ M e α :=
      ⟨nL, rfl, hp_eq.symm ▸ hrefl⟩
    have hnL : hJ.choose = nL := lineIdx_inj e α hα1 hJ.choose_spec.1
    unfold forbSet
    simp only [dite_eq_left hex, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
    right
    refine ⟨lineIdx e α hα1 nL, hj, ?_⟩
    rw [dite_eq_left hJ, Finset.mem_singleton, hnL, hp_eq]
  intro heq
  exact not_mem_forbSet_chooseColor e α hα1 χ m (heq ▸ hmem)

theorem reflColors_extendSucc_oldLine (e : ℝ ≃ omegaOne.ToType) {α : Ordinal.{0}}
    (hα1 : α + 1 < omegaOne) (χ : Pt → ℕ) (L : KLine (K e α)) :
    ReflColors (M e (α + 1)) L (extendSucc e α χ) = ReflColors (M e α) L χ := by
  ext k
  constructor
  · rintro ⟨a, ha, rfl, hne, hcol⟩
    by_cases ha_old : a ∈ M e α
    · have hb_old : L.reflect a ∈ M e α := L.reflect_inK ha_old
      refine ⟨a, ha_old, (extendSucc_eq_of_mem e χ ha_old).symm, hne, ?_⟩
      rw [← extendSucc_eq_of_mem e χ hb_old]
      exact hcol
    · have hb_new : L.reflect a ∈ M e (α + 1) :=
        (L.lift (K_mono e (le_self_add))).reflect_inK ha
      have hb_not_old : L.reflect a ∉ M e α := by
        intro hb_old
        have : a ∈ M e α := by
          rw [← L.reflect_involutive a]
          exact L.reflect_inK hb_old
        exact ha_old this
      exact absurd (extendSucc_injOn_layer e hα1 χ ⟨hb_new, hb_not_old⟩ ⟨ha, ha_old⟩ hcol) hne
  · rintro ⟨a, ha_old, rfl, hne, hcol⟩
    have ha_new : a ∈ M e (α + 1) := M_mono e le_self_add ha_old
    have hb_old : L.reflect a ∈ M e α := L.reflect_inK ha_old
    refine ⟨a, ha_new, extendSucc_eq_of_mem e χ ha_old, hne, ?_⟩
    rw [extendSucc_eq_of_mem e χ hb_old]
    exact hcol

theorem good_extendSucc (e : ℝ ≃ omegaOne.ToType) {α : Ordinal.{0}}
    (hα1 : α + 1 < omegaOne) (χ : Pt → ℕ) (hχ : Good e α χ) :
    Good e (α + 1) (extendSucc e α χ) := by
  set χ' := extendSucc e α χ
  refine ⟨?_, ?_⟩
  · intro x hx y hy z hz w hw hxy hzw hxy_col hxz_col hxw_col hdist
    have case_one_new : ∀ a b c d : Pt,
        (a ∈ M e (α + 1) ∧ a ∉ M e α) → b ∈ M e α → c ∈ M e α → d ∈ M e α →
        χ' a = χ' b → χ' a = χ' c → χ' a = χ' d → sqDist a b = sqDist c d → False := by
      intro a b c d ha hb hc hd hab _ _ hd_eq
      simp only [χ', extendSucc_eq_of_mem e χ hb] at hab
      let C : KCircle (K e α) := {
        cx := b.1
        cy := b.2
        r := sqDist c d
        hcx := hb.1
        hcy := hb.2
        hr := sqDist_mem_K hc hd
      }
      have haC : a ∈ C.locus := hd_eq
      exact extendSucc_ne_circle_center e hα1 χ ha haC hab
    have case_two_new_same : ∀ a b d : Pt,
        (a ∈ M e (α + 1) ∧ a ∉ M e α) → b ∈ M e α → d ∈ M e α → b ≠ d →
        χ' a = χ' b → χ' a = χ' d → sqDist a b = sqDist a d → False := by
      intro a b d ha hb hd hbd hab had hsq
      simp only [χ', extendSucc_eq_of_mem e χ hb] at hab
      simp only [χ', extendSucc_eq_of_mem e χ hd] at had
      let L : KLine (K e α) := KLine.bisector (K e α) hb hd hbd
      have haL : a ∈ L.locus := (KLine.mem_bisector_iff hb hd hbd).2 hsq
      have hrefl_b : L.reflect b = d := KLine.bisector_reflect_left hb hd hbd
      have hk : χ b ∈ ReflColors (M e α) L χ :=
        ⟨b, hb, rfl, hrefl_b ▸ hbd.symm, hrefl_b ▸ had.symm.trans hab⟩
      exact extendSucc_not_mem_reflColors e hα1 χ hχ ha haL hk hab
    by_cases hx_old : x ∈ M e α <;> by_cases hy_old : y ∈ M e α <;>
        by_cases hz_old : z ∈ M e α <;> by_cases hw_old : w ∈ M e α
    · exact hχ.1 x hx_old y hy_old z hz_old w hw_old hxy hzw
        (by simpa only [χ', extendSucc_eq_of_mem e χ hx_old, extendSucc_eq_of_mem e χ hy_old] using hxy_col)
        (by simpa only [χ', extendSucc_eq_of_mem e χ hx_old, extendSucc_eq_of_mem e χ hz_old] using hxz_col)
        (by simpa only [χ', extendSucc_eq_of_mem e χ hx_old, extendSucc_eq_of_mem e χ hw_old] using hxw_col)
        hdist
    · exact absurd (case_one_new w z x y ⟨hw, hw_old⟩ hz_old hx_old hy_old
        (hxw_col.symm.trans hxz_col)
        (hxw_col.symm) (hxw_col.symm.trans hxy_col)
        (by rw [sqDist_comm w z, ← hdist, sqDist_comm])) id
    · exact absurd (case_one_new z w x y ⟨hz, hz_old⟩ hw_old hx_old hy_old
        (hxz_col.symm.trans hxw_col) hxz_col.symm (hxz_col.symm.trans hxy_col)
        (by rw [← hdist])) id
    · exact absurd (extendSucc_injOn_layer e hα1 χ ⟨hz, hz_old⟩ ⟨hw, hw_old⟩ (hxz_col.symm.trans hxw_col)) hzw
    · exact absurd (case_one_new y x z w ⟨hy, hy_old⟩ hx_old hz_old hw_old
        hxy_col.symm (hxy_col.symm.trans hxz_col) (hxy_col.symm.trans hxw_col)
        (by rw [sqDist_comm y x, hdist])) id
    · have hyw : y = w := extendSucc_injOn_layer e hα1 χ ⟨hy, hy_old⟩ ⟨hw, hw_old⟩ (hxy_col.symm.trans hxw_col)
      subst hyw
      by_cases hxz : x = z
      · exact Or.inl ⟨hxz, rfl⟩
      · exact absurd (case_two_new_same y x z ⟨hy, hy_old⟩ hx_old hz_old hxz
          hxy_col.symm (hxy_col.symm.trans hxz_col) (by rw [sqDist_comm y x, sqDist_comm y z, hdist])) id
    · have hyz : y = z := extendSucc_injOn_layer e hα1 χ ⟨hy, hy_old⟩ ⟨hz, hz_old⟩ (hxy_col.symm.trans hxz_col)
      subst hyz
      by_cases hxw : x = w
      · exact Or.inr ⟨hxw, rfl⟩
      · exact absurd (case_two_new_same y x w ⟨hy, hy_old⟩ hx_old hw_old hxw
          hxy_col.symm (hxy_col.symm.trans hxw_col) (by rw [sqDist_comm y x, hdist])) id
    · exact absurd (extendSucc_injOn_layer e hα1 χ ⟨hz, hz_old⟩ ⟨hw, hw_old⟩ (hxz_col.symm.trans hxw_col)) hzw
    · exact absurd (case_one_new x y z w ⟨hx, hx_old⟩ hy_old hz_old hw_old
        hxy_col hxz_col hxw_col hdist) id
    · have hxw : x = w := extendSucc_injOn_layer e hα1 χ ⟨hx, hx_old⟩ ⟨hw, hw_old⟩ hxw_col
      subst hxw
      by_cases hyz : y = z
      · exact Or.inr ⟨rfl, hyz⟩
      · exact absurd (case_two_new_same x y z ⟨hx, hx_old⟩ hy_old hz_old hyz
          hxy_col hxz_col (by rw [hdist, sqDist_comm z x])) id
    · have hxz : x = z := extendSucc_injOn_layer e hα1 χ ⟨hx, hx_old⟩ ⟨hz, hz_old⟩ hxz_col
      subst hxz
      by_cases hyw : y = w
      · exact Or.inl ⟨rfl, hyw⟩
      · exact absurd (case_two_new_same x y w ⟨hx, hx_old⟩ hy_old hw_old hyw
          hxy_col hxw_col hdist) id
    · exact absurd (extendSucc_injOn_layer e hα1 χ ⟨hz, hz_old⟩ ⟨hw, hw_old⟩ (hxz_col.symm.trans hxw_col)) hzw
    · exact absurd (extendSucc_injOn_layer e hα1 χ ⟨hx, hx_old⟩ ⟨hy, hy_old⟩ hxy_col) hxy
    · exact absurd (extendSucc_injOn_layer e hα1 χ ⟨hx, hx_old⟩ ⟨hy, hy_old⟩ hxy_col) hxy
    · exact absurd (extendSucc_injOn_layer e hα1 χ ⟨hx, hx_old⟩ ⟨hy, hy_old⟩ hxy_col) hxy
    · exact absurd (extendSucc_injOn_layer e hα1 χ ⟨hx, hx_old⟩ ⟨hy, hy_old⟩ hxy_col) hxy
  · intro L
    by_cases hold : ∃ L₀ : KLine (K e α), L₀.locus = L.locus
    · obtain ⟨L₀, hloc⟩ := hold
      have hrefl : L.reflect = L₀.reflect :=
        KLine.reflect_eq_of_locus_eq (L₁ := L) (L₂ := L₀.lift (K_mono e le_self_add)) hloc.symm
      have heq : ReflColors (M e (α + 1)) L χ' = ReflColors (M e α) L₀ χ := by
        simpa only [ReflColors, hrefl] using reflColors_extendSucc_oldLine e hα1 χ L₀
      rw [heq]
      exact hχ.2 L₀
    · push Not at hold
      let nL : NewLines e α := ⟨L, hold⟩
      refine (((Finset.range (lineIdx e α hα1 nL + 1)).image
        (chooseColor e α hα1 χ) : Finset ℕ).finite_toSet).subset ?_
      intro k ⟨a, ha, hka, hne, hcol⟩
      have hb : L.reflect a ∈ M e (α + 1) := L.reflect_inK ha
      have key : ∀ p b : Pt, p ∈ M e (α + 1) ∧ p ∉ M e α → b ∈ M e α →
          L.reflect p = b → χ' p = k → χ' b = k →
          k ∈ ((Finset.range (lineIdx e α hα1 nL + 1)).image (chooseColor e α hα1 χ) : Set ℕ) := by
        intro p b hp hb_old hrefl hkp hkb
        have hle : ptIdx e α hα1 ⟨p, hp⟩ ≤ lineIdx e α hα1 nL := by
          by_contra hgt
          have hj : lineIdx e α hα1 nL < ptIdx e α hα1 ⟨p, hp⟩ := by omega
          simp only [χ', extendSucc_eq_of_mem e χ hb_old] at hkb
          exact extendSucc_ne_newLine_reflect e hα1 χ hp hj (hrefl.symm ▸ hb_old)
            (hrefl ▸ hkp.trans hkb.symm)
        rw [Finset.mem_coe, Finset.mem_image]
        refine ⟨ptIdx e α hα1 ⟨p, hp⟩, Finset.mem_range.2 (Nat.lt_succ_of_le hle), ?_⟩
        simp only [← hkp, χ', extendSucc_eq_chooseColor e hα1 χ hp]
      by_cases ha_old : a ∈ M e α <;> by_cases hb_old : L.reflect a ∈ M e α
      · let L₀ : KLine (K e α) := KLine.bisector (K e α) ha_old hb_old hne.symm
        have hloc : L₀.locus = L.locus := by
          ext x
          rw [KLine.mem_bisector_iff ha_old hb_old hne.symm, ← KLine.mem_locus_iff_sqDist_reflect L hne x]
        exact absurd hloc (hold L₀)
      · exact key (L.reflect a) a ⟨hb, hb_old⟩ ha_old (L.reflect_involutive a) hcol hka
      · exact key a (L.reflect a) ⟨ha, ha_old⟩ hb_old rfl hka hcol
      · exact absurd (extendSucc_injOn_layer e hα1 χ ⟨hb, hb_old⟩ ⟨ha, ha_old⟩ (hcol.trans hka.symm)) hne

/-! ### Transfinite recursion along `ω₁` -/

/-- The family of stage colorings along `Ordinal.{0}` via `limitRecOn`. -/
def stageColor (e : ℝ ≃ omegaOne.ToType) (α : Ordinal.{0}) : Pt → ℕ :=
  Ordinal.limitRecOn α (baseColor e) (fun β χ ↦ extendSucc e β χ) fun o _ rec ↦
    fun p ↦ if hp : ∃ β < o, p ∈ M e β then rec hp.choose hp.choose_spec.1 p else baseColor e p

@[simp]
theorem stageColor_zero (e : ℝ ≃ omegaOne.ToType) : stageColor e 0 = baseColor e :=
  Ordinal.limitRecOn_zero _ _ _

@[simp]
theorem stageColor_add_one (e : ℝ ≃ omegaOne.ToType) (α : Ordinal.{0}) :
    stageColor e (α + 1) = extendSucc e α (stageColor e α) :=
  Ordinal.limitRecOn_add_one _ _ _ _

theorem stageColor_limit (e : ℝ ≃ omegaOne.ToType) {o : Ordinal.{0}} (ho : Order.IsSuccLimit o) :
    stageColor e o = fun p ↦
      if hp : ∃ β < o, p ∈ M e β then stageColor e hp.choose p else baseColor e p :=
  Ordinal.limitRecOn_limit o _ _ _ ho

/-- Invariant propagated along `α < ω₁`. -/
def StageInv (e : ℝ ≃ omegaOne.ToType) (α : Ordinal.{0}) : Prop :=
  α < omegaOne →
    Good e α (stageColor e α) ∧
    (∀ γ ≤ α, ∀ p ∈ M e γ, stageColor e α p = stageColor e γ p) ∧
    (∀ γ ≤ α, ∀ L : KLine (K e γ),
      ReflColors (M e α) L (stageColor e α) = ReflColors (M e γ) L (stageColor e γ))

theorem stageInv_all (e : ℝ ≃ omegaOne.ToType) (α : Ordinal.{0}) : StageInv e α := by
  refine Ordinal.limitRecOn α ?_ ?_ ?_
  · intro _
    refine ⟨by simpa only [stageColor_zero] using good_baseColor e, ?_, ?_⟩
    · intro γ hγ p _
      obtain rfl : γ = 0 := le_bot_iff.1 hγ
      rfl
    · intro γ hγ L
      obtain rfl : γ = 0 := le_bot_iff.1 hγ
      rfl
  · intro o ih ho1
    have ho : o < omegaOne := lt_of_le_of_lt le_self_add ho1
    obtain ⟨hgood, hagree, hrefl⟩ := ih ho
    refine ⟨?_, ?_, ?_⟩
    · rw [stageColor_add_one]
      exact good_extendSucc e ho1 (stageColor e o) hgood
    · intro γ hγ p hp
      rcases eq_or_lt_of_le hγ with rfl | hlt
      · rfl
      · have hγo : γ ≤ o := Order.lt_add_one_iff.1 hlt
        rw [stageColor_add_one]
        have hpo : p ∈ M e o := M_mono e hγo hp
        rw [extendSucc_eq_of_mem e (stageColor e o) hpo]
        exact hagree γ hγo p hp
    · intro γ hγ L
      rcases eq_or_lt_of_le hγ with rfl | hlt
      · rfl
      · have hγo : γ ≤ o := Order.lt_add_one_iff.1 hlt
        rw [stageColor_add_one]
        let Lo : KLine (K e o) := L.lift (K_mono e hγo)
        have heq : ReflColors (M e (o + 1)) Lo (extendSucc e o (stageColor e o)) =
            ReflColors (M e o) Lo (stageColor e o) :=
          reflColors_extendSucc_oldLine e ho1 (stageColor e o) Lo
        change ReflColors (M e (o + 1)) L _ = _
        change ReflColors (M e (o + 1)) L _ = ReflColors (M e o) L _ at heq
        rw [heq]
        exact hrefl γ hγo L
  · intro o ho ih ho_lim
    have hlt_o : ∀ α < o, ∀ γ ≤ α, ∀ p ∈ M e γ, stageColor e α p = stageColor e γ p :=
      fun α hαo ↦ (ih α hαo (hαo.trans ho_lim)).2.1
    have heq_of_mem : ∀ {α β : Ordinal.{0}} (hα : α < o) (hβ : β < o) {p : Pt},
        p ∈ M e α → p ∈ M e β → stageColor e α p = stageColor e β p := by
      intro α β hα hβ p hpα hpβ
      have hm : max α β < o := max_lt hα hβ
      have h1 := hlt_o (max α β) hm α (le_max_left α β) p hpα
      have h2 := hlt_o (max α β) hm β (le_max_right α β) p hpβ
      exact h1.symm.trans h2
    have hM : ∀ q ∈ M e o, ∃ β < o, q ∈ M e β := by
      intro q ⟨hq1, hq2⟩
      obtain ⟨β₁, hβ₁, hq1'⟩ := K_limit e ho hq1
      obtain ⟨β₂, hβ₂, hq2'⟩ := K_limit e ho hq2
      exact ⟨max β₁ β₂, max_lt hβ₁ hβ₂, K_mono e (le_max_left _ _) hq1',
        K_mono e (le_max_right _ _) hq2'⟩
    have hagree : ∀ γ ≤ o, ∀ p ∈ M e γ, stageColor e o p = stageColor e γ p := by
      intro γ hγ p hp
      rcases eq_or_lt_of_le hγ with rfl | hγo
      · rfl
      · rw [stageColor_limit e ho]
        have hex : ∃ β < o, p ∈ M e β := ⟨γ, hγo, hp⟩
        dsimp only
        rw [dite_eq_left hex]
        exact heq_of_mem hex.choose_spec.1 hγo hex.choose_spec.2 hp
    have hrefl_o : ∀ γ ≤ o, ∀ L : KLine (K e γ),
        ReflColors (M e o) L (stageColor e o) = ReflColors (M e γ) L (stageColor e γ) := by
      intro γ hγ L
      rcases eq_or_lt_of_le hγ with rfl | hγo
      · rfl
      · ext k
        constructor
        · rintro ⟨a, ha_o, rfl, hne, hcol⟩
          obtain ⟨β₁, hβ₁, ha₁⟩ := hM a ha_o
          have hb_o : L.reflect a ∈ M e o := (L.lift (K_mono e hγ)).reflect_inK ha_o
          obtain ⟨β₂, hβ₂, hb₂⟩ := hM (L.reflect a) hb_o
          let α := max γ (max β₁ β₂)
          have hαo : α < o := max_lt hγo (max_lt hβ₁ hβ₂)
          have haα : a ∈ M e α := M_mono e ((le_max_left _ _).trans (le_max_right _ _)) ha₁
          have hbα : L.reflect a ∈ M e α := M_mono e ((le_max_right _ _).trans (le_max_right _ _)) hb₂
          have hk_α : stageColor e o a ∈ ReflColors (M e α) L (stageColor e α) := by
            refine ⟨a, haα, (hagree α hαo.le a haα).symm, hne, ?_⟩
            rw [← hagree α hαo.le (L.reflect a) hbα]
            exact hcol
          rw [(ih α hαo (hαo.trans ho_lim)).2.2 γ (le_max_left _ _) L] at hk_α
          exact hk_α
        · rintro ⟨a, ha_γ, rfl, hne, hcol⟩
          have hb_γ : L.reflect a ∈ M e γ := L.reflect_inK ha_γ
          refine ⟨a, M_mono e hγ ha_γ, hagree γ hγ a ha_γ, hne, ?_⟩
          rw [hagree γ hγ (L.reflect a) hb_γ]
          exact hcol
    refine ⟨⟨?_, ?_⟩, hagree, hrefl_o⟩
    · intro x hx y hy z hz w hw hxy hzw hxy_col hxz_col hxw_col hdist
      obtain ⟨β₁, hβ₁, hx'⟩ := hM x hx
      obtain ⟨β₂, hβ₂, hy'⟩ := hM y hy
      obtain ⟨β₃, hβ₃, hz'⟩ := hM z hz
      obtain ⟨β₄, hβ₄, hw'⟩ := hM w hw
      let α := max β₁ (max β₂ (max β₃ β₄))
      have hαo : α < o := max_lt hβ₁ (max_lt hβ₂ (max_lt hβ₃ hβ₄))
      have hxα : x ∈ M e α := M_mono e (le_max_left _ _) hx'
      have hyα : y ∈ M e α := M_mono e ((le_max_left _ _).trans (le_max_right _ _)) hy'
      have hzα : z ∈ M e α := M_mono e ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hz'
      have hwα : w ∈ M e α := M_mono e ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hw'
      have hgoodα := (ih α hαo (hαo.trans ho_lim)).1
      refine hgoodα.1 x hxα y hyα z hzα w hwα hxy hzw ?_ ?_ ?_ hdist
      · rwa [← hagree α hαo.le x hxα, ← hagree α hαo.le y hyα]
      · rwa [← hagree α hαo.le x hxα, ← hagree α hαo.le z hzα]
      · rwa [← hagree α hαo.le x hxα, ← hagree α hαo.le w hwα]
    · intro L
      obtain ⟨γ, hγo, L₀, hL⟩ := kline_limit e ho L
      have hsub : L.reflect = L₀.reflect := by rw [← hL]; rfl
      have heq : ReflColors (M e o) L (stageColor e o) = ReflColors (M e γ) L₀ (stageColor e γ) := by
        simpa only [ReflColors, hsub] using hrefl_o γ hγo.le L₀
      rw [heq]
      exact (ih γ hγo (hγo.trans ho_lim)).1.2 L₀

/-- Global coloring on `ℝ²` assigning each point its color at a containing stage `< ω₁`. -/
def globalColor (e : ℝ ≃ omegaOne.ToType) (p : Pt) : ℕ :=
  let α := (exists_M_of_pt e p).choose
  stageColor e α p

theorem globalColor_eq_stageColor (e : ℝ ≃ omegaOne.ToType) {α : Ordinal.{0}} (hα : α < omegaOne)
    {p : Pt} (hp : p ∈ M e α) : globalColor e p = stageColor e α p := by
  dsimp only [globalColor]
  set β := (exists_M_of_pt e p).choose
  have hβ : β < omegaOne := (exists_M_of_pt e p).choose_spec.1
  have hpβ : p ∈ M e β := (exists_M_of_pt e p).choose_spec.2
  have h1 := (stageInv_all e (max α β) (max_lt hα hβ)).2.1 β (le_max_right α β) p hpβ
  have h2 := (stageInv_all e (max α β) (max_lt hα hβ)).2.1 α (le_max_left α β) p hp
  exact h1.symm.trans h2

theorem globalColor_distinct (e : ℝ ≃ omegaOne.ToType) :
    ∀ x y z w : Pt, x ≠ y → z ≠ w →
      globalColor e x = globalColor e y →
      globalColor e x = globalColor e z →
      globalColor e x = globalColor e w →
      sqDist x y = sqDist z w → (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
  intro x y z w hxy hzw cxy cxz cxw hdist
  obtain ⟨α₁, hα₁, hx⟩ := exists_M_of_pt e x
  obtain ⟨α₂, hα₂, hy⟩ := exists_M_of_pt e y
  obtain ⟨α₃, hα₃, hz⟩ := exists_M_of_pt e z
  obtain ⟨α₄, hα₄, hw⟩ := exists_M_of_pt e w
  let α := max α₁ (max α₂ (max α₃ α₄))
  have hα : α < omegaOne := max_lt hα₁ (max_lt hα₂ (max_lt hα₃ hα₄))
  have hxα : x ∈ M e α := M_mono e (le_max_left _ _) hx
  have hyα : y ∈ M e α := M_mono e ((le_max_left _ _).trans (le_max_right _ _)) hy
  have hzα : z ∈ M e α := M_mono e ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hz
  have hwα : w ∈ M e α := M_mono e ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hw
  refine (stageInv_all e α hα).1.1 x hxα y hyα z hzα w hwα hxy hzw ?_ ?_ ?_ hdist
  · rwa [← globalColor_eq_stageColor e hα hxα, ← globalColor_eq_stageColor e hα hyα]
  · rwa [← globalColor_eq_stageColor e hα hxα, ← globalColor_eq_stageColor e hα hzα]
  · rwa [← globalColor_eq_stageColor e hα hxα, ← globalColor_eq_stageColor e hα hwα]

end

end Davies
