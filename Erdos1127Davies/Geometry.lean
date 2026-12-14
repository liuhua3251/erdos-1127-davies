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

public import Erdos1127Davies.SqrtSubfield

@[expose] public section

/-!
# Plane geometry over a square-root-closed subfield of `ℝ`

For a subfield `K : Subfield ℝ` (in particular `K = sqrtClosure S`), we define `K`-lines,
reflections across `K`-lines, perpendicular bisectors of distinct `K`-points, and `K`-circles.
Every intersection of two distinct `K`-lines, a `K`-line and a `K`-circle, or two non-concentric
`K`-circles has coordinates in `K`.
-/

namespace Davies

/-- Planar points in `ℝ²`. -/
abbrev Pt : Type := ℝ × ℝ

/-- Squared Euclidean distance on `ℝ²`. -/
def sqDist (p q : Pt) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

@[simp]
theorem sqDist_self (p : Pt) : sqDist p p = 0 := by
  simp [sqDist]

theorem sqDist_comm (p q : Pt) : sqDist p q = sqDist q p := by
  simp only [sqDist]
  ring

theorem sqDist_nonneg (p q : Pt) : 0 ≤ sqDist p q := by
  unfold sqDist
  positivity

@[simp]
theorem sqDist_eq_zero_iff {p q : Pt} : sqDist p q = 0 ↔ p = q := by
  constructor
  · intro h
    unfold sqDist at h
    have hx : p.1 - q.1 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    have hy : p.2 - q.2 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    ext <;> linarith
  · rintro rfl
    exact sqDist_self p

/-- A point lies in `K²`. -/
def InK (K : Subfield ℝ) (p : Pt) : Prop :=
  p.1 ∈ K ∧ p.2 ∈ K

theorem sqDist_mem_K {K : Subfield ℝ} {p q : Pt} (hp : InK K p) (hq : InK K q) :
    sqDist p q ∈ K :=
  add_mem (pow_mem (sub_mem hp.1 hq.1) 2) (pow_mem (sub_mem hp.2 hq.2) 2)

/-- A line `a * x + b * y + c = 0` with coefficients in `K`. -/
structure KLine (K : Subfield ℝ) where
  a : ℝ
  b : ℝ
  c : ℝ
  ha : a ∈ K
  hb : b ∈ K
  hc : c ∈ K
  hne : a ≠ 0 ∨ b ≠ 0

/-- A circle `(x - cx)² + (y - cy)² = r` with center and squared radius in `K`. -/
structure KCircle (K : Subfield ℝ) where
  cx : ℝ
  cy : ℝ
  r : ℝ
  hcx : cx ∈ K
  hcy : cy ∈ K
  hr : r ∈ K

namespace KLine

variable {K : Subfield ℝ}

/-- The set of real points satisfying `L.a * p.1 + L.b * p.2 + L.c = 0`. -/
def locus (L : KLine K) : Set Pt :=
  {p | L.a * p.1 + L.b * p.2 + L.c = 0}

/-- Orthogonal reflection across `L`. -/
noncomputable def reflect (L : KLine K) (p : Pt) : Pt :=
  let t := 2 * (L.a * p.1 + L.b * p.2 + L.c) / (L.a ^ 2 + L.b ^ 2)
  (p.1 - L.a * t, p.2 - L.b * t)

/-- Lift a `K₁`-line along `K₁ ≤ K₂`. -/
def lift {K₁ K₂ : Subfield ℝ} (h : K₁ ≤ K₂) (L : KLine K₁) : KLine K₂ where
  a := L.a
  b := L.b
  c := L.c
  ha := h L.ha
  hb := h L.hb
  hc := h L.hc
  hne := L.hne

@[simp]
theorem locus_lift {K₁ K₂ : Subfield ℝ} (h : K₁ ≤ K₂) (L : KLine K₁) :
    (L.lift h).locus = L.locus :=
  rfl

@[simp]
theorem reflect_lift {K₁ K₂ : Subfield ℝ} (h : K₁ ≤ K₂) (L : KLine K₁) :
    (L.lift h).reflect = L.reflect :=
  rfl

theorem denom_pos (L : KLine K) : 0 < L.a ^ 2 + L.b ^ 2 := by
  rcases L.hne with ha | hb
  · have : 0 < L.a ^ 2 := sq_pos_of_ne_zero ha
    linarith [sq_nonneg L.b]
  · have : 0 < L.b ^ 2 := sq_pos_of_ne_zero hb
    linarith [sq_nonneg L.a]

theorem denom_ne_zero (L : KLine K) : L.a ^ 2 + L.b ^ 2 ≠ 0 :=
  L.denom_pos.ne'

theorem reflect_inK (L : KLine K) {p : Pt} (hp : InK K p) : InK K (L.reflect p) := by
  have hd : L.a ^ 2 + L.b ^ 2 ∈ K := add_mem (pow_mem L.ha 2) (pow_mem L.hb 2)
  have hu : L.a * p.1 + L.b * p.2 + L.c ∈ K :=
    add_mem (add_mem (mul_mem L.ha hp.1) (mul_mem L.hb hp.2)) L.hc
  have ht : 2 * (L.a * p.1 + L.b * p.2 + L.c) / (L.a ^ 2 + L.b ^ 2) ∈ K :=
    div_mem (mul_mem (ofNat_mem K 2) hu) hd
  exact ⟨sub_mem hp.1 (mul_mem L.ha ht), sub_mem hp.2 (mul_mem L.hb ht)⟩

theorem reflect_involutive (L : KLine K) (p : Pt) : L.reflect (L.reflect p) = p := by
  have hd : L.a ^ 2 + L.b ^ 2 ≠ 0 := L.denom_ne_zero
  simp only [reflect]
  ext <;> field_simp [hd] <;> ring

theorem reflect_eq_self_iff (L : KLine K) (p : Pt) : L.reflect p = p ↔ p ∈ L.locus := by
  have hd : L.a ^ 2 + L.b ^ 2 ≠ 0 := L.denom_ne_zero
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [reflect] at h1 h2
    rcases L.hne with ha | hb
    · have ht : L.a * (2 * (L.a * p.1 + L.b * p.2 + L.c) / (L.a ^ 2 + L.b ^ 2)) = 0 := by linarith
      rcases mul_eq_zero.1 ht with hzero | hzero
      · exact absurd hzero ha
      · rw [div_eq_zero_iff] at hzero
        rcases hzero with hzero | hzero
        · change L.a * p.1 + L.b * p.2 + L.c = 0
          linarith
        · exact absurd hzero hd
    · have ht : L.b * (2 * (L.a * p.1 + L.b * p.2 + L.c) / (L.a ^ 2 + L.b ^ 2)) = 0 := by linarith
      rcases mul_eq_zero.1 ht with hzero | hzero
      · exact absurd hzero hb
      · rw [div_eq_zero_iff] at hzero
        rcases hzero with hzero | hzero
        · change L.a * p.1 + L.b * p.2 + L.c = 0
          linarith
        · exact absurd hzero hd
  · intro hp
    change L.a * p.1 + L.b * p.2 + L.c = 0 at hp
    simp [reflect, hp]

theorem sqDist_reflect_sub (L : KLine K) (a x : Pt) :
    sqDist x (L.reflect a) - sqDist x a =
      4 * (L.a * a.1 + L.b * a.2 + L.c) / (L.a ^ 2 + L.b ^ 2) * (L.a * x.1 + L.b * x.2 + L.c) := by
  have hd : L.a ^ 2 + L.b ^ 2 ≠ 0 := L.denom_ne_zero
  simp only [sqDist, reflect]
  field_simp [hd]
  ring

theorem mem_locus_iff_sqDist_reflect (L : KLine K) {a : Pt} (ha : L.reflect a ≠ a) (x : Pt) :
    x ∈ L.locus ↔ sqDist x a = sqDist x (L.reflect a) := by
  have hna : a ∉ L.locus := fun h ↦ ha ((L.reflect_eq_self_iff a).2 h)
  change L.a * a.1 + L.b * a.2 + L.c ≠ 0 at hna
  have hcoef : 4 * (L.a * a.1 + L.b * a.2 + L.c) / (L.a ^ 2 + L.b ^ 2) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) hna) L.denom_ne_zero
  rw [eq_comm, ← sub_eq_zero, L.sqDist_reflect_sub a x, mul_eq_zero]
  exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left hcoef⟩

theorem exists_mem_locus (L : KLine K) : ∃ p : Pt, p ∈ L.locus := by
  rcases L.hne with ha | hb
  · refine ⟨(-L.c / L.a, 0), ?_⟩
    change L.a * (-L.c / L.a) + L.b * 0 + L.c = 0
    field_simp [ha]
    ring
  · refine ⟨(0, -L.c / L.b), ?_⟩
    change L.a * 0 + L.b * (-L.c / L.b) + L.c = 0
    field_simp [hb]
    ring

/-- Parallel `K`-lines sharing a point have proportional coefficient triples. -/
theorem scale_of_det_eq_zero_of_mem {L₁ L₂ : KLine K}
    (hdet : L₁.a * L₂.b = L₂.a * L₁.b) {p : Pt} (hp₁ : p ∈ L₁.locus) (hp₂ : p ∈ L₂.locus) :
    ∃ s : ℝ, s ≠ 0 ∧ L₂.a = s * L₁.a ∧ L₂.b = s * L₁.b ∧ L₂.c = s * L₁.c := by
  change L₁.a * p.1 + L₁.b * p.2 + L₁.c = 0 at hp₁
  change L₂.a * p.1 + L₂.b * p.2 + L₂.c = 0 at hp₂
  let s : ℝ := (L₂.a * L₁.a + L₂.b * L₁.b) / (L₁.a ^ 2 + L₁.b ^ 2)
  have hd₁ : L₁.a ^ 2 + L₁.b ^ 2 ≠ 0 := L₁.denom_ne_zero
  have hsa : L₂.a = s * L₁.a := by
    dsimp [s]
    rw [div_mul_eq_mul_div, eq_div_iff hd₁]
    linear_combination -L₁.b * hdet
  have hsb : L₂.b = s * L₁.b := by
    dsimp [s]
    rw [div_mul_eq_mul_div, eq_div_iff hd₁]
    linear_combination L₁.a * hdet
  have hsc : L₂.c = s * L₁.c := by
    linear_combination hp₂ - s * hp₁ - p.1 * hsa - p.2 * hsb
  have hs0 : s ≠ 0 := by
    intro hs
    rw [hs, zero_mul] at hsa hsb
    rcases L₂.hne with ha | hb
    · exact ha hsa
    · exact hb hsb
  exact ⟨s, hs0, hsa, hsb, hsc⟩

theorem locus_eq_of_det_eq_zero_of_mem {L₁ L₂ : KLine K}
    (hdet : L₁.a * L₂.b = L₂.a * L₁.b) {p : Pt} (hp₁ : p ∈ L₁.locus) (hp₂ : p ∈ L₂.locus) :
    L₁.locus = L₂.locus := by
  obtain ⟨s, hs0, hsa, hsb, hsc⟩ := scale_of_det_eq_zero_of_mem hdet hp₁ hp₂
  ext q
  change (L₁.a * q.1 + L₁.b * q.2 + L₁.c = 0) ↔ (L₂.a * q.1 + L₂.b * q.2 + L₂.c = 0)
  rw [hsa, hsb, hsc]
  have heq : s * L₁.a * q.1 + s * L₁.b * q.2 + s * L₁.c =
      s * (L₁.a * q.1 + L₁.b * q.2 + L₁.c) := by ring
  rw [heq, mul_eq_zero]
  exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left hs0⟩

theorem reflect_eq_of_locus_eq {L₁ L₂ : KLine K} (h : L₁.locus = L₂.locus) :
    L₁.reflect = L₂.reflect := by
  obtain ⟨p₀, hp₀⟩ := L₁.exists_mem_locus
  have hp₀' : p₀ ∈ L₂.locus := h ▸ hp₀
  let p₁ : Pt := (p₀.1 - L₁.b, p₀.2 + L₁.a)
  have hp₁ : p₁ ∈ L₁.locus := by
    change L₁.a * (p₀.1 - L₁.b) + L₁.b * (p₀.2 + L₁.a) + L₁.c = 0
    change L₁.a * p₀.1 + L₁.b * p₀.2 + L₁.c = 0 at hp₀
    linarith
  have hp₁' : p₁ ∈ L₂.locus := h ▸ hp₁
  change L₂.a * p₀.1 + L₂.b * p₀.2 + L₂.c = 0 at hp₀'
  change L₂.a * (p₀.1 - L₁.b) + L₂.b * (p₀.2 + L₁.a) + L₂.c = 0 at hp₁'
  have hdet : L₁.a * L₂.b = L₂.a * L₁.b := by linarith
  obtain ⟨s, hs0, hsa, hsb, hsc⟩ := scale_of_det_eq_zero_of_mem hdet hp₀ hp₀'
  have hd₁ : L₁.a ^ 2 + L₁.b ^ 2 ≠ 0 := L₁.denom_ne_zero
  funext q
  simp only [reflect]
  rw [hsa, hsb, hsc]
  ext <;> field_simp [hd₁, hs0]

/-- The perpendicular bisector of distinct points `p, q ∈ K²`. -/
def bisector (K : Subfield ℝ) {p q : Pt} (hp : InK K p) (hq : InK K q) (hpq : p ≠ q) :
    KLine K where
  a := 2 * (q.1 - p.1)
  b := 2 * (q.2 - p.2)
  c := p.1 ^ 2 - q.1 ^ 2 + p.2 ^ 2 - q.2 ^ 2
  ha := mul_mem (ofNat_mem K 2) (sub_mem hq.1 hp.1)
  hb := mul_mem (ofNat_mem K 2) (sub_mem hq.2 hp.2)
  hc := sub_mem (add_mem (sub_mem (pow_mem hp.1 2) (pow_mem hq.1 2)) (pow_mem hp.2 2))
    (pow_mem hq.2 2)
  hne := by
    by_contra h
    push Not at h
    apply hpq
    ext <;> linarith

theorem mem_bisector_iff {p q x : Pt} (hp : InK K p) (hq : InK K q) (hpq : p ≠ q) :
    x ∈ (bisector K hp hq hpq).locus ↔ sqDist x p = sqDist x q := by
  change (2 * (q.1 - p.1) * x.1 + 2 * (q.2 - p.2) * x.2 +
    (p.1 ^ 2 - q.1 ^ 2 + p.2 ^ 2 - q.2 ^ 2) = 0) ↔
      ((x.1 - p.1) ^ 2 + (x.2 - p.2) ^ 2 = (x.1 - q.1) ^ 2 + (x.2 - q.2) ^ 2)
  constructor <;> intro h <;> linarith

theorem bisector_reflect_left {p q : Pt} (hp : InK K p) (hq : InK K q) (hpq : p ≠ q) :
    (bisector K hp hq hpq).reflect p = q := by
  have hd : (2 * (q.1 - p.1)) ^ 2 + (2 * (q.2 - p.2)) ^ 2 ≠ 0 := by
    have hsq : 0 < sqDist q p := lt_of_le_of_ne (sqDist_nonneg q p)
      (fun h ↦ hpq (sqDist_eq_zero_iff.1 h.symm).symm)
    unfold sqDist at hsq
    linarith
  have ht : 2 * ((2 * (q.1 - p.1)) * p.1 + (2 * (q.2 - p.2)) * p.2 +
      (p.1 ^ 2 - q.1 ^ 2 + p.2 ^ 2 - q.2 ^ 2)) /
      ((2 * (q.1 - p.1)) ^ 2 + (2 * (q.2 - p.2)) ^ 2) = -1 / 2 := by
    rw [div_eq_iff hd]
    ring
  simp only [reflect, bisector]
  rw [ht]
  ext <;> ring

end KLine

namespace KCircle

/-- The set of real points at squared distance `C.r` from `(C.cx, C.cy)`. -/
def locus {K : Subfield ℝ} (C : KCircle K) : Set Pt :=
  {p | sqDist p (C.cx, C.cy) = C.r}

end KCircle

/-! ### Intersections of `K`-lines and `K`-circles -/

section Intersections

/-- Quadratic closure property for a subfield `K`. -/
def IsQuadClosed (K : Subfield ℝ) : Prop :=
  ∀ a b c x : ℝ, a ∈ K → b ∈ K → c ∈ K → a ≠ 0 → a * x ^ 2 + b * x + c = 0 → x ∈ K

theorem isQuadClosed_sqrtClosure (S : Set ℝ) : IsQuadClosed (sqrtClosure S) :=
  fun _ _ _ _ ha hb hc ha0 hx ↦ mem_sqrtClosure_of_quadratic ha hb hc ha0 hx

theorem inter_lines_inK {K : Subfield ℝ} {L₁ L₂ : KLine K} {p : Pt}
    (hp₁ : p ∈ L₁.locus) (hp₂ : p ∈ L₂.locus) (hne : L₁.locus ≠ L₂.locus) :
    InK K p := by
  have hdet : L₁.a * L₂.b - L₂.a * L₁.b ≠ 0 := by
    intro h0
    exact hne (KLine.locus_eq_of_det_eq_zero_of_mem (sub_eq_zero.1 h0) hp₁ hp₂)
  change L₁.a * p.1 + L₁.b * p.2 + L₁.c = 0 at hp₁
  change L₂.a * p.1 + L₂.b * p.2 + L₂.c = 0 at hp₂
  have hx : p.1 = (L₁.b * L₂.c - L₂.b * L₁.c) / (L₁.a * L₂.b - L₂.a * L₁.b) := by
    rw [eq_div_iff hdet]
    linear_combination L₂.b * hp₁ - L₁.b * hp₂
  have hy : p.2 = (L₂.a * L₁.c - L₁.a * L₂.c) / (L₁.a * L₂.b - L₂.a * L₁.b) := by
    rw [eq_div_iff hdet]
    linear_combination L₁.a * hp₂ - L₂.a * hp₁
  have hdm : L₁.a * L₂.b - L₂.a * L₁.b ∈ K :=
    sub_mem (mul_mem L₁.ha L₂.hb) (mul_mem L₂.ha L₁.hb)
  exact ⟨hx ▸ div_mem (sub_mem (mul_mem L₁.hb L₂.hc) (mul_mem L₂.hb L₁.hc)) hdm,
    hy ▸ div_mem (sub_mem (mul_mem L₂.ha L₁.hc) (mul_mem L₁.ha L₂.hc)) hdm⟩

theorem inter_line_circle_inK {K : Subfield ℝ} (hK : IsQuadClosed K)
    {L : KLine K} {C : KCircle K} {p : Pt}
    (hpL : p ∈ L.locus) (hpC : p ∈ C.locus) : InK K p := by
  change L.a * p.1 + L.b * p.2 + L.c = 0 at hpL
  change (p.1 - C.cx) ^ 2 + (p.2 - C.cy) ^ 2 = C.r at hpC
  rcases L.hne with ha | hb
  · have hA : L.a ^ 2 + L.b ^ 2 ≠ 0 := L.denom_ne_zero
    have hq : (L.a ^ 2 + L.b ^ 2) * p.2 ^ 2 +
        (2 * L.b * (L.c + L.a * C.cx) - 2 * L.a ^ 2 * C.cy) * p.2 +
        ((L.c + L.a * C.cx) ^ 2 + L.a ^ 2 * (C.cy ^ 2 - C.r)) = 0 := by
      linear_combination L.a ^ 2 * hpC -
        (L.a * (p.1 - C.cx) - (L.a * C.cx + L.b * p.2 + L.c)) * hpL
    have hAm : L.a ^ 2 + L.b ^ 2 ∈ K := add_mem (pow_mem L.ha 2) (pow_mem L.hb 2)
    have hBm : 2 * L.b * (L.c + L.a * C.cx) - 2 * L.a ^ 2 * C.cy ∈ K :=
      sub_mem (mul_mem (mul_mem (ofNat_mem K 2) L.hb) (add_mem L.hc (mul_mem L.ha C.hcx)))
        (mul_mem (mul_mem (ofNat_mem K 2) (pow_mem L.ha 2)) C.hcy)
    have hCm : (L.c + L.a * C.cx) ^ 2 + L.a ^ 2 * (C.cy ^ 2 - C.r) ∈ K :=
      add_mem (pow_mem (add_mem L.hc (mul_mem L.ha C.hcx)) 2)
        (mul_mem (pow_mem L.ha 2) (sub_mem (pow_mem C.hcy 2) C.hr))
    have hy : p.2 ∈ K := hK _ _ _ p.2 hAm hBm hCm hA hq
    have hx : p.1 = -(L.b * p.2 + L.c) / L.a := by
      rw [eq_div_iff ha]
      linarith
    exact ⟨hx ▸ div_mem (neg_mem (add_mem (mul_mem L.hb hy) L.hc)) L.ha, hy⟩
  · have hA : L.a ^ 2 + L.b ^ 2 ≠ 0 := L.denom_ne_zero
    have hq : (L.a ^ 2 + L.b ^ 2) * p.1 ^ 2 +
        (2 * L.a * (L.c + L.b * C.cy) - 2 * L.b ^ 2 * C.cx) * p.1 +
        ((L.c + L.b * C.cy) ^ 2 + L.b ^ 2 * (C.cx ^ 2 - C.r)) = 0 := by
      linear_combination L.b ^ 2 * hpC -
        (L.b * (p.2 - C.cy) - (L.b * C.cy + L.a * p.1 + L.c)) * hpL
    have hAm : L.a ^ 2 + L.b ^ 2 ∈ K := add_mem (pow_mem L.ha 2) (pow_mem L.hb 2)
    have hBm : 2 * L.a * (L.c + L.b * C.cy) - 2 * L.b ^ 2 * C.cx ∈ K :=
      sub_mem (mul_mem (mul_mem (ofNat_mem K 2) L.ha) (add_mem L.hc (mul_mem L.hb C.hcy)))
        (mul_mem (mul_mem (ofNat_mem K 2) (pow_mem L.hb 2)) C.hcx)
    have hCm : (L.c + L.b * C.cy) ^ 2 + L.b ^ 2 * (C.cx ^ 2 - C.r) ∈ K :=
      add_mem (pow_mem (add_mem L.hc (mul_mem L.hb C.hcy)) 2)
        (mul_mem (pow_mem L.hb 2) (sub_mem (pow_mem C.hcx 2) C.hr))
    have hx : p.1 ∈ K := hK _ _ _ p.1 hAm hBm hCm hA hq
    have hy : p.2 = -(L.a * p.1 + L.c) / L.b := by
      rw [eq_div_iff hb]
      linarith
    exact ⟨hx, hy ▸ div_mem (neg_mem (add_mem (mul_mem L.ha hx) L.hc)) L.hb⟩

theorem inter_circles_inK {K : Subfield ℝ} (hK : IsQuadClosed K)
    {C₁ C₂ : KCircle K} {p : Pt}
    (hp₁ : p ∈ C₁.locus) (hp₂ : p ∈ C₂.locus)
    (hcent : (C₁.cx, C₁.cy) ≠ (C₂.cx, C₂.cy)) : InK K p := by
  let L : KLine K := {
    a := 2 * (C₂.cx - C₁.cx)
    b := 2 * (C₂.cy - C₁.cy)
    c := C₁.cx ^ 2 - C₂.cx ^ 2 + C₁.cy ^ 2 - C₂.cy ^ 2 + C₂.r - C₁.r
    ha := mul_mem (ofNat_mem K 2) (sub_mem C₂.hcx C₁.hcx)
    hb := mul_mem (ofNat_mem K 2) (sub_mem C₂.hcy C₁.hcy)
    hc := sub_mem (add_mem (sub_mem (add_mem (sub_mem (pow_mem C₁.hcx 2) (pow_mem C₂.hcx 2))
      (pow_mem C₁.hcy 2)) (pow_mem C₂.hcy 2)) C₂.hr) C₁.hr
    hne := by
      by_contra h
      push Not at h
      apply hcent
      ext <;> linarith
  }
  have hpL : p ∈ L.locus := by
    change (p.1 - C₁.cx) ^ 2 + (p.2 - C₁.cy) ^ 2 = C₁.r at hp₁
    change (p.1 - C₂.cx) ^ 2 + (p.2 - C₂.cy) ^ 2 = C₂.r at hp₂
    change L.a * p.1 + L.b * p.2 + L.c = 0
    dsimp [L]
    linarith
  exact inter_line_circle_inK hK hpL hp₁

theorem unique_circle_center {K : Subfield ℝ} (hK : IsQuadClosed K)
    {C₁ C₂ : KCircle K} {p : Pt} (hp : ¬ InK K p)
    (hp₁ : p ∈ C₁.locus) (hp₂ : p ∈ C₂.locus) :
    (C₁.cx, C₁.cy) = (C₂.cx, C₂.cy) := by
  by_contra hne
  exact hp (inter_circles_inK hK hp₁ hp₂ hne)

theorem unique_line_locus {K : Subfield ℝ} {L₁ L₂ : KLine K} {p : Pt}
    (hp : ¬ InK K p) (hp₁ : p ∈ L₁.locus) (hp₂ : p ∈ L₂.locus) :
    L₁.locus = L₂.locus := by
  by_contra hne
  exact hp (inter_lines_inK hp₁ hp₂ hne)

theorem not_mem_line_and_circle {K : Subfield ℝ} (hK : IsQuadClosed K)
    {L : KLine K} {C : KCircle K} {p : Pt} (hp : ¬ InK K p) :
    ¬ (p ∈ L.locus ∧ p ∈ C.locus) :=
  fun ⟨hpL, hpC⟩ ↦ hp (inter_line_circle_inK hK hpL hpC)

end Intersections

end Davies
