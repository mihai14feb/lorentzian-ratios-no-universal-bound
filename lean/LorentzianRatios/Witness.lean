import LorentzianRatios.Cut
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The Lorentzian matrix and the value of the weights on its logarithm

`P k i j = t i * t j - (k / N) * ∑ l, e i l * e j l`, where the centre has `t = 1`, `e = 0`, and a vertex `x` of the
cube has `t = √(1 + k)` and `e x l = ±1`.
-/

open Finset

namespace LorentzianRatios

variable {m N : ℕ}

/-- The sign of a bit. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

lemma sg_mul_self (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]

lemma abs_sg_mul (a b : Bool) : sg a * sg b ≤ 1 := by cases a <;> cases b <;> simp [sg]

/-- The scalar product of two vertices. -/
noncomputable def dot (x y : Cube N) : ℝ := ∑ l, sg (x l) * sg (y l)

lemma dot_self (x : Cube N) : dot x x = N := by simp [dot, sg_mul_self]

lemma dot_comm (x y : Cube N) : dot x y = dot y x := by simp only [dot, mul_comm]

lemma dot_le (x y : Cube N) : dot x y ≤ N := by
  calc dot x y ≤ ∑ _l : Fin N, (1 : ℝ) := sum_le_sum fun l _ ↦ abs_sg_mul _ _
    _ = N := by simp

lemma dot_cons (a b : Bool) (x y : Cube N) :
    dot (Fin.cons a x : Cube (N + 1)) (Fin.cons b y) = sg a * sg b + dot x y := by
  simp [dot, Fin.sum_univ_succ]

/-- The first moment of the scalar product under the noise. -/
lemma sum_w_dot (r : ℝ) : ∀ (N : ℕ) (x : Cube N), ∑ y, w r x y * dot x y = N * r := by
  intro N
  induction N with
  | zero => intro x; simp [dot]
  | succ N ih =>
    intro x
    obtain ⟨a, x', rfl⟩ : ∃ a x', x = (Fin.cons a x' : Cube (N + 1)) := ⟨x 0, Fin.tail x, (Fin.cons_self_tail x).symm⟩
    rw [sum_cube_succ]
    have h : ∀ y : Cube N, w r (Fin.cons a x' : Cube (N + 1)) (Fin.cons true y) *
          dot (Fin.cons a x' : Cube (N + 1)) (Fin.cons true y) +
        w r (Fin.cons a x' : Cube (N + 1)) (Fin.cons false y) *
          dot (Fin.cons a x' : Cube (N + 1)) (Fin.cons false y) = r * w r x' y + w r x' y * dot x' y := by
      intro y
      rw [w_cons, w_cons, dot_cons, dot_cons]
      cases a <;> simp [w₁, sg] <;> ring
    simp only [h, sum_add_distrib, ← mul_sum, sum_w, ih]
    push_cast; ring

/-- The second moment of the scalar product under the uniform measure. -/
lemma sum_dot_sq : ∀ (N : ℕ) (x : Cube N), ∑ y, dot x y ^ 2 = 2 ^ N * N := by
  intro N
  induction N with
  | zero => intro x; simp [dot]
  | succ N ih =>
    intro x
    obtain ⟨a, x', rfl⟩ : ∃ a x', x = (Fin.cons a x' : Cube (N + 1)) := ⟨x 0, Fin.tail x, (Fin.cons_self_tail x).symm⟩
    rw [sum_cube_succ]
    have h : ∀ y : Cube N, dot (Fin.cons a x' : Cube (N + 1)) (Fin.cons true y) ^ 2 +
        dot (Fin.cons a x' : Cube (N + 1)) (Fin.cons false y) ^ 2 = 2 + 2 * dot x' y ^ 2 := by
      intro y
      rw [dot_cons, dot_cons]
      cases a <;> simp [sg] <;> ring
    simp only [h, sum_add_distrib, ← mul_sum, ih, sum_const, card_univ, nsmul_eq_mul, card_cube]
    push_cast; ring

lemma w_zero (x y : Cube N) : w 0 x y = 1 / 2 ^ N := by
  have : ∀ a b, w₁ 0 a b = 1 / 2 := fun a b ↦ by simp [w₁]
  simp [w, this]

lemma sum_dot (x : Cube N) : ∑ y, dot x y = 0 := by
  have h := sum_w_dot 0 N x
  simp only [w_zero, ← mul_sum, mul_zero] at h
  have h2 : (1 : ℝ) / 2 ^ N ≠ 0 := by positivity
  exact (mul_eq_zero.1 h).resolve_left h2

/-- The "time" coordinate. -/
noncomputable def tc (k : ℝ) : Fin m ⊕ Cube N → ℝ
  | .inl _ => 1
  | .inr _ => Real.sqrt (1 + k)

/-- The "space" coordinates. -/
def sc : Fin m ⊕ Cube N → Fin N → ℝ
  | .inl _, _ => 0
  | .inr x, l => sg (x l)

/-- The matrix. -/
noncomputable def P (m N : ℕ) (k : ℝ) (i j : Fin m ⊕ Cube N) : ℝ :=
  tc k i * tc k j - k / N * ∑ l, sc i l * sc j l

lemma P_symm (k : ℝ) (i j : Fin m ⊕ Cube N) : P m N k i j = P m N k j i := by
  simp only [P, mul_comm]

lemma P_inl_inl (k : ℝ) (a b : Fin m) : P m N k (.inl a) (.inl b) = 1 := by simp [P, tc, sc]

lemma P_inl_inr (k : ℝ) (a : Fin m) (x : Cube N) : P m N k (.inl a) (.inr x) = Real.sqrt (1 + k) := by
  simp [P, tc, sc]

lemma P_inr_inl (k : ℝ) (a : Fin m) (x : Cube N) : P m N k (.inr x) (.inl a) = Real.sqrt (1 + k) := by
  simp [P, tc, sc]

lemma P_inr_inr {k : ℝ} (hk : 0 ≤ k) (x y : Cube N) :
    P m N k (.inr x) (.inr y) = 1 + k - k / N * dot x y := by
  simp [P, tc, sc, dot, Real.mul_self_sqrt (by linarith : 0 ≤ 1 + k)]

lemma one_le_P {k : ℝ} (hk : 0 ≤ k) (hN : 0 < N) (i j : Fin m ⊕ Cube N) : 1 ≤ P m N k i j := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : 1 ≤ Real.sqrt (1 + k) := Real.one_le_sqrt.2 (by linarith)
  rcases i with a | x <;> rcases j with b | y
  · rw [P_inl_inl]
  · rwa [P_inl_inr]
  · rwa [P_inr_inl]
  · rw [P_inr_inr hk]
    have : k / N * dot x y ≤ k / N * N := mul_le_mul_of_nonneg_left (dot_le x y) (by positivity)
    rw [div_mul_cancel₀ _ hN'.ne'] at this
    linarith

lemma P_self {k : ℝ} (hk : 0 ≤ k) (hN : 0 < N) (i : Fin m ⊕ Cube N) : P m N k i i = 1 := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  rcases i with a | x
  · rw [P_inl_inl]
  · rw [P_inr_inr hk, dot_self, div_mul_cancel₀ _ hN']; ring

/-- The quadratic form of `P` is nonpositive on a hyperplane. -/
lemma P_form_nonpos {k : ℝ} (hk : 0 ≤ k) (c : Fin m ⊕ Cube N → ℝ) (hc : ∑ i, c i * tc k i = 0) :
    ∑ i, ∑ j, c i * c j * P m N k i j ≤ 0 := by
  have h : ∑ i, ∑ j, c i * c j * P m N k i j =
      (∑ i, c i * tc k i) ^ 2 - k / N * ∑ l, (∑ i, c i * sc i l) ^ 2 := by
    have e1 : (∑ i, c i * tc k i) ^ 2 = ∑ i, ∑ j, c i * c j * (tc k i * tc k j) := by
      rw [sq, sum_mul_sum]
      exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
    have e2 : ∑ l, (∑ i, c i * sc i l) ^ 2 = ∑ i, ∑ j, c i * c j * ∑ l, sc i l * sc j l := by
      simp only [sq, sum_mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [mul_sum]
      exact sum_congr rfl fun l _ ↦ by ring
    rw [e1, e2, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ ↦ by rw [P]; ring
  rw [h, hc]
  have : 0 ≤ k / N * ∑ l, (∑ i, c i * sc i l) ^ 2 :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-! ### Logarithms -/

lemma log_lower {x A : ℝ} (hx : 1 ≤ x) (hA : 1 ≤ A) :
    Real.log A + (x - A) / A - (x - A) ^ 2 ≤ Real.log x := by
  have hx0 : 0 < x := by linarith
  have hA0 : 0 < A := by linarith
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hx0 hA0)
  rw [Real.log_div hx0.ne' hA0.ne', inv_div] at h
  have e : (x - A) / A - (x - A) ^ 2 ≤ 1 - A / x := by
    have e1 : 1 - A / x = (x - A) / A - (x - A) ^ 2 / (x * A) := by field_simp; ring
    have e2 : (x - A) ^ 2 / (x * A) ≤ (x - A) ^ 2 :=
      div_le_self (sq_nonneg _) (by nlinarith)
    linarith
  linarith

/-- The uniform mean of `log P` over pairs of vertices. -/
lemma mean_log_uniform {k : ℝ} (hk : 0 ≤ k) (hN : 0 < N) :
    Real.log (1 + k) - k ^ 2 / N ≤
      (∑ x : Cube N, ∑ y : Cube N, Real.log (P m N k (.inr x) (.inr y))) / (2 ^ N * 2 ^ N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : (0 : ℝ) < 2 ^ N := by positivity
  have hx : ∀ x : Cube N, 2 ^ N * (Real.log (1 + k) - k ^ 2 / N) ≤
      ∑ y : Cube N, Real.log (P m N k (.inr x) (.inr y)) := by
    intro x
    have hy : ∀ y : Cube N, Real.log (1 + k) - k / N / (1 + k) * dot x y - (k / N) ^ 2 * dot x y ^ 2 ≤
        Real.log (P m N k (.inr x) (.inr y)) := by
      intro y
      have h := log_lower (one_le_P (m := m) hk hN (.inr x) (.inr y)) (by linarith : 1 ≤ 1 + k)
      rw [P_inr_inr hk] at h ⊢
      refine le_trans (le_of_eq ?_) h
      ring
    refine le_trans (le_of_eq ?_) (sum_le_sum fun y _ ↦ hy y)
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_dot, sum_dot_sq, sum_const, card_univ,
      nsmul_eq_mul, card_cube]
    field_simp
    ring
  rw [le_div_iff₀ (by positivity)]
  calc (Real.log (1 + k) - k ^ 2 / N) * (2 ^ N * 2 ^ N)
      = ∑ _x : Cube N, 2 ^ N * (Real.log (1 + k) - k ^ 2 / N) := by
        rw [sum_const, card_univ, nsmul_eq_mul, card_cube]; ring
    _ ≤ _ := sum_le_sum fun x _ ↦ hx x

/-- The mean of `log P` over the correlated pairs, for `k (1 - r) = 1`. -/
lemma mean_log_noise {k r : ℝ} (hk : 0 ≤ k) (hN : 0 < N) (h0 : 0 ≤ r) (h1 : r ≤ 1) (hkr : k * (1 - r) = 1) :
    (∑ x : Cube N, ∑ y : Cube N, w r x y * Real.log (P m N k (.inr x) (.inr y))) / 2 ^ N ≤ Real.log 2 := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have h2 : (0 : ℝ) < 2 ^ N := by positivity
  have hx : ∀ x : Cube N, ∑ y : Cube N, w r x y * Real.log (P m N k (.inr x) (.inr y)) ≤ Real.log 2 := by
    intro x
    have hy : ∀ y : Cube N, w r x y * Real.log (P m N k (.inr x) (.inr y)) ≤
        (Real.log 2 - 1 + (1 + k) / 2) * w r x y - k / N / 2 * (w r x y * dot x y) := by
      intro y
      have hP := one_le_P (m := m) hk hN (.inr x) (.inr y)
      have h := Real.log_le_sub_one_of_pos (by linarith : 0 < P m N k (.inr x) (.inr y) / 2)
      rw [Real.log_div (by linarith) (by norm_num)] at h
      rw [P_inr_inr hk] at h ⊢
      have := mul_le_mul_of_nonneg_left h (w_nonneg h0 h1 x y)
      linarith
    refine (sum_le_sum fun y _ ↦ hy y).trans (le_of_eq ?_)
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_w, sum_w_dot]
    have : k / N / 2 * (N * r) = k * r / 2 := by field_simp
    rw [this]
    linarith
  rw [div_le_iff₀ h2]
  calc _ ≤ ∑ _x : Cube N, Real.log 2 := sum_le_sum fun x _ ↦ hx x
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, card_cube]; ring

/-- **The value of the weights on `log P`.** -/
theorem value_lower (hm : 0 < m) (hN : 0 < N) {c k r K : ℝ} (hc : 0 ≤ c) (hk : 0 ≤ k) (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (hkr : k * (1 - r) = 1) (hK : 0 ≤ K) :
    c * Real.log (1 + k) - Real.log 2 - (c + K / 2) * (k ^ 2 / N) ≤
      ∑ i, ∑ j, W m N c r K i j * Real.log (P m N k i j) := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ N ≠ 0 := by positivity
  have hu := mean_log_uniform (m := m) hk hN
  have hn := mean_log_noise (m := m) hk hN h0 h1 hkr
  have hs : Real.log (Real.sqrt (1 + k)) = Real.log (1 + k) / 2 := Real.log_sqrt (by linarith)
  set U := (∑ x : Cube N, ∑ y : Cube N, Real.log (P m N k (.inr x) (.inr y))) / (2 ^ N * 2 ^ N) with hU
  set V := (∑ x : Cube N, ∑ y : Cube N, w r x y * Real.log (P m N k (.inr x) (.inr y))) / 2 ^ N with hV
  have e : ∑ i, ∑ j, W m N c r K i j * Real.log (P m N k i j) =
      (c + K / 2) * U - V - K / 2 * Real.log (1 + k) := by
    simp only [Fintype.sum_sum_type, W, P_inl_inl, P_inl_inr, P_inr_inl, Real.log_one, mul_zero, hs, sum_const_zero,
      sub_mul, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, card_cube,
      Fintype.card_fin, div_mul_eq_mul_div, ← sum_div]
    rw [hU, hV]
    field_simp
    ring
  rw [e]
  have := mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ c + K / 2)
  linarith

end LorentzianRatios
