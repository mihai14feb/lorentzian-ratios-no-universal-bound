import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# The noise operator on the cube and a small-set estimate

`Cube N` is `Fin N → Bool`. `w r x y` is the probability that the noise with correlation `r` moves `x` to `y`.
All sums are not normalized: the uniform mean of `f` is `(∑ x, f x) / 2 ^ N`.
-/

open Finset

namespace LorentzianRatios

/-- The vertices of the `N`-dimensional cube. -/
abbrev Cube (N : ℕ) : Type := Fin N → Bool

/-- One coordinate of the noise kernel. -/
noncomputable def w₁ (r : ℝ) (a b : Bool) : ℝ := if a = b then (1 + r) / 2 else (1 - r) / 2

/-- The noise kernel with correlation `r`. -/
noncomputable def w {N : ℕ} (r : ℝ) (x y : Cube N) : ℝ := ∏ i, w₁ r (x i) (y i)

/-- The noise operator with correlation `r`. -/
noncomputable def T {N : ℕ} (r : ℝ) (f : Cube N → ℝ) (x : Cube N) : ℝ := ∑ y, w r x y * f y

lemma w₁_comm (r : ℝ) (a b : Bool) : w₁ r a b = w₁ r b a := by
  simp only [w₁, eq_comm]

lemma w_comm {N : ℕ} (r : ℝ) (x y : Cube N) : w r x y = w r y x := by
  simp only [w, w₁_comm r (x _)]

lemma w₁_nonneg {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (a b : Bool) : 0 ≤ w₁ r a b := by
  unfold w₁; split_ifs <;> linarith

lemma w_nonneg {N : ℕ} {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (x y : Cube N) : 0 ≤ w r x y :=
  prod_nonneg fun _ _ ↦ w₁_nonneg h0 h1 _ _

/-- A product of sums over `Bool` is a sum over the cube. -/
lemma prod_sum_bool {N : ℕ} (g : Fin N → Bool → ℝ) : ∏ i, ∑ b, g i b = ∑ z : Cube N, ∏ i, g i (z i) := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma sum_w {N : ℕ} (r : ℝ) (x : Cube N) : ∑ y, w r x y = 1 := by
  simp only [w]
  rw [← prod_sum_bool (fun i b ↦ w₁ r (x i) b)]
  refine prod_eq_one fun i _ ↦ ?_
  cases x i <;> simp [w₁] <;> ring

lemma sum_w' {N : ℕ} (r : ℝ) (y : Cube N) : ∑ x, w r x y = 1 := by
  simp only [w_comm r _ y, sum_w]

lemma w_mul_w {N : ℕ} (r s : ℝ) (x y : Cube N) : ∑ z, w r x z * w s z y = w (r * s) x y := by
  simp only [w, ← prod_mul_distrib]
  rw [← prod_sum_bool (fun i b ↦ w₁ r (x i) b * w₁ s b (y i))]
  refine prod_congr rfl fun i _ ↦ ?_
  cases x i <;> cases y i <;> simp [w₁] <;> ring

/-- The bilinear form `∑ f · T_r g`. -/
noncomputable def B {N : ℕ} (r : ℝ) (f g : Cube N → ℝ) : ℝ := ∑ x, f x * T r g x

lemma B_eq {N : ℕ} (r : ℝ) (f g : Cube N → ℝ) : B r f g = ∑ x, ∑ y, w r x y * (f x * g y) := by
  simp only [B, T, mul_sum]
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by ring

/-- `‖T_r f‖² = ⟨f, T_{r²} f⟩`. -/
lemma sum_T_sq {N : ℕ} (r : ℝ) (f : Cube N → ℝ) : ∑ z, T r f z ^ 2 = B (r * r) f f := by
  rw [B_eq]
  calc ∑ z, T r f z ^ 2 = ∑ z, ∑ x, ∑ y, w r x z * w r z y * (f x * f y) := by
        refine sum_congr rfl fun z _ ↦ ?_
        rw [sq, T, sum_mul_sum]
        refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
        rw [w_comm r z x]; ring
    _ = ∑ x, ∑ y, ∑ z, w r x z * w r z y * (f x * f y) := by
        rw [sum_comm]
        exact sum_congr rfl fun x _ ↦ sum_comm
    _ = _ := by
        refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
        rw [← sum_mul, w_mul_w]

/-! ### The `2 → 4` inequality of Bonami -/

lemma w_cons {N : ℕ} (r : ℝ) (a b : Bool) (x y : Cube N) :
    w r (Fin.cons a x : Cube (N + 1)) (Fin.cons b y) = w₁ r a b * w r x y := by
  simp [w, Fin.prod_univ_succ]

lemma sum_cube_succ {N : ℕ} (f : Cube (N + 1) → ℝ) :
    ∑ x, f x = ∑ x : Cube N, (f (Fin.cons true x) + f (Fin.cons false x)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (N + 1) ↦ Bool)).sum_comp, Fintype.sum_prod_type_right]
  exact sum_congr rfl fun x _ ↦ by simp [Fin.consEquiv]

lemma T_cons {N : ℕ} (r : ℝ) (f : Cube (N + 1) → ℝ) (a : Bool) (x : Cube N) :
    T r f (Fin.cons a x) = T r (fun y ↦ (f (Fin.cons true y) + f (Fin.cons false y)) / 2) x +
      (if a then r else -r) * T r (fun y ↦ (f (Fin.cons true y) - f (Fin.cons false y)) / 2) x := by
  simp only [T, sum_cube_succ, w_cons, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun y _ ↦ ?_
  cases a <;> simp [w₁] <;> ring

/-- Bonami's inequality `‖T_r f‖₄ ≤ ‖f‖₂` for `3 r² ≤ 1`, with sums instead of means. -/
theorem bonami {r : ℝ} (hr : 3 * r ^ 2 ≤ 1) :
    ∀ (N : ℕ) (f : Cube N → ℝ), (2 : ℝ) ^ N * ∑ x, T r f x ^ 4 ≤ (∑ x, f x ^ 2) ^ 2 := by
  intro N
  induction N with
  | zero =>
    intro f
    simp [T, w]
    exact le_of_eq (by ring)
  | succ N ih =>
    intro f
    set g : Cube N → ℝ := fun y ↦ (f (Fin.cons true y) + f (Fin.cons false y)) / 2 with hg
    set h : Cube N → ℝ := fun y ↦ (f (Fin.cons true y) - f (Fin.cons false y)) / 2 with hh
    have hG := ih g
    have hH := ih h
    set G := ∑ x, g x ^ 2 with hGdef
    set H := ∑ x, h x ^ 2 with hHdef
    have hG0 : 0 ≤ G := sum_nonneg fun _ _ ↦ sq_nonneg _
    have hH0 : 0 ≤ H := sum_nonneg fun _ _ ↦ sq_nonneg _
    have hf : ∑ x, f x ^ 2 = 2 * (G + H) := by
      rw [sum_cube_succ, hGdef, hHdef, ← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun x _ ↦ by simp only [hg, hh]; ring
    set C := ∑ x, T r g x ^ 2 * T r h x ^ 2 with hC
    have hC0 : 0 ≤ C := sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hT : ∑ x, T r f x ^ 4 =
        2 * ∑ x, T r g x ^ 4 + 12 * r ^ 2 * C + 2 * r ^ 4 * ∑ x, T r h x ^ 4 := by
      rw [sum_cube_succ, hC, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [T_cons, T_cons]
      simp only [← hg, ← hh, ite_true, Bool.false_eq_true, ite_false]
      ring
    have hCS : C ^ 2 ≤ (∑ x, T r g x ^ 4) * ∑ x, T r h x ^ 4 := by
      have := sum_mul_sq_le_sq_mul_sq univ (fun x ↦ T r g x ^ 2) (fun x ↦ T r h x ^ 2)
      simpa only [← pow_mul] using this
    have h2 : (0 : ℝ) < 2 ^ N := by positivity
    have hC1 : 2 ^ N * C ≤ G * H := by
      refine abs_le_of_sq_le_sq' ?_ (mul_nonneg hG0 hH0) |>.2
      calc (2 ^ N * C) ^ 2 = (2 ^ N) ^ 2 * C ^ 2 := by ring
        _ ≤ (2 ^ N) ^ 2 * ((∑ x, T r g x ^ 4) * ∑ x, T r h x ^ 4) :=
            mul_le_mul_of_nonneg_left hCS (by positivity)
        _ = (2 ^ N * ∑ x, T r g x ^ 4) * (2 ^ N * ∑ x, T r h x ^ 4) := by ring
        _ ≤ G ^ 2 * H ^ 2 := mul_le_mul hG hH
            (mul_nonneg h2.le (sum_nonneg fun _ _ ↦ by positivity)) (sq_nonneg _)
        _ = (G * H) ^ 2 := by ring
    have hr4 : r ^ 4 ≤ 1 := by nlinarith [sq_nonneg r, sq_nonneg (r ^ 2)]
    rw [hf, hT]
    have e1 : 12 * r ^ 2 * (2 ^ N * C) ≤ 4 * (G * H) := by
      have : 12 * r ^ 2 ≤ 4 := by linarith
      calc 12 * r ^ 2 * (2 ^ N * C) ≤ 4 * (2 ^ N * C) :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ ≤ 4 * (G * H) := by linarith
    have e2 : r ^ 4 * (2 ^ N * ∑ x, T r h x ^ 4) ≤ H ^ 2 := by
      calc r ^ 4 * (2 ^ N * ∑ x, T r h x ^ 4) ≤ 1 * (2 ^ N * ∑ x, T r h x ^ 4) :=
            mul_le_mul_of_nonneg_right hr4 (mul_nonneg h2.le (sum_nonneg fun _ _ ↦ by positivity))
        _ ≤ H ^ 2 := by linarith
    calc (2 : ℝ) ^ (N + 1) * (2 * ∑ x, T r g x ^ 4 + 12 * r ^ 2 * C + 2 * r ^ 4 * ∑ x, T r h x ^ 4)
        = 4 * (2 ^ N * ∑ x, T r g x ^ 4) + 2 * (12 * r ^ 2 * (2 ^ N * C)) +
          4 * (r ^ 4 * (2 ^ N * ∑ x, T r h x ^ 4)) := by ring
      _ ≤ 4 * G ^ 2 + 2 * (4 * (G * H)) + 4 * H ^ 2 := by linarith
      _ = (2 * (G + H)) ^ 2 := by ring

/-! ### Small sets -/

variable {N : ℕ} {F : Cube N → ℝ}

lemma T_nonneg {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (hF : ∀ x, 0 ≤ F x) (x : Cube N) : 0 ≤ T r F x :=
  sum_nonneg fun y _ ↦ mul_nonneg (w_nonneg h0 h1 x y) (hF y)

lemma B_nonneg {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (hF : ∀ x, 0 ≤ F x) : 0 ≤ B r F F :=
  sum_nonneg fun x _ ↦ mul_nonneg (hF x) (T_nonneg h0 h1 hF x)

/-- `⟨F, T_r F⟩² ≤ |F| ⟨F, T_{r²} F⟩` for the indicator `F` of a set. -/
lemma B_sq_le (r : ℝ) (hF : ∀ x, F x = 0 ∨ F x = 1) :
    B r F F ^ 2 ≤ (∑ x, F x) * B (r * r) F F := by
  have h := sum_mul_sq_le_sq_mul_sq univ F (T r F)
  have e : ∑ x, F x ^ 2 = ∑ x, F x :=
    sum_congr rfl fun x _ ↦ by rcases hF x with h | h <;> simp [h]
  rw [e, sum_T_sq] at h
  exact h

/-- The iterated form `⟨F, T_r F⟩^{2^j} ≤ |F|^{2^j - 1} ⟨F, T_{r^{2^j}} F⟩`. -/
lemma B_pow_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (hF : ∀ x, F x = 0 ∨ F x = 1) (j : ℕ) :
    (∑ x, F x) * B r F F ^ (2 ^ j) ≤ (∑ x, F x) ^ (2 ^ j) * B (r ^ (2 ^ j)) F F := by
  have hF0 : ∀ x, 0 ≤ F x := fun x ↦ by rcases hF x with h | h <;> simp [h]
  have ha : 0 ≤ ∑ x, F x := sum_nonneg fun x _ ↦ hF0 x
  induction j generalizing r with
  | zero => simp
  | succ j ih =>
    have hB := B_sq_le r hF
    have hrr : r * r ≤ 1 := by nlinarith
    calc (∑ x, F x) * B r F F ^ (2 ^ (j + 1)) = (∑ x, F x) * (B r F F ^ 2) ^ (2 ^ j) := by
          rw [← pow_mul, pow_succ']
      _ ≤ (∑ x, F x) * ((∑ x, F x) * B (r * r) F F) ^ (2 ^ j) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hB _) ha
      _ = (∑ x, F x) ^ (2 ^ j) * ((∑ x, F x) * B (r * r) F F ^ (2 ^ j)) := by rw [mul_pow]; ring
      _ ≤ (∑ x, F x) ^ (2 ^ j) * ((∑ x, F x) ^ (2 ^ j) * B ((r * r) ^ (2 ^ j)) F F) :=
          mul_le_mul_of_nonneg_left (ih (mul_nonneg h0 h0) hrr) (pow_nonneg ha _)
      _ = _ := by
          rw [← mul_assoc, ← pow_add, ← two_mul, ← pow_succ', ← sq, ← pow_mul, ← pow_succ']

/-- For `3 r² ≤ 1`: `2^N ⟨F, T_r F⟩⁴ ≤ |F|⁵`. -/
lemma B_four_le {r : ℝ} (hr : 3 * r ^ 2 ≤ 1) (hF : ∀ x, F x = 0 ∨ F x = 1) :
    (2 : ℝ) ^ N * B r F F ^ 4 ≤ (∑ x, F x) ^ 5 := by
  have hF0 : ∀ x, 0 ≤ F x := fun x ↦ by rcases hF x with h | h <;> simp [h]
  have ha : 0 ≤ ∑ x, F x := sum_nonneg fun x _ ↦ hF0 x
  have e : ∑ x, F x ^ 2 = ∑ x, F x :=
    sum_congr rfl fun x _ ↦ by rcases hF x with h | h <;> simp [h]
  have s1 : B r F F ^ 2 ≤ (∑ x, F x) * ∑ x, F x * T r F x ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq univ F (fun x ↦ F x * T r F x)
    rw [e] at h
    have e1 : ∑ x, F x * (F x * T r F x) = B r F F :=
      sum_congr rfl fun x _ ↦ by rcases hF x with h | h <;> simp [h]
    have e2 : ∑ x, (F x * T r F x) ^ 2 = ∑ x, F x * T r F x ^ 2 :=
      sum_congr rfl fun x _ ↦ by rcases hF x with h | h <;> simp [h]
    rwa [e1, e2] at h
  have s2 : (∑ x, F x * T r F x ^ 2) ^ 2 ≤ (∑ x, F x) * ∑ x, T r F x ^ 4 := by
    have h := sum_mul_sq_le_sq_mul_sq univ F (fun x ↦ T r F x ^ 2)
    rw [e] at h
    simpa only [← pow_mul] using h
  have s3 := bonami hr N F
  rw [e] at s3
  calc (2 : ℝ) ^ N * B r F F ^ 4 = 2 ^ N * (B r F F ^ 2) ^ 2 := by ring
    _ ≤ 2 ^ N * ((∑ x, F x) * ∑ x, F x * T r F x ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) s1 2) (by positivity)
    _ = 2 ^ N * (∑ x, F x) ^ 2 * (∑ x, F x * T r F x ^ 2) ^ 2 := by ring
    _ ≤ 2 ^ N * (∑ x, F x) ^ 2 * ((∑ x, F x) * ∑ x, T r F x ^ 4) :=
        mul_le_mul_of_nonneg_left s2 (by positivity)
    _ = (∑ x, F x) ^ 3 * (2 ^ N * ∑ x, T r F x ^ 4) := by ring
    _ ≤ (∑ x, F x) ^ 3 * (∑ x, F x) ^ 2 := mul_le_mul_of_nonneg_left s3 (pow_nonneg ha _)
    _ = _ := by ring

/-- **Small sets.** If `k = 2^j`, `0 ≤ r ≤ 1`, `3 (r^k)² ≤ 1` and the indicator `F` has mean at most `2^{-4k}`, then
`⟨F, T_r F⟩ ≤ |F| / 2`. -/
theorem small_set {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (j : ℕ) (hr : 3 * (r ^ (2 ^ j)) ^ 2 ≤ 1)
    (hF : ∀ x, F x = 0 ∨ F x = 1) (hM : 2 ^ (4 * 2 ^ j) * ∑ x, F x ≤ 2 ^ N) :
    B r F F ≤ (∑ x, F x) / 2 := by
  have hF0 : ∀ x, 0 ≤ F x := fun x ↦ by rcases hF x with h | h <;> simp [h]
  have ha : 0 ≤ ∑ x, F x := sum_nonneg fun x _ ↦ hF0 x
  set a := ∑ x, F x with hadef
  have hB0 : 0 ≤ B r F F := B_nonneg h0 h1 hF0
  rcases ha.eq_or_lt with h | hapos
  · have := B_sq_le r hF
    rw [← hadef, ← h, zero_mul] at this
    have : B r F F = 0 := by nlinarith
    rw [this, ← h]; simp
  set k := 2 ^ j with hk
  have hkpos : 0 < k := by positivity
  have p1 : a * B r F F ^ k ≤ a ^ k * B (r ^ k) F F := B_pow_le h0 h1 hF j
  have p2 : (2 : ℝ) ^ N * B (r ^ k) F F ^ 4 ≤ a ^ 5 := B_four_le hr hF
  have hN : (0 : ℝ) < 2 ^ N := by positivity
  -- `2^N B^{4k} ≤ a^{4k+1}`
  have p3 : (2 : ℝ) ^ N * B r F F ^ (4 * k) ≤ a ^ (4 * k) * a := by
    have q : (a * B r F F ^ k) ^ 4 ≤ (a ^ k * B (r ^ k) F F) ^ 4 :=
      pow_le_pow_left₀ (mul_nonneg ha (pow_nonneg hB0 _)) p1 4
    have : a ^ 4 * ((2 : ℝ) ^ N * B r F F ^ (4 * k)) ≤ a ^ 4 * (a ^ (4 * k) * a) := by
      calc a ^ 4 * ((2 : ℝ) ^ N * B r F F ^ (4 * k)) = 2 ^ N * (a * B r F F ^ k) ^ 4 := by
            rw [mul_pow, ← pow_mul, mul_comm k 4]; ring
        _ ≤ 2 ^ N * (a ^ k * B (r ^ k) F F) ^ 4 := mul_le_mul_of_nonneg_left q hN.le
        _ = a ^ (4 * k) * (2 ^ N * B (r ^ k) F F ^ 4) := by
            rw [mul_pow, ← pow_mul, mul_comm k 4]; ring
        _ ≤ a ^ (4 * k) * a ^ 5 := mul_le_mul_of_nonneg_left p2 (pow_nonneg ha _)
        _ = _ := by ring
    exact le_of_mul_le_mul_left this (by positivity)
  -- compare with `(a/2)^{4k}`
  refine le_of_pow_le_pow_left₀ (n := 4 * k) (by positivity) (by positivity) ?_
  have p4 : (2 : ℝ) ^ N * B r F F ^ (4 * k) ≤ 2 ^ N * (a / 2) ^ (4 * k) := by
    refine p3.trans ?_
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc a ^ (4 * k) * a * 2 ^ (4 * k) = a ^ (4 * k) * (2 ^ (4 * k) * a) := by ring
      _ ≤ a ^ (4 * k) * 2 ^ N := mul_le_mul_of_nonneg_left hM (pow_nonneg ha _)
      _ = _ := by ring
  exact le_of_mul_le_mul_left p4 hN

end LorentzianRatios
