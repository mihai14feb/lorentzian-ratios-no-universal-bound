import LorentzianRatios.Noise

/-!
# The weights and the cut inequality

The index set is `Fin m ⊕ Cube N`: `m` copies of a centre, and the vertices of the cube. `W` is the symmetric
array of weights. `W_cut_nonpos` says that `W` is nonpositive on every cut.
-/

open Finset

namespace LorentzianRatios

variable {m N : ℕ}

/-- The weights, with parameters `r` (correlation) and `K`. -/
noncomputable def W (m N : ℕ) (r K : ℝ) : Fin m ⊕ Cube N → Fin m ⊕ Cube N → ℝ
  | .inl _, .inl _ => (K / 2 - 1) / (m : ℝ) ^ 2
  | .inl _, .inr _ => -(K / 2) / (m * 2 ^ N)
  | .inr _, .inl _ => -(K / 2) / (m * 2 ^ N)
  | .inr x, .inr y => (1 / 2 + K / 2) / (2 ^ N * 2 ^ N) - w r x y / 2 ^ N

lemma W_symm (r K : ℝ) (i j : Fin m ⊕ Cube N) : W m N r K i j = W m N r K j i := by
  rcases i with a | x <;> rcases j with b | y <;> first | rfl | simp only [W, w_comm r x y]

lemma card_cube : (Fintype.card (Cube N) : ℝ) = 2 ^ N := by simp

/-- `∑ (s x - t y)²` for `0/1`-valued functions. -/
lemma sum_sub_sq {X Y : Type*} [Fintype X] [Fintype Y] (s : X → ℝ) (t : Y → ℝ)
    (hs : ∀ x, s x = 0 ∨ s x = 1) (ht : ∀ y, t y = 0 ∨ t y = 1) :
    ∑ x, ∑ y, (s x - t y) ^ 2 =
      Fintype.card Y * ∑ x, s x + Fintype.card X * ∑ y, t y - 2 * (∑ x, s x) * ∑ y, t y := by
  have h : ∀ x y, (s x - t y) ^ 2 = s x + t y - 2 * (s x * t y) := fun x y ↦ by
    rcases hs x with h | h <;> rcases ht y with h' | h' <;> simp [h, h']
    norm_num
  simp only [h, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  rw [← sum_mul]
  ring

lemma sum_w_sub_sq (r : ℝ) {F : Cube N → ℝ} (hF : ∀ x, F x = 0 ∨ F x = 1) :
    ∑ x, ∑ y, w r x y * (F x - F y) ^ 2 = 2 * (∑ x, F x - B r F F) := by
  have h : ∀ x y, w r x y * (F x - F y) ^ 2 =
      w r x y * F x + w r x y * F y - 2 * (w r x y * (F x * F y)) := fun x y ↦ by
    rcases hF x with h | h <;> rcases hF y with h' | h' <;> simp [h, h']
    ring
  simp only [h, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [B_eq]
  have e1 : ∑ x, ∑ y, w r x y * F x = ∑ x, F x :=
    sum_congr rfl fun x _ ↦ by rw [← sum_mul, sum_w, one_mul]
  have e2 : ∑ x, ∑ y, w r x y * F y = ∑ x, F x := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ ↦ by rw [← sum_mul, sum_w', one_mul]
  rw [e1, e2]; ring

/-- The complement has the same noise energy. -/
lemma energy_compl (r : ℝ) (F : Cube N → ℝ) :
    ∑ x, (1 - F x) - B r (fun x ↦ 1 - F x) (fun x ↦ 1 - F x) = ∑ x, F x - B r F F := by
  have h : ∀ x y, w r x y * ((1 - F x) * (1 - F y)) =
      w r x y - w r x y * F x - w r x y * F y + w r x y * (F x * F y) := fun x y ↦ by ring
  rw [B_eq, B_eq]
  simp only [h, sum_sub_distrib, sum_add_distrib]
  have e0 : ∑ x : Cube N, ∑ y, w r x y = ∑ x : Cube N, (1 : ℝ) := sum_congr rfl fun x _ ↦ sum_w r x
  have e1 : ∑ x, ∑ y, w r x y * F x = ∑ x, F x :=
    sum_congr rfl fun x _ ↦ by rw [← sum_mul, sum_w, one_mul]
  have e2 : ∑ x, ∑ y, w r x y * F y = ∑ x, F x := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ ↦ by rw [← sum_mul, sum_w', one_mul]
  rw [e0, e1, e2]; ring

/-- The value of the weights on a cut, in terms of the means `M` and `v`. -/
lemma sum_W_cut (hm : 0 < m) (r K : ℝ) (s : Fin m ⊕ Cube N → ℝ) (hs : ∀ i, s i = 0 ∨ s i = 1) :
    ∑ i, ∑ j, W m N r K i j * (s i - s j) ^ 2 =
      let M := (∑ x, s (.inr x)) / 2 ^ N
      let v := (∑ a, s (.inl a)) / m
      let V := (∑ x, s (.inr x) - B r (fun x ↦ s (.inr x)) (fun x ↦ s (.inr x))) / 2 ^ N
      (M - M ^ 2) - 2 * V - 2 * (v - v ^ 2) - K * (M - v) ^ 2 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ N ≠ 0 := by positivity
  have h1 := sum_sub_sq (fun a ↦ s (.inl a)) (fun a ↦ s (.inl a)) (fun a ↦ hs _) (fun a ↦ hs _)
  have h3 := sum_sub_sq (fun a ↦ s (.inl a)) (fun x : Cube N ↦ s (.inr x)) (fun a ↦ hs _) (fun a ↦ hs _)
  have h3' := sum_sub_sq (fun x : Cube N ↦ s (.inr x)) (fun a ↦ s (.inl a)) (fun a ↦ hs _) (fun a ↦ hs _)
  have h4 := sum_sub_sq (fun x : Cube N ↦ s (.inr x)) (fun x : Cube N ↦ s (.inr x)) (fun a ↦ hs _)
    (fun a ↦ hs _)
  have h5 := sum_w_sub_sq (N := N) r (F := fun x ↦ s (.inr x)) (fun a ↦ hs _)
  rw [card_cube] at h3 h3' h4
  rw [Fintype.card_fin] at h1 h3 h3'
  simp only [Fintype.sum_sum_type, W, sub_mul, sum_sub_distrib, sum_add_distrib, ← mul_sum, div_mul_eq_mul_div,
    ← sum_div]
  rw [h1, h3, h3', h4, h5]
  field_simp
  ring

/-- The real inequality behind the cut inequality. -/
lemma real_ineq {M v V K δ : ℝ} (hM0 : 0 ≤ M) (hM1 : M ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hK : 0 < K)
    (hδ : K * δ = 2) (hV : 0 ≤ V) (h1 : M ≤ δ → M / 2 ≤ V) (h2 : 1 - M ≤ δ → (1 - M) / 2 ≤ V) :
    (M - M ^ 2) - 2 * V - 2 * (v - v ^ 2) - K * (M - v) ^ 2 ≤ 0 := by
  have hv : 0 ≤ v - v ^ 2 := by nlinarith
  have hq : 0 ≤ K * (M - v) ^ 2 := by positivity
  rcases le_or_gt M δ with h | h
  · have := h1 h; nlinarith [sq_nonneg M]
  rcases le_or_gt (1 - M) δ with h' | h'
  · have := h2 h'; nlinarith [sq_nonneg (1 - M)]
  -- middle range
  have hδ0 : 0 < δ := by
    by_contra hc; nlinarith [mul_nonneg hK.le (sub_nonneg.2 (not_lt.1 hc))]
  have hmid : δ / 2 ≤ M - M ^ 2 := by
    rcases le_total M (1 / 2) with hh | hh <;> nlinarith
  -- `|M - v| ≤ (K/2) (M-v)² + δ/4`
  have hKδ : 2 * |M - v| ≤ K * (M - v) ^ 2 + δ / 2 := by
    have hs : |M - v| ^ 2 = (M - v) ^ 2 := sq_abs _
    have : 0 ≤ K * (|M - v| - δ / 2) ^ 2 := by positivity
    have e : K * (|M - v| - δ / 2) ^ 2 = K * (M - v) ^ 2 - (K * δ) * |M - v| + (K * δ) * δ / 4 := by
      rw [← hs]; ring
    rw [e, hδ] at this
    linarith
  have hL : (M - M ^ 2) - (v - v ^ 2) ≤ |M - v| := by
    have : (M - M ^ 2) - (v - v ^ 2) = (M - v) * (1 - M - v) := by ring
    rw [this]
    calc (M - v) * (1 - M - v) ≤ |(M - v) * (1 - M - v)| := le_abs_self _
      _ = |M - v| * |1 - M - v| := abs_mul _ _
      _ ≤ |M - v| * 1 := by
          refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
      _ = _ := mul_one _
  linarith

/-- **The weights are nonpositive on every cut.** Here `k = 2^j`, `K = 2^(4k+1)` and `3 (r^k)² ≤ 1`. -/
theorem W_cut_nonpos (hm : 0 < m) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (j : ℕ)
    (hr : 3 * (r ^ (2 ^ j)) ^ 2 ≤ 1) (s : Fin m ⊕ Cube N → ℝ) (hs : ∀ i, s i = 0 ∨ s i = 1) :
    ∑ i, ∑ j', W m N r (2 ^ (4 * 2 ^ j + 1)) i j' * (s i - s j') ^ 2 ≤ 0 := by
  rw [sum_W_cut hm r _ s hs]
  have h2 : (0 : ℝ) < 2 ^ N := by positivity
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have s0 : ∀ i, 0 ≤ s i := fun i ↦ by rcases hs i with h | h <;> simp [h]
  have s1 : ∀ i, s i ≤ 1 := fun i ↦ by rcases hs i with h | h <;> simp [h]
  set F : Cube N → ℝ := fun x ↦ s (.inr x) with hF
  have hF01 : ∀ x, F x = 0 ∨ F x = 1 := fun x ↦ hs _
  have hG01 : ∀ x, 1 - F x = 0 ∨ 1 - F x = 1 := fun x ↦ by
    rcases hF01 x with h | h <;> simp [h]
  have hcompl : ∑ x, (1 - F x) = 2 ^ N - ∑ x, F x := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, card_cube, mul_one]
  have hEn := energy_compl r F
  have hpow : (0 : ℝ) < 2 ^ (4 * 2 ^ j) := by positivity
  refine real_ineq (δ := 1 / 2 ^ (4 * 2 ^ j)) ?_ ?_ ?_ ?_ (by positivity) ?_ ?_ ?_ ?_
  · exact div_nonneg (sum_nonneg fun x _ ↦ s0 _) h2.le
  · rw [div_le_one h2]
    calc ∑ x, F x ≤ ∑ x : Cube N, (1 : ℝ) := sum_le_sum fun x _ ↦ s1 _
      _ = 2 ^ N := by rw [sum_const, card_univ, nsmul_eq_mul, card_cube, mul_one]
  · exact div_nonneg (sum_nonneg fun x _ ↦ s0 _) hm'.le
  · rw [div_le_one hm']
    calc ∑ a, s (.inl a) ≤ ∑ a : Fin m, (1 : ℝ) := sum_le_sum fun x _ ↦ s1 _
      _ = m := by simp
  · rw [pow_succ]; field_simp
  · have h := sum_w_sub_sq r hF01
    have : 0 ≤ ∑ x, ∑ y, w r x y * (F x - F y) ^ 2 :=
      sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ mul_nonneg (w_nonneg h0 h1 x y) (sq_nonneg _)
    exact div_nonneg (by linarith) h2.le
  · intro h
    rw [div_le_div_iff₀ h2 hpow, one_mul] at h
    have := small_set h0 h1 j hr hF01 (by linarith)
    rw [div_div, mul_comm, ← div_div]
    exact div_le_div_of_nonneg_right (by linarith) h2.le
  · intro h
    have e : 1 - (∑ x, F x) / 2 ^ N = (∑ x, (1 - F x)) / 2 ^ N := by
      rw [hcompl, sub_div, div_self h2.ne']
    rw [e] at h ⊢
    rw [div_le_div_iff₀ h2 hpow, one_mul] at h
    have := small_set h0 h1 j hr hG01 (by linarith)
    rw [div_div, mul_comm, ← div_div, ← hEn]
    exact div_le_div_of_nonneg_right (by linarith) h2.le

end LorentzianRatios
