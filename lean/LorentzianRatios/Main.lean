import LorentzianRatios.Rank
import Papers.arxiv_2510_25030.HyperbolicCutCone
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Normalized bounded ratios of Lorentzian matrices have no universal bound

The definitions (`posLorentzianSet`, `reducedMonomial`, `IsNormalizedReducedRatio`, `optimalReducedConst`) and the theorem
`reducedBoundedRatios_posLorentzian_eq_dualCutCone` (Theorem B of Huang–Huh–Soskin–Wang) come from the formalization of
arXiv:2510.25030 by Google DeepMind, see `Papers/arxiv_2510_25030`.
-/

open Finset

namespace LorentzianRatios

open Papers.arxiv_2510_25030

/-! ### Sums over pairs `i < j` -/

lemma sum_strictUpper {n : ℕ} (g : Fin n → Fin n → ℝ) (hg : ∀ i j, g i j = g j i) :
    2 * ∑ e : StrictUpperIndex n, g e.1.1 e.1.2 = ∑ i, ∑ j, g i j - ∑ i, g i i := by
  have h1 : ∑ e : StrictUpperIndex n, g e.1.1 e.1.2 =
      ∑ q ∈ univ.filter (fun q : Fin n × Fin n ↦ q.1 < q.2), g q.1 q.2 :=
    (sum_subtype _ (fun q ↦ by simp) (fun q : Fin n × Fin n ↦ g q.1 q.2)).symm
  have h2 : ∑ q ∈ univ.filter (fun q : Fin n × Fin n ↦ q.2 < q.1), g q.1 q.2 =
      ∑ q ∈ univ.filter (fun q : Fin n × Fin n ↦ q.1 < q.2), g q.1 q.2 := by
    refine sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_ <;> simp +contextual [hg]
  have h3 : ∑ i, ∑ j, g i j = ∑ i, ∑ j, ((if i < j then g i j else 0) + (if j < i then g i j else 0) +
      (if i = j then g i j else 0)) := by
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.not_gt, h.ne]
    · simp [h]
    · simp [h, h.not_gt, h.ne']
  have h4 : ∀ (c : Fin n × Fin n → Prop) [DecidablePred c],
      ∑ i, ∑ j, (if c (i, j) then g i j else 0) = ∑ q ∈ univ.filter c, g q.1 q.2 := by
    intro c _
    rw [sum_filter, Fintype.sum_prod_type]
  rw [h3]
  simp only [sum_add_distrib]
  rw [h4 (fun q ↦ q.1 < q.2), h4 (fun q ↦ q.2 < q.1), h2, h1]
  simp
  ring

/-! ### Transfer to `Fin n` -/

section Transfer

variable {ι : Type*} [Fintype ι] {n : ℕ} (e : Fin n ≃ ι) (U : ι → ι → ℝ) (D : ℝ)

/-- The exponent vector with entries `2 U i j / D`. -/
noncomputable def ratio (q : StrictUpperIndex n) : ℝ := 2 * U (e q.1.1) (e q.1.2) / D

variable {U}

lemma sum_ratio_mul (hU : ∀ i j, U i j = U j i) (d : ι → ι → ℝ) (hd : ∀ i j, d i j = d j i) (hd0 : ∀ i, d i i = 0) :
    ∑ q, ratio e U D q * d (e q.1.1) (e q.1.2) = (∑ i, ∑ j, U i j * d i j) / D := by
  have h := sum_strictUpper (fun i j ↦ U (e i) (e j) * d (e i) (e j))
    (fun i j ↦ by rw [hU (e i), hd (e i)])
  simp only [hd0, mul_zero, sum_const_zero, sub_zero] at h
  have h' : ∑ i, ∑ j, U (e i) (e j) * d (e i) (e j) = ∑ i, ∑ j, U i j * d i j := by
    rw [← e.sum_comp (fun i ↦ ∑ j, U i j * d i j)]
    exact sum_congr rfl fun i _ ↦ e.sum_comp (fun j ↦ U (e i) j * d (e i) j)
  rw [← h', ← h, mul_sum, sum_div]
  exact sum_congr rfl fun q _ ↦ by rw [ratio]; ring

lemma sum_ratio (hU : ∀ i j, U i j = U j i) (hD : D ≠ 0) (hD' : ∑ i, ∑ j, U i j - ∑ i, U i i = -D) :
    ∑ q, ratio e U D q = -1 := by
  have h := sum_strictUpper (fun i j ↦ U (e i) (e j)) (fun i j ↦ hU _ _)
  have h1 : ∑ i, ∑ j, U (e i) (e j) = ∑ i, ∑ j, U i j := by
    rw [← e.sum_comp (fun i ↦ ∑ j, U i j)]
    exact sum_congr rfl fun i _ ↦ e.sum_comp (fun j ↦ U (e i) j)
  rw [h1, e.sum_comp (fun i ↦ U i i), hD'] at h
  have h2 : ∑ q, ratio e U D q = (2 * ∑ q : StrictUpperIndex n, U (e q.1.1) (e q.1.2)) / D := by
    rw [mul_sum, sum_div]; rfl
  rw [h2, h, neg_div, div_self hD]

lemma ratio_mem_dualCutCone (hU : ∀ i j, U i j = U j i) (hD : 0 < D)
    (hcut : ∀ s : ι → ℝ, (∀ i, s i = 0 ∨ s i = 1) → ∑ i, ∑ j, U i j * (s i - s j) ^ 2 ≤ 0) :
    ratio e U D ∈ dualCutCone n := by
  classical
  rw [mem_dualCutCone_iff]
  intro S
  let s : ι → ℝ := fun i ↦ if e.symm i ∈ S then 1 else 0
  have hs : ∀ i, s i = 0 ∨ s i = 1 := fun i ↦ by
    by_cases h : e.symm i ∈ S <;> simp [s, h]
  have h : ∀ q : StrictUpperIndex n, cutVec S q = (s (e q.1.1) - s (e q.1.2)) ^ 2 := fun q ↦ by
    by_cases h1 : q.1.1 ∈ S <;> by_cases h2 : q.1.2 ∈ S <;> simp [cutVec, s, h1, h2]
  simp only [h]
  rw [sum_ratio_mul e D hU (fun i j ↦ (s i - s j) ^ 2) (fun i j ↦ by ring) (fun i ↦ by ring)]
  exact div_nonpos_of_nonpos_of_nonneg (hcut s hs) hD.le

lemma log_reducedMonomial (hU : ∀ i j, U i j = U j i) (p : ι → ι → ℝ) (hp : ∀ i j, p i j = p j i)
    (hp1 : ∀ i, p i i = 1) (hp0 : ∀ i j, 0 < p i j) :
    Real.log (reducedMonomial (Matrix.of fun i j ↦ p (e i) (e j)) (ratio e U D)) =
      (∑ i, ∑ j, U i j * Real.log (p i j)) / D := by
  rw [← sum_ratio_mul e D hU (fun i j ↦ Real.log (p i j)) (fun i j ↦ by rw [hp]) (fun i ↦ by simp [hp1]),
    reducedMonomial_def]
  simp only [Matrix.of_apply]
  rw [Real.log_prod (fun q _ ↦ (Real.rpow_pos_of_pos (hp0 _ _) _).ne')]
  exact sum_congr rfl fun q _ ↦ Real.log_rpow (hp0 _ _) _

lemma mem_posLorentzian (p : ι → ι → ℝ) (hp : ∀ i j, p i j = p j i) (hp0 : ∀ i j, 0 < p i j) (t : ι → ℝ)
    (hform : ∀ c : ι → ℝ, ∑ i, c i * t i = 0 → ∑ i, ∑ j, c i * c j * p i j ≤ 0) :
    (Matrix.of fun i j ↦ p (e i) (e j)) ∈ posLorentzianSet n := by
  refine ⟨?_, fun i j ↦ hp0 _ _⟩
  have hsym : (Matrix.of fun i j ↦ p (e i) (e j)).IsSymm := by ext i j; exact hp _ _
  refine (isLorentzian_iff_exists_linearMap_nonpos hsym (fun i j ↦ (hp0 _ _).le)).2
    ⟨∑ i, t (e i) • LinearMap.proj i, fun x hx ↦ ?_⟩
  have hx' : ∑ i, x (e.symm i) * t i = 0 := by
    rw [← e.sum_comp]
    simpa [LinearMap.sum_apply, mul_comm] using hx
  have h := hform (fun i ↦ x (e.symm i)) hx'
  rw [← e.sum_comp] at h
  refine le_trans (le_of_eq ?_) h
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← e.sum_comp (fun j ↦ x (e.symm (e i)) * x (e.symm j) * p (e i) j)]
  exact sum_congr rfl fun j _ ↦ by simp; ring

lemma rank_transfer (p : ι → ι → ℝ) :
    (Matrix.of fun i j ↦ p (e i) (e j) : Matrix (Fin n) (Fin n) ℝ).rank = (Matrix.of p).rank :=
  Matrix.rank_submatrix (Matrix.of p) e e

end Transfer

/-! ### Normalization -/

variable {m N : ℕ}

/-- Minus the sum of the weights over pairs of different indices. -/
noncomputable def Dn (m N : ℕ) (c r K : ℝ) : ℝ := ∑ i, W m N c r K i i - ∑ i, ∑ j, W m N c r K i j

lemma Dn_bounds {c r K : ℝ} (hc : 0 ≤ c) (h0 : 0 ≤ r) (h1 : r ≤ 1) (hK : 2 ≤ K) (hm : 0 < m) :
    1 - c ≤ Dn m N c r K ∧ Dn m N c r K ≤ 2 - c + K / (2 * m) + (c + K / 2) / 2 ^ N := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : (0 : ℝ) < 2 ^ N := by positivity
  have hall : ∑ i, ∑ j, W m N c r K i j = c - 2 := by
    simp only [Fintype.sum_sum_type, W, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
      card_cube, Fintype.card_fin, ← sum_div, sum_w]
    field_simp
    ring
  have hdiag : ∑ i, W m N c r K i i =
      (K / 2 - 1) / m + (c + K / 2) / 2 ^ N - (∑ x : Cube N, w r x x) / 2 ^ N := by
    simp only [Fintype.sum_sum_type, W, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
      card_cube, Fintype.card_fin, ← sum_div]
    field_simp
    ring
  have hw0 : 0 ≤ (∑ x : Cube N, w r x x) / 2 ^ N :=
    div_nonneg (sum_nonneg fun x _ ↦ w_nonneg h0 h1 x x) h2.le
  have hw1 : (∑ x : Cube N, w r x x) / 2 ^ N ≤ 1 := by
    rw [div_le_one h2]
    calc ∑ x : Cube N, w r x x ≤ ∑ _x : Cube N, (1 : ℝ) := sum_le_sum fun x _ ↦ by
          rw [← sum_w r x]
          exact single_le_sum (f := fun y ↦ w r x y) (fun y _ ↦ w_nonneg h0 h1 x y) (mem_univ x)
      _ = 2 ^ N := by rw [sum_const, card_univ, nsmul_eq_mul, card_cube, mul_one]
  have ha0 : 0 ≤ (K / 2 - 1) / m := div_nonneg (by linarith) hm'.le
  have ha1 : (K / 2 - 1) / m ≤ K / (2 * m) := by
    rw [← div_div]; exact div_le_div_of_nonneg_right (by linarith) hm'.le
  have hb0 : 0 ≤ (c + K / 2) / 2 ^ N := div_nonneg (by linarith) h2.le
  rw [Dn, hall, hdiag]
  constructor <;> linarith

lemma exp_bound {k : ℕ} (hk : 0 < k) : 3 * ((1 - 1 / (k : ℝ)) ^ k) ^ 2 ≤ 1 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h : (1 - 1 / (k : ℝ)) ^ k ≤ Real.exp (-1) := Real.one_sub_div_pow_le_exp_neg hk1
  have h0 : 0 ≤ (1 - 1 / (k : ℝ)) ^ k :=
    pow_nonneg (sub_nonneg.2 (by rw [div_le_one (by linarith)]; exact hk1)) _
  have he : Real.exp (-1) < 1 / 2 := by
    have := Real.exp_neg_one_lt_d9
    linarith
  nlinarith

/-! ### The main results -/

/-- **General lower bound.** For `k = 2 ^ j`, `0 < ε ≤ 1/2`, `K = (1/ε) ^ (4k + 1)` and any `m, N ≥ 1` there are a normalized
reduced bounded ratio `α` on Lorentzian matrices of order `m + 2 ^ N` and a Lorentzian matrix `p` with positive entries, unit
diagonal and rank `N + 1` for which `log p^α` is at least the quotient below, provided that its numerator is nonnegative. -/
theorem general_lower_bound (j : ℕ) {m N : ℕ} (hm : 0 < m) (hN : 0 < N) {ε K : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hK : K = (1 / ε) ^ (4 * 2 ^ j + 1))
    (hpos : 0 ≤ (1 - ε) * Real.log (1 + (2 : ℝ) ^ j) - Real.log 2 - (1 - ε + K / 2) * (((2 : ℝ) ^ j) ^ 2 / N)) :
    ∃ α : StrictUpperIndex (m + 2 ^ N) → ℝ, IsNormalizedReducedRatio α ∧
      ∃ p ∈ posLorentzianSet (m + 2 ^ N), (∀ i, p i i = 1) ∧ p.rank = N + 1 ∧
        ((1 - ε) * Real.log (1 + (2 : ℝ) ^ j) - Real.log 2 - (1 - ε + K / 2) * (((2 : ℝ) ^ j) ^ 2 / N)) /
          (1 + ε + K / (2 * m) + (1 - ε + K / 2) / 2 ^ N) ≤ Real.log (reducedMonomial p α) := by
  have hkR : (((2 ^ j : ℕ)) : ℝ) = 2 ^ j := by push_cast; rfl
  set k : ℝ := (2 : ℝ) ^ j with hk
  have hk1 : 1 ≤ k := one_le_pow₀ (by norm_num)
  have hk0 : 0 ≤ k := by linarith
  have hε2 : 2 ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
  have hK2 : 2 ≤ K := by
    rw [hK]
    calc (2 : ℝ) ≤ 1 / ε := hε2
      _ = (1 / ε) ^ 1 := (pow_one _).symm
      _ ≤ (1 / ε) ^ (4 * 2 ^ j + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  set r : ℝ := 1 - 1 / k with hr
  have hr0 : 0 ≤ r := sub_nonneg.2 (by rw [div_le_one (by linarith)]; exact hk1)
  have hr1 : r ≤ 1 := by
    have : 0 ≤ 1 / k := by positivity
    linarith
  have hkr : k * (1 - r) = 1 := by rw [hr]; field_simp; ring
  have hexp : 3 * (r ^ (2 ^ j)) ^ 2 ≤ 1 := by
    have := exp_bound (k := 2 ^ j) (by positivity)
    rwa [hkR] at this
  -- the bijection between the two index sets
  have hcard : Fintype.card (Fin m ⊕ Cube N) = m + 2 ^ N := by simp
  let e : Fin (m + 2 ^ N) ≃ Fin m ⊕ Cube N := (Fintype.equivFinOfCardEq hcard).symm
  obtain ⟨hD0, hD1⟩ := Dn_bounds (m := m) (N := N) (c := 1 - ε) (by linarith) hr0 hr1 hK2 hm
  set D := Dn m N (1 - ε) r K with hD
  have hDpos : 0 < D := by linarith
  have hsymm := W_symm (m := m) (N := N) (1 - ε) r K
  have hP0 : ∀ i i' : Fin m ⊕ Cube N, 0 < P m N k i i' := fun i i' ↦
    lt_of_lt_of_le one_pos (one_le_P hk0 hN i i')
  refine ⟨ratio e (W m N (1 - ε) r K) D, ⟨?_, ?_⟩, Matrix.of fun i i' ↦ P m N k (e i) (e i'), ?_, ?_, ?_, ?_⟩
  · rw [reducedBoundedRatios_posLorentzian_eq_dualCutCone]
    refine ratio_mem_dualCutCone e D hsymm hDpos fun s hs ↦ ?_
    rw [hK]
    exact W_cut_nonpos hm hr0 hr1 hε0 (by linarith) j hexp s hs
  · exact sum_ratio e D hsymm hDpos.ne' (by rw [hD, Dn]; ring)
  · exact mem_posLorentzian e _ (P_symm _) hP0 (tc k) (P_form_nonpos hk0)
  · exact fun i ↦ P_self hk0 hN _
  · rw [rank_transfer e (P m N k)]
    exact rank_P hm hN (by linarith)
  · rw [log_reducedMonomial e D hsymm _ (P_symm _) (P_self hk0 hN) hP0]
    have hv := value_lower (m := m) (N := N) hm hN (c := 1 - ε) (by linarith) hk0 hr0 hr1 hkr (by linarith : 0 ≤ K)
    calc _ ≤ ((1 - ε) * Real.log (1 + k) - Real.log 2 - (1 - ε + K / 2) * (k ^ 2 / N)) / D :=
          div_le_div_of_nonneg_left hpos hDpos (by linarith)
      _ ≤ _ := div_le_div_of_nonneg_right hv hDpos.le

/-- **Explicit lower bound.** For `k = 2 ^ j` there are a normalized reduced bounded ratio `α` on Lorentzian matrices of order
`n = K + 2 ^ (K k²)`, `K = 2 ^ (4k + 1)`, and a Lorentzian matrix `p` with positive entries, unit diagonal and rank `K k² + 1`, such
that `log p^α ≥ (2/5) (log (1 + k) / 2 - log 2 - 1)`, provided that the right side is nonnegative. -/
theorem explicit_lower_bound (j : ℕ)
    (hpos : 0 ≤ Real.log (1 + (2 : ℝ) ^ j) / 2 - Real.log 2 - 1) :
    ∃ α : StrictUpperIndex (2 ^ (4 * 2 ^ j + 1) + 2 ^ (2 ^ (4 * 2 ^ j + 1) * (2 ^ j) ^ 2)) → ℝ,
      IsNormalizedReducedRatio α ∧
      ∃ p ∈ posLorentzianSet (2 ^ (4 * 2 ^ j + 1) + 2 ^ (2 ^ (4 * 2 ^ j + 1) * (2 ^ j) ^ 2)),
        (∀ i, p i i = 1) ∧ p.rank = 2 ^ (4 * 2 ^ j + 1) * (2 ^ j) ^ 2 + 1 ∧
        2 / 5 * (Real.log (1 + (2 : ℝ) ^ j) / 2 - Real.log 2 - 1) ≤ Real.log (reducedMonomial p α) := by
  set m : ℕ := 2 ^ (4 * 2 ^ j + 1) with hm
  set N : ℕ := m * (2 ^ j) ^ 2 with hN
  have hm2 : 2 ≤ m := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (4 * 2 ^ j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmN : m ≤ N := Nat.le_mul_of_pos_right _ (by positivity)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hK : (m : ℝ) = (1 / (1 / 2 : ℝ)) ^ (4 * 2 ^ j + 1) := by rw [hm, one_div_one_div]; push_cast; rfl
  have hNR : (N : ℝ) = m * ((2 : ℝ) ^ j) ^ 2 := by rw [hN]; push_cast; rfl
  have hNN : 1 + (m : ℝ) ≤ 2 ^ N := by
    have : N < 2 ^ N := Nat.lt_two_pow_self
    exact_mod_cast (by omega : 1 + m ≤ 2 ^ N)
  have hquot : (1 - 1 / 2 + (m : ℝ) / 2) * (((2 : ℝ) ^ j) ^ 2 / N) ≤ 1 := by
    have hk2 : (0 : ℝ) < ((2 : ℝ) ^ j) ^ 2 := by positivity
    rw [hNR, ← mul_div_assoc, div_le_one (by positivity)]
    nlinarith
  have hV : Real.log (1 + (2 : ℝ) ^ j) / 2 - Real.log 2 - 1 ≤ (1 - 1 / 2) * Real.log (1 + (2 : ℝ) ^ j) - Real.log 2 -
      (1 - 1 / 2 + (m : ℝ) / 2) * (((2 : ℝ) ^ j) ^ 2 / N) := by linarith
  obtain ⟨α, hα, p, hp, hp1, hrk, hval⟩ :=
    general_lower_bound j (m := m) (N := N) (by omega) (by omega) (ε := 1 / 2) (by norm_num) le_rfl hK (hpos.trans hV)
  refine ⟨α, hα, p, hp, hp1, hrk, le_trans ?_ hval⟩
  have h1 : (m : ℝ) / (2 * m) = 1 / 2 := by field_simp
  have h2 : (1 - 1 / 2 + (m : ℝ) / 2) / 2 ^ N ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have h3 : 0 ≤ (1 - 1 / 2 + (m : ℝ) / 2) / 2 ^ N := by positivity
  rw [h1, le_div_iff₀ (by linarith)]
  calc 2 / 5 * (Real.log (1 + (2 : ℝ) ^ j) / 2 - Real.log 2 - 1) * (1 + 1 / 2 + 1 / 2 + (1 - 1 / 2 + (m : ℝ) / 2) / 2 ^ N)
      ≤ 2 / 5 * (Real.log (1 + (2 : ℝ) ^ j) / 2 - Real.log 2 - 1) * (5 / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ = Real.log (1 + (2 : ℝ) ^ j) / 2 - Real.log 2 - 1 := by ring
    _ ≤ _ := hV

/-- **Values of normalized reduced bounded ratios are not uniformly bounded.** -/
theorem exists_value_gt (C : ℝ) :
    ∃ (n : ℕ) (α : StrictUpperIndex n → ℝ), IsNormalizedReducedRatio α ∧
      ∃ p ∈ posLorentzianSet n, (∀ i, p i i = 1) ∧ C < reducedMonomial p α := by
  -- choose `j` with `log (1 + 2^j)` large
  set A : ℝ := 2 * (Real.log 2 + 1 + 5 / 2 * |C|) with hA
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (Real.exp A) (by norm_num : (1 : ℝ) < 2)
  have h2 : (2 : ℝ) ^ j ≤ 2 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hlog : A ≤ Real.log (1 + (2 : ℝ) ^ (j + 1)) := by
    rw [Real.le_log_iff_exp_le (by positivity)]; linarith
  have hC := abs_nonneg C
  obtain ⟨α, hα, p, hp, hp1, -, hval⟩ := explicit_lower_bound (j + 1) (by linarith)
  refine ⟨_, α, hα, p, hp, hp1, ?_⟩
  have hpos : 0 < reducedMonomial p α := reducedMonomial_pos (posLorentzianSet_pos _ p hp) α
  have h3 : |C| ≤ Real.log (reducedMonomial p α) := by linarith
  have h4 : Real.log (reducedMonomial p α) < reducedMonomial p α := by
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  linarith [le_abs_self C]

/-- **There is no universal constant** bounding the optimal constants of all normalized reduced bounded ratios of Lorentzian
matrices. This answers the question in footnote 3 of arXiv:2510.25030v3 in the negative. -/
theorem no_universal_constant :
    ¬ ∃ C : ℝ, ∀ (n : ℕ) (α : StrictUpperIndex n → ℝ),
      IsNormalizedReducedRatio α → optimalReducedConst (posLorentzianSet n) α ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨n, α, hα, p, hp, hp1, hval⟩ := exists_value_gt C
  refine absurd (hC n α hα) (not_le.2 (lt_of_lt_of_le hval ?_))
  obtain ⟨c, hc, hb⟩ := hα.1
  exact le_csInf ⟨c, hc, hb⟩ fun c' hc' ↦ hc'.2 p hp hp1

end LorentzianRatios
