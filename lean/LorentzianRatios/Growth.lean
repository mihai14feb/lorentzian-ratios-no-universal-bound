import LorentzianRatios.Main

/-!
# Growth in terms of the rank

For every `θ < 1` and every large `r` there are a normalized reduced bounded ratio `α` and a Lorentzian matrix `p` of rank `r` with
`p^α ≥ (log r)^θ`.
-/

open Finset

namespace LorentzianRatios

open Papers.arxiv_2510_25030

lemma exists_step (g : ℕ → ℝ) (x : ℝ) (h0 : g 0 ≤ x) (h : ∃ j, x < g j) : ∃ j, g j ≤ x ∧ x < g (j + 1) := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, Nat.find h = j + 1 := Nat.exists_eq_succ_of_ne_zero fun h' ↦ by
    have := Nat.find_spec h
    rw [h'] at this
    linarith
  refine ⟨j, not_lt.1 (Nat.find_min h (by omega)), ?_⟩
  have := Nat.find_spec h
  rwa [hj] at this

/-- The real estimate behind the growth theorem. Here `X = log (1 + k)` and `Y = log log r`. -/
lemma growth_real {ε t X Y a V D : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 5) (ht0 : 0 ≤ t) (ht : t = 1 - 5 * ε) (hX : 0 ≤ X)
    (ha : 0 ≤ a) (hY : Y ≤ a + X) (hbig : 2 + 2 * a ≤ ε * X) (hV : (1 - ε) * X - 2 ≤ V) (hD0 : 0 < D)
    (hD : D ≤ 1 + 3 * ε) : 0 ≤ V ∧ t * Y ≤ V / D := by
  have h1 : t * (a + X) * D ≤ t * (a + X) * (1 + 3 * ε) :=
    mul_le_mul_of_nonneg_left hD (mul_nonneg ht0 (by linarith))
  have h2 : t * (1 + 3 * ε) ≤ 1 - 2 * ε := by rw [ht]; nlinarith
  have h3 : t * (1 + 3 * ε) * (a + X) ≤ (1 - 2 * ε) * (a + X) := mul_le_mul_of_nonneg_right h2 (by linarith)
  have h4 : (1 - 2 * ε) * a ≤ 1 * a := mul_le_mul_of_nonneg_right (by linarith) ha
  have h5 : t * Y * D ≤ t * (a + X) * D :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY ht0) hD0.le
  have h6 : 0 ≤ (1 - 2 * ε) * X := mul_nonneg (by linarith) hX
  refine ⟨by linarith, ?_⟩
  rw [le_div_iff₀ hD0]
  linarith

/-- **Growth in terms of the rank.** For every `θ < 1` and every large `r` some normalized reduced bounded ratio takes a value at
least `(log r) ^ θ` at a Lorentzian matrix of rank `r` with positive entries and unit diagonal. -/
theorem rank_growth {θ : ℝ} (hθ : θ < 1) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∃ (n : ℕ) (α : StrictUpperIndex n → ℝ), IsNormalizedReducedRatio α ∧
      ∃ p ∈ posLorentzianSet n, (∀ i, p i i = 1) ∧ p.rank = r ∧ Real.log r ^ θ ≤ reducedMonomial p α := by
  set t : ℝ := max θ 0 with ht
  have ht0 : 0 ≤ t := le_max_right _ _
  have ht1 : t < 1 := max_lt hθ one_pos
  set ε : ℝ := (1 - t) / 5 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hε1 : ε ≤ 1 / 5 := by rw [hε]; linarith
  have hε5 : 5 ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
  set L : ℝ := Real.log (1 / ε) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  set A : ℝ := 18 * L + 5 with hA
  have hA1 : 1 ≤ A := by linarith
  have ha0 : 0 ≤ Real.log A := Real.log_nonneg hA1
  set C : ℝ := (2 + 2 * Real.log A) / ε with hC
  have hC0 : 0 ≤ C := by positivity
  let g : ℕ → ℝ := fun j ↦ ((1 / ε) ^ (4 * 2 ^ j + 1)) ^ 2 * ((2 : ℝ) ^ j) ^ 2
  have hKε : ∀ j : ℕ, 1 / ε ≤ (1 / ε) ^ (4 * 2 ^ j + 1) := fun j ↦ by
    calc 1 / ε = (1 / ε) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  have hgj : ∀ j : ℕ, (2 : ℝ) ^ j ≤ g j := fun j ↦ by
    have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h2 : 1 ≤ ((1 / ε) ^ (4 * 2 ^ j + 1)) ^ 2 := one_le_pow₀ (by linarith [hKε j])
    calc (2 : ℝ) ^ j ≤ ((2 : ℝ) ^ j) ^ 2 := by nlinarith
      _ = 1 * ((2 : ℝ) ^ j) ^ 2 := (one_mul _).symm
      _ ≤ g j := mul_le_mul_of_nonneg_right h2 (by positivity)
  refine ⟨⌈Real.exp (A * Real.exp C)⌉₊ + ⌈g 0⌉₊ + 2, fun r hr ↦ ?_⟩
  obtain ⟨N, rfl⟩ : ∃ N, r = N + 1 := ⟨r - 1, by omega⟩
  have hN0 : 0 < N := by omega
  have hr1 : Real.exp (A * Real.exp C) ≤ ((N + 1 : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.exp (A * Real.exp C)⌉₊ ≤ N + 1))
  have hg0 : g 0 ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈g 0⌉₊ ≤ N))
  obtain ⟨j, hj1, hj2⟩ := exists_step g N hg0 (by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (N : ℝ) (by norm_num : (1 : ℝ) < 2)
    exact ⟨j, hj.trans_le (hgj j)⟩)
  set k : ℝ := (2 : ℝ) ^ j with hk
  have hk1 : 1 ≤ k := one_le_pow₀ (by norm_num)
  set K : ℝ := (1 / ε) ^ (4 * 2 ^ j + 1) with hK
  have hKε' : 1 / ε ≤ K := hKε j
  have hK5 : 5 ≤ K := hε5.trans hKε'
  have hNg : K ^ 2 * k ^ 2 ≤ N := hj1
  -- `log r ≤ A k`
  have hrpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hlogr : Real.log ((N + 1 : ℕ) : ℝ) ≤ A * k := by
    have h1 : ((N + 1 : ℕ) : ℝ) ≤ 2 * g (j + 1) := by
      have : 1 ≤ g (j + 1) := le_trans (one_le_pow₀ (by norm_num)) (hgj (j + 1))
      push_cast; linarith
    have hεp : 0 < 1 / ε := by positivity
    have h2 : Real.log (2 * g (j + 1)) =
        Real.log 2 + (2 * ((4 * 2 ^ (j + 1) + 1 : ℕ) * L) + 2 * Real.log ((2 : ℝ) ^ (j + 1))) := by
      simp only [g]
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_pow]
      push_cast; ring
    have h3 : (2 : ℝ) ^ (j + 1) = 2 * k := by rw [pow_succ, hk]; ring
    have h4 : ((4 * 2 ^ (j + 1) + 1 : ℕ) : ℝ) = 8 * k + 1 := by push_cast; rw [h3]; ring
    have h5 : Real.log (2 * k) ≤ 2 * k - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have h6 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have h7 : L * 1 ≤ L * k := mul_le_mul_of_nonneg_left hk1 hL0
    calc Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log (2 * g (j + 1)) := Real.log_le_log hrpos h1
      _ ≤ A * k := by
          rw [h2, h3, h4, hA]
          have h8 : 2 * ((8 * k + 1) * L) = 16 * (L * k) + 2 * L := by ring
          have h9 : (18 * L + 5) * k = 18 * (L * k) + 5 * k := by ring
          rw [h8, h9]
          linarith
  have hlogr1 : A * Real.exp C ≤ Real.log ((N + 1 : ℕ) : ℝ) := (Real.le_log_iff_exp_le hrpos).2 hr1
  have hCk : Real.exp C ≤ k := le_of_mul_le_mul_left (hlogr1.trans hlogr) (by linarith)
  have hX : C ≤ Real.log (1 + k) := (Real.le_log_iff_exp_le (by linarith)).2 (by linarith)
  have hlog1 : 1 ≤ Real.log ((N + 1 : ℕ) : ℝ) := by
    have h1 : 1 ≤ Real.exp C := Real.one_le_exp hC0
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ A * Real.exp C := mul_le_mul hA1 h1 zero_le_one (by linarith)
      _ ≤ _ := hlogr1
  have hY : Real.log (Real.log ((N + 1 : ℕ) : ℝ)) ≤ Real.log A + Real.log (1 + k) := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    exact Real.log_le_log (by linarith) (hlogr.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)))
  have hbig : 2 + 2 * Real.log A ≤ ε * Real.log (1 + k) := by
    rw [hC, div_le_iff₀ hε0] at hX; linarith
  -- the number of copies of the centre
  obtain ⟨m, hm⟩ := exists_nat_gt (K / ε)
  have hKpos : 0 < K := by linarith
  have hmR : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hm0 : 0 < m := by exact_mod_cast hmR
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  have hd1 : K / (2 * m) ≤ ε := by
    rw [div_lt_iff₀ hε0] at hm
    have hmε : 0 < (m : ℝ) * ε := mul_pos hmR hε0
    rw [div_le_iff₀ (by positivity)]; linarith
  have hcK : 1 - ε + K / 2 ≤ K := by linarith
  have hcK0 : 0 ≤ 1 - ε + K / 2 := by linarith
  have hKK : K ≤ K ^ 2 := by
    calc K = K * 1 := (mul_one K).symm
      _ ≤ K * K := mul_le_mul_of_nonneg_left (by linarith) hKpos.le
      _ = K ^ 2 := (sq K).symm
  have hKN : K / ε ≤ N := by
    calc K / ε = K * (1 / ε) := by ring
      _ ≤ K * K := mul_le_mul_of_nonneg_left hKε' hKpos.le
      _ = K ^ 2 * 1 := by ring
      _ ≤ K ^ 2 * k ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hk1) (by positivity)
      _ ≤ N := hNg
  have hd2 : (1 - ε + K / 2) / 2 ^ N ≤ ε := by
    have h1 : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hε0] at hKN
    calc 1 - ε + K / 2 ≤ K := hcK
      _ ≤ N * ε := hKN
      _ = ε * N := mul_comm _ _
      _ ≤ ε * 2 ^ N := mul_le_mul_of_nonneg_left h1 hε0.le
  have hquot : (1 - ε + K / 2) * (k ^ 2 / N) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hNR]
    calc (1 - ε + K / 2) * k ^ 2 ≤ K ^ 2 * k ^ 2 := mul_le_mul_of_nonneg_right (hcK.trans hKK) (by positivity)
      _ ≤ N := hNg
  have hd0 : 0 ≤ K / (2 * m) := by positivity
  have hd3 : 0 ≤ (1 - ε + K / 2) / 2 ^ N := div_nonneg hcK0 (by positivity)
  obtain ⟨hV0, hV⟩ := growth_real (V := (1 - ε) * Real.log (1 + k) - Real.log 2 - (1 - ε + K / 2) * (k ^ 2 / N))
    (D := 1 + ε + K / (2 * m) + (1 - ε + K / 2) / 2 ^ N) hε0 hε1 ht0 (by rw [hε]; ring)
    (Real.log_nonneg (by linarith)) ha0 hY hbig (by linarith [Real.log_two_lt_d9]) (by linarith) (by linarith)
  obtain ⟨α, hα, p, hp, hp1, hrk, hval⟩ := general_lower_bound j hm0 hN0 hε0 (by linarith) hK hV0
  refine ⟨_, α, hα, p, hp, hp1, hrk, ?_⟩
  have hpos : 0 < reducedMonomial p α := reducedMonomial_pos (posLorentzianSet_pos _ p hp) α
  calc Real.log ((N + 1 : ℕ) : ℝ) ^ θ ≤ Real.log ((N + 1 : ℕ) : ℝ) ^ t :=
        Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left _ _)
    _ = Real.exp (t * Real.log (Real.log ((N + 1 : ℕ) : ℝ))) := by
        rw [Real.rpow_def_of_pos (by linarith), mul_comm]
    _ ≤ Real.exp (Real.log (reducedMonomial p α)) := Real.exp_le_exp.2 (hV.trans hval)
    _ = _ := Real.exp_log hpos

end LorentzianRatios
