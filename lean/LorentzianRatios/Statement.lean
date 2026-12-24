import LorentzianRatios.Growth

/-!
# The results stated with Mathlib notions only

`exists_unbounded` and `exists_rank_growth` repeat the main theorems without the definitions of the DeepMind formalization, so that
they can be read on their own. `not_atMostTwo` is the special case of the constant `2` (Conjecture 1.10 of the paper), which was
already known to be false by the counterexamples cited in footnote 3 of arXiv:2510.25030v3.
-/

open Finset

namespace LorentzianRatios

/-- A normalized reduced bounded ratio written with Mathlib notions. -/
lemma plain_ratio {n : ℕ} {α : Papers.arxiv_2510_25030.StrictUpperIndex n → ℝ}
    (hα : Papers.arxiv_2510_25030.IsNormalizedReducedRatio α) :
    ∃ β : Fin n → Fin n → ℝ,
      ∑ q ∈ univ.filter (fun q : Fin n × Fin n ↦ q.1 < q.2), β q.1 q.2 = -1 ∧
      (∃ c : ℝ, ∀ (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian),
        (∀ i j, 0 < M i j) → (∀ i, M i i = 1) → (univ.filter fun i ↦ 0 < hM.eigenvalues i).card ≤ 1 →
          ∏ q ∈ univ.filter (fun q : Fin n × Fin n ↦ q.1 < q.2), M q.1 q.2 ^ β q.1 q.2 ≤ c) ∧
      ∀ M : Matrix (Fin n) (Fin n) ℝ,
        ∏ q ∈ univ.filter (fun q : Fin n × Fin n ↦ q.1 < q.2), M q.1 q.2 ^ β q.1 q.2 =
          Papers.arxiv_2510_25030.reducedMonomial M α := by
  obtain ⟨⟨c, -, hb⟩, hsum⟩ := hα
  let β : Fin n → Fin n → ℝ := fun i j ↦ if h : i < j then α ⟨(i, j), h⟩ else 0
  have hβ : ∀ q : Papers.arxiv_2510_25030.StrictUpperIndex n, β q.1.1 q.1.2 = α q := fun q ↦ dite_eq_left q.2
  have hprod : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      ∏ q ∈ univ.filter (fun q : Fin n × Fin n ↦ q.1 < q.2), M q.1 q.2 ^ β q.1 q.2 =
        Papers.arxiv_2510_25030.reducedMonomial M α := by
    intro M
    rw [Papers.arxiv_2510_25030.reducedMonomial_def, prod_subtype (p := fun q : Fin n × Fin n ↦ q.1 < q.2) _
      (fun q ↦ by simp) (fun q : Fin n × Fin n ↦ M q.1 q.2 ^ β q.1 q.2)]
    exact prod_congr rfl fun q _ ↦ by rw [hβ]
  refine ⟨β, ?_, ⟨c, fun M hM h0 h1 hcard ↦ ?_⟩, hprod⟩
  · rw [sum_subtype (p := fun q : Fin n × Fin n ↦ q.1 < q.2) _ (fun q ↦ by simp)
      (fun q : Fin n × Fin n ↦ β q.1 q.2), ← hsum]
    exact sum_congr rfl fun q _ ↦ hβ q
  · rw [hprod]
    exact hb M ⟨⟨hM, fun i j ↦ (h0 i j).le, hcard⟩, h0⟩ h1

/-- For every `C` there are `n` and real exponents `α i j` (`i < j`) with sum `-1` such that the monomial `∏_{i<j} M i j ^ α i j` is
bounded on the symmetric `n × n` matrices with positive entries, unit diagonal and at most one positive eigenvalue, but takes a
value greater than `C` at one of them. -/
theorem exists_unbounded (C : ℝ) :
    ∃ (n : ℕ) (α : Fin n → Fin n → ℝ),
      ∑ q ∈ univ.filter (fun q : Fin n × Fin n ↦ q.1 < q.2), α q.1 q.2 = -1 ∧
      (∃ c : ℝ, ∀ (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian),
        (∀ i j, 0 < M i j) → (∀ i, M i i = 1) → (univ.filter fun i ↦ 0 < hM.eigenvalues i).card ≤ 1 →
          ∏ q ∈ univ.filter (fun q : Fin n × Fin n ↦ q.1 < q.2), M q.1 q.2 ^ α q.1 q.2 ≤ c) ∧
      ∃ (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian),
        (∀ i j, 0 < M i j) ∧ (∀ i, M i i = 1) ∧ (univ.filter fun i ↦ 0 < hM.eigenvalues i).card ≤ 1 ∧
          C < ∏ q ∈ univ.filter (fun q : Fin n × Fin n ↦ q.1 < q.2), M q.1 q.2 ^ α q.1 q.2 := by
  obtain ⟨n, α, hα, p, hp, hp1, hval⟩ := exists_value_gt C
  obtain ⟨β, hsum, hb, hprod⟩ := plain_ratio hα
  exact ⟨n, β, hsum, hb, p, hp.1.choose, hp.2, hp1, hp.1.choose_spec.2, by rw [hprod]; exact hval⟩

/-- For every `θ < 1` and every large `r` there are `n` and real exponents `α i j` (`i < j`) with sum `-1` such that the monomial
`∏_{i<j} M i j ^ α i j` is bounded on the symmetric `n × n` matrices with positive entries, unit diagonal and at most one positive
eigenvalue, and is at least `(log r) ^ θ` at one of them, whose rank is `r`. -/
theorem exists_rank_growth {θ : ℝ} (hθ : θ < 1) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∃ (n : ℕ) (α : Fin n → Fin n → ℝ),
      ∑ q ∈ univ.filter (fun q : Fin n × Fin n ↦ q.1 < q.2), α q.1 q.2 = -1 ∧
      (∃ c : ℝ, ∀ (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian),
        (∀ i j, 0 < M i j) → (∀ i, M i i = 1) → (univ.filter fun i ↦ 0 < hM.eigenvalues i).card ≤ 1 →
          ∏ q ∈ univ.filter (fun q : Fin n × Fin n ↦ q.1 < q.2), M q.1 q.2 ^ α q.1 q.2 ≤ c) ∧
      ∃ (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian),
        (∀ i j, 0 < M i j) ∧ (∀ i, M i i = 1) ∧ (univ.filter fun i ↦ 0 < hM.eigenvalues i).card ≤ 1 ∧ M.rank = r ∧
          Real.log r ^ θ ≤ ∏ q ∈ univ.filter (fun q : Fin n × Fin n ↦ q.1 < q.2), M q.1 q.2 ^ α q.1 q.2 := by
  obtain ⟨r₀, h⟩ := rank_growth hθ
  refine ⟨r₀, fun r hr ↦ ?_⟩
  obtain ⟨n, α, hα, p, hp, hp1, hrk, hval⟩ := h r hr
  obtain ⟨β, hsum, hb, hprod⟩ := plain_ratio hα
  exact ⟨n, β, hsum, hb, p, hp.1.choose, hp.2, hp1, hp.1.choose_spec.2, hrk, by rw [hprod]; exact hval⟩

/-- The constant `2` does not work either. -/
theorem not_atMostTwo : ¬ Papers.arxiv_2510_25030.NormalizedBoundedRatioAtMostTwoConjecture :=
  fun h ↦ no_universal_constant ⟨2, h⟩

end LorentzianRatios
