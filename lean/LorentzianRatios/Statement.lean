import LorentzianRatios.Main

/-!
# The result stated with Mathlib notions only

`exists_unbounded` repeats the main theorem without the definitions of the DeepMind formalization, so that it can be read on its
own. `not_atMostTwo` is the special case of the constant `2` (Conjecture 1.10 of the paper), which was already known to be false by
the counterexamples cited in footnote 3 of arXiv:2510.25030v3.
-/

open Finset

namespace LorentzianRatios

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
  obtain ⟨n, α, ⟨⟨c, -, hb⟩, hsum⟩, p, hp, hp1, hval⟩ := exists_value_gt C
  let β : Fin n → Fin n → ℝ := fun i j ↦ if h : i < j then α ⟨(i, j), h⟩ else 0
  have hβ : ∀ q : Papers.arxiv_2510_25030.StrictUpperIndex n, β q.1.1 q.1.2 = α q := fun q ↦ dite_eq_left q.2
  have hprod : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      ∏ q ∈ univ.filter (fun q : Fin n × Fin n ↦ q.1 < q.2), M q.1 q.2 ^ β q.1 q.2 =
        Papers.arxiv_2510_25030.reducedMonomial M α := by
    intro M
    rw [Papers.arxiv_2510_25030.reducedMonomial_def, prod_subtype (p := fun q : Fin n × Fin n ↦ q.1 < q.2) _
      (fun q ↦ by simp) (fun q : Fin n × Fin n ↦ M q.1 q.2 ^ β q.1 q.2)]
    exact prod_congr rfl fun q _ ↦ by rw [hβ]
  refine ⟨n, β, ?_, ⟨c, fun M hM h0 h1 hcard ↦ ?_⟩, p, hp.1.choose, hp.2, hp1, hp.1.choose_spec.2, ?_⟩
  · rw [sum_subtype (p := fun q : Fin n × Fin n ↦ q.1 < q.2) _ (fun q ↦ by simp)
      (fun q : Fin n × Fin n ↦ β q.1 q.2), ← hsum]
    exact sum_congr rfl fun q _ ↦ hβ q
  · rw [hprod]
    exact hb M ⟨⟨hM, fun i j ↦ (h0 i j).le, hcard⟩, h0⟩ h1
  · rw [hprod]
    exact hval

/-- The constant `2` does not work either. -/
theorem not_atMostTwo : ¬ Papers.arxiv_2510_25030.NormalizedBoundedRatioAtMostTwoConjecture :=
  fun h ↦ no_universal_constant ⟨2, h⟩

end LorentzianRatios
