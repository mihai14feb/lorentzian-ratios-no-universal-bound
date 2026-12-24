import LorentzianRatios.Witness
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Group.Pi.Units

/-!
# The rank of the matrix

`P = A * G * Aᵀ`, where `A` has the time coordinate and the `N` space coordinates as columns and `G` is diagonal and invertible, and
`A` has a left inverse. So the rank of `P` is `N + 1`.
-/

open Finset Matrix

namespace LorentzianRatios

variable {m N : ℕ}

/-- The matrix of coordinates. -/
noncomputable def coord (m N : ℕ) (k : ℝ) : Matrix (Fin m ⊕ Cube N) (Option (Fin N)) ℝ :=
  Matrix.of fun i u ↦ u.elim (tc k i) (sc i)

/-- The diagonal of the quadratic form. -/
noncomputable def sig (N : ℕ) (k : ℝ) : Option (Fin N) → ℝ := fun u ↦ u.elim 1 fun _ ↦ -(k / N)

/-- A left inverse of the matrix of coordinates. -/
noncomputable def pick (a : Fin m) : Matrix (Option (Fin N)) (Fin m ⊕ Cube N) ℝ :=
  Matrix.of fun u i ↦ u.elim (if i = .inl a then 1 else 0) fun l ↦
    ((if i = .inr (fun _ ↦ true) then 1 else 0) -
      (if i = .inr (Function.update (fun _ ↦ true) l false) then 1 else 0)) / 2

lemma P_eq (k : ℝ) :
    (Matrix.of (P m N k)) = coord m N k * diagonal (sig N k) * (coord m N k)ᵀ := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_option]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, coord, sig, Matrix.of_apply, Option.elim]
  rw [P, mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · ring
  · exact sum_congr rfl fun l _ ↦ by ring

lemma pick_mul_coord (a : Fin m) (k : ℝ) : (pick a : Matrix (Option (Fin N)) _ ℝ) * coord m N k = 1 := by
  ext u v
  rw [Matrix.mul_apply]
  rcases u with _ | l
  · have h : ∀ i, (pick a : Matrix (Option (Fin N)) _ ℝ) none i * coord m N k i v =
        if i = .inl a then coord m N k i v else 0 := fun i ↦ by
      by_cases h : i = .inl a <;> simp [pick, h]
    simp only [h, sum_ite_eq', mem_univ, ite_true]
    rcases v with _ | l' <;> simp [coord, tc, sc]
  · have h : ∀ i, (pick a : Matrix (Option (Fin N)) _ ℝ) (some l) i * coord m N k i v =
        (if i = .inr (fun _ ↦ true) then coord m N k i v / 2 else 0) -
          (if i = .inr (Function.update (fun _ ↦ true) l false) then coord m N k i v / 2 else 0) := fun i ↦ by
      simp only [pick, Matrix.of_apply, Option.elim]
      split_ifs <;> ring
    simp only [h, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
    rcases v with _ | l'
    · simp [coord, tc]
    · by_cases hl : l' = l
      · subst hl; simp [coord, sc, sg]; norm_num
      · have hl' : ¬ l = l' := fun h ↦ hl h.symm
        simp [coord, sc, sg, hl, hl', Function.update]

/-- **The rank of the matrix is `N + 1`.** -/
theorem rank_P (hm : 0 < m) (hN : 0 < N) {k : ℝ} (hk : 0 < k) : (Matrix.of (P m N k)).rank = N + 1 := by
  have hcard : Fintype.card (Option (Fin N)) = N + 1 := by simp
  refine le_antisymm ?_ ?_
  · rw [P_eq, ← hcard]
    exact ((rank_mul_le_left _ _).trans (rank_mul_le_left _ _)).trans (rank_le_card_width _)
  · let X : Matrix (Option (Fin N)) (Fin m ⊕ Cube N) ℝ := pick ⟨0, hm⟩
    have hX : X * coord m N k = 1 := pick_mul_coord _ k
    have h : X * Matrix.of (P m N k) * Xᵀ = diagonal (sig N k) := by
      calc X * Matrix.of (P m N k) * Xᵀ = (X * coord m N k) * diagonal (sig N k) * (X * coord m N k)ᵀ := by
            rw [P_eq, transpose_mul]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hX]; simp
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hu : IsUnit (diagonal (sig N k)) := by
      rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
      rintro (_ | l)
      · simp [sig]
      · have : k / N ≠ 0 := by positivity
        simpa [sig] using this
    calc N + 1 = (diagonal (sig N k)).rank := by rw [rank_of_isUnit _ hu, hcard]
      _ = (X * Matrix.of (P m N k) * Xᵀ).rank := by rw [h]
      _ ≤ (X * Matrix.of (P m N k)).rank := rank_mul_le_left _ _
      _ ≤ _ := rank_mul_le_right _ _

end LorentzianRatios
