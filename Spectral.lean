import Mathlib

/-! Invertibility in the avoidance lemma of §2. We bound the squared energy
of the deleted matrix directly by weighted Cauchy–Schwarz, without eigenvalues. -/

noncomputable section

open Finset Matrix

namespace Spectral

variable {ι : Type*} [Fintype ι]

/-- Absolute weighted degree in the deleted matrix. -/
def deletedDegree (L : Matrix ι ι ℝ) (i : ι) : ℝ := ∑ j, |L i j|

/-- Bound the coefficient of `x j ^ 2` after summing the row estimates. -/
private theorem coefficient_lt (L : Matrix ι ι ℝ) (hL : L.IsSymm)
    {E : ℝ} (hE : 0 < E)
    (hprod : ∀ i j, L i j ≠ 0 → deletedDegree L i * deletedDegree L j < E)
    (j : ι) : (∑ i, deletedDegree L i * |L i j|) < E := by
  classical
  let s := univ.filter fun i => L i j ≠ 0
  by_cases hs : s.Nonempty
  · obtain ⟨k, hk, hmax⟩ := exists_max_image s (deletedDegree L) hs
    calc
      _ ≤ ∑ i, deletedDegree L k * |L i j| := by
        apply sum_le_sum
        intro i hi
        by_cases hij : L i j = 0
        · simp [hij]
        exact mul_le_mul_of_nonneg_right (hmax i (mem_filter.mpr ⟨hi, hij⟩)) (abs_nonneg _)
      _ = deletedDegree L k * deletedDegree L j := by
        rw [← mul_sum]
        exact congrArg (deletedDegree L k * ·) (sum_congr rfl fun i _ =>
          congrArg abs (hL.apply j i))
      _ < E := hprod k j (mem_filter.mp hk).2
  · refine lt_of_eq_of_lt (sum_eq_zero ?_) hE
    intro i hi
    have hij : L i j = 0 := by
      by_contra h
      exact hs ⟨i, mem_filter.mpr ⟨hi, h⟩⟩
    simp [hij]

/-- Strict squared-energy bound for every nonzero real vector. -/
theorem deleted_energy_lt (L : Matrix ι ι ℝ) (hL : L.IsSymm)
    {E : ℝ} (hE : 0 < E)
    (hprod : ∀ i j, L i j ≠ 0 → deletedDegree L i * deletedDegree L j < E)
    (x : ι → ℝ) (hx : x ≠ 0) :
    (∑ i, ((L *ᵥ x) i) ^ 2) < E * ∑ j, x j ^ 2 := by
  have hc := coefficient_lt L hL hE hprod
  calc
    _ ≤ ∑ i, deletedDegree L i * ∑ j, |L i j| * x j ^ 2 := by
      apply sum_le_sum
      intro i _
      change (∑ j, L i j * x j) ^ 2 ≤ (∑ j, |L i j|) * ∑ j, |L i j| * x j ^ 2
      apply sum_sq_le_sum_mul_sum_of_sq_le_mul
      · exact fun _ _ => abs_nonneg _
      · exact fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
      · intro j _
        rw [mul_pow, ← mul_assoc, ← sq, sq_abs]
    _ = ∑ j, (∑ i, deletedDegree L i * |L i j|) * x j ^ 2 := by
      simp only [mul_sum, sum_mul, mul_assoc]
      exact sum_comm
    _ < E * ∑ j, x j ^ 2 := by
      rw [mul_sum]
      apply sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_right (hc j).le (sq_nonneg _))
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
      exact ⟨j, mem_univ _, mul_lt_mul_of_pos_right (hc j) (sq_pos_of_ne_zero hj)⟩

/-- Deleting a symmetric matrix with subcritical endpoint degree products
preserves invertibility. No bipartition or support inclusion is needed. -/
theorem deletion_isUnit [DecidableEq ι] (D L : Matrix ι ι ℝ) {E : ℝ}
    (hE : 0 < E) (hD : D.IsSymm) (hD2 : D ^ 2 = E • (1 : Matrix ι ι ℝ))
    (hL : L.IsSymm)
    (hprod : ∀ i j, L i j ≠ 0 → deletedDegree L i * deletedDegree L j < E) :
    IsUnit (D - L) := by
  apply mulVec_injective_iff_isUnit.mp
  intro u v huv
  apply sub_eq_zero.mp
  by_contra hx
  let x := u - v
  have heq : D *ᵥ x = L *ᵥ x := by
    apply sub_eq_zero.mp
    rw [← sub_mulVec, show x = u - v from rfl, mulVec_sub, huv, sub_self]
  have henergy : (D *ᵥ x) ⬝ᵥ (D *ᵥ x) = E * (x ⬝ᵥ x) := by
    calc
      _ = x ⬝ᵥ (D *ᵥ (D *ᵥ x)) := by
        rw [dotProduct_mulVec x, ← mulVec_transpose, hD.eq]
      _ = _ := by
        rw [mulVec_mulVec, ← pow_two, hD2, smul_mulVec, one_mulVec, dotProduct_smul,
          smul_eq_mul]
  rw [heq] at henergy
  apply (deleted_energy_lt L hL hE hprod x hx).ne
  simpa only [dotProduct, pow_two] using henergy

end Spectral
