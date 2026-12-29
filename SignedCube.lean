import Parity
import Spectral

/-! The weighted signed cube of WHII §2, in coordinates rather than block form. -/

set_option autoImplicit false
noncomputable section

namespace WHII.SignedCube

open Finset
open WHII.Parity (Vertex parity parity_flip flip_comm)
local notation "flip" => WHII.Parity.flip

variable {n : ℕ}

/-- A direction gets a minus sign for odd parity on the preceding bits. -/
def earlierBits (i : Fin n) (x : Vertex n) : Vertex n :=
  fun k => if k < i then x k else false

def coeff (w : Fin n → ℝ) (i : Fin n) (x : Vertex n) : ℝ :=
  if parity (earlierBits i x) then -w i else w i

variable (w : Fin n → ℝ)

def energy : ℝ := ∑ i, w i ^ 2

def signed : Matrix (Vertex n) (Vertex n) ℝ :=
  Matrix.of fun x y => ∑ i, if flip i x = y then coeff w i x else 0

private theorem coeff_flip (i j : Fin n) (x : Vertex n) :
    coeff w i (flip j x) = if j < i then -coeff w i x else coeff w i x := by
  by_cases h : j < i
  · have e : earlierBits i (flip j x) = flip j (earlierBits i x) := by
      funext k
      by_cases hk : k = j <;> simp [earlierBits, Parity.flip, hk, h]
    simp only [coeff, e, parity_flip, ite_eq_left h]
    cases parity (earlierBits i x) <;> simp
  · have e : earlierBits i (flip j x) = earlierBits i x := by
      funext k
      by_cases hk : k = j <;> simp [earlierBits, Parity.flip, hk, h]
    simp [coeff, e, h]

theorem signed_flip (x : Vertex n) (i : Fin n) :
    signed w x (flip i x) = coeff w i x := by
  unfold signed
  rw [Matrix.of_apply, sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : flip j x ≠ flip i x := by
      intro he
      have h := congrFun he j
      cases hx : x j <;> simp [Parity.flip, hji, hx] at h
    simp [hne]
  · simp

theorem abs_signed_flip (x : Vertex n) (i : Fin n) :
    |signed w x (flip i x)| = |w i| := by
  rw [signed_flip]
  unfold coeff
  split <;> simp

theorem signed_ne_zero_iff (x y : Vertex n) :
    signed w x y ≠ 0 ↔ ∃ i, flip i x = y ∧ w i ≠ 0 := by
  constructor
  · intro h
    by_contra hn
    apply h
    rw [signed, Matrix.of_apply]
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : flip i x = y
    · have hw : w i = 0 := Classical.byContradiction fun hw => hn ⟨i, hi, hw⟩
      simp [coeff, hw]
    · simp [hi]
  · rintro ⟨i, rfl, hi⟩
    rw [signed_flip]
    unfold coeff
    split <;> simp [hi]

theorem signed_isSymm : (signed w).IsSymm := by
  ext x y
  change signed w y x = signed w x y
  unfold signed
  simp only [Matrix.of_apply]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : flip i x = y
  · subst y
    simp [coeff_flip]
  · have h' : flip i y ≠ x := fun he => h (by rw [← he, Parity.flip_flip])
    simp [h, h']

/-- Multiply a row without summing over the whole vertex set. -/
theorem row_sum (x : Vertex n) (f : Vertex n → ℝ) :
    ∑ y, signed w x y * f y = ∑ i, coeff w i x * f (flip i x) := by
  simp only [signed, Matrix.of_apply, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

/-- The two orders of distinct flips cancel; each backtrack contributes once. -/
private theorem two_steps (x : Vertex n) (f : Vertex n → ℝ) :
    ∑ i, ∑ j, coeff w i x * coeff w j (flip i x) * f (flip j (flip i x)) =
      energy w * f x := by
  let t := fun i j => coeff w i x * coeff w j (flip i x) * f (flip j (flip i x))
  have cancel (i j : Fin n) (h : i < j) : t i j + t j i = 0 := by
    dsimp only [t]
    simp only [coeff_flip, h, not_lt.mpr h.le, ite_true, ite_false, flip_comm i j]
    ring
  have pair (i j : Fin n) : t i j + t j i = if i = j then 2 * (w i ^ 2 * f x) else 0 := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h.ne, cancel i j h]
    · simp only [t, coeff_flip, lt_self_iff_false, ite_false, Parity.flip_flip, ite_true]
      unfold coeff
      split <;> ring
    · rw [add_comm, cancel j i h]
      simp [h.ne']
  have twice : (∑ i, ∑ j, t i j) + (∑ i, ∑ j, t i j) = 2 * (energy w * f x) := by
    calc
      _ = (∑ i, ∑ j, t i j) + (∑ i, ∑ j, t j i) := congrArg (_ + ·) sum_comm
      _ = ∑ i, ∑ j, (t i j + t j i) := by simp only [sum_add_distrib]
      _ = _ := by simp [pair, energy, sum_mul, mul_sum]
  change (∑ i, ∑ j, t i j) = _
  linarith

theorem signed_sq : signed w ^ 2 = energy w • (1 : Matrix (Vertex n) (Vertex n) ℝ) := by
  rw [pow_two]
  ext x y
  rw [Matrix.mul_apply, row_sum w x (fun z => signed w z y)]
  simpa [signed, Matrix.one_apply, mul_sum, mul_assoc] using
    two_steps w x (fun z => if z = y then 1 else 0)

/-- Specialize the spectral deletion criterion to arbitrary nonzero real weights. -/
theorem deletion_isUnit (hw : w ≠ 0) (L : Matrix (Vertex n) (Vertex n) ℝ)
    (hL : L.IsSymm) (hprod : ∀ x y, L x y ≠ 0 →
      Spectral.deletedDegree L x * Spectral.deletedDegree L y < energy w) :
    IsUnit (signed w - L) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  have hE : 0 < energy w := sum_pos' (fun j _ => sq_nonneg (w j))
    ⟨i, mem_univ _, sq_pos_of_ne_zero hi⟩
  exact Spectral.deletion_isUnit _ L hE (signed_isSymm w) (signed_sq w) hL hprod

end WHII.SignedCube
