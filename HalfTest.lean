import Theorems
import Expansion

/-! Universal equality at half size. The dominant tests alone suffice. -/
set_option autoImplicit false
noncomputable section
namespace WHII.HalfTest
open Finset SignedCube
open Parity (Vertex parity parity_flip flip_comm side)
local notation "flip" => WHII.Parity.flip
variable {n : ℕ} {S : Finset (Vertex n)}

/-- Parity after setting the free coordinate to zero. -/
def omitParity (j : Fin n) (x : Vertex n) := parity (fun i => if i = j then false else x i)

def Shape (S : Finset (Vertex n)) : Prop :=
  (∃ b, S = side n b) ∨ ∃ j b, ∀ x, x ∈ S ↔ omitParity j x = b

def dominant (j i : Fin n) : ℝ := if i = j then 2 * ((n : ℝ) - 1) else 1

/-- At k = 0 equality means that there is no heavy edge. -/
def Pass (S : Finset (Vertex n)) (w : Fin n → ℝ) : Prop :=
  ∀ x y, ¬ Perfect.Heavy (signed w) S (energy w) x y

/-- A singleton edge witnesses failure of the zero matching bound. -/
theorem pass_iff_matching_zero (S : Finset (Vertex n)) (w : Fin n → ℝ) :
    Pass S w ↔ ∀ M : Finset (Vertex n × Vertex n),
      (∀ e ∈ M, Perfect.Heavy (signed w) S (energy w) e.1 e.2) →
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f →
        Disjoint ({e.1, e.2} : Finset (Vertex n)) {f.1, f.2}) →
      M.card = 0 := by
  constructor
  · intro hp M heavy _
    exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun e he => hp _ _ (heavy e he))
  · intro h x y he
    have := h {(x, y)} (by simp [he]) (by simp)
    simp at this

private theorem omit_self (j : Fin n) (x : Vertex n) : omitParity j (flip j x) = omitParity j x := by
  unfold omitParity
  congr 1
  funext k
  by_cases h : k = j <;> simp [Parity.flip, h]

private theorem omit_other {i j : Fin n} (h : i ≠ j) (x : Vertex n) :
    omitParity j (flip i x) = !(omitParity j x) := by
  unfold omitParity
  rw [← parity_flip i]
  congr 1
  funext k
  by_cases hk : k = i <;> simp [Parity.flip, hk, h]

private theorem positive (hn : 2 ≤ n) (j i : Fin n) : 0 < dominant j i := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold dominant
  split <;> linarith

private theorem test_energy (j : Fin n) :
    energy (dominant j) = dominant j j ^ 2 + ((n : ℝ) - 1) := by
  unfold energy
  rw [← add_sum_erase _ _ (mem_univ j)]
  congr 1
  calc
    _ = ∑ _i ∈ (univ : Finset (Fin n)).erase j, (1 : ℝ) := by
      exact sum_congr rfl fun i hi => by simp [dominant, (mem_erase.mp hi).1]
    _ = _ := by simp [card_erase_of_mem, Nat.cast_sub (show 1 ≤ n from Nat.zero_lt_of_lt j.isLt)]

/-- An extra neighbor of a double makes its vertical edge heavy. -/
private theorem isolated (hn : 2 ≤ n) {j : Fin n} (hp : Pass S (dominant j))
    {x : Vertex n} (hx : x ∈ S) (hy : flip j x ∈ S) {i : Fin n} (hi : i ≠ j) :
    flip i x ∉ S := by
  intro hz
  let w := dominant j
  have hw : 0 < w j := positive hn j j
  have ne : flip i x ≠ flip j x := by
    intro he
    have := congrFun he i
    cases h : x i <;> simp [Parity.flip, hi, h] at this
  have dx : w j + 1 ≤ Perfect.degree (signed w) S x := by
    have sub : ({flip i x, flip j x} : Finset (Vertex n)) ⊆ S := by
      intro y h
      rcases mem_insert.mp h with rfl | h
      · exact hz
      · exact (mem_singleton.mp h).symm ▸ hy
    have bd := sum_le_sum_of_subset_of_nonneg (f := fun y => |signed w x y|) sub
      (fun _ _ _ => abs_nonneg _)
    rw [sum_pair ne, abs_signed_flip, abs_signed_flip, abs_of_pos hw,
      show w i = 1 by simp [w, dominant, hi], abs_one, add_comm] at bd
    exact bd
  have dy : w j ≤ Perfect.degree (signed w) S (flip j x) := by
    have bd := single_le_sum (f := fun y => |signed w (flip j x) y|)
      (fun _ _ => abs_nonneg _) hx
    have e := abs_signed_flip w (flip j x) j
    rw [Parity.flip_flip, abs_of_pos hw] at e
    rwa [e] at bd
  apply hp x (flip j x)
  refine ⟨hx, hy, (signed_ne_zero_iff _ _ _).mpr ⟨j, rfl, hw.ne'⟩, ?_⟩
  apply le_trans _ (mul_le_mul dx dy hw.le (by linarith))
  rw [test_energy]
  change w j ^ 2 + ((n : ℝ) - 1) ≤ (w j + 1) * w j
  have : w j = 2 * ((n : ℝ) - 1) := by simp [w, dominant]
  nlinarith

private theorem spread (P : Vertex n → Prop) (step : ∀ x i, P x → P (flip i x))
    {a : Vertex n} (ha : P a) (x : Vertex n) : P x := by
  apply (Expansion.constant_of_few_deletions ∅ P (.inl rfl) _ a x (by simp) (by simp)).mp ha
  intro u v _ _ huv
  by_cases he : u = v
  · rw [he]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp he
  have hv : v = flip i u := by
    funext k
    by_cases hk : k = i
    · subst k
      cases hu : u i <;> cases hv : v i <;> simp_all [Parity.flip]
    · simp only [Parity.flip, ite_eq_right hk]
      exact (of_not_not fun h => hk (huv k i h hi)).symm
  rw [hv]
  exact ⟨step u i, fun h => by simpa using step (flip i u) i h⟩

/-- At half size there are equally many double and empty endpoints. Each
transverse flip therefore takes the isolated doubles onto all empties. -/
theorem omit_of_double (hn : 2 ≤ n) (hc : S.card = 2 ^ (n - 1)) {j : Fin n}
    (hp : Pass S (dominant j)) {a : Vertex n} (ha : a ∈ S) (hb : flip j a ∈ S) :
    ∃ b, ∀ x, x ∈ S ↔ omitParity j x = b := by
  let T := S.image (flip j)
  let D := S ∩ T
  let E := (S ∪ T)ᶜ
  have mt (x) : x ∈ T ↔ flip j x ∈ S := by
    constructor
    · intro h
      obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      simpa using hy
    · exact fun h => mem_image.mpr ⟨_, h, Parity.flip_flip j x⟩
  have md (x) : x ∈ D ↔ x ∈ S ∧ flip j x ∈ S := by simp [D, mt]
  have me (x) : x ∈ E ↔ x ∉ S ∧ flip j x ∉ S := by simp [E, mt]
  have inv (i : Fin n) : Function.Involutive (flip i) := Parity.flip_flip i
  have count : D.card = E.card := by
    have ht : T.card = S.card := card_image_of_injective _ (inv j).injective
    have tot := card_add_card_compl (S ∪ T)
    have size : Fintype.card (Vertex n) = 2 ^ (n - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      simp [Vertex]
    rw [size] at tot
    have := card_union_add_card_inter S T
    unfold D E
    omega
  have across (i : Fin n) (hi : i ≠ j) : D.image (flip i) = E := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨hs, ht⟩ := (md x).mp hx
      rw [me, flip_comm j i]
      exact ⟨isolated hn hp hs ht hi, isolated hn hp ht (by simpa) hi⟩
    · rw [card_image_of_injective _ (inv i).injective, count]
  let b := omitParity j a
  let P := fun x => if omitParity j x = b then x ∈ D else x ∈ E
  have step (x : Vertex n) (i : Fin n) (h : P x) : P (flip i x) := by
    unfold P at h ⊢
    by_cases hi : i = j
    · subst i
      rw [omit_self]
      by_cases he : omitParity j x = b <;> simpa [he, md, me, and_comm] using h
    have f : x ∈ D → flip i x ∈ E := fun hx => across i hi ▸ mem_image_of_mem (flip i) hx
    have g : x ∈ E → flip i x ∈ D := by
      rw [← across i hi]
      intro hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      simpa using hy
    rw [omit_other hi]
    cases he : omitParity j x <;> cases hB : b <;> simp [he, hB] at h ⊢ <;> first | exact f h | exact g h
  refine ⟨b, fun x => ?_⟩
  have h := spread P step (a := a) (by simp [P, b, md, ha, hb]) x
  unfold P at h
  split at h
  · exact iff_of_true ((md x).mp h).1 (by assumption)
  · exact iff_of_false ((me x).mp h).1 (by assumption)

theorem shape_of_tests (hn : 2 ≤ n) (hc : S.card = 2 ^ (n - 1))
    (hp : ∀ j, Pass S (dominant j)) : Shape S := by
  by_cases h : Parity.Independent S
  · exact Or.inl ((Parity.independent_half_iff (by omega) S).mp ⟨h, hc⟩)
  unfold Parity.Independent at h
  push Not at h
  obtain ⟨x, hx, j, hy⟩ := h
  exact Or.inr ⟨j, omit_of_double hn hc (hp j) hx hy⟩

theorem pass_of_shape (hn : 2 ≤ n) (hs : Shape S) (w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) : Pass S w := by
  rintro x y ⟨hx, hy, hxy, hprod⟩
  obtain ⟨i, rfl, _⟩ := (signed_ne_zero_iff w x y).mp hxy
  rcases hs with ⟨b, rfl⟩ | ⟨j, b, hs⟩
  · simp [Parity.mem_side.mp hx] at hy
  have only_j (z : Vertex n) (hz : z ∈ S) (k : Fin n) (hk : flip k z ∈ S) : k = j := by
    by_contra h
    have he := (hs _).mp hk
    rw [omit_other h, (hs z).mp hz] at he
    cases b <;> contradiction
  have eq := only_j x hx i hy
  subst i
  have deg (z : Vertex n) (hz : z ∈ S) : Perfect.degree (signed w) S z = w j := by
    unfold Perfect.degree
    rw [sum_eq_single (flip j z), abs_signed_flip, abs_of_pos (hw j)]
    · intro t ht hne
      apply abs_eq_zero.mpr
      by_contra h
      obtain ⟨k, rfl, _⟩ := (signed_ne_zero_iff w z t).mp h
      exact hne (by rw [only_j z hz k ht])
    · exact fun h => (h ((hs _).mpr (by rw [omit_self]; exact (hs z).mp hz))).elim
  rw [deg x hx, deg _ hy, ← sq] at hprod
  have : Nontrivial (Fin n) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  obtain ⟨k, hk⟩ := exists_ne j
  have hpos : 0 < ∑ i ∈ univ.erase j, w i ^ 2 :=
    sum_pos' (fun i _ => sq_nonneg _) ⟨k, mem_erase.mpr ⟨hk, mem_univ _⟩, sq_pos_of_pos (hw k)⟩
  unfold energy at hprod
  rw [← add_sum_erase _ _ (mem_univ j)] at hprod
  linarith

theorem dominant_iff_shape (hn : 2 ≤ n) (hc : S.card = 2 ^ (n - 1)) :
    (∀ j, Pass S (dominant j)) ↔ Shape S :=
  ⟨shape_of_tests hn hc, fun hs j => pass_of_shape hn hs _ (positive hn j)⟩

/-- Universal equality, including the paper's unit-plus-dominant test family. -/
theorem universal_half (hn : 2 ≤ n) (hc : S.card = 2 ^ (n - 1)) :
    List.TFAE [∀ w, (∀ i, 0 < w i) → Pass S w,
      Pass S (fun _ => 1) ∧ ∀ j, Pass S (dominant j), Shape S] := by
  tfae_have 1 → 2 := fun h => ⟨h _ (fun _ => one_pos), fun j => h _ (positive hn j)⟩
  tfae_have 2 → 3 := fun h => shape_of_tests hn hc h.2
  tfae_have 3 → 1 := pass_of_shape hn
  tfae_finish

#print axioms dominant_iff_shape
#print axioms universal_half
#print axioms pass_iff_matching_zero

end WHII.HalfTest
