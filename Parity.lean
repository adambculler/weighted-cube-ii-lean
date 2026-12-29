import Mathlib

/-! The two unit-cube arguments in §Testing all weights of WHII. -/

set_option autoImplicit false
open Finset

namespace WHII.Parity

abbrev Vertex (n : ℕ) := Fin n → Bool
variable {n : ℕ}

def flip (i : Fin n) (x : Vertex n) : Vertex n :=
  fun j => if j = i then !(x j) else x j

@[simp] theorem flip_flip (i : Fin n) (x : Vertex n) : flip i (flip i x) = x := by
  funext j
  by_cases h : j = i <;> simp [flip, h]

theorem flip_comm (i j : Fin n) (x : Vertex n) : flip i (flip j x) = flip j (flip i x) := by
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp [flip, hi, hj] <;> grind

def Independent (T : Finset (Vertex n)) : Prop :=
  ∀ x ∈ T, ∀ i : Fin n, flip i x ∉ T

def ones (x : Vertex n) : Finset (Fin n) := univ.filter fun i => x i = true

/-- False for even Hamming weight, true for odd. -/
def parity (x : Vertex n) : Bool := decide ((ones x).card % 2 = 1)

def side (n : ℕ) (b : Bool) : Finset (Vertex n) :=
  univ.filter fun x => parity x = b

@[simp] theorem mem_side {x : Vertex n} {b : Bool} : x ∈ side n b ↔ parity x = b := by
  simp [side]

private theorem count_down (i : Fin n) (x : Vertex n) (hi : x i = true) :
    (ones (flip i x)).card + 1 = (ones x).card := by
  have e : ones (flip i x) = (ones x).erase i := by
    ext j
    by_cases h : j = i <;> simp [ones, flip, h, hi]
  rw [e]
  exact card_erase_add_one (by simp [ones, hi])

@[simp] theorem parity_flip (i : Fin n) (x : Vertex n) : parity (flip i x) = !(parity x) := by
  have step : (ones (flip i x)).card + 1 = (ones x).card ∨
      (ones x).card + 1 = (ones (flip i x)).card := by
    cases hi : x i with
    | true => exact Or.inl (count_down i x hi)
    | false => exact Or.inr (by simpa using count_down i (flip i x) (by simp [flip, hi]))
  apply Bool.eq_iff_iff.mpr
  simp [parity]
  omega

private theorem total (hn : 0 < n) (T : Finset (Vertex n)) :
    T.card + Tᶜ.card = 2 ^ (n - 1) * 2 := by
  rw [card_add_card_compl]
  change Fintype.card (Fin n → Bool) = _
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    ← pow_succ, Nat.sub_add_cancel hn]

/-- In each direction the image of an independent half fills its complement. -/
theorem alternating {T : Finset (Vertex n)} (h : Independent T)
    (hc : T.card = 2 ^ (n - 1)) (i : Fin n) (x : Vertex n) :
    flip i x ∈ T ↔ x ∉ T := by
  have he : T.image (flip i) = Tᶜ := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
      exact mem_compl.mpr (h z hz i)
    · have inv : Function.Involutive (flip i) := flip_flip i
      rw [card_image_of_injective T inv.injective]
      have := total (Nat.zero_lt_of_lt i.isLt) T
      omega
  constructor
  · exact fun hx hx' => h x hx' i hx
  · intro hx
    have hx' : x ∈ Tᶜ := mem_compl.mpr hx
    rw [← he] at hx'
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx'
    simpa using hz

/-- Remove a set bit to propagate agreement at the origin to every vertex. -/
private theorem propagate {T : Finset (Vertex n)} {b : Bool}
    (ha : ∀ i x, flip i x ∈ T ↔ x ∉ T)
    (h0 : (fun _ => false) ∈ T ↔ parity (n := n) (fun _ => false) = b)
    (x : Vertex n) : x ∈ T ↔ parity x = b := by
  by_cases hex : ∃ i, x i = true
  · obtain ⟨i, hi⟩ := hex
    have hlt := count_down i x hi
    have ih := propagate ha h0 (flip i x)
    rw [ha, parity_flip] at ih
    cases b <;> simp_all only [Bool.not_eq_true', Bool.eq_false_iff, not_iff_not]
  · have hx : x = fun _ => false := by
      funext i
      cases hi : x i with
      | false => rfl
      | true => exact (hex ⟨i, hi⟩).elim
    rw [hx]
    exact h0
termination_by (ones x).card
decreasing_by omega

theorem card_side (hn : 0 < n) (b : Bool) : (side n b).card = 2 ^ (n - 1) := by
  let i : Fin n := ⟨0, hn⟩
  have he : (side n b).card = (side n b)ᶜ.card := by
    refine card_bij' (fun x _ => flip i x) (fun x _ => flip i x) ?_ ?_
      (fun x _ => flip_flip i x) (fun x _ => flip_flip i x)
    · intro x hx
      simp [mem_side.mp hx]
    · intro x hx
      cases b <;> simp_all
  have := total hn (side n b)
  omega

/-- For positive dimension, the independent halves are exactly the parity classes. -/
theorem independent_half_iff (hn : 0 < n) (T : Finset (Vertex n)) :
    (Independent T ∧ T.card = 2 ^ (n - 1)) ↔ ∃ b : Bool, T = side n b := by
  constructor
  · rintro ⟨h, hc⟩
    let z : Vertex n := fun _ => false
    let b := if z ∈ T then parity z else !(parity z)
    have h0 : z ∈ T ↔ parity z = b := by
      by_cases hz : z ∈ T <;> simp [b, hz]
    refine ⟨b, ?_⟩
    ext x
    rw [mem_side]
    exact propagate (alternating h hc) h0 x
  · rintro ⟨b, rfl⟩
    refine ⟨?_, card_side hn b⟩
    intro x hx i
    simp [mem_side.mp hx]

theorem unique_parity (hn : 0 < n) {T : Finset (Vertex n)} (h : Independent T)
    (hc : T.card = 2 ^ (n - 1)) : ∃! b : Bool, T = side n b := by
  obtain ⟨b, hb⟩ := (independent_half_iff hn T).mp ⟨h, hc⟩
  have ht : 0 < T.card := by rw [hc]; positivity
  obtain ⟨x, hx⟩ := card_pos.mp ht
  refine ⟨b, hb, ?_⟩
  intro c heq
  have hxb : x ∈ side n b := hb ▸ hx
  have hxc : x ∈ side n c := heq ▸ hx
  exact (mem_side.mp hxc).symm.trans (mem_side.mp hxb)

def directions (S : Finset (Vertex n)) (x : Vertex n) : Finset (Fin n) :=
  univ.filter fun i => flip i x ∈ S

def unitDegree (S : Finset (Vertex n)) (x : Vertex n) : ℕ := (directions S x).card

/-- Every parallel translate meets S, and the original direction counts twice. -/
theorem unitDegree_sum {S : Finset (Vertex n)} (h : Independent Sᶜ)
    {x : Vertex n} (hx : x ∈ S) (j : Fin n) (hy : flip j x ∈ S) :
    n + 1 ≤ unitDegree S x + unitDegree S (flip j x) := by
  have hu : directions S x ∪ directions S (flip j x) = univ := by
    ext i
    simp only [mem_union, directions, mem_filter, mem_univ, true_and, iff_true]
    by_cases hi : flip i x ∈ S
    · exact Or.inl hi
    · right
      simpa [flip_comm j i] using h (flip i x) (mem_compl.mpr hi) j
  have hj : j ∈ directions S x ∩ directions S (flip j x) := by
    simp [directions, hx, hy]
  unfold unitDegree
  rw [← card_union_add_card_inter, hu, card_univ, Fintype.card_fin]
  exact Nat.add_le_add_left (card_pos.mpr ⟨j, hj⟩) n

/-- At unit weights the energy is n, so every induced edge is heavy. -/
theorem unit_heavy {S : Finset (Vertex n)} (h : Independent Sᶜ)
    {x : Vertex n} (hx : x ∈ S) (j : Fin n) (hy : flip j x ∈ S) :
    n ≤ unitDegree S x * unitDegree S (flip j x) := by
  have hs := unitDegree_sum h hx j hy
  have hp : 0 < unitDegree S x := card_pos.mpr ⟨j, by simp [directions, hy]⟩
  have hq : 0 < unitDegree S (flip j x) := card_pos.mpr ⟨j, by simp [directions, hx]⟩
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  rw [ha, hb, Nat.succ_mul, Nat.mul_succ]
  omega

end WHII.Parity
