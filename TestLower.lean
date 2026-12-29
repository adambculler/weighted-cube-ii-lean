import EqualityCore
import HalfTest

/-! WHII §Testing all weights, Cost of testing: lower bounds at excess one. -/
set_option autoImplicit false
noncomputable section
namespace WHII.TestLower
open Finset SignedCube EqualityCore
open HalfTest (omitParity dominant)
open Parity (Vertex parity parity_flip)
local notation "flip" => WHII.Parity.flip
variable {n : ℕ} {j i : Fin n} {c x : Vertex n} {w : Fin n → ℝ}

/-- Choose the omitted-bit class opposite the vertex to be added. -/
def base (j : Fin n) (c : Vertex n) : Finset (Vertex n) :=
  univ.filter fun x => omitParity j x ≠ omitParity j c

def witness (j : Fin n) (c : Vertex n) := insert c (base j c)

def Pass (S : Finset (Vertex n)) (w : Fin n → ℝ) : Prop :=
  Maximum (Perfect.Heavy (signed w) S (energy w)) 1

def Peak (w : Fin n → ℝ) (j : Fin n) : Prop := ∀ i, i ≠ j → w i < w j

@[simp] private theorem outside : c ∉ base j c := by simp [base]

@[simp] private theorem vertical : flip j x ∈ base j c ↔ x ∈ base j c := by
  have e : omitParity j (flip j x) = omitParity j x := by
    unfold omitParity
    congr 1
    funext k
    by_cases h : k = j <;> simp [Parity.flip, h]
  simp [base, e]

private theorem transverse (hi : i ≠ j) : flip i x ∈ base j c ↔ x ∉ base j c := by
  have e : omitParity j (flip i x) = !(omitParity j x) := by
    unfold omitParity
    rw [← parity_flip i]
    congr 1
    funext k
    by_cases h : k = i <;> simp [Parity.flip, h, hi]
  cases hx : omitParity j x <;> cases hc : omitParity j c <;> simp [base, e, hx, hc]

private theorem others (hn : 3 ≤ n) (j : Fin n) :
    1 < (univ.erase j).card := by simp [card_erase_of_mem]; omega

private theorem base_card (hn : 3 ≤ n) (j : Fin n) (c : Vertex n) :
    (base j c).card = 2 ^ (n - 1) := by
  obtain ⟨i,hi⟩ := card_pos.mp (lt_trans Nat.zero_lt_one (others hn j))
  have h := (mem_erase.mp hi).1
  have e : (base j c).image (flip i) = (base j c)ᶜ := by
    ext y
    constructor
    · intro hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      simp [transverse h, hz]
    · intro hy
      exact mem_image.mpr ⟨_, (transverse h).mpr (mem_compl.mp hy), Parity.flip_flip i y⟩
  have inv : Function.Involutive (flip i) := Parity.flip_flip i
  have tot := card_add_card_compl (base j c)
  rw [← e, card_image_of_injective _ inv.injective] at tot
  have size : Fintype.card (Vertex n) = 2 ^ (n - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    simp [Vertex]
  omega

theorem witness_card (hn : 3 ≤ n) (j : Fin n) (c : Vertex n) :
    (witness j c).card = 2 ^ (n - 1) + 1 := by
  rw [witness, card_insert_of_notMem outside, base_card hn]

private theorem only_vertical (hx : x ∈ base j c) (hy : flip i x ∈ base j c) : i = j := by
  by_contra h
  exact (transverse h).mp hy hx

private theorem degree (hw : ∀ i, 0 < w i) (hx : x ∈ base j c) :
    Perfect.degree (signed w) (witness j c) x = |signed w x c| + w j := by
  unfold Perfect.degree witness
  rw [sum_insert outside, sum_eq_single (flip j x), abs_signed_flip, abs_of_pos (hw j)]
  · intro y hy hne
    apply abs_eq_zero.mpr
    by_contra h
    obtain ⟨i,rfl,_⟩ := (signed_ne_zero_iff w x y).mp h
    exact hne (by rw [only_vertical hx hy])
  · simp [hx]

/-- Opposite parities prohibit a common new neighbor. -/
private theorem one_gain (w : Fin n → ℝ) (j : Fin n) (x c : Vertex n) :
    signed w x c = 0 ∨ signed w (flip j x) c = 0 := by
  by_contra! h
  obtain ⟨i,hi,_⟩ := (signed_ne_zero_iff w x c).mp h.1
  obtain ⟨k,hk,_⟩ := (signed_ne_zero_iff w _ c).mp h.2
  have e := congrArg parity (hi.trans hk.symm)
  cases hx : parity x <;> simp [hx] at e

private theorem light (hn : 3 ≤ n) (hw : ∀ i, 0 < w i) (hp : ¬ Peak w j)
    (hx : x ∈ base j c) : (|signed w x c| + w j) * w j < energy w := by
  unfold Peak at hp
  push Not at hp
  obtain ⟨a,ha,ha'⟩ := hp
  obtain ⟨b,hb,hmax⟩ := exists_max_image (univ.erase j) w
    ⟨a,mem_erase.mpr ⟨ha,mem_univ _⟩⟩
  have hj := ha'.trans (hmax a (mem_erase.mpr ⟨ha,mem_univ _⟩))
  have gain : |signed w x c| ≤ w b := by
    by_cases h : signed w x c = 0
    · simpa [h] using (hw b).le
    obtain ⟨k,hk,_⟩ := (signed_ne_zero_iff w x c).mp h
    have ne : k ≠ j := by
      intro eq
      subst k
      have hm := vertical.mpr hx
      rw [hk] at hm
      exact outside hm
    rw [← hk, abs_signed_flip, abs_of_pos (hw k)]
    exact hmax k (mem_erase.mpr ⟨ne,mem_univ _⟩)
  have pos : 0 < ∑ k ∈ (univ.erase j).erase b, w k ^ 2 := by
    apply sum_pos (fun k _ => sq_pos_of_pos (hw k))
    rw [← card_pos, card_erase_of_mem hb]
    have := others hn j
    omega
  unfold energy
  rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ hb]
  nlinarith [mul_le_mul gain hj (hw j).le (hw b).le]

/-- The old half remains independent for the degrees in the enlarged set. -/
theorem witness_pass (hn : 3 ≤ n) (hw : ∀ i, 0 < w i) (hp : ¬ Peak w j) (c : Vertex n) :
    Pass (witness j c) w := by
  apply (cube_maximum_iff_independent_half w _ ⟨j,hw j⟩ (witness_card hn j c)).mpr
  refine ⟨base j c, subset_insert _ _, ?_, base_card hn j c⟩
  rintro x hx y hy ⟨_,_,hxy,prod⟩
  obtain ⟨i,rfl,_⟩ := (signed_ne_zero_iff w x y).mp hxy
  have eq := only_vertical hx hy
  subst i
  rw [degree hw hx, degree hw hy] at prod
  rcases one_gain w j x c with h | h
  · rw [h, abs_zero, zero_add, mul_comm] at prod
    exact (light hn hw hp hy).not_ge prod
  · rw [h, abs_zero, zero_add] at prod
    exact (light hn hw hp hx).not_ge prod

private theorem positive (hn : 3 ≤ n) (j i : Fin n) : 0 < dominant j i := by
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  unfold dominant
  split <;> linarith

private theorem vertical_heavy (hn : 3 ≤ n) (hi : i ≠ j) (c : Vertex n) :
    Perfect.Heavy (signed (dominant j)) (witness j c) (energy (dominant j))
      (flip i c) (flip j (flip i c)) := by
  have hx : flip i c ∈ base j c := (transverse hi).mpr outside
  have hy := vertical.mpr hx
  have hw := positive hn j
  refine ⟨mem_insert_of_mem hx, mem_insert_of_mem hy,
    (signed_ne_zero_iff _ _ _).mpr ⟨j,rfl,(hw j).ne'⟩, ?_⟩
  have gain := abs_signed_flip (dominant j) (flip i c) i
  rw [Parity.flip_flip, abs_of_pos (hw i), show dominant j i = 1 by simp [dominant,hi]] at gain
  rw [degree hw hx, degree hw hy, gain]
  have rest : ∑ k ∈ univ.erase j, dominant j k ^ 2 = (n : ℝ) - 1 := by
    calc
      _ = ∑ _k ∈ (univ : Finset (Fin n)).erase j, (1 : ℝ) := by
        exact sum_congr rfl fun k hk => by simp [dominant, (mem_erase.mp hk).1]
      _ = _ := by simp [card_erase_of_mem, Nat.cast_sub (by omega : 1 ≤ n)]
  unfold energy
  rw [← add_sum_erase _ _ (mem_univ j), rest]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _))
    (add_nonneg zero_le_one (hw j).le))
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [show dominant j j = 2 * ((n : ℝ) - 1) by simp [dominant]]
  nlinarith

/-- The dominant test rejects via two disjoint vertical edges, without
assuming a universal-equality classification for positive excess. -/
theorem witness_reject (hn : 3 ≤ n) (j : Fin n) (c : Vertex n) :
    ¬ Pass (witness j c) (dominant j) := by
  obtain ⟨i,hi,k,hk,hik⟩ := one_lt_card.mp (others hn j)
  have ij := (mem_erase.mp hi).1
  have kj := (mem_erase.mp hk).1
  have diff (u v : Vertex n) (hu : u i = !(c i)) (hv : v i = c i) : u ≠ v := by
    intro e
    have h := hu.symm.trans ((congrFun e i).trans hv)
    cases hci : c i <;> simp [hci] at h
  have sep (x : Vertex n) : x ≠ flip j x := by
    intro e
    have h := congrFun e j
    cases hx : x j <;> simp [Parity.flip,hx] at h
  let edge := fun a => (flip a c, flip j (flip a c))
  intro hp
  have h : IsMatching (Perfect.Heavy (signed (dominant j)) (witness j c)
      (energy (dominant j))) [edge i, edge k] := by
    constructor
    · simp only [edge, endpoints, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        List.nodup_nil, not_or, not_false_eq_true, and_true]
      refine ⟨⟨sep _, ?_, ?_⟩, ⟨?_, ?_⟩, sep _⟩ <;>
        apply diff <;> simp [Parity.flip,ij,hik]
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
      exact ⟨vertical_heavy hn ij c,vertical_heavy hn kj c⟩
  have := hp.2 _ h
  simp at this

/-- Only the soundness direction is needed for positive test families. -/
def Detects (F : Finset (Fin n → ℝ)) : Prop :=
  ∀ S : Finset (Vertex n), S.card = 2 ^ (n - 1) + 1 →
    (∀ w ∈ F, Pass S w) → ∀ w, (∀ i, 0 < w i) → Pass S w

variable {F : Finset (Fin n → ℝ)}

theorem peak_required (hn : 3 ≤ n) (pos : ∀ w ∈ F, ∀ i, 0 < w i)
    (det : Detects F) (j : Fin n) : ∃ w ∈ F, Peak w j := by
  by_contra! h
  let c : Vertex n := fun _ => false
  exact witness_reject hn j c (det _ (witness_card hn j c)
    (fun w hw => witness_pass hn (pos w hw) (h w hw) c) _ (positive hn j))

private theorem count {G : Finset (Fin n → ℝ)} (h : ∀ j, ∃ w ∈ G, Peak w j) :
    n ≤ G.card := by
  choose f hf hp using h
  have inj : Function.Injective f := by
    intro i j e
    by_contra ne
    have a := hp i j (Ne.symm ne)
    rw [e] at a
    exact (hp j i ne).not_ge a.le
  simpa using card_le_card_of_injOn f (s := univ) (t := G) (fun j _ => hf j) inj.injOn

theorem test_lower (hn : 3 ≤ n) (pos : ∀ w ∈ F, ∀ i, 0 < w i) (det : Detects F) :
    n ≤ F.card := count (peak_required hn pos det)

theorem test_lower_with_unit (hn : 3 ≤ n) (pos : ∀ w ∈ F, ∀ i, 0 < w i)
    (det : Detects F) (unit : (fun _ => (1 : ℝ)) ∈ F) : n + 1 ≤ F.card := by
  classical
  rw [← card_erase_add_one unit]
  apply Nat.succ_le_succ
  apply count
  intro j
  obtain ⟨w,hw,hp⟩ := peak_required hn pos det j
  refine ⟨w,mem_erase.mpr ⟨?_,hw⟩,hp⟩
  intro eq
  obtain ⟨i,hi⟩ := card_pos.mp (lt_trans Nat.zero_lt_one (others hn j))
  have h := hp i (mem_erase.mp hi).1
  simp [eq] at h

#print axioms witness_pass
#print axioms witness_reject
#print axioms test_lower
#print axioms test_lower_with_unit
end WHII.TestLower
