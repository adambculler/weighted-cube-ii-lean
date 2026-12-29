import Concrete
import Parity

/-! Converse to the unit transverse threshold. In the parity coordinates of
`Sharp`, changing just the parity bit is a horizontal cube direction. Delete
one such pair downstairs. Upstairs switch the matching on one square so the
vertices above the holes are not paired with one another. -/

set_option autoImplicit false
open Finset Expansion
open scoped Classical
namespace WHII.Sharp
noncomputable section
variable {m : ℕ}

/-- Remove the lower endpoints of the two columns over the zero projection. -/
def punctured (m : ℕ) : Finset (Point m) :=
  univ \ {((zero,false),false), ((zero,true),false)}

@[simp] theorem mem_punctured (x : Vertex m) (p t : Bool) :
    ((x,p),t) ∈ punctured m ↔ t = true ∨ x ≠ zero := by
  cases p <;> cases t <;> simp [punctured]

private theorem neighbors (x : Vertex m) (p : Bool) :
    (univ.filter (Adj (x,p))).card = m + 1 := by
  let f : Vertex m → Column m := fun y => (fun j => x j ^^ y j, !p)
  have inj : Function.Injective f := by
    intro y z h
    funext j
    have he := congrFun (congrArg Prod.fst h) j
    cases hx : x j <;> simp [f,hx] at he <;> exact he
  have eq : univ.filter (Adj (x,p)) = (closedNeighborhood {zero}).image f := by
    ext ⟨y,q⟩
    simp only [mem_filter, mem_univ, true_and, Adj, mem_image, mem_closedNeighborhood,
      mem_singleton, exists_eq_left]
    constructor
    · rintro ⟨hp,hn⟩
      refine ⟨fun j => x j ^^ y j, ?_, ?_⟩
      · intro a b ha hb
        apply hn a b
        · intro h; exact ha (by simp [zero,h])
        · intro h; exact hb (by simp [zero,h])
      · apply Prod.ext
        · funext j; simp [f]
        · cases p <;> cases q <;> simp_all [f]
    · rintro ⟨z,hz,he⟩
      have hh : (fun j => x j ^^ z j) = y := congrArg Prod.fst he
      have hq : (!p) = q := congrArg Prod.snd he
      subst q; subst y
      refine ⟨by simp, ?_⟩
      intro a b ha hb
      apply hz a b
      · intro h; exact ha (by simp [← h,zero])
      · intro h; exact hb (by simp [← h,zero])
  rw [eq,card_image_of_injective _ inj,near_zero_card]

private abbrev sideUnit (m : ℕ) := horizontal (punctured m) (fun _ _ => 1)

private theorem upper (W : ℝ) (x : Vertex m) (p : Bool) :
    deg W (occ (punctured m)) (sideUnit m) (x,p) true =
      (if x = zero then 0 else W) + (m + 1 : ℝ) := by
  have eq : (univ.filter fun c => Adj (x,p) c ∧ (c,true) ∈ punctured m) =
      univ.filter (Adj (x,p)) := by ext ⟨y,q⟩; simp
  unfold deg sideUnit horizontal
  rw [eq]
  by_cases hx : x = zero <;> simp [occ,neighbors,hx]

private theorem lower (W : ℝ) (x : Vertex m) (p : Bool) :
    W + m ≤ deg W (occ (punctured m)) (sideUnit m) (x,p) false := by
  let A := univ.filter (Adj (x,p))
  let B := univ.filter fun c => Adj (x,p) c ∧ (c,false) ∈ punctured m
  have sub : A.erase (zero,!p) ⊆ B := by
    rintro ⟨y,q⟩ h
    obtain ⟨hne,ha⟩ := mem_erase.mp h
    have had := (mem_filter.mp ha).2
    refine mem_filter.mpr ⟨mem_univ _,had,(mem_punctured y q false).mpr (Or.inr ?_)⟩
    intro hy
    apply hne
    have hp : p ≠ q := had.1
    cases p <;> cases q <;> simp_all
  have hn : A.card = m + 1 := neighbors x p
  have hm : m ≤ B.card := by
    have := card_le_card sub
    rw [card_erase_eq_ite] at this
    split at this <;> omega
  have hr : (m : ℝ) ≤ B.card := by exact_mod_cast hm
  simpa [deg,occ,sideUnit,horizontal,B] using add_le_add_right hr W

/-- Only the upper layer permutes the odd endpoints, by a single transposition. -/
private def partner (j : Fin m) (t : Bool) : Equiv.Perm (Vertex m) :=
  if t then Equiv.swap zero (Parity.flip j zero) else Equiv.refl _

private theorem step (j : Fin m) (t : Bool) (x : Vertex m) : Near x (partner j t x) := by
  have refl : Near x x := fun _ _ h => (h rfl).elim
  have hn : Near zero (Parity.flip j zero) := by
    intro a b ha hb
    simp [Parity.flip,zero] at ha hb
    exact ha.trans hb.symm
  cases t
  · exact refl
  by_cases h : x = zero
  · subst x; simpa [partner] using hn
  by_cases g : x = Parity.flip j zero
  · subst x; simpa [partner] using hn.symm
  simpa [partner,Equiv.swap_apply_of_ne_of_ne h g] using refl

private def pairEdge (j : Fin m) (a : Column m) : Edge (Column m) :=
  (((a.1,false),a.2),((partner j a.2 a.1,true),a.2))

private abbrev eligible (W : ℝ) (S : Finset (Point m)) (f : Edge (Column m)) :=
  Heavy W (m + 1) (occ S) (horizontal S (fun _ _ => 1)) Adj f.1 f.2

private theorem good {W : ℝ} (hw : 1 ≤ W)
    (hf : W*W + (m + 1) ≤ (m + 1)*(W + (m + 1))) (j : Fin m)
    (x : Vertex m) (t : Bool) (h : (x,t) ≠ (zero,false)) :
    eligible W (punctured m) (pairEdge j (x,t)) := by
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have adj : Adj (x,false) (partner j t x,true) := ⟨by simp,step j t x⟩
  refine ⟨?_,?_,Or.inr ⟨rfl,adj⟩,?_⟩
  · cases t <;> simp [pairEdge,occ] at h ⊢
    exact h
  · cases t <;> simp [pairEdge,occ,partner] at h ⊢
    exact h
  change W*W + (m + 1) ≤ deg W _ (sideUnit m) (x,false) t *
    deg W _ (sideUnit m) (partner j t x,true) t
  cases t
  · have bound : W*W + (m + 1) ≤ (W+m)*(W+m) := by
      nlinarith [mul_le_mul_of_nonneg_right hw (show (0 : ℝ) ≤ m by positivity)]
    exact bound.trans (mul_le_mul (lower W x false) (lower W x true)
      (by linarith) (by linarith [lower W x false]))
  · rw [upper,upper]
    by_cases hx : x = zero
    · subst x
      have hn : Parity.flip j (zero : Vertex m) ≠ zero := by
        intro e; simpa [Parity.flip,zero] using congrFun e j
      simpa [partner,hn] using hf
    simp only [hx, ↓reduceIte]
    rw [mul_comm (W + (m + 1))]
    apply hf.trans
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    split <;> linarith

private def label (j : Fin m) (v : Point m) : Column m :=
  (if v.1.2 then (partner j v.2).symm v.1.1 else v.1.1, v.2)

private theorem distinct (j : Fin m) (L : List (Column m)) (nd : L.Nodup) :
    (ends (L.map (pairEdge j))).Nodup ∧
    ∀ v ∈ ends (L.map (pairEdge j)), label j v ∈ L := by
  induction L with
  | nil => simp [ends]
  | cons a L ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp nd
    obtain ⟨hn,hl⟩ := ih ht
    have left : label j (pairEdge j a).1 = a := by simp [label,pairEdge]
    have right : label j (pairEdge j a).2 = a := by simp [label,pairEdge]
    have ne : (pairEdge j a).1 ≠ (pairEdge j a).2 := by simp [pairEdge]
    change ((pairEdge j a).1 :: (pairEdge j a).2 :: ends (L.map (pairEdge j))).Nodup ∧ _
    constructor
    · rw [List.nodup_cons,List.nodup_cons,List.mem_cons,not_or]
      exact ⟨⟨ne,fun h => ha (left ▸ hl _ h)⟩,fun h => ha (right ▸ hl _ h),hn⟩
    · intro v hv
      change v ∈ (pairEdge j a).1 :: (pairEdge j a).2 :: ends (L.map (pairEdge j)) at hv
      simp only [List.mem_cons] at hv ⊢
      rcases hv with rfl | rfl | hv
      · exact Or.inl left
      · exact Or.inl right
      · exact Or.inr (hl _ hv)

private theorem capacity {W : ℝ} {S : Finset (Point m)} (L : List (Edge (Column m)))
    (h : Matching (eligible W S) L) : 2 * L.length ≤ S.card := by
  obtain ⟨nd,hg⟩ := h
  have sub : ends L ⊆ S.toList := by
    clear nd
    induction L with
    | nil => simp [ends]
    | cons e L ih =>
      obtain ⟨a,b⟩ := e
      have hab := hg (a,b) (by simp)
      intro v hv
      simp only [ends,List.mem_cons] at hv
      rcases hv with rfl | rfl | hv
      · exact mem_toList.mpr (of_decide_eq_true hab.1)
      · exact mem_toList.mpr (of_decide_eq_true hab.2.1)
      · exact ih (fun e he => hg e (by simp [he])) hv
  simpa only [ends_length,length_toList] using nd.length_le_of_subset sub

/-- For n = m + 2 ≥ 3 and d = m + 1, failure of the strict threshold
gives a set meeting every column with excess M - 2 and maximum M - 1. -/
theorem threshold_converse (hm : 0 < m) {W : ℝ} (hw : 1 ≤ W)
    (hf : W*W + (m + 1) ≤ (m + 1)*(W + (m + 1))) :
    ∃ S : Finset (Point m), ∃ k : ℕ, k = Fintype.card (Column m) - 2 ∧
      0 < k ∧ S.card = Fintype.card (Column m) + k ∧ Swap.HitsEveryColumn S ∧
      Maximum (fun f => Heavy W (m + 1) (occ S) (horizontal S (fun _ _ => 1)) Adj
        f.1 f.2) (k + 1) := by
  let M := Fintype.card (Column m)
  have big : 4 ≤ M := by
    have h : 2 ^ 1 ≤ (2 : ℕ) ^ m := Nat.pow_le_pow_right (by decide) hm
    simp [M,Vertex]
    omega
  have size : (punctured m).card = M * 2 - 2 := by
    unfold punctured
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    simp [Point,M]
  refine ⟨punctured m,M-2,rfl,by omega,?_,?_,?_,?_⟩
  · change (punctured m).card = M + (M-2)
    omega
  · rintro ⟨x,p⟩; exact ⟨true,by simp⟩
  · let j : Fin m := ⟨0,hm⟩
    let A : Finset (Column m) := univ.erase (zero,false)
    refine ⟨A.toList.map (pairEdge j),⟨(distinct j _ A.nodup_toList).1,?_⟩,?_⟩
    · intro e he
      obtain ⟨⟨x,t⟩,ha,rfl⟩ := List.mem_map.mp he
      exact good hw hf j x t (mem_erase.mp (mem_toList.mp ha)).1
    · have ha : A.card = M - 1 := card_erase_of_mem (mem_univ _) |>.trans (by rw [card_univ])
      rw [List.length_map,length_toList,ha]
      omega
  · intro L hL
    have := capacity (W := W) (S := punctured m) L hL
    omega

end
end WHII.Sharp

#print axioms WHII.Sharp.threshold_converse
