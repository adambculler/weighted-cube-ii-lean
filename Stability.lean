import Columns
open Finset Expansion
open scoped Classical
namespace WHII.Sharp
variable {m : ℕ}
noncomputable def occ (S : Finset (Point m)) (c : Column m) (t : Bool) := decide ((c,t) ∈ S)
noncomputable def activeSet (S : Finset (Point m)) := doubles S \ univ.filter (IsolatedDouble S)
theorem active_count (S : Finset (Point m)) : (activeSet S).card + i S = (doubles S).card := by
  apply card_sdiff_add_card_eq_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.1⟩

def Maximum (H : Edge (Column m) → Prop) (k : ℕ) :=
  (∃ l, Matching H l ∧ l.length = k) ∧ (∀ l, Matching H l → l.length ≤ k)

theorem exact_match {W e b a : ℝ} (hW : 0 ≤ W) (he : 0 < e)
    (hb : b*(W+b) < W*W+e) (hw : e ≤ W*a) (S : Finset (Point m)) (k : ℕ)
    (hk : 0 < k) (hc : S.card = Fintype.card (Column m) + k)
    (side : Column m → Bool → ℝ) (nn : ∀ x t, 0 ≤ side x t)
    (bd : ∀ x t, side x t ≤ b) (mn : ∀ x t, 0 < side x t → a ≤ side x t)
    (hp : ∀ c t, 0 < side c t ↔ ∃ d, Adj c d ∧ (d,t) ∈ S) :
    Maximum (fun f => Heavy W e (occ S) side Adj f.1 f.2) (k + (z S - i S)) := by
  have mem : ∀ x, x ∈ (activeSet S).toList ↔ Active (occ S) side x := by
    intro x
    simp only [mem_toList,activeSet,mem_sdiff,doubles,mem_filter,mem_univ,true_and,
      DoubleCol,IsolatedDouble,EmptyCol,Active,occ,decide_eq_true_eq,hp]
    constructor
    · rintro ⟨hx,h⟩
      refine ⟨hx false,hx true,?_⟩
      by_contra! hn
      apply h
      refine ⟨hx,?_⟩
      intro d hd t
      cases t
      · exact hn.1 d hd
      · exact hn.2 d hd
    · rintro ⟨hf,ht,h⟩
      refine ⟨by rintro (_|_) <;> assumption,?_⟩
      rintro ⟨_,hu⟩
      rcases h with ⟨d,hd,hs⟩ | ⟨d,hd,hs⟩
      · exact hu d hd false hs
      · exact hu d hd true hs
  have sym : ∀ x y : Column m, Adj x y → Adj y x := fun _ _ h => ⟨Ne.symm h.1,h.2.symm⟩
  have pos : ∀ x y t, Adj x y → occ S y t = true → 0 < side x t := by
    intro x y t h hy
    exact (hp x t).mpr ⟨y,h,of_decide_eq_true hy⟩
  have r := dominant_matching hW he hb hw (occ S) side Adj sym nn bd mn pos _ (activeSet S).nodup_toList mem
  have len : (activeSet S).toList.length = k + (z S - i S) := by
    rw [length_toList]
    have := (column_gap S (by omega)).1
    have := active_count S
    have := count S
    omega
  rw [len] at r
  exact r

theorem equality (S : Finset (Point m)) (hm : 0 < m) (h : Fintype.card (Column m) < S.card) :
    z S - i S = 0 ↔ Swap.HitsEveryColumn S := by
  have hg := column_gap S h
  have hz : z S - i S = 0 ↔ z S = 0 := by omega
  rw [hz]
  simp [z,filter_eq_empty_iff,EmptyCol,Swap.HitsEveryColumn,imp_iff_not_or]

theorem swap_exact (S : Finset (Point m)) (hm : 0 < m) (h : Fintype.card (Column m) < S.card) :
    IsLeast {n : ℕ | ∃ T : Finset (Point m), T.card = S.card ∧ z T - i T = 0 ∧ (T \ S).card = n} (z S) := by
  have hx := Swap.swap_minimum S h
  have heq : {n : ℕ | ∃ T : Finset (Point m), T.card = S.card ∧ z T - i T = 0 ∧ (T \ S).card = n} =
      {n : ℕ | ∃ T : Finset (Point m), T.card = S.card ∧ Swap.HitsEveryColumn T ∧ (T \ S).card = n} := by
    ext n
    constructor
    · rintro ⟨T,ht,hg,hn⟩
      exact ⟨T,ht,(equality T hm (by omega)).mp hg,hn⟩
    · rintro ⟨T,ht,hg,hn⟩
      exact ⟨T,ht,(equality T hm (by omega)).mpr hg,hn⟩
  rw [heq]
  convert! hx using 1
  · congr! 12
  · unfold z Swap.emptyColumns
    congr! 8
end WHII.Sharp
