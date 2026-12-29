import Stability
open Finset Expansion
open scoped Classical
namespace WHII.Sharp
variable {m : ℕ}
noncomputable def horizontal (S : Finset (Point m)) (u : Column m → Column m → ℝ) (c : Column m) (t : Bool) : ℝ :=
  ∑ d ∈ univ.filter (fun d => Adj c d ∧ (d,t) ∈ S), u c d
theorem concrete {W e b a : ℝ} (hW : 0 ≤ W) (he : 0 < e)
    (hb : b*(W+b) < W*W+e) (hw : e ≤ W*a) (S : Finset (Point m)) (k : ℕ)
    (hk : 0 < k) (hc : S.card = Fintype.card (Column m) + k)
    (u : Column m → Column m → ℝ) (ha : 0 < a)
    (hu : ∀ c d, Adj c d → a ≤ u c d)
    (hs : ∀ c, ∑ d ∈ univ.filter (Adj c), u c d ≤ b) :
    Maximum (fun f => Heavy W e (occ S) (horizontal S u) Adj f.1 f.2) (k + (z S - i S)) := by
  have lb : ∀ c t, (∃ d, Adj c d ∧ (d,t) ∈ S) → a ≤ horizontal S u c t := by
    rintro c t ⟨d,hd,ht⟩
    exact (hu c d hd).trans (single_le_sum (f := u c) (s := univ.filter (fun j => Adj c j ∧ (j,t) ∈ S))
      (fun j hj => ha.le.trans (hu c j (mem_filter.mp hj).2.1))
      (mem_filter.mpr ⟨mem_univ _,hd,ht⟩))
  have hp : ∀ c t, 0 < horizontal S u c t ↔ ∃ d, Adj c d ∧ (d,t) ∈ S := by
    intro c t
    refine ⟨fun h => ?_, fun h => ha.trans_le (lb c t h)⟩
    by_contra! hn
    have hz : univ.filter (fun d => Adj c d ∧ (d,t) ∈ S) = ∅ := by
      apply filter_eq_empty_iff.mpr
      exact fun d _ h => hn d h.1 h.2
    simp [horizontal,hz] at h
  refine exact_match hW he hb hw S k hk hc (horizontal S u) ?_ ?_ (fun c t h => lb c t ((hp c t).mp h)) hp
  · exact fun c t => sum_nonneg fun j hj => ha.le.trans (hu c j (mem_filter.mp hj).2.1)
  · intro c t
    apply le_trans _ (hs c)
    exact sum_le_sum_of_subset_of_nonneg
      (fun d hd => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hd).2.1⟩)
      (fun d hd _ => ha.le.trans (hu c d (mem_filter.mp hd).2))
end WHII.Sharp
