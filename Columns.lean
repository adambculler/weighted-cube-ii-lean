import Sharp
import Swap
import Gap
import RealMatching
open Finset Expansion
open scoped Classical
namespace WHII.Sharp
variable {m : ℕ}
noncomputable def slice (p : Column m → Prop) (b : Bool) :=
  univ.filter fun x : Vertex m => p (x,b)

theorem slices (p : Column m → Prop) :
    (univ.filter p).card = (slice p true).card + (slice p false).card := by
  unfold slice
  simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]

def DoubleCol (S : Finset (Point m)) (c : Column m) := ∀ b, (c,b) ∈ S
noncomputable def doubles (S : Finset (Point m)) := univ.filter (DoubleCol S)

theorem count (S : Finset (Point m)) :
    (doubles S).card + Fintype.card (Column m) = S.card + z S := by
  have hs : S.card = ∑ x : Point m, if x ∈ S then 1 else 0 := by simp
  rw [hs, Fintype.sum_prod_type]
  unfold doubles z
  rw [Finset.card_filter, Finset.card_filter]
  have ones : Fintype.card (Column m) = ∑ _x : Column m, (1 : ℕ) := by simp
  rw [ones]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro c _
  by_cases h : (c,true) ∈ S <;> by_cases g : (c,false) ∈ S <;>
    (rw [Fintype.sum_bool]; simp [DoubleCol, EmptyCol, Bool.forall_bool, h,g])

theorem column_gap (S : Finset (Point m)) (h : Fintype.card (Column m) < S.card) :
    i S ≤ z S ∧ (0 < i S → i S + m ≤ z S) := by
  have hz : z S < 2^m := by
    have hc := count S
    have hd : (doubles S).card + z S ≤ Fintype.card (Column m) := by
      have dis : Disjoint (doubles S) (univ.filter (EmptyCol S)) := by
        simp only [Finset.disjoint_left, doubles, mem_filter, mem_univ, true_and]
        exact fun x hx he => he true (hx true)
      unfold z
      rw [← card_union_of_disjoint dis]
      exact card_le_univ _
    have eq : Fintype.card (Column m) = 2^m * 2 := by simp [Column, Vertex]
    omega
  unfold z at hz
  unfold i z
  rw [slices] at hz
  rw [slices, slices (EmptyCol S)]
  apply gap _ _ _ hz
  intro p y hy
  obtain ⟨x,hx,hxy⟩ := mem_closedNeighborhood.mp hy
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.2 (y,!p) ⟨by simp,hxy⟩⟩
end WHII.Sharp
