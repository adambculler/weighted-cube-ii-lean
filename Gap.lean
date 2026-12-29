import Expansion
open Finset Expansion
namespace WHII
variable {m : ℕ}
theorem grow (I Z : Finset (Vertex m)) (hs : closedNeighborhood I ⊆ Z) (hz : Z.card < 2^m) : I.card ≤ Z.card ∧ (0 < I.card → I.card + m ≤ Z.card) := by
  have hi : I ⊆ closedNeighborhood I := fun x hx => mem_closedNeighborhood.mpr ⟨x,hx,fun _ _ he => (he rfl).elim⟩
  have le := card_le_card hs
  have sub := card_le_card hi
  refine ⟨by omega, ?_⟩
  intro h
  have hp : closedNeighborhood I ≠ univ := by
    intro eq
    rw [eq,card_univ] at le
    simp [Vertex] at le
    omega
  have b := vertex_expansion I (card_pos.mp h) hp
  rw [exteriorBoundary,card_sdiff_of_subset hi] at b
  omega

theorem gap (I Z : Bool → Finset (Vertex m)) (hs : ∀ p, closedNeighborhood (I p) ⊆ Z (!p))
    (hz : (Z true).card + (Z false).card < 2^m) :
    let i := (I true).card + (I false).card
    let z := (Z true).card + (Z false).card
    i ≤ z ∧ (0 < i → i + m ≤ z) := by
  have a := grow _ _ (hs true) (by simp; omega)
  have b := grow _ _ (hs false) (by simp; omega)
  simp only [Bool.not_true, Bool.not_false] at a b
  dsimp
  omega
#print axioms gap
end WHII
