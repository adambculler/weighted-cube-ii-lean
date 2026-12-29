import Mathlib.Data.Fintype.Card
import Mathlib.Order.Bounds.Defs

/-! Swap distance to the sets meeting every column (Columns and stability). -/

set_option autoImplicit false
open Finset
open scoped Classical

namespace Swap

variable {α : Type*} [Fintype α]

def HitsEveryColumn (T : Finset (α × Bool)) : Prop :=
  ∀ a : α, ∃ b : Bool, (a, b) ∈ T

noncomputable def emptyColumns (S : Finset (α × Bool)) : Finset α :=
  univ.filter fun a => ∀ b : Bool, (a, b) ∉ S

/-- Every initially empty column must occur among the inserted vertices. -/
theorem emptyColumns_le {S T : Finset (α × Bool)} (hT : HitsEveryColumn T) :
    (emptyColumns S).card ≤ (T \ S).card := by
  have h : emptyColumns S ⊆ (T \ S).image Prod.fst := by
    intro a ha
    obtain ⟨b, hb⟩ := hT a
    exact mem_image.mpr ⟨(a, b), mem_sdiff.mpr ⟨hb, (mem_filter.mp ha).2 b⟩, rfl⟩
  exact (card_le_card h).trans card_image_le

/-- The minimum insertion cost at fixed size is attained and equals the empty count. -/
theorem swap_minimum (S : Finset (α × Bool)) (hS : S.card > Fintype.card α) :
    IsLeast {n : ℕ | ∃ T : Finset (α × Bool), T.card = S.card ∧
      HitsEveryColumn T ∧ (T \ S).card = n} (emptyColumns S).card := by
  refine ⟨?_, ?_⟩
  · -- Choose one representative per column, preferring a vertex already in S.
    let f : α → α × Bool := fun a => (a, if (a, false) ∈ S then false else true)
    let R := univ.image f
    have hR : R.card ≤ S.card := by
      calc
        R.card ≤ (univ : Finset α).card := card_image_le
        _ = Fintype.card α := card_univ
        _ ≤ S.card := hS.le
    -- Pad the representatives to the required size using only vertices of S.
    obtain ⟨T, hRT, hTS, hcard⟩ := exists_subsuperset_card_eq
      (show R ⊆ R ∪ S from subset_union_left) hR (card_le_card subset_union_right)
    have hits : HitsEveryColumn T := by
      intro a
      exact ⟨(f a).2, hRT (mem_image_of_mem f (mem_univ a))⟩
    refine ⟨T, hcard, hits, le_antisymm ?_ (emptyColumns_le hits)⟩
    have sub : T \ S ⊆ (emptyColumns S).image f := by
      intro x hx
      obtain ⟨ht, hs⟩ := mem_sdiff.mp hx
      have hr : x ∈ R := (mem_union.mp (hTS ht)).resolve_right hs
      obtain ⟨a, _, rfl⟩ := mem_image.mp hr
      refine mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ a, ?_⟩, rfl⟩
      have hf : (a, false) ∉ S := fun h => hs (by simp [f, h])
      intro b
      cases b with
      | false => exact hf
      | true => simpa [f, hf] using hs
    exact (card_le_card sub).trans card_image_le
  · rintro n ⟨T, _, hits, rfl⟩
    exact emptyColumns_le hits

end Swap
