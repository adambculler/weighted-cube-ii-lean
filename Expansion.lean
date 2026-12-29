import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Vertex expansion for the cube, as used in the proof of the boundary lemma. -/

set_option autoImplicit false
open Finset

namespace Expansion

abbrev Vertex (m : ℕ) := Fin m → Bool

variable {m : ℕ}

/-- Equality or adjacency: at most one coordinate differs. -/
def Near (x y : Vertex m) : Prop :=
  ∀ i j, x i ≠ y i → x j ≠ y j → i = j

theorem Near.symm {x y : Vertex m} (h : Near x y) : Near y x :=
  fun i j hi hj => h i j (Ne.symm hi) (Ne.symm hj)

noncomputable def closedNeighborhood (A : Finset (Vertex m)) : Finset (Vertex m) := by
  classical
  exact univ.filter fun y => ∃ x ∈ A, Near x y

@[simp] theorem mem_closedNeighborhood {A : Finset (Vertex m)} {y : Vertex m} :
    y ∈ closedNeighborhood A ↔ ∃ x ∈ A, Near x y := by
  classical
  simp [closedNeighborhood]

noncomputable def exteriorBoundary (A : Finset (Vertex m)) := closedNeighborhood A \ A

private def layer (b : Bool) (x : Vertex m) : Vertex (m + 1) := Fin.cons b x

private theorem vertical (b c : Bool) (x : Vertex m) : Near (layer b x) (layer c x) := by
  intro i j hi hj
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp_all [layer]

private theorem horizontal (b : Bool) {x y : Vertex m} (h : Near x y) :
    Near (layer b x) (layer b y) := by
  intro i j hi hj
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [layer] at hi hj ⊢
  exact h _ _ hi hj

private def slice (F : Finset (Vertex (m + 1))) (b : Bool) : Finset (Vertex m) :=
  univ.filter fun x => layer b x ∈ F

@[simp] private theorem mem_slice {F : Finset (Vertex (m + 1))} {b : Bool} {x : Vertex m} :
    x ∈ slice F b ↔ layer b x ∈ F := by simp [slice]

/-- If the opposite layer loses a vertex, this layer loses strictly fewer than the total. -/
private theorem slice_lt {F : Finset (Vertex (m + 1))} {b : Bool}
    (h : (slice F (!b)).Nonempty) : (slice F b).card < F.card := by
  obtain ⟨z, hz⟩ := h
  have sub : (slice F b).image (layer b) ⊂ F := by
    refine ⟨?_, fun hsub => ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      exact mem_slice.mp hy
    · obtain ⟨y, _, he⟩ := mem_image.mp (hsub (mem_slice.mp hz))
      simpa [layer] using congrFun he 0
  have inj : Function.Injective (layer (m := m) b) := by
    intro x y he
    exact (Fin.cons_injective2 he).2
  simpa only [card_image_of_injective _ inj] using card_lt_card sub

private theorem cube_size (n : ℕ) : n < (univ : Finset (Vertex n)).card := by
  simp only [card_univ, Vertex, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

/-- Connectivity after deletions, expressed by constancy of any locally constant predicate.
The empty-deletion alternative includes the zero-dimensional cube in the induction. -/
theorem constant_of_few_deletions (F : Finset (Vertex m)) (P : Vertex m → Prop)
    (few : F = ∅ ∨ F.card < m)
    (step : ∀ x y, x ∉ F → y ∉ F → Near x y → (P x ↔ P y)) :
    ∀ x y, x ∉ F → y ∉ F → (P x ↔ P y) := by
  induction m with
  | zero =>
    intro x y _ _
    rw [Subsingleton.elim x y]
  | succ n ih =>
    have bound : F.card ≤ n := by
      rcases few with h | h
      · simp [h]
      · omega
    -- Some column survives at both ends.
    let drop : Vertex (n + 1) → Vertex n := fun x => Fin.tail x
    obtain ⟨z, _, hz⟩ := exists_mem_notMem_of_card_lt_card
      (show (F.image drop).card < (univ : Finset (Vertex n)).card from
        lt_of_le_of_lt (card_image_le.trans bound) (cube_size n))
    have clean (b : Bool) : layer b z ∉ F := by
      intro h
      exact hz (mem_image.mpr ⟨layer b z, h, by simp [drop, layer]⟩)
    -- Travel to the surviving column in a lightly damaged layer.
    have across (b : Bool) (x : Vertex n) (hx : layer b x ∉ F)
        (small : slice F b = ∅ ∨ (slice F b).card < n) : P (layer b x) ↔ P (layer false z) := by
      have link := ih (slice F b) (fun t => P (layer b t)) small
        (fun u v hu hv huv => step _ _ (mt mem_slice.mpr hu) (mt mem_slice.mpr hv)
          (horizontal b huv))
      exact (link x z (mt mem_slice.mp hx) (mt mem_slice.mp (clean b))).trans
        (step _ _ (clean b) (clean false) (vertical b false z))
    have toColumn (x : Vertex (n + 1)) (hx : x ∉ F) : P x ↔ P (layer false z) := by
      suffices ∀ b (u : Vertex n), layer b u ∉ F → (P (layer b u) ↔ P (layer false z)) by
        simpa [layer] using this (x 0) (Fin.tail x) (by simpa [layer] using hx)
      intro b u hu
      by_cases h : (slice F (!b)).Nonempty
      · exact across b u hu (.inr (lt_of_lt_of_le (slice_lt h) bound))
      · have empty := not_nonempty_iff_eq_empty.mp h
        have hv : layer (!b) u ∉ F := fun hv => h ⟨u, mem_slice.mpr hv⟩
        exact (step _ _ hu hv (vertical b (!b) u)).trans (across (!b) u hv (.inl empty))
    exact fun x y hx hy => (toColumn x hx).trans (toColumn y hy).symm

/-- A nonempty set whose closed neighborhood misses a vertex has at least `m`
vertices in its exterior boundary. -/
theorem vertex_expansion (A : Finset (Vertex m)) (hne : A.Nonempty)
    (hproper : closedNeighborhood A ≠ univ) : m ≤ (exteriorBoundary A).card := by
  by_contra h
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, _, hy⟩ := exists_mem_notMem_of_card_lt_card
    (card_lt_card (ssubset_univ_iff.mpr hproper))
  have forward (u v : Vertex m) (hv : v ∉ exteriorBoundary A) (huv : Near u v)
      (hu : u ∈ A) : v ∈ A := by
    by_contra hn
    exact hv (mem_sdiff.mpr ⟨mem_closedNeighborhood.mpr ⟨u, hu, huv⟩, hn⟩)
  have link := constant_of_few_deletions (exteriorBoundary A) (fun u => u ∈ A)
    (.inr (lt_of_not_ge h)) (fun u v hu hv huv =>
      ⟨forward u v hv huv, forward v u hu huv.symm⟩)
  have hya := (link x y (fun he => (mem_sdiff.mp he).2 hx)
    (fun he => hy (mem_sdiff.mp he).1)).mp hx
  exact hy (mem_closedNeighborhood.mpr ⟨y, hya, fun _ _ hi => (hi rfl).elim⟩)

end Expansion

#print axioms Expansion.vertex_expansion
