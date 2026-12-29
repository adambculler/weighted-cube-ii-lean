import Expansion

/-! WHII, §Columns and stability: the sharp example in the parity model of Q_(m+1).
The last bit of a column label records its parity, not its last cube coordinate.
A further Boolean indexes the two vertices in each column. -/

set_option autoImplicit false
open Finset Expansion

namespace WHII.Sharp

abbrev Column (m : ℕ) := Vertex m × Bool
abbrev Point (m : ℕ) := Column m × Bool
variable {m : ℕ}

def zero : Vertex m := fun _ => false

def Adj (c d : Column m) : Prop := c.2 ≠ d.2 ∧ Near c.1 d.1

def EmptyCol (S : Finset (Point m)) (c : Column m) : Prop := ∀ b, (c, b) ∉ S

def IsolatedDouble (S : Finset (Point m)) (c : Column m) : Prop :=
  (∀ b, (c, b) ∈ S) ∧ ∀ d, Adj c d → EmptyCol S d

noncomputable def z (S : Finset (Point m)) : ℕ := by
  classical
  exact (univ.filter (EmptyCol S)).card

noncomputable def i (S : Finset (Point m)) : ℕ := by
  classical
  exact (univ.filter (IsolatedDouble S)).card

def extra (k : ℕ) : Finset Bool := if k = 1 then {false} else univ

def selected (m k : ℕ) : Finset (Point m) :=
  (univ : Finset (Vertex m × Bool)).image (fun t => ((t.1, true), t.2)) ∪
  (extra k).image (fun b => ((zero, false), b))

@[simp] theorem mem_selected {x : Vertex m} {p b : Bool} {k : ℕ} :
    ((x, p), b) ∈ selected m k ↔ p = true ∨ x = zero ∧ b ∈ extra k := by
  cases p <;> simp [selected, eq_comm]
  exact and_comm

theorem selected_card (m k : ℕ) (hk : k = 1 ∨ k = 2) :
    (selected m k).card = 2 ^ (m + 1) + k := by
  have h : (extra k).card = k := by rcases hk with rfl | rfl <;> decide
  unfold selected
  rw [card_union_of_disjoint, card_image_of_injective, card_image_of_injective, h]
  · simp [Vertex, pow_succ]
  · intro a b hab
    exact congrArg Prod.snd hab
  · rintro ⟨x, a⟩ ⟨y, b⟩ hab
    simpa using hab
  · rw [disjoint_left]
    intro t ht ht'
    obtain ⟨u, _, rfl⟩ := mem_image.mp ht
    simp at ht'

theorem empty_iff (x : Vertex m) (p : Bool) (k : ℕ) :
    EmptyCol (selected m k) (x, p) ↔ p = false ∧ x ≠ zero := by
  have hf : false ∈ extra k := by unfold extra; split <;> simp
  constructor
  · intro h
    have h' := h false
    cases p <;> simp_all
  · rintro ⟨rfl, hx⟩ b
    simp [hx]

theorem isolated_iff (x : Vertex m) (p : Bool) (k : ℕ) :
    IsolatedDouble (selected m k) (x, p) ↔ p = true ∧ ¬ Near x zero := by
  constructor
  · rintro ⟨_, h⟩
    cases p with
    | false =>
      have hx : Near x x := fun _ _ hi => (hi rfl).elim
      have he := h (x, true) ⟨by simp, hx⟩
      simp [empty_iff] at he
    | true =>
      refine ⟨rfl, fun hx => ?_⟩
      have he := h (zero, false) ⟨by simp, hx⟩
      simp [empty_iff] at he
  · rintro ⟨rfl, hx⟩
    refine ⟨by simp, ?_⟩
    rintro ⟨y, q⟩ ⟨hp, hy⟩
    rw [empty_iff]
    refine ⟨by cases q <;> simp_all, ?_⟩
    rintro rfl
    exact hx hy

private def unitVec (j : Fin m) : Vertex m := fun a => decide (a = j)

/-- The exceptional odd columns project to zero and the m unit vectors. -/
theorem near_zero_card (m : ℕ) : (closedNeighborhood ({zero} : Finset (Vertex m))).card = m + 1 := by
  have eq : closedNeighborhood ({zero} : Finset (Vertex m)) = insert zero (univ.image unitVec) := by
    ext x
    simp only [mem_closedNeighborhood, mem_singleton, exists_eq_left, mem_insert,
      mem_image, mem_univ, true_and]
    constructor
    · intro hx
      by_cases h : x = zero
      · exact Or.inl h
      obtain ⟨j, hj⟩ := Function.ne_iff.mp h
      refine Or.inr ⟨j, ?_⟩
      funext a
      by_cases ha : a = j
      · subst a
        simpa [unitVec, zero] using hj
      · have he : zero a = x a := by
          by_contra hn
          exact ha (hx a j hn (Ne.symm hj))
        simpa [unitVec, ha, zero] using he
    · rintro (rfl | ⟨j, rfl⟩)
      · exact fun _ _ hi => (hi rfl).elim
      · intro a b ha hb
        simp [unitVec, zero] at ha hb
        exact ha.trans hb.symm
  have inj : Function.Injective (unitVec (m := m)) := by
    intro a b h
    simpa [unitVec] using congrFun h a
  have hn : zero ∉ (univ : Finset (Fin m)).image unitVec := by
    intro h
    obtain ⟨j, _, he⟩ := mem_image.mp h
    simpa [zero, unitVec] using congrFun he j
  rw [eq, card_insert_of_notMem hn, card_image_of_injective _ inj, card_univ, Fintype.card_fin]

private theorem layer_count (P : Column m → Prop) [DecidablePred P] (b : Bool)
    (A : Finset (Vertex m)) (h : ∀ x p, P (x, p) ↔ p = b ∧ x ∉ A) :
    (univ.filter P).card = 2 ^ m - A.card := by
  have eq : univ.filter P = (univ \ A).image (fun x => (x, b)) := by
    ext ⟨x, p⟩
    simp [h, eq_comm, and_comm]
  rw [eq, card_image_of_injective _ (fun _ _ he => congrArg Prod.fst he),
    card_sdiff_of_subset (subset_univ A)]
  simp [Vertex]

theorem z_selected (m k : ℕ) : z (selected m k) = 2 ^ m - 1 := by
  classical
  unfold z
  simpa using layer_count (EmptyCol (selected m k)) false {zero}
    (by intro x p; simp [empty_iff])

theorem i_selected (m k : ℕ) : i (selected m k) = 2 ^ m - (m + 1) := by
  classical
  unfold i
  rw [← near_zero_card m]
  apply layer_count _ true
  intro x p
  have e : Near zero x ↔ Near x zero := ⟨Near.symm, Near.symm⟩
  simp [isolated_iff, e]

/-- The selected size, empty columns, isolated doubles and their difference.
For n = m + 2, the difference is n - 2. -/
theorem sharp (m k : ℕ) (hk : k = 1 ∨ k = 2) :
    (selected m k).card = 2 ^ (m + 1) + k ∧
    z (selected m k) = 2 ^ m - 1 ∧ i (selected m k) = 2 ^ m - (m + 1) ∧
    z (selected m k) - i (selected m k) = m := by
  refine ⟨selected_card m k hk, z_selected m k, i_selected m k, ?_⟩
  have bound := card_le_univ (closedNeighborhood ({zero} : Finset (Vertex m)))
  simp [near_zero_card, Vertex] at bound
  rw [z_selected, i_selected]
  omega

end WHII.Sharp

#print axioms WHII.Sharp.sharp
