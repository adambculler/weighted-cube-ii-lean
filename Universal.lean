import EqualityCore
import HalfTest

/-! WHII §4: universal equality at positive excess, in signed-cube coordinates. -/
set_option autoImplicit false
noncomputable section
namespace WHII.Universal
open Finset SignedCube EqualityCore
open Parity (Vertex side flip_comm)
open HalfTest (dominant)
local notation "flip" => WHII.Parity.flip
variable {n k : ℕ} {S T : Finset (Vertex n)}

abbrev Extremal (S : Finset (Vertex n)) (k : ℕ) (w : Fin n → ℝ) : Prop :=
  Maximum (Perfect.Heavy (signed w) S (energy w)) k

private theorem positive (hn : 2 ≤ n) (j i : Fin n) : 0 < dominant j i := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold dominant
  split <;> linarith

/-- Count any chosen directions in the absolute row sum, without duplication. -/
private theorem degree_lower (w : Fin n → ℝ) (x : Vertex n) (A : Finset (Fin n))
    (ha : ∀ i ∈ A, flip i x ∈ S) :
    ∑ i ∈ A, |w i| ≤ Perfect.degree (signed w) S x := by
  have inj : Function.Injective (fun i => flip i x) := by
    intro i j e
    by_contra h
    have := congrFun e i
    cases hx : x i <;> simp [Parity.flip, h, hx] at this
  have sub : A.image (fun i => flip i x) ⊆ S := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    exact ha i hi
  have bd := sum_le_sum_of_subset_of_nonneg (f := fun y => |signed w x y|) sub
    (fun _ _ _ => abs_nonneg _)
  rw [sum_image inj.injOn] at bd
  simpa only [Perfect.degree, abs_signed_flip] using bd

/-- A vertical pair in the independent certificate T must be isolated in S. -/
private theorem isolated (hn : 2 ≤ n) {j : Fin n} (ht : T ⊆ S)
    (hi : Independent (Perfect.Heavy (signed (dominant j)) S (energy (dominant j))) T)
    {x : Vertex n} (hx : x ∈ T) (hy : flip j x ∈ T) {i : Fin n} (hne : i ≠ j) :
    flip i x ∉ S := by
  intro hz
  let w := dominant j
  have hw : 0 < w j := positive hn j j
  have dx : w j + 1 ≤ Perfect.degree (signed w) S x := by
    have bd := degree_lower (S := S) w x {i, j} (by simp [hz, ht hy])
    rw [sum_pair hne, abs_of_pos hw, show w i = 1 by simp [w, dominant, hne],
      abs_one, add_comm] at bd
    exact bd
  have dy : w j ≤ Perfect.degree (signed w) S (flip j x) := by
    have bd := degree_lower (S := S) w (flip j x) {j} (by simp [ht hx])
    rwa [sum_singleton, abs_of_pos hw] at bd
  apply hi x hx _ hy
  refine ⟨ht hx, ht hy, (signed_ne_zero_iff _ _ _).mpr ⟨j, rfl, hw.ne'⟩, ?_⟩
  apply le_trans _ (mul_le_mul dx dy hw.le (by linarith))
  have rest : ∑ i ∈ univ.erase j, w i ^ 2 = (n : ℝ) - 1 := by
    calc
      _ = ∑ _i ∈ (univ : Finset (Fin n)).erase j, (1 : ℝ) := by
        exact sum_congr rfl fun i hi => by simp [w, dominant, (mem_erase.mp hi).1]
      _ = _ := by simp [card_erase_of_mem, Nat.cast_sub (by omega : 1 ≤ n)]
  change energy w ≤ (w j + 1) * w j
  rw [energy, ← add_sum_erase _ _ (mem_univ j), rest]
  have : w j = 2 * ((n : ℝ) - 1) := by simp [w, dominant]
  nlinarith

private theorem spread (P : Vertex n → Prop) (step : ∀ x i, P x → P (flip i x))
    {a : Vertex n} (ha : P a) (x : Vertex n) : P x := by
  apply (Expansion.constant_of_few_deletions ∅ P (.inl rfl) _ a x (by simp) (by simp)).mp ha
  intro u v _ _ huv
  by_cases he : u = v
  · rw [he]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp he
  have hv : v = flip i u := by
    funext k
    by_cases hk : k = i
    · subst k
      cases hu : u i <;> cases hv : v i <;> simp_all [Parity.flip]
    · simp only [Parity.flip, ite_eq_right hk]
      exact (of_not_not fun h => hk (huv k i h hi)).symm
  rw [hv]
  exact ⟨step u i, fun h => by simpa using step (flip i u) i h⟩

/-- Count endpoints in the independent half T rather than columns of S.
Each transverse flip maps doubles of T onto empties of T, which therefore
remain empty in S. If any exist, alternation propagates to the entire cube,
leaving no room for the positive excess. -/
theorem meets_of_dominant (hn : 2 ≤ n) (hk : 0 < k) (hs : S.card = 2 ^ (n - 1) + k)
    (j : Fin n) (hm : Extremal S k (dominant j)) (a : Vertex n) :
    a ∈ S ∨ flip j a ∈ S := by
  obtain ⟨T, ht, hi, hc⟩ := (cube_maximum_iff_independent_half _ S
    ⟨j, positive hn j j⟩ hs).mp hm
  let U := T.image (flip j)
  let D := T ∩ U
  let E := (T ∪ U)ᶜ
  have mu (x) : x ∈ U ↔ flip j x ∈ T := by
    constructor
    · intro h
      obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      simpa using hy
    · exact fun h => mem_image.mpr ⟨_, h, Parity.flip_flip j x⟩
  have md (x) : x ∈ D ↔ x ∈ T ∧ flip j x ∈ T := by simp [D, mu]
  have me (x) : x ∈ E ↔ x ∉ T ∧ flip j x ∉ T := by simp [E, mu]
  have inv (i : Fin n) : Function.Involutive (flip i) := Parity.flip_flip i
  have count : D.card = E.card := by
    have hu : U.card = T.card := card_image_of_injective _ (inv j).injective
    have tot := card_add_card_compl (T ∪ U)
    have size : Fintype.card (Vertex n) = 2 ^ (n - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      simp [Vertex]
    rw [size] at tot
    have := card_union_add_card_inter T U
    unfold D E
    omega
  have away (i : Fin n) (hne : i ≠ j) {x} (hx : x ∈ D) : flip i x ∉ S :=
    isolated hn ht hi ((md x).mp hx).1 ((md x).mp hx).2 hne
  have across (i : Fin n) (hne : i ≠ j) : D.image (flip i) = E := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      rw [me, flip_comm j i]
      have hx' : flip j x ∈ D := by simpa [md, and_comm] using hx
      exact ⟨fun h => away i hne hx (ht h), fun h => away i hne hx' (ht h)⟩
    · rw [card_image_of_injective _ (inv i).injective, count]
  let P := fun x => x ∈ D ∨ x ∈ E
  have step (x : Vertex n) (i : Fin n) (h : P x) : P (flip i x) := by
    by_cases hne : i = j
    · subst i
      simpa [P, md, me, and_comm] using h
    rcases h with h | h
    · exact Or.inr (across i hne ▸ mem_image_of_mem (flip i) h)
    · rw [← across i hne] at h
      obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      exact Or.inl (by simpa using hy)
  by_contra! ha
  have start : P a := Or.inr ((me a).mpr ⟨mt (@ht a) ha.1, mt (@ht _) ha.2⟩)
  have : Nontrivial (Fin n) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  obtain ⟨i, hne⟩ := exists_ne j
  have sub : S ⊆ T := by
    intro x hx
    rcases spread P step start x with h | h
    · exact ((md x).mp h).1
    · rw [← across i hne] at h
      obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      exact (away i hne hy hx).elim
  have := card_le_card sub
  omega

private theorem unit_heavy (h : Parity.Independent Sᶜ) {x : Vertex n}
    (hx : x ∈ S) (j : Fin n) (hy : flip j x ∈ S) :
    Perfect.Heavy (signed (fun _ => 1)) S (energy (fun _ : Fin n => 1)) x (flip j x) := by
  let w : Fin n → ℝ := fun _ => 1
  have bd (z : Vertex n) : (Parity.unitDegree S z : ℝ) ≤ Perfect.degree (signed w) S z := by
    have := degree_lower (S := S) w z (Parity.directions S z) (fun _ h => (mem_filter.mp h).2)
    simpa [w, Parity.unitDegree] using this
  refine ⟨hx, hy, (signed_ne_zero_iff _ _ _).mpr ⟨j, rfl, one_ne_zero⟩, ?_⟩
  apply le_trans _ (mul_le_mul (bd x) (bd (flip j x)) (by positivity)
    (le_trans (by positivity) (bd x)))
  rw [show energy (fun _ : Fin n => (1 : ℝ)) = n by simp [energy]]
  exact_mod_cast Parity.unit_heavy h hx j hy

/-- WHII Theorem 1.1, positive excess. All maxima refer to disjoint heavy
edges with both endpoint degrees evaluated in the original S. -/
theorem universal_positive (hn : 2 ≤ n) (hk : 0 < k) (hs : S.card = 2 ^ (n - 1) + k) :
    List.TFAE [∀ w, (∀ i, 0 < w i) → Extremal S k w,
      Extremal S k (fun _ => 1) ∧ ∀ j, Extremal S k (dominant j),
      ∃ b, side n b ⊆ S] := by
  let j : Fin n := ⟨0, by omega⟩
  tfae_have 1 → 2 := fun h => ⟨h _ (fun _ => one_pos), fun i => h _ (positive hn i)⟩
  tfae_have 2 → 3 := by
    rintro ⟨hu, hd⟩
    have h : Parity.Independent Sᶜ := by
      intro x hx i hy
      exact (meets_of_dominant hn hk hs i (hd i) x).elim (mem_compl.mp hx) (mem_compl.mp hy)
    obtain ⟨T, ht, hi, hc⟩ := (cube_maximum_iff_independent_half (fun _ => 1) S
      ⟨j, one_pos⟩ hs).mp hu
    have ind : Parity.Independent T := fun x hx i hy =>
      hi x hx _ hy (unit_heavy h (ht hx) i (ht hy))
    obtain ⟨b, rfl⟩ := (Parity.independent_half_iff (by omega) T).mp ⟨ind, hc⟩
    exact ⟨b, ht⟩
  tfae_have 3 → 1 := by
    rintro ⟨b, hb⟩ w hw
    apply (cube_maximum_iff_independent_half w S ⟨j, hw j⟩ hs).mpr
    refine ⟨side n b, hb, ?_, Parity.card_side (by omega) b⟩
    intro x hx y hy he
    obtain ⟨i, rfl, _⟩ := (signed_ne_zero_iff w x y).mp he.2.2.1
    simp [Parity.mem_side.mp hx] at hy
  tfae_finish

#print axioms meets_of_dominant
#print axioms universal_positive
end WHII.Universal
