import Spectral

/-! Perfect matchings in the signed bipartite setting of §2.
The determinant gives a cycle cover. Keep only the arrows out of the false
class and reverse those same arrows on the true class to obtain an involution. -/

noncomputable section
open Finset Matrix Spectral

namespace Perfect

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Nonzero entries represent edges of weight equal to their absolute value. -/
def Bipartite (D : Matrix ι ι ℝ) (side : ι → Bool) : Prop :=
  ∀ i j, D i j ≠ 0 → side i ≠ side j

/-- Each pair is visited in both directions, with no fixed points. -/
def IsPerfect (D : Matrix ι ι ℝ) (p : Equiv.Perm ι) : Prop :=
  Function.Involutive p ∧ ∀ i, p i ≠ i ∧ D i (p i) ≠ 0

private theorem cycleCover (A : Matrix ι ι ℝ) (hu : IsUnit A) :
    ∃ σ : Equiv.Perm ι, ∀ i, A (σ i) i ≠ 0 := by
  have hd := ((Matrix.isUnit_iff_isUnit_det A).mp hu).ne_zero
  rw [Matrix.det_apply] at hd
  by_contra! h
  apply hd
  apply sum_eq_zero
  intro σ _
  obtain ⟨i, hi⟩ := h σ
  rw [prod_eq_zero (f := fun j => A (σ j) j) (mem_univ i) hi, smul_zero]

theorem perfect_of_isUnit (A : Matrix ι ι ℝ) (side : ι → Bool)
    (hb : Bipartite A side) (hs : A.IsSymm) (hu : IsUnit A) :
    ∃ p : Equiv.Perm ι, IsPerfect A p := by
  obtain ⟨σ, hσ⟩ := cycleCover A hu
  let f := fun i => if side i = false then σ i else σ.symm i
  have edge (i : ι) : A i (f i) ≠ 0 := by
    dsimp [f]
    split
    · rw [← hs.apply]
      exact hσ i
    · simpa using hσ (σ.symm i)
  have cross (i : ι) := hb i (f i) (edge i)
  have inv : Function.Involutive f := by
    intro i
    have h := cross i
    change (if side (f i) = false then σ (f i) else σ.symm (f i)) = i
    cases hi : side i <;> cases hj : side (f i) <;>
      first | exact (h (hi.trans hj.symm)).elim | simp [f, hi]
  refine ⟨⟨f, f, inv, inv⟩, inv, fun i => ⟨?_, edge i⟩⟩
  exact fun h => cross i (congrArg side h.symm)

/-- A deletion copies the original signed entry at every position it removes. -/
theorem deletion_perfect (D L : Matrix ι ι ℝ) (side : ι → Bool) {E : ℝ}
    (hE : 0 < E) (hD : D.IsSymm) (hD2 : D ^ 2 = E • (1 : Matrix ι ι ℝ))
    (hb : Bipartite D side) (hL : L.IsSymm)
    (hmask : ∀ i j, L i j ≠ 0 → L i j = D i j)
    (hprod : ∀ i j, L i j ≠ 0 → deletedDegree L i * deletedDegree L j < E) :
    ∃ p : Equiv.Perm ι, IsPerfect D p ∧ ∀ i, L i (p i) = 0 := by
  have keep (i j : ι) (h : (D - L) i j ≠ 0) : D i j ≠ 0 ∧ L i j = 0 := by
    rw [Matrix.sub_apply, sub_ne_zero] at h
    have hz : L i j = 0 := Classical.byContradiction fun hn => h (hmask i j hn).symm
    rw [hz] at h
    exact ⟨h, hz⟩
  obtain ⟨p, hinv, hp⟩ := perfect_of_isUnit (D - L) side
    (fun i j h => hb i j (keep i j h).1) (hD.sub hL)
    (deletion_isUnit D L hE hD hD2 hL hprod)
  exact ⟨p, ⟨hinv, fun i => ⟨(hp i).1, (keep _ _ (hp i).2).1⟩⟩,
    fun i => (keep _ _ (hp i).2).2⟩

/-- Weighted degree into S, not into the set of matched endpoints. -/
def degree (D : Matrix ι ι ℝ) (S : Finset ι) (i : ι) : ℝ := ∑ j ∈ S, |D i j|

def Heavy (D : Matrix ι ι ℝ) (S : Finset ι) (E : ℝ) (i j : ι) : Prop :=
  i ∈ S ∧ j ∈ S ∧ D i j ≠ 0 ∧ E ≤ degree D S i * degree D S j

theorem heavy_perfect (D : Matrix ι ι ℝ) (side : ι → Bool) (S : Finset ι) {E : ℝ}
    (hE : 0 < E) (hD : D.IsSymm) (hD2 : D ^ 2 = E • (1 : Matrix ι ι ℝ))
    (hb : Bipartite D side) :
    ∃ p : Equiv.Perm ι, IsPerfect D p ∧ ∀ i ∈ S, p i ∈ S → Heavy D S E i (p i) := by
  let L : Matrix ι ι ℝ := Matrix.of fun i j =>
    if i ∈ S ∧ j ∈ S ∧ degree D S i * degree D S j < E then D i j else 0
  have sym : L.IsSymm := by
    ext i j
    simp only [transpose_apply, L, of_apply, hD.apply i j, mul_comm (degree D S j)]
    simp only [and_left_comm]
  have removed (i j : ι) (h : L i j ≠ 0) :
      (i ∈ S ∧ j ∈ S ∧ degree D S i * degree D S j < E) ∧ L i j = D i j := by
    simp only [L, of_apply] at h ⊢
    split at h
    · rename_i hc
      exact ⟨hc, by simp [hc]⟩
    · exact (h rfl).elim
  have bound (i : ι) : deletedDegree L i ≤ degree D S i := by
    unfold deletedDegree degree
    rw [← sum_subset (subset_univ S) (f := fun j => |L i j|) (by
      intro j _ hj
      simp [L, hj])]
    apply sum_le_sum
    intro j _
    simp only [L, of_apply]
    split <;> simp
  have prod (i j : ι) (h : L i j ≠ 0) : deletedDegree L i * deletedDegree L j < E := by
    exact lt_of_le_of_lt (mul_le_mul (bound i) (bound j)
      (sum_nonneg fun _ _ => abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _))
      (removed i j h).1.2.2
  obtain ⟨p, hp, avoid⟩ := deletion_perfect D L side hE hD hD2 hb sym
    (fun i j h => (removed i j h).2) prod
  refine ⟨p, hp, fun i hi hj => ⟨hi, hj, (hp.2 i).2, le_of_not_gt fun h => ?_⟩⟩
  exact (hp.2 i).2 (by simpa [L, hi, hj, h] using avoid i)

/-- Representatives of the matching pairs, one from each pair. -/
def leftSide (side : ι → Bool) : Finset ι := univ.filter fun i => side i = false

def inside (side : ι → Bool) (p : Equiv.Perm ι) (S : Finset ι) : Finset ι :=
  (leftSide side).filter fun i => i ∈ S ∧ p i ∈ S

def exterior (side : ι → Bool) (p : Equiv.Perm ι) (S : Finset ι) : Finset ι :=
  (leftSide side).filter fun i => i ∉ S ∧ p i ∉ S

omit [DecidableEq ι] in
private theorem sum_pairs (side : ι → Bool) (p : Equiv.Perm ι)
    (cross : ∀ i, side i ≠ side (p i)) (f : ι → ℕ) :
    (∑ i ∈ leftSide side, (f i + f (p i))) = ∑ i, f i := by
  have other : (∑ i ∈ leftSide side, f (p i)) =
      ∑ i ∈ univ.filter (fun i => ¬ side i = false), f i := by
    rw [leftSide, sum_filter, sum_filter,
      ← Equiv.sum_comp p (fun i => if ¬ side i = false then f i else 0)]
    apply sum_congr rfl
    intro i _
    cases hi : side i <;> cases hj : side (p i) <;>
      first | exact (cross i (hi.trans hj.symm)).elim | simp
  rw [sum_add_distrib, other, leftSide, sum_filter_add_sum_filter_not]

/-- A pair contributes one selected vertex, plus one for an internal pair,
minus one for an exterior pair. The identity uses no truncated subtraction. -/
theorem pair_balance (side : ι → Bool) (p : Equiv.Perm ι) (S : Finset ι)
    (cross : ∀ i, side i ≠ side (p i)) :
    S.card + (exterior side p S).card = (leftSide side).card + (inside side p S).card := by
  have h := sum_pairs side p cross (fun i => if i ∈ S then 1 else 0)
  rw [← card_eq_sum_ite (subset_univ S)] at h
  have eq : (∑ i ∈ leftSide side, ((if i ∈ S then 1 else 0 : ℕ) +
      (if p i ∈ S then 1 else 0) + (if i ∉ S ∧ p i ∉ S then 1 else 0))) =
      ∑ i ∈ leftSide side, (1 + (if i ∈ S ∧ p i ∈ S then 1 else 0) : ℕ) := by
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ S <;> by_cases hj : p i ∈ S <;> simp [hi, hj]
  rw [sum_add_distrib, h, sum_add_distrib] at eq
  simpa [inside, exterior] using eq

/-- Corollary of avoidance: the internal pairs form a heavy matching of
size exactly k plus the number of exterior pairs, in particular at least k. -/
theorem heavy_perfect_count (D : Matrix ι ι ℝ) (side : ι → Bool) (S : Finset ι)
    {E : ℝ} (hE : 0 < E) (hD : D.IsSymm) (hD2 : D ^ 2 = E • (1 : Matrix ι ι ℝ))
    (hb : Bipartite D side) {M k : ℕ} (hM : Fintype.card ι = 2 * M) (hS : S.card = M + k) :
    ∃ p : Equiv.Perm ι, IsPerfect D p ∧
      (∀ i ∈ S, p i ∈ S → Heavy D S E i (p i)) ∧
      (inside side p S).card = k + (exterior side p S).card ∧
      k ≤ (inside side p S).card := by
  obtain ⟨p, hp, hh⟩ := heavy_perfect D side S hE hD hD2 hb
  have cross (i : ι) := hb i (p i) (hp.2 i).2
  have half := sum_pairs side p cross (fun _ => 1)
  simp only [sum_const, smul_eq_mul, card_univ, mul_one] at half
  have balance := pair_balance side p S cross
  refine ⟨p, hp, hh, ?_, ?_⟩ <;> omega

end Perfect
