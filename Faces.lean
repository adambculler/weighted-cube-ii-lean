import Theorems

/-! WHII §2: face bounds, deficits and crossing matchings for a given core. -/

set_option autoImplicit false
noncomputable section

namespace WHII.SignedCube
open Finset Perfect
open WHII.Parity (Vertex parity parity_flip)

variable {n : ℕ} (w : Fin n → ℝ) (J : Finset (Fin n))

def masked (i : Fin n) : ℝ := if i ∈ J then w i else 0

/-- Each assignment of the fixed bits indexes exactly one face. -/
abbrev FixedBits := {i : Fin n // i ∉ J} → Bool

def outside (x : Vertex n) : FixedBits J := fun i => x i.val

def face (a : FixedBits J) : Finset (Vertex n) := univ.filter fun x => outside J x = a

@[simp] theorem mem_face (a : FixedBits J) (x : Vertex n) :
    x ∈ face J a ↔ outside J x = a := by simp [face]

theorem masked_energy : energy (masked w J) = ∑ i ∈ J, w i ^ 2 := by
  simp [energy, masked, ite_pow, sum_ite_mem]

private theorem masked_edge {x y : Vertex n} (h : signed (masked w J) x y ≠ 0) :
    signed w x y ≠ 0 ∧ signed (masked w J) x y = signed w x y ∧
    outside J y = outside J x := by
  obtain ⟨i, rfl, hi⟩ := (signed_ne_zero_iff _ _ _).mp h
  have hij : i ∈ J := by by_contra hn; simp [masked, hn] at hi
  have he : signed (masked w J) x (Parity.flip i x) = signed w x (Parity.flip i x) := by
    simp [signed_flip, coeff, masked, hij]
  refine ⟨he ▸ h, he, ?_⟩
  funext j
  have hji : j.val ≠ i := fun e => j.property (e.symm ▸ hij)
  simp [outside, Parity.flip, hji]

variable {w J} {S T : Finset (Vertex n)} {p : ℝ}

theorem masked_degree_le (hTS : T ⊆ S) (x : Vertex n) :
    degree (signed (masked w J)) T x ≤ degree (signed w) S x := by
  unfold degree
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg hTS
    (fun _ _ _ => abs_nonneg _))
  intro y _
  by_cases h : signed (masked w J) x y = 0
  · rw [h, abs_zero]; exact abs_nonneg _
  · exact le_of_eq (congrArg abs (masked_edge w J h).2.1)

/-- Use any upper bound p on the original S-degree products in T, including
zero when there are no supported edges. Masking can only lower both degrees. -/
theorem masked_no_heavy (hTS : T ⊆ S)
    (hb : ∀ x ∈ T, ∀ y ∈ T, signed w x y ≠ 0 →
      degree (signed w) S x * degree (signed w) S y ≤ p)
    (hJ : p < ∑ i ∈ J, w i ^ 2) (x y : Vertex n) :
    ¬ Heavy (signed (masked w J)) T (energy (masked w J)) x y := by
  rintro ⟨hx, hy, he, hd⟩
  rw [masked_energy] at hd
  exact hJ.not_ge (hd.trans ((mul_le_mul (masked_degree_le hTS x) (masked_degree_le hTS y)
    (sum_nonneg fun _ _ => abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)).trans
    (hb x hx y hy (masked_edge w J he).1)))

private theorem face_image {m : Equiv.Perm (Vertex n)}
    (hm : IsPerfect (signed (masked w J)) m) (a : FixedBits J)
    (avoid : ∀ x ∈ T, m x ∉ T) :
    (face J a ∩ T).image m ⊆ face J a \ T := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  obtain ⟨hf, ht⟩ := mem_inter.mp hx
  exact mem_sdiff.mpr ⟨(mem_face _ _ _).mpr
    ((masked_edge w J (hm.2 x).2).2.2.trans ((mem_face _ _ _).mp hf)), avoid x ht⟩

private theorem face_count {m : Equiv.Perm (Vertex n)}
    (hm : IsPerfect (signed (masked w J)) m) (a : FixedBits J)
    (avoid : ∀ x ∈ T, m x ∉ T) :
    2 * (face J a ∩ T).card ≤ (face J a).card ∧
    (2 * (face J a ∩ T).card = (face J a).card ↔
      (face J a ∩ T).image m = face J a \ T) := by
  have hs := face_image hm a avoid
  have hle := card_le_card hs
  have hc := card_image_of_injective (face J a ∩ T) m.injective
  have ht := card_sdiff_add_card_inter (face J a) T
  refine ⟨by omega, fun he => eq_of_subset_of_card_le hs (by omega), fun he => ?_⟩
  rw [he] at hc
  omega

private theorem face_of_cross {m : Equiv.Perm (Vertex n)}
    (hm : IsPerfect (signed (masked w J)) m) (cross : ∀ x, m x ∈ T ↔ x ∉ T)
    (a : FixedBits J) :
    2 * (face J a ∩ T).card = (face J a).card ∧
    (face J a ∩ T).image m = face J a \ T := by
  have avoid (x : Vertex n) (hx : x ∈ T) (hy : m x ∈ T) := (cross x).mp hy hx
  have eq : (face J a ∩ T).image m = face J a \ T := by
    refine Subset.antisymm (face_image hm a avoid) ?_
    intro x hx
    obtain ⟨hf, ht⟩ := mem_sdiff.mp hx
    refine mem_image.mpr ⟨m x, mem_inter.mpr ⟨?_, (cross x).mpr ht⟩, hm.1 x⟩
    exact (mem_face _ _ _).mpr ((masked_edge w J (hm.2 x).2).2.2.trans ((mem_face _ _ _).mp hf))
  exact ⟨(face_count hm a avoid).2.mpr eq, eq⟩

/-- Below equality the matching still injects the core into its complement
on each face. The deficits from half add up to the global shortfall r. -/
theorem face_deficits {M r : ℕ} (hM : 2 ^ n = 2 * M) (hT : T.card + r = M)
    (hTS : T ⊆ S) (hp : 0 ≤ p)
    (hb : ∀ x ∈ T, ∀ y ∈ T, signed w x y ≠ 0 →
      degree (signed w) S x * degree (signed w) S y ≤ p)
    (hJ : p < ∑ i ∈ J, w i ^ 2) :
    (∀ a : FixedBits J, 2 * (face J a ∩ T).card ≤ (face J a).card) ∧
    (∑ a : FixedBits J, ((face J a).card / 2 - (face J a ∩ T).card)) = r := by
  have he : 0 < energy (masked w J) := by rw [masked_energy]; exact hp.trans_lt hJ
  have bip : Bipartite (signed (masked w J)) parity := by
    intro x y h
    obtain ⟨i, rfl, _⟩ := (signed_ne_zero_iff _ _ _).mp h
    rw [parity_flip]
    cases parity x <;> decide
  obtain ⟨m, hm, heavy⟩ := heavy_perfect _ parity T he (signed_isSymm _) (signed_sq _) bip
  have avoid (x : Vertex n) (hx : x ∈ T) (hy : m x ∈ T) : False :=
    masked_no_heavy hTS hb hJ _ _ (heavy x hx hy)
  have bound (a : FixedBits J) := (face_count hm a avoid).1
  refine ⟨bound, ?_⟩
  have cross (x : Vertex n) : m x ∈ leftSide parity ↔ x ∉ leftSide parity := by
    have h := bip x (m x) (hm.2 x).2
    simp only [leftSide, mem_filter, mem_univ, true_and]
    cases hx : parity x <;> cases hy : parity (m x) <;>
      first | exact (h (hx.trans hy.symm)).elim | decide
  have total : (∑ a : FixedBits J, (face J a).card) = 2 * M := by
    simpa [face, Vertex, hM] using
      sum_card_fiberwise_eq_card_filter (univ : Finset (Vertex n)) univ (outside J)
  have selected : (∑ a : FixedBits J, (face J a ∩ T).card) = T.card := by
    simpa [face, filter_inter] using sum_card_fiberwise_eq_card_filter T univ (outside J)
  have split (a : FixedBits J) : (face J a).card =
      2 * (((face J a).card / 2 - (face J a ∩ T).card) + (face J a ∩ T).card) := by
    have := (face_of_cross hm cross a).1
    have := bound a
    omega
  rw [sum_congr rfl (fun a _ => split a), ← mul_sum, sum_add_distrib, selected] at total
  omega

/-- A single involution gives a perfect matching on every face simultaneously.
Its image of the core in each face is exactly the rest of that face. -/
theorem face_balance_matching {M : ℕ} (hw : ∀ i, 0 ≤ w i)
    (hM : 2 ^ n = 2 * M) (hT : T.card = M) (hTS : T ⊆ S) (hp : 0 ≤ p)
    (hb : ∀ x ∈ T, ∀ y ∈ T, signed w x y ≠ 0 →
      degree (signed w) S x * degree (signed w) S y ≤ p)
    (hJ : p < ∑ i ∈ J, w i ^ 2) :
    ∃ m : Equiv.Perm (Vertex n), IsPerfect (signed (masked w J)) m ∧
      (∀ x, m x ∈ T ↔ x ∉ T) ∧ ∀ a : FixedBits J,
      2 * (face J a ∩ T).card = (face J a).card ∧
      (face J a ∩ T).image m = face J a \ T := by
  have pos : ∃ i, 0 < masked w J i := by
    by_contra! hn
    have hz : ∀ i ∈ J, w i ^ 2 = 0 := by
      intro i hi
      have hi' : w i ≤ 0 := by simpa [masked, hi] using hn i
      simp [le_antisymm hi' (hw i)]
    exact (hp.trans_lt hJ).ne (sum_eq_zero hz).symm
  obtain ⟨m, hm, heavy, count, _⟩ := cube_matching (k := 0) (masked w J) pos T hM hT
  have avoid (x : Vertex n) (hx : x ∈ T) (hy : m x ∈ T) : False :=
    masked_no_heavy hTS hb hJ _ _ (heavy x hx hy)
  have hi : inside parity m T = ∅ := by
    ext x
    simp [inside]
    exact fun _ => avoid x
  have ho : exterior parity m T = ∅ := by simpa [hi] using count.symm
  have hit (x : Vertex n) (hx : x ∉ T) (hy : m x ∉ T) (he : parity x = false) : False := by
    have : x ∈ exterior parity m T := by simp [exterior, leftSide, he, hx, hy]
    simp [ho] at this
  have cross (x : Vertex n) : m x ∈ T ↔ x ∉ T := by
    refine ⟨fun hy hx => avoid x hx hy, fun hx => ?_⟩
    by_contra hy
    cases he : parity x with
    | false => exact hit x hx hy he
    | true =>
      have hpar : parity (m x) = false := by
        obtain ⟨i, hi, _⟩ := (signed_ne_zero_iff _ _ _).mp (hm.2 x).2
        rw [← hi, parity_flip, he]; rfl
      exact hit (m x) hy (by rw [hm.1 x]; exact hx) hpar
  exact ⟨m, hm, cross, face_of_cross hm cross⟩

end WHII.SignedCube
