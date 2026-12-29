import Theorems
import Stability

/-! WHII §2, equality certificates. The rational predecessor's Cover argument
uses the complement in S; here the relation is fixed before taking complements.
We adapt CoverMatching's padded Hall proof locally so replay needs only the
real modules, not a separate build of the predecessor. -/

set_option autoImplicit false
open Finset
namespace WHII.EqualityCore

variable {V : Type} {S T C : Finset V} {H : V → V → Prop} {k M r : ℕ}

def Cover (H : V → V → Prop) (C : Finset V) : Prop :=
  ∀ x y, H x y → x ∈ C ∨ y ∈ C

def Independent (H : V → V → Prop) (T : Finset V) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, ¬ H x y

def endpoints : List (V × V) → List V
  | [] => []
  | (x,y) :: l => x :: y :: endpoints l

def IsMatching (H : V → V → Prop) (l : List (V × V)) : Prop :=
  (endpoints l).Nodup ∧ ∀ e ∈ l, H e.1 e.2

def Maximum (H : V → V → Prop) (k : ℕ) : Prop :=
  (∃ l, IsMatching H l ∧ l.length = k) ∧ (∀ l, IsMatching H l → l.length ≤ k)

/-- Distinct edges spend distinct vertices of a cover, in either orientation. -/
theorem matching_le_cover {l : List (V × V)} (hm : IsMatching H l) (hc : Cover H C) :
    l.length ≤ C.card := by
  classical
  induction l generalizing C H with
  | nil => simp
  | cons e l ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨nd, good⟩ := hm
    simp only [endpoints, List.nodup_cons, List.mem_cons, not_or] at nd
    have tail : IsMatching H l := ⟨nd.2.2, fun e he => good e (by simp [he])⟩
    have pick : ∃ z ∈ C, z ∉ endpoints l := by
      rcases hc x y (good (x,y) (by simp)) with h | h
      · exact ⟨x,h,nd.1.2⟩
      · exact ⟨y,h,nd.2.1⟩
    obtain ⟨z,hz,hn⟩ := pick
    let G := fun u v => H u v ∧ u ≠ z ∧ v ≠ z
    have avoid : ∀ e ∈ l, e.1 ≠ z ∧ e.2 ≠ z := by
      clear tail good nd ih
      induction l with
      | nil => simp
      | cons p t it =>
        obtain ⟨u,v⟩ := p
        simp only [endpoints, List.mem_cons, not_or] at hn
        intro e he
        rcases List.mem_cons.mp he with rfl | h
        · exact ⟨Ne.symm hn.1, Ne.symm hn.2.1⟩
        · exact it hn.2.2 e h
    have sub : IsMatching G l := ⟨tail.1, fun e he => ⟨tail.2 e he, avoid e he⟩⟩
    have cov : Cover G (C.erase z) := by
      rintro u v ⟨h,hu,hv⟩
      exact (hc u v h).imp (fun a => mem_erase.mpr ⟨hu,a⟩) (fun a => mem_erase.mpr ⟨hv,a⟩)
    have := ih sub cov
    rw [List.length_cons]
    exact (Nat.succ_le_succ this).trans_eq (card_erase_add_one hz)

/-- CoverMatching.paddedInjection, with a shared pool of dummy targets. -/
private theorem padded {L R : Finset V}
    (bound : ∀ C : Finset V,
      (∀ x ∈ L, ∀ y ∈ R, H x y → x ∈ C ∨ y ∈ C) → k ≤ C.card) :
    ∃ f : ↥L → V ⊕ Fin (L.card - k), Function.Injective f ∧
      ∀ x y, f x = Sum.inl y → y ∈ R ∧ H x y := by
  classical
  let N : ↥L → Finset V := fun x => R.filter (H x)
  let D : Finset (Fin (L.card - k)) := univ
  let F := fun x => (N x).disjSum D
  have hall : ∀ A : Finset ↥L, A.card ≤ (A.biUnion F).card := by
    intro A
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    let B := (univ \ A).image (fun x : ↥L => x.val)
    have hc : k ≤ (B ∪ A.biUnion N).card := by
      apply bound
      intro x hx y hy hxy
      by_cases h : (⟨x,hx⟩ : ↥L) ∈ A
      · exact Or.inr (mem_union_right _ (mem_biUnion.mpr
          ⟨⟨x,hx⟩, h, mem_filter.mpr ⟨hy, hxy⟩⟩))
      · exact Or.inl (mem_union_left _ (mem_image.mpr
          ⟨⟨x,hx⟩, mem_sdiff.mpr ⟨mem_univ _, h⟩, rfl⟩))
    have hcount := hc.trans (card_union_le _ _)
    have hB : B.card = L.card - A.card := by
      unfold B
      rw [card_image_of_injective _ Subtype.val_injective,
        card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_coe]
    have hs := card_le_card (subset_univ A)
    rw [card_univ, Fintype.card_coe] at hs
    have sub : (A.biUnion N).disjSum D ⊆ A.biUnion F := by
      rintro (y | d) h
      · obtain ⟨x, hx, hy⟩ := mem_biUnion.mp (inl_mem_disjSum.mp h)
        exact mem_biUnion.mpr ⟨x, hx, inl_mem_disjSum.mpr hy⟩
      · exact mem_biUnion.mpr ⟨a, ha, inr_mem_disjSum.mpr (mem_univ d)⟩
    refine le_trans ?_ (card_le_card sub)
    rw [card_disjSum, show D.card = L.card - k by simp [D]]
    omega
  obtain ⟨f,hf,ht⟩ := (all_card_le_biUnion_card_iff_existsInjective' F).mp hall
  refine ⟨f,hf,?_⟩
  intro x y h
  have hm := ht x
  rw [h] at hm
  exact mem_filter.mp (inl_mem_disjSum.mp hm)

/-- Read the real targets of a Hall injection as a list of disjoint edges. -/
private theorem extract [DecidableEq V] {L R : Finset V} (lr : Disjoint L R)
    {d : ℕ} (f : ↥L → V ⊕ Fin d) (hf : Function.Injective f)
    (he : ∀ x y, f x = Sum.inl y → y ∈ R ∧ H x y)
    (A : Finset ↥L) :
    ∃ l, IsMatching H l ∧ l.length + ((A.image f).toRight).card = A.card ∧
      ∀ z ∈ endpoints l, ∃ x ∈ A, z = x.val ∨ f x = Sum.inl z := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨[], by simp [IsMatching,endpoints], by simp [Finset.toRight], by simp [endpoints]⟩
  | @insert a A ha ih =>
    obtain ⟨l,hm,hlen,hmem⟩ := ih
    have old (z) (hz : z ∈ endpoints l) : ∃ x ∈ insert a A, z = x.val ∨ f x = Sum.inl z := by
      obtain ⟨x,hx,h⟩ := hmem z hz
      exact ⟨x,mem_insert_of_mem hx,h⟩
    cases h : f a with
    | inr b =>
      have hb : b ∉ (A.image f).toRight := by
        intro hb
        obtain ⟨x,hx,hx'⟩ := mem_image.mp (mem_toRight.mp hb)
        exact ha (hf (hx'.trans h.symm) ▸ hx)
      refine ⟨l,hm,?_,old⟩
      rw [image_insert,h,toRight_insert_inr,card_insert_of_notMem ha,card_insert_of_notMem hb]
      omega
    | inl y =>
      obtain ⟨hy,hedge⟩ := he a y h
      have na : a.val ∉ endpoints l := by
        intro hz
        obtain ⟨x,hx,hx' | hx'⟩ := hmem _ hz
        · exact ha ((Subtype.ext hx' : a = x).symm ▸ hx)
        · exact disjoint_left.mp lr a.property (he x _ hx').1
      have ny : y ∉ endpoints l := by
        intro hz
        obtain ⟨x,hx,hx' | hx'⟩ := hmem _ hz
        · exact disjoint_left.mp lr (hx'.symm ▸ x.property) hy
        · exact ha (hf (hx'.trans h.symm) ▸ hx)
      refine ⟨(a.val,y)::l, ⟨?_,?_⟩, ?_, ?_⟩
      · have ne : a.val ≠ y := fun e => disjoint_left.mp lr a.property (e.symm ▸ hy)
        simp [endpoints, ne, na, ny, hm.1]
      · intro e he'
        rcases List.mem_cons.mp he' with rfl | h'
        · exact hedge
        · exact hm.2 _ h'
      · rw [image_insert,h,toRight_insert_inl,card_insert_of_notMem ha,List.length_cons]
        omega
      · intro z hz
        simp only [endpoints,List.mem_cons] at hz
        rcases hz with rfl | rfl | hz
        · exact ⟨a,mem_insert_self _ _,Or.inl rfl⟩
        · exact ⟨a,mem_insert_self _ _,Or.inr h⟩
        · exact old z hz

/-- An undirected graph supported in S with a specified bipartition. -/
structure Supported (H : V → V → Prop) (S : Finset V) (color : V → Bool) : Prop where
  inside : ∀ x y, H x y → x ∈ S ∧ y ∈ S
  cross : ∀ x y, H x y → color x ≠ color y
  reverse : ∀ x y, H x y → H y x

variable {color : V → Bool}

theorem matching_of_cover_bound (g : Supported H S color)
    (bound : ∀ C, Cover H C → k ≤ C.card) : ∃ l, IsMatching H l ∧ k ≤ l.length := by
  classical
  let L := S.filter fun x => color x = false
  let R := S.filter fun x => color x = true
  have lr : Disjoint L R := disjoint_left.mpr fun _ hx hy =>
    Bool.false_ne_true ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have oriented : ∀ C : Finset V,
      (∀ x ∈ L, ∀ y ∈ R, H x y → x ∈ C ∨ y ∈ C) → k ≤ C.card := by
    intro C hc
    apply bound
    intro x y h
    obtain ⟨hx,hy⟩ := g.inside x y h
    have ne := g.cross x y h
    cases a : color x <;> cases b : color y
    · exact (ne (a.trans b.symm)).elim
    · exact hc x (mem_filter.mpr ⟨hx,a⟩) y (mem_filter.mpr ⟨hy,b⟩) h
    · exact (hc y (mem_filter.mpr ⟨hy,b⟩) x (mem_filter.mpr ⟨hx,a⟩) (g.reverse x y h)).symm
    · exact (ne (a.trans b.symm)).elim
  have hk := oriented L (fun _ hx _ _ _ => Or.inl hx)
  obtain ⟨f,hf,he⟩ := padded oriented
  obtain ⟨l,hm,hlen,_⟩ := extract lr f hf he univ
  have hd := card_le_univ (univ.image f).toRight
  rw [Fintype.card_fin] at hd
  rw [card_univ,Fintype.card_coe] at hlen
  exact ⟨l,hm,by omega⟩

theorem independent_bound (g : Supported H S color) {l : List (V × V)}
    (hm : IsMatching H l) (ht : T ⊆ S) (hi : Independent H T) :
    T.card + l.length ≤ S.card := by
  classical
  have cov : Cover H (S \ T) := by
    intro x y h
    obtain ⟨hx,hy⟩ := g.inside x y h
    by_cases tx : x ∈ T
    · exact Or.inr (mem_sdiff.mpr ⟨hy,fun ty => hi x tx y ty h⟩)
    · exact Or.inl (mem_sdiff.mpr ⟨hx,tx⟩)
  have := matching_le_cover hm cov
  have := card_sdiff_add_card_eq_card ht
  omega

/-- König duality with witnesses: complement a smallest cover inside S. -/
theorem konig (g : Supported H S color) :
    ∃ ν C T, Maximum H ν ∧ C ⊆ S ∧ Cover H C ∧ C.card = ν ∧
      T ⊆ S ∧ Independent H T ∧ T.card + ν = S.card ∧
      ∀ U ⊆ S, Independent H U → U.card ≤ T.card := by
  classical
  let covers := S.powerset.filter (Cover H)
  have hn : covers.Nonempty := ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl S),
    fun x y h => Or.inl (g.inside x y h).1⟩⟩
  obtain ⟨C,hc,hmin⟩ := exists_min_image covers Finset.card hn
  obtain ⟨hs,hcov⟩ := mem_filter.mp hc
  have sub := mem_powerset.mp hs
  have bound : ∀ B, Cover H B → C.card ≤ B.card := by
    intro B hb
    refine (hmin (B ∩ S) (mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,?_⟩)).trans
      (card_le_card inter_subset_left)
    intro x y h
    obtain ⟨hx,hy⟩ := g.inside x y h
    exact (hb x y h).imp (fun a => mem_inter.mpr ⟨a,hx⟩) (fun a => mem_inter.mpr ⟨a,hy⟩)
  obtain ⟨l,hm,hl⟩ := matching_of_cover_bound g bound
  have eq := le_antisymm (matching_le_cover hm hcov) hl
  have size := card_sdiff_add_card_eq_card sub
  refine ⟨C.card,C,S \ C,⟨⟨l,hm,eq⟩,fun _ h => matching_le_cover h hcov⟩,
    sub,hcov,rfl,sdiff_subset,?_,size,?_⟩
  · intro x hx y hy h
    exact (hcov x y h).elim (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).2
  · intro U hu hi
    have := independent_bound g hm hu hi
    omega

theorem largest_independent (g : Supported H S color) (hs : S.card = M + k)
    (hm : Maximum H (k + r)) :
    ∃ T ⊆ S, Independent H T ∧ T.card + r = M ∧
      ∀ U ⊆ S, Independent H U → U.card ≤ T.card := by
  obtain ⟨ν,_,T,hν,_,_,_,ht,hi,hsize,hmax⟩ := konig g
  obtain ⟨l,hl,el⟩ := hm.1
  obtain ⟨p,hp,ep⟩ := hν.1
  have := hm.2 p hp
  have := hν.2 l hl
  exact ⟨T,ht,hi,by omega,hmax⟩

theorem maximum_iff_independent_half (g : Supported H S color) (hs : S.card = M + k)
    (lower : ∃ l, IsMatching H l ∧ k ≤ l.length) :
    Maximum H k ↔ ∃ T ⊆ S, Independent H T ∧ T.card = M := by
  constructor
  · intro hm
    obtain ⟨T,ht,hi,eq,_⟩ := largest_independent (r := 0) g hs hm
    exact ⟨T,ht,hi,eq⟩
  · rintro ⟨T,ht,hi,eq⟩
    have upper : ∀ l, IsMatching H l → l.length ≤ k := by
      intro l hl
      have := independent_bound g hl ht hi
      omega
    obtain ⟨l,hl,lo⟩ := lower
    exact ⟨⟨l,hl,le_antisymm (upper l hl) lo⟩,upper⟩

section Cube
open Parity (Vertex parity parity_flip)
open SignedCube (signed energy signed_ne_zero_iff signed_isSymm cube_matching)
variable {n : ℕ} (w : Fin n → ℝ) (S : Finset (Vertex n))

theorem cube_supported : Supported (Perfect.Heavy (signed w) S (energy w)) S parity := by
  refine ⟨fun _ _ h => ⟨h.1,h.2.1⟩,?_,?_⟩
  · intro x y h
    obtain ⟨i,rfl,_⟩ := (signed_ne_zero_iff w x y).mp h.2.2.1
    rw [parity_flip]
    cases parity x <;> decide
  · rintro x y ⟨hx,hy,hxy,hprod⟩
    exact ⟨hy,hx,by rw [(signed_isSymm w).apply x y]; exact hxy,
      by rw [mul_comm]; exact hprod⟩

/-- The avoiding perfect matching sends an independent subset of S into its
complement in the whole cube. Thus the König witness gives the lower bound
without assuming a matching of size k. -/
theorem cube_lower (hw : ∃ i, 0 < w i) (hM : 2 ^ n = 2 * M) (hs : S.card = M + k) :
    ∃ l, IsMatching (Perfect.Heavy (signed w) S (energy w)) l ∧ k ≤ l.length := by
  obtain ⟨p,_,heavy,_,_⟩ := cube_matching w hw S hM hs
  obtain ⟨ν,_,T,hν,_,_,_,ht,hi,size,_⟩ := konig (cube_supported w S)
  have inj : T.card ≤ Tᶜ.card := by
    refine card_le_card_of_injOn p ?_ p.injective.injOn
    intro x hx
    exact mem_compl.mpr fun hy => hi x hx (p x) hy (heavy x (ht hx) (ht hy))
  have total := card_add_card_compl T
  have card : Fintype.card (Vertex n) = 2 * M := by simpa [Vertex] using hM
  obtain ⟨l,hl,el⟩ := hν.1
  exact ⟨l,hl,by omega⟩

/-- WHII §2, first assertion of the equality-certificate proposition.
The degrees in every independence test are computed in S, never in T. -/
theorem cube_largest_independent (hs : S.card = 2 ^ (n - 1) + k)
    (hm : Maximum (Perfect.Heavy (signed w) S (energy w)) (k + r)) :
    ∃ T ⊆ S, Independent (Perfect.Heavy (signed w) S (energy w)) T ∧
      T.card + r = 2 ^ (n - 1) ∧
      ∀ U ⊆ S, Independent (Perfect.Heavy (signed w) S (energy w)) U → U.card ≤ T.card :=
  largest_independent (cube_supported w S) hs hm

/-- At nonnegative weights with a positive direction, extremality is exactly
the existence of an independent half, including the case k = 0.
Perfect.degree uses absolute weights, so no sign restriction is needed on
the remaining directions. -/
theorem cube_maximum_iff_independent_half (hw : ∃ i, 0 < w i)
    (hs : S.card = 2 ^ (n - 1) + k) :
    Maximum (Perfect.Heavy (signed w) S (energy w)) k ↔
      ∃ T ⊆ S, Independent (Perfect.Heavy (signed w) S (energy w)) T ∧
        T.card = 2 ^ (n - 1) := by
  have hn : 0 < n := by obtain ⟨i,_⟩ := hw; exact Nat.zero_lt_of_lt i.isLt
  have hM : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hn]
  exact maximum_iff_independent_half (cube_supported w S) hs (cube_lower w S hw hM hs)
end Cube

section Columns
open Sharp (Column Point Adj occ)
variable {α : Type} {m : ℕ}

/-- The generic list convention agrees with RealMatching, including lists
whose orientations are mixed. -/
theorem matching_iff (G : (α × Bool) → (α × Bool) → Prop) (l : List (Edge α)) :
    IsMatching G l ↔ Matching (fun e => G e.1 e.2) l := by
  have eq : endpoints l = ends l := by
    induction l with
    | nil => rfl
    | cons e l ih => cases e; simp [endpoints,ends,ih]
  simp only [IsMatching,Matching,eq]

theorem maximum_iff (G : Point m → Point m → Prop) :
    Maximum G k ↔ Sharp.Maximum (fun e => G e.1 e.2) k := by
  simp only [Maximum,Sharp.Maximum,matching_iff]

variable (W e : ℝ) (S : Finset (Point m)) (side : Column m → Bool → ℝ)

theorem column_supported : Supported (Heavy W e (occ S) side Adj) S
    (fun p => p.1.2 ^^ p.2) := by
  refine ⟨?_,?_,?_⟩
  · intro x y h
    exact ⟨of_decide_eq_true h.1,of_decide_eq_true h.2.1⟩
  · rintro ⟨c,t⟩ ⟨d,u⟩ ⟨_,_,had,_⟩
    simp only [Adj] at had ⊢
    rcases had with ⟨rfl,ne⟩ | ⟨rfl,ne,_⟩
    · cases t <;> cases u <;> simp_all
    · cases t <;> simp_all
  · rintro x y ⟨hx,hy,had,prod⟩
    refine ⟨hy,hx,?_,by rw [mul_comm (deg W (occ S) side y.1 y.2)]; exact prod⟩
    rcases had with ⟨a,b⟩ | ⟨a,b,c⟩
    · exact Or.inl ⟨a.symm,b.symm⟩
    · exact Or.inr ⟨a.symm,b.symm,c.symm⟩

/-- For the abstract side-degree model the lower bound is explicit: arbitrary
side data need not come from a cube. The signed-cube theorem above proves it. -/
theorem heavy_maximum_iff_independent_half (hs : S.card = Fintype.card (Column m) + k)
    (lower : ∃ l, Matching (fun f => Heavy W e (occ S) side Adj f.1 f.2) l ∧ k ≤ l.length) :
    Sharp.Maximum (fun f => Heavy W e (occ S) side Adj f.1 f.2) k ↔
      ∃ T ⊆ S, Independent (Heavy W e (occ S) side Adj) T ∧ T.card = Fintype.card (Column m) := by
  obtain ⟨l,hl,lo⟩ := lower
  exact (maximum_iff (Heavy W e (occ S) side Adj)).symm.trans
    (maximum_iff_independent_half (column_supported W e S side) hs
      ⟨l,(matching_iff _ l).mpr hl,lo⟩)
end Columns

#print axioms konig
#print axioms cube_largest_independent
#print axioms cube_maximum_iff_independent_half
#print axioms heavy_maximum_iff_independent_half
end WHII.EqualityCore
