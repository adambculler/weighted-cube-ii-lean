import Mathlib
noncomputable section
namespace WHII
variable {α : Type}
abbrev Edge (α : Type) := (α × Bool) × (α × Bool)
def ends : List (Edge α) → List (α × Bool)
| [] => []
| (x,y)::t => x::y::ends t
def vertical : List α → List (Edge α)
| [] => []
| x::t => ((x,false),(x,true))::vertical t
@[simp] theorem ends_length (l : List (Edge α)) : (ends l).length = 2*l.length := by
  induction l with
  | nil => rfl
  | cons e l ih => cases e; simp [ends, ih]; omega
@[simp] theorem vert_length (l : List α) : (vertical l).length = l.length := by
  induction l <;> simp_all [vertical]
@[simp] theorem in_vert (v : α × Bool) (l : List α) : v ∈ ends (vertical l) ↔ v.1 ∈ l := by
  induction l with
  | nil => simp [vertical, ends]
  | cons a l ih =>
    simp only [vertical, ends, List.mem_cons, ih]
    rcases v with ⟨x,b⟩; cases b <;> simp
 theorem disjoint_vert (l : List α) (h : l.Nodup) : (ends (vertical l)).Nodup := by
  induction l with
  | nil => simp [vertical, ends]
  | cons a l ih =>
    rw [List.nodup_cons] at h
    simp [vertical, ends, h.1, ih h.2]
def Matching (H : Edge α → Prop) (l : List (Edge α)) := (ends l).Nodup ∧ ∀ e ∈ l, H e
theorem exact_matching (A : List α) (ha : A.Nodup) (H : Edge α → Prop)
    (lower : ∀ x ∈ A, H ((x,false),(x,true)))
    (upper : ∀ e, H e → e.1.1 ∈ A ∧ e.2.1 ∈ A) :
    (∃ l, Matching H l ∧ l.length = A.length) ∧ (∀ l, Matching H l → l.length ≤ A.length) := by
  constructor
  · refine ⟨vertical A, ⟨disjoint_vert A ha, ?_⟩, vert_length A⟩
    clear ha upper
    induction A with
    | nil => simp [vertical]
    | cons x A ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | h
      · exact lower x (by simp)
      · exact ih (fun y hy => lower y (by simp [hy])) e h
  · intro l hl
    obtain ⟨nd,good⟩ := hl
    have sub : ends l ⊆ ends (vertical A) := by
      clear nd
      induction l with
      | nil => simp [ends]
      | cons e l ih =>
        rcases e with ⟨x,y⟩
        have h := upper (x,y) (good _ (by simp))
        intro v hv
        simp only [ends, List.mem_cons] at hv
        rcases hv with rfl | rfl | hv
        · exact (in_vert _ _).mpr h.1
        · exact (in_vert _ _).mpr h.2
        · exact ih (fun e he => good e (by simp [he])) hv
    have hh := nd.length_le_of_subset sub
    simp only [ends_length,vert_length] at hh
    omega
#print axioms exact_matching
end WHII
namespace WHII
variable {α : Type}

def deg (W : ℝ) (S : α → Bool → Bool) (side : α → Bool → ℝ) (x : α) (t : Bool) :=
  (if S x (!t) then W else 0) + side x t

def Active (S : α → Bool → Bool) (side : α → Bool → ℝ) (x : α) :=
  S x false = true ∧ S x true = true ∧ (0 < side x false ∨ 0 < side x true)

def Heavy (W e : ℝ) (S : α → Bool → Bool) (side : α → Bool → ℝ)
    (adj : α → α → Prop) (p q : α × Bool) :=
  S p.1 p.2 = true ∧ S q.1 q.2 = true ∧
  ((p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (p.2 = q.2 ∧ adj p.1 q.1)) ∧
  W*W+e ≤ deg W S side p.1 p.2 * deg W S side q.1 q.2

theorem endpoint {W e b : ℝ} (hW : 0 ≤ W) (he : 0 < e) (hb : b*(W+b) < W*W+e)
    (S : α → Bool → Bool) (side : α → Bool → ℝ) (adj : α → α → Prop)
    (nn : ∀ x t, 0 ≤ side x t) (bd : ∀ x t, side x t ≤ b)
    (pos : ∀ x y t, adj x y → S y t = true → 0 < side x t)
    (p q : α × Bool) (h : Heavy W e S side adj p q) : Active S side p.1 := by
  obtain ⟨x,t⟩ := p
  obtain ⟨y,u⟩ := q
  rcases h with ⟨ht,hu,had,hprod⟩
  simp only at ht hu had hprod ⊢
  have partner : S x (!t) = true := by
    apply Classical.byContradiction
    intro hnot
    have l : deg W S side x t ≤ b := by simpa [deg,hnot] using bd x t
    have r : deg W S side y u ≤ W+b := by
      unfold deg
      exact add_le_add (by split <;> linarith) (bd y u)
    have hn : 0 ≤ deg W S side y u := by unfold deg; split <;> linarith [nn y u]
    exact (not_lt_of_ge hprod) (lt_of_le_of_lt (mul_le_mul l r hn ((nn x t).trans (bd x t))) hb)
  have pair : S x false = true ∧ S x true = true := by cases t <;> simp_all
  refine ⟨pair.1,pair.2,?_⟩
  apply Classical.byContradiction
  intro hz
  push Not at hz
  have z0 : side x false = 0 := le_antisymm hz.1 (nn _ _)
  have z1 : side x true = 0 := le_antisymm hz.2 (nn _ _)
  rcases had with ⟨rfl,_⟩ | ⟨rfl,ha⟩
  · have dx : ∀ v, deg W S side x v = W := by
      intro v; cases v <;> simp [deg,pair.1,pair.2,z0,z1]
    rw [dx,dx] at hprod
    linarith
  · have good := pos x y t ha hu
    cases t <;> simp_all

theorem dominant_matching {W e b a : ℝ} (hW : 0 ≤ W) (he : 0 < e) (hb : b*(W+b) < W*W+e)
    (hw : e ≤ W*a) (S : α → Bool → Bool) (side : α → Bool → ℝ) (adj : α → α → Prop)
    (sym : ∀ x y, adj x y → adj y x) (nn : ∀ x t, 0 ≤ side x t) (bd : ∀ x t, side x t ≤ b)
    (mn : ∀ x t, 0 < side x t → a ≤ side x t)
    (pos : ∀ x y t, adj x y → S y t = true → 0 < side x t)
    (A : List α) (ha : A.Nodup) (mem : ∀ x, x ∈ A ↔ Active S side x) :
    (∃ l, Matching (fun f => Heavy W e S side adj f.1 f.2) l ∧ l.length = A.length) ∧
    (∀ l, Matching (fun f => Heavy W e S side adj f.1 f.2) l → l.length ≤ A.length) := by
  apply exact_matching A ha
  · intro x hx
    obtain ⟨hf,ht,hp⟩ := (mem x).mp hx
    refine ⟨hf,ht,Or.inl ⟨rfl,by simp⟩,?_⟩
    simp only [deg,Bool.not_false,Bool.not_true,hf,ht,ite_true]
    have hp0 := nn x false
    have hp1 := nn x true
    rcases hp with h | h
    · nlinarith [mul_le_mul_of_nonneg_left (mn x false h) hW]
    · nlinarith [mul_le_mul_of_nonneg_left (mn x true h) hW]
  · intro f h
    have rev : Heavy W e S side adj f.2 f.1 := by
      rcases h with ⟨h1,h2,hh,hm⟩
      refine ⟨h2,h1,?_,by rw [mul_comm (deg W S side f.2.1 f.2.2)]; exact hm⟩
      rcases hh with ⟨h3,h4⟩ | ⟨h3,h4⟩
      · exact Or.inl ⟨h3.symm,Ne.symm h4⟩
      · exact Or.inr ⟨h3.symm,sym _ _ h4⟩
    exact ⟨(mem _).mpr (endpoint hW he hb S side adj nn bd pos _ _ h),
           (mem _).mpr (endpoint hW he hb S side adj nn bd pos _ _ rev)⟩
#print axioms dominant_matching
end WHII