import SignedCube
import Perfect
open Finset Perfect
namespace WHII.SignedCube
open WHII.Parity (Vertex parity parity_flip)
theorem cube_matching {n M k : ℕ} (w : Fin n → ℝ) (hw : ∃ i, 0 < w i)
    (S : Finset (Vertex n)) (hM : 2 ^ n = 2 * M) (hS : S.card = M + k) :
    ∃ p : Equiv.Perm (Vertex n), IsPerfect (signed w) p ∧
    (∀ x ∈ S, p x ∈ S → Heavy (signed w) S (energy w) x (p x)) ∧
    (inside parity p S).card = k + (exterior parity p S).card ∧
    k ≤ (inside parity p S).card := by
  obtain ⟨i, hi⟩ := hw
  have hE : 0 < energy w := sum_pos' (fun j _ => sq_nonneg (w j)) ⟨i, mem_univ _, sq_pos_of_pos hi⟩
  have hb : Bipartite (signed w) parity := by
    intro x y h
    obtain ⟨j, rfl, _⟩ := (signed_ne_zero_iff w x y).mp h
    rw [parity_flip]
    cases parity x <;> decide
  exact heavy_perfect_count (signed w) parity S hE (signed_isSymm w) (signed_sq w) hb (by simpa [Vertex] using hM) hS
end WHII.SignedCube
