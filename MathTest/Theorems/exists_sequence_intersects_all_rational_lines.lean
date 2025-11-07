import Mathlib

namespace MathTest

theorem exists_sequence_intersects_all_rational_lines :
    ∃ s : ℕ → ℚ, ∀ a d : ℚ, ∃ t : ℕ, s t = a + d * (t : ℚ) := by
  classical
  let s : ℕ → ℚ := fun t =>
    match Encodable.decode (α := ℚ × ℚ) t with
    | some p => p.1 + p.2 * (t : ℚ)
    | none => 0
  refine ⟨s, ?_⟩
  intro a d
  refine ⟨Encodable.encode (a, d), ?_⟩
  simp [s, Encodable.encodek (α := ℚ × ℚ) (a, d)]

end MathTest

