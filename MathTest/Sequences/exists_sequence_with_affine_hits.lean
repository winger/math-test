import Mathlib
import MathTest.Sequences.Definitions
import MathTest.Sequences.infinite_hits_for_code

noncomputable section

theorem exists_sequence_with_affine_hits :
    ∃ s : ℕ → ℚ, ∀ a d : ℚ, Set.Infinite { t : ℕ | s t = a + d * (t : ℚ) } := by
  classical
  refine ⟨s_seq, ?_⟩
  intro a d
  have h := infinite_hits_for_code (Encodable.encode (a, d))
  -- simplify the decoded pair to (a, d)
  simpa [Encodable.encodek] using h
