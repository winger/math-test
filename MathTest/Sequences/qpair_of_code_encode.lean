import Mathlib
import MathTest.Sequences.Definitions

noncomputable section

theorem qpair_of_code_encode (p : ℚ × ℚ) : qpair_of_code (Encodable.encode p) = p := by
  classical
  simpa [qpair_of_code, Encodable.encodek]
