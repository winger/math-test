import Mathlib
import MathTest.Sequences.Definitions

noncomputable section

theorem s_seq_eq_on_fiber (n t : ℕ) (h : (Nat.unpair t).1 = n) :
    s_seq t = ((Encodable.decode (α := ℚ × ℚ) n).getD (0, 0)).1
              + ((Encodable.decode (α := ℚ × ℚ) n).getD (0, 0)).2 * (t : ℚ) := by
  simp [s_seq, h]
