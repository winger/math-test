import Mathlib

noncomputable section

/-- Decode a pair of rationals from its natural number code, defaulting to `(0, 0)` if decoding fails. -/
def qpair_of_code (n : ℕ) : ℚ × ℚ :=
  (Encodable.decode (α := ℚ × ℚ) n).getD (0, 0)

/-- The sequence obtained by evaluating the decoded affine function corresponding to the first coordinate of `Nat.unpair t` at `t`. -/
def s_seq (t : ℕ) : ℚ :=
  ((Encodable.decode (α := ℚ × ℚ) (Nat.unpair t).1).getD (0, 0)).1
    + ((Encodable.decode (α := ℚ × ℚ) (Nat.unpair t).1).getD (0, 0)).2 * (t : ℚ)
