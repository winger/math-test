import Mathlib
import MathTest.Sequences.Definitions
import MathTest.Sequences.infinite_fst_unpair_preimage
import MathTest.Sequences.s_seq_eq_on_fiber

noncomputable section

theorem infinite_hits_for_code (n : ℕ) : Set.Infinite { t : ℕ |
  s_seq t = ((Encodable.decode (α := ℚ × ℚ) n).getD (0, 0)).1
           + ((Encodable.decode (α := ℚ × ℚ) n).getD (0, 0)).2 * (t : ℚ) } := by
  classical
  -- Let T := {t | (Nat.unpair t).1 = n}. T is infinite
  have hTinf : Set.Infinite {t : ℕ | (Nat.unpair t).1 = n} :=
    infinite_fst_unpair_preimage n
  -- Show T ⊆ target set using s_seq_eq_on_fiber
  have hsubset : {t : ℕ | (Nat.unpair t).1 = n} ⊆
      {t : ℕ |
        s_seq t = ((Encodable.decode (α := ℚ × ℚ) n).getD (0, 0)).1
          + ((Encodable.decode (α := ℚ × ℚ) n).getD (0, 0)).2 * (t : ℚ)} := by
    intro t ht
    exact s_seq_eq_on_fiber n t ht
  -- Conclude by monotonicity of infinitude under supersets
  exact hTinf.mono hsubset
