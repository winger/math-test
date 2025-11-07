import Mathlib

theorem rational_sequence_exists :
    ∃ s : Nat → Rat, ∀ a d : Rat, ∃ t : Nat, s t = a + d * t := by
  classical
  obtain ⟨f, hf⟩ := exists_surjective_nat (α := Rat × Rat)
  refine ⟨fun n => (f n).1 + (f n).2 * n, ?_⟩
  intro a d
  obtain ⟨t, ht⟩ := hf ⟨a, d⟩
  refine ⟨t, ?_⟩
  simpa [ht]
