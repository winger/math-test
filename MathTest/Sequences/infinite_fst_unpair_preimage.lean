import Mathlib

open Set

theorem infinite_fst_unpair_preimage (m : ℕ) :
    Set.Infinite {t : ℕ | (Nat.unpair t).1 = m} := by
  classical
  -- Consider the map g k := Nat.pair m k
  let g : ℕ → ℕ := fun k => Nat.pair m k
  have hginj : Function.Injective g := by
    intro k₁ k₂ h
    have h' : Nat.unpair (g k₁) = Nat.unpair (g k₂) := congrArg Nat.unpair h
    -- Compare second coordinates
    have : Prod.snd (Nat.unpair (g k₁)) = Prod.snd (Nat.unpair (g k₂)) := congrArg Prod.snd h'
    simpa [g, Nat.unpair_pair] using this
  -- The image of g lies in the target set
  have himage : ∀ k, g k ∈ {t : ℕ | (Nat.unpair t).1 = m} := by
    intro k
    -- By unpair_pair, the first coordinate of unpair (pair m k) is m
    simpa [g, Set.mem_setOf_eq, Nat.unpair_pair] using
      congrArg Prod.fst (Nat.unpair_pair m k)
  -- An injective map from an infinite type into a set yields an infinite set
  exact Set.infinite_of_injective_forall_mem hginj himage
