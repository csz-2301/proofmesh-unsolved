import Mathlib

-- The ProofMesh micro-node statement
--   ∀ x P : ℕ, IsSquare (x ^ 2 * P) ↔ IsSquare P
-- is FALSE: IsSquare 0 holds (witness r = 0), while IsSquare 2 fails
-- (r * r = 2 has no natural solution). Counterexample: x = 0, P = 2.
example : Not (∀ x P : ℕ, IsSquare (x ^ 2 * P) ↔ IsSquare P) := by
  intro h
  have key := h 0 2
  rw [show (0 : ℕ) ^ 2 * 2 = 0 by norm_num] at key
  have h0 : IsSquare (0 : ℕ) := ⟨0, by norm_num⟩
  have h2 : Not (IsSquare (2 : ℕ)) := by
    rintro ⟨r, hr⟩
    by_cases h' : r ≤ 1
    · nlinarith
    · nlinarith
  exact h2 (key.mp h0)
