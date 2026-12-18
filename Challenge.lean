module

public import Mathlib

public section

namespace Erdos249

/-- For every modulus m ≥ 3 and base B ≥ 2, the constant 1 and all series
with digits φ(n) reduced modulo m in bases B^d for positive d are linearly
independent over the rationals. Index zero denotes the constant. -/
theorem erdos_249.variants.least_residue_dilation_independence
    (m B : ℕ) (hm : 3 ≤ m) (hB : 2 ≤ B) :
    LinearIndependent ℚ (fun d : ℕ =>
      if d = 0 then (1 : ℝ) else
        ∑' n : ℕ, ((Nat.totient (n + 1) % m : ℕ) : ℝ) /
          ((B ^ d : ℕ) : ℝ) ^ (n + 1)) := by
  sorry

end Erdos249
