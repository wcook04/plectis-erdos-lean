module

public import ErdosProblems.Erdos1049.PaperR17.SourceConsumers

/-!
# Rational approximation to Lambert values at powers of a rational base

Let $L(x)=\sum_{n\ge1}1/(x^n-1)$ for $x>1$. For $a>b>0$ put
$\theta=\log b/\log a$. The exact constant $\theta^*=C_0/C_1$ is defined below
using Zudilin's thirteen intervals. It is approximately $0.40568302$.

This is the uniform measure corollary in Will Cook's *Zudilin's Forms at Rational
Bases and the Exact Normalised Hankel Order*. The proof evaluates the integer
forms at each pair of powers separately. It works without a coprimality hypothesis.
It covers powers of $31/4$ and leaves $3/2$ outside the region.
-/

@[expose] public section

namespace Erdos1049

namespace RationalBaseContour

open scoped BigOperators

noncomputable def paperLambert (x : ℝ) : ℝ :=
  ∑' n : ℕ, 1 / (x ^ (n + 1) - 1)

noncomputable def trigammaSeries (x : ℝ) : ℝ :=
  ∑' k : ℕ, 1 / ((k : ℝ) + x) ^ 2

noncomputable def zudilinJTerm (u v : ℝ) : ℝ :=
  trigammaSeries u - trigammaSeries v

noncomputable def zudilinJ : ℝ :=
  zudilinJTerm (1 / 14) (1 / 12) + zudilinJTerm (1 / 7) (1 / 6) +
    zudilinJTerm (3 / 14) (1 / 4) + zudilinJTerm (2 / 7) (1 / 3) +
    zudilinJTerm (5 / 14) (2 / 5) + zudilinJTerm (3 / 7) (7 / 15) +
    zudilinJTerm (1 / 2) (8 / 15) + zudilinJTerm (4 / 7) (3 / 5) +
    zudilinJTerm (9 / 14) (2 / 3) + zudilinJTerm (5 / 7) (11 / 15) +
    zudilinJTerm (11 / 14) (4 / 5) + zudilinJTerm (6 / 7) (13 / 15) +
    zudilinJTerm (13 / 14) (14 / 15)

noncomputable def zudilinC1 : ℝ := 1091 / 2
noncomputable def zudilinC0 : ℝ := 266 - 3 / Real.pi ^ 2 * (225 - zudilinJ)
noncomputable def zudilinContour : ℝ := zudilinC0 / zudilinC1

def ZudilinContourRegion (a b : ℕ) : Prop :=
  Real.log b / Real.log a < zudilinContour

/-- Numerator-denominator pairs satisfying a strict error bound. No reduction is required. -/
def approximationPairs (ξ ν : ℝ) : Set (ℤ × ℕ) :=
  {r | 0 < r.2 ∧ |ξ - (r.1 : ℝ) / (r.2 : ℝ)| < (r.2 : ℝ) ^ (-ν)}

noncomputable def rationalBaseMeasureBound (a b : ℕ) : ℝ :=
  (1 - Real.log b / Real.log a) /
    (zudilinContour - Real.log b / Real.log a)

end RationalBaseContour

open RationalBaseContour

/-- When $\theta<\theta^*$, each $L((a/b)^r)$ with $r>0$ is irrational.
For every $\nu>(1-\theta)/(\theta^*-\theta)$, only finitely many pairs
of integers $p,q$ with $q>0$ satisfy $|L((a/b)^r)-p/q|<q^{-\nu}$.
This bounds the irrationality exponent even when fractions need not be reduced.
The finite exceptional set may depend on both $r$ and $\nu$. -/
theorem erdos_1049.variants.rational_base_contour_measure
    (a b : ℕ) (hb : 0 < b) (hab : b < a)
    (hregion : ZudilinContourRegion a b) :
    ∀ r : ℕ, 0 < r →
      Irrational (paperLambert (((a : ℝ) / b) ^ r)) ∧
      ∀ ν : ℝ, rationalBaseMeasureBound a b < ν →
        (approximationPairs (paperLambert (((a : ℝ) / b) ^ r)) ν).Finite := by
  intro r hr
  have hp := ErdosProblems.Erdos1049.zudilinContourRegion_pow a b r hr hregion
  have hb' : 0 < b ^ r := Nat.pow_pos hb
  have hab' := Nat.pow_lt_pow_left hab hr.ne'
  constructor
  · have hi := ErdosProblems.Erdos1049.PaperR17.rational_base_region
      (a ^ r) (b ^ r) hb' hab' hp
    rw [Nat.cast_pow, Nat.cast_pow, ← div_pow] at hi
    exact hi
  · intro ν hν
    have hu := ErdosProblems.Erdos1049.PaperR17.rational_base_approximation_upper
      (a ^ r) (b ^ r) hb' hab' hp
    rw [ErdosProblems.Erdos1049.PaperR10.rationalBaseMeasureBound_pow a b r hr,
      Nat.cast_pow, Nat.cast_pow, ← div_pow] at hu
    exact ErdosProblems.Erdos1049.PaperR11.finite_pairs_of_exponentUpper hu hν

#print axioms erdos_1049.variants.rational_base_contour_measure

end Erdos1049
