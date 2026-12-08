import MertensRH.EndToEndClosures
import Conjectures.NegMoments.ExpsumRationalAndArcClosure

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Author: nap (CappuChira, PR #2).
End-to-end interface-free closures for the reduced rational and major-arc
exponential sum bounds under `DirichletGRH`:
- Reduced rational frequencies `|T_g(x, a/q)|` (both the sharpened
  `X (log(2q))^{1/4}` factor and the `X^{5/4}` manuscript corollary).
- Major-arc exponential sums `|T_g(x, a/q + β)|` for `q ≤ J = ⌊√x / log x⌋`
  and `|β| ≤ 1 / (q J)` (both the sharpened secondary exponent `1/2 + 3/100 + ε`
  and the `1/2 + 7/200 + ε` manuscript corollary).

(The short-interval all-frequency exponential sum bounds are independently
exported in `MertensRH.ShortIntervalExpsum`.)
-/

namespace MertensRH
open Finset

/-- Theorem 1.7 (Dirichlet GRH, sharpened): reduced rational exponential sum bound
`|T_g(x, a/q)| ≪ √(qx) min(exp(C √X / log X), X (log(2q))^{1/4} exp(C X / log(2q)))`
for all `q ≥ 1` and coprime `a : ℤ`. -/
theorem thm1_7_expsum_rational_grh (hGRH : DirichletGRH) :
    ∃ C K x0 : ℝ, 0 < C ∧ 0 < K ∧ Real.exp 2 ≤ x0 ∧
      ∀ x : ℝ, x0 ≤ x → ∀ (q : ℕ) (a : ℤ), 1 ≤ q → Nat.Coprime a.natAbs q →
        let X : ℝ := Real.log x
        let fac : ℝ := min (Real.exp (C * Real.sqrt X / Real.log X))
          (X * (Real.log (2 * (q : ℝ))) ^ (1 / 4 : ℝ) * Real.exp (C * X / Real.log (2 * (q : ℝ))))
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((ArithmeticFunction.moebius n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * ((a : ℝ) / (q : ℝ)) : ℝ) : ℂ))‖ ≤
          K * Real.sqrt ((q : ℝ) * x) * fac ∧
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((ArithmeticFunction.liouville n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * ((a : ℝ) / (q : ℝ)) : ℝ) : ℂ))‖ ≤
          K * Real.sqrt ((q : ℝ) * x) * fac :=
  (Conjectures.NegMoments.ExpsumRationalAndArcClosure hGRH).1

/-- Theorem 1.7 (Dirichlet GRH, manuscript `X^{5/4}` form): reduced rational exponential
sum bound `|T_g(x, a/q)| ≪ √(qx) min(exp(C √X / log X), X^{5/4} exp(C X / log(2q)))`. -/
theorem thm1_7_expsum_rational_grh_five_fourths (hGRH : DirichletGRH) :
    ∃ C K x0 : ℝ, 0 < C ∧ 0 < K ∧ Real.exp 2 ≤ x0 ∧
      ∀ x : ℝ, x0 ≤ x → ∀ (q : ℕ) (a : ℤ), 1 ≤ q → Nat.Coprime a.natAbs q →
        let X : ℝ := Real.log x
        let fac : ℝ := min (Real.exp (C * Real.sqrt X / Real.log X))
          (X ^ (5 / 4 : ℝ) * Real.exp (C * X / Real.log (2 * (q : ℝ))))
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((ArithmeticFunction.moebius n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * ((a : ℝ) / (q : ℝ)) : ℝ) : ℂ))‖ ≤
          K * Real.sqrt ((q : ℝ) * x) * fac ∧
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((ArithmeticFunction.liouville n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * ((a : ℝ) / (q : ℝ)) : ℝ) : ℂ))‖ ≤
          K * Real.sqrt ((q : ℝ) * x) * fac :=
  (Conjectures.NegMoments.ExpsumRationalAndArcClosure hGRH).2.1

/-- Theorem 1.7 (Dirichlet GRH, sharpened secondary exponent `1/2 + 3/100 + ε`):
major-arc exponential sum bound for `q ≤ J = ⌊√x / log x⌋` and `|β| ≤ 1 / (q J)`. -/
theorem thm1_7_expsum_major_arc_grh (hGRH : DirichletGRH) (ε : ℝ) (hε : 0 < ε) :
    ∃ C x0 : ℝ, 0 < C ∧ Real.exp 2 ≤ x0 ∧
      ∀ x β : ℝ, x0 ≤ x → ∀ (q : ℕ) (a : ℤ), 1 ≤ q →
        let X : ℝ := Real.log x
        let J : ℕ := ⌊Real.sqrt x / X⌋₊
        q ≤ J → Nat.Coprime a.natAbs q → |β| ≤ 1 / ((q : ℝ) * (J : ℝ)) →
        let α : ℝ := (a : ℝ) / (q : ℝ) + β
        let rhs : ℝ := Real.sqrt ((q : ℝ) * x) * X ^ (1 / 4 : ℝ) *
          (Real.sqrt (1 + x * |β|) + X) + x ^ ((1 / 2 : ℝ) + 3 / 100 + ε)
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((ArithmeticFunction.moebius n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤ C * rhs ∧
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((ArithmeticFunction.liouville n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤ C * rhs :=
  (Conjectures.NegMoments.ExpsumRationalAndArcClosure hGRH).2.2.1 ε hε

/-- Theorem 1.7 (Dirichlet GRH, manuscript secondary exponent `1/2 + 7/200 + ε`):
major-arc exponential sum bound for `q ≤ J = ⌊√x / log x⌋` and `|β| ≤ 1 / (q J)`. -/
theorem thm1_7_expsum_major_arc_grh_seven_200 (hGRH : DirichletGRH) (ε : ℝ) (hε : 0 < ε) :
    ∃ C x0 : ℝ, 0 < C ∧ Real.exp 2 ≤ x0 ∧
      ∀ x β : ℝ, x0 ≤ x → ∀ (q : ℕ) (a : ℤ), 1 ≤ q →
        let X : ℝ := Real.log x
        let J : ℕ := ⌊Real.sqrt x / X⌋₊
        q ≤ J → Nat.Coprime a.natAbs q → |β| ≤ 1 / ((q : ℝ) * (J : ℝ)) →
        let α : ℝ := (a : ℝ) / (q : ℝ) + β
        let rhs : ℝ := Real.sqrt ((q : ℝ) * x) * X ^ (1 / 4 : ℝ) *
          (Real.sqrt (1 + x * |β|) + X) + x ^ ((1 / 2 : ℝ) + 7 / 200 + ε)
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((ArithmeticFunction.moebius n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤ C * rhs ∧
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((ArithmeticFunction.liouville n : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))‖ ≤ C * rhs :=
  (Conjectures.NegMoments.ExpsumRationalAndArcClosure hGRH).2.2.2 ε hε

end MertensRH
