import MertensRH.ShortIntervalMaster

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Author: Anon.
End-to-end GRH closure of Theorem 1.6 (short-interval exponential sums for both `μ` and `λ`):
1. Fixed exponent `1/2 < φ < 1`, `y = x^φ`:
   `sup_α |T_g(x+y,α) - T_g(x,α)| ≪ √y x^(1/4) exp(C_φ X^((2-2φ)/(3-2φ)) / log X)`.
2. Uniform `√x ≤ y ≤ x`:
   `sup_α |T_g(x+y,α) - T_g(x,α)| ≪ √y x^(1/4) exp(C √X / log X)`.
3. Uniform `o(y)` cancellation for all origins `x` and all frequencies `α ∈ ℝ` down to
   `y ≥ √x exp(A √X / log X)` for any fixed `A > 2C`.
-/
namespace MertensRH
open MeasureTheory Complex Real Set Filter Finset
open scoped Topology

/-- Theorem 1.6 (short-interval fixed-exponent `y = x^φ`, `1/2 < φ < 1`) for both `μ` and `λ`. -/
theorem thm1_6_expsum_short_interval_phi_grh
    (hGRH : DirichletGRH) {φ : ℝ} (hφ1 : 1 / 2 < φ) (hφ2 : φ < 1) :
    ∃ C x0 : ℝ, 0 < C ∧ Real.exp 100 ≤ x0 ∧
      ∀ (x α : ℝ), x0 ≤ x →
        let y : ℝ := x ^ φ
        let X : ℝ := Real.log x
        let E : ℝ := Real.sqrt y * x ^ (1 / 4 : ℝ) *
          Real.exp (C * X ^ ((2 - 2 * φ) / (3 - 2 * φ)) / Real.log X)
        ‖(∑ n ∈ Finset.Icc 1 ⌊x + y⌋₊,
            ((ArithmeticFunction.moebius n : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))) -
         (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            ((ArithmeticFunction.moebius n : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ)))‖ ≤ E ∧
        ‖(∑ n ∈ Finset.Icc 1 ⌊x + y⌋₊,
            ((ArithmeticFunction.liouville n : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))) -
         (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            ((ArithmeticFunction.liouville n : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ)))‖ ≤ E := by
  let τ : ℝ := 1 / (3 - 2 * φ)
  have hτ12 : 1 / 2 ≤ τ := by dsimp [τ]; rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hτ1 : τ < 1 := by dsimp [τ]; rw [div_lt_one (by linarith)]; linarith
  obtain ⟨C_m, x0_m, hC_m, hx0_m, hM⟩ := short_interval_master_bound hGRH hτ12 hτ1 false
  obtain ⟨C_l, x0_l, _hC_l, _hx0_l, hL⟩ := short_interval_master_bound hGRH hτ12 hτ1 true
  let C : ℝ := max C_m C_l + 20
  let x0 : ℝ := max (max x0_m x0_l) (Real.exp ((4 / (1 - τ)) ^ (2 / (1 - τ))))
  refine ⟨C, x0, by positivity, hx0_m.trans ((le_max_left ..).trans (le_max_left ..)), ?_⟩
  intro x α hx y X E
  have hx_m : x0_m ≤ x := ((le_max_left ..).trans (le_max_left ..)).trans hx
  have hx_l : x0_l ≤ x := ((le_max_right ..).trans (le_max_left ..)).trans hx
  have hx_e100 : Real.exp 100 ≤ x := hx0_m.trans hx_m
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 100) hx_e100
  have hx1 : 1 ≤ x := le_trans (by linarith [Real.add_one_le_exp (100 : ℝ)]) hx_e100
  have hX_100 : 100 ≤ X := by have := Real.log_le_log (Real.exp_pos 100) hx_e100; rwa [Real.log_exp] at this
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hy_lo : Real.sqrt x ≤ y := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hx1 hφ1.le
  have hy_hi : y ≤ x := (Real.rpow_le_rpow_of_exponent_le hx1 hφ2.le).trans_eq (Real.rpow_one x)
  have h1mτ : 1 - τ = (2 - 2 * φ) / (3 - 2 * φ) := by dsimp [τ]; field_simp [(show 3 - 2 * φ ≠ 0 by linarith)]; ring
  have hexp_alg : (20 * x ^ (3 / 2 : ℝ) / y) ^ (τ - 1 / 2) ≤ 20 * (Real.sqrt y * x ^ (-(1 / 4 : ℝ))) := by
    have hdiv : x ^ (3 / 2 : ℝ) / y = x ^ (3 / 2 - φ) := by dsimp [y]; rw [← Real.rpow_sub hx_pos]
    rw [mul_div_assoc, hdiv, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hx_pos.le _), ← Real.rpow_mul hx_pos.le]
    have h20 : (20 : ℝ) ^ (τ - 1 / 2) ≤ 20 := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 20)
    have hex : (3 / 2 - φ) * (τ - 1 / 2) = φ / 2 - 1 / 4 := by dsimp [τ]; field_simp [(show 3 - 2 * φ ≠ 0 by linarith)]; ring
    have hpow_eq : x ^ (φ / 2 - 1 / 4) = Real.sqrt y * x ^ (-(1 / 4 : ℝ)) := by
      dsimp [y]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]; congr 1; ring
    rw [hex, hpow_eq]; exact mul_le_mul_of_nonneg_right h20 (by positivity)
  have h21_le : (21 : ℝ) ≤ Real.exp (20 * X ^ ((2 - 2 * φ) / (3 - 2 * φ)) / Real.log X) := by
    have hX_ge : (4 / (1 - τ)) ^ (2 / (1 - τ)) ≤ X := by
      have := Real.log_le_log (Real.exp_pos _) ((le_max_right ..).trans hx); rwa [Real.log_exp] at this
    have h1m : 0 < 1 - τ := by linarith
    have hlog_le : Real.log X ≤ (2 / (1 - τ)) * X ^ ((1 - τ) / 2) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < X) ((1 - τ) / 2))
      rw [Real.log_rpow (by linarith)] at h
      have hm := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 / (1 - τ))
      have heq : 2 / (1 - τ) * (((1 - τ) / 2) * Real.log X) = Real.log X := by field_simp [h1m.ne']
      linarith [hm, heq, show 0 ≤ 2 / (1 - τ) by positivity]
    have hhalf : 4 / (1 - τ) ≤ X ^ ((1 - τ) / 2) := by
      have h1 := Real.rpow_le_rpow (by positivity) hX_ge (by positivity : 0 ≤ (1 - τ) / 2)
      rwa [← Real.rpow_mul (by positivity), show (2 / (1 - τ)) * ((1 - τ) / 2) = 1 by field_simp [h1m.ne'], Real.rpow_one] at h1
    have hge1 : 1 ≤ X ^ (1 - τ) / Real.log X := by
      rw [one_le_div hlogX_pos]
      have hsq : X ^ ((1 - τ) / 2) * X ^ ((1 - τ) / 2) = X ^ (1 - τ) := by rw [← Real.rpow_add (by linarith)]; congr 1; ring
      have h2le : 2 / (1 - τ) ≤ X ^ ((1 - τ) / 2) := by
        have hpos : 0 < 2 / (1 - τ) := by positivity
        linarith only [hhalf, hpos, show 4 / (1 - τ) = 2 * (2 / (1 - τ)) by ring]
      exact hlog_le.trans (hsq ▸ mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg (by linarith) _))
    rw [← h1mτ]
    exact le_trans (by norm_num) ((Real.add_one_le_exp (20 : ℝ)).trans (Real.exp_le_exp.mpr (by rw [mul_div_assoc]; linarith)))
  have hstep : ∀ (C' : ℝ), C' ≤ max C_m C_l →
      Real.sqrt x * Real.exp (C' * X ^ (1 - τ) / Real.log X) *
        (Real.sqrt y * x ^ (-(1 / 4 : ℝ)) + (20 * x ^ (3 / 2 : ℝ) / y) ^ (τ - 1 / 2)) ≤ E := fun C' hC' => by
    have hsqx : Real.sqrt x * (Real.sqrt y * x ^ (-(1 / 4 : ℝ))) = Real.sqrt y * x ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow x]
      calc x ^ (1 / 2 : ℝ) * (Real.sqrt y * x ^ (-(1 / 4 : ℝ)))
          = Real.sqrt y * (x ^ (1 / 2 : ℝ) * x ^ (-(1 / 4 : ℝ))) := by ring
        _ = Real.sqrt y * x ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hx_pos]; norm_num
    have hC_exp : Real.exp (C' * X ^ (1 - τ) / Real.log X) * 21 ≤
        Real.exp (C * X ^ ((2 - 2 * φ) / (3 - 2 * φ)) / Real.log X) := by
      rw [h1mτ]
      have ha := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC' (Real.rpow_nonneg (by linarith : 0 ≤ X) ((2 - 2 * φ) / (3 - 2 * φ)))) hlogX_pos.le)
      exact (mul_le_mul ha h21_le (by norm_num) (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; congr 1; dsimp [C]; ring)
    calc Real.sqrt x * Real.exp (C' * X ^ (1 - τ) / Real.log X) *
          (Real.sqrt y * x ^ (-(1 / 4 : ℝ)) + (20 * x ^ (3 / 2 : ℝ) / y) ^ (τ - 1 / 2))
        ≤ Real.sqrt x * Real.exp (C' * X ^ (1 - τ) / Real.log X) * (21 * (Real.sqrt y * x ^ (-(1 / 4 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (by linarith [hexp_alg]) (by positivity)
      _ = (Real.sqrt x * (Real.sqrt y * x ^ (-(1 / 4 : ℝ)))) * (Real.exp (C' * X ^ (1 - τ) / Real.log X) * 21) := by ring
      _ ≤ (Real.sqrt y * x ^ (1 / 4 : ℝ)) * Real.exp (C * X ^ ((2 - 2 * φ) / (3 - 2 * φ)) / Real.log X) := by
          rw [hsqx]; exact mul_le_mul_of_nonneg_left hC_exp (by positivity)
  exact ⟨(hM x y α hx_m hy_lo hy_hi).trans (hstep C_m (le_max_left ..)),
    (hL x y α hx_l hy_lo hy_hi).trans (hstep C_l (le_max_right ..))⟩

/-- Theorem 1.6 (uniform short-interval bound on `√x ≤ y ≤ x`) for both `μ` and `λ`. -/
theorem thm1_6_expsum_short_interval_uniform_grh (hGRH : DirichletGRH) :
    ∃ C x0 : ℝ, 0 < C ∧ Real.exp 100 ≤ x0 ∧
      ∀ (x y α : ℝ), x0 ≤ x → Real.sqrt x ≤ y → y ≤ x →
        let X : ℝ := Real.log x
        let E : ℝ := Real.sqrt y * x ^ (1 / 4 : ℝ) * Real.exp (C * Real.sqrt X / Real.log X)
        ‖(∑ n ∈ Finset.Icc 1 ⌊x + y⌋₊,
            ((ArithmeticFunction.moebius n : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))) -
         (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            ((ArithmeticFunction.moebius n : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ)))‖ ≤ E ∧
        ‖(∑ n ∈ Finset.Icc 1 ⌊x + y⌋₊,
            ((ArithmeticFunction.liouville n : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))) -
         (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            ((ArithmeticFunction.liouville n : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ)))‖ ≤ E := by
  obtain ⟨C_m, x0_m, hC_m, hx0_m, hM⟩ := short_interval_master_bound hGRH (τ := 1 / 2) le_rfl (by norm_num) false
  obtain ⟨C_l, x0_l, _hC_l, _hx0_l, hL⟩ := short_interval_master_bound hGRH (τ := 1 / 2) le_rfl (by norm_num) true
  let C : ℝ := max C_m C_l + 2
  let x0 : ℝ := max (max x0_m x0_l) (Real.exp 256)
  refine ⟨C, x0, by positivity, hx0_m.trans ((le_max_left ..).trans (le_max_left ..)), ?_⟩
  intro x y α hx hy_lo hy_hi X E
  have hx_m : x0_m ≤ x := ((le_max_left ..).trans (le_max_left ..)).trans hx
  have hx_l : x0_l ≤ x := ((le_max_right ..).trans (le_max_left ..)).trans hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 100) (hx0_m.trans hx_m)
  have hX_256 : 256 ≤ X := by have := Real.log_le_log (Real.exp_pos 256) ((le_max_right ..).trans hx); rwa [Real.log_exp] at this
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have h1_le : (1 : ℝ) ≤ Real.sqrt y * x ^ (-(1 / 4 : ℝ)) := by
    have h1 := Real.sqrt_le_sqrt hy_lo
    rw [Real.sqrt_eq_rpow (Real.sqrt x), Real.sqrt_eq_rpow x, ← Real.rpow_mul hx_pos.le, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num] at h1
    have hm := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx_pos.le (-(1 / 4 : ℝ)))
    rwa [← Real.rpow_add hx_pos, add_neg_cancel, Real.rpow_zero] at hm
  have h2_le : (2 : ℝ) ≤ Real.exp (2 * Real.sqrt X / Real.log X) := by
    have hlog_le : Real.log X ≤ 4 * X ^ (1 / 4 : ℝ) := by
      have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos (1 / 4 : ℝ)); rw [Real.log_rpow hX_pos] at this; linarith
    have hq_ge : 4 ≤ X ^ (1 / 4 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hX_256 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have h2 : (256 : ℝ) ^ (1 / 4 : ℝ) = 4 := by
        rw [show (256 : ℝ) = 4 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith
    have hge1 : 1 ≤ Real.sqrt X / Real.log X := by
      rw [one_le_div hlogX_pos, Real.sqrt_eq_rpow]
      have hsq : X ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) = X ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
      nlinarith only [hlog_le, hq_ge, hsq, Real.rpow_pos_of_pos hX_pos (1 / 4 : ℝ)]
    exact le_trans (by norm_num) ((Real.add_one_le_exp (2 : ℝ)).trans (Real.exp_le_exp.mpr (by rw [mul_div_assoc]; linarith)))
  have hstep : ∀ (C' : ℝ), C' ≤ max C_m C_l →
      Real.sqrt x * Real.exp (C' * X ^ (1 - (1 / 2 : ℝ)) / Real.log X) *
        (Real.sqrt y * x ^ (-(1 / 4 : ℝ)) + (20 * x ^ (3 / 2 : ℝ) / y) ^ ((1 / 2 : ℝ) - 1 / 2)) ≤ E := fun C' hC' => by
    rw [sub_self, Real.rpow_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    have hsqx : Real.sqrt x * (Real.sqrt y * x ^ (-(1 / 4 : ℝ))) = Real.sqrt y * x ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow x]
      calc x ^ (1 / 2 : ℝ) * (Real.sqrt y * x ^ (-(1 / 4 : ℝ)))
          = Real.sqrt y * (x ^ (1 / 2 : ℝ) * x ^ (-(1 / 4 : ℝ))) := by ring
        _ = Real.sqrt y * x ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hx_pos]; norm_num
    have hC_exp : Real.exp (C' * Real.sqrt X / Real.log X) * 2 ≤ Real.exp (C * Real.sqrt X / Real.log X) := by
      have ha := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC' (Real.sqrt_nonneg X)) hlogX_pos.le)
      exact (mul_le_mul ha h2_le (by norm_num) (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; congr 1; dsimp [C]; ring)
    calc Real.sqrt x * Real.exp (C' * Real.sqrt X / Real.log X) * (Real.sqrt y * x ^ (-(1 / 4 : ℝ)) + 1)
        ≤ Real.sqrt x * Real.exp (C' * Real.sqrt X / Real.log X) * (2 * (Real.sqrt y * x ^ (-(1 / 4 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (Real.sqrt x * (Real.sqrt y * x ^ (-(1 / 4 : ℝ)))) * (Real.exp (C' * Real.sqrt X / Real.log X) * 2) := by ring
      _ ≤ (Real.sqrt y * x ^ (1 / 4 : ℝ)) * Real.exp (C * Real.sqrt X / Real.log X) := by
          rw [hsqx]; exact mul_le_mul_of_nonneg_left hC_exp (by positivity)
  exact ⟨(hM x y α hx_m hy_lo hy_hi).trans (hstep C_m (le_max_left ..)),
    (hL x y α hx_l hy_lo hy_hi).trans (hstep C_l (le_max_right ..))⟩

/-- Theorem 1.6 (uniform `o(y)` short-interval cancellation down to `√x exp(A √X / log X)`
for all origins `x` and all frequencies `α ∈ ℝ`). -/
theorem thm1_6_expsum_short_interval_cancellation_grh (hGRH : DirichletGRH) :
    ∃ A0 : ℝ, 0 < A0 ∧
      ∀ (A ε : ℝ), A0 < A → 0 < ε →
        ∃ x0 : ℝ, Real.exp 100 ≤ x0 ∧
          ∀ (x y α : ℝ), x0 ≤ x →
            Real.sqrt x * Real.exp (A * Real.sqrt (Real.log x) / Real.log (Real.log x)) ≤ y → y ≤ x →
            ‖(∑ n ∈ Finset.Icc 1 ⌊x + y⌋₊,
                ((ArithmeticFunction.moebius n : ℝ) : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))) -
             (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
                ((ArithmeticFunction.moebius n : ℝ) : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ)))‖ ≤ ε * y ∧
            ‖(∑ n ∈ Finset.Icc 1 ⌊x + y⌋₊,
                ((ArithmeticFunction.liouville n : ℝ) : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))) -
             (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
                ((ArithmeticFunction.liouville n : ℝ) : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ)))‖ ≤ ε * y := by
  obtain ⟨C, x0_u, hC, hx0_u, hUnif⟩ := thm1_6_expsum_short_interval_uniform_grh hGRH
  refine ⟨2 * C, by positivity, fun A ε hA hε => ?_⟩
  set δ : ℝ := A / 2 - C
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let B_ε : ℝ := max 1 (|Real.log ε| / δ)
  let X0 : ℝ := max (Real.log x0_u) (max 256 ((4 * B_ε) ^ 4))
  refine ⟨Real.exp X0, Real.exp_le_exp.mpr (le_trans (by norm_num) ((le_max_left ..).trans (le_max_right ..))), ?_⟩
  intro x y α hx hy_lo hy_hi
  set X : ℝ := Real.log x
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos X0) hx
  have hX_ge : X0 ≤ X := by have := Real.log_le_log (Real.exp_pos X0) hx; rwa [Real.log_exp] at this
  have hX_256 : 256 ≤ X := ((le_max_left ..).trans (le_max_right ..)).trans hX_ge
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hx_u : x0_u ≤ x := by
    have h2 := Real.exp_le_exp.mpr ((le_max_left ..).trans hX_ge)
    rwa [Real.exp_log (lt_of_lt_of_le (Real.exp_pos 100) hx0_u), Real.exp_log hx_pos] at h2
  have hy_sqrt : Real.sqrt x ≤ y :=
    (le_mul_of_one_le_right (Real.sqrt_nonneg x) (Real.one_le_exp (div_nonneg (mul_nonneg (by linarith only [hA, hC]) (Real.sqrt_nonneg X)) hlogX_pos.le))).trans hy_lo
  have hy0 : 0 < y := lt_of_lt_of_le (Real.sqrt_pos.mpr hx_pos) hy_sqrt
  have hu := hUnif x y α hx_u hy_sqrt hy_hi
  have hratio : Real.sqrt y * x ^ (1 / 4 : ℝ) * Real.exp (C * Real.sqrt X / Real.log X) ≤ ε * y := by
    have hsq_lo : Real.sqrt (Real.sqrt x) * Real.exp (A / 2 * Real.sqrt X / Real.log X) ≤ Real.sqrt y := by
      have h1 := Real.sqrt_le_sqrt hy_lo
      rw [Real.sqrt_mul (Real.sqrt_nonneg x), Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul] at h1
      exact h1.trans_eq' (by congr 2; ring)
    have hsq_sq : Real.sqrt (Real.sqrt x) = x ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]; norm_num
    rw [hsq_sq] at hsq_lo
    have hlog_le : Real.log X ≤ 4 * X ^ (1 / 4 : ℝ) := by
      have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos (1 / 4 : ℝ)); rw [Real.log_rpow hX_pos] at this; linarith
    have hX_B : (4 * B_ε) ^ 4 ≤ X := ((le_max_right ..).trans (le_max_right ..)).trans hX_ge
    have hq_ge : 4 * B_ε ≤ X ^ (1 / 4 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hX_B (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have h2 : ((4 * B_ε) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = 4 * B_ε := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      linarith
    have hB_le : B_ε ≤ Real.sqrt X / Real.log X := by
      rw [le_div_iff₀ hlogX_pos, Real.sqrt_eq_rpow]
      have hsq : X ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) = X ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
      nlinarith only [hlog_le, hq_ge, hsq, Real.rpow_pos_of_pos hX_pos (1 / 4 : ℝ), show 0 < B_ε by positivity]
    have hδ_ge : -Real.log ε ≤ δ * (Real.sqrt X / Real.log X) := by
      have h2 := (div_le_iff₀ hδ).mp ((le_max_right ..).trans hB_le)
      linarith [neg_le_abs (Real.log ε)]
    have hexp_le : Real.exp (C * Real.sqrt X / Real.log X) ≤ ε * Real.exp (A / 2 * Real.sqrt X / Real.log X) := by
      rw [show ε = Real.exp (Real.log ε) by rw [Real.exp_log hε], ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      dsimp [δ] at hδ_ge; linarith [show (A / 2 - C) * (Real.sqrt X / Real.log X) = A / 2 * Real.sqrt X / Real.log X - C * Real.sqrt X / Real.log X by ring]
    have hmul : Real.sqrt y * x ^ (1 / 4 : ℝ) * Real.exp (C * Real.sqrt X / Real.log X) ≤
        Real.sqrt y * (ε * (x ^ (1 / 4 : ℝ) * Real.exp (A / 2 * Real.sqrt X / Real.log X))) :=
      (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq (by ring)
    have hmul2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_lo hε.le) (Real.sqrt_nonneg y)
    exact (hmul.trans hmul2).trans_eq (by rw [mul_left_comm, Real.mul_self_sqrt hy0.le])
  exact ⟨hu.1.trans hratio, hu.2.trans hratio⟩

end MertensRH
