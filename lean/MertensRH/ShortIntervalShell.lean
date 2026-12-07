import MertensRH.ShortIntervalGrid
import MertensRH.ShortIntervalReduction
import MertensRH.ShortIntervalSmallBlock
import MertensRH.ShortIntervalNonStat

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Author: Anon.
Complete vertical-line bound for `‖Kint‖ * E_l^* ‖F_g‖` on `Re s = 1/2 + η`
(`η = K_τ X^(-τ) / log X`), assembling low heights, small blocks, non-stationary dyadic
blocks, high-height decay, and the adaptive supercritical stationary shell.
-/
namespace MertensRH
open MeasureTheory Complex Real Set Filter Finset
open scoped Topology

/-- Complete vertical-line bound for the short-interval kernel `Kint` against `E_l^* ‖F_g‖`
on `Re s = 1/2 + η` with `η = K_τ * X^(-τ) / log X`. -/
theorem short_interval_vertical_bound
    (hGRH : DirichletGRH) {τ : ℝ} (hτ12 : 1 / 2 ≤ τ) (hτ1 : τ < 1) (flag : Bool) :
    ∃ C_big K_τ x0 : ℝ, 0 < C_big ∧ 400 ≤ K_τ ∧ Real.exp 100 ≤ x0 ∧
      ∀ (x y β : ℝ) (l : ℕ) [NeZero l],
        x0 ≤ x → Real.sqrt x ≤ y → y ≤ x →
        let X : ℝ := Real.log x
        let η : ℝ := K_τ * X ^ (-τ) / Real.log X
        let z1 : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
        let z2 : ℝ := (⌊x + y⌋₊ : ℝ) + 1 / 2
        let ω : ℝ := 2 * Real.pi * β * z2
        let Ω : ℝ := |ω|
        Ω ≤ 20 * x →
        0 < (ApAllModuli.primSet l).card →
        400 / X ≤ η ∧ η ≤ 1 / 4 ∧
        Real.sqrt (l : ℝ) *
          ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
            ∑ χ ∈ ApAllModuli.primSet l,
              ∫ t : ℝ, ‖Kint z1 z2 β (SingleModulusHybrid.lineS η t)‖ *
                ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) ≤
          500 * (y / x) * x ^ (4 / 100 : ℝ) +
          C_big * η ^ (-(1 / 4 : ℝ)) *
            (Real.sqrt (l : ℝ) * X + Real.sqrt ((l : ℝ) * Ω) * (y / x) +
              ((l : ℝ) * Ω) ^ (τ - 1 / 2)) := by
  obtain ⟨C_stat, K_τ, x0_stat, hC_stat, hK400, hx0_stat, hStat⟩ :=
    short_interval_stationary_shell hGRH hτ12 hτ1 flag
  obtain ⟨x0_sb, _hx0_sb, hSB⟩ := short_interval_small_block_pointwise hGRH flag
  obtain ⟨C_sharp, D0_sh, hC_sharp, _hD0_sh, hDyad, hLow⟩ := expsum_sharp_blocks_si hGRH flag
  have hτ0 : 0 < τ := by linarith only [hτ12]
  let X0 : ℝ := max (max (Real.log x0_stat) (Real.log x0_sb))
    (max (max (Real.exp 100) (200 * D0_sh))
      (max ((4 * K_τ) ^ (1 / τ)) ((2 / (1 - τ)) ^ (2 / (1 - τ)))))
  have hX0_e100 : Real.exp 100 ≤ X0 := ((le_max_left ..).trans (le_max_left ..)).trans (le_max_right ..)
  have hX0_ge100 : 100 ≤ X0 := le_trans (by linarith only [Real.add_one_le_exp (100 : ℝ)]) hX0_e100
  let C_big : ℝ := C_stat + 4000000 * C_sharp
  refine ⟨C_big, K_τ, Real.exp X0, by positivity, hK400, Real.exp_le_exp.mpr hX0_ge100, ?_⟩
  intro x y β l _ hx hy_lo hy_hi X η z1 z2 ω Ω hΩ_hi hcard_pos
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos X0) hx
  have hX_ge : X0 ≤ X := by have := Real.log_le_log (Real.exp_pos X0) hx; rwa [Real.log_exp] at this
  have hX_e100 : Real.exp 100 ≤ X := hX0_e100.trans hX_ge
  have hX_100 : 100 ≤ X := hX0_ge100.trans hX_ge
  have hX_pos : 0 < X := by linarith only [hX_100]
  have hlogX_100 : 100 ≤ Real.log X := by have := Real.log_le_log (Real.exp_pos 100) hX_e100; rwa [Real.log_exp] at this
  have hlogX_pos : 0 < Real.log X := by linarith only [hlogX_100]
  have hx_stat : x0_stat ≤ x := by
    have h2 := Real.exp_le_exp.mpr (((le_max_left ..).trans (le_max_left ..)).trans hX_ge)
    rwa [Real.exp_log (lt_of_lt_of_le (Real.exp_pos 100) hx0_stat), Real.exp_log hx_pos] at h2
  have hx_sb : x0_sb ≤ x := by
    have h2 := Real.exp_le_exp.mpr (((le_max_right ..).trans (le_max_left ..)).trans hX_ge)
    rwa [Real.exp_log (lt_of_lt_of_le (Real.exp_pos 2) _hx0_sb), Real.exp_log hx_pos] at h2
  have hη_lo400 : 400 / X ≤ η := by
    have h1 := inv_le_rpow_neg_div_log_sc hτ1 hX_e100 (((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..) |>.trans hX_ge)
    have h2 := mul_le_mul hK400 h1 (by positivity) (by positivity)
    dsimp [η]; linarith only [h2, show 400 * (1 / X) = 400 / X by ring, show K_τ * (X ^ (-τ) / Real.log X) = K_τ * X ^ (-τ) / Real.log X by ring]
  have hη_hi : η ≤ 1 / 4 := by
    have hpow : 4 * K_τ ≤ X ^ τ := by
      have h1 := Real.rpow_le_rpow (by positivity) (((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..) |>.trans hX_ge) hτ0.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hτ0.ne', Real.rpow_one] at h1
    dsimp [η]; rw [div_le_iff₀ hlogX_pos, Real.rpow_neg hX_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hX_pos τ)]
    nlinarith only [hlogX_100, hpow, hK400]
  have hη0 : 0 < η := lt_of_lt_of_le (div_pos (by norm_num) hX_pos) hη_lo400
  have hη_lo100 : 100 / X ≤ η := (div_le_div_of_nonneg_right (by norm_num) hX_pos.le).trans hη_lo400
  refine ⟨hη_lo400, hη_hi, ?_⟩
  have hx4 : 4 ≤ x := le_trans (by linarith only [Real.add_one_le_exp (100 : ℝ)]) ((Real.exp_le_exp.mpr hX0_ge100).trans hx)
  have hy1 : 1 ≤ y := (Real.one_le_sqrt.mpr (by linarith only [hx4])).trans hy_lo
  have hl_pos : 0 < l := Nat.pos_of_ne_zero (NeZero.ne l)
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl_pos
  have hz2_ge : x ≤ z2 := by have := Nat.sub_one_lt_floor (x + y); dsimp [z2]; linarith only [this, hy1]
  have hz2_le : z2 ≤ 3 * x := by have := Nat.floor_le (by linarith only [hx4, hy1] : 0 ≤ x + y); dsimp [z2]; linarith only [this, hy_hi, hx4]
  have hz2_pos : 0 < z2 := by linarith only [hx4, hz2_ge]
  obtain ⟨hg_cont, hf_cont, hg_even, hf_int, hrew_avg⟩ :=
    short_interval_kernel_integrable_setup hGRH flag (β := β) (l := l) hx4 hy1 hη0 hη_hi
  set g : ℝ → ℝ := fun t => (1 / ((ApAllModuli.primSet l).card : ℝ)) *
    ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖
  set f : ℝ → ℝ := fun t => ‖Kint z1 z2 β (SingleModulusHybrid.lineS η t)‖ * g t
  have hg_nn : ∀ t, 0 ≤ g t := fun t => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hf_nn : ∀ t, 0 ≤ f t := fun t => mul_nonneg (norm_nonneg _) (hg_nn t)
  rw [hrew_avg, ← MeasureTheory.integral_const_mul]
  have hsharp_pos : ∀ B : ℝ, 10 ≤ B → x ^ (1 / 200 : ℝ) ≤ (l : ℝ) * B →
      ∫ t in Icc B (2 * B), g t ≤ B * C_sharp * η ^ (-(1 / 4 : ℝ)) := fun B hB10 hlB => by
    have hlog_ge : X / 200 ≤ Real.log ((l : ℝ) * B) := by
      have := Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hlB
      rwa [Real.log_rpow hx_pos, show (1 / 200 : ℝ) * Real.log x = X / 200 by dsimp [X]; ring] at this
    have hX_D0 : 200 * D0_sh ≤ X := ((le_max_right ..).trans (le_max_left ..)).trans (le_max_right ..) |>.trans hX_ge
    have hη_B : 1 / Real.log ((l : ℝ) * B) ≤ η :=
      (one_div_le_one_div_of_le (by positivity) hlog_ge).trans
        ((show (1 : ℝ) / (X / 200) ≤ 400 / X by
          rw [show (1 : ℝ) / (X / 200) = 200 / X by ring]
          exact div_le_div_of_nonneg_right (by norm_num) hX_pos.le).trans hη_lo400)
    exact hDyad l B η hcard_pos hB10 (by linarith only [hlog_ge, hX_D0]) hη_B hη_hi
  have hsharp_neg : ∀ B : ℝ, 10 ≤ B → x ^ (1 / 200 : ℝ) ≤ (l : ℝ) * B →
      ∫ t in Icc (-(2 * B)) (-B), g t ≤ B * C_sharp * η ^ (-(1 / 4 : ℝ)) := fun B hB10 hlB => by
    have heq : ∫ t in Icc (-(2 * B)) (-B), g t = ∫ t in Icc B (2 * B), g t := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith only [hB10] : -(2 * B) ≤ -B),
        ← intervalIntegral.integral_of_le (by linarith only [hB10] : B ≤ 2 * B),
        ← intervalIntegral.integral_comp_neg (a := B) (b := 2 * B)]
      exact intervalIntegral.integral_congr fun t _ => hg_even t
    rw [heq]; exact hsharp_pos B hB10 hlB
  have hg_sb : ∀ t : ℝ, (l : ℝ) * (2 + |t|) ≤ 4 * x ^ (1 / 100 : ℝ) → g t ≤ x ^ (3 / 100 : ℝ) := fun t hlt => by
    dsimp [g]
    have hcard_r : (0 : ℝ) < ((ApAllModuli.primSet l).card : ℝ) := by exact_mod_cast hcard_pos
    have hsum : ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖ ≤
        ((ApAllModuli.primSet l).card : ℝ) * x ^ (3 / 100 : ℝ) :=
      (Finset.sum_le_sum fun χ hχ => hSB x η hx_sb hη_lo100 hη_hi l χ t hχ hlt).trans_eq (by simp)
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hcard_r.ne'])
  have hx1_ge1 : (1 : ℝ) ≤ x ^ (1 / 200 : ℝ) := Real.one_le_rpow (by linarith only [hx4]) (by norm_num)
  have hx_5 : (5 : ℝ) ≤ x ^ (1 / 200 : ℝ) := by
    have h2000 : (2000 : ℝ) ≤ X := le_trans (by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      have h12 : (2 : ℝ) ^ 12 ≤ Real.exp 12 := by
        simpa [Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num) h1 12
      exact le_trans (by norm_num) (h12.trans (Real.exp_le_exp.mpr (by norm_num)))) hX_e100
    rw [Real.rpow_def_of_pos hx_pos, show Real.log x * (1 / 200) = X / 200 by dsimp [X]; ring]
    linarith only [Real.add_one_le_exp (X / 200), h2000]
  have h18_le : 18 * x ^ (1 / 200 : ℝ) ≤ 4 * x ^ (1 / 100 : ℝ) := by
    have hmul : x ^ (1 / 200 : ℝ) * x ^ (1 / 200 : ℝ) = x ^ (1 / 100 : ℝ) := by rw [← Real.rpow_add hx_pos]; norm_num
    nlinarith only [hx_5, hmul, hx1_ge1]
  have hpow7 : x ^ (1 / 200 : ℝ) * x ^ (3 / 100 : ℝ) ≤ x ^ (4 / 100 : ℝ) := by
    rw [← Real.rpow_add hx_pos]; exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hx4]) (by norm_num)
  have hK9 : ∀ t : ℝ, ‖Kint z1 z2 β (SingleModulusHybrid.lineS η t)‖ ≤ 9 := fun t =>
    ((Kint_bounds (σ := 1 / 2 + η) (t := t) hx4 hy1 hy_hi (by linarith only [hη0]) (by linarith only [hη_hi])).1).trans
      (by have := (div_le_one hx_pos).mpr hy_hi; linarith only [this])
  have htriv : Real.sqrt (l : ℝ) * X ≤ Real.sqrt (l : ℝ) * X + Real.sqrt ((l : ℝ) * Ω) * (y / x) + ((l : ℝ) * Ω) ^ (τ - 1 / 2) := by
    linarith only [show 0 ≤ Real.sqrt ((l : ℝ) * Ω) * (y / x) by positivity, Real.rpow_nonneg (show 0 ≤ (l : ℝ) * Ω by positivity) (τ - 1 / 2)]
  refine dyadic_symmetric_cover_si (hf_int.const_mul (Real.sqrt (l : ℝ))) fun N => ?_
  simp_rw [MeasureTheory.integral_const_mul, ← mul_add, ← Finset.mul_sum]
  -- 1. Low block [-16, 16]
  have hlow_blk : Real.sqrt (l : ℝ) * ∫ t in Icc (-16 : ℝ) 16, f t ≤
      288 * (y / x) * x ^ (4 / 100 : ℝ) + 360 * C_sharp * η ^ (-(1 / 4 : ℝ)) * (Real.sqrt (l : ℝ) * X) := by
    by_cases hl_sm : (l : ℝ) < x ^ (1 / 200 : ℝ)
    · have hf_le : ∀ t ∈ Icc (-16 : ℝ) 16, f t ≤ 9 * (y / x) * x ^ (3 / 100 : ℝ) := fun t ht => by
        have habs : |t| ≤ 16 := abs_le.mpr ht
        exact mul_le_mul (Kint_bounds (σ := 1 / 2 + η) (t := t) hx4 hy1 hy_hi (by linarith only [hη0]) (by linarith only [hη_hi])).1
          (hg_sb t (by nlinarith only [hl_sm, h18_le, habs, hl0])) (hg_nn t) (by positivity)
      have hint : ∫ t in Icc (-16 : ℝ) 16, f t ≤ 32 * (9 * (y / x) * x ^ (3 / 100 : ℝ)) :=
        (MeasureTheory.setIntegral_mono_on hf_cont.integrableOn_Icc (integrableOn_const (hs := measure_Icc_lt_top.ne))
          measurableSet_Icc hf_le).trans_eq (by rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; ring)
      have hsql : Real.sqrt (l : ℝ) ≤ x ^ (1 / 200 : ℝ) :=
        (Real.sqrt_le_sqrt hl_sm.le).trans (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hx1_ge1, hl_sm]⟩)
      have h1 := mul_le_mul_of_nonneg_right hsql (by positivity : 0 ≤ 32 * (9 * (y / x) * x ^ (3 / 100 : ℝ)))
      have h2 := mul_le_mul_of_nonneg_left hpow7 (by positivity : 0 ≤ 288 * (y / x))
      have hprod : Real.sqrt (l : ℝ) * (32 * (9 * (y / x) * x ^ (3 / 100 : ℝ))) ≤ 288 * (y / x) * x ^ (4 / 100 : ℝ) := by
        linarith only [h1, h2, show x ^ (1 / 200 : ℝ) * (32 * (9 * (y / x) * x ^ (3 / 100 : ℝ))) = 288 * (y / x) * (x ^ (1 / 200 : ℝ) * x ^ (3 / 100 : ℝ)) by ring]
      exact (mul_le_mul_of_nonneg_left hint (Real.sqrt_nonneg _)).trans
        (by linarith only [hprod, show 0 ≤ 360 * C_sharp * η ^ (-(1 / 4 : ℝ)) * (Real.sqrt (l : ℝ) * X) by positivity])
    · have hl_ge : x ^ (1 / 200 : ℝ) ≤ (l : ℝ) := le_of_not_gt hl_sm
      have hl3 : 3 ≤ l := by exact_mod_cast (show (3 : ℝ) ≤ (l : ℝ) by linarith only [hx_5, hl_ge])
      have hsub20 : ∫ t in Icc (-16 : ℝ) 16, f t ≤ 9 * ((∫ t in Icc (-20 : ℝ) (-10), g t) +
          (∫ t in Icc (-10 : ℝ) 10, g t) + (∫ t in Icc (10 : ℝ) 20, g t)) := by
        have h1 : ∫ t in Icc (-16 : ℝ) 16, f t ≤ 9 * ∫ t in Icc (-20 : ℝ) 20, g t := by
          have ha : ∫ t in Icc (-16 : ℝ) 16, f t ≤ 9 * ∫ t in Icc (-16 : ℝ) 16, g t :=
            (MeasureTheory.setIntegral_mono_on hf_cont.integrableOn_Icc (hg_cont.integrableOn_Icc.const_mul 9)
              measurableSet_Icc fun t _ => mul_le_mul_of_nonneg_right (hK9 t) (hg_nn t)).trans_eq (MeasureTheory.integral_const_mul _ _)
          exact ha.trans (mul_le_mul_of_nonneg_left (MeasureTheory.setIntegral_mono_set hg_cont.integrableOn_Icc
            (Filter.Eventually.of_forall hg_nn) (Filter.Eventually.of_forall fun t ht => ⟨by linarith only [ht.1], by linarith only [ht.2]⟩)) (by norm_num))
        have hsplit : ∫ t in Icc (-20 : ℝ) 20, g t = (∫ t in Icc (-20 : ℝ) (-10), g t) + (∫ t in Icc (-10 : ℝ) 10, g t) + (∫ t in Icc (10 : ℝ) 20, g t) := by
          rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
            MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-20 : ℝ) ≤ 20),
            ← intervalIntegral.integral_of_le (by norm_num : (-20 : ℝ) ≤ -10), ← intervalIntegral.integral_of_le (by norm_num : (-10 : ℝ) ≤ 10),
            ← intervalIntegral.integral_of_le (by norm_num : (10 : ℝ) ≤ 20)]
          have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hg_cont.intervalIntegrable (-20) (-10)) (hg_cont.intervalIntegrable (-10) 10)
          have hb := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hg_cont.intervalIntegrable (-20) 10) (hg_cont.intervalIntegrable 10 20)
          linarith only [ha, hb]
        rwa [hsplit] at h1
      have hmid : ∫ t in Icc (-10 : ℝ) 10, g t ≤ 20 * C_sharp * η ^ (-(1 / 4 : ℝ)) := by
        have hlog20 : X / 200 ≤ Real.log ((l : ℝ) * 20) := by
          have := Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) (by linarith only [hl_ge, hl0] : x ^ (1 / 200 : ℝ) ≤ (l : ℝ) * 20)
          rwa [Real.log_rpow hx_pos, show (1 / 200 : ℝ) * Real.log x = X / 200 by dsimp [X]; ring] at this
        have hX_D0 : 200 * D0_sh ≤ X := ((le_max_right ..).trans (le_max_left ..)).trans (le_max_right ..) |>.trans hX_ge
        have hη_20 : 1 / Real.log ((l : ℝ) * 20) ≤ η :=
          (one_div_le_one_div_of_le (by positivity) hlog20).trans
            ((show (1 : ℝ) / (X / 200) ≤ 400 / X by
              rw [show (1 : ℝ) / (X / 200) = 200 / X by ring]
              exact div_le_div_of_nonneg_right (by norm_num) hX_pos.le).trans hη_lo400)
        exact hLow l η hl3 hcard_pos (by linarith only [hlog20, hX_D0]) hη_20 hη_hi
      have hpos10 := hsharp_pos 10 le_rfl (by linarith only [hl_ge, hl0])
      have hneg10 := hsharp_neg 10 le_rfl (by linarith only [hl_ge, hl0])
      have htot : ∫ t in Icc (-16 : ℝ) 16, f t ≤ 360 * C_sharp * η ^ (-(1 / 4 : ℝ)) := by
        rw [show (2 : ℝ) * 10 = 20 by norm_num] at hpos10 hneg10; linarith only [hsub20, hmid, hpos10, hneg10]
      have hX1 : Real.sqrt (l : ℝ) ≤ Real.sqrt (l : ℝ) * X := le_mul_of_one_le_right (Real.sqrt_nonneg _) (by linarith only [hX_100])
      have hmul := mul_le_mul_of_nonneg_left htot (Real.sqrt_nonneg (l : ℝ))
      have h2 := mul_le_mul_of_nonneg_left hX1 (by positivity : 0 ≤ 360 * C_sharp * η ^ (-(1 / 4 : ℝ)))
      linarith only [hmul, h2, show 0 ≤ 288 * (y / x) * x ^ (4 / 100 : ℝ) by positivity]
  -- 2. Split Finset.range N into S_small, S_high, S_med
  let S_small := (Finset.range N).filter (fun k => (l : ℝ) * (2 : ℝ) ^ (k + 4) < x ^ (1 / 200 : ℝ))
  let S_big := (Finset.range N).filter (fun k => ¬ (l : ℝ) * (2 : ℝ) ^ (k + 4) < x ^ (1 / 200 : ℝ))
  let S_high := S_big.filter (fun k => z2 ^ 3 ≤ (2 : ℝ) ^ (k + 4))
  let S_med := S_big.filter (fun k => ¬ z2 ^ 3 ≤ (2 : ℝ) ^ (k + 4))
  have hpart_N : ∀ F : ℕ → ℝ, ∑ k ∈ Finset.range N, F k =
      (∑ k ∈ S_small, F k) + (∑ k ∈ S_high, F k) + (∑ k ∈ S_med, F k) := fun F => by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun k => (l : ℝ) * (2 : ℝ) ^ (k + 4) < x ^ (1 / 200 : ℝ)),
      ← Finset.sum_filter_add_sum_filter_not S_big (fun k => z2 ^ 3 ≤ (2 : ℝ) ^ (k + 4)), add_assoc]
  rw [hpart_N]
  -- 2a. S_small
  have hsmall_sum : Real.sqrt (l : ℝ) * ∑ k ∈ S_small,
        ((∫ t in Icc ((2 : ℝ) ^ (k + 4)) ((2 : ℝ) ^ (k + 5)), f t) +
         (∫ t in Icc (-(2 : ℝ) ^ (k + 5)) (-(2 : ℝ) ^ (k + 4)), f t)) ≤ 72 * (y / x) * x ^ (4 / 100 : ℝ) := by
    have hterm : ∀ k ∈ S_small,
        (∫ t in Icc ((2 : ℝ) ^ (k + 4)) ((2 : ℝ) ^ (k + 5)), f t) +
        (∫ t in Icc (-(2 : ℝ) ^ (k + 5)) (-(2 : ℝ) ^ (k + 4)), f t) ≤
        (18 * (y / x) * x ^ (3 / 100 : ℝ)) * (2 : ℝ) ^ (k + 4) := fun k hk => by
      have hk_lt : (l : ℝ) * (2 : ℝ) ^ (k + 4) < x ^ (1 / 200 : ℝ) := (Finset.mem_filter.mp hk).2
      set B : ℝ := (2 : ℝ) ^ (k + 4)
      have hB16 : 16 ≤ B := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 4 ≤ k + 4))
      rw [show (2 : ℝ) ^ (k + 5) = 2 * B by dsimp [B]; rw [show k + 5 = (k + 4) + 1 by omega, pow_succ]; ring]
      have hpt : ∀ t : ℝ, |t| ≤ 2 * B → f t ≤ 9 * (y / x) * x ^ (3 / 100 : ℝ) := fun t ht =>
        mul_le_mul (Kint_bounds (σ := 1 / 2 + η) (t := t) hx4 hy1 hy_hi (by linarith only [hη0]) (by linarith only [hη_hi])).1
          (hg_sb t (by nlinarith only [hk_lt, h18_le, hB16, hl0, ht])) (hg_nn t) (by positivity)
      have hp : ∫ t in Icc B (2 * B), f t ≤ (9 * (y / x) * x ^ (3 / 100 : ℝ)) * B :=
        (MeasureTheory.setIntegral_mono_on hf_cont.integrableOn_Icc (integrableOn_const (hs := measure_Icc_lt_top.ne))
          measurableSet_Icc fun t ht => hpt t (by rw [abs_of_nonneg (show 0 ≤ t by linarith only [ht.1, hB16])]; exact ht.2)).trans_eq
          (by rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith only [hB16] : 0 ≤ 2 * B - B)]; ring)
      have hn : ∫ t in Icc (-(2 * B)) (-B), f t ≤ (9 * (y / x) * x ^ (3 / 100 : ℝ)) * B :=
        (MeasureTheory.setIntegral_mono_on hf_cont.integrableOn_Icc (integrableOn_const (hs := measure_Icc_lt_top.ne))
          measurableSet_Icc fun t ht => hpt t (by rw [abs_of_nonpos (show t ≤ 0 by linarith only [ht.2, hB16])]; linarith only [ht.1])).trans_eq
          (by rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith only [hB16] : 0 ≤ -B - -(2 * B))]; ring)
      linarith only [hp, hn]
    have hS_eq : S_small = (Finset.range N).filter (fun k => (2 : ℝ) ^ (k + 4) < x ^ (1 / 200 : ℝ) / (l : ℝ)) := by
      ext k; simp only [S_small, Finset.mem_filter]; rw [lt_div_iff₀ hl0, mul_comm]
    have hsum_k := small_dyadic_pow_sum_si (div_pos (Real.rpow_pos_of_pos hx_pos (1 / 200 : ℝ)) hl0) N
    rw [← hS_eq] at hsum_k
    have hsum_f := (Finset.sum_le_sum hterm).trans ((Finset.mul_sum S_small (fun k => (2 : ℝ) ^ (k + 4)) _).symm ▸ mul_le_mul_of_nonneg_left hsum_k (by positivity))
    have hsql : Real.sqrt (l : ℝ) / (l : ℝ) ≤ 1 := (div_le_one hl0).mpr (Real.sqrt_le_iff.mpr ⟨hl0.le, by have h1 : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr hl_pos; nlinarith only [h1]⟩)
    calc Real.sqrt (l : ℝ) * ∑ k ∈ S_small, _
        ≤ Real.sqrt (l : ℝ) * ((18 * (y / x) * x ^ (3 / 100 : ℝ)) * (2 * (x ^ (1 / 200 : ℝ) / (l : ℝ)))) :=
          mul_le_mul_of_nonneg_left hsum_f (Real.sqrt_nonneg _)
      _ = 36 * (y / x) * (Real.sqrt (l : ℝ) / (l : ℝ)) * (x ^ (1 / 200 : ℝ) * x ^ (3 / 100 : ℝ)) := by ring
      _ ≤ 36 * (y / x) * 1 * x ^ (4 / 100 : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsql (by positivity)) hpow7 (by positivity) (by positivity)
      _ ≤ 72 * (y / x) * x ^ (4 / 100 : ℝ) := by linarith only [show 0 ≤ (y / x) * x ^ (4 / 100 : ℝ) by positivity]
  -- 2b. S_high
  have hhigh_sum : Real.sqrt (l : ℝ) * ∑ k ∈ S_high,
        ((∫ t in Icc ((2 : ℝ) ^ (k + 4)) ((2 : ℝ) ^ (k + 5)), f t) +
         (∫ t in Icc (-(2 : ℝ) ^ (k + 5)) (-(2 : ℝ) ^ (k + 4)), f t)) ≤
        3100000 * C_sharp * η ^ (-(1 / 4 : ℝ)) * (Real.sqrt (l : ℝ) * X) := by
    have hterm : ∀ k ∈ S_high,
        (∫ t in Icc ((2 : ℝ) ^ (k + 4)) ((2 : ℝ) ^ (k + 5)), f t) +
        (∫ t in Icc (-(2 : ℝ) ^ (k + 5)) (-(2 : ℝ) ^ (k + 4)), f t) ≤
        (1680 * (30 * z2) ^ 2 * C_sharp * η ^ (-(1 / 4 : ℝ))) * ((1 : ℝ) / (2 : ℝ) ^ (k + 4)) := fun k hk => by
      have hk_big : x ^ (1 / 200 : ℝ) ≤ (l : ℝ) * (2 : ℝ) ^ (k + 4) := le_of_not_gt (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
      set B : ℝ := (2 : ℝ) ^ (k + 4)
      have hB16 : 16 ≤ B := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 4 ≤ k + 4))
      have hB0 : 0 < B := by linarith only [hB16]
      rw [show (2 : ℝ) ^ (k + 5) = 2 * B by dsimp [B]; rw [show k + 5 = (k + 4) + 1 by omega, pow_succ]; ring]
      have hK_hi : ∀ t : ℝ, B ≤ |t| → ‖Kint z1 z2 β (SingleModulusHybrid.lineS η t)‖ ≤ 840 * (30 * z2) ^ 2 / B ^ 2 := fun t ht => by
        have h1 : ‖Kint z1 z2 β (SingleModulusHybrid.lineS η t)‖ ≤ 840 * (4 * z2 + Ω) ^ 2 / t ^ 2 :=
          (Kint_bounds (σ := 1 / 2 + η) (t := t) hx4 hy1 hy_hi (by linarith only [hη0]) (by linarith only [hη_hi])).2.2.2 (abs_pos.mp (lt_of_lt_of_le hB0 ht))
        exact h1.trans (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith only [hΩ_hi, hz2_ge, hz2_pos]) 2) (by norm_num))
          (sq_pos_of_pos hB0) (by rw [← sq_abs t]; exact pow_le_pow_left₀ hB0.le ht 2))
      have hp := ((MeasureTheory.setIntegral_mono_on hf_cont.integrableOn_Icc (hg_cont.integrableOn_Icc.const_mul _) measurableSet_Icc
        fun t ht => mul_le_mul_of_nonneg_right (hK_hi t (by rw [abs_of_nonneg (by linarith only [ht.1, hB0])]; exact ht.1)) (hg_nn t)).trans_eq
        (MeasureTheory.integral_const_mul _ _)).trans (mul_le_mul_of_nonneg_left (hsharp_pos B (by linarith only [hB16]) hk_big) (by positivity))
      have hn := ((MeasureTheory.setIntegral_mono_on hf_cont.integrableOn_Icc (hg_cont.integrableOn_Icc.const_mul _) measurableSet_Icc
        fun t ht => mul_le_mul_of_nonneg_right (hK_hi t (by rw [abs_of_nonpos (by linarith only [ht.2, hB0])]; linarith only [ht.2])) (hg_nn t)).trans_eq
        (MeasureTheory.integral_const_mul _ _)).trans (mul_le_mul_of_nonneg_left (hsharp_neg B (by linarith only [hB16]) hk_big) (by positivity))
      have heq : (840 * (30 * z2) ^ 2 / B ^ 2) * (B * C_sharp * η ^ (-(1 / 4 : ℝ))) * 2 =
          (1680 * (30 * z2) ^ 2 * C_sharp * η ^ (-(1 / 4 : ℝ))) * (1 / B) := by field_simp [hB0.ne']; ring
      linarith only [hp, hn, heq]
    have hsub : S_high ⊆ (Finset.range N).filter (fun k => z2 ^ 3 ≤ (2 : ℝ) ^ (k + 4)) := fun k hk =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1, (Finset.mem_filter.mp hk).2⟩
    have hsum_k : ∑ k ∈ S_high, (1 : ℝ) / (2 : ℝ) ^ (k + 4) ≤ 2 / z2 ^ 3 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans (high_dyadic_inv_sum_si (by positivity) N)
    have hsum_f : ∑ k ∈ S_high, ((∫ t in Icc ((2 : ℝ) ^ (k + 4)) ((2 : ℝ) ^ (k + 5)), f t) + (∫ t in Icc (-(2 : ℝ) ^ (k + 5)) (-(2 : ℝ) ^ (k + 4)), f t)) ≤ 3100000 * C_sharp * η ^ (-(1 / 4 : ℝ)) := by
      have h1 := (Finset.sum_le_sum hterm).trans ((Finset.mul_sum S_high (fun k => (1 : ℝ) / (2 : ℝ) ^ (k + 4)) _).symm ▸ mul_le_mul_of_nonneg_left hsum_k (by positivity))
      have h2 : (1680 * (30 * z2) ^ 2 * C_sharp * η ^ (-(1 / 4 : ℝ))) * (2 / z2 ^ 3) =
          (3024000 / z2) * C_sharp * η ^ (-(1 / 4 : ℝ)) := by field_simp [hz2_pos.ne']; ring
      exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((div_le_iff₀ hz2_pos).mpr (by linarith only [hz2_ge, hx4])) hC_sharp.le) (by positivity))
    have hX1 : Real.sqrt (l : ℝ) ≤ Real.sqrt (l : ℝ) * X := le_mul_of_one_le_right (Real.sqrt_nonneg _) (by linarith only [hX_100])
    exact (mul_le_mul_of_nonneg_left hsum_f (Real.sqrt_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left hX1 (by positivity : 0 ≤ 3100000 * C_sharp * η ^ (-(1 / 4 : ℝ)))).trans_eq' (by ring))
  -- 2c. S_med: non-stationary + stationary shell
  let S_stat_k := S_med.filter (fun k => Ω / 8 ≤ (2 : ℝ) ^ (k + 4) ∧ (2 : ℝ) ^ (k + 4) ≤ 2 * Ω)
  have hSmed_card : (S_med.card : ℝ) ≤ 8 * X := by
    have hsub : S_med ⊆ Finset.range (⌊7 * X⌋₊ + 1) := fun k hk => by
      have hk_x : (2 : ℝ) ^ (k + 4) < 27 * x ^ 3 :=
        (lt_of_not_ge (Finset.mem_filter.mp hk).2).trans_le ((pow_le_pow_left₀ hz2_pos.le hz2_le 3).trans_eq (by ring))
      have hL := Real.log_lt_log (by positivity) hk_x
      rw [Real.log_pow, Real.log_mul (by norm_num) (pow_pos hx_pos 3).ne', Real.log_pow] at hL
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have he1 := Real.exp_one_lt_d9
          have hsq := Real.sq_sqrt (Real.exp_pos 1).le
          have hrew : Real.exp (1 / 2 : ℝ) = Real.sqrt (Real.exp 1) := by rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; norm_num
          nlinarith only [he1, hsq, hrew, Real.sqrt_nonneg (Real.exp 1)]
        have := Real.log_le_log (Real.exp_pos _) this; rwa [Real.log_exp] at this
      have hlog27 : Real.log 27 ≤ 4 := by
        have h3 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        have h4 : (27 : ℝ) ≤ Real.exp 4 := le_trans (by norm_num : (27 : ℝ) ≤ (27 / 10 : ℝ) ^ 4)
          (by simpa [Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num) h3 4)
        have := Real.log_le_log (by norm_num) h4; rwa [Real.log_exp] at this
      push_cast at hL
      have hL' : ((k : ℝ) + 4) * Real.log 2 < Real.log 27 + 3 * X := hL
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_floor_iff (by positivity)).mpr
        (by nlinarith only [hL', hlog2_ge, hlog27, hX_100] : (k : ℝ) ≤ 7 * X)))
    have hc : (S_med.card : ℝ) ≤ ((⌊7 * X⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
    push_cast at hc; linarith only [hc, Nat.floor_le (by positivity : 0 ≤ 7 * X), hX_100]
  have hns_pos : ∀ k ∈ S_med, (0 ≤ ω ∨ ¬ (Ω / 8 ≤ (2 : ℝ) ^ (k + 4) ∧ (2 : ℝ) ^ (k + 4) ≤ 2 * Ω)) →
      ∫ t in Icc ((2 : ℝ) ^ (k + 4)) ((2 : ℝ) ^ (k + 5)), f t ≤ 128 * C_sharp * η ^ (-(1 / 4 : ℝ)) := fun k hk hcond => by
    have hk_big := le_of_not_gt (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
    set B : ℝ := (2 : ℝ) ^ (k + 4)
    have hB16 : 16 ≤ B := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 4 ≤ k + 4))
    have hB0 : 0 < B := by linarith only [hB16]
    rw [show (2 : ℝ) ^ (k + 5) = 2 * B by dsimp [B]; rw [show k + 5 = (k + 4) + 1 by omega, pow_succ]; ring]
    exact (((MeasureTheory.setIntegral_mono_on hf_cont.integrableOn_Icc (hg_cont.integrableOn_Icc.const_mul _) measurableSet_Icc
      fun t ht => mul_le_mul_of_nonneg_right (nonstat_Kint_le_div_B hx4 hy1 hy_hi hη0 hη_hi hB0 (Or.inl ⟨ht, hcond⟩)) (hg_nn t)).trans_eq
      (MeasureTheory.integral_const_mul _ _)).trans (mul_le_mul_of_nonneg_left (hsharp_pos B (by linarith only [hB16]) hk_big) (by positivity))).trans_eq
      (by field_simp [hB0.ne'])
  have hns_neg : ∀ k ∈ S_med, (ω ≤ 0 ∨ ¬ (Ω / 8 ≤ (2 : ℝ) ^ (k + 4) ∧ (2 : ℝ) ^ (k + 4) ≤ 2 * Ω)) →
      ∫ t in Icc (-(2 : ℝ) ^ (k + 5)) (-(2 : ℝ) ^ (k + 4)), f t ≤ 128 * C_sharp * η ^ (-(1 / 4 : ℝ)) := fun k hk hcond => by
    have hk_big := le_of_not_gt (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
    set B : ℝ := (2 : ℝ) ^ (k + 4)
    have hB16 : 16 ≤ B := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 4 ≤ k + 4))
    have hB0 : 0 < B := by linarith only [hB16]
    rw [show (2 : ℝ) ^ (k + 5) = 2 * B by dsimp [B]; rw [show k + 5 = (k + 4) + 1 by omega, pow_succ]; ring]
    exact (((MeasureTheory.setIntegral_mono_on hf_cont.integrableOn_Icc (hg_cont.integrableOn_Icc.const_mul _) measurableSet_Icc
      fun t ht => mul_le_mul_of_nonneg_right (nonstat_Kint_le_div_B hx4 hy1 hy_hi hη0 hη_hi hB0 (Or.inr ⟨ht, hcond⟩)) (hg_nn t)).trans_eq
      (MeasureTheory.integral_const_mul _ _)).trans (mul_le_mul_of_nonneg_left (hsharp_neg B (by linarith only [hB16]) hk_big) (by positivity))).trans_eq
      (by field_simp [hB0.ne'])
  have hmed_sum : Real.sqrt (l : ℝ) * ∑ k ∈ S_med,
        ((∫ t in Icc ((2 : ℝ) ^ (k + 4)) ((2 : ℝ) ^ (k + 5)), f t) +
         (∫ t in Icc (-(2 : ℝ) ^ (k + 5)) (-(2 : ℝ) ^ (k + 4)), f t)) ≤
        (C_stat + 15000 * C_sharp) * η ^ (-(1 / 4 : ℝ)) *
          (Real.sqrt (l : ℝ) * X + Real.sqrt ((l : ℝ) * Ω) * (y / x) + ((l : ℝ) * Ω) ^ (τ - 1 / 2)) := by
    rw [← Finset.sum_filter_add_sum_filter_not S_med (fun k => Ω / 8 ≤ (2 : ℝ) ^ (k + 4) ∧ (2 : ℝ) ^ (k + 4) ≤ 2 * Ω), mul_add]
    have hns_sum : ∑ k ∈ S_med.filter (fun k => ¬ (Ω / 8 ≤ (2 : ℝ) ^ (k + 4) ∧ (2 : ℝ) ^ (k + 4) ≤ 2 * Ω)),
          ((∫ t in Icc ((2 : ℝ) ^ (k + 4)) ((2 : ℝ) ^ (k + 5)), f t) +
           (∫ t in Icc (-(2 : ℝ) ^ (k + 5)) (-(2 : ℝ) ^ (k + 4)), f t)) ≤ 2048 * C_sharp * η ^ (-(1 / 4 : ℝ)) * X := by
      let S_ns := S_med.filter (fun k => ¬ (Ω / 8 ≤ (2 : ℝ) ^ (k + 4) ∧ (2 : ℝ) ^ (k + 4) ≤ 2 * Ω))
      have h1 : ∑ k ∈ S_ns, ((∫ t in Icc ((2 : ℝ) ^ (k + 4)) ((2 : ℝ) ^ (k + 5)), f t) +
            (∫ t in Icc (-(2 : ℝ) ^ (k + 5)) (-(2 : ℝ) ^ (k + 4)), f t)) ≤
          (S_ns.card : ℝ) * (256 * C_sharp * η ^ (-(1 / 4 : ℝ))) :=
        (Finset.sum_le_sum (s := S_ns) (g := fun _ => 256 * C_sharp * η ^ (-(1 / 4 : ℝ))) fun k hk => by
          have hm := (Finset.mem_filter.mp hk).1; have hn := (Finset.mem_filter.mp hk).2
          linarith only [hns_pos k hm (Or.inr hn), hns_neg k hm (Or.inr hn)]).trans_eq (by simp)
      have hc : (S_ns.card : ℝ) ≤ 8 * X := (by exact_mod_cast Finset.card_filter_le S_med _ : (S_ns.card : ℝ) ≤ (S_med.card : ℝ)).trans hSmed_card
      exact h1.trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring))
    have hstat_sum : Real.sqrt (l : ℝ) * ∑ k ∈ S_stat_k,
          ((∫ t in Icc ((2 : ℝ) ^ (k + 4)) ((2 : ℝ) ^ (k + 5)), f t) +
           (∫ t in Icc (-(2 : ℝ) ^ (k + 5)) (-(2 : ℝ) ^ (k + 4)), f t)) ≤
        (C_stat + 12000 * C_sharp) * η ^ (-(1 / 4 : ℝ)) *
          (Real.sqrt (l : ℝ) * X + Real.sqrt ((l : ℝ) * Ω) * (y / x) + ((l : ℝ) * Ω) ^ (τ - 1 / 2)) := by
      by_cases hΩ80 : Ω < 80
      · have hsub4 : S_stat_k ⊆ Finset.range 4 := fun k hk => by
          have hlt256 : (2 : ℝ) ^ (k + 4) < (2 : ℝ) ^ 8 := by linarith only [hΩ80, (Finset.mem_filter.mp hk).2.2, show (2 : ℝ) ^ 8 = 256 by norm_num]
          have : k + 4 < 8 := by by_contra hge; have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 8 ≤ k + 4 by omega); linarith only [this, hlt256]
          exact Finset.mem_range.mpr (by omega)
        have hterm : ∀ k ∈ S_stat_k,
            (∫ t in Icc ((2 : ℝ) ^ (k + 4)) ((2 : ℝ) ^ (k + 5)), f t) +
            (∫ t in Icc (-(2 : ℝ) ^ (k + 5)) (-(2 : ℝ) ^ (k + 4)), f t) ≤ 2880 * C_sharp * η ^ (-(1 / 4 : ℝ)) := fun k hk => by
          have hk_big := le_of_not_gt (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1).2
          set B : ℝ := (2 : ℝ) ^ (k + 4)
          have hB16 : 16 ≤ B := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 4 ≤ k + 4))
          have hB160 : B ≤ 160 := by linarith only [hΩ80, (Finset.mem_filter.mp hk).2.2]
          rw [show (2 : ℝ) ^ (k + 5) = 2 * B by dsimp [B]; rw [show k + 5 = (k + 4) + 1 by omega, pow_succ]; ring]
          have hp := ((MeasureTheory.setIntegral_mono_on hf_cont.integrableOn_Icc (hg_cont.integrableOn_Icc.const_mul 9) measurableSet_Icc
            fun t _ => mul_le_mul_of_nonneg_right (hK9 t) (hg_nn t)).trans_eq (MeasureTheory.integral_const_mul _ _)).trans
            (mul_le_mul_of_nonneg_left (hsharp_pos B (by linarith only [hB16]) hk_big) (by norm_num))
          have hn := ((MeasureTheory.setIntegral_mono_on hf_cont.integrableOn_Icc (hg_cont.integrableOn_Icc.const_mul 9) measurableSet_Icc
            fun t _ => mul_le_mul_of_nonneg_right (hK9 t) (hg_nn t)).trans_eq (MeasureTheory.integral_const_mul _ _)).trans
            (mul_le_mul_of_nonneg_left (hsharp_neg B (by linarith only [hB16]) hk_big) (by norm_num))
          have hBm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB160 hC_sharp.le) (by positivity : 0 ≤ η ^ (-(1 / 4 : ℝ)))
          linarith only [hp, hn, hBm]
        have hsum4 : ∑ k ∈ S_stat_k, ((∫ t in Icc ((2 : ℝ) ^ (k + 4)) ((2 : ℝ) ^ (k + 5)), f t) + (∫ t in Icc (-(2 : ℝ) ^ (k + 5)) (-(2 : ℝ) ^ (k + 4)), f t)) ≤ 11520 * C_sharp * η ^ (-(1 / 4 : ℝ)) := by
          have hc : (S_stat_k.card : ℝ) ≤ 4 := by exact_mod_cast (Finset.card_le_card hsub4).trans_eq (Finset.card_range 4)
          exact ((Finset.sum_le_sum hterm).trans_eq (by simp)).trans ((mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2880 * C_sharp * η ^ (-(1 / 4 : ℝ)))).trans_eq (by ring))
        have hX1 : Real.sqrt (l : ℝ) ≤ Real.sqrt (l : ℝ) * X := le_mul_of_one_le_right (Real.sqrt_nonneg _) (by linarith only [hX_100])
        have hm1 := mul_le_mul_of_nonneg_left (hX1.trans htriv) (by positivity : 0 ≤ 11520 * C_sharp * η ^ (-(1 / 4 : ℝ)))
        have hrem : 0 ≤ (C_stat + 480 * C_sharp) * η ^ (-(1 / 4 : ℝ)) * (Real.sqrt (l : ℝ) * X + Real.sqrt ((l : ℝ) * Ω) * (y / x) + ((l : ℝ) * Ω) ^ (τ - 1 / 2)) := mul_nonneg (by positivity) (le_trans (by positivity) htriv)
        exact (mul_le_mul_of_nonneg_left hsum4 (Real.sqrt_nonneg _)).trans
          (by linarith only [hm1, hrem, show Real.sqrt (l : ℝ) * (11520 * C_sharp * η ^ (-(1 / 4 : ℝ))) = 11520 * C_sharp * η ^ (-(1 / 4 : ℝ)) * Real.sqrt (l : ℝ) by ring])
      · have hΩ80' : 80 ≤ Ω := le_of_not_gt hΩ80
        by_cases hemp : S_stat_k = ∅
        · rw [hemp, Finset.sum_empty, mul_zero]; exact mul_nonneg (by positivity) (le_trans (by positivity) htriv)
        · obtain ⟨k0, hk0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          have hlΩ : x ^ (1 / 200 : ℝ) / 2 ≤ (l : ℝ) * Ω := by
            have hk_big := le_of_not_gt (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk0).1).1).2
            nlinarith only [hk_big, (Finset.mem_filter.mp hk0).2.2, hl0]
          have hst : Real.sqrt (l : ℝ) * ∫ t in (if ω ≤ 0 then Icc (Ω / 8) (4 * Ω) else Icc (-(4 * Ω)) (-(Ω / 8))), f t ≤
              C_stat * η ^ (-(1 / 4 : ℝ)) * (Real.sqrt (l : ℝ) * X + Real.sqrt ((l : ℝ) * Ω) * (y / x) + ((l : ℝ) * Ω) ^ (τ - 1 / 2)) :=
            hStat x y β l hx_stat hy_lo hy_hi hΩ80' hΩ_hi hcard_pos hlΩ
          rw [Finset.sum_add_distrib, mul_add]
          have hS_in : ∀ k ∈ S_stat_k, Ω / 8 ≤ (2 : ℝ) ^ (k + 4) ∧ (2 : ℝ) ^ (k + 5) ≤ 4 * Ω := fun k hk =>
            ⟨(Finset.mem_filter.mp hk).2.1, by rw [show k + 5 = (k + 4) + 1 by omega, pow_succ]; linarith only [(Finset.mem_filter.mp hk).2.2]⟩
          have hc_stat : (S_stat_k.card : ℝ) ≤ 8 * X :=
            (by exact_mod_cast Finset.card_filter_le S_med _ : (S_stat_k.card : ℝ) ≤ (S_med.card : ℝ)).trans hSmed_card
          by_cases hω_sign : ω ≤ 0
          · simp only [hω_sign, ↓reduceIte] at hst
            have hp_mul := (mul_le_mul_of_nonneg_left (sum_disjoint_dyadic_le_Icc S_stat_k hf_cont hf_nn (by linarith only [hΩ80']) hS_in) (Real.sqrt_nonneg (l : ℝ))).trans hst
            have hn_sum := ((Finset.sum_le_sum (s := S_stat_k) fun k hk => hns_neg k (Finset.mem_filter.mp hk).1 (Or.inl hω_sign)).trans_eq (by simp)).trans
              ((mul_le_mul_of_nonneg_right hc_stat (by positivity)).trans_eq (by ring : 8 * X * (128 * C_sharp * η ^ (-(1 / 4 : ℝ))) = 1024 * C_sharp * η ^ (-(1 / 4 : ℝ)) * X))
            have hn_mul := (mul_le_mul_of_nonneg_left hn_sum (Real.sqrt_nonneg (l : ℝ))).trans_eq (by ring : Real.sqrt (l : ℝ) * (1024 * C_sharp * η ^ (-(1 / 4 : ℝ)) * X) = 1024 * C_sharp * η ^ (-(1 / 4 : ℝ)) * (Real.sqrt (l : ℝ) * X))
            have htr := mul_le_mul_of_nonneg_left htriv (by positivity : 0 ≤ 1024 * C_sharp * η ^ (-(1 / 4 : ℝ)))
            have hrem : 0 ≤ (12000 - 1024 : ℝ) * C_sharp * η ^ (-(1 / 4 : ℝ)) * (Real.sqrt (l : ℝ) * X + Real.sqrt ((l : ℝ) * Ω) * (y / x) + ((l : ℝ) * Ω) ^ (τ - 1 / 2)) := mul_nonneg (by positivity) (le_trans (by positivity) htriv)
            linarith only [hp_mul, hn_mul, htr, hrem]
          · have hω_pos : 0 < ω := lt_of_not_ge hω_sign
            simp only [hω_sign, ↓reduceIte] at hst
            have hneg_le : ∑ k ∈ S_stat_k, ∫ t in Icc (-(2 : ℝ) ^ (k + 5)) (-(2 : ℝ) ^ (k + 4)), f t ≤ ∫ t in Icc (-(4 * Ω)) (-(Ω / 8)), f t := by
              have hrew_k : ∀ k : ℕ, ∫ t in Icc (-(2 : ℝ) ^ (k + 5)) (-(2 : ℝ) ^ (k + 4)), f t = ∫ t in Icc ((2 : ℝ) ^ (k + 4)) ((2 : ℝ) ^ (k + 5)), f (-t) := fun k => by
                have hle := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : k + 4 ≤ k + 5)
                rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
                  ← intervalIntegral.integral_of_le (by linarith only [hle]), ← intervalIntegral.integral_of_le hle, intervalIntegral.integral_comp_neg]
              have hrew_all : ∫ t in Icc (-(4 * Ω)) (-(Ω / 8)), f t = ∫ t in Icc (Ω / 8) (4 * Ω), f (-t) := by
                rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
                  ← intervalIntegral.integral_of_le (by linarith only [hΩ80'] : -(4 * Ω) ≤ -(Ω / 8)),
                  ← intervalIntegral.integral_of_le (by linarith only [hΩ80'] : Ω / 8 ≤ 4 * Ω), intervalIntegral.integral_comp_neg]
              simp_rw [hrew_k, hrew_all]
              exact sum_disjoint_dyadic_le_Icc S_stat_k (hf_cont.comp continuous_neg) (fun t => hf_nn (-t)) (by linarith only [hΩ80']) hS_in
            have hn_mul := (mul_le_mul_of_nonneg_left hneg_le (Real.sqrt_nonneg (l : ℝ))).trans hst
            have hp_sum := ((Finset.sum_le_sum (s := S_stat_k) fun k hk => hns_pos k (Finset.mem_filter.mp hk).1 (Or.inl hω_pos.le)).trans_eq (by simp)).trans
              ((mul_le_mul_of_nonneg_right hc_stat (by positivity)).trans_eq (by ring : 8 * X * (128 * C_sharp * η ^ (-(1 / 4 : ℝ))) = 1024 * C_sharp * η ^ (-(1 / 4 : ℝ)) * X))
            have hp_mul := (mul_le_mul_of_nonneg_left hp_sum (Real.sqrt_nonneg (l : ℝ))).trans_eq (by ring : Real.sqrt (l : ℝ) * (1024 * C_sharp * η ^ (-(1 / 4 : ℝ)) * X) = 1024 * C_sharp * η ^ (-(1 / 4 : ℝ)) * (Real.sqrt (l : ℝ) * X))
            have htr := mul_le_mul_of_nonneg_left htriv (by positivity : 0 ≤ 1024 * C_sharp * η ^ (-(1 / 4 : ℝ)))
            have hrem : 0 ≤ (12000 - 1024 : ℝ) * C_sharp * η ^ (-(1 / 4 : ℝ)) * (Real.sqrt (l : ℝ) * X + Real.sqrt ((l : ℝ) * Ω) * (y / x) + ((l : ℝ) * Ω) ^ (τ - 1 / 2)) := mul_nonneg (by positivity) (le_trans (by positivity) htriv)
            linarith only [hn_mul, hp_mul, htr, hrem]
    have hns_mul := (mul_le_mul_of_nonneg_left hns_sum (Real.sqrt_nonneg (l : ℝ))).trans_eq (by ring : Real.sqrt (l : ℝ) * (2048 * C_sharp * η ^ (-(1 / 4 : ℝ)) * X) = 2048 * C_sharp * η ^ (-(1 / 4 : ℝ)) * (Real.sqrt (l : ℝ) * X))
    have htr := mul_le_mul_of_nonneg_left htriv (by positivity : 0 ≤ 2048 * C_sharp * η ^ (-(1 / 4 : ℝ)))
    have hrem : 0 ≤ (15000 - 12000 - 2048 : ℝ) * C_sharp * η ^ (-(1 / 4 : ℝ)) * (Real.sqrt (l : ℝ) * X + Real.sqrt ((l : ℝ) * Ω) * (y / x) + ((l : ℝ) * Ω) ^ (τ - 1 / 2)) := mul_nonneg (by positivity) (le_trans (by positivity) htriv)
    linarith only [hstat_sum, hns_mul, htr, hrem]
  rw [mul_add, mul_add, mul_add]
  have h1 : 360 * C_sharp * η ^ (-(1 / 4 : ℝ)) * (Real.sqrt (l : ℝ) * X) + 3100000 * C_sharp * η ^ (-(1 / 4 : ℝ)) * (Real.sqrt (l : ℝ) * X) +
      (C_stat + 15000 * C_sharp) * η ^ (-(1 / 4 : ℝ)) * (Real.sqrt (l : ℝ) * X + Real.sqrt ((l : ℝ) * Ω) * (y / x) + ((l : ℝ) * Ω) ^ (τ - 1 / 2)) ≤
      C_big * η ^ (-(1 / 4 : ℝ)) * (Real.sqrt (l : ℝ) * X + Real.sqrt ((l : ℝ) * Ω) * (y / x) + ((l : ℝ) * Ω) ^ (τ - 1 / 2)) := by
    rw [show C_big = C_stat + 4000000 * C_sharp from rfl]
    have htr := mul_le_mul_of_nonneg_left htriv (by positivity : 0 ≤ 3100360 * C_sharp * η ^ (-(1 / 4 : ℝ)))
    have hrem : 0 ≤ (4000000 - 3115360 : ℝ) * C_sharp * η ^ (-(1 / 4 : ℝ)) * (Real.sqrt (l : ℝ) * X + Real.sqrt ((l : ℝ) * Ω) * (y / x) + ((l : ℝ) * Ω) ^ (τ - 1 / 2)) := mul_nonneg (by positivity) (le_trans (by positivity) htriv)
    linarith only [htr, hrem]
  linarith only [hlow_blk, hsmall_sum, hhigh_sum, hmed_sum, h1, show 0 ≤ (y / x) * x ^ (4 / 100 : ℝ) by positivity]

end MertensRH
