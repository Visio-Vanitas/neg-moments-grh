import MertensRH.SupercriticalHybridMoment
import MertensRH.ShortIntervalKernel
import MertensRH.ShortIntervalGridCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Author: Anon.
Adaptive-window supercritical bound on the stationary shell `[Ω/8, 4Ω]` (or reflected
`[-4Ω, -Ω/8]`), coupling `supercritical_single_modulus_moment` with `stationary_shell_pos`.
-/
namespace MertensRH
open MeasureTheory Complex Real Set Filter Finset
open scoped Topology

/-- Adaptive supercritical stationary-shell integral bound on the stationary half-axis
`[Ω/8, 4Ω]` (when `ω ≤ 0`) or `[-4Ω, -Ω/8]` (when `0 < ω`). -/
theorem short_interval_stationary_shell
    (hGRH : DirichletGRH) {τ : ℝ} (hτ12 : 1 / 2 ≤ τ) (hτ1 : τ < 1) (flag : Bool) :
    ∃ C_stat K_stat x0 : ℝ, 0 < C_stat ∧ 400 ≤ K_stat ∧ Real.exp 100 ≤ x0 ∧
      ∀ (x y β : ℝ) (l : ℕ) [NeZero l],
        x0 ≤ x → Real.sqrt x ≤ y → y ≤ x →
        let X : ℝ := Real.log x
        let η : ℝ := K_stat * X ^ (-τ) / Real.log X
        let z1 : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
        let z2 : ℝ := (⌊x + y⌋₊ : ℝ) + 1 / 2
        let ω : ℝ := 2 * Real.pi * β * z2
        let Ω : ℝ := |ω|
        80 ≤ Ω → Ω ≤ 20 * x →
        0 < (ApAllModuli.primSet l).card →
        x ^ (1 / 200 : ℝ) / 2 ≤ (l : ℝ) * Ω →
        (let g (t : ℝ) : ℝ := (1 / ((ApAllModuli.primSet l).card : ℝ)) *
            ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖
         let Istat : Set ℝ := if ω ≤ 0 then Icc (Ω / 8) (4 * Ω) else Icc (-(4 * Ω)) (-(Ω / 8))
         Real.sqrt (l : ℝ) * ∫ t in Istat, ‖Kint z1 z2 β (SingleModulusHybrid.lineS η t)‖ * g t ≤
           C_stat * η ^ (-(1 / 4 : ℝ)) *
             (Real.sqrt (l : ℝ) * X + Real.sqrt ((l : ℝ) * Ω) * (y / x) +
               ((l : ℝ) * Ω) ^ (τ - 1 / 2))) := by
  have hτ0 : 0 < τ := by linarith
  obtain ⟨C_sc, K_sc, D0_sc, hC_sc, _hK_sc, _hD0_sc, hSC⟩ :=
    supercritical_single_modulus_moment hGRH hτ0 hτ1 flag
  let K_stat : ℝ := max 400 (2 * 400 * K_sc)
  have hK_stat400 : 400 ≤ K_stat := le_max_left ..
  have hK_stat_sc : 2 * 400 * K_sc ≤ K_stat := le_max_right ..
  let X0 : ℝ := max (max (Real.exp 20) (400 * D0_sc / τ))
    (max (max (400 ^ 2) ((4 * K_stat) ^ (1 / τ)))
      (max ((2 / (1 - τ)) ^ (2 / (1 - τ))) (400 * (Real.log 2000) / (1 - τ))))
  have hX0_e20 : Real.exp 20 ≤ X0 := (le_max_left ..).trans (le_max_left ..)
  have hX0_sq : (400 : ℝ) ^ 2 ≤ X0 := ((le_max_left ..).trans (le_max_left ..)).trans (le_max_right ..)
  have hX0_ge100 : 100 ≤ X0 := le_trans (by norm_num : (100 : ℝ) ≤ 400 ^ 2) hX0_sq
  let C_stat : ℝ := 10000 * C_sc * (10 : ℝ) ^ τ
  refine ⟨C_stat, K_stat, Real.exp X0, by positivity, hK_stat400, Real.exp_le_exp.mpr hX0_ge100, ?_⟩
  intro x y β l _ hx hy_lo hy_hi X η z1 z2 ω Ω hΩ80 hΩ_hi hcard_pos hlΩ g Istat
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos X0) hx
  have hX_ge : X0 ≤ X := by have := Real.log_le_log (Real.exp_pos X0) hx; rwa [Real.log_exp] at this
  have hX_e20 : Real.exp 20 ≤ X := hX0_e20.trans hX_ge
  have hX_1600 : 1600 ≤ X := (by norm_num : (1600 : ℝ) ≤ 400 ^ 2).trans (hX0_sq.trans hX_ge)
  have hX_100 : 100 ≤ X := by linarith
  have hX_pos : 0 < X := by linarith
  have hlogX_20 : 20 ≤ Real.log X := by have := Real.log_le_log (Real.exp_pos 20) hX_e20; rwa [Real.log_exp] at this
  have hlogX_pos : 0 < Real.log X := by linarith
  have hη0 : 0 < η := by dsimp [η]; positivity
  have hη_hi : η ≤ 1 / 4 := by
    have hX_K : (4 * K_stat) ^ (1 / τ) ≤ X :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _) |>.trans hX_ge
    have hpow : 4 * K_stat ≤ X ^ τ := by
      have h1 := Real.rpow_le_rpow (by positivity) hX_K hτ0.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hτ0.ne', Real.rpow_one] at h1
    dsimp [η]; rw [div_le_iff₀ hlogX_pos, Real.rpow_neg hX_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hX_pos τ)]
    nlinarith [hlogX_20, hpow, hK_stat400]
  have hx4 : 4 ≤ x := le_trans (by linarith [Real.add_one_le_exp (100 : ℝ)]) ((Real.exp_le_exp.mpr hX0_ge100).trans hx)
  have hy1 : 1 ≤ y := (Real.one_le_sqrt.mpr (by linarith)).trans hy_lo
  have hl_pos : 0 < l := Nat.pos_of_ne_zero (NeZero.ne l)
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl_pos
  have hΩ0 : 0 < Ω := by linarith
  have hl_13 : l = 1 ∨ 3 ≤ l := by
    by_contra hnot
    have hl2 : l = 2 := by omega
    subst hl2
    have hcard_r : ((ApAllModuli.primSet 2).card : ℝ) = 0 := by
      rw [ApAllModuli.primSet_card_eq_primCount (by norm_num)]; unfold ApAllModuli.primCount
      rw [show (2 : ℕ).divisors = {1, 2} by decide, Finset.sum_pair (by decide)]
      norm_num [ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 2), ArithmeticFunction.moebius_apply_one]
    have h0 : (ApAllModuli.primSet 2).card = 0 := by exact_mod_cast hcard_r
    omega
  set U : ℝ := (10 * (l : ℝ) * Ω) ^ τ / (l : ℝ)
  set b_min : ℝ := max 1 U
  have hb_ge1 : 1 ≤ b_min := le_max_left ..
  have hU_le : U ≤ Ω / 100 := by
    have hX_U : 400 * (Real.log 2000) / (1 - τ) ≤ X :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _) |>.trans hX_ge
    have h1m : 0 < 1 - τ := by linarith
    have hlΩ_pos : 0 < (l : ℝ) * Ω := mul_pos hl0 hΩ0
    have hlΩ_ge : Real.exp (X / 400) ≤ (l : ℝ) * Ω := by
      have h1 : Real.exp (X / 400) ≤ x ^ (1 / 200 : ℝ) / 2 := by
        rw [Real.rpow_def_of_pos hx_pos, show Real.log x * (1 / 200) = X / 200 by dsimp [X]; ring,
          le_div_iff₀ (by norm_num : (0 : ℝ) < 2),
          show (2 : ℝ) = Real.exp (Real.log 2) by rw [Real.exp_log (by norm_num)], ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2), hX_1600])
      exact h1.trans hlΩ
    have hpow_ge : 2000 ≤ ((l : ℝ) * Ω) ^ (1 - τ) := by
      have hL := Real.log_le_log (Real.exp_pos _) hlΩ_ge; rw [Real.log_exp] at hL
      have hm := (div_le_iff₀ h1m).mp hX_U
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2000), Real.rpow_def_of_pos hlΩ_pos]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have h10τ : (10 : ℝ) ^ τ ≤ 10 := (Real.rpow_le_rpow_of_exponent_le (by norm_num) hτ1.le).trans_eq (Real.rpow_one 10)
    dsimp [U]; rw [div_le_div_iff₀ hl0 (by norm_num : (0 : ℝ) < 100)]
    rw [mul_assoc, Real.mul_rpow (by norm_num) hlΩ_pos.le]
    have hmul := mul_le_mul_of_nonneg_right hpow_ge (Real.rpow_nonneg hlΩ_pos.le τ)
    rw [← Real.rpow_add hlΩ_pos, sub_add_cancel, Real.rpow_one] at hmul
    nlinarith [h10τ, hmul, Real.rpow_nonneg hlΩ_pos.le τ]
  have hb_le : b_min ≤ Ω / 8 := max_le (by linarith) (hU_le.trans (by linarith))
  have hg_cont : Continuous g := continuous_const.mul (continuous_finsetSum _ fun χ _ =>
    CoarseBounds.continuous_norm_Fg_lineS hGRH flag χ hη0 hη_hi)
  have hg_nn : ∀ t, 0 ≤ g t := fun t => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hg_even : ∀ t, g (-t) = g t := fun t => by
    dsimp only [g]; apply congrArg ((1 / ((ApAllModuli.primSet l).card : ℝ)) * ·)
    have h1 : ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η (-t))‖ =
        ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ⁻¹ (SingleModulusHybrid.lineS η t)‖ :=
      Finset.sum_congr rfl fun χ _ => ApAllModuli.norm_Fg_neg_t flag χ (σ := 1 / 2 + η) (t := t)
        (by linarith) (Or.inr fun h => by have := congrArg Complex.re h; simp at this; linarith)
    rw [h1]; exact CoarseBounds.primSet_inv_sum_eq l (fun χ => ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖)
  have hg_win : ∀ T ∈ Icc (Ω / 8) (4 * Ω), ∫ t in Icc T (T + b_min), g t ≤ b_min * (C_sc * η ^ (-(1 / 4 : ℝ))) := by
    intro T hT
    have hT10 : 10 ≤ T := by linarith [hT.1]
    have hbT : b_min ≤ T := hb_le.trans (by linarith [hT.1])
    have hlT_pos : 0 < (l : ℝ) * T := mul_pos hl0 (by linarith)
    have hlb_ge : (10 * (l : ℝ) * Ω) ^ τ ≤ (l : ℝ) * b_min := by
      have : (l : ℝ) * U = (10 * (l : ℝ) * Ω) ^ τ := mul_div_cancel₀ _ hl0.ne'
      rw [← this]; exact mul_le_mul_of_nonneg_left (le_max_right ..) hl0.le
    have hθD_Db : τ * Real.log ((l : ℝ) * T) ≤ Real.log ((l : ℝ) * b_min) := by
      have h2 := mul_le_mul_of_nonneg_left (Real.log_le_log hlT_pos (by nlinarith [hT.2, hl0] : (l : ℝ) * T ≤ 10 * (l : ℝ) * Ω)) hτ0.le
      have h3 : τ * Real.log (10 * (l : ℝ) * Ω) = Real.log ((10 * (l : ℝ) * Ω) ^ τ) := (Real.log_rpow (by positivity) τ).symm
      exact h2.trans (h3.trans_le (Real.log_le_log (by positivity) hlb_ge))
    have hlT_ge : Real.exp (X / 400) ≤ (l : ℝ) * T := by
      have h1 : Real.exp (X / 400) ≤ x ^ (1 / 200 : ℝ) / 16 := by
        rw [Real.rpow_def_of_pos hx_pos, show Real.log x * (1 / 200) = X / 200 by dsimp [X]; ring,
          le_div_iff₀ (by norm_num : (0 : ℝ) < 16),
          show (16 : ℝ) = Real.exp (Real.log 16) by rw [Real.exp_log (by norm_num)], ← Real.exp_add]
        have hlog16 : Real.log 16 ≤ 4 := by
          rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact Real.exp_le_exp.mpr (by linarith [hlog16, hX_1600])
      exact h1.trans (by nlinarith [hT.1, hlΩ])
    have hlogT_ge : X / 400 ≤ Real.log ((l : ℝ) * T) := by
      have := Real.log_le_log (Real.exp_pos _) hlT_ge; rwa [Real.log_exp] at this
    have hDb_ge : D0_sc ≤ Real.log ((l : ℝ) * b_min) := by
      have hX_D0 : 400 * D0_sc / τ ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX_ge
      have h1 : D0_sc ≤ τ * (X / 400) := by have := (div_le_iff₀ hτ0).mp hX_D0; linarith
      exact (h1.trans (mul_le_mul_of_nonneg_left hlogT_ge hτ0.le)).trans hθD_Db
    have hη_lo_sc : K_sc * (Real.log ((l : ℝ) * T)) ^ (-τ) / Real.log (Real.log ((l : ℝ) * T)) ≤ η := by
      have hX400_pos : 0 < X / 400 := by linarith
      have hX_sq : (400 : ℝ) ^ 2 ≤ X := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hX_ge
      have hlog_ge : Real.log X / 2 ≤ Real.log (Real.log ((l : ℝ) * T)) := by
        have h1 := Real.log_le_log hX400_pos hlogT_ge
        rw [Real.log_div hX_pos.ne' (by norm_num)] at h1
        have h2 : Real.log 400 ≤ Real.log X / 2 := by
          have := Real.log_le_log (by positivity : (0 : ℝ) < 400 ^ 2) hX_sq
          rw [Real.log_pow] at this; push_cast at this; linarith
        linarith
      have hrpow_le : (Real.log ((l : ℝ) * T)) ^ (-τ) ≤ (400 : ℝ) * X ^ (-τ) := by
        have h1 := Real.rpow_le_rpow_of_nonpos hX400_pos hlogT_ge (by linarith : -τ ≤ 0)
        have h2 : (X / 400) ^ (-τ) = (400 : ℝ) ^ τ * X ^ (-τ) := by
          rw [Real.div_rpow hX_pos.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num), neg_neg, mul_comm]
        have h400 : (400 : ℝ) ^ τ ≤ 400 := (Real.rpow_le_rpow_of_exponent_le (by norm_num) hτ1.le).trans_eq (Real.rpow_one 400)
        exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_right h400 (Real.rpow_nonneg hX_pos.le _))
      have hdiv := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hrpow_le (show 0 ≤ K_sc by linarith))
        (by positivity : 0 < Real.log X / 2) hlog_ge
      refine hdiv.trans ?_; dsimp [η]
      rw [show K_sc * (400 * X ^ (-τ)) / (Real.log X / 2) = (2 * 400 * K_sc) * X ^ (-τ) / Real.log X by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK_stat_sc (Real.rpow_nonneg hX_pos.le _)) hlogX_pos.le
    have hsc := hSC l T b_min η hl_13 hT10 hb_ge1 hbT hcard_pos hDb_ge hθD_Db hη_lo_sc hη_hi
    have hcard_pos_r : (0 : ℝ) < ((ApAllModuli.primSet l).card : ℝ) := by exact_mod_cast hcard_pos
    have hrew : ∫ t in Icc T (T + b_min), g t = b_min * ((1 / (b_min * ((ApAllModuli.primSet l).card : ℝ))) *
        ∑ χ ∈ ApAllModuli.primSet l, ∫ t in Icc T (T + b_min), ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) := by
      dsimp only [g]
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _
        (fun χ _ => (CoarseBounds.continuous_norm_Fg_lineS hGRH flag χ hη0 hη_hi).integrableOn_Icc)]
      field_simp [(show b_min ≠ 0 by linarith), hcard_pos_r.ne']
    rw [hrew]; exact mul_le_mul_of_nonneg_left hsc (by linarith)
  have hz1_pos : 0 < z1 := by
    have : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by norm_num; linarith)
    dsimp [z1]; linarith
  have hz2_pos : 0 < z2 := by
    have : (1 : ℝ) ≤ (⌊x + y⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by norm_num; linarith)
    dsimp [z2]; linarith
  have hK_cont : Continuous (fun t : ℝ => ‖Kint z1 z2 β (SingleModulusHybrid.lineS η t)‖) := by
    have hline_cont : Continuous (fun t : ℝ => SingleModulusHybrid.lineS η t) := by unfold SingleModulusHybrid.lineS; fun_prop
    have hopen : ∀ t : ℝ, (0 : ℝ) < (SingleModulusHybrid.lineS η t).re := fun t => by simp [SingleModulusHybrid.lineS]; linarith
    have hK2 : Continuous (fun t => ExpsumKernel.Kω (4 * z2) (2 * Real.pi * β * z2) (SingleModulusHybrid.lineS η t)) :=
      continuous_iff_continuousAt.mpr fun t => ((ExpsumKernel.Kω_differentiableOn (by linarith)).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (hopen t))).continuousAt.comp hline_cont.continuousAt
    have hK1 : Continuous (fun t => ExpsumKernel.Kω (4 * z1) (2 * Real.pi * β * z1) (SingleModulusHybrid.lineS η t)) :=
      continuous_iff_continuousAt.mpr fun t => ((ExpsumKernel.Kω_differentiableOn (by linarith)).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (hopen t))).continuousAt.comp hline_cont.continuousAt
    have hcp : Continuous (fun t => ((z1 / z2 : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t)) :=
      continuous_iff_continuousAt.mpr fun t =>
        (differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr (div_pos hz1_pos hz2_pos).ne'))).continuousAt.comp
          hline_cont.continuousAt
    exact (hK2.sub (hcp.mul hK1)).norm
  set v_lo : ℝ := (z1 - 1 / 4) / z2
  have hvlo_ge : 1 / 4 ≤ v_lo := by
    have hfl1 := Nat.sub_one_lt_floor x; have hfl2 := Nat.floor_le (by linarith : 0 ≤ x + y)
    rw [show v_lo = (z1 - 1 / 4) / z2 from rfl, div_le_div_iff₀ (by norm_num) hz2_pos]; dsimp [z1, z2]; linarith
  have hvlo_le : v_lo ≤ 1 := by
    have : ⌊x⌋₊ + 1 ≤ ⌊x + y⌋₊ := Nat.le_floor (by push_cast; linarith [Nat.floor_le hx_pos.le])
    have hfl_lt : (⌊x⌋₊ : ℝ) < (⌊x + y⌋₊ : ℝ) := by exact_mod_cast (show ⌊x⌋₊ < ⌊x + y⌋₊ by omega)
    dsimp [v_lo]; exact (div_le_one hz2_pos).mpr (by dsimp [z1, z2]; linarith)
  have h1mv_le : 1 - v_lo ≤ (9 / 4 : ℝ) * (y / x) := by
    have hfl1 := Nat.sub_one_lt_floor x; have hfl2_le := Nat.floor_le (by linarith : 0 ≤ x + y)
    have hfl2_gt := Nat.sub_one_lt_floor (x + y)
    have hz2_ge : x ≤ z2 := by dsimp [z2]; linarith
    rw [show 1 - v_lo = (z2 - z1 + 1 / 4) / z2 by dsimp [v_lo]; field_simp [hz2_pos.ne']; ring]
    exact ((div_le_div_of_nonneg_right (by dsimp [z1, z2]; linarith : z2 - z1 + 1 / 4 ≤ (9 / 4) * y) hz2_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) hx_pos hz2_ge)).trans_eq (by ring)
  set W0 : ℝ := max 1 (max (Ω * (1 - v_lo)) b_min)
  set J_sh : ℕ := Nat.clog 2 ⌈4 * Ω⌉₊ + 1
  have hshell_raw : ∫ t in Istat, ‖Kint z1 z2 β (SingleModulusHybrid.lineS η t)‖ * g t ≤
      (1024 * W0 / Real.sqrt Ω + 64 * (J_sh : ℝ)) * (C_sc * η ^ (-(1 / 4 : ℝ))) := by
    by_cases hω_sign : ω ≤ 0
    · rw [show Istat = Icc (Ω / 8) (4 * Ω) by dsimp [Istat]; simp only [hω_sign, ↓reduceIte]]
      have hΩ_eq : Ω = -ω := abs_of_nonpos hω_sign
      refine stationary_shell_pos hK_cont hg_cont (fun _ => norm_nonneg _) hg_nn hΩ80 hvlo_ge hvlo_le
        hb_ge1 (by positivity) ?_ ?_ ?_ hg_win
      · intro t _; exact (Kint_bounds (σ := 1 / 2 + η) (t := t) hx4 hy1 hy_hi (by linarith) (by linarith)).2.2.1
      · intro t _ ht_lt
        refine (Kint_bounds (σ := 1 / 2 + η) (t := t) hx4 hy1 hy_hi (by linarith) (by linarith)).2.1
          (v_lo * Ω - t) (by linarith) fun v hv => ?_
        change v_lo * Ω - t ≤ |ω * v + t|
        have h1 : ω * v + t ≤ -(v_lo * Ω - t) := by rw [show ω = -Ω by linarith]; nlinarith [hv.1]
        rw [abs_of_nonpos (by linarith)]; linarith
      · intro t _ ht_gt
        refine (Kint_bounds (σ := 1 / 2 + η) (t := t) hx4 hy1 hy_hi (by linarith) (by linarith)).2.1
          (t - Ω) (by linarith) fun v hv => ?_
        change t - Ω ≤ |ω * v + t|
        have h1 : t - Ω ≤ ω * v + t := by rw [show ω = -Ω by linarith]; nlinarith [hv.2]
        rw [abs_of_nonneg (by linarith)]; linarith
    · have hω_pos : 0 < ω := lt_of_not_ge hω_sign
      rw [show Istat = Icc (-(4 * Ω)) (-(Ω / 8)) by dsimp [Istat]; simp only [hω_sign, ↓reduceIte]]
      have hΩ_eq : Ω = ω := abs_of_pos hω_pos
      have hrefl : ∫ t in Icc (-(4 * Ω)) (-(Ω / 8)), ‖Kint z1 z2 β (SingleModulusHybrid.lineS η t)‖ * g t =
          ∫ t in Icc (Ω / 8) (4 * Ω), ‖Kint z1 z2 β (SingleModulusHybrid.lineS η (-t))‖ * g t := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith : -(4 * Ω) ≤ -(Ω / 8)),
          ← intervalIntegral.integral_of_le (by linarith : Ω / 8 ≤ 4 * Ω),
          ← intervalIntegral.integral_comp_neg (a := Ω / 8) (b := 4 * Ω)]
        exact intervalIntegral.integral_congr fun t _ => by rw [hg_even t]
      rw [hrefl]
      refine stationary_shell_pos (hK_cont.comp continuous_neg) hg_cont (fun _ => norm_nonneg _) hg_nn
        hΩ80 hvlo_ge hvlo_le hb_ge1 (by positivity) ?_ ?_ ?_ hg_win
      · intro t _; exact (Kint_bounds (σ := 1 / 2 + η) (t := -t) hx4 hy1 hy_hi (by linarith) (by linarith)).2.2.1
      · intro t _ ht_lt
        refine (Kint_bounds (σ := 1 / 2 + η) (t := -t) hx4 hy1 hy_hi (by linarith) (by linarith)).2.1
          (v_lo * Ω - t) (by linarith) fun v hv => ?_
        change v_lo * Ω - t ≤ |ω * v + (-t)|
        have h1 : v_lo * Ω - t ≤ ω * v + (-t) := by rw [← hΩ_eq]; nlinarith [hv.1]
        rw [abs_of_nonneg (by linarith)]; linarith
      · intro t _ ht_gt
        refine (Kint_bounds (σ := 1 / 2 + η) (t := -t) hx4 hy1 hy_hi (by linarith) (by linarith)).2.1
          (t - Ω) (by linarith) fun v hv => ?_
        change t - Ω ≤ |ω * v + (-t)|
        have h1 : ω * v + (-t) ≤ -(t - Ω) := by rw [← hΩ_eq]; nlinarith [hv.2]
        rw [abs_of_nonpos (by linarith)]; linarith
  have hJ_le : (J_sh : ℝ) ≤ 4 * X := by
    have hceil_le : (⌈4 * Ω⌉₊ : ℝ) ≤ 100 * x := by
      have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 4 * Ω); linarith
    have hlog2 : (Nat.clog 2 ⌈4 * Ω⌉₊ : ℝ) ≤ 2 * X + 25 := by
      by_cases h0 : Nat.clog 2 ⌈4 * Ω⌉₊ = 0
      · simp [h0]; linarith
      · have hgt1 : 1 < ⌈4 * Ω⌉₊ := by
          by_contra hle; have h1 : ⌈4 * Ω⌉₊ ≤ 1 := by omega
          have : Nat.clog 2 ⌈4 * Ω⌉₊ = 0 := by interval_cases ⌈4 * Ω⌉₊ <;> simp
          exact h0 this
        have hpow_nat : 2 ^ (Nat.clog 2 ⌈4 * Ω⌉₊ - 1) < ⌈4 * Ω⌉₊ :=
          Nat.pow_pred_clog_lt_self 2 hgt1
        have hpow_r : (2 : ℝ) ^ (Nat.clog 2 ⌈4 * Ω⌉₊ - 1) < 100 * x :=
          lt_of_lt_of_le (by exact_mod_cast hpow_nat) hceil_le
        have hL := Real.log_le_log (by positivity) hpow_r.le
        rw [Real.log_pow, Real.log_mul (by norm_num) hx_pos.ne'] at hL
        have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have : Real.exp (1 / 2 : ℝ) ≤ 2 := by
            have := Real.exp_one_lt_d9
            nlinarith [Real.sq_sqrt (Real.exp_pos 1).le,
              show Real.exp (1 / 2 : ℝ) = Real.sqrt (Real.exp 1) by rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; norm_num]
          have := Real.log_le_log (Real.exp_pos _) this; rwa [Real.log_exp] at this
        have hlog100 : Real.log 100 ≤ 10 := by
          have h20 : (100 : ℝ) ≤ Real.exp 10 := by
            rw [show (10 : ℝ) = 3 + 3 + 4 by norm_num, Real.exp_add, Real.exp_add]
            have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            have h3e : (8 : ℝ) ≤ Real.exp 3 := by rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]; nlinarith [Real.exp_pos 1]
            have h4e : (16 : ℝ) ≤ Real.exp 4 := by rw [show (4 : ℝ) = 3 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
            nlinarith
          have := Real.log_le_log (by norm_num) h20; rwa [Real.log_exp] at this
        rw [Nat.cast_sub (by omega : 1 ≤ Nat.clog 2 ⌈4 * Ω⌉₊), Nat.cast_one] at hL
        change ((Nat.clog 2 ⌈4 * Ω⌉₊ : ℝ) - 1) * Real.log 2 ≤ Real.log 100 + X at hL
        nlinarith [hL, hlog2_ge, hlog100, show (1 : ℝ) ≤ (Nat.clog 2 ⌈4 * Ω⌉₊ : ℝ) by exact_mod_cast (show 1 ≤ Nat.clog 2 ⌈4 * Ω⌉₊ by omega)]
    dsimp [J_sh]; push_cast; linarith
  have hW0_term : Real.sqrt (l : ℝ) * (W0 / Real.sqrt Ω) ≤
      Real.sqrt (l : ℝ) + (9 / 4 : ℝ) * Real.sqrt ((l : ℝ) * Ω) * (y / x) +
        (10 : ℝ) ^ τ * ((l : ℝ) * Ω) ^ (τ - 1 / 2) := by
    have hU_nn : 0 ≤ U := by dsimp [U]; positivity
    have hW0_sum : W0 ≤ 1 + (9 / 4 : ℝ) * Ω * (y / x) + U := by
      have hb0_le : Ω * (1 - v_lo) ≤ (9 / 4 : ℝ) * Ω * (y / x) :=
        (mul_le_mul_of_nonneg_left h1mv_le hΩ0.le).trans_eq (by ring)
      exact max_le (by linarith [show 0 ≤ (9 / 4 : ℝ) * Ω * (y / x) by positivity])
        (max_le (by linarith) (max_le (by linarith [show 0 ≤ (9 / 4 : ℝ) * Ω * (y / x) by positivity])
          (by linarith [show 0 ≤ (9 / 4 : ℝ) * Ω * (y / x) by positivity])))
    have h1 : Real.sqrt (l : ℝ) * (1 / Real.sqrt Ω) ≤ Real.sqrt (l : ℝ) :=
      (mul_le_mul_of_nonneg_left ((div_le_one (Real.sqrt_pos.mpr hΩ0)).mpr (Real.one_le_sqrt.mpr (by linarith)))
        (Real.sqrt_nonneg _)).trans_eq (mul_one _)
    have h2 : Real.sqrt (l : ℝ) * (((9 / 4 : ℝ) * Ω * (y / x)) / Real.sqrt Ω) =
        (9 / 4 : ℝ) * Real.sqrt ((l : ℝ) * Ω) * (y / x) := by
      rw [Real.sqrt_mul hl0.le]
      have hsq : Ω / Real.sqrt Ω = Real.sqrt Ω := by rw [div_eq_iff (Real.sqrt_pos.mpr hΩ0).ne', Real.mul_self_sqrt hΩ0.le]
      calc Real.sqrt (l : ℝ) * (((9 / 4 : ℝ) * Ω * (y / x)) / Real.sqrt Ω)
          = (9 / 4 : ℝ) * (Real.sqrt (l : ℝ) * (Ω / Real.sqrt Ω)) * (y / x) := by ring
        _ = (9 / 4 : ℝ) * (Real.sqrt (l : ℝ) * Real.sqrt Ω) * (y / x) := by rw [hsq]
    have h3 : Real.sqrt (l : ℝ) * (U / Real.sqrt Ω) = (10 : ℝ) ^ τ * ((l : ℝ) * Ω) ^ (τ - 1 / 2) := by
      dsimp [U]; have hlΩ_pos : 0 < (l : ℝ) * Ω := mul_pos hl0 hΩ0
      rw [mul_assoc, Real.mul_rpow (by norm_num) hlΩ_pos.le, Real.rpow_sub hlΩ_pos, ← Real.sqrt_eq_rpow, Real.sqrt_mul hl0.le]
      have hsq_l : Real.sqrt (l : ℝ) / (l : ℝ) = 1 / Real.sqrt (l : ℝ) := by
        field_simp [(Real.sqrt_pos.mpr hl0).ne']; exact Real.sq_sqrt hl0.le
      calc Real.sqrt (l : ℝ) * ((10 : ℝ) ^ τ * ((l : ℝ) * Ω) ^ τ / (l : ℝ) / Real.sqrt Ω)
          = (10 : ℝ) ^ τ * ((l : ℝ) * Ω) ^ τ * (Real.sqrt (l : ℝ) / (l : ℝ)) / Real.sqrt Ω := by ring
        _ = (10 : ℝ) ^ τ * ((l : ℝ) * Ω) ^ τ * (1 / Real.sqrt (l : ℝ)) / Real.sqrt Ω := by rw [hsq_l]
        _ = (10 : ℝ) ^ τ * (((l : ℝ) * Ω) ^ τ / (Real.sqrt (l : ℝ) * Real.sqrt Ω)) := by ring
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hW0_sum (Real.sqrt_nonneg Ω)) (Real.sqrt_nonneg (l : ℝ))).trans ?_
    rw [show Real.sqrt (l : ℝ) * ((1 + (9 / 4 : ℝ) * Ω * (y / x) + U) / Real.sqrt Ω) =
      Real.sqrt (l : ℝ) * (1 / Real.sqrt Ω) + Real.sqrt (l : ℝ) * (((9 / 4 : ℝ) * Ω * (y / x)) / Real.sqrt Ω) +
        Real.sqrt (l : ℝ) * (U / Real.sqrt Ω) by ring, h2, h3]; linarith
  have h10τ_ge1 : (1 : ℝ) ≤ (10 : ℝ) ^ τ := Real.one_le_rpow (by norm_num) hτ0.le
  calc Real.sqrt (l : ℝ) * ∫ t in Istat, ‖Kint z1 z2 β (SingleModulusHybrid.lineS η t)‖ * g t
      ≤ Real.sqrt (l : ℝ) * ((1024 * W0 / Real.sqrt Ω + 64 * (J_sh : ℝ)) * (C_sc * η ^ (-(1 / 4 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hshell_raw (Real.sqrt_nonneg _)
    _ = C_sc * η ^ (-(1 / 4 : ℝ)) * (1024 * (Real.sqrt (l : ℝ) * (W0 / Real.sqrt Ω)) + 64 * Real.sqrt (l : ℝ) * (J_sh : ℝ)) := by ring
    _ ≤ C_sc * η ^ (-(1 / 4 : ℝ)) *
          (1024 * (Real.sqrt (l : ℝ) + (9 / 4 : ℝ) * Real.sqrt ((l : ℝ) * Ω) * (y / x) +
            (10 : ℝ) ^ τ * ((l : ℝ) * Ω) ^ (τ - 1 / 2)) + 64 * Real.sqrt (l : ℝ) * (4 * X)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hJ_mul := mul_le_mul_of_nonneg_left hJ_le (by positivity : 0 ≤ 64 * Real.sqrt (l : ℝ))
        linarith [hW0_term, hJ_mul]
    _ ≤ C_stat * η ^ (-(1 / 4 : ℝ)) *
          (Real.sqrt (l : ℝ) * X + Real.sqrt ((l : ℝ) * Ω) * (y / x) + ((l : ℝ) * Ω) ^ (τ - 1 / 2)) := by
        dsimp [C_stat]
        have h1 : Real.sqrt (l : ℝ) ≤ Real.sqrt (l : ℝ) * X := le_mul_of_one_le_right (Real.sqrt_nonneg _) (by linarith)
        have hA : 1024 * Real.sqrt (l : ℝ) + 256 * (Real.sqrt (l : ℝ) * X) ≤ 10000 * (10 : ℝ) ^ τ * (Real.sqrt (l : ℝ) * X) := by
          nlinarith [h1, h10τ_ge1, Real.sqrt_nonneg (l : ℝ)]
        have hB : 1024 * ((9 / 4 : ℝ) * Real.sqrt ((l : ℝ) * Ω) * (y / x)) ≤
            10000 * (10 : ℝ) ^ τ * (Real.sqrt ((l : ℝ) * Ω) * (y / x)) := by
          nlinarith [h10τ_ge1, show 0 ≤ Real.sqrt ((l : ℝ) * Ω) * (y / x) by positivity]
        have hC : 1024 * ((10 : ℝ) ^ τ * ((l : ℝ) * Ω) ^ (τ - 1 / 2)) ≤
            10000 * (10 : ℝ) ^ τ * ((l : ℝ) * Ω) ^ (τ - 1 / 2) := by
          nlinarith [h10τ_ge1, show 0 ≤ ((l : ℝ) * Ω) ^ (τ - 1 / 2) by positivity]
        exact (mul_le_mul_of_nonneg_left (by linarith : 1024 * (Real.sqrt (l : ℝ) + (9 / 4 : ℝ) * Real.sqrt ((l : ℝ) * Ω) * (y / x) +
              (10 : ℝ) ^ τ * ((l : ℝ) * Ω) ^ (τ - 1 / 2)) + 64 * Real.sqrt (l : ℝ) * (4 * X) ≤
            10000 * (10 : ℝ) ^ τ * (Real.sqrt (l : ℝ) * X + Real.sqrt ((l : ℝ) * Ω) * (y / x) + ((l : ℝ) * Ω) ^ (τ - 1 / 2)))
          (by positivity)).trans_eq (by ring)

end MertensRH
