import Conjectures.NegMoments.ShortWindowStoppingAlgebra
import Conjectures.NegMoments.HalvingTreeTiltedHoeffding
import MertensRH.SupercriticalZetaCover

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Author: Anon.
Supercritical (`r = 1`, `0 < θ < 1`, `ρ = 1 / θ > 1`) threshold calibration and
Markov bounds for `UOv`, `ULong0`, and `ULongJ`, unified over `q = 1` and `3 ≤ q`.
-/
namespace MertensRH
open MeasureTheory Complex Real Set Filter Finset SingleModulusHybrid
open scoped Topology

/-- Elementary bound `1 / D ≤ D ^ (-θ) / log D` for `0 < θ < 1` and large `D`. -/
theorem inv_le_rpow_neg_div_log_sc {θ D : ℝ} (hθ1 : θ < 1)
    (hD_e100 : Real.exp 100 ≤ D) (hD_pow : (2 / (1 - θ)) ^ (2 / (1 - θ)) ≤ D) :
    1 / D ≤ D ^ (-θ) / Real.log D := by
  have hD_pos : 0 < D := lt_of_lt_of_le (Real.exp_pos 100) hD_e100
  have hlogD_ge : 100 ≤ Real.log D := by
    have := Real.log_le_log (Real.exp_pos 100) hD_e100; rwa [Real.log_exp] at this
  have hlogD_pos : 0 < Real.log D := by linarith
  set α : ℝ := 1 - θ
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hD_half : 2 / α ≤ D ^ (α / 2) := by
    have h1 := Real.rpow_le_rpow (by positivity) hD_pow (show (0 : ℝ) ≤ α / 2 by positivity)
    rw [← Real.rpow_mul (by positivity)] at h1
    have hexp : 2 / α * (α / 2) = 1 := by field_simp [hα0.ne']
    rw [hexp, Real.rpow_one] at h1; exact h1
  have hlog_le : Real.log D ≤ D ^ α := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hD_pos (α / 2))
    rw [Real.log_rpow hD_pos] at h1
    have h2 : Real.log D ≤ (2 / α) * D ^ (α / 2) := by
      have hm := mul_le_mul_of_nonneg_left (show (α / 2) * Real.log D ≤ D ^ (α / 2) by linarith) (show (0 : ℝ) ≤ 2 / α by positivity)
      rw [← mul_assoc, show 2 / α * (α / 2) = 1 by field_simp [hα0.ne'], one_mul] at hm; exact hm
    have h3 : (2 / α) * D ^ (α / 2) ≤ D ^ (α / 2) * D ^ (α / 2) :=
      mul_le_mul_of_nonneg_right hD_half (Real.rpow_nonneg hD_pos.le _)
    have h4 : D ^ (α / 2) * D ^ (α / 2) = D ^ α := by rw [← Real.rpow_add hD_pos]; congr 1; ring
    linarith
  rw [div_le_div_iff₀ hD_pos hlogD_pos, one_mul]
  have hrew : D ^ (-θ) * D = D ^ α := by
    conv_rhs => rw [show α = -θ + 1 by dsimp [α]; ring]
    rw [Real.rpow_add hD_pos, Real.rpow_one]
  linarith

/-- Asymptotic layer-scale thresholds for the supercritical weighted tail (`r = 1`, `c = 1`). -/
theorem supercritical_tail_thresholds {θ CGW C2BS C3BS C2H V0 : ℝ}
    (hθ0 : 0 < θ) (hC2BS : 0 < C2BS) (hC3BS : 0 < C3BS) (hC2H : 0 < C2H) :
    let ρ : ℝ := 1 / θ
    let C_det : ℝ := 25 + 9 * CGW + 10 * C3BS + 12 * C2BS
    let Jmax (L : ℝ) : ℝ := (1 / ρ) * Real.log (2 * L)
    ∃ Ltail : ℝ, 100 ≤ Ltail ∧
      ∀ L : ℝ, Ltail ≤ L →
        V0 ≤ L / 2 ∧
        C_det * (1 + Jmax L + Real.log L) ≤ (L / 2) / Jmax L ∧
        26 / L ^ 3 ≤ (1 / 10 : ℝ) / Real.log (2 * L) ∧
        28 / L ^ 3 ≤ θ / 2 ∧
        1 / Real.log (L / 2) ≤ θ / 4 ∧
        1 ≤ (θ / 4) * (L / 2) ∧
        Real.log (2 * L) * Jmax L / (L / 2) ≤ 1 ∧
        Jmax L ≤ Real.exp ((L / 2) / Jmax L) ∧
        1024 * C2BS ^ 2 * (Jmax L) ^ 2 * (8 + 6 * Real.log L) / (L / 2) ≤ Real.exp (-(2 / θ) * 4) ∧
        (1024 * (Jmax L) ^ 2 / L ^ 2) * (C2H * (140 * C3BS ^ 2 / L ^ 5)) ≤ Real.exp (-(2 / θ) * 4) := by
  intro ρ C_det Jmax
  have hρ0 : 0 < ρ := div_pos zero_lt_one hθ0
  have hlogL2_atTop : Filter.Tendsto (fun L : ℝ => Real.log (L / 2)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Filter.Tendsto.atTop_div_const (by norm_num) Filter.tendsto_id)
  have hpow_log : ∀ k : ℕ, Filter.Tendsto (fun L : ℝ => (Real.log (2 * L)) ^ k / L) Filter.atTop (𝓝 0) := by
    intro k
    have h1 := (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 k one_ne_zero).comp
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) Filter.tendsto_id)
    have h2 : Filter.Tendsto (fun L : ℝ => 2 * ((Real.log (2 * L)) ^ k / (1 * (2 * L) + 0)))
        Filter.atTop (𝓝 (2 * 0)) := h1.const_mul 2
    simp only [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with L hL
    have hL0 : L ≠ 0 := by linarith
    rw [one_mul, add_zero]; field_simp [hL0]
  have h1 : ∀ᶠ L : ℝ in Filter.atTop, V0 ≤ L / 2 := by
    filter_upwards [Filter.eventually_ge_atTop (2 * V0)] with L hL; linarith
  have h2 : ∀ᶠ L : ℝ in Filter.atTop, C_det * (1 + Jmax L + Real.log L) ≤ (L / 2) / Jmax L := by
    have ht : Filter.Tendsto (fun L : ℝ => 2 * (|C_det| + 1) * (1 / ρ) * (1 + 1 / ρ + 1) *
        ((Real.log (2 * L)) ^ 2 / L)) Filter.atTop (𝓝 0) := by
      simpa using (hpow_log 2).const_mul (2 * (|C_det| + 1) * (1 / ρ) * (1 + 1 / ρ + 1))
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 2), ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with L hL hlt
    have hL0 : 0 < L := lt_of_lt_of_le (Real.exp_pos 2) hL
    have hlog2L_ge : 1 ≤ Real.log (2 * L) := by
      have : Real.exp 1 ≤ 2 * L := le_trans (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 2)) (by linarith)
      have := Real.log_le_log (Real.exp_pos 1) this; rwa [Real.log_exp] at this
    have hJpos : 0 < Jmax L := by dsimp [Jmax]; positivity
    rw [le_div_iff₀ hJpos]
    have hlogL_le : Real.log L ≤ Real.log (2 * L) := Real.log_le_log hL0 (by linarith)
    have hinner : 1 + Jmax L + Real.log L ≤ (1 + 1 / ρ + 1) * Real.log (2 * L) := by
      dsimp [Jmax]; nlinarith [hlog2L_ge, hlogL_le]
    have hprod : C_det * (1 + Jmax L + Real.log L) * Jmax L ≤
        (|C_det| + 1) * (1 / ρ) * (1 + 1 / ρ + 1) * (Real.log (2 * L)) ^ 2 := by
      have hnn : 0 ≤ 1 + Jmax L + Real.log L := by
        have := Real.log_nonneg (le_trans (by linarith [Real.add_one_le_exp (2 : ℝ)]) hL); linarith
      have h1' : C_det * (1 + Jmax L + Real.log L) ≤ (|C_det| + 1) * ((1 + 1 / ρ + 1) * Real.log (2 * L)) :=
        (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C_det]) hnn).trans
          (mul_le_mul_of_nonneg_left hinner (by positivity))
      exact (mul_le_mul_of_nonneg_right h1' hJpos.le).trans_eq (by dsimp [Jmax]; ring)
    have hlt' : 2 * (|C_det| + 1) * (1 / ρ) * (1 + 1 / ρ + 1) * (Real.log (2 * L)) ^ 2 < L := by
      rw [show 2 * (|C_det| + 1) * (1 / ρ) * (1 + 1 / ρ + 1) * ((Real.log (2 * L)) ^ 2 / L) =
          (2 * (|C_det| + 1) * (1 / ρ) * (1 + 1 / ρ + 1) * (Real.log (2 * L)) ^ 2) / L by ring,
        div_lt_iff₀ hL0] at hlt
      linarith
    linarith
  have h3 : ∀ᶠ L : ℝ in Filter.atTop, 26 / L ^ 3 ≤ (1 / 10 : ℝ) / Real.log (2 * L) := by
    have ht : Filter.Tendsto (fun L : ℝ => 260 * ((Real.log (2 * L)) ^ 1 / L)) Filter.atTop (𝓝 0) := by
      simpa using (hpow_log 1).const_mul 260
    filter_upwards [Filter.eventually_ge_atTop (10 : ℝ), ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with L hL hlt
    have hL0 : 0 < L := by linarith
    have hlog2L_pos : 0 < Real.log (2 * L) := Real.log_pos (by linarith)
    rw [div_le_div_iff₀ (by positivity) hlog2L_pos]
    rw [pow_one, mul_div_assoc', div_lt_iff₀ hL0] at hlt
    have hL3 : L ≤ L ^ 3 := by nlinarith [show (1 : ℝ) ≤ L ^ 2 by nlinarith]
    nlinarith
  have h4 : ∀ᶠ L : ℝ in Filter.atTop, 28 / L ^ 3 ≤ θ / 2 := by
    filter_upwards [Filter.eventually_ge_atTop (max 10 (56 / θ))] with L hL
    have hL10 : 10 ≤ L := (le_max_left ..).trans hL
    have h56 : 56 ≤ θ * L := by
      have := mul_le_mul_of_nonneg_left ((le_max_right ..).trans hL) hθ0.le
      rwa [mul_div_cancel₀ _ hθ0.ne'] at this
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hL3 : L ≤ L ^ 3 := by nlinarith [show (1 : ℝ) ≤ L ^ 2 by nlinarith]
    nlinarith
  have h5 : ∀ᶠ L : ℝ in Filter.atTop, 1 / Real.log (L / 2) ≤ θ / 4 := by
    filter_upwards [(tendsto_const_nhds.div_atTop hlogL2_atTop).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < θ / 4))]
      with L hL; exact hL.le
  have h6 : ∀ᶠ L : ℝ in Filter.atTop, 1 ≤ (θ / 4) * (L / 2) := by
    filter_upwards [Filter.eventually_ge_atTop (8 / θ)] with L hL
    have hmul := mul_le_mul_of_nonneg_left hL hθ0.le
    rw [mul_div_cancel₀ _ hθ0.ne'] at hmul
    linarith
  have h8 : ∀ᶠ L : ℝ in Filter.atTop, Real.log (2 * L) * Jmax L / (L / 2) ≤ 1 := by
    have ht : Filter.Tendsto (fun L : ℝ => (2 / ρ) * ((Real.log (2 * L)) ^ 2 / L)) Filter.atTop (𝓝 0) := by
      simpa using (hpow_log 2).const_mul (2 / ρ)
    filter_upwards [Filter.eventually_ge_atTop (10 : ℝ), ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with L hL hlt
    have hL0 : 0 < L := by linarith
    have heq : Real.log (2 * L) * Jmax L / (L / 2) = (2 / ρ) * ((Real.log (2 * L)) ^ 2 / L) := by
      dsimp [Jmax]; field_simp [hL0.ne', hρ0.ne']
    linarith
  have h9 : ∀ᶠ L : ℝ in Filter.atTop, Jmax L ≤ Real.exp ((L / 2) / Jmax L) := by
    have ht : Filter.Tendsto (fun L : ℝ => (2 / ρ ^ 2) * ((Real.log (2 * L)) ^ 2 / L)) Filter.atTop (𝓝 0) := by
      simpa using (hpow_log 2).const_mul (2 / ρ ^ 2)
    filter_upwards [Filter.eventually_ge_atTop (10 : ℝ), ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with L hL hlt
    have hL0 : 0 < L := by linarith
    have hlog2L_pos : 0 < Real.log (2 * L) := Real.log_pos (by linarith)
    have hJpos : 0 < Jmax L := by dsimp [Jmax]; positivity
    have hle1 : Jmax L ≤ (L / 2) / Jmax L := by
      rw [le_div_iff₀ hJpos]
      rw [show (2 / ρ ^ 2) * ((Real.log (2 * L)) ^ 2 / L) = (Jmax L * Jmax L) / (L / 2) by
        dsimp [Jmax]; field_simp [hL0.ne', hρ0.ne'], div_lt_iff₀ (by positivity)] at hlt
      linarith
    exact hle1.trans (by linarith [Real.add_one_le_exp ((L / 2) / Jmax L)])
  have h10 : ∀ᶠ L : ℝ in Filter.atTop,
      1024 * C2BS ^ 2 * (Jmax L) ^ 2 * (8 + 6 * Real.log L) / (L / 2) ≤ Real.exp (-(2 / θ) * 4) := by
    have ht : Filter.Tendsto (fun L : ℝ => (2048 * C2BS ^ 2 * (1 / ρ) ^ 2 * 14) * ((Real.log (2 * L)) ^ 3 / L))
        Filter.atTop (𝓝 0) := by
      simpa only [mul_zero] using (hpow_log 3).const_mul (2048 * C2BS ^ 2 * (1 / ρ) ^ 2 * 14)
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 2),
      ht.eventually (gt_mem_nhds (Real.exp_pos (-(2 / θ) * 4)))] with L hL hlt
    have hL0 : 0 < L := lt_of_lt_of_le (Real.exp_pos 2) hL
    have hlog2L_ge : 1 ≤ Real.log (2 * L) := by
      have : Real.exp 1 ≤ 2 * L := le_trans (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 2)) (by linarith)
      have := Real.log_le_log (Real.exp_pos 1) this; rwa [Real.log_exp] at this
    have h86 : 8 + 6 * Real.log L ≤ 14 * Real.log (2 * L) := by linarith [Real.log_le_log hL0 (show L ≤ 2 * L by linarith)]
    have hstep : 1024 * C2BS ^ 2 * (Jmax L) ^ 2 * (8 + 6 * Real.log L) / (L / 2) ≤
        (2048 * C2BS ^ 2 * (1 / ρ) ^ 2 * 14) * ((Real.log (2 * L)) ^ 3 / L) := by
      have hm := mul_le_mul_of_nonneg_left h86 (by positivity : 0 ≤ 1024 * C2BS ^ 2 * (Jmax L) ^ 2)
      exact (div_le_div_of_nonneg_right hm (by positivity : 0 ≤ L / 2)).trans_eq (by dsimp [Jmax]; field_simp [hL0.ne']; ring)
    exact hstep.trans hlt.le
  have h11 : ∀ᶠ L : ℝ in Filter.atTop,
      (1024 * (Jmax L) ^ 2 / L ^ 2) * (C2H * (140 * C3BS ^ 2 / L ^ 5)) ≤ Real.exp (-(2 / θ) * 4) := by
    have ht : Filter.Tendsto (fun L : ℝ => (1024 * 140 * C2H * C3BS ^ 2 * (1 / ρ) ^ 2) * ((Real.log (2 * L)) ^ 2 / L))
        Filter.atTop (𝓝 0) := by
      simpa only [mul_zero] using (hpow_log 2).const_mul (1024 * 140 * C2H * C3BS ^ 2 * (1 / ρ) ^ 2)
    filter_upwards [Filter.eventually_ge_atTop (10 : ℝ),
      ht.eventually (gt_mem_nhds (Real.exp_pos (-(2 / θ) * 4)))] with L hL hlt
    have hL0 : 0 < L := by linarith
    have hL7 : L ≤ L ^ 7 := by
      have : (1 : ℝ) ≤ L ^ 6 := one_le_pow₀ (by linarith)
      have : L ^ 7 = L * L ^ 6 := by ring
      nlinarith
    have hstep : (1024 * (Jmax L) ^ 2 / L ^ 2) * (C2H * (140 * C3BS ^ 2 / L ^ 5)) ≤
        (1024 * 140 * C2H * C3BS ^ 2 * (1 / ρ) ^ 2) * ((Real.log (2 * L)) ^ 2 / L) := by
      rw [show (1024 * (Jmax L) ^ 2 / L ^ 2) * (C2H * (140 * C3BS ^ 2 / L ^ 5)) =
          (1024 * 140 * C2H * C3BS ^ 2 * (1 / ρ) ^ 2) * ((Real.log (2 * L)) ^ 2 / L ^ 7) by
        dsimp [Jmax]; field_simp [hL0.ne']]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _) hL0 hL7) (by positivity)
    exact hstep.trans hlt.le
  have hall : ∀ᶠ L : ℝ in Filter.atTop,
      V0 ≤ L / 2 ∧ C_det * (1 + Jmax L + Real.log L) ≤ (L / 2) / Jmax L ∧
      26 / L ^ 3 ≤ (1 / 10 : ℝ) / Real.log (2 * L) ∧ 28 / L ^ 3 ≤ θ / 2 ∧
      1 / Real.log (L / 2) ≤ θ / 4 ∧ 1 ≤ (θ / 4) * (L / 2) ∧
      Real.log (2 * L) * Jmax L / (L / 2) ≤ 1 ∧ Jmax L ≤ Real.exp ((L / 2) / Jmax L) ∧
      1024 * C2BS ^ 2 * (Jmax L) ^ 2 * (8 + 6 * Real.log L) / (L / 2) ≤ Real.exp (-(2 / θ) * 4) ∧
      (1024 * (Jmax L) ^ 2 / L ^ 2) * (C2H * (140 * C3BS ^ 2 / L ^ 5)) ≤ Real.exp (-(2 / θ) * 4) := by
    filter_upwards [h1, h2, h3, h4, h5, h6, h8, h9, h10, h11] with L p1 p2 p3 p4 p5 p6 p8 p9 p10 p11
    exact ⟨p1, p2, p3, p4, p5, p6, p8, p9, p10, p11⟩
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.mp hall
  exact ⟨max 100 L0, le_max_left _ _, fun L hL => hL0 L ((le_max_right _ _).trans hL)⟩

/-- Parameter preparation for the base moment `m0 = ⌊(θ - 1 / log V) V⌋₊` (`r = 1`). -/
theorem supercritical_m0_prep {D Db L V θ : ℝ} {J : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hDb_e100 : Real.exp 100 ≤ Db) (hDb_le_D : Db ≤ D) (hθD_Db : θ * D ≤ Db)
    (hL100 : 100 ≤ L) (hV_lo : L / 2 ≤ V) (hV_hi : V ≤ 2 * L) (hV_le_4D : V ≤ 4 * D)
    (hJ4 : 4 ≤ J)
    (hSWA1 : (8 / 10 : ℝ) * Db / Real.log Db ≤ (9 / 10 : ℝ) * D / Real.log (4 * D))
    (hlen_26 : 26 / L ^ 3 ≤ (1 / 10 : ℝ) / Real.log (2 * L))
    (hlen_28 : 28 / L ^ 3 ≤ θ / 2) (h1s_le : 1 / Real.log (L / 2) ≤ θ / 4)
    (hθ4V : 1 ≤ (θ / 4) * (L / 2)) :
    let s : ℝ := Real.log V
    let m0 : ℕ := ⌊(θ - 1 / s) * V⌋₊
    0 < s ∧ 0 ≤ θ - 1 / s ∧
    26 * D / L ^ 3 + (θ - 1 / s) * D ≤ Db - (8 / 10 : ℝ) * Db / Real.log Db ∧
    28 * D / L ^ 3 ≤ Db - (8 / 10 : ℝ) * Db / Real.log Db ∧
    1 ≤ m0 ∧ (m0 : ℝ) ≤ (θ - 1 / s) * V ∧ (m0 : ℝ) ≤ V ∧
    (Real.exp (-(2 / θ) * 4)) ^ m0 ≤ Real.exp (-V - 3 * V / (J : ℝ)) := by
  intro s m0
  have hDb0 : 0 < Db := lt_of_lt_of_le (Real.exp_pos 100) hDb_e100
  have hD0 : 0 < D := lt_of_lt_of_le hDb0 hDb_le_D
  have hV0 : 0 < V := by linarith only [hL100, hV_lo]
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hs_le_log2L : s ≤ Real.log (2 * L) := Real.log_le_log hV0 hV_hi
  have hlogL2_le_s : Real.log (L / 2) ≤ s := Real.log_le_log (by linarith only [hL100]) hV_lo
  have hlogL2_pos : 0 < Real.log (L / 2) := Real.log_pos (by linarith only [hL100])
  have hs_pos : 0 < s := lt_of_lt_of_le hlogL2_pos hlogL2_le_s
  have hs_le_log4D : s ≤ Real.log (4 * D) := Real.log_le_log hV0 hV_le_4D
  have h1s_le_θ4 : 1 / s ≤ θ / 4 := (div_le_div_of_nonneg_left zero_le_one hlogL2_pos hlogL2_le_s).trans h1s_le
  have hθms_nn : 0 ≤ θ - 1 / s := by linarith only [h1s_le_θ4, hθ0]
  have hlen_main : 26 * D / L ^ 3 + (θ - 1 / s) * D ≤ Db - (8 / 10 : ℝ) * Db / Real.log Db := by
    have h2 : (9 / 10 : ℝ) * D / Real.log (4 * D) ≤ (9 / 10 : ℝ) * D / s :=
      div_le_div_of_nonneg_left (by positivity) hs_pos hs_le_log4D
    have h3 : 26 * D / L ^ 3 ≤ (1 / 10 : ℝ) * D / s := by
      have ha := hlen_26.trans (div_le_div_of_nonneg_left (by norm_num) hs_pos hs_le_log2L)
      have hm := mul_le_mul_of_nonneg_right ha hD0.le
      linarith only [hm, show 26 / L ^ 3 * D = 26 * D / L ^ 3 by ring,
        show (1 / 10 : ℝ) / s * D = (1 / 10 : ℝ) * D / s by ring]
    linarith only [hθD_Db, hSWA1, h2, h3, show (θ - 1 / s) * D = θ * D - D / s by ring,
      show (9 / 10 : ℝ) * D / s + (1 / 10 : ℝ) * D / s = D / s by ring]
  have hlen_ov : 28 * D / L ^ 3 ≤ Db - (8 / 10 : ℝ) * Db / Real.log Db := by
    have hlogDb : 100 ≤ Real.log Db := by
      have := Real.log_le_log (Real.exp_pos 100) hDb_e100; rwa [Real.log_exp] at this
    have hsmall : (8 / 10 : ℝ) * Db / Real.log Db ≤ Db / 2 := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
    have h28 : 28 * D / L ^ 3 ≤ (θ / 2) * D := by
      have hm := mul_le_mul_of_nonneg_right hlen_28 hD0.le
      linarith only [hm, show 28 / L ^ 3 * D = 28 * D / L ^ 3 by ring]
    linarith only [hθD_Db, hsmall, h28]
  have hm0_le : (m0 : ℝ) ≤ (θ - 1 / s) * V := Nat.floor_le (mul_nonneg hθms_nn hV0.le)
  have hm0_le_V : (m0 : ℝ) ≤ V := hm0_le.trans (by nlinarith only [hθ1, hV0, div_nonneg zero_le_one hs_pos.le])
  have h1_le_θ4V : 1 ≤ (θ / 4) * V := hθ4V.trans (mul_le_mul_of_nonneg_left hV_lo (by positivity))
  have hm0_ge : (θ / 2) * V ≤ (m0 : ℝ) := by nlinarith only [Nat.sub_one_lt_floor ((θ - 1 / s) * V), h1s_le_θ4, hV0, h1_le_θ4V]
  have hm0_pos : 1 ≤ m0 := by exact_mod_cast (show (1 : ℝ) ≤ (m0 : ℝ) by linarith only [hm0_ge, h1_le_θ4V, hθ0, hV0])
  have hexp_m0 : (Real.exp (-(2 / θ) * 4)) ^ m0 ≤ Real.exp (-V - 3 * V / (J : ℝ)) := by
    rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
    have h1 : (m0 : ℝ) * (-(2 / θ) * 4) ≤ -4 * V := by
      have hm := mul_le_mul_of_nonneg_right hm0_ge (show (0 : ℝ) ≤ (2 / θ) * 4 by positivity)
      linarith only [hm, show θ / 2 * V * (2 / θ * 4) = 4 * V by field_simp [hθ0.ne']]
    have h2 : 3 * V / (J : ℝ) ≤ 3 * V := (div_le_iff₀ hJ0).mpr (by
      have hJ4r : (4 : ℝ) ≤ J := by exact_mod_cast hJ4
      nlinarith only [hJ4r, hV0])
    linarith only [h1, h2]
  exact ⟨hs_pos, hθms_nn, hlen_main, hlen_ov, hm0_pos, hm0_le, hm0_le_V, hexp_m0⟩

/-- Markov bound on `UOv` from `SupercriticalMeanSquare` (`r = 1`). -/
theorem supercritical_UOv {q : ℕ} {T b η V θ C3BS C2H Mbound ε : ℝ} {i J m0 : ℕ}
    (hms : SupercriticalMeanSquare q T b) (hb0 : 0 < b)
    (hD_ge10 : 10 ≤ Real.log ((q : ℝ) * T))
    (hη0 : 0 < η) (hη_hi : η ≤ 1 / 4) (hC3BS : 0 < C3BS) (hC2H : 0 < C2H) (hM_nn : 0 ≤ Mbound)
    (hLi : 10 ≤ LLayer (Real.log ((q : ℝ) * T)) i)
    (hV_lo : LLayer (Real.log ((q : ℝ) * T)) i / 2 ≤ V) (hV_hi : V ≤ 2 * LLayer (Real.log ((q : ℝ) * T)) i)
    (hJ4 : 4 ≤ J) (hJH : HLoss (η * Real.log ((q : ℝ) * T) * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    (hm0_le_V : (m0 : ℝ) ≤ V)
    (hlen_ov : 28 * Real.log ((q : ℝ) * T) / (LLayer (Real.log ((q : ℝ) * T)) i) ^ 3 ≤
      Real.log ((q : ℝ) * b) - (8 / 10 : ℝ) * Real.log ((q : ℝ) * b) / Real.log (Real.log ((q : ℝ) * b)))
    (hJ_le_Jmax : (J : ℝ) ≤ (1 / (1 / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * T)) i))
    (hUov_base : (1024 * ((1 / (1 / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * T)) i)) ^ 2 /
      (LLayer (Real.log ((q : ℝ) * T)) i) ^ 2) * (C2H * (140 * C3BS ^ 2 / (LLayer (Real.log ((q : ℝ) * T)) i) ^ 5)) ≤
      Real.exp (-(2 / θ) * 4))
    (hexp_m0 : (Real.exp (-(2 / θ) * 4)) ^ m0 ≤ Real.exp (-V - 3 * V / (J : ℝ)))
    (hBS3 : ∀ y : ℝ, 0 < y → y ≤ (J : ℝ) * (Real.log ((q : ℝ) * T) / V) →
      |gwWeight η ((J : ℝ) * (Real.log ((q : ℝ) * T) / V)) y - (Real.exp (-(η * y)) - Real.exp (-(2 * y)))| ≤
        C3BS * (y / ((J : ℝ) * (Real.log ((q : ℝ) * T) / V))) * (1 + HLoss (η * ((J : ℝ) * (Real.log ((q : ℝ) * T) / V)))))
    (hl2_ov : ∑ n ∈ (dirMul (PPoly (Real.log ((q : ℝ) * T)) η ε (1 / 2) i)
        (dirPow (UOv (Real.log ((q : ℝ) * T)) η ((J : ℝ) * (Real.log ((q : ℝ) * T) / V)) i) m0)).support,
      ‖dirMul (PPoly (Real.log ((q : ℝ) * T)) η ε (1 / 2) i)
        (dirPow (UOv (Real.log ((q : ℝ) * T)) η ((J : ℝ) * (Real.log ((q : ℝ) * T) / V)) i) m0) n‖ ^ 2 ≤
      Mbound * (C2H * ((m0 : ℝ) * (∑ p ∈ PLayer (Real.log ((q : ℝ) * T)) i,
        ‖dOv η ((J : ℝ) * (Real.log ((q : ℝ) * T) / V)) p‖ ^ 2) +
        (∑ p ∈ PLayer (Real.log ((q : ℝ) * T)) i,
          ‖dOv η ((J : ℝ) * (Real.log ((q : ℝ) * T) / V)) p‖ / Real.sqrt (p : ℝ)) ^ 2)) ^ m0) :
    let D : ℝ := Real.log ((q : ℝ) * T)
    let h : ℝ := (J : ℝ) * (D / V)
    letI := Classical.propDecidable
    hybridAvg q T b (fun χ t => if V / (16 * (J : ℝ)) < ‖dirEval q χ t (UOv D η h i)‖ then
      ‖dirEval q χ t (PPoly D η ε (1 / 2) i)‖ ^ 2 else 0) ≤
      32 * Real.pi * Mbound * Real.exp (-V - 3 * V / (J : ℝ)) := by
  intro D h
  set L : ℝ := LLayer D i
  have hD0 : 0 < D := by linarith
  have hL0 : 0 < L := by linarith
  have hV0 : 0 < V := by linarith
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hP_supp := PPoly_suppBound (η := η) (ε := ε) (k := 1 / 2) hD_ge10 hLi
  have hsupp : DirSuppBound (dirMul (PPoly D η ε (1 / 2) i) (dirPow (UOv D η h i) m0))
      (Real.exp (28 * D / L ^ 3)) := by
    have h1 := dirSuppBound_mul hP_supp (dirSuppBound_pow (Real.one_le_exp (by positivity)) (dirSuppBound_UOv_sc D η h i) m0)
    refine fun n hn => ⟨(h1 n hn).1, (h1 n hn).2.trans ?_⟩
    rw [← Real.exp_nat_mul, ← Real.exp_add]; apply Real.exp_le_exp.mpr
    have hterm : (m0 : ℝ) * (D / L ^ 4) ≤ 2 * D / L ^ 3 :=
      (mul_le_mul_of_nonneg_right (hm0_le_V.trans hV_hi) (by positivity : 0 ≤ D / L ^ 4)).trans_eq (by field_simp [hL0.ne'])
    change 26 * D / L ^ 3 + (m0 : ℝ) * (D / L ^ 4) ≤ 28 * D / L ^ 3
    linarith [show 26 * D / L ^ 3 + 2 * D / L ^ 3 = 28 * D / L ^ 3 by ring]
  have hmk := hybridAvg_markov_gen hms hb0 (Real.one_le_exp (by positivity)) (by rwa [Real.log_exp])
    (by positivity : 0 < V / (16 * (J : ℝ))) _ _ m0 (fun n hn => (hP_supp n hn).1)
    (fun n hn => (dirSuppBound_UOv_sc D η h i n hn).1) hsupp
  refine hmk.trans ?_
  have hov_b := UOv_l2_bounds hC3BS hD_ge10 hη0 hη_hi hLi hV_lo hV_hi hJ4 hJH hBS3
  change (∑ p ∈ PLayer D i, ‖dOv η h p‖ / Real.sqrt (p : ℝ)) ≤ 10 * C3BS / L ^ 3 ∧
      (∑ p ∈ PLayer D i, ‖dOv η h p‖ ^ 2) ≤ 20 * C3BS ^ 2 / L ^ 6 at hov_b
  have hinner : C2H * ((m0 : ℝ) * ∑ p ∈ PLayer D i, ‖dOv η h p‖ ^ 2 +
      (∑ p ∈ PLayer D i, ‖dOv η h p‖ / Real.sqrt (p : ℝ)) ^ 2) ≤ C2H * (140 * C3BS ^ 2 / L ^ 5) := by
    apply mul_le_mul_of_nonneg_left _ hC2H.le
    have ha : (m0 : ℝ) * ∑ p ∈ PLayer D i, ‖dOv η h p‖ ^ 2 ≤ 40 * C3BS ^ 2 / L ^ 5 :=
      (mul_le_mul (hm0_le_V.trans hV_hi) hov_b.2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq
        (by field_simp [hL0.ne']; ring)
    have hb' : (∑ p ∈ PLayer D i, ‖dOv η h p‖ / Real.sqrt (p : ℝ)) ^ 2 ≤ 100 * C3BS ^ 2 / L ^ 5 := by
      refine (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hov_b.1 2).trans ?_
      rw [show (10 * C3BS / L ^ 3) ^ 2 = 100 * C3BS ^ 2 / L ^ 6 by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by
        have hL6 : L ^ 6 = L ^ 5 * L := by ring
        nlinarith [show (0 : ℝ) < L ^ 5 by positivity])
    linarith [show 40 * C3BS ^ 2 / L ^ 5 + 100 * C3BS ^ 2 / L ^ 5 = 140 * C3BS ^ 2 / L ^ 5 by ring]
  have htau : 1 / (V / (16 * (J : ℝ))) ^ 2 ≤ 1024 * ((1 / (1 / θ)) * Real.log (2 * L)) ^ 2 / L ^ 2 := by
    rw [show 1 / (V / (16 * (J : ℝ))) ^ 2 = 256 * (J : ℝ) ^ 2 / V ^ 2 by field_simp [hV0.ne', hJ0.ne']; ring]
    exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hJ0.le hJ_le_Jmax 2) (by norm_num))
      (by positivity) (pow_le_pow_left₀ (by positivity) hV_lo 2)).trans_eq (by ring)
  have hinner_nn : 0 ≤ C2H * ((m0 : ℝ) * ∑ p ∈ PLayer D i, ‖dOv η h p‖ ^ 2 +
      (∑ p ∈ PLayer D i, ‖dOv η h p‖ / Real.sqrt (p : ℝ)) ^ 2) :=
    mul_nonneg hC2H.le (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _))
  have hpow := pow_le_pow_left₀ (mul_nonneg (by positivity) hinner_nn) ((mul_le_mul htau hinner hinner_nn (by positivity)).trans hUov_base) m0
  rw [mul_pow] at hpow
  calc (1 / (V / (16 * (J : ℝ))) ^ 2) ^ m0 * (32 * Real.pi * ∑ n ∈ (dirMul (PPoly D η ε (1 / 2) i) (dirPow (UOv D η h i) m0)).support,
          ‖dirMul (PPoly D η ε (1 / 2) i) (dirPow (UOv D η h i) m0) n‖ ^ 2)
      ≤ 32 * Real.pi * Mbound * ((1 / (V / (16 * (J : ℝ))) ^ 2) ^ m0 *
          (C2H * ((m0 : ℝ) * ∑ p ∈ PLayer D i, ‖dOv η h p‖ ^ 2 +
            (∑ p ∈ PLayer D i, ‖dOv η h p‖ / Real.sqrt (p : ℝ)) ^ 2)) ^ m0) :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl2_ov (by positivity)) (by positivity)).trans_eq (by ring)
    _ ≤ 32 * Real.pi * Mbound * Real.exp (-V - 3 * V / (J : ℝ)) :=
        mul_le_mul_of_nonneg_left (hpow.trans hexp_m0) (by positivity)

end MertensRH
