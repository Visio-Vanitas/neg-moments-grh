import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Author: Anon.
Abstract adaptive-grid and dyadic-sideband covering lemma on `[Ω/8, 4Ω]` for the stationary shell
of the short-interval oscillatory Mellin kernel.
-/
namespace MertensRH
open MeasureTheory Real Set Filter Finset
open scoped Topology

private lemma grid_cover_integral_le {g : ℝ → ℝ} {A B b_min M_sc u v : ℝ}
    (hg_cont : Continuous g) (hg_nn : ∀ t, 0 ≤ g t)
    (hb0 : 0 < b_min) (hM_nn : 0 ≤ M_sc)
    (hu_ge : A ≤ u) (huv : u ≤ v) (hv_le : v ≤ B)
    (hwin : ∀ T ∈ Icc A B, ∫ t in Icc T (T + b_min), g t ≤ b_min * M_sc) :
    ∫ t in Icc u v, g t ≤ (v - u + b_min) * M_sc := by
  let N : ℕ := ⌊(v - u) / b_min⌋₊ + 1
  have hN_gt : (v - u) / b_min < (N : ℝ) := by dsimp [N]; push_cast; exact Nat.lt_floor_add_one _
  have hv_le_end : v ≤ u + (N : ℝ) * b_min := by
    have := (div_lt_iff₀ hb0).mp hN_gt; linarith
  have hN_le : (N : ℝ) * b_min ≤ v - u + b_min := by
    have hfl : (⌊(v - u) / b_min⌋₊ : ℝ) ≤ (v - u) / b_min := Nat.floor_le (div_nonneg (by linarith) hb0.le)
    have hm := mul_le_mul_of_nonneg_right hfl hb0.le
    rw [div_mul_cancel₀ _ hb0.ne'] at hm
    dsimp [N]; push_cast; linarith
  have hsub : ∫ t in Icc u v, g t ≤ ∫ t in Icc u (u + (N : ℝ) * b_min), g t :=
    MeasureTheory.setIntegral_mono_set hg_cont.integrableOn_Icc (Filter.Eventually.of_forall hg_nn)
      (Filter.Eventually.of_forall fun t ht => ⟨ht.1, ht.2.trans hv_le_end⟩)
  have hsplit : ∀ k : ℕ, k ≤ N →
      ∫ t in Icc u (u + (k : ℝ) * b_min), g t ≤ (k : ℝ) * (b_min * M_sc) := by
    intro k hk; induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero]
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, Set.Ioc_self, MeasureTheory.setIntegral_empty]
    | succ m ih =>
      have hmN : m ≤ N := Nat.le_of_succ_le hk
      have hmid : u ≤ u + (m : ℝ) * b_min := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have hend : u + (m : ℝ) * b_min ≤ u + ((m + 1 : ℕ) : ℝ) * b_min := by push_cast; linarith
      have hadd : ∫ t in Icc u (u + ((m + 1 : ℕ) : ℝ) * b_min), g t =
          (∫ t in Icc u (u + (m : ℝ) * b_min), g t) +
          (∫ t in Icc (u + (m : ℝ) * b_min) (u + (m : ℝ) * b_min + b_min), g t) := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
          MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (hmid.trans hend),
          ← intervalIntegral.integral_of_le hmid,
          ← intervalIntegral.integral_of_le (by linarith : u + (m : ℝ) * b_min ≤ u + (m : ℝ) * b_min + b_min)]
        have hstep_eq : u + ((m + 1 : ℕ) : ℝ) * b_min = u + (m : ℝ) * b_min + b_min := by push_cast; ring
        rw [hstep_eq]
        exact (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hg_cont.intervalIntegrable u (u + (m : ℝ) * b_min))
          (hg_cont.intervalIntegrable (u + (m : ℝ) * b_min) (u + (m : ℝ) * b_min + b_min))).symm
      rw [hadd]
      have hm_le_fl : m ≤ ⌊(v - u) / b_min⌋₊ := by dsimp [N] at hk; omega
      have hTm_le_v : u + (m : ℝ) * b_min ≤ v := by
        have h1 : (m : ℝ) ≤ (v - u) / b_min := (Nat.cast_le.mpr hm_le_fl).trans (Nat.floor_le (div_nonneg (by linarith) hb0.le))
        have h2 := mul_le_mul_of_nonneg_right h1 hb0.le
        rw [div_mul_cancel₀ _ hb0.ne'] at h2; linarith
      have hstep := hwin (u + (m : ℝ) * b_min) ⟨by linarith, hTm_le_v.trans hv_le⟩
      have hrec := ih hmN
      push_cast; linarith
  exact hsub.trans ((hsplit N le_rfl).trans ((mul_le_mul_of_nonneg_right hN_le hM_nn).trans_eq' (by ring)))

/-- Core + left/right dyadic sideband bound on `[Ω/8, 4Ω]` given uniform grid-window
    bounds of step `b_min` and inverse-distance kernel decay away from `[v_lo * Ω, Ω]`. -/
lemma stationary_shell_pos {K g : ℝ → ℝ} {Ω v_lo b_min M_sc : ℝ}
    (hK_cont : Continuous K) (hg_cont : Continuous g)
    (_hK_nn : ∀ t, 0 ≤ K t) (hg_nn : ∀ t, 0 ≤ g t)
    (hΩ : 80 ≤ Ω) (_hvlo_ge : 1 / 4 ≤ v_lo) (hvlo_le : v_lo ≤ 1)
    (hb_ge1 : 1 ≤ b_min) (hM_nn : 0 ≤ M_sc)
    (hK_stat : ∀ t ∈ Icc (Ω / 8) (4 * Ω), K t ≤ 256 / Real.sqrt (1 + Ω))
    (hK_left : ∀ t ∈ Icc (Ω / 8) (4 * Ω), t < v_lo * Ω → K t ≤ 16 / (v_lo * Ω - t))
    (hK_right : ∀ t ∈ Icc (Ω / 8) (4 * Ω), Ω < t → K t ≤ 16 / (t - Ω))
    (hwin : ∀ T ∈ Icc (Ω / 8) (4 * Ω), ∫ t in Icc T (T + b_min), g t ≤ b_min * M_sc) :
    let W0 : ℝ := max 1 (max (Ω * (1 - v_lo)) b_min)
    let J_sh : ℕ := Nat.clog 2 ⌈4 * Ω⌉₊ + 1
    ∫ t in Icc (Ω / 8) (4 * Ω), K t * g t ≤
      (1024 * W0 / Real.sqrt Ω + 64 * (J_sh : ℝ)) * M_sc := by
  intro W0 J_sh
  have hΩ0 : 0 < Ω := by linarith
  have hb0 : 0 < b_min := by linarith
  have hW0_1 : 1 ≤ W0 := le_max_left ..
  have hW0_b0 : Ω * (1 - v_lo) ≤ W0 := (le_max_left _ _).trans (le_max_right _ _)
  have hW0_bmin : b_min ≤ W0 := (le_max_right _ _).trans (le_max_right _ _)
  have hW0_pos : 0 < W0 := by linarith
  have hKg_cont : Continuous (fun t => K t * g t) := hK_cont.mul hg_cont
  have h2J_ge : 4 * Ω ≤ (2 : ℝ) ^ J_sh := by
    have h1 : ⌈4 * Ω⌉₊ ≤ 2 ^ Nat.clog 2 ⌈4 * Ω⌉₊ := Nat.le_pow_clog (by norm_num) _
    have h2 : (⌈4 * Ω⌉₊ : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 ⌈4 * Ω⌉₊ := by exact_mod_cast h1
    have h3 : (2 : ℝ) ^ Nat.clog 2 ⌈4 * Ω⌉₊ ≤ (2 : ℝ) ^ J_sh := pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
    exact (Nat.le_ceil _).trans (h2.trans h3)
  set a0 : ℝ := max (Ω / 8) (v_lo * Ω - W0)
  set c0 : ℝ := min (4 * Ω) (Ω + W0)
  have hvΩ : v_lo * Ω ≤ Ω := mul_le_of_le_one_left hΩ0.le hvlo_le
  have ha0_ge : Ω / 8 ≤ a0 := le_max_left ..
  have hc0_le : c0 ≤ 4 * Ω := min_le_left ..
  have ha0_le_c0 : a0 ≤ c0 := le_min (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))
  have hsplit3 : ∫ t in Icc (Ω / 8) (4 * Ω), K t * g t =
      (∫ t in Icc (Ω / 8) a0, K t * g t) + (∫ t in Icc a0 c0, K t * g t) +
        (∫ t in Icc c0 (4 * Ω), K t * g t) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : Ω / 8 ≤ 4 * Ω),
      ← intervalIntegral.integral_of_le ha0_ge,
      ← intervalIntegral.integral_of_le ha0_le_c0, ← intervalIntegral.integral_of_le hc0_le]
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hKg_cont.intervalIntegrable (Ω / 8) a0)
      (hKg_cont.intervalIntegrable a0 c0)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hKg_cont.intervalIntegrable (Ω / 8) c0)
      (hKg_cont.intervalIntegrable c0 (4 * Ω))
    linarith
  have hcore : ∫ t in Icc a0 c0, K t * g t ≤ (1024 * W0 / Real.sqrt Ω) * M_sc := by
    have hK_c : ∀ t ∈ Icc a0 c0, K t * g t ≤ (256 / Real.sqrt Ω) * g t := fun t ht => by
      have h1 := hK_stat t ⟨ha0_ge.trans ht.1, ht.2.trans hc0_le⟩
      have h2 : 256 / Real.sqrt (1 + Ω) ≤ 256 / Real.sqrt Ω :=
        div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hΩ0) (Real.sqrt_le_sqrt (by linarith))
      exact mul_le_mul_of_nonneg_right (h1.trans h2) (hg_nn t)
    have hint_le : ∫ t in Icc a0 c0, K t * g t ≤ (256 / Real.sqrt Ω) * ∫ t in Icc a0 c0, g t := by
      rw [← MeasureTheory.integral_const_mul]
      exact MeasureTheory.setIntegral_mono_on hKg_cont.integrableOn_Icc (hg_cont.integrableOn_Icc.const_mul _)
        measurableSet_Icc hK_c
    have hgrid := grid_cover_integral_le hg_cont hg_nn hb0 hM_nn ha0_ge ha0_le_c0 hc0_le hwin
    have hlen : c0 - a0 + b_min ≤ 4 * W0 := by
      have hc1 : c0 ≤ Ω + W0 := min_le_right ..
      have ha1 : v_lo * Ω - W0 ≤ a0 := le_max_right ..
      linarith [show Ω - v_lo * Ω = Ω * (1 - v_lo) by ring]
    calc ∫ t in Icc a0 c0, K t * g t
        ≤ (256 / Real.sqrt Ω) * ((c0 - a0 + b_min) * M_sc) :=
          hint_le.trans (mul_le_mul_of_nonneg_left hgrid (by positivity))
      _ ≤ (256 / Real.sqrt Ω) * ((4 * W0) * M_sc) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlen hM_nn) (by positivity)
      _ = (1024 * W0 / Real.sqrt Ω) * M_sc := by ring
  have hleft : ∫ t in Icc (Ω / 8) a0, K t * g t ≤ 32 * (J_sh : ℝ) * M_sc := by
    let pL : ℕ → ℝ := fun j => max (Ω / 8) (v_lo * Ω - (2 : ℝ) ^ j * W0)
    have hpL_anti : ∀ j : ℕ, pL (j + 1) ≤ pL j := fun j => max_le (le_max_left ..) (le_trans (by
      have := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : j ≤ j + 1)) hW0_pos.le
      linarith) (le_max_right ..))
    have hpL_0 : pL 0 = a0 := by simp [pL, a0]
    have hpL_J : pL J_sh = Ω / 8 := max_eq_left (by
      have h1 : 4 * Ω ≤ (2 : ℝ) ^ J_sh * W0 := h2J_ge.trans (le_mul_of_one_le_right (by positivity) hW0_1)
      linarith [hvΩ, h1, hΩ0])
    have hpL_le0 : ∀ m : ℕ, pL m ≤ a0 := by
      intro m; rw [← hpL_0]; induction m with | zero => exact le_rfl | succ n ihn => exact (hpL_anti n).trans ihn
    have htele : ∀ k : ℕ, ∫ t in Icc (pL k) a0, K t * g t =
        ∑ j ∈ Finset.range k, ∫ t in Icc (pL (j + 1)) (pL j), K t * g t := by
      intro k; induction k with
      | zero => rw [hpL_0, Finset.range_zero, Finset.sum_empty, MeasureTheory.integral_Icc_eq_integral_Ioc, Set.Ioc_self,
          MeasureTheory.setIntegral_empty]
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih]
        have hle1 : pL (m + 1) ≤ pL m := hpL_anti m
        have hle2 : pL m ≤ a0 := hpL_le0 m
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
          MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (hle1.trans hle2),
          ← intervalIntegral.integral_of_le hle1, ← intervalIntegral.integral_of_le hle2]
        exact (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hKg_cont.intervalIntegrable (pL (m + 1)) (pL m))
          (hKg_cont.intervalIntegrable (pL m) a0)).symm.trans (add_comm _ _)
    rw [← hpL_J, htele J_sh]
    calc ∑ j ∈ Finset.range J_sh, ∫ t in Icc (pL (j + 1)) (pL j), K t * g t
        ≤ ∑ _j ∈ Finset.range J_sh, (32 * M_sc) := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hflat : pL j ≤ Ω / 8
          · rw [le_antisymm hflat (le_max_left ..), le_antisymm ((hpL_anti j).trans hflat) (le_max_left ..),
              MeasureTheory.integral_Icc_eq_integral_Ioc, Set.Ioc_self, MeasureTheory.setIntegral_empty]; positivity
          · have hgt : Ω / 8 < pL j := lt_of_not_ge hflat
            have hpj_eq : pL j = v_lo * Ω - (2 : ℝ) ^ j * W0 := max_eq_right (by
              by_contra hlt; have : pL j = Ω / 8 := max_eq_left (le_of_not_ge hlt); linarith)
            have hpow_pos : 0 < (2 : ℝ) ^ j * W0 := by positivity
            have hK_sh : ∀ t ∈ Icc (pL (j + 1)) (pL j), K t * g t ≤ (16 / ((2 : ℝ) ^ j * W0)) * g t := fun t ht => by
              have h1 := hK_left t ⟨(le_max_left ..).trans ht.1, ht.2.trans (by rw [hpj_eq]; linarith [hvΩ, hpow_pos, hΩ0])⟩
                (by linarith [ht.2, hpj_eq, hpow_pos])
              have h2 : 16 / (v_lo * Ω - t) ≤ 16 / ((2 : ℝ) ^ j * W0) :=
                div_le_div_of_nonneg_left (by norm_num) hpow_pos (by linarith [ht.2, hpj_eq])
              exact mul_le_mul_of_nonneg_right (h1.trans h2) (hg_nn t)
            have hint_le : ∫ t in Icc (pL (j + 1)) (pL j), K t * g t ≤
                (16 / ((2 : ℝ) ^ j * W0)) * ∫ t in Icc (pL (j + 1)) (pL j), g t := by
              rw [← MeasureTheory.integral_const_mul]
              exact MeasureTheory.setIntegral_mono_on hKg_cont.integrableOn_Icc (hg_cont.integrableOn_Icc.const_mul _)
                measurableSet_Icc hK_sh
            have hgrid := grid_cover_integral_le hg_cont hg_nn hb0 hM_nn (le_max_left ..) (hpL_anti j)
              (by rw [hpj_eq]; linarith [hvΩ, hpow_pos, hΩ0]) hwin
            have hlen : pL j - pL (j + 1) + b_min ≤ 2 * ((2 : ℝ) ^ j * W0) := by
              have h1 : v_lo * Ω - (2 : ℝ) ^ (j + 1) * W0 ≤ pL (j + 1) := le_max_right ..
              have h2j : W0 ≤ (2 : ℝ) ^ j * W0 := le_mul_of_one_le_left hW0_pos.le (one_le_pow₀ (by norm_num))
              have hpow : (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ j * 2 := pow_succ 2 j
              rw [hpow] at h1; rw [hpj_eq]; linarith [h1, h2j, hW0_bmin]
            calc ∫ t in Icc (pL (j + 1)) (pL j), K t * g t
                ≤ (16 / ((2 : ℝ) ^ j * W0)) * ((pL j - pL (j + 1) + b_min) * M_sc) :=
                  hint_le.trans (mul_le_mul_of_nonneg_left hgrid (by positivity))
              _ ≤ (16 / ((2 : ℝ) ^ j * W0)) * ((2 * ((2 : ℝ) ^ j * W0)) * M_sc) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlen hM_nn) (by positivity)
              _ = 32 * M_sc := by field_simp [hpow_pos.ne']; ring
      _ = 32 * (J_sh : ℝ) * M_sc := by simp; ring
  have hright : ∫ t in Icc c0 (4 * Ω), K t * g t ≤ 32 * (J_sh : ℝ) * M_sc := by
    let pR : ℕ → ℝ := fun j => min (4 * Ω) (Ω + (2 : ℝ) ^ j * W0)
    have hpR_mono : ∀ j : ℕ, pR j ≤ pR (j + 1) := fun j => le_min (min_le_left ..) (le_trans (min_le_right ..) (by
      have := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : j ≤ j + 1)) hW0_pos.le
      linarith))
    have hpR_0 : pR 0 = c0 := by simp [pR, c0]
    have hpR_J : pR J_sh = 4 * Ω := min_eq_left (by
      have h1 : 4 * Ω ≤ (2 : ℝ) ^ J_sh * W0 := h2J_ge.trans (le_mul_of_one_le_right (by positivity) hW0_1)
      linarith)
    have hpR_ge0 : ∀ m : ℕ, c0 ≤ pR m := by
      intro m; rw [← hpR_0]; induction m with | zero => exact le_rfl | succ n ihn => exact ihn.trans (hpR_mono n)
    have htele : ∀ k : ℕ, ∫ t in Icc c0 (pR k), K t * g t =
        ∑ j ∈ Finset.range k, ∫ t in Icc (pR j) (pR (j + 1)), K t * g t := by
      intro k; induction k with
      | zero => rw [hpR_0, Finset.range_zero, Finset.sum_empty, MeasureTheory.integral_Icc_eq_integral_Ioc, Set.Ioc_self,
          MeasureTheory.setIntegral_empty]
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih]
        have hle1 : c0 ≤ pR m := hpR_ge0 m
        have hle2 : pR m ≤ pR (m + 1) := hpR_mono m
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
          MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (hle1.trans hle2),
          ← intervalIntegral.integral_of_le hle1, ← intervalIntegral.integral_of_le hle2]
        exact (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hKg_cont.intervalIntegrable c0 (pR m))
          (hKg_cont.intervalIntegrable (pR m) (pR (m + 1)))).symm
    rw [← hpR_J, htele J_sh]
    calc ∑ j ∈ Finset.range J_sh, ∫ t in Icc (pR j) (pR (j + 1)), K t * g t
        ≤ ∑ _j ∈ Finset.range J_sh, (32 * M_sc) := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hflat : 4 * Ω ≤ pR j
          · have hpj4 : pR j = 4 * Ω := le_antisymm (min_le_left ..) hflat
            have hpj14 : pR (j + 1) = 4 * Ω := le_antisymm (min_le_left ..) (hflat.trans (hpR_mono j))
            rw [hpj4, hpj14, MeasureTheory.integral_Icc_eq_integral_Ioc, Set.Ioc_self, MeasureTheory.setIntegral_empty]; positivity
          · have hlt : pR j < 4 * Ω := lt_of_not_ge hflat
            have hpj_eq : pR j = Ω + (2 : ℝ) ^ j * W0 := min_eq_right (by
              by_contra hgt; have : pR j = 4 * Ω := min_eq_left (le_of_not_ge hgt); linarith)
            have hpow_pos : 0 < (2 : ℝ) ^ j * W0 := by positivity
            have hK_sh : ∀ t ∈ Icc (pR j) (pR (j + 1)), K t * g t ≤ (16 / ((2 : ℝ) ^ j * W0)) * g t := fun t ht => by
              have h1 := hK_right t ⟨(by rw [hpj_eq]; linarith : Ω / 8 ≤ pR j).trans ht.1, ht.2.trans (min_le_left ..)⟩
                (by linarith [ht.1, hpj_eq, hpow_pos])
              have h2 : 16 / (t - Ω) ≤ 16 / ((2 : ℝ) ^ j * W0) :=
                div_le_div_of_nonneg_left (by norm_num) hpow_pos (by linarith [ht.1, hpj_eq])
              exact mul_le_mul_of_nonneg_right (h1.trans h2) (hg_nn t)
            have hint_le : ∫ t in Icc (pR j) (pR (j + 1)), K t * g t ≤
                (16 / ((2 : ℝ) ^ j * W0)) * ∫ t in Icc (pR j) (pR (j + 1)), g t := by
              rw [← MeasureTheory.integral_const_mul]
              exact MeasureTheory.setIntegral_mono_on hKg_cont.integrableOn_Icc (hg_cont.integrableOn_Icc.const_mul _)
                measurableSet_Icc hK_sh
            have hgrid := grid_cover_integral_le hg_cont hg_nn hb0 hM_nn (by rw [hpj_eq]; linarith)
              (hpR_mono j) (min_le_left ..) hwin
            have hlen : pR (j + 1) - pR j + b_min ≤ 2 * ((2 : ℝ) ^ j * W0) := by
              have h1 : pR (j + 1) ≤ Ω + (2 : ℝ) ^ (j + 1) * W0 := min_le_right ..
              have h2j : W0 ≤ (2 : ℝ) ^ j * W0 := le_mul_of_one_le_left hW0_pos.le (one_le_pow₀ (by norm_num))
              have hpow : (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ j * 2 := pow_succ 2 j
              rw [hpow] at h1; rw [hpj_eq]; linarith [h1, h2j, hW0_bmin]
            calc ∫ t in Icc (pR j) (pR (j + 1)), K t * g t
                ≤ (16 / ((2 : ℝ) ^ j * W0)) * ((pR (j + 1) - pR j + b_min) * M_sc) :=
                  hint_le.trans (mul_le_mul_of_nonneg_left hgrid (by positivity))
              _ ≤ (16 / ((2 : ℝ) ^ j * W0)) * ((2 * ((2 : ℝ) ^ j * W0)) * M_sc) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlen hM_nn) (by positivity)
              _ = 32 * M_sc := by field_simp [hpow_pos.ne']; ring
      _ = 32 * (J_sh : ℝ) * M_sc := by simp; ring
  rw [hsplit3]; linarith

end MertensRH
