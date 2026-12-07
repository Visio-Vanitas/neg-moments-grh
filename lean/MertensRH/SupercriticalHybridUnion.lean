import MertensRH.SupercriticalHybridLong

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Author: Anon.
Supercritical (`r = 1`, `0 < θ < 1`) weighted tail union bound, compact layer-cake
inequality, and Section 4 stopping-tree threshold calibration, unified over `q = 1` and `3 ≤ q`.
-/
namespace MertensRH
open MeasureTheory Complex Real Set Filter Finset SingleModulusHybrid
open scoped Topology

/-- Unified supercritical weighted tail bound (`r = 1`, `0 < θ < 1`) for `q = 1` and `3 ≤ q`. -/
theorem supercritical_weighted_tail_bound
    (hGRH : DirichletGRH) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {C1H C2H : ℝ} (hC1H : 0 < C1H) (hC2H : 0 < C2H)
    (hHTH : ∀ (η z : ℝ), 0 < η → η ≤ 1 / 4 → 2 ≤ z →
      let P : Finset ℕ := (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime
      let a (p : ℕ) : ℝ := (p : ℝ) ^ (-(1 / 2 : ℝ) - η)
      let E (θp : P → ℝ) : ℂ := ∏ p : P, Complex.exp
        ((((1 / 2) * a p.1 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θp p : ℂ)) +
          (((1 / 2) * (a p.1) ^ 2 / 2 : ℝ) : ℂ) * Complex.exp (4 * Real.pi * Complex.I * (θp p : ℂ)))
      let Mz : ℝ := ∫ θp in torusBox P, ‖E θp‖ ^ 2
      Mz ≤ C1H * (min η⁻¹ (1 + Real.log z)) ^ ((1 / 2 : ℝ) ^ 2) ∧
      ∀ (d : ℕ → ℂ) (m : ℕ), 1 ≤ m →
        let U (θp : P → ℝ) : ℂ := ∑ p : P, d p.1 * Complex.exp (2 * Real.pi * Complex.I * (θp p : ℂ))
        (∫ θp in torusBox P, ‖E θp * (U θp) ^ m‖ ^ 2) ≤
          Mz * (C2H * ((m : ℝ) * (∑ p ∈ P, ‖d p‖ ^ 2) + (∑ p ∈ P, ‖d p‖ / Real.sqrt (p : ℝ)) ^ 2)) ^ m) :
    ∃ K D0_tail Ltail : ℝ, 1 ≤ K ∧ Real.exp 100 ≤ D0_tail ∧ 100 ≤ Ltail ∧
      ∀ (q : ℕ) [NeZero q] (T b η V : ℝ) (i : ℕ) (flag : Bool),
        (q = 1 ∨ 3 ≤ q) → 10 ≤ T → 1 ≤ b → b ≤ T → 0 < (primSet q).card →
        Real.exp 100 ≤ Real.log ((q : ℝ) * b) →
        D0_tail ≤ Real.log ((q : ℝ) * T) →
        θ * Real.log ((q : ℝ) * T) ≤ Real.log ((q : ℝ) * b) →
        K * (Real.log ((q : ℝ) * T)) ^ (-θ) / Real.log (Real.log ((q : ℝ) * T)) ≤ η → η ≤ 1 / 4 →
        Ltail ≤ LLayer (Real.log ((q : ℝ) * T)) i →
        LLayer (Real.log ((q : ℝ) * T)) i / 2 ≤ V → V ≤ 2 * LLayer (Real.log ((q : ℝ) * T)) i →
        let D : ℝ := Real.log ((q : ℝ) * T)
        let L : ℝ := LLayer D i
        let ε : ℝ := if flag then (1 : ℝ) else -1
        let Mbound : ℝ := max 1 C1H * η ^ (-((1 / 2 : ℝ) ^ 2))
        letI := Classical.propDecidable
        hybridAvg q T b (fun χ t => if V < RVal flag D η i χ t then
          ‖dirEval q χ t (PPoly D η ε (1 / 2) i)‖ ^ 2 else 0) ≤
          96 * Real.pi * Mbound * Real.exp (-V - (3 * (1 / θ) / 2) * L / Real.log (2 * L)) := by
  obtain ⟨CGW, C2BS, C3BS, _Dcap, hCGW, hC2BS, hC3BS, _hDcap, hBS_conv, _hYcap, hCover⟩ :=
    supercritical_gw_cover_unified hGRH
  let ρ : ℝ := 1 / θ
  have hρ0 : 0 < ρ := div_pos zero_lt_one hθ0
  have hρ_gt1 : 1 < ρ := (one_lt_div hθ0).mpr hθ1
  let C_block : ℝ := max (Real.exp 1) (256 * 60 * C2BS ^ 2)
  let κ : ℝ := min (1 / 3 : ℝ) (ρ / 2)
  let C' : ℝ := Real.log C_block + 6 * Real.log (6 / κ)
  let C1 : ℝ := C' + 12 / θ
  obtain ⟨hSWA1, hSWA2⟩ := Conjectures.NegMoments.ShortWindowStoppingAlgebra
  obtain ⟨K, D0_swa, V0, hK1, _hD0_swa, _hV0_ge1, hSWA_V0⟩ :=
    (hSWA2 1 θ 1 C1 zero_lt_one hθ0 hθ1.le zero_lt_one).2 hρ_gt1
  obtain ⟨Ltail, hLtail_ge, hLtail_spec⟩ :=
    supercritical_tail_thresholds (θ := θ) (CGW := CGW) (C2BS := C2BS) (C3BS := C3BS) (C2H := C2H) (V0 := V0)
      hθ0 hC2BS hC3BS hC2H
  let D0_tail : ℝ := max D0_swa (max (Real.exp 100) ((2 / (1 - θ)) ^ (2 / (1 - θ))))
  refine ⟨K, D0_tail, Ltail, hK1, (le_max_left ..).trans (le_max_right ..), hLtail_ge, ?_⟩
  intro q _ T b η V i flag hq hT hb hbT hprim hDb_e100 hD_tail hθD_Db hη_lo hη_hi hL_ge hV_lo hV_hi
  classical
  dsimp only
  set D : ℝ := Real.log ((q : ℝ) * T)
  set Db : ℝ := Real.log ((q : ℝ) * b)
  set L : ℝ := LLayer D i
  set ε : ℝ := if flag then (1 : ℝ) else -1
  set Mbound : ℝ := max 1 C1H * η ^ (-((1 / 2 : ℝ) ^ 2))
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by rcases hq with h1 | h3 <;> omega)
  have hb0 : 0 < b := by linarith only [hb]
  have hDb_le_D : Db ≤ D := Real.log_le_log (mul_pos hq0 hb0) (mul_le_mul_of_nonneg_left hbT hq0.le)
  have hD_e100 : Real.exp 100 ≤ D := hDb_e100.trans hDb_le_D
  have hD_swa : D0_swa ≤ D := (le_max_left ..).trans hD_tail
  have hD_pow : (2 / (1 - θ)) ^ (2 / (1 - θ)) ≤ D := ((le_max_right ..).trans (le_max_right ..)).trans hD_tail
  have hD_ge10 : 10 ≤ D := le_trans (by linarith only [Real.add_one_le_exp (100 : ℝ)]) hD_e100
  have hD0 : 0 < D := by linarith only [hD_ge10]
  have hη_c1 : 1 / D ≤ η := by
    have h1 := inv_le_rpow_neg_div_log_sc hθ1 hD_e100 hD_pow
    have hnn : 0 ≤ D ^ (-θ) / Real.log D := by
      have hlogD : 0 < Real.log D := Real.log_pos (by linarith only [hD_ge10])
      positivity
    exact (h1.trans (le_mul_of_one_le_left hnn hK1)).trans (by simpa only [mul_div_assoc] using hη_lo)
  have hη0 : 0 < η := lt_of_lt_of_le (div_pos zero_lt_one hD0) hη_c1
  have hL_ge100 : 100 ≤ L := hLtail_ge.trans hL_ge
  have hL_ge10 : 10 ≤ L := by linarith only [hL_ge100]
  have hV0 : 0 < V := by linarith only [hL_ge100, hV_lo]
  have hV_le_4D : V ≤ 4 * D := by linarith only [hV_hi, LLayer_le_two_D hD0.le i]
  have hA : 0 < η * D := mul_pos hη0 hD0
  set J : ℕ := leastJ_of hA hV0
  have hJ4 : 4 ≤ J := leastJ_ge_four hA hV0
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hJH : HLoss (η * D * (J : ℝ) / V) ≤ (J : ℝ) - 2 := leastJ_H_le hA hV0
  obtain ⟨hV0_le, hdet_max, hlen_26, hlen_28, h1s_le, hθ4V, hsJ_le1, hJ_exp, hU0_base, hUov_base⟩ :=
    hLtail_spec L hL_ge
  have hη_swa : K * D ^ (-1 / ρ) / Real.log D ≤ η := by
    rwa [show -1 / ρ = -θ by dsimp [ρ]; field_simp [hθ0.ne']]
  have hSWA_gap : C1 ≤ Real.log V - ρ * (J : ℝ) :=
    hSWA_V0 D η V J hD_swa hη_swa hη_hi (hV0_le.trans hV_lo) hV_le_4D
      (SingleModulusHybrid.leastJ_spec hA hV0) (SingleModulusHybrid.leastJ_min hA hV0)
  have hC1_pos : 0 < C1 := by
    have hκ0 : 0 < κ := lt_min (by norm_num) (div_pos hρ0 (by norm_num))
    have hκ_le1 : κ ≤ 1 / 3 := min_le_left _ _
    have h1 : 1 ≤ Real.log C_block := by have := Real.log_le_log (Real.exp_pos 1) (le_max_left (Real.exp 1) (256 * 60 * C2BS ^ 2)); rwa [Real.log_exp] at this
    have h2 : 0 < Real.log (6 / κ) := Real.log_pos (by rw [one_lt_div hκ0]; linarith only [hκ_le1])
    dsimp [C1, C']; linarith only [h1, h2, div_pos (show (0 : ℝ) < 12 by norm_num) hθ0]
  have hs_le_log2L : Real.log V ≤ Real.log (2 * L) := Real.log_le_log hV0 hV_hi
  have hJ_le_Jmax : (J : ℝ) ≤ (1 / ρ) * Real.log (2 * L) := by
    have h1 : ρ * (J : ℝ) ≤ Real.log V := by linarith only [hSWA_gap, hC1_pos]
    have h2 := mul_le_mul_of_nonneg_left (h1.trans hs_le_log2L) (inv_nonneg.mpr hρ0.le)
    rw [← mul_assoc, inv_mul_cancel₀ hρ0.ne', one_mul] at h2
    simpa [one_div] using h2
  have hlog2L_ge1 : 1 ≤ Real.log (2 * L) := by
    have h1 : Real.exp 1 ≤ 2 * L := by linarith [Real.exp_one_lt_d9, hL_ge100]
    have h2 := Real.log_le_log (Real.exp_pos 1) h1; rwa [Real.log_exp] at h2
  have hJ_le_V : (J : ℝ) ≤ V := by
    have h1 : (1 / ρ) * Real.log (2 * L) ≤ L / 2 := by
      have hmul := mul_le_mul_of_nonneg_right hsJ_le1 (by linarith only [hL_ge100] : 0 ≤ L / 2)
      rw [div_mul_cancel₀ _ (by linarith only [hL_ge100] : L / 2 ≠ 0), one_mul] at hmul
      exact (le_mul_of_one_le_left (by positivity) hlog2L_ge1).trans hmul
    exact (hJ_le_Jmax.trans h1).trans hV_lo
  have hdet_small : (25 + 9 * CGW + 10 * C3BS + 12 * C2BS) * (1 + (J : ℝ) + Real.log L) ≤ V / (J : ℝ) := by
    have hCdet_nn : 0 ≤ 25 + 9 * CGW + 10 * C3BS + 12 * C2BS := by linarith only [hCGW, hC3BS, hC2BS]
    exact ((mul_le_mul_of_nonneg_left
        (show 1 + (J : ℝ) + Real.log L ≤ 1 + (1 / ρ) * Real.log (2 * L) + Real.log L by linarith only [hJ_le_Jmax])
        hCdet_nn).trans hdet_max).trans
      (div_le_div₀ hV0.le hV_lo hJ0 hJ_le_Jmax)
  set w : ℝ := D / V
  set h : ℝ := (J : ℝ) * w
  have hh0 : 0 < h := mul_pos hJ0 (div_pos hD0 hV0)
  have hε_le1 : |ε| ≤ 1 := by cases flag <;> simp [ε]
  have hP_l2 := PPoly_l2_le hD_ge10 (by norm_num : (0 : ℝ) < 1 / 2) hη0 hη_hi hε_le1 hC1H hC2H i (hHTH η · hη0 hη_hi)
  dsimp only at hP_l2
  have hM_nn : 0 ≤ Mbound := mul_nonneg (le_trans zero_le_one (le_max_left 1 C1H)) (Real.rpow_nonneg hη0.le _)
  have hms : SupercriticalMeanSquare q T b := supercriticalMeanSquare_unified hq hb hprim hDb_e100
  -- Union bound via hCover
  have hunion : hybridAvg q T b (fun χ t => if V < RVal flag D η i χ t then
        ‖dirEval q χ t (PPoly D η ε (1 / 2) i)‖ ^ 2 else 0) ≤
      hybridAvg q T b (fun χ t => if V / (16 * (J : ℝ)) < ‖dirEval q χ t (UOv D η h i)‖ then
        ‖dirEval q χ t (PPoly D η ε (1 / 2) i)‖ ^ 2 else 0) +
      hybridAvg q T b (fun χ t => if V / (16 * (J : ℝ)) < ‖dirEval q χ t (ULong0 D η w h i)‖ then
        ‖dirEval q χ t (PPoly D η ε (1 / 2) i)‖ ^ 2 else 0) +
      ∑ j ∈ Finset.Ico 1 J, hybridAvg q T b (fun χ t =>
        if V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖dirEval q χ t (ULongJ η w h j)‖ then
          ‖dirEval q χ t (PPoly D η ε (1 / 2) i)‖ ^ 2 else 0) := by
    have hP_1 : ∀ n ∈ (PPoly D η ε (1 / 2) i).support, 1 ≤ n := fun n hn => (PPoly_suppBound (η := η) (ε := ε) (k := 1 / 2) hD_ge10 hL_ge10 n hn).1
    have hcontP : ∀ χ : DirichletCharacter ℂ q, Continuous (fun t => ‖dirEval q χ t (PPoly D η ε (1 / 2) i)‖ ^ 2) :=
      fun χ => (continuous_dirEval χ hP_1).norm.pow 2
    let fOv (χ : DirichletCharacter ℂ q) (t : ℝ) :=
      if V / (16 * (J : ℝ)) < ‖dirEval q χ t (UOv D η h i)‖ then ‖dirEval q χ t (PPoly D η ε (1 / 2) i)‖ ^ 2 else 0
    let f0 (χ : DirichletCharacter ℂ q) (t : ℝ) :=
      if V / (16 * (J : ℝ)) < ‖dirEval q χ t (ULong0 D η w h i)‖ then ‖dirEval q χ t (PPoly D η ε (1 / 2) i)‖ ^ 2 else 0
    let fJ (j : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) :=
      if V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖dirEval q χ t (ULongJ η w h j)‖ then
        ‖dirEval q χ t (PPoly D η ε (1 / 2) i)‖ ^ 2 else 0
    have hint_L : ∀ χ ∈ primSet q, IntegrableOn (fun t => if V < RVal flag D η i χ t then
        ‖dirEval q χ t (PPoly D η ε (1 / 2) i)‖ ^ 2 else 0) (Icc T (T + b)) := fun χ _ =>
      integrableOn_ite_continuous_sc (hcontP χ) (isOpen_lt continuous_const (continuous_RVal hGRH flag hD_ge10 hη0 hη_hi i χ)).measurableSet
    have hint_ov : ∀ χ ∈ primSet q, IntegrableOn (fOv χ) (Icc T (T + b)) := fun χ _ =>
      integrableOn_ite_continuous_sc (hcontP χ)
        (isOpen_lt continuous_const (continuous_dirEval χ (fun n hn => (dirSuppBound_UOv_sc D η h i n hn).1)).norm).measurableSet
    have hint_0 : ∀ χ ∈ primSet q, IntegrableOn (f0 χ) (Icc T (T + b)) := fun χ _ =>
      integrableOn_ite_continuous_sc (hcontP χ)
        (isOpen_lt continuous_const (continuous_dirEval χ (fun n hn => (dirSuppBound_ULong0_sc D η w h i n hn).1)).norm).measurableSet
    have hint_j : ∀ j ∈ Finset.Ico 1 J, ∀ χ ∈ primSet q, IntegrableOn (fJ j χ) (Icc T (T + b)) := fun j _ χ _ =>
      integrableOn_ite_continuous_sc (hcontP χ)
        (isOpen_lt continuous_const (continuous_dirEval χ (fun n hn => (dirSuppBound_ULongJ_sc η w h j n hn).1)).norm).measurableSet
    have hint_sumJ : ∀ χ ∈ primSet q, IntegrableOn (fun t => ∑ j ∈ Finset.Ico 1 J, fJ j χ t) (Icc T (T + b)) :=
      fun χ hχ => MeasureTheory.integrable_finsetSum (Finset.Ico 1 J) fun j hj => hint_j j hj χ hχ
    have hint_ov0 : ∀ χ ∈ primSet q, IntegrableOn (fun t => fOv χ t + f0 χ t) (Icc T (T + b)) :=
      fun χ hχ => (hint_ov χ hχ).add (hint_0 χ hχ)
    change _ ≤ hybridAvg q T b fOv + hybridAvg q T b f0 + ∑ j ∈ Finset.Ico 1 J, hybridAvg q T b (fJ j)
    rw [← hybridAvg_finset_sum (Finset.Ico 1 J) fJ hint_j, ← hybridAvg_add hint_ov hint_0, ← hybridAvg_add hint_ov0 hint_sumJ]
    refine hybridAvg_mono hb0 hint_L (fun χ hχ => (hint_ov0 χ hχ).add (hint_sumJ χ hχ)) fun χ hχ t ht => ?_
    have hprim_χ : χ.IsPrimitive := by unfold primSet at hχ; exact (Finset.mem_filter.mp hχ).2
    have hnn_ov : 0 ≤ fOv χ t := by dsimp [fOv]; split_ifs <;> positivity
    have hnn_0 : 0 ≤ f0 χ t := by dsimp [f0]; split_ifs <;> positivity
    have hnn_j : ∀ j ∈ Finset.Ico 1 J, 0 ≤ fJ j χ t := fun j _ => by dsimp [fJ]; split_ifs <;> positivity
    have hnn_sumJ : 0 ≤ ∑ j ∈ Finset.Ico 1 J, fJ j χ t := Finset.sum_nonneg hnn_j
    by_cases hR : V < RVal flag D η i χ t
    · simp only [hR, ↓reduceIte]
      have hcov := hCover q T b η V i J hq hT hb hbT hD_ge10 hη_c1 hη_hi hL_ge10 hV_lo hV_hi hJ4 hJ_le_V hJH hdet_small
        flag χ hprim_χ t ht hR
      dsimp only at hcov
      rcases hcov with h1 | h2 | ⟨j, hj, h3⟩
      · have h1' : V / (16 * (J : ℝ)) < ‖dirEval q χ t (UOv D η h i)‖ := h1
        have : fOv χ t = ‖dirEval q χ t (PPoly D η ε (1 / 2) i)‖ ^ 2 := by dsimp [fOv]; simp only [h1', ↓reduceIte]
        linarith
      · have h2' : V / (16 * (J : ℝ)) < ‖dirEval q χ t (ULong0 D η w h i)‖ := h2
        have : f0 χ t = ‖dirEval q χ t (PPoly D η ε (1 / 2) i)‖ ^ 2 := by dsimp [f0]; simp only [h2', ↓reduceIte]
        linarith
      · have h3' : V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖dirEval q χ t (ULongJ η w h j)‖ := h3
        have hle_sum : ‖dirEval q χ t (PPoly D η ε (1 / 2) i)‖ ^ 2 ≤ ∑ k ∈ Finset.Ico 1 J, fJ k χ t := by
          have h1 := Finset.single_le_sum hnn_j hj
          have heq_j : fJ j χ t = ‖dirEval q χ t (PPoly D η ε (1 / 2) i)‖ ^ 2 := by dsimp [fJ]; simp only [h3', ↓reduceIte]
          linarith
        linarith
    · simp only [hR, ↓reduceIte]; linarith
  obtain ⟨hs_pos, hθms_nn, hlen_main, hlen_ov_bound, hm0_pos, hm0_le, hm0_le_V, hexp_m0⟩ :=
    supercritical_m0_prep hθ0 hθ1.le hDb_e100 hDb_le_D hθD_Db hL_ge100 hV_lo hV_hi hV_le_4D hJ4
      (hSWA1 D Db hDb_e100 hDb_le_D) hlen_26 hlen_28 h1s_le hθ4V
  have hη_le1 : η ≤ 1 := by linarith only [hη_hi]
  have hB_ov := supercritical_UOv (θ := θ) (C3BS := C3BS) (C2H := C2H) (Mbound := Mbound) (ε := ε)
    hms hb0 hD_ge10 hη0 hη_hi hC3BS hC2H hM_nn hL_ge10 hV_lo hV_hi hJ4 hJH
    hm0_le_V hlen_ov_bound hJ_le_Jmax hUov_base hexp_m0
    (fun y hy hyh => (hBS_conv η h hη0 hη_le1 hh0 y hy hyh).2.2) (hP_l2.2 (dOv η h) _ hm0_pos)
  have hB_0 := supercritical_ULong0 (θ := θ) (C2BS := C2BS) (Mbound := Mbound) (ε := ε)
    hms hb0 hD_ge10 hC2BS hM_nn hL_ge10 hV_lo hV_hi hJ4 hJH hθms_nn hm0_le hm0_le_V
    hlen_main hJ_le_Jmax hU0_base hexp_m0
    (fun y hy hyh => ⟨(hBS_conv η h hη0 hη_le1 hh0 y hy hyh).1, (hBS_conv η h hη0 hη_le1 hh0 y hy hyh).2.1⟩) hP_l2.1
  have hB_J := supercritical_ULongJ (θ := θ) (C2BS := C2BS) (Mbound := Mbound) (ε := ε)
    hms hb0 hD_ge10 hη0 hθ0 hθ1.le hC2BS hM_nn hL_ge10 hV_lo hV_hi hJ4 hJH
    hs_pos hθms_nn hlen_main hJ_le_Jmax hsJ_le1 hJ_exp hSWA_gap
    (fun y hy hyh => ⟨(hBS_conv η h hη0 hη_le1 hh0 y hy hyh).1, (hBS_conv η h hη0 hη_le1 hh0 y hy hyh).2.1⟩) hP_l2.1
  dsimp only at hB_ov hB_0 hB_J
  have htot : hybridAvg q T b (fun χ t => if V < RVal flag D η i χ t then
      ‖dirEval q χ t (PPoly D η ε (1 / 2) i)‖ ^ 2 else 0) ≤
      96 * Real.pi * Mbound * Real.exp (-V - 3 * V / (J : ℝ)) := by
    linarith only [hunion, hB_ov, hB_0, hB_J]
  refine htot.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  have hlog2L_pos : 0 < Real.log (2 * L) := by linarith only [hlog2L_ge1]
  have hstep : (3 * ρ / 2) * L / Real.log (2 * L) ≤ 3 * V / (J : ℝ) := by
    have h2 := mul_le_mul_of_nonneg_left (div_le_div₀ hV0.le hV_lo hJ0 hJ_le_Jmax) (by norm_num : (0 : ℝ) ≤ 3)
    linarith only [h2, show 3 * ((L / 2) / ((1 / ρ) * Real.log (2 * L))) = (3 * ρ / 2) * L / Real.log (2 * L) by
      field_simp [hρ0.ne', hlog2L_pos.ne'], show 3 * (V / (J : ℝ)) = 3 * V / (J : ℝ) by ring]
  dsimp [ρ] at hstep; linarith only [hstep]

/-- Compact layer-cake inequality for `hybridAvg` (`r = 1`). -/
theorem compact_layer_cake_sc {q : ℕ} {T b a b' : ℝ} (hb0 : 0 < b) (_hab : a ≤ b')
    {f w : DirichletCharacter ℂ q → ℝ → ℝ}
    (hf : ∀ χ ∈ primSet q, Continuous (f χ)) (hw : ∀ χ ∈ primSet q, Continuous (w χ))
    (hw_nn : ∀ χ ∈ primSet q, ∀ t, 0 ≤ w χ t) :
    letI := Classical.propDecidable
    IntegrableOn (fun V => Real.exp V * hybridAvg q T b (fun χ t => if V < f χ t then w χ t else 0)) (Icc a b') ∧
    hybridAvg q T b (fun χ t => if a < f χ t ∧ f χ t ≤ b' then Real.exp (f χ t) * w χ t else 0) ≤
      Real.exp a * hybridAvg q T b (fun χ t => if a < f χ t then w χ t else 0) +
      ∫ V in Icc a b', Real.exp V * hybridAvg q T b (fun χ t => if V < f χ t then w χ t else 0) := by
  classical
  have hsing : ∀ χ ∈ primSet q,
      IntegrableOn (fun V => Real.exp V * ∫ t in Icc T (T + b), if V < f χ t then w χ t else 0) (Icc a b') ∧
      (∫ t in Icc T (T + b), if a < f χ t ∧ f χ t ≤ b' then Real.exp (f χ t) * w χ t else 0) ≤
        Real.exp a * (∫ t in Icc T (T + b), if a < f χ t then w χ t else 0) +
        ∫ V in Icc a b', Real.exp V * (∫ t in Icc T (T + b), if V < f χ t then w χ t else 0) := fun χ hχ => by
    let g (p : ℝ × ℝ) : ℝ := if p.2 < f χ p.1 then Real.exp p.2 * w χ p.1 else 0
    let μ1 : Measure ℝ := volume.restrict (Icc T (T + b))
    let μ2 : Measure ℝ := volume.restrict (Icc a b')
    have hA : MeasurableSet {p : ℝ × ℝ | p.2 < f χ p.1} :=
      (isOpen_lt continuous_snd ((hf χ hχ).comp continuous_fst)).measurableSet
    have hcont_g : Continuous (fun p : ℝ × ℝ => Real.exp p.2 * w χ p.1) :=
      (Real.continuous_exp.comp continuous_snd).mul ((hw χ hχ).comp continuous_fst)
    have hg_int : Integrable g (μ1.prod μ2) := by
      have hprod_eq : μ1.prod μ2 = (volume : Measure (ℝ × ℝ)).restrict (Icc T (T + b) ×ˢ Icc a b') := by
        dsimp [μ1, μ2]; rw [Measure.prod_restrict, Measure.volume_eq_prod]
      rw [hprod_eq]
      change IntegrableOn g (Icc T (T + b) ×ˢ Icc a b') volume
      have heq : g = Set.indicator {p : ℝ × ℝ | p.2 < f χ p.1} (fun p => Real.exp p.2 * w χ p.1) := by
        ext p; simp [g, Set.indicator]
      rw [heq]; exact (hcont_g.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).indicator hA
    have hpull (V : ℝ) : (∫ t in Icc T (T + b), g (t, V)) =
        Real.exp V * ∫ t in Icc T (T + b), if V < f χ t then w χ t else 0 := by
      rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp [g]; by_cases h : V < f χ t <;> simp [h]
    refine ⟨by simpa only [hpull] using (show IntegrableOn (fun V => ∫ t in Icc T (T + b), g (t, V)) (Icc a b') volume from
        hg_int.integral_prod_right), ?_⟩
    have hpt : ∀ t ∈ Icc T (T + b),
        (if a < f χ t ∧ f χ t ≤ b' then Real.exp (f χ t) * w χ t else 0) ≤
          Real.exp a * (if a < f χ t then w χ t else 0) + ∫ V in Icc a b', g (t, V) := fun t _ => by
      by_cases hft : a < f χ t ∧ f χ t ≤ b'
      · simp only [hft, ↓reduceIte]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun V _ => Real.hasDerivAt_exp V) (Real.continuous_exp.intervalIntegrable a (f χ t))
        rw [intervalIntegral.integral_of_le hft.1.le, integral_Ioc_eq_integral_Ioo] at hftc
        have hmono_V : (∫ V in Ioo a (f χ t), Real.exp V) ≤ ∫ V in Icc a b', if V < f χ t then Real.exp V else 0 := by
          rw [show (∫ V in Ioo a (f χ t), Real.exp V) = ∫ V in Ioo a (f χ t), if V < f χ t then Real.exp V else 0 from
            setIntegral_congr_fun measurableSet_Ioo fun V hV => by simp only [hV.2, ↓reduceIte]]
          have hint_ite : IntegrableOn (fun V : ℝ => if V < f χ t then Real.exp V else 0) (Icc a b') := by
            rw [show (fun V : ℝ => if V < f χ t then Real.exp V else 0) = Set.indicator {V : ℝ | V < f χ t} Real.exp from by
              ext V; simp [Set.indicator]]
            exact (Real.continuous_exp.continuousOn.integrableOn_compact isCompact_Icc).indicator
              (isOpen_lt continuous_id continuous_const).measurableSet
          exact setIntegral_mono_set hint_ite
            (Filter.Eventually.of_forall fun V => by simp only [Pi.zero_apply]; split_ifs <;> positivity)
            (Filter.Eventually.of_forall fun V hV => ⟨hV.1.le, hV.2.le.trans hft.2⟩)
        have hpull_w : (∫ V in Icc a b', if V < f χ t then Real.exp V else 0) * w χ t = ∫ V in Icc a b', g (t, V) := by
          rw [← integral_mul_const]; refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
          dsimp [g]; by_cases hV : V < f χ t <;> simp [hV]
        exact (mul_le_mul_of_nonneg_right (by linarith : Real.exp (f χ t) ≤ Real.exp a +
          ∫ V in Icc a b', if V < f χ t then Real.exp V else 0) (hw_nn χ hχ t)).trans_eq (by rw [add_mul, hpull_w])
      · simp only [hft, ↓reduceIte]
        have h1 : 0 ≤ Real.exp a * (if a < f χ t then w χ t else 0) := by
          split_ifs
          · exact mul_nonneg (Real.exp_pos _).le (hw_nn χ hχ t)
          · simp
        have h2 : 0 ≤ ∫ V in Icc a b', g (t, V) := integral_nonneg fun V => by
          dsimp [g]; split_ifs
          · exact mul_nonneg (Real.exp_pos _).le (hw_nn χ hχ t)
          · exact le_rfl
        linarith
    have hint_lhs : IntegrableOn (fun t => if a < f χ t ∧ f χ t ≤ b' then Real.exp (f χ t) * w χ t else 0) (Icc T (T + b)) :=
      integrableOn_ite_continuous_sc ((Real.continuous_exp.comp (hf χ hχ)).mul (hw χ hχ))
        ((isOpen_lt continuous_const (hf χ hχ)).measurableSet.inter (isClosed_le (hf χ hχ) continuous_const).measurableSet)
    have hint_r1 : IntegrableOn (fun t => Real.exp a * (if a < f χ t then w χ t else 0)) (Icc T (T + b)) :=
      (integrableOn_ite_continuous_sc (hw χ hχ) (isOpen_lt continuous_const (hf χ hχ)).measurableSet).const_mul _
    have hint_r2 : IntegrableOn (fun t => ∫ V in Icc a b', g (t, V)) (Icc T (T + b)) := hg_int.integral_prod_left
    have hint_mono := setIntegral_mono_on hint_lhs (hint_r1.add hint_r2) measurableSet_Icc hpt
    simp only [Pi.add_apply] at hint_mono
    rw [integral_add hint_r1 hint_r2, integral_const_mul] at hint_mono
    have hswap : (∫ t in Icc T (T + b), ∫ V in Icc a b', g (t, V)) = ∫ V in Icc a b', ∫ t in Icc T (T + b), g (t, V) :=
      MeasureTheory.integral_integral_swap (f := fun t V => g (t, V)) hg_int
    rw [hswap] at hint_mono; simpa only [hpull] using hint_mono
  have hrew : (fun V => Real.exp V * hybridAvg q T b (fun χ t => if V < f χ t then w χ t else 0)) =
      fun V => (1 / (b * ((primSet q).card : ℝ))) * ∑ χ ∈ primSet q,
        Real.exp V * ∫ t in Icc T (T + b), if V < f χ t then w χ t else 0 := by
    ext V; unfold hybridAvg; rw [← Finset.mul_sum]; ring
  have hint_all : IntegrableOn (fun V => Real.exp V * hybridAvg q T b (fun χ t => if V < f χ t then w χ t else 0)) (Icc a b') := by
    rw [hrew]; exact (MeasureTheory.integrable_finsetSum (primSet q) fun χ hχ => (hsing χ hχ).1).const_mul _
  refine ⟨hint_all, ?_⟩
  have hint_swap : ∫ V in Icc a b', Real.exp V * hybridAvg q T b (fun χ t => if V < f χ t then w χ t else 0) =
      (1 / (b * ((primSet q).card : ℝ))) * ∑ χ ∈ primSet q,
        ∫ V in Icc a b', Real.exp V * ∫ t in Icc T (T + b), if V < f χ t then w χ t else 0 := by
    rw [hrew, integral_const_mul, MeasureTheory.integral_finsetSum (primSet q) fun χ hχ => (hsing χ hχ).1]
  rw [hint_swap]; unfold hybridAvg
  have hsum_le : ∑ χ ∈ primSet q, ∫ t in Icc T (T + b), (if a < f χ t ∧ f χ t ≤ b' then Real.exp (f χ t) * w χ t else 0) ≤
      Real.exp a * (∑ χ ∈ primSet q, ∫ t in Icc T (T + b), if a < f χ t then w χ t else 0) +
      ∑ χ ∈ primSet q, ∫ V in Icc a b', Real.exp V * ∫ t in Icc T (T + b), if V < f χ t then w χ t else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun χ hχ => (hsing χ hχ).2
  have hmul := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ 1 / (b * ((primSet q).card : ℝ)) by positivity)
  dsimp only
  convert hmul.trans_eq (by rw [mul_add, ← mul_assoc, mul_comm (1 / (b * ((primSet q).card : ℝ))) (Real.exp a), mul_assoc])

/-- Section 4 stopping-tree threshold calibration (`r = 1`, `0 < θ < 1`). -/
theorem supercritical_section4_thresholds {θ Ltail : ℝ} (hθ0 : 0 < θ) :
    ∃ L_star : ℝ, max 1000 Ltail ≤ L_star ∧
      ∀ L : ℝ, L_star ≤ L →
        26 / L ^ 3 ≤ θ / 2 ∧
        40 / L ≤ Real.exp (-3) ∧
        32 * Real.pi * Real.exp 4 * Real.exp (-2 * L) ≤ 1 / L ∧
        Real.exp 1 * 96 * Real.pi * (1 + (3 / 2) * L) *
          Real.exp (-(3 * (1 / θ) / 2) * L / Real.log (2 * L)) ≤ 1 / L := by
  let α : ℝ := 3 * (1 / θ) / 2
  have hα0 : 0 < α := by dsimp [α]; positivity
  have h1 : ∀ᶠ L : ℝ in Filter.atTop, 26 / L ^ 3 ≤ θ / 2 := by
    filter_upwards [Filter.eventually_ge_atTop (max 10 (52 / θ))] with L hL
    have hL10 : 10 ≤ L := (le_max_left ..).trans hL
    have h52 : 52 ≤ θ * L := by
      have := mul_le_mul_of_nonneg_left ((le_max_right ..).trans hL) hθ0.le
      rwa [mul_div_cancel₀ _ hθ0.ne'] at this
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hL3 : L ≤ L ^ 3 := by nlinarith [show (1 : ℝ) ≤ L ^ 2 by nlinarith]
    nlinarith
  have h2 : ∀ᶠ L : ℝ in Filter.atTop, 40 / L ≤ Real.exp (-3) := by
    filter_upwards [Filter.eventually_ge_atTop (40 * Real.exp 3)] with L hL
    have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
    rw [div_le_iff₀ hL0, Real.exp_neg]
    have hm := mul_le_mul_of_nonneg_right hL (inv_nonneg.mpr (Real.exp_pos 3).le)
    rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos 3).ne', mul_one] at hm; linarith
  have h3 : ∀ᶠ L : ℝ in Filter.atTop, 32 * Real.pi * Real.exp 4 * Real.exp (-2 * L) ≤ 1 / L := by
    filter_upwards [Filter.eventually_ge_atTop (max 10 (32 * Real.pi * Real.exp 4))] with L hL
    have hL0 : 0 < L := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10) ((le_max_left ..).trans hL)
    have hC : 32 * Real.pi * Real.exp 4 ≤ L := (le_max_right ..).trans hL
    have hexp_ge : 2 * L ^ 2 ≤ Real.exp (2 * L) := by
      have h1' : (2 * L) ^ 2 / (2 : ℕ).factorial ≤ Real.exp (2 * L) :=
        Real.pow_div_factorial_le_exp (2 * L) (by positivity) 2
      norm_num at h1'; linarith
    have hexp_le : Real.exp (-2 * L) ≤ 1 / (2 * L ^ 2) := by
      rw [show -2 * L = -(2 * L) by ring, Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) hexp_ge
    calc 32 * Real.pi * Real.exp 4 * Real.exp (-2 * L)
        ≤ L * (1 / (2 * L ^ 2)) := mul_le_mul hC hexp_le (Real.exp_pos _).le hL0.le
      _ = 1 / (2 * L) := by field_simp [hL0.ne']
      _ ≤ 1 / L := one_div_le_one_div_of_le hL0 (by linarith)
  have h4 : ∀ᶠ L : ℝ in Filter.atTop,
      Real.exp 1 * 96 * Real.pi * (1 + (3 / 2) * L) * Real.exp (-α * L / Real.log (2 * L)) ≤ 1 / L := by
    let K : ℝ := 3 * Real.exp 1 * 96 * Real.pi
    have hK0 : 0 < K := by dsimp [K]; positivity
    have hpow_log : Filter.Tendsto (fun L : ℝ => (Real.log (2 * L)) ^ 4 / L) Filter.atTop (𝓝 0) := by
      have h1 := (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 4 one_ne_zero).comp
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) Filter.tendsto_id)
      have h2 := h1.const_mul (2 : ℝ)
      simp only [mul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with L hL
      have hL0 : L ≠ 0 := by linarith
      simp only [Function.comp_apply, id_eq, one_mul, add_zero]; field_simp [hL0]
    have hsmall : ∀ᶠ L : ℝ in Filter.atTop, 384 * (Real.log (2 * L)) ^ 4 / (α ^ 4 * L) < 1 := by
      have ht : Filter.Tendsto (fun L : ℝ => (384 / α ^ 4) * ((Real.log (2 * L)) ^ 4 / L)) Filter.atTop (𝓝 0) := by
        simpa using hpow_log.const_mul (384 / α ^ 4)
      filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with L hL
      linarith [show (384 / α ^ 4) * ((Real.log (2 * L)) ^ 4 / L) = 384 * (Real.log (2 * L)) ^ 4 / (α ^ 4 * L) by ring]
    filter_upwards [Filter.eventually_ge_atTop (max 10 K), hsmall] with L hL hsm
    have hL10 : 10 ≤ L := (le_max_left ..).trans hL
    have hKL : K ≤ L := (le_max_right ..).trans hL
    have hL0 : 0 < L := by linarith
    have hlog_pos : 0 < Real.log (2 * L) := Real.log_pos (by linarith)
    set u : ℝ := α * L / Real.log (2 * L)
    have hu0 : 0 < u := div_pos (mul_pos hα0 hL0) hlog_pos
    have hu3_ge : 16 * L ^ 3 ≤ Real.exp u := by
      have h1' : u ^ 4 / (4 : ℕ).factorial ≤ Real.exp u := Real.pow_div_factorial_le_exp u hu0.le 4
      have h16 : 16 * L ^ 3 ≤ u ^ 4 / 24 := by
        have hlt : 384 * (Real.log (2 * L)) ^ 4 < α ^ 4 * L := (div_lt_one (by positivity)).mp hsm
        have hmul : 384 * (Real.log (2 * L)) ^ 4 * L ^ 3 ≤ α ^ 4 * L ^ 4 :=
          (mul_le_mul_of_nonneg_right hlt.le (show 0 ≤ L ^ 3 by positivity)).trans_eq (by ring)
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 24)]
        dsimp [u]; rw [div_pow, mul_pow, le_div_iff₀ (by positivity)]
        linarith [show 16 * L ^ 3 * 24 * (Real.log (2 * L)) ^ 4 = 384 * (Real.log (2 * L)) ^ 4 * L ^ 3 by ring]
      exact h16.trans (by simpa [Nat.factorial] using h1')
    have hexp_le : Real.exp (-α * L / Real.log (2 * L)) ≤ 1 / (16 * L ^ 3) := by
      rw [show -α * L / Real.log (2 * L) = -u by dsimp [u]; ring, Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) hu3_ge
    have hprod : Real.exp 1 * 96 * Real.pi * (1 + (3 / 2) * L) * Real.exp (-α * L / Real.log (2 * L)) ≤
        K * L * (1 / (16 * L ^ 3)) := by
      have ha : Real.exp 1 * 96 * Real.pi * (1 + (3 / 2) * L) ≤ K * L :=
        (mul_le_mul_of_nonneg_left (by linarith : 1 + (3 / 2) * L ≤ 3 * L) (by positivity)).trans_eq (by dsimp [K]; ring)
      exact mul_le_mul ha hexp_le (Real.exp_pos _).le (by positivity)
    refine hprod.trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hL0]
    have hKL2 : K * L ^ 2 ≤ L ^ 3 :=
      (mul_le_mul_of_nonneg_right hKL (show 0 ≤ L ^ 2 by positivity)).trans_eq (by ring)
    have hL3_pos : 0 < L ^ 3 := by positivity
    linarith [show K * L * L = K * L ^ 2 by ring, hKL2, hL3_pos]
  have hall : ∀ᶠ L : ℝ in Filter.atTop,
      26 / L ^ 3 ≤ θ / 2 ∧ 40 / L ≤ Real.exp (-3) ∧
      32 * Real.pi * Real.exp 4 * Real.exp (-2 * L) ≤ 1 / L ∧
      Real.exp 1 * 96 * Real.pi * (1 + (3 / 2) * L) * Real.exp (-α * L / Real.log (2 * L)) ≤ 1 / L := by
    filter_upwards [h1, h2, h3, h4] with L p1 p2 p3 p4; exact ⟨p1, p2, p3, p4⟩
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.mp hall
  exact ⟨max (max 1000 Ltail) L0, le_max_left _ _, fun L hL => hL0 L ((le_max_right _ _).trans hL)⟩

end MertensRH
