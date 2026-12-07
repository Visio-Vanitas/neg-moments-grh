import MertensRH.SupercriticalHybridExit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Author: Anon.
Supercritical (`r = 1`, `0 < θ < 1`) single-modulus hybrid negative moment for both
`q = 1` (`ζ`) and `3 ≤ q` (primitive Dirichlet `L`-functions), on positive windows `[T, T + b]`
and reflected negative windows `[-(T + b), -T]`.
-/
namespace MertensRH
open MeasureTheory Complex Real Set Filter Finset SingleModulusHybrid
open scoped Topology

/-- Unified supercritical (`r = 1`, `0 < θ < 1`) single-modulus hybrid negative moment for both
`q = 1` (`ζ`) and `3 ≤ q` (primitive Dirichlet `L`-functions), on `[T, T + b]`. -/
theorem supercritical_single_modulus_moment
    (hGRH : DirichletGRH) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (flag : Bool) :
    ∃ C K D0 : ℝ, 0 < C ∧ 1 ≤ K ∧ Real.exp 100 ≤ D0 ∧
      ∀ (q : ℕ) [NeZero q] (T b η : ℝ), (q = 1 ∨ 3 ≤ q) → 10 ≤ T → 1 ≤ b → b ≤ T →
        0 < (ApAllModuli.primSet q).card →
        D0 ≤ Real.log ((q : ℝ) * b) →
        θ * Real.log ((q : ℝ) * T) ≤ Real.log ((q : ℝ) * b) →
        K * (Real.log ((q : ℝ) * T)) ^ (-θ) / Real.log (Real.log ((q : ℝ) * T)) ≤ η → η ≤ 1 / 4 →
        (1 / (b * ((ApAllModuli.primSet q).card : ℝ))) *
          ∑ χ ∈ ApAllModuli.primSet q, ∫ t in Icc T (T + b),
            ‖ApAllModuli.Fg flag χ (lineS η t)‖ ≤ C * η ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C1H, C2H, hC1H, hC2H, hHTH_raw⟩ := Conjectures.NegMoments.HalvingTreeTiltedHoeffding (1 / 2) (by norm_num)
  obtain ⟨_CGW, _C2BS, _C3BS, Dcap, _hCGW, _hC2BS, _hC3BS, _hDcap_e100, _hBS, hYcap, _hCover⟩ :=
    supercritical_gw_cover_unified hGRH
  obtain ⟨K, D0_tail, Ltail, hK1, _hD0_tail_e100, _hLtail_ge, htail_bound⟩ :=
    supercritical_weighted_tail_bound hGRH hθ0 hθ1 hC1H hC2H hHTH_raw
  obtain ⟨L_star, hLstar_ge, hLstar_spec⟩ := supercritical_section4_thresholds (Ltail := Ltail) hθ0
  let C : ℝ := (32 * Real.pi * Real.exp (L_star + 1) + 1) * max 1 C1H
  let D0 : ℝ := max (max Dcap D0_tail) (max (max (Real.exp 100) L_star) ((2 / (1 - θ)) ^ (2 / (1 - θ))))
  refine ⟨C, K, D0, by positivity, hK1,
    ((le_max_left ..).trans (le_max_left ..)).trans (le_max_right ..), ?_⟩
  intro q _ T b η hq hT hb hbT hprim hDb_D0 hθD_Db hη_lo hη_hi
  classical
  set D : ℝ := Real.log ((q : ℝ) * T)
  set Db : ℝ := Real.log ((q : ℝ) * b)
  set ε : ℝ := if flag then (1 : ℝ) else -1
  set Mbound : ℝ := max 1 C1H * η ^ (-((1 / 2 : ℝ) ^ 2))
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by rcases hq with h1 | h3 <;> omega)
  have hb0 : 0 < b := by linarith
  have hDb_le_D : Db ≤ D := Real.log_le_log (mul_pos hq0 hb0) (mul_le_mul_of_nonneg_left hbT hq0.le)
  have hDb_e100 : Real.exp 100 ≤ Db := (((le_max_left ..).trans (le_max_left ..)).trans (le_max_right ..)).trans hDb_D0
  have hD_Dcap : Dcap ≤ D := ((le_max_left ..).trans (le_max_left ..)).trans (hDb_D0.trans hDb_le_D)
  have hD_tail : D0_tail ≤ D := ((le_max_right ..).trans (le_max_left ..)).trans (hDb_D0.trans hDb_le_D)
  have hD_Lstar : L_star ≤ D := (((le_max_right ..).trans (le_max_left ..)).trans (le_max_right ..)).trans (hDb_D0.trans hDb_le_D)
  have hD_pow : (2 / (1 - θ)) ^ (2 / (1 - θ)) ≤ D := ((le_max_right ..).trans (le_max_right ..)).trans (hDb_D0.trans hDb_le_D)
  have hD_e100 : Real.exp 100 ≤ D := hDb_e100.trans hDb_le_D
  have hD_ge10 : 10 ≤ D := le_trans (by linarith [Real.add_one_le_exp (100 : ℝ)]) hD_e100
  have hD0_pos : 0 < D := by linarith
  have hη_c1 : 1 / D ≤ η := by
    have h1 := inv_le_rpow_neg_div_log_sc hθ1 hD_e100 hD_pow
    have hnn : 0 ≤ D ^ (-θ) / Real.log D := by have := Real.log_pos (show 1 < D by linarith); positivity
    exact (h1.trans (le_mul_of_one_le_left hnn hK1)).trans (by simpa only [mul_div_assoc] using hη_lo)
  have hη0 : 0 < η := lt_of_lt_of_le (div_pos zero_lt_one hD0_pos) hη_c1
  have hLstar_1000 : 1000 ≤ L_star := (le_max_left _ _).trans hLstar_ge
  have hLstar_tail : Ltail ≤ L_star := (le_max_right _ _).trans hLstar_ge
  have hM_nn : 0 ≤ Mbound := by dsimp [Mbound]; positivity
  have hε_le1 : |ε| ≤ 1 := by cases flag <;> simp [ε]
  have hP_l2 : ∀ j : ℕ, ∑ n ∈ (PPoly D η ε (1 / 2) j).support, ‖PPoly D η ε (1 / 2) j n‖ ^ 2 ≤ Mbound := fun j =>
    (PPoly_l2_le hD_ge10 (by norm_num) hη0 hη_hi hε_le1 hC1H hC2H j (hHTH_raw η · hη0 hη_hi)).1
  have hprim_eq : ApAllModuli.primSet q = primSet q := by ext χ; simp [ApAllModuli.primSet, primSet]
  have hprim' : 0 < (primSet q).card := hprim_eq ▸ hprim
  have hms : SupercriticalMeanSquare q T b := supercriticalMeanSquare_unified hq hb hprim' hDb_e100
  have hex_I : ∃ i : ℕ, LLayer D i < L_star := by
    let k : ℕ := ⌈2 * D / L_star⌉₊ + 1
    refine ⟨k, ?_⟩; unfold LLayer; rw [div_lt_iff₀ (by positivity)]
    have hk_gt : 2 * D / L_star < (k : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by dsimp [k]; push_cast; linarith)
    have h2k : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have hmul := mul_lt_mul_of_pos_left (hk_gt.trans h2k) (show 0 < L_star by linarith)
    rwa [mul_div_cancel₀ _ (show L_star ≠ 0 by linarith)] at hmul
  let I : ℕ := Nat.find hex_I
  have hI_lt : LLayer D I < L_star := Nat.find_spec hex_I
  have hI_min : ∀ i < I, L_star ≤ LLayer D i := fun i hi => le_of_not_gt (Nat.find_min hex_I hi)
  have hI_pos : 1 ≤ I := by
    by_contra h0; have hI0 : I = 0 := by omega
    rw [hI0, LLayer, pow_zero, div_one] at hI_lt; linarith
  have hL_Iprev : L_star ≤ LLayer D (I - 1) := hI_min (I - 1) (by omega)
  have hpart : hybridAvg q T b (fun χ t => Real.exp (YVal flag χ η t)) ≤
      hybridAvg q T b (fun χ t => if Surv flag D η I χ t then Real.exp (YVal flag χ η t) else 0) +
      ∑ i ∈ Finset.range I,
        (hybridAvg q T b (fun χ t => if BlockExit flag D η i χ t then Real.exp (YVal flag χ η t) else 0) +
         hybridAvg q T b (fun χ t => if ResidExit flag D η i χ t then Real.exp (YVal flag χ η t) else 0)) := by
    have hcontY : ∀ χ : DirichletCharacter ℂ q, Continuous (fun t => Real.exp (YVal flag χ η t)) :=
      fun χ => Real.continuous_exp.comp (continuous_YVal hGRH flag χ hη0 hη_hi)
    have hint_Y : ∀ χ ∈ primSet q, IntegrableOn (fun t => Real.exp (YVal flag χ η t)) (Icc T (T + b)) :=
      fun χ _ => (hcontY χ).continuousOn.integrableOn_compact isCompact_Icc
    have hint_S : ∀ χ ∈ primSet q, IntegrableOn (fun t => if Surv flag D η I χ t then Real.exp (YVal flag χ η t) else 0) (Icc T (T + b)) :=
      fun χ _ => integrableOn_ite_continuous_sc (hcontY χ) (measurableSet_Surv_sc hGRH flag hD_ge10 hη0 hη_hi I χ)
    have hint_B : ∀ i ∈ Finset.range I, ∀ χ ∈ primSet q, IntegrableOn (fun t =>
        if BlockExit flag D η i χ t then Real.exp (YVal flag χ η t) else 0) (Icc T (T + b)) := fun i _ χ _ => by
      refine integrableOn_ite_continuous_sc (hcontY χ) ?_
      have h2 : MeasurableSet {t : ℝ | i = 0 ∨ RVal flag D η (i - 1) χ t ≤ LLayer D i} := by
        by_cases hi0 : i = 0
        · simp [hi0]
        · rw [show {t : ℝ | i = 0 ∨ RVal flag D η (i - 1) χ t ≤ LLayer D i} = {t : ℝ | RVal flag D η (i - 1) χ t ≤ LLayer D i} by ext t; simp [hi0]]
          exact (isClosed_le (continuous_RVal hGRH flag hD_ge10 hη0 hη_hi (i - 1) χ) continuous_const).measurableSet
      unfold BlockExit; dsimp only
      exact (measurableSet_GoodBlocks_sc hD_ge10 η ε i χ).inter (h2.inter
        (isOpen_lt continuous_const (continuous_dirEval χ (BPoly_support_ge_one_sc hD_ge10 i)).norm).measurableSet)
    have hint_R : ∀ i ∈ Finset.range I, ∀ χ ∈ primSet q, IntegrableOn (fun t =>
        if ResidExit flag D η i χ t then Real.exp (YVal flag χ η t) else 0) (Icc T (T + b)) := fun i _ χ _ => by
      refine integrableOn_ite_continuous_sc (hcontY χ) ?_
      unfold ResidExit; dsimp only
      exact (measurableSet_GoodBlocks_sc hD_ge10 η ε (i + 1) χ).inter
        ((isOpen_lt continuous_const (continuous_RVal hGRH flag hD_ge10 hη0 hη_hi i χ)).measurableSet.inter
          (isClosed_le (continuous_RVal hGRH flag hD_ge10 hη0 hη_hi i χ) continuous_const).measurableSet)
    have hint_BR : ∀ i ∈ Finset.range I, ∀ χ ∈ primSet q, IntegrableOn (fun t =>
        (if BlockExit flag D η i χ t then Real.exp (YVal flag χ η t) else 0) +
        (if ResidExit flag D η i χ t then Real.exp (YVal flag χ η t) else 0)) (Icc T (T + b)) :=
      fun i hi χ hχ => (hint_B i hi χ hχ).add (hint_R i hi χ hχ)
    have hint_sum : ∀ χ ∈ primSet q, IntegrableOn (fun t => ∑ i ∈ Finset.range I,
        ((if BlockExit flag D η i χ t then Real.exp (YVal flag χ η t) else 0) +
         (if ResidExit flag D η i χ t then Real.exp (YVal flag χ η t) else 0))) (Icc T (T + b)) :=
      fun χ hχ => MeasureTheory.integrable_finsetSum (Finset.range I) fun i hi => hint_BR i hi χ hχ
    have hrew_sum : ∑ i ∈ Finset.range I,
        (hybridAvg q T b (fun χ t => if BlockExit flag D η i χ t then Real.exp (YVal flag χ η t) else 0) +
         hybridAvg q T b (fun χ t => if ResidExit flag D η i χ t then Real.exp (YVal flag χ η t) else 0)) =
        hybridAvg q T b (fun χ t => ∑ i ∈ Finset.range I,
          ((if BlockExit flag D η i χ t then Real.exp (YVal flag χ η t) else 0) +
           (if ResidExit flag D η i χ t then Real.exp (YVal flag χ η t) else 0))) := by
      rw [hybridAvg_finset_sum (Finset.range I) _ hint_BR]
      exact Finset.sum_congr rfl fun i hi => (hybridAvg_add (hint_B i hi) (hint_R i hi)).symm
    rw [hrew_sum, ← hybridAvg_add hint_S hint_sum]
    refine hybridAvg_mono hb0 hint_Y (fun χ hχ => (hint_S χ hχ).add (hint_sum χ hχ)) fun χ hχ t ht => ?_
    have hprim_χ : χ.IsPrimitive := by unfold primSet at hχ; exact (Finset.mem_filter.mp hχ).2
    exact halving_tree_partition_sc flag hD_ge10 χ t
      (hYcap q T b η hq hT hb hbT hD_Dcap hη_c1 hη_hi flag χ hprim_χ t ht) I _ (Real.exp_pos _).le
  have hsurv_le : hybridAvg q T b (fun χ t => if Surv flag D η I χ t then Real.exp (YVal flag χ η t) else 0) ≤
      32 * Real.pi * Real.exp (L_star + 1) * Mbound := by
    have hLprev10 : 10 ≤ LLayer D (I - 1) := by linarith
    have hP_supp := PPoly_suppBound (η := η) (ε := ε) (k := 1 / 2) hD_ge10 hLprev10
    have hpt : hybridAvg q T b (fun χ t => if Surv flag D η I χ t then Real.exp (YVal flag χ η t) else 0) ≤
        Real.exp (L_star + 1) * hybridAvg q T b (fun χ t => ‖dirEval q χ t (PPoly D η ε (1 / 2) (I - 1))‖ ^ 2) := by
      rw [← hybridAvg_const_mul]
      refine hybridAvg_mono hb0
        (fun χ _ => integrableOn_ite_continuous_sc (Real.continuous_exp.comp (continuous_YVal hGRH flag χ hη0 hη_hi))
          (measurableSet_Surv_sc hGRH flag hD_ge10 hη0 hη_hi I χ))
        (fun χ _ => (continuous_const.mul ((continuous_dirEval χ (fun n hn => (hP_supp n hn).1)).norm.pow 2)).continuousOn.integrableOn_compact isCompact_Icc)
        fun χ _ t _ => ?_
      by_cases hs : Surv flag D η I χ t
      · simp only [hs, ↓reduceIte]
        have hR_le : RVal flag D η (I - 1) χ t ≤ L_star := (surv_prev_R_sc flag D η hI_pos χ t hs).trans hI_lt.le
        have hPlb := PPoly_lower hD_ge10 (by norm_num : (0 : ℝ) < 1 / 2) le_rfl hLprev10 χ t
          (fun j hj => surv_goodBlocks_sc flag D η I χ t hs j (by omega))
        rw [show YVal flag χ η t = RVal flag D η (I - 1) χ t + (SVal D η ε (I - 1) χ t).re by unfold RVal; ring, Real.exp_add]
        exact (mul_le_mul (Real.exp_le_exp.mpr hR_le) (by simpa only [show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul] using hPlb)
          (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq (by rw [← mul_assoc, ← Real.exp_add])
      · simp only [hs, ↓reduceIte]; positivity
    have hlen_term : 26 * D / (LLayer D (I - 1)) ^ 3 ≤ Db - (8 / 10 : ℝ) * Db / Real.log Db := by
      have hlogDb : 100 ≤ Real.log Db := by have := Real.log_le_log (Real.exp_pos 100) hDb_e100; rwa [Real.log_exp] at this
      have hDb0 : 0 < Db := lt_of_lt_of_le (Real.exp_pos 100) hDb_e100
      have hsmall : (8 / 10 : ℝ) * Db / Real.log Db ≤ Db / 2 := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
      have hm := mul_le_mul_of_nonneg_right (hLstar_spec (LLayer D (I - 1)) hL_Iprev).1 hD0_pos.le
      linarith only [hθD_Db, hsmall, hm, show 26 / (LLayer D (I - 1)) ^ 3 * D = 26 * D / (LLayer D (I - 1)) ^ 3 by ring]
    have hmv := hms.dirEval_l2 (Real.one_le_exp (by positivity)) (by rwa [Real.log_exp]) _ hP_supp
    exact hpt.trans ((mul_le_mul_of_nonneg_left (hmv.trans (mul_le_mul_of_nonneg_left (hP_l2 (I - 1)) (by positivity)))
      (Real.exp_pos _).le).trans_eq (by ring))
  have hexits_le : ∑ i ∈ Finset.range I,
        (hybridAvg q T b (fun χ t => if BlockExit flag D η i χ t then Real.exp (YVal flag χ η t) else 0) +
         hybridAvg q T b (fun χ t => if ResidExit flag D η i χ t then Real.exp (YVal flag χ η t) else 0)) ≤ Mbound := by
    have hlayer : ∀ i ∈ Finset.range I,
        hybridAvg q T b (fun χ t => if BlockExit flag D η i χ t then Real.exp (YVal flag χ η t) else 0) +
        hybridAvg q T b (fun χ t => if ResidExit flag D η i χ t then Real.exp (YVal flag χ η t) else 0) ≤
        2 * Mbound / LLayer D i := fun i hi => by
      have hLi_star : L_star ≤ LLayer D i := hI_min i (Finset.mem_range.mp hi)
      obtain ⟨hs1, hs2, hs3, hs4⟩ := hLstar_spec (LLayer D i) hLi_star
      have hB := supercritical_block_exit hGRH flag hms hb0 hbT hq0 hDb_e100 hθD_Db hη0 hη_hi hM_nn
        (by linarith) hs1 hs2 hs3 hP_l2
      have hR := supercritical_residual_exit hGRH flag hb0 hD_ge10 hη0 hη_hi hM_nn (by linarith) hs4
        (fun V hVlo hVhi => htail_bound q T b η V i flag hq hT hb hbT hprim' hDb_e100 hD_tail hθD_Db hη_lo hη_hi
          (hLstar_tail.trans hLi_star) hVlo hVhi)
      dsimp only at hB hR; linarith [show Mbound / LLayer D i + Mbound / LLayer D i = 2 * Mbound / LLayer D i by ring]
    have hgeo : ∑ i ∈ Finset.range I, (1 : ℝ) / LLayer D i ≤ 2 / L_star := by
      have hsum_pow : ∑ i ∈ Finset.range I, (2 : ℝ) ^ i = (2 : ℝ) ^ I - 1 := by
        linarith [geom_sum_eq (show (2 : ℝ) ≠ 1 by norm_num) I]
      have hrew : ∑ i ∈ Finset.range I, (1 : ℝ) / LLayer D i = ((2 : ℝ) ^ I - 1) / (2 * D) := by
        simp_rw [show ∀ i : ℕ, (1 : ℝ) / LLayer D i = (2 : ℝ) ^ i / (2 * D) from fun i => by unfold LLayer; field_simp [hD0_pos.ne'],
          ← Finset.sum_div, hsum_pow]
      rw [hrew]
      have hLI_ge : L_star / 2 ≤ LLayer D I := by rw [show I = (I - 1) + 1 by omega, LLayer_succ]; linarith
      calc ((2 : ℝ) ^ I - 1) / (2 * D) ≤ (2 : ℝ) ^ I / (2 * D) := div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = 1 / LLayer D I := by unfold LLayer; field_simp [hD0_pos.ne']
        _ ≤ 1 / (L_star / 2) := one_div_le_one_div_of_le (by linarith) hLI_ge
        _ = 2 / L_star := by ring
    calc ∑ i ∈ Finset.range I,
          (hybridAvg q T b (fun χ t => if BlockExit flag D η i χ t then Real.exp (YVal flag χ η t) else 0) +
           hybridAvg q T b (fun χ t => if ResidExit flag D η i χ t then Real.exp (YVal flag χ η t) else 0))
        ≤ (2 * Mbound) * ∑ i ∈ Finset.range I, (1 : ℝ) / LLayer D i := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi => (hlayer i hi).trans_eq (by ring)
      _ ≤ (2 * Mbound) * (2 / L_star) := mul_le_mul_of_nonneg_left hgeo (by positivity)
      _ ≤ Mbound := by
          have hm := mul_le_mul_of_nonneg_left ((div_le_one (by linarith : 0 < L_star)).mpr (by linarith : 4 ≤ L_star)) hM_nn
          linarith [show 2 * Mbound * (2 / L_star) = Mbound * (4 / L_star) by ring]
  have heq_avg : (1 / (b * ((ApAllModuli.primSet q).card : ℝ))) *
      ∑ χ ∈ ApAllModuli.primSet q, ∫ t in Icc T (T + b), ‖ApAllModuli.Fg flag χ (lineS η t)‖ =
      hybridAvg q T b (fun χ t => Real.exp (YVal flag χ η t)) := by
    rw [hprim_eq]; unfold hybridAvg; congr 1
    refine Finset.sum_congr rfl fun χ _ => MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have h := exp_r_YVal_eq (r := 1) hGRH flag χ hη0 hη_hi t
    cases flag
    · simpa only [ApAllModuli.Fg, Bool.false_eq_true, ↓reduceIte, one_mul, Real.rpow_one] using h.symm
    · simpa only [ApAllModuli.Fg, ↓reduceIte, one_mul, Real.rpow_one] using h.symm
  rw [heq_avg]
  exact (hpart.trans (add_le_add hsurv_le hexits_le)).trans_eq (by
    dsimp [C, Mbound]; rw [show -((1 / 2 : ℝ) ^ 2) = -(1 / 4 : ℝ) by norm_num]; ring)

/-- Reflected supercritical single-modulus moment on negative windows `[-(T + b), -T]`. -/
theorem supercritical_single_modulus_moment_neg
    (hGRH : DirichletGRH) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (flag : Bool) :
    ∃ C K D0 : ℝ, 0 < C ∧ 1 ≤ K ∧ Real.exp 100 ≤ D0 ∧
      ∀ (q : ℕ) [NeZero q] (T b η : ℝ), (q = 1 ∨ 3 ≤ q) → 10 ≤ T → 1 ≤ b → b ≤ T →
        0 < (ApAllModuli.primSet q).card →
        D0 ≤ Real.log ((q : ℝ) * b) →
        θ * Real.log ((q : ℝ) * T) ≤ Real.log ((q : ℝ) * b) →
        K * (Real.log ((q : ℝ) * T)) ^ (-θ) / Real.log (Real.log ((q : ℝ) * T)) ≤ η → η ≤ 1 / 4 →
        (1 / (b * ((ApAllModuli.primSet q).card : ℝ))) *
          ∑ χ ∈ ApAllModuli.primSet q, ∫ t in Icc (-(T + b)) (-T),
            ‖ApAllModuli.Fg flag χ (lineS η t)‖ ≤ C * η ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C, K, D0, hC, hK, hD0, hpos⟩ := supercritical_single_modulus_moment hGRH hθ0 hθ1 flag
  refine ⟨C, K, D0, hC, hK, hD0, ?_⟩
  intro q _ T b η hq hT hb hbT hprim hDb hθDb hη_lo hη_hi
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by rcases hq with h1 | h3 <;> omega)
  have hD_e100 : Real.exp 100 ≤ Real.log ((q : ℝ) * T) :=
    (hD0.trans hDb).trans (Real.log_le_log (by positivity) (by nlinarith))
  have hD_pos : 0 < Real.log ((q : ℝ) * T) := lt_of_lt_of_le (Real.exp_pos 100) hD_e100
  have hη0 : 0 < η := lt_of_lt_of_le (by have := Real.log_pos (by linarith [Real.add_one_le_exp (100 : ℝ)] : 1 < Real.log ((q : ℝ) * T)); positivity) hη_lo
  have hcont : ∀ χ : DirichletCharacter ℂ q, Continuous (fun t => ‖ApAllModuli.Fg flag χ (lineS η t)‖) :=
    fun χ => CoarseBounds.continuous_norm_Fg_lineS hGRH flag χ hη0 hη_hi
  have hrew : ∑ χ ∈ ApAllModuli.primSet q, ∫ t in Icc (-(T + b)) (-T), ‖ApAllModuli.Fg flag χ (lineS η t)‖ =
      ∑ χ ∈ ApAllModuli.primSet q, ∫ t in Icc T (T + b), ‖ApAllModuli.Fg flag χ (lineS η t)‖ := by
    rw [← MeasureTheory.integral_finsetSum (ApAllModuli.primSet q) (fun χ _ => (hcont χ).integrableOn_Icc),
        ← MeasureTheory.integral_finsetSum (ApAllModuli.primSet q) (fun χ _ => (hcont χ).integrableOn_Icc)]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : -(T + b) ≤ -T),
        ← intervalIntegral.integral_of_le (by linarith : T ≤ T + b),
        ← intervalIntegral.integral_comp_neg (a := T) (b := T + b)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hinv : ∑ χ ∈ ApAllModuli.primSet q, ‖ApAllModuli.Fg flag χ (lineS η (-t))‖ =
        ∑ χ ∈ ApAllModuli.primSet q, ‖ApAllModuli.Fg flag χ⁻¹ (lineS η t)‖ := by
      refine Finset.sum_congr rfl fun χ _ => ?_
      have hne1 : ((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun h => by
        have := congrArg Complex.re h; simp at this; linarith
      exact ApAllModuli.norm_Fg_neg_t flag χ (σ := 1 / 2 + η) (t := t) (by linarith) (Or.inr hne1)
    rw [hinv]
    exact CoarseBounds.primSet_inv_sum_eq q (fun χ => ‖ApAllModuli.Fg flag χ (lineS η t)‖)
  rw [hrew]
  exact hpos q T b η hq hT hb hbT hprim hDb hθDb hη_lo hη_hi

end MertensRH
