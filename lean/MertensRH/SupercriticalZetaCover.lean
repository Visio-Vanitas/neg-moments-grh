import MertensRH.SupercriticalZetaRes

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Author: Anon.
Conductor-one residual deterministic cover on arbitrary short windows `[T, T + b]`
and unified mean-square + Guinand--Weil cover theorem valid for both `q = 1` and `q ≥ 3`.
-/
namespace MertensRH
open MeasureTheory Complex Real Set Filter Finset SingleModulusHybrid

private lemma residual_deterministic_le_q1
    {CGW C2BS C3BS : ℝ} (hCGW : 0 < CGW) (hC2BS : 0 < C2BS) (hC3BS : 0 < C3BS)
    (hGW : ∀ (l : ℕ) [NeZero l] (χ : DirichletCharacter ℂ l) (T0 b0 η h t : ℝ),
      l = 1 → 10 ≤ T0 → 0 < b0 → b0 ≤ T0 → 0 < η → η ≤ 1 →
      0 < h → h ≤ 4 * Real.log ((l : ℝ) * T0) → t ∈ Icc T0 (T0 + b0) →
      let H1 : ℝ := -Real.log (1 - Real.exp (-(η * h)));
      let Dt : ℝ := Real.log ((l : ℝ) * (2 + |t|));
      (-Real.log ‖DirichletCharacter.LFunction χ (lineS η t)‖) ≤
        Dt * H1 / h - (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊, gwTerm χ η h t n).re +
        CGW * (1 + H1 / h + (1 + H1) / h ^ 2))
    (hBS : ∀ (η h : ℝ), 0 < η → η ≤ 1 → 0 < h →
      let H1 : ℝ := -Real.log (1 - Real.exp (-(η * h)))
      ∀ y : ℝ, 0 < y → y ≤ h →
        0 ≤ gwWeight η h y ∧
        gwWeight η h y ≤ C2BS * (1 + (y / h) * (1 - y / h) * H1) ∧
        |gwWeight η h y - (Real.exp (-(η * y)) - Real.exp (-(2 * y)))| ≤ C3BS * (y / h) * (1 + H1))
    (hGRH : DirichletGRH)
    {q : ℕ} [NeZero q] {T b η V : ℝ} {i J : ℕ}
    (hq : q = 1) (hT : 10 ≤ T) (hb0 : 0 < b) (hbT : b ≤ T)
    (hD : 10 ≤ Real.log ((q : ℝ) * T))
    (hη_lo : 1 / Real.log ((q : ℝ) * T) ≤ η) (hη_hi : η ≤ 1 / 4)
    (hLi : 10 ≤ LLayer (Real.log ((q : ℝ) * T)) i)
    (hV_lo : LLayer (Real.log ((q : ℝ) * T)) i / 2 ≤ V)
    (hV_hi : V ≤ 2 * LLayer (Real.log ((q : ℝ) * T)) i)
    (hJ4 : 4 ≤ J) (hJ_le_V : (J : ℝ) ≤ V)
    (hJH : HLoss (η * Real.log ((q : ℝ) * T) * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    (flag : Bool) (χ : DirichletCharacter ℂ q) {t : ℝ} (ht : t ∈ Icc T (T + b)) :
    let D : ℝ := Real.log ((q : ℝ) * T)
    let L : ℝ := LLayer D i
    let w : ℝ := D / V
    let h : ℝ := (J : ℝ) * w
    let C_det : ℝ := 25 + 9 * CGW + 10 * C3BS + 12 * C2BS
    RVal flag D η i χ t ≤
      V - 2 * V / (J : ℝ) + C_det * (1 + (J : ℝ) + Real.log L) +
      (dirEval q χ t (UOv D η h i)).re +
      (dirEval q χ t (ULong0 D η w h i)).re +
      ∑ j ∈ Finset.Ico 1 J, (dirEval q χ t (ULongJ η w h j)).re := by
  intro D L w h C_det
  set ε : ℝ := if flag then (1 : ℝ) else -1
  have hD0 : 0 < D := by linarith
  have hL0 : 0 < L := by linarith
  have hV0 : 0 < V := by linarith
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hJ4r : (4 : ℝ) ≤ J := by exact_mod_cast hJ4
  have hη0 : 0 < η := lt_of_lt_of_le (div_pos zero_lt_one hD0) hη_lo
  have hL_le_2D : L ≤ 2 * D := LLayer_le_two_D hD0.le i
  have hV_le_4D : V ≤ 4 * D := by linarith
  have hw_ge : (1 / 4 : ℝ) ≤ w := (le_div_iff₀ hV0).mpr (by linarith)
  have hw0 : 0 < w := by linarith
  have hh0 : 0 < h := mul_pos hJ0 hw0
  have hh_ge1 : 1 ≤ h := by dsimp [h]; nlinarith
  have hz_w : D / L ^ 4 < w := by
    dsimp [w]; rw [div_lt_div_iff₀ (by positivity) hV0]
    have hL2 : 100 ≤ L ^ 2 := by nlinarith
    have hL4eq : L ^ 4 = L ^ 2 * L ^ 2 := by ring
    exact mul_lt_mul_of_pos_left (by nlinarith [hLi, hV_hi, hL2, hL4eq]) hD0
  have hH1_eq : η * h = η * D * (J : ℝ) / V := by dsimp [h, w]; ring
  set H1 : ℝ := HLoss (η * h)
  have hH1_pos : 0 < H1 := HLoss_pos (mul_pos hη0 hh0)
  have hH1_le : H1 ≤ (J : ℝ) - 2 := by simpa [H1, hH1_eq] using hJH
  have h1pH1_h : (1 + H1) / h ≤ 1 / w := by
    dsimp [h]; rw [div_le_div_iff₀ (mul_pos hJ0 hw0) hw0]; nlinarith
  have hH1_h_le_VD : H1 / h ≤ V / D := by
    dsimp [h, w]; rw [div_le_div_iff₀ (mul_pos hJ0 (div_pos hD0 hV0)) hD0]
    rw [show V * ((J : ℝ) * (D / V)) = (J : ℝ) * D by field_simp [hV0.ne']]
    nlinarith [hD0, hH1_le]
  have hDt_le : Real.log ((q : ℝ) * (2 + |t|)) ≤ D + 2 := by
    have ht_nn : 0 ≤ t := by linarith [ht.1]
    have h2t : 2 + |t| ≤ 3 * T := by rw [abs_of_nonneg ht_nn]; linarith [ht.2]
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hlog3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    calc Real.log ((q : ℝ) * (2 + |t|))
        ≤ Real.log ((q : ℝ) * (3 * T)) := Real.log_le_log (by positivity) (by nlinarith)
      _ = Real.log 3 + Real.log ((q : ℝ) * T) := by
          rw [show (q : ℝ) * (3 * T) = 3 * ((q : ℝ) * T) by ring, Real.log_mul (by norm_num) (by positivity)]
      _ ≤ D + 2 := by linarith
  have hDt_term : Real.log ((q : ℝ) * (2 + |t|)) * H1 / h ≤ V - 2 * V / (J : ℝ) + 8 := by
    have hD_H1 : D * H1 / h ≤ V - 2 * V / (J : ℝ) := by
      rw [show D * H1 / h = H1 * (V / (J : ℝ)) by dsimp [h, w]; field_simp [hD0.ne', hV0.ne', hJ0.ne']]
      exact (mul_le_mul_of_nonneg_right hH1_le (div_nonneg hV0.le hJ0.le)).trans_eq (by field_simp [hJ0.ne'])
    have h2_H1 : 2 * H1 / h ≤ 8 := by
      have hVD4 : V / D ≤ 4 := (div_le_iff₀ hD0).mpr hV_le_4D
      linarith [show 2 * H1 / h = 2 * (H1 / h) by ring]
    have hDt_split : Real.log ((q : ℝ) * (2 + |t|)) * H1 / h ≤ D * H1 / h + 2 * H1 / h := by
      have h1 := mul_le_mul_of_nonneg_right hDt_le (div_nonneg hH1_pos.le hh0.le)
      linarith [show Real.log ((q : ℝ) * (2 + |t|)) * H1 / h = Real.log ((q : ℝ) * (2 + |t|)) * (H1 / h) by ring,
        show (D + 2) * (H1 / h) = D * H1 / h + 2 * H1 / h by ring]
    linarith
  have hCGW_term : CGW * (1 + H1 / h + (1 + H1) / h ^ 2) ≤ 9 * CGW := by
    rw [mul_comm 9 CGW]; apply mul_le_mul_of_nonneg_left _ hCGW.le
    have hVD4 : V / D ≤ 4 := (div_le_iff₀ hD0).mpr hV_le_4D
    have h2 : (1 + H1) / h ^ 2 ≤ 4 := by
      calc (1 + H1) / h ^ 2 = ((1 + H1) / h) / h := by ring
        _ ≤ (1 / w) / 1 := div_le_div₀ (by positivity) h1pH1_h zero_lt_one hh_ge1
        _ = 1 / w := div_one _
        _ ≤ 4 := (div_le_iff₀ hw0).mpr (by linarith)
    linarith
  have hh_le_4D : h ≤ 4 * D := by
    have h1 : h ≤ D := by
      dsimp [h, w]; rw [show (J : ℝ) * (D / V) = ((J : ℝ) / V) * D by ring]
      exact mul_le_of_le_one_left hD0.le ((div_le_one hV0).mpr hJ_le_V)
    linarith
  have hGW_inst := hGW q χ T b η h t hq hT hb0 hbT hη0 (by linarith) hh0 hh_le_4D ht
  dsimp only at hGW_inst
  change -Real.log ‖DirichletCharacter.LFunction χ (lineS η t)‖ ≤
    Real.log ((q : ℝ) * (2 + |t|)) * H1 / h -
      (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊, gwTerm χ η h t n).re +
      CGW * (1 + H1 / h + (1 + H1) / h ^ 2) at hGW_inst
  have hsplit := gw_sum_split_sc χ (η := η) hw0 hz_w hJ4 t
  dsimp only at hsplit
  have hBS_h := hBS η h hη0 (by linarith) hh0
  dsimp only at hBS_h
  have hS_decomp := SVal_eq_sum_PLayer_sc (η := η) (ε := ε) hD i χ t
  have hlong0_eq : -(∑ p ∈ PLong0 D w i, gwTerm χ η h t p) = dirEval q χ t (ULong0 D η w h i) := by
    unfold ULong0; rw [dirEval_finset_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [dirEval_single, gwTerm_prime_sc χ (Finset.mem_filter.mp hp).2]; unfold dLong; push_cast; ring
  have hlongJ_eq : ∀ j ∈ Finset.Ico 1 J,
      -(∑ p ∈ PLongJ w j, gwTerm χ η h t p) = dirEval q χ t (ULongJ η w h j) := fun j _ => by
    unfold ULongJ; rw [dirEval_finset_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [dirEval_single, gwTerm_prime_sc χ (mem_primeBlock.mp hp).1]; unfold dLong; push_cast; ring
  have hlin_short_eq : -(∑ p ∈ PLayer D i, gwTerm χ η h t p) -
      (∑ p ∈ PLayer D i, ((-(primeAmp η p : ℝ) : ℂ)) * χ (p : ZMod q) * dirWave p t) =
      dirEval q χ t (UOv D η h i) +
      ∑ p ∈ PLayer D i, ((Real.exp (-(2 * Real.log (p : ℝ))) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
        χ (p : ZMod q) * dirWave p t := by
    unfold UOv; rw [dirEval_finset_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpr := (Finset.mem_filter.mp hp).2
    rw [dirEval_single, gwTerm_prime_sc χ hpr, primeAmp_eq_exp_div_sqrt_sc hpr.pos]
    unfold dOv; push_cast; ring
  have hlin_err_le : (∑ p ∈ PLayer D i, ((Real.exp (-(2 * Real.log (p : ℝ))) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
      χ (p : ZMod q) * dirWave p t).re ≤ 1 := by
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    have h1 : ∑ p ∈ PLayer D i, ‖((Real.exp (-(2 * Real.log (p : ℝ))) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
        χ (p : ZMod q) * dirWave p t‖ ≤ ∑ p ∈ PLayer D i, (1 : ℝ) / ((p : ℝ) ^ 2) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpr := (Finset.mem_filter.mp hp).2
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_le
      rw [norm_mul, norm_mul, norm_dirWave hpr.one_le, mul_one]
      refine (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [show Real.exp (-(2 * Real.log (p : ℝ))) = 1 / ((p : ℝ) ^ 2) by
        rw [Real.exp_neg, show (2 : ℝ) * Real.log (p : ℝ) = ((2 : ℕ) : ℝ) * Real.log (p : ℝ) by norm_num,
          ← Real.log_pow, Real.exp_log (by positivity), one_div]]
      exact div_le_self (by positivity) (by simpa using Real.sqrt_le_sqrt hp1)
    exact h1.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => by positivity)).trans (sum_inv_sq_Icc_le_sc ⌊zLayer D i⌋₊))
  have hshort_sq_le := residual_short_sq_le_sc hC3BS hD hLi hV_hi hJ4 hJH hV0
    (fun y hy hyh => (hBS_h y hy hyh).2.2) χ t
  have hlong_sq_le := residual_long_sq_le_sc hC2BS hD hLi hV_lo hV_hi hJ4 hη0 hJH
    (fun y hy hyh => ⟨(hBS_h y hy hyh).1, (hBS_h y hy hyh).2.1⟩) χ t
  have hhi_le : -(∑ n ∈ (Finset.Icc 2 ⌊Real.exp h⌋₊).filter
      (fun n => 2 ≤ n ∧ IsPrimePow n ∧ ¬ n.Prime ∧ ∀ p ≤ n, p.Prime → n ≠ p ^ 2),
      gwTerm χ η h t n).re ≤ 8 * C2BS * (J : ℝ) := by
    set S_hi := (Finset.Icc 2 ⌊Real.exp h⌋₊).filter
      (fun n => 2 ≤ n ∧ IsPrimePow n ∧ ¬ n.Prime ∧ ∀ p ≤ n, p.Prime → n ≠ p ^ 2)
    refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_))
    have hterm : ∀ n ∈ S_hi,
        ‖gwTerm χ η h t n‖ ≤ (C2BS * (J : ℝ)) *
          (ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ))) := fun n hn => by
      have hIcc := (Finset.mem_filter.mp hn).1
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hIcc).1
      have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hl0 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hln_h : Real.log (n : ℝ) ≤ h := by
        have := Real.log_le_log hnp ((Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hIcc).2)
        rwa [Real.log_exp] at this
      have hbs := hBS_h (Real.log (n : ℝ)) hl0 hln_h
      have hgw_ub : gwWeight η h (Real.log (n : ℝ)) ≤ C2BS * (J : ℝ) := by
        refine hbs.2.1.trans (mul_le_mul_of_nonneg_left ?_ hC2BS.le)
        have hf0 : 0 ≤ Real.log (n : ℝ) / h := div_nonneg hl0.le hh0.le
        have hf1 : Real.log (n : ℝ) / h ≤ 1 := (div_le_one hh0).mpr hln_h
        have hpr_le : Real.log (n : ℝ) / h * (1 - Real.log (n : ℝ) / h) ≤ 1 := by nlinarith only [hf0, hf1]
        change 1 + Real.log (n : ℝ) / h * (1 - Real.log (n : ℝ) / h) * H1 ≤ (J : ℝ)
        nlinarith only [hH1_pos, hH1_le, hpr_le]
      unfold gwTerm
      rw [norm_mul, norm_mul, norm_dirWave (by omega : 1 ≤ n), mul_one]
      refine (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (mul_nonneg hbs.1 ArithmeticFunction.vonMangoldt_nonneg)
        (mul_nonneg hl0.le (Real.sqrt_nonneg _))), mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hgw_ub (by positivity)
    calc ∑ n ∈ S_hi, ‖gwTerm χ η h t n‖
        ≤ (C2BS * (J : ℝ)) * ∑ n ∈ S_hi,
            ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ (C2BS * (J : ℝ)) * 8 := mul_le_mul_of_nonneg_left (sum_higher_primePow_le_sc _) (by positivity)
      _ = 8 * C2BS * (J : ℝ) := by ring
  unfold RVal
  rw [YVal_eq_neg_log_add hGRH flag χ hη0 hη_hi t]
  have hre_split : -(∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊, gwTerm χ η h t n).re =
      -(∑ p ∈ PLayer D i, gwTerm χ η h t p).re - (∑ p ∈ PLong0 D w i, gwTerm χ η h t p).re -
      (∑ j ∈ Finset.Ico 1 J, ∑ p ∈ PLongJ w j, gwTerm χ η h t p).re -
      (∑ p ∈ PLayer D i, gwTerm χ η h t (p ^ 2)).re -
      (∑ p ∈ (Finset.Ioc ⌊zLayer D i⌋₊ ⌊Real.exp (h / 2)⌋₊).filter Nat.Prime, gwTerm χ η h t (p ^ 2)).re -
      (∑ n ∈ (Finset.Icc 2 ⌊Real.exp h⌋₊).filter
        (fun n => 2 ≤ n ∧ IsPrimePow n ∧ ¬ n.Prime ∧ ∀ p ≤ n, p.Prime → n ≠ p ^ 2), gwTerm χ η h t n).re := by
    rw [hsplit]; simp only [Complex.add_re]; ring
  have hre_long0 : -(∑ p ∈ PLong0 D w i, gwTerm χ η h t p).re = (dirEval q χ t (ULong0 D η w h i)).re := by
    rw [← Complex.neg_re, hlong0_eq]
  have hre_longJ : -(∑ j ∈ Finset.Ico 1 J, ∑ p ∈ PLongJ w j, gwTerm χ η h t p).re =
      ∑ j ∈ Finset.Ico 1 J, (dirEval q χ t (ULongJ η w h j)).re := by
    rw [Complex.re_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj => by rw [← Complex.neg_re, hlongJ_eq j hj]
  have hre_lin : -(∑ p ∈ PLayer D i, gwTerm χ η h t p).re -
      (∑ p ∈ PLayer D i, ((-(primeAmp η p : ℝ) : ℂ)) * χ (p : ZMod q) * dirWave p t).re =
      (dirEval q χ t (UOv D η h i)).re +
      (∑ p ∈ PLayer D i, ((Real.exp (-(2 * Real.log (p : ℝ))) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
        χ (p : ZMod q) * dirWave p t).re := by
    simpa only [Complex.sub_re, Complex.neg_re, Complex.add_re] using congrArg Complex.re hlin_short_eq
  have hS_re : (SVal D η ε i χ t).re =
      (∑ p ∈ PLayer D i, ((-(primeAmp η p : ℝ) : ℂ)) * χ (p : ZMod q) * dirWave p t).re +
      (∑ p ∈ PLayer D i, (((ε * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ)) * χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t).re := by
    rw [hS_decomp, Complex.add_re]
  have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  cases flag
  · dsimp only [ε] at hS_re
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hS_re ⊢
    have hsq_comb : -(∑ p ∈ PLayer D i, gwTerm χ η h t (p ^ 2)).re -
        (∑ p ∈ PLayer D i, (((-1 * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ)) * χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t).re =
        (∑ p ∈ PLayer D i,
          (((Real.exp (-(2 * η * Real.log (p : ℝ))) - gwWeight η h (2 * Real.log (p : ℝ))) / (2 * (p : ℝ)) : ℝ) : ℂ) *
            χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t).re := by
      have hce : -(∑ p ∈ PLayer D i, gwTerm χ η h t (p ^ 2)) -
          (∑ p ∈ PLayer D i, (((-1 * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ)) * χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t) =
          ∑ p ∈ PLayer D i,
            (((Real.exp (-(2 * η * Real.log (p : ℝ))) - gwWeight η h (2 * Real.log (p : ℝ))) / (2 * (p : ℝ)) : ℝ) : ℂ) *
              χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpr := (Finset.mem_filter.mp hp).2
        rw [gwTerm_prime_sq_sc χ hpr, primeAmp_sq_eq_exp_div_sc hpr.pos]; push_cast; ring
      simpa only [Complex.sub_re, Complex.neg_re] using congrArg Complex.re hce
    have hC_ge : 8 + 9 * CGW + 1 + (1 + 10 * C3BS) + C2BS * (3 + 4 * (J : ℝ) + 3 * Real.log L) + 8 * C2BS * (J : ℝ) ≤
        C_det * (1 + (J : ℝ) + Real.log L) := by
      dsimp only [C_det]; nlinarith only [hCGW, hC2BS, hC3BS, hJ0, hlogL_nn]
    linarith only [hGW_inst, hre_split, hre_long0, hre_longJ, hre_lin, hS_re, hsq_comb,
      hDt_term, hCGW_term, hlin_err_le, hshort_sq_le, hlong_sq_le, hhi_le, hC_ge]
  · dsimp only [ε] at hS_re
    simp only [↓reduceIte] at hS_re ⊢
    have hnum := log_norm_LFunction_sq_le (t := t) χ hη0 hη_hi (Real.one_le_exp (by positivity : (0 : ℝ) ≤ D / L ^ 4))
      (flag_true_num_tail_sc hD zero_lt_one hη_lo hη_hi hLi)
    have hsq_comb : -(∑ p ∈ PLayer D i, gwTerm χ η h t (p ^ 2)).re -
        (∑ p ∈ PLayer D i, (((1 * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ)) * χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t).re +
        (∑ p ∈ PLayer D i, (((p : ℝ) ^ (-(1 + 2 * η)) : ℝ) : ℂ) * (χ (p : ZMod q)) ^ 2 * dirWave p (2 * t)).re =
        (∑ p ∈ PLayer D i,
          (((Real.exp (-(2 * η * Real.log (p : ℝ))) - gwWeight η h (2 * Real.log (p : ℝ))) / (2 * (p : ℝ)) : ℝ) : ℂ) *
            χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t).re := by
      have hce : -(∑ p ∈ PLayer D i, gwTerm χ η h t (p ^ 2)) -
          (∑ p ∈ PLayer D i, (((1 * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ)) * χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t) +
          (∑ p ∈ PLayer D i, (((p : ℝ) ^ (-(1 + 2 * η)) : ℝ) : ℂ) * (χ (p : ZMod q)) ^ 2 * dirWave p (2 * t)) =
          ∑ p ∈ PLayer D i,
            (((Real.exp (-(2 * η * Real.log (p : ℝ))) - gwWeight η h (2 * Real.log (p : ℝ))) / (2 * (p : ℝ)) : ℝ) : ℂ) *
              χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpr := (Finset.mem_filter.mp hp).2
        have hχ2 : (χ (p : ZMod q)) ^ 2 = χ ((p ^ 2 : ℕ) : ZMod q) := by push_cast; rw [map_pow]
        have hdw2 : dirWave p (2 * t) = dirWave (p ^ 2) t := by
          unfold dirWave
          have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hpr.ne_zero
          have hp0r : (0 : ℝ) < p := by exact_mod_cast hpr.pos
          have hp2_ne : ((p ^ 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 hpr.ne_zero
          rw [Complex.cpow_def_of_ne_zero hp0, Complex.cpow_def_of_ne_zero hp2_ne]
          have hlog : Complex.log ((p ^ 2 : ℕ) : ℂ) = 2 * Complex.log (p : ℂ) := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
              ← Complex.ofReal_log (by positivity), ← Complex.ofReal_log hp0r.le]
            push_cast; rw [Real.log_pow]; push_cast; ring
          rw [hlog]; congr 1; push_cast; ring
        rw [gwTerm_prime_sq_sc χ hpr, ← primeAmp_sq_eq_rpow_sc hpr.pos, primeAmp_sq_eq_exp_div_sc hpr.pos, hχ2, hdw2]
        push_cast; ring
      simpa only [Complex.add_re, Complex.sub_re, Complex.neg_re] using congrArg Complex.re hce
    have hnum' : Real.log ‖DirichletCharacter.LFunction (χ ^ 2) (2 * lineS η t)‖ ≤
        (∑ p ∈ PLayer D i, (((p : ℝ) ^ (-(1 + 2 * η)) : ℝ) : ℂ) * (χ (p : ZMod q)) ^ 2 * dirWave p (2 * t)).re +
        (8 + 8 * Real.log L) + 5 := by
      simpa only [lineS, PLayer, zLayer, Real.log_one, abs_zero, mul_zero, add_zero] using hnum
    have hC_ge : 8 + 9 * CGW + 1 + (1 + 10 * C3BS) + C2BS * (3 + 4 * (J : ℝ) + 3 * Real.log L) + 8 * C2BS * (J : ℝ) +
        (8 + 8 * Real.log L) + 5 ≤ C_det * (1 + (J : ℝ) + Real.log L) := by
      dsimp only [C_det]; nlinarith only [hCGW, hC2BS, hC3BS, hJ0, hlogL_nn]
    linarith only [hGW_inst, hnum', hre_split, hre_long0, hre_longJ, hre_lin, hS_re, hsq_comb,
      hDt_term, hCGW_term, hlin_err_le, hshort_sq_le, hlong_sq_le, hhi_le, hC_ge]

private lemma residual_cover_q1
    {CGW C2BS C3BS : ℝ} (hCGW : 0 < CGW) (hC2BS : 0 < C2BS) (hC3BS : 0 < C3BS)
    (hGW : ∀ (l : ℕ) [NeZero l] (χ : DirichletCharacter ℂ l) (T0 b0 η h t : ℝ),
      l = 1 → 10 ≤ T0 → 0 < b0 → b0 ≤ T0 → 0 < η → η ≤ 1 →
      0 < h → h ≤ 4 * Real.log ((l : ℝ) * T0) → t ∈ Icc T0 (T0 + b0) →
      let H1 : ℝ := -Real.log (1 - Real.exp (-(η * h)));
      let Dt : ℝ := Real.log ((l : ℝ) * (2 + |t|));
      (-Real.log ‖DirichletCharacter.LFunction χ (lineS η t)‖) ≤
        Dt * H1 / h - (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊, gwTerm χ η h t n).re +
        CGW * (1 + H1 / h + (1 + H1) / h ^ 2))
    (hBS : ∀ (η h : ℝ), 0 < η → η ≤ 1 → 0 < h →
      let H1 : ℝ := -Real.log (1 - Real.exp (-(η * h)))
      ∀ y : ℝ, 0 < y → y ≤ h →
        0 ≤ gwWeight η h y ∧
        gwWeight η h y ≤ C2BS * (1 + (y / h) * (1 - y / h) * H1) ∧
        |gwWeight η h y - (Real.exp (-(η * y)) - Real.exp (-(2 * y)))| ≤ C3BS * (y / h) * (1 + H1))
    (hGRH : DirichletGRH)
    {q : ℕ} [NeZero q] {T b η V : ℝ} {i J : ℕ}
    (hq : q = 1) (hT : 10 ≤ T) (hb0 : 0 < b) (hbT : b ≤ T)
    (hD : 10 ≤ Real.log ((q : ℝ) * T))
    (hη_lo : 1 / Real.log ((q : ℝ) * T) ≤ η) (hη_hi : η ≤ 1 / 4)
    (hLi : 10 ≤ LLayer (Real.log ((q : ℝ) * T)) i)
    (hV_lo : LLayer (Real.log ((q : ℝ) * T)) i / 2 ≤ V)
    (hV_hi : V ≤ 2 * LLayer (Real.log ((q : ℝ) * T)) i)
    (hJ4 : 4 ≤ J) (hJ_le_V : (J : ℝ) ≤ V)
    (hJH : HLoss (η * Real.log ((q : ℝ) * T) * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    (hdet_small : (25 + 9 * CGW + 10 * C3BS + 12 * C2BS) *
      (1 + (J : ℝ) + Real.log (LLayer (Real.log ((q : ℝ) * T)) i)) ≤ V / (J : ℝ))
    (flag : Bool) (χ : DirichletCharacter ℂ q) {t : ℝ} (ht : t ∈ Icc T (T + b))
    (hR : V < RVal flag (Real.log ((q : ℝ) * T)) η i χ t) :
    let D : ℝ := Real.log ((q : ℝ) * T)
    let w : ℝ := D / V
    let h : ℝ := (J : ℝ) * w
    V / (16 * (J : ℝ)) < ‖dirEval q χ t (UOv D η h i)‖ ∨
    V / (16 * (J : ℝ)) < ‖dirEval q χ t (ULong0 D η w h i)‖ ∨
    ∃ j ∈ Finset.Ico 1 J, V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖dirEval q χ t (ULongJ η w h j)‖ := by
  intro D w h
  have hdet := residual_deterministic_le_q1 hCGW hC2BS hC3BS hGW hBS hGRH hq hT hb0 hbT
    hD hη_lo hη_hi hLi hV_lo hV_hi hJ4 hJ_le_V hJH flag χ ht
  dsimp only at hdet
  have hsum_gt : V / (J : ℝ) <
      ‖dirEval q χ t (UOv D η h i)‖ + ‖dirEval q χ t (ULong0 D η w h i)‖ +
        ∑ j ∈ Finset.Ico 1 J, ‖dirEval q χ t (ULongJ η w h j)‖ := by
    have h1 := Complex.re_le_norm (dirEval q χ t (UOv D η h i))
    have h2 := Complex.re_le_norm (dirEval q χ t (ULong0 D η w h i))
    have h3 : ∑ j ∈ Finset.Ico 1 J, (dirEval q χ t (ULongJ η w h j)).re ≤
        ∑ j ∈ Finset.Ico 1 J, ‖dirEval q χ t (ULongJ η w h j)‖ :=
      Finset.sum_le_sum fun _ _ => Complex.re_le_norm _
    have h2V : 2 * V / (J : ℝ) = 2 * (V / (J : ℝ)) := by ring
    linarith only [hR, hdet, hdet_small, h1, h2, h3, h2V]
  by_contra hnone
  have h1 : ‖dirEval q χ t (UOv D η h i)‖ ≤ V / (16 * (J : ℝ)) := le_of_not_gt fun hc1 => hnone (Or.inl hc1)
  have h2 : ‖dirEval q χ t (ULong0 D η w h i)‖ ≤ V / (16 * (J : ℝ)) := le_of_not_gt fun hc2 => hnone (Or.inr (Or.inl hc2))
  have h3 : ∀ j ∈ Finset.Ico 1 J, ‖dirEval q χ t (ULongJ η w h j)‖ ≤
      V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) := fun j hj => le_of_not_gt fun hc3 => hnone (Or.inr (Or.inr ⟨j, hj, hc3⟩))
  have hinv_d : ∑ j ∈ Finset.Ico 1 J, (1 : ℝ) / (((J - j : ℕ) : ℝ) ^ 2) ≤ 2 := by
    have hbij : ∑ j ∈ Finset.Ico 1 J, (1 : ℝ) / (((J - j : ℕ) : ℝ) ^ 2) =
        ∑ d ∈ Finset.Icc 1 (J - 1), (1 : ℝ) / ((d : ℝ) ^ 2) := by
      refine Finset.sum_nbij (fun j => J - j) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j hj; simp only [Finset.mem_Ico, Finset.mem_Icc] at hj ⊢; omega
      · intro j1 hj1 j2 hj2 heq; simp only [Finset.mem_coe, Finset.mem_Ico] at hj1 hj2; dsimp only at heq; omega
      · intro d hd; simp only [Finset.mem_coe, Finset.mem_Icc] at hd
        exact ⟨J - d, by simp only [Finset.mem_coe, Finset.mem_Ico]; omega, by dsimp only; omega⟩
    rw [hbij]
    have hsplit_1 : Finset.Icc 1 (J - 1) = insert 1 (Finset.Icc 2 (J - 1)) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit_1, Finset.sum_insert (by simp)]
    simp only [Nat.cast_one, one_pow, div_one]
    linarith [sum_inv_sq_Icc_le_sc (J - 1)]
  have h3sum : ∑ j ∈ Finset.Ico 1 J, ‖dirEval q χ t (ULongJ η w h j)‖ ≤ 2 * (V / (16 * (J : ℝ))) := by
    calc ∑ j ∈ Finset.Ico 1 J, ‖dirEval q χ t (ULongJ η w h j)‖
        ≤ (V / (16 * (J : ℝ))) * ∑ j ∈ Finset.Ico 1 J, (1 : ℝ) / (((J - j : ℕ) : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj => (h3 j hj).trans_eq (by ring)
      _ ≤ (V / (16 * (J : ℝ))) * 2 := mul_le_mul_of_nonneg_left hinv_d (by
          have hV0 : 0 < V := by linarith
          have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
          positivity)
      _ = 2 * (V / (16 * (J : ℝ))) := by ring
  have hVJ_pos : 0 < V / (J : ℝ) := div_pos (by linarith) (by exact_mod_cast (show 0 < J by omega))
  have h16 : V / (16 * (J : ℝ)) = (1 / 16 : ℝ) * (V / (J : ℝ)) := by ring
  linarith

/-- Unified Guinand--Weil cap and residual cover for both `q = 1` and `3 ≤ q` (at `c = 1`). -/
theorem supercritical_gw_cover_unified (hGRH : DirichletGRH) :
    ∃ CGW C2BS C3BS Dcap : ℝ,
      0 < CGW ∧ 0 < C2BS ∧ 0 < C3BS ∧ Real.exp 100 ≤ Dcap ∧
      (∀ (η h : ℝ), 0 < η → η ≤ 1 → 0 < h →
        let H1 : ℝ := -Real.log (1 - Real.exp (-(η * h)))
        ∀ y : ℝ, 0 < y → y ≤ h →
          0 ≤ gwWeight η h y ∧
          gwWeight η h y ≤ C2BS * (1 + (y / h) * (1 - y / h) * H1) ∧
          |gwWeight η h y - (Real.exp (-(η * y)) - Real.exp (-(2 * y)))| ≤ C3BS * (y / h) * (1 + H1)) ∧
      (∀ (q : ℕ) [NeZero q] (T b η : ℝ), (q = 1 ∨ 3 ≤ q) → 10 ≤ T → 1 ≤ b → b ≤ T →
        Dcap ≤ Real.log ((q : ℝ) * T) → 1 / Real.log ((q : ℝ) * T) ≤ η → η ≤ 1 / 4 →
        ∀ (flag : Bool) (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
          ∀ t ∈ Icc T (T + b), YVal flag χ η t ≤ 2 * Real.log ((q : ℝ) * T)) ∧
      (∀ (q : ℕ) [NeZero q] (T b η V : ℝ) (i J : ℕ), (q = 1 ∨ 3 ≤ q) →
        10 ≤ T → 1 ≤ b → b ≤ T → 10 ≤ Real.log ((q : ℝ) * T) →
        1 / Real.log ((q : ℝ) * T) ≤ η → η ≤ 1 / 4 →
        10 ≤ LLayer (Real.log ((q : ℝ) * T)) i →
        LLayer (Real.log ((q : ℝ) * T)) i / 2 ≤ V → V ≤ 2 * LLayer (Real.log ((q : ℝ) * T)) i →
        4 ≤ J → (J : ℝ) ≤ V → HLoss (η * Real.log ((q : ℝ) * T) * (J : ℝ) / V) ≤ (J : ℝ) - 2 →
        (25 + 9 * CGW + 10 * C3BS + 12 * C2BS) *
          (1 + (J : ℝ) + Real.log (LLayer (Real.log ((q : ℝ) * T)) i)) ≤ V / (J : ℝ) →
        ∀ (flag : Bool) (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
          ∀ t ∈ Icc T (T + b), V < RVal flag (Real.log ((q : ℝ) * T)) η i χ t →
          let D : ℝ := Real.log ((q : ℝ) * T)
          let w : ℝ := D / V
          let h : ℝ := (J : ℝ) * w
          V / (16 * (J : ℝ)) < ‖dirEval q χ t (UOv D η h i)‖ ∨
          V / (16 * (J : ℝ)) < ‖dirEval q χ t (ULong0 D η w h i)‖ ∨
          ∃ j ∈ Finset.Ico 1 J, V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖dirEval q χ t (ULongJ η w h j)‖) := by
  obtain ⟨CGW_d, hCGW_d, hGW_d⟩ := Conjectures.NegMoments.DirichletGuinandWeilInequality hGRH
  obtain ⟨CGW_z, hCGW_z, hGW_z⟩ := zeta_gw_uniform_any_b hGRH
  obtain ⟨_C1BS, C2BS, C3BS, _hC1BS, hC2BS, hC3BS, hBS_raw⟩ := Conjectures.NegMoments.BeurlingSelbergMajorant
  obtain ⟨Dcap_d, hDcap_d, hYcap_d⟩ := SingleModulusHybrid.pointwise_Y_cap hGRH zero_lt_one
  obtain ⟨Dcap_z, hDcap_z, hYcap_z⟩ := pointwise_Y_cap_q1 hGRH zero_lt_one
  have hBS_conv : ∀ (η h : ℝ), 0 < η → η ≤ 1 → 0 < h →
      let H1 : ℝ := -Real.log (1 - Real.exp (-(η * h)))
      ∀ y : ℝ, 0 < y → y ≤ h →
        0 ≤ gwWeight η h y ∧
        gwWeight η h y ≤ C2BS * (1 + (y / h) * (1 - y / h) * H1) ∧
        |gwWeight η h y - (Real.exp (-(η * y)) - Real.exp (-(2 * y)))| ≤ C3BS * (y / h) * (1 + H1) := by
    intro η h hη0 hη1 hh0 _H1 y hy hyh
    have hb' := (hBS_raw η h hη0 hη1 hh0).2.2.2.2 y hy hyh
    rw [gwWeight_eq_bs_sc η h y hy hyh]
    exact ⟨hb'.1, hb'.2.1, hb'.2.2.1⟩
  refine ⟨max CGW_d CGW_z, C2BS, C3BS, max Dcap_d Dcap_z, lt_of_lt_of_le hCGW_d (le_max_left ..),
    hC2BS, hC3BS, hDcap_d.trans (le_max_left ..), hBS_conv, ?_, ?_⟩
  · intro q _ T b η hq hT hb hbT hD hη_lo hη_hi flag χ hprim t ht
    rcases hq with hq1 | hq3
    · exact hYcap_z q T b η hq1 hT hb hbT ((le_max_right ..).trans hD) hη_lo hη_hi flag χ hprim t ht
    · exact hYcap_d q T b η hq3 hT hb hbT ((le_max_left ..).trans hD) hη_lo hη_hi flag χ hprim t ht
  · intro q _ T b η V i J hq hT hb hbT hD hη_lo hη_hi hLi hV_lo hV_hi hJ4 hJ_le_V hJH hdet_small flag χ hprim t ht hR
    have hlogL_nn : 0 ≤ Real.log (LLayer (Real.log ((q : ℝ) * T)) i) := Real.log_nonneg (by linarith)
    have hfac_nn : 0 ≤ 1 + (J : ℝ) + Real.log (LLayer (Real.log ((q : ℝ) * T)) i) := by positivity
    rcases hq with hq1 | hq3
    · have hdet_z : (25 + 9 * CGW_z + 10 * C3BS + 12 * C2BS) *
          (1 + (J : ℝ) + Real.log (LLayer (Real.log ((q : ℝ) * T)) i)) ≤ V / (J : ℝ) :=
        (mul_le_mul_of_nonneg_right (by linarith [le_max_right CGW_d CGW_z]) hfac_nn).trans hdet_small
      exact residual_cover_q1 hCGW_z hC2BS hC3BS hGW_z hBS_conv hGRH hq1 hT (by linarith) hbT
        hD hη_lo hη_hi hLi hV_lo hV_hi hJ4 hJ_le_V hJH hdet_z flag χ ht hR
    · have hdet_d : (25 + 9 * CGW_d + 10 * C3BS + 12 * C2BS + 2 * |Real.log (1 : ℝ)|) *
          (1 + (J : ℝ) + Real.log (LLayer (Real.log ((q : ℝ) * T)) i)) ≤ V / (J : ℝ) := by
        simp only [Real.log_one, abs_zero, mul_zero, add_zero]
        exact (mul_le_mul_of_nonneg_right (by linarith [le_max_left CGW_d CGW_z]) hfac_nn).trans hdet_small
      exact SingleModulusHybrid.residual_cover hCGW_d hC2BS hC3BS hGW_d hBS_conv hGRH hq3 hT hbT zero_lt_one
        hD hη_lo hη_hi hLi hV_lo hV_hi hJ4 hJH hdet_d flag χ hprim ht hR

end MertensRH
