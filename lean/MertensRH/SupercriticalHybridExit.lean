import MertensRH.SupercriticalHybridUnion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Author: Anon.
Halving-tree block-exit, residual-exit, and partition bounds for the supercritical
(`r = 1`, `0 < θ < 1`) single-modulus hybrid negative moment.
-/
namespace MertensRH
open MeasureTheory Complex Real Set Filter Finset SingleModulusHybrid
open scoped Topology

lemma BPoly_support_ge_one_sc {D η ε : ℝ} (hD : 10 ≤ D) (j : ℕ) :
    ∀ n ∈ (BPoly D η ε j).support, 1 ≤ n := fun n hn =>
  (layerBPoly_smooth (P := PLayer D j) (Q := QLayer D j)
    (fun _p hp => (Finset.mem_filter.mp hp).2) (QLayer_subset_PLayer hD le_rfl) η ε n hn).1

lemma measurableSet_GoodBlocks_sc {q : ℕ} {D : ℝ} (hD : 10 ≤ D) (η ε : ℝ) (i : ℕ)
    (χ : DirichletCharacter ℂ q) : MeasurableSet {t : ℝ | GoodBlocks D η ε i χ t} := by
  rw [show {t : ℝ | GoodBlocks D η ε i χ t} =
      ⋂ j ∈ Finset.range i, {t : ℝ | ‖dirEval q χ t (BPoly D η ε j)‖ ≤ LLayer D j} by ext t; simp [GoodBlocks]]
  exact Finset.measurableSet_biInter _ fun j _ =>
    (isClosed_le (continuous_dirEval χ (BPoly_support_ge_one_sc hD j)).norm continuous_const).measurableSet

lemma measurableSet_Surv_sc {q : ℕ} [NeZero q] (hGRH : DirichletGRH)
    (flag : Bool) {D η : ℝ} (hD : 10 ≤ D) (hη0 : 0 < η) (hη_hi : η ≤ 1 / 4)
    (i : ℕ) (χ : DirichletCharacter ℂ q) : MeasurableSet {t : ℝ | Surv flag D η i χ t} := by
  induction i with
  | zero => simp [Surv]
  | succ i ih =>
    unfold Surv
    exact ih.inter ((isClosed_le (continuous_dirEval χ (BPoly_support_ge_one_sc hD i)).norm continuous_const).measurableSet.inter
      (isClosed_le (continuous_RVal hGRH flag hD hη0 hη_hi i χ) continuous_const).measurableSet)

lemma surv_goodBlocks_sc {q : ℕ} [NeZero q] (flag : Bool) (D η : ℝ) :
    ∀ (i : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ),
      Surv flag D η i χ t → GoodBlocks D η (if flag then 1 else -1) i χ t := by
  intro i; induction i with
  | zero => intro _ _ _ j hj; omega
  | succ i ih =>
    intro χ t hs j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact ih χ t hs.1 j hlt
    · exact hs.2.1

lemma surv_prev_R_sc {q : ℕ} [NeZero q] (flag : Bool) (D η : ℝ) {i : ℕ} (hi : 1 ≤ i)
    (χ : DirichletCharacter ℂ q) (t : ℝ) (hs : Surv flag D η i χ t) :
    RVal flag D η (i - 1) χ t ≤ LLayer D i := by
  have heq : i = (i - 1) + 1 := by omega
  have h1 : RVal flag D η (i - 1) χ t ≤ LLayer D (i - 1) / 2 := (heq ▸ hs).2.2
  rwa [← LLayer_succ D (i - 1), ← heq] at h1

lemma supercritical_block_exit (hGRH : DirichletGRH)
    {q : ℕ} [NeZero q] {T b η θ Mbound : ℝ} {i : ℕ} (flag : Bool)
    (hms : SupercriticalMeanSquare q T b) (hb0 : 0 < b) (hbT : b ≤ T) (hq0 : (0 : ℝ) < q)
    (hDb_e100 : Real.exp 100 ≤ Real.log ((q : ℝ) * b))
    (hθD_Db : θ * Real.log ((q : ℝ) * T) ≤ Real.log ((q : ℝ) * b))
    (hη0 : 0 < η) (hη_hi : η ≤ 1 / 4) (hM_nn : 0 ≤ Mbound)
    (hLi : 100 ≤ LLayer (Real.log ((q : ℝ) * T)) i)
    (hlen : 26 / (LLayer (Real.log ((q : ℝ) * T)) i) ^ 3 ≤ θ / 2)
    (h40 : 40 / LLayer (Real.log ((q : ℝ) * T)) i ≤ Real.exp (-3))
    (hexp : 32 * Real.pi * Real.exp 4 * Real.exp (-2 * LLayer (Real.log ((q : ℝ) * T)) i) ≤
      1 / LLayer (Real.log ((q : ℝ) * T)) i)
    (hP_l2 : ∀ j : ℕ, ∑ n ∈ (PPoly (Real.log ((q : ℝ) * T)) η (if flag then 1 else -1) (1 / 2) j).support,
      ‖PPoly (Real.log ((q : ℝ) * T)) η (if flag then 1 else -1) (1 / 2) j n‖ ^ 2 ≤ Mbound) :
    let D : ℝ := Real.log ((q : ℝ) * T)
    letI := Classical.propDecidable
    hybridAvg q T b (fun χ t => if BlockExit flag D η i χ t then Real.exp (YVal flag χ η t) else 0) ≤
      Mbound / LLayer D i := by
  intro D; classical
  set Db : ℝ := Real.log ((q : ℝ) * b)
  set L : ℝ := LLayer D i
  set ε : ℝ := if flag then (1 : ℝ) else -1
  have hDb_le_D : Db ≤ D := Real.log_le_log (mul_pos hq0 hb0) (mul_le_mul_of_nonneg_left hbT hq0.le)
  have hD_e100 : Real.exp 100 ≤ D := hDb_e100.trans hDb_le_D
  have hD_ge10 : 10 ≤ D := le_trans (by linarith [Real.add_one_le_exp (100 : ℝ)]) hD_e100
  have hD0 : 0 < D := by linarith
  have hL0 : 0 < L := by linarith
  by_cases hi0 : i = 0
  · subst hi0
    have hzero : ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
        (if BlockExit flag D η 0 χ t then Real.exp (YVal flag χ η t) else 0) = 0 := fun χ t => by
      have hfalse : ¬ BlockExit flag D η 0 χ t := fun hbe => by
        have hB0 : BPoly D η ε 0 = 0 := by simp [BPoly, layerBPoly, QLayer_zero_empty hD_ge10]
        have hlt : L < ‖dirEval q χ t (BPoly D η ε 0)‖ := hbe.2.2
        rw [hB0, show dirEval q χ t 0 = 0 by simp [dirEval], norm_zero] at hlt; linarith
      simp only [hfalse, ↓reduceIte]
    simp_rw [hzero]; unfold hybridAvg; simp only [integral_zero, Finset.sum_const_zero, mul_zero]
    exact div_nonneg hM_nn hL0.le
  · have hi1 : 1 ≤ i := by omega
    have hLprev : LLayer D (i - 1) = 2 * L := by
      have heq : i = (i - 1) + 1 := by omega
      have h1 := LLayer_succ D (i - 1); rw [← heq] at h1; linarith
    have hLprev10 : 10 ≤ LLayer D (i - 1) := by linarith
    let m : ℕ := ⌊L⌋₊
    have hm_le : (m : ℝ) ≤ L := Nat.floor_le hL0.le
    have hm_gt : L - 1 < (m : ℝ) := Nat.sub_one_lt_floor L
    have hP_supp := PPoly_suppBound (η := η) (ε := ε) (k := 1 / 2) hD_ge10 hLprev10
    have hBL_supp := BPolyLin_suppBound_sc (η := η) hD_ge10 i
    have hε_le1 : |ε| ≤ 1 := by cases flag <;> simp [ε]
    have hpt_le : hybridAvg q T b (fun χ t => if BlockExit flag D η i χ t then Real.exp (YVal flag χ η t) else 0) ≤
        Real.exp (L + 1) * hybridAvg q T b (fun χ t =>
          if L / 2 < ‖dirEval q χ t (BPolyLin D η i)‖ then
            ‖dirEval q χ t (PPoly D η ε (1 / 2) (i - 1))‖ ^ 2 else 0) := by
      rw [← hybridAvg_const_mul]
      refine hybridAvg_mono hb0 ?_ ?_ ?_
      · intro χ _
        refine integrableOn_ite_continuous_sc (Real.continuous_exp.comp (continuous_YVal hGRH flag χ hη0 hη_hi)) ?_
        have h2 : MeasurableSet {t : ℝ | i = 0 ∨ RVal flag D η (i - 1) χ t ≤ L} := by
          rw [show {t : ℝ | i = 0 ∨ RVal flag D η (i - 1) χ t ≤ L} = {t : ℝ | RVal flag D η (i - 1) χ t ≤ L} by ext t; simp [hi0]]
          exact (isClosed_le (continuous_RVal hGRH flag hD_ge10 hη0 hη_hi (i - 1) χ) continuous_const).measurableSet
        unfold BlockExit; dsimp only
        exact (measurableSet_GoodBlocks_sc hD_ge10 η ε i χ).inter (h2.inter
          (isOpen_lt continuous_const (continuous_dirEval χ (BPoly_support_ge_one_sc hD_ge10 i)).norm).measurableSet)
      · intro χ _
        exact (integrableOn_ite_continuous_sc ((continuous_dirEval χ (fun n hn => (hP_supp n hn).1)).norm.pow 2)
          (isOpen_lt continuous_const (continuous_dirEval χ (fun n hn => (hBL_supp n hn).1)).norm).measurableSet).const_mul _
      · intro χ _ t _
        by_cases hbe : BlockExit flag D η i χ t
        · simp only [hbe, ↓reduceIte]
          obtain ⟨hgood, hRor, hBgt⟩ := hbe
          have hR_le : RVal flag D η (i - 1) χ t ≤ L := hRor.resolve_left hi0
          have hBL_gt : L / 2 < ‖dirEval q χ t (BPolyLin D η i)‖ := by
            linarith [norm_sub_norm_le (dirEval q χ t (BPoly D η ε i)) (dirEval q χ t (BPolyLin D η i)),
              (BPoly_quad_bound hD_ge10 hη0 hε_le1 i χ t).1]
          simp only [hBL_gt, ↓reduceIte]
          have hPlb := PPoly_lower hD_ge10 (by norm_num : (0 : ℝ) < 1 / 2) le_rfl hLprev10 χ t (fun j hj => hgood j (by omega))
          rw [show YVal flag χ η t = RVal flag D η (i - 1) χ t + (SVal D η ε (i - 1) χ t).re by unfold RVal; ring, Real.exp_add]
          exact (mul_le_mul (Real.exp_le_exp.mpr hR_le) (by simpa only [show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul] using hPlb)
            (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq (by rw [← mul_assoc, ← Real.exp_add])
        · simp only [hbe, ↓reduceIte]; split_ifs <;> positivity
    refine hpt_le.trans ?_
    have hsupp : DirSuppBound (dirMul (PPoly D η ε (1 / 2) (i - 1)) (dirPow (BPolyLin D η i) m))
        (Real.exp (5 * D / L ^ 3)) := by
      have h1 := dirSuppBound_mul hP_supp (dirSuppBound_pow (Real.one_le_exp (by positivity)) hBL_supp m)
      refine fun n hn => ⟨(h1 n hn).1, (h1 n hn).2.trans ?_⟩
      rw [hLprev, ← Real.exp_nat_mul, ← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hm1 : (m : ℝ) * (D / L ^ 4) ≤ D / L ^ 3 :=
        (mul_le_mul_of_nonneg_right hm_le (by positivity : 0 ≤ D / L ^ 4)).trans_eq (by field_simp [hL0.ne'])
      change 26 * D / (2 * L) ^ 3 + (m : ℝ) * (D / L ^ 4) ≤ 5 * D / L ^ 3
      linarith [show 26 * D / (2 * L) ^ 3 = (26 / 8 : ℝ) * (D / L ^ 3) by ring,
        show 5 * D / L ^ 3 = 5 * (D / L ^ 3) by ring, show (0 : ℝ) ≤ D / L ^ 3 by positivity]
    have hlen_5 : 5 * D / L ^ 3 ≤ Db - (8 / 10 : ℝ) * Db / Real.log Db := by
      have hlogDb : 100 ≤ Real.log Db := by have := Real.log_le_log (Real.exp_pos 100) hDb_e100; rwa [Real.log_exp] at this
      have hDb0 : 0 < Db := lt_of_lt_of_le (Real.exp_pos 100) hDb_e100
      have hsmall : (8 / 10 : ℝ) * Db / Real.log Db ≤ Db / 2 := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
      have h5_26 : 5 * D / L ^ 3 ≤ (θ / 2) * D := by
        have hm := mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right (by norm_num : (5 : ℝ) ≤ 26) (by positivity)).trans hlen) hD0.le
        linarith [hm, show 5 / L ^ 3 * D = 5 * D / L ^ 3 by ring]
      linarith only [hθD_Db, hsmall, h5_26]
    have hmk := hybridAvg_markov_gen hms hb0 (Real.one_le_exp (by positivity)) (by rwa [Real.log_exp])
      (by positivity : 0 < L / 2) _ _ m (fun n hn => (hP_supp n hn).1) (fun n hn => (hBL_supp n hn).1) hsupp
    have hdisj := dirMul_l2_disjoint (PPoly_smooth (η := η) (ε := ε) (k := 1 / 2) hD_ge10 (i - 1))
      (dirSmooth_pow (dirSmooth_linear_sum_sc (Q := QLayer D i)
        (fun p hp => (Finset.mem_filter.mp (QLayer_subset_PLayer hD_ge10 le_rfl hp)).2)
        (fun p => (-(primeAmp η p : ℝ) : ℂ))) m) (PLayer_pred_disjoint_QLayer_sc hi1)
    have hlin := linear_pow_l2_le (Q := QLayer D i)
      (fun p hp => (Finset.mem_filter.mp (QLayer_subset_PLayer hD_ge10 le_rfl hp)).2)
      (fun p => (-(primeAmp η p : ℝ) : ℂ)) m
    have hquad2 : ∑ p ∈ QLayer D i, ‖(-(primeAmp η p : ℝ) : ℂ)‖ ^ 2 ≤ 10 := by
      simpa only [Complex.ofReal_neg] using (BPoly_quad_bound hD_ge10 hη0 hε_le1 i (1 : DirichletCharacter ℂ q) 0).2
    have hfac_le : (m.factorial : ℝ) ≤ L ^ m :=
      (by exact_mod_cast Nat.factorial_le_pow m : (m.factorial : ℝ) ≤ (m : ℝ) ^ m).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le m)
    have hprod_l2 : ∑ n ∈ (dirMul (PPoly D η ε (1 / 2) (i - 1)) (dirPow (BPolyLin D η i) m)).support,
        ‖dirMul (PPoly D η ε (1 / 2) (i - 1)) (dirPow (BPolyLin D η i) m) n‖ ^ 2 ≤ Mbound * (10 * L) ^ m := by
      unfold BPolyLin; rw [hdisj, mul_pow]
      exact mul_le_mul (hP_l2 (i - 1)) (hlin.trans (by
        rw [mul_comm (10 ^ m)]; exact mul_le_mul hfac_le (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hquad2 m)
          (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) m) (pow_nonneg hL0.le m)))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) hM_nn
    have hpow : (1 / (L / 2) ^ 2) ^ m * (10 * L) ^ m ≤ Real.exp (3 - 3 * L) := by
      rw [← mul_pow, show (1 / (L / 2) ^ 2) * (10 * L) = 40 / L by field_simp [hL0.ne']; ring]
      refine (pow_le_pow_left₀ (by positivity) h40 m).trans ?_
      rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by linarith)
    have hfinal : Real.exp (L + 1) * (32 * Real.pi * Mbound * Real.exp (3 - 3 * L)) ≤ Mbound / L := by
      have h1 : Real.exp (L + 1) * Real.exp (3 - 3 * L) = Real.exp 4 * Real.exp (-2 * L) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (L + 1) * (32 * Real.pi * Mbound * Real.exp (3 - 3 * L)) =
          Mbound * (32 * Real.pi * Real.exp 4 * Real.exp (-2 * L)) := by
        calc Real.exp (L + 1) * (32 * Real.pi * Mbound * Real.exp (3 - 3 * L))
            = (32 * Real.pi * Mbound) * (Real.exp (L + 1) * Real.exp (3 - 3 * L)) := by ring
          _ = Mbound * (32 * Real.pi * Real.exp 4 * Real.exp (-2 * L)) := by rw [h1]; ring
      rw [h2]; exact (mul_le_mul_of_nonneg_left hexp hM_nn).trans_eq (by ring)
    calc Real.exp (L + 1) * hybridAvg q T b (fun χ t =>
            if L / 2 < ‖dirEval q χ t (BPolyLin D η i)‖ then ‖dirEval q χ t (PPoly D η ε (1 / 2) (i - 1))‖ ^ 2 else 0)
        ≤ Real.exp (L + 1) * (32 * Real.pi * Mbound * ((1 / (L / 2) ^ 2) ^ m * (10 * L) ^ m)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          exact (hmk.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_l2 (by positivity)) (by positivity))).trans_eq (by ring)
      _ ≤ Mbound / L := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) (Real.exp_pos _).le).trans hfinal

lemma supercritical_residual_exit (hGRH : DirichletGRH)
    {q : ℕ} [NeZero q] {T b η θ Mbound : ℝ} {i : ℕ} (flag : Bool)
    (hb0 : 0 < b) (hD_ge10 : 10 ≤ Real.log ((q : ℝ) * T))
    (hη0 : 0 < η) (hη_hi : η ≤ 1 / 4) (hM_nn : 0 ≤ Mbound)
    (hLi : 10 ≤ LLayer (Real.log ((q : ℝ) * T)) i)
    (hdecay : Real.exp 1 * 96 * Real.pi * (1 + (3 / 2) * LLayer (Real.log ((q : ℝ) * T)) i) *
      Real.exp (-(3 * (1 / θ) / 2) * LLayer (Real.log ((q : ℝ) * T)) i /
        Real.log (2 * LLayer (Real.log ((q : ℝ) * T)) i)) ≤ 1 / LLayer (Real.log ((q : ℝ) * T)) i)
    (htail : ∀ V : ℝ, LLayer (Real.log ((q : ℝ) * T)) i / 2 ≤ V → V ≤ 2 * LLayer (Real.log ((q : ℝ) * T)) i →
      let D := Real.log ((q : ℝ) * T)
      let L := LLayer D i
      let ε := if flag then (1 : ℝ) else -1
      letI := Classical.propDecidable
      hybridAvg q T b (fun χ t => if V < RVal flag D η i χ t then
        ‖dirEval q χ t (PPoly D η ε (1 / 2) i)‖ ^ 2 else 0) ≤
        96 * Real.pi * Mbound * Real.exp (-V - (3 * (1 / θ) / 2) * L / Real.log (2 * L))) :
    let D : ℝ := Real.log ((q : ℝ) * T)
    letI := Classical.propDecidable
    hybridAvg q T b (fun χ t => if ResidExit flag D η i χ t then Real.exp (YVal flag χ η t) else 0) ≤
      Mbound / LLayer D i := by
  intro D; classical
  set L : ℝ := LLayer D i
  set ε : ℝ := if flag then (1 : ℝ) else -1
  have hP_1 : ∀ n ∈ (PPoly D η ε (1 / 2) i).support, 1 ≤ n :=
    fun n hn => (PPoly_suppBound (η := η) (ε := ε) (k := 1 / 2) hD_ge10 hLi n hn).1
  have hpt : hybridAvg q T b (fun χ t => if ResidExit flag D η i χ t then Real.exp (YVal flag χ η t) else 0) ≤
      Real.exp 1 * hybridAvg q T b (fun χ t =>
        if L / 2 < RVal flag D η i χ t ∧ RVal flag D η i χ t ≤ 2 * L then
          Real.exp (RVal flag D η i χ t) * ‖dirEval q χ t (PPoly D η ε (1 / 2) i)‖ ^ 2 else 0) := by
    rw [← hybridAvg_const_mul]
    refine hybridAvg_mono hb0 ?_ ?_ ?_
    · intro χ _
      refine integrableOn_ite_continuous_sc (Real.continuous_exp.comp (continuous_YVal hGRH flag χ hη0 hη_hi)) ?_
      unfold ResidExit; dsimp only
      exact (measurableSet_GoodBlocks_sc hD_ge10 η ε (i + 1) χ).inter
        ((isOpen_lt continuous_const (continuous_RVal hGRH flag hD_ge10 hη0 hη_hi i χ)).measurableSet.inter
          (isClosed_le (continuous_RVal hGRH flag hD_ge10 hη0 hη_hi i χ) continuous_const).measurableSet)
    · intro χ _
      have hR := continuous_RVal hGRH flag hD_ge10 hη0 hη_hi i χ
      exact (integrableOn_ite_continuous_sc ((Real.continuous_exp.comp hR).mul ((continuous_dirEval χ hP_1).norm.pow 2))
        ((isOpen_lt continuous_const hR).measurableSet.inter (isClosed_le hR continuous_const).measurableSet)).const_mul _
    · intro χ _ t _
      by_cases hre : ResidExit flag D η i χ t
      · simp only [hre, ↓reduceIte]
        obtain ⟨hgood, hRlo, hRhi⟩ := hre
        have hRlo' : L / 2 < RVal flag D η i χ t := hRlo
        have hRhi' : RVal flag D η i χ t ≤ 2 * L := hRhi
        simp only [hRlo', hRhi', and_self, ↓reduceIte]
        have hPlb := PPoly_lower hD_ge10 (by norm_num : (0 : ℝ) < 1 / 2) le_rfl hLi χ t (fun j hj => hgood j (Nat.lt_succ_of_le hj))
        rw [show YVal flag χ η t = RVal flag D η i χ t + (SVal D η ε i χ t).re by unfold RVal; ring, Real.exp_add]
        have h2 : Real.exp (SVal D η ε i χ t).re ≤ Real.exp 1 * ‖dirEval q χ t (PPoly D η ε (1 / 2) i)‖ ^ 2 := by
          simpa only [show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul] using hPlb
        linarith [mul_le_mul_of_nonneg_left h2 (Real.exp_pos (RVal flag D η i χ t)).le]
      · simp only [hre, ↓reduceIte]; split_ifs <;> positivity
  refine hpt.trans ?_
  have hlc := compact_layer_cake_sc (q := q) (T := T) (b := b) (a := L / 2) (b' := 2 * L) hb0 (by linarith)
    (f := fun χ t => RVal flag D η i χ t)
    (w := fun χ t => ‖dirEval q χ t (PPoly D η ε (1 / 2) i)‖ ^ 2)
    (fun χ _ => continuous_RVal hGRH flag hD_ge10 hη0 hη_hi i χ)
    (fun χ _ => (continuous_dirEval χ hP_1).norm.pow 2) (fun _ _ _ => sq_nonneg _)
  set E_decay : ℝ := Real.exp (-(3 * (1 / θ) / 2) * L / Real.log (2 * L))
  have hptV : ∀ V : ℝ, L / 2 ≤ V → V ≤ 2 * L →
      Real.exp V * hybridAvg q T b (fun χ t => if V < RVal flag D η i χ t then
        ‖dirEval q χ t (PPoly D η ε (1 / 2) i)‖ ^ 2 else 0) ≤ 96 * Real.pi * Mbound * E_decay := fun V hVlo hVhi => by
    have hm := mul_le_mul_of_nonneg_left (htail V hVlo hVhi) (Real.exp_pos V).le
    refine hm.trans_eq ?_
    have hex : Real.exp V * Real.exp (-V - (3 * (1 / θ) / 2) * L / Real.log (2 * L)) = E_decay := by
      rw [← Real.exp_add]; dsimp [E_decay]; congr 1; ring
    have hLL : LLayer (Real.log ((q : ℝ) * T)) i = L := rfl
    rw [hLL, ← hex]; ring
  have hbdry := hptV (L / 2) le_rfl (by linarith)
  have hint_le : ∫ V in Icc (L / 2) (2 * L), Real.exp V * hybridAvg q T b (fun χ t =>
      if V < RVal flag D η i χ t then ‖dirEval q χ t (PPoly D η ε (1 / 2) i)‖ ^ 2 else 0) ≤
      (3 / 2 : ℝ) * L * (96 * Real.pi * Mbound * E_decay) := by
    refine (setIntegral_mono_on hlc.1 (integrableOn_const isCompact_Icc.measure_ne_top) measurableSet_Icc
      (fun V hV => hptV V hV.1 hV.2)).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * L - L / 2)]; ring
  have h1 : Real.exp 1 * (Real.exp (L / 2) * hybridAvg q T b (fun χ t =>
        if L / 2 < RVal flag D η i χ t then ‖dirEval q χ t (PPoly D η ε (1 / 2) i)‖ ^ 2 else 0) +
      ∫ V in Icc (L / 2) (2 * L), Real.exp V * hybridAvg q T b (fun χ t =>
        if V < RVal flag D η i χ t then ‖dirEval q χ t (PPoly D η ε (1 / 2) i)‖ ^ 2 else 0)) ≤
      Mbound * (Real.exp 1 * 96 * Real.pi * (1 + (3 / 2) * L) * E_decay) :=
    (mul_le_mul_of_nonneg_left (add_le_add hbdry hint_le) (Real.exp_pos 1).le).trans_eq (by ring)
  have hlc_le : Real.exp 1 * hybridAvg q T b (fun χ t =>
      if L / 2 < RVal flag D η i χ t ∧ RVal flag D η i χ t ≤ 2 * L then
        Real.exp (RVal flag D η i χ t) * ‖dirEval q χ t (PPoly D η ε (1 / 2) i)‖ ^ 2 else 0) ≤
      Real.exp 1 * (Real.exp (L / 2) * hybridAvg q T b (fun χ t =>
        if L / 2 < RVal flag D η i χ t then ‖dirEval q χ t (PPoly D η ε (1 / 2) i)‖ ^ 2 else 0) +
      ∫ V in Icc (L / 2) (2 * L), Real.exp V * hybridAvg q T b (fun χ t =>
        if V < RVal flag D η i χ t then ‖dirEval q χ t (PPoly D η ε (1 / 2) i)‖ ^ 2 else 0)) := by
    convert mul_le_mul_of_nonneg_left hlc.2 (Real.exp_pos 1).le
  exact (hlc_le.trans h1).trans ((mul_le_mul_of_nonneg_left hdecay hM_nn).trans_eq (mul_one_div Mbound L))

lemma halving_tree_partition_sc {q : ℕ} [NeZero q] (flag : Bool) {D η : ℝ}
    (hD : 10 ≤ D) (χ : DirichletCharacter ℂ q) (t : ℝ) (hY_cap : YVal flag χ η t ≤ 2 * D)
    (I : ℕ) (f : ℝ) (hf_nn : 0 ≤ f) :
    letI := Classical.propDecidable
    f ≤ (if Surv flag D η I χ t then f else 0) +
      ∑ i ∈ Finset.range I, ((if BlockExit flag D η i χ t then f else 0) + (if ResidExit flag D η i χ t then f else 0)) := by
  classical
  set ε : ℝ := if flag then (1 : ℝ) else -1
  have hstep : ∀ i : ℕ, (if Surv flag D η i χ t then f else 0) ≤ (if Surv flag D η (i + 1) χ t then f else 0) +
      ((if BlockExit flag D η i χ t then f else 0) + (if ResidExit flag D η i χ t then f else 0)) := fun i => by
    by_cases hs : Surv flag D η i χ t
    · simp only [hs, ↓reduceIte]
      by_cases hs1 : Surv flag D η (i + 1) χ t
      · simp only [hs1, ↓reduceIte]
        have h1 : 0 ≤ (if BlockExit flag D η i χ t then f else 0) := by split_ifs <;> linarith
        have h2 : 0 ≤ (if ResidExit flag D η i χ t then f else 0) := by split_ifs <;> linarith
        linarith
      · simp only [hs1, ↓reduceIte, zero_add]
        have hgood := surv_goodBlocks_sc flag D η i χ t hs
        by_cases hB : LLayer D i < ‖dirEval q χ t (BPoly D η ε i)‖
        · have hbe : BlockExit flag D η i χ t :=
            ⟨hgood, if hi0 : i = 0 then Or.inl hi0 else Or.inr (surv_prev_R_sc flag D η (by omega) χ t hs), hB⟩
          simp only [hbe, ↓reduceIte]
          have h2 : 0 ≤ (if ResidExit flag D η i χ t then f else 0) := by split_ifs <;> linarith
          linarith
        · have hBle : ‖dirEval q χ t (BPoly D η ε i)‖ ≤ LLayer D i := le_of_not_gt hB
          have hRgt : LLayer D i / 2 < RVal flag D η i χ t := by by_contra hRle; exact hs1 ⟨hs, hBle, le_of_not_gt hRle⟩
          have hgood1 : GoodBlocks D η ε (i + 1) χ t := fun j hj => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl; exact hgood j hlt; exact hBle
          have hRhi : RVal flag D η i χ t ≤ 2 * LLayer D i := by
            by_cases hi0 : i = 0
            · subst hi0
              have hS0 : SVal D η ε 0 χ t = 0 := by unfold SVal; simp [BPoly, layerBPoly, QLayer_zero_empty hD, dirEval]
              unfold RVal; rw [hS0, Complex.zero_re, sub_zero, show LLayer D 0 = 2 * D by simp [LLayer]]; linarith
            · have hprev := surv_prev_R_sc flag D η (by omega : 1 ≤ i) χ t hs
              have hSstep : SVal D η ε i χ t = SVal D η ε (i - 1) χ t + dirEval q χ t (BPoly D η ε i) := by
                unfold SVal; rw [show i + 1 = (i - 1 + 1) + 1 by omega, Finset.sum_range_succ, show i - 1 + 1 = i by omega]
              have hRstep : RVal flag D η i χ t = RVal flag D η (i - 1) χ t - (dirEval q χ t (BPoly D η ε i)).re := by
                unfold RVal; rw [hSstep, Complex.add_re]; ring
              linarith [(neg_le_abs _).trans (Complex.abs_re_le_norm (dirEval q χ t (BPoly D η ε i)))]
          have hre : ResidExit flag D η i χ t := ⟨hgood1, hRgt, hRhi⟩
          simp only [hre, ↓reduceIte]
          have h1 : 0 ≤ (if BlockExit flag D η i χ t then f else 0) := by split_ifs <;> linarith
          linarith
    · simp only [hs, ↓reduceIte]
      have h0 : 0 ≤ (if Surv flag D η (i + 1) χ t then f else 0) := by split_ifs <;> linarith
      have h1 : 0 ≤ (if BlockExit flag D η i χ t then f else 0) := by split_ifs <;> linarith
      have h2 : 0 ≤ (if ResidExit flag D η i χ t then f else 0) := by split_ifs <;> linarith
      linarith
  induction I with
  | zero => simp [Surv]
  | succ k ih => rw [Finset.sum_range_succ]; linarith [hstep k]

end MertensRH
