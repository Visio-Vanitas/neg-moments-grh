import MertensRH.EndToEndClosures

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Author: Anon.
Dyadic symmetric covering, small/high geometric sums, disjoint dyadic block union,
and unified sharp-block negative moment wrapper for the short-interval vertical integral.
-/
namespace MertensRH
open MeasureTheory Complex Real Set Filter Finset
open scoped Topology

lemma dyadic_symmetric_cover_si {f : ℝ → ℝ} {B : ℝ}
    (hf_int : Integrable f)
    (hB : ∀ N : ℕ,
      (∫ t in Icc (-16 : ℝ) 16, f t) +
      ∑ k ∈ Finset.range N,
        ((∫ t in Icc ((2 : ℝ) ^ (k + 4)) ((2 : ℝ) ^ (k + 5)), f t) +
         (∫ t in Icc (-(2 : ℝ) ^ (k + 5)) (-(2 : ℝ) ^ (k + 4)), f t)) ≤ B) :
    ∫ t : ℝ, f t ≤ B := by
  have hpart_eq : ∀ N : ℕ,
      (∫ t in (-(2 : ℝ) ^ (N + 4))..((2 : ℝ) ^ (N + 4)), f t) =
      (∫ t in Icc (-16 : ℝ) 16, f t) +
      ∑ k ∈ Finset.range N,
        ((∫ t in Icc ((2 : ℝ) ^ (k + 4)) ((2 : ℝ) ^ (k + 5)), f t) +
         (∫ t in Icc (-(2 : ℝ) ^ (k + 5)) (-(2 : ℝ) ^ (k + 4)), f t)) := by
    intro N; induction N with
    | zero =>
      simp only [Nat.zero_add, Finset.range_zero, Finset.sum_empty, add_zero]
      rw [show (2 : ℝ) ^ 4 = 16 by norm_num, intervalIntegral.integral_of_le (by norm_num : (-16 : ℝ) ≤ 16),
        MeasureTheory.integral_Icc_eq_integral_Ioc]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
      set R : ℝ := (2 : ℝ) ^ (n + 4)
      have hR0 : 0 < R := by positivity
      have hR2 : (2 : ℝ) ^ (n + 1 + 4) = 2 * R := by dsimp [R]; rw [show n + 1 + 4 = (n + 4) + 1 by omega, pow_succ]; ring
      rw [hR2]
      have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hf_int.intervalIntegrable (a := -(2 * R)) (b := -R)) (hf_int.intervalIntegrable (a := -R) (b := R))
      have hb := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hf_int.intervalIntegrable (a := -(2 * R)) (b := R)) (hf_int.intervalIntegrable (a := R) (b := 2 * R))
      have hpos_int : (∫ t in R..(2 * R), f t) = ∫ t in Icc R (2 * R), f t := by
        rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Icc_eq_integral_Ioc]
      have hneg_int : (∫ t in (-(2 * R))..(-R), f t) = ∫ t in Icc (-(2 * R)) (-R), f t := by
        rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Icc_eq_integral_Ioc]
      linarith
  have htend_pow : Tendsto (fun N : ℕ => (2 : ℝ) ^ (N + 4)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_atTop_mono (fun n => Nat.le_add_right n 4) tendsto_id)
  exact le_of_tendsto (intervalIntegral_tendsto_integral hf_int (tendsto_neg_atTop_atBot.comp htend_pow) htend_pow)
    (Eventually.of_forall fun N => by dsimp only [Function.comp_apply]; rw [hpart_eq N]; exact hB N)

lemma small_dyadic_pow_sum_si {A : ℝ} (hA : 0 < A) (N : ℕ) :
    ∑ k ∈ (Finset.range N).filter (fun k => (2 : ℝ) ^ (k + 4) < A), (2 : ℝ) ^ (k + 4) ≤ 2 * A := by
  let S := (Finset.range N).filter (fun k => (2 : ℝ) ^ (k + 4) < A)
  by_cases hemp : S = ∅
  · simp [S, hemp]; positivity
  · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
    let m := S.max' hne
    have hm_lt : (2 : ℝ) ^ (m + 4) < A := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
    have hsub : S ⊆ Finset.range (m + 1) := fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S k hk))
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => by positivity : ∀ k ∈ Finset.range (m + 1), k ∉ S → 0 ≤ (2 : ℝ) ^ (k + 4))
    have h2 : ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ (k + 4) = (2 : ℝ) ^ 4 * ((2 : ℝ) ^ (m + 1) - 1) := by
      have hgeom : ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ k = (2 : ℝ) ^ (m + 1) - 1 := by
        linarith [geom_sum_eq (show (2 : ℝ) ≠ 1 by norm_num) (m + 1)]
      rw [← hgeom, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [pow_add]; ring
    have heq : (2 : ℝ) ^ 4 * (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ (m + 4) := by
      rw [← pow_add, show 4 + (m + 1) = (m + 4) + 1 by omega, pow_succ]; ring
    linarith [h1, h2, heq, hm_lt]

lemma high_dyadic_inv_sum_si {A : ℝ} (hA : 0 < A) (N : ℕ) :
    ∑ k ∈ (Finset.range N).filter (fun k => A ≤ (2 : ℝ) ^ (k + 4)), (1 : ℝ) / (2 : ℝ) ^ (k + 4) ≤ 2 / A := by
  let S := (Finset.range N).filter (fun k => A ≤ (2 : ℝ) ^ (k + 4))
  by_cases hemp : S = ∅
  · simp [S, hemp]; positivity
  · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
    let m := S.min' hne
    have hm_ge : A ≤ (2 : ℝ) ^ (m + 4) := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
    have hsub : S ⊆ Finset.Ico m N := fun k hk =>
      Finset.mem_Ico.mpr ⟨Finset.min'_le S k hk, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => by positivity : ∀ k ∈ Finset.Ico m N, k ∉ S → 0 ≤ (1 : ℝ) / (2 : ℝ) ^ (k + 4))
    have hm_le : m ≤ N := (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem S hne)).1).le
    have h2 : ∑ k ∈ Finset.Ico m N, (1 : ℝ) / (2 : ℝ) ^ (k + 4) =
        ((1 : ℝ) / (2 : ℝ) ^ (m + 4)) * ∑ j ∈ Finset.range (N - m), (1 / 2 : ℝ) ^ j := by
      rw [show Finset.Ico m N = Finset.Ico (0 + m) ((N - m) + m) by rw [zero_add, Nat.sub_add_cancel hm_le],
        ← Finset.sum_Ico_add' (fun k => (1 : ℝ) / (2 : ℝ) ^ (k + 4)) 0 (N - m) m,
        show Finset.Ico 0 (N - m) = Finset.range (N - m) by ext x; simp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show j + m + 4 = (m + 4) + j by omega, pow_add, one_div_pow]; field_simp
    have hgeom : ∑ j ∈ Finset.range (N - m), (1 / 2 : ℝ) ^ j ≤ 2 := by
      have hgs := geom_sum_eq (show (1 / 2 : ℝ) ≠ 1 by norm_num) (N - m)
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ (N - m) := by positivity
      have hrew : ((1 / 2 : ℝ) ^ (N - m) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (N - m) := by ring
      linarith
    calc ∑ k ∈ S, (1 : ℝ) / (2 : ℝ) ^ (k + 4)
        ≤ ((1 : ℝ) / (2 : ℝ) ^ (m + 4)) * ∑ j ∈ Finset.range (N - m), (1 / 2 : ℝ) ^ j := h1.trans_eq h2
      _ ≤ ((1 : ℝ) / (2 : ℝ) ^ (m + 4)) * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ ≤ (1 / A) * 2 := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hA hm_ge) (by norm_num)
      _ = 2 / A := by ring

lemma sum_disjoint_dyadic_le_Icc {f : ℝ → ℝ} {A B : ℝ} (S : Finset ℕ)
    (hf_cont : Continuous f) (hf_nn : ∀ t, 0 ≤ f t) (_hAB : A ≤ B)
    (hS : ∀ k ∈ S, A ≤ (2 : ℝ) ^ (k + 4) ∧ (2 : ℝ) ^ (k + 5) ≤ B) :
    ∑ k ∈ S, ∫ t in Icc ((2 : ℝ) ^ (k + 4)) ((2 : ℝ) ^ (k + 5)), f t ≤ ∫ t in Icc A B, f t := by
  by_cases hemp : S = ∅
  · rw [hemp, Finset.sum_empty]; exact MeasureTheory.setIntegral_nonneg measurableSet_Icc fun t _ => hf_nn t
  · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
    let m := S.min' hne
    let M := S.max' hne
    have hsub : S ⊆ Finset.Icc m M := fun k hk => Finset.mem_Icc.mpr ⟨Finset.min'_le S k hk, Finset.le_max' S k hk⟩
    have h1 : ∑ k ∈ S, ∫ t in Icc ((2 : ℝ) ^ (k + 4)) ((2 : ℝ) ^ (k + 5)), f t ≤
        ∑ k ∈ Finset.Icc m M, ∫ t in Icc ((2 : ℝ) ^ (k + 4)) ((2 : ℝ) ^ (k + 5)), f t :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
        MeasureTheory.setIntegral_nonneg measurableSet_Icc fun t _ => hf_nn t
    have hmM : m ≤ M := Finset.min'_le S M (Finset.max'_mem S hne)
    have htele : ∀ n : ℕ, m ≤ n →
        ∑ k ∈ Finset.Icc m n, ∫ t in Icc ((2 : ℝ) ^ (k + 4)) ((2 : ℝ) ^ (k + 5)), f t =
        ∫ t in Icc ((2 : ℝ) ^ (m + 4)) ((2 : ℝ) ^ (n + 5)), f t := by
      intro n hmn; induction n, hmn using Nat.le_induction with
      | base => simp
      | succ r hmr ih =>
        rw [show Finset.Icc m (r + 1) = insert (r + 1) (Finset.Icc m r) by ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), ih, add_comm]
        have h1le : (2 : ℝ) ^ (m + 4) ≤ (2 : ℝ) ^ (r + 5) := pow_le_pow_right₀ (by norm_num) (by omega)
        have h2le : (2 : ℝ) ^ (r + 5) ≤ (2 : ℝ) ^ (r + 1 + 5) := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
          MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (h1le.trans h2le), ← intervalIntegral.integral_of_le h1le,
          ← intervalIntegral.integral_of_le h2le]
        exact intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hf_cont.intervalIntegrable ((2 : ℝ) ^ (m + 4)) ((2 : ℝ) ^ (r + 5)))
          (hf_cont.intervalIntegrable ((2 : ℝ) ^ (r + 5)) ((2 : ℝ) ^ (r + 1 + 5)))
    refine h1.trans ((htele M hmM).trans_le ?_)
    have hA_le : A ≤ (2 : ℝ) ^ (m + 4) := (hS m (Finset.min'_mem S hne)).1
    have hB_ge : (2 : ℝ) ^ (M + 5) ≤ B := (hS M (Finset.max'_mem S hne)).2
    exact MeasureTheory.setIntegral_mono_set hf_cont.integrableOn_Icc (Filter.Eventually.of_forall hf_nn)
      (Filter.Eventually.of_forall fun t ht => ⟨hA_le.trans ht.1, ht.2.trans hB_ge⟩)

lemma expsum_sharp_blocks_si (hGRH : DirichletGRH) (flag : Bool) :
    ∃ C_sharp D0 : ℝ, 0 < C_sharp ∧ Real.exp 100 ≤ D0 ∧
      (∀ (l : ℕ) [NeZero l] (B η : ℝ), 0 < (ApAllModuli.primSet l).card → 10 ≤ B →
        D0 ≤ Real.log ((l : ℝ) * B) → 1 / Real.log ((l : ℝ) * B) ≤ η → η ≤ 1 / 4 →
        ∫ t in Icc B (2 * B),
          ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
            ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) ≤
          B * C_sharp * η ^ (-(1 / 4 : ℝ))) ∧
      (∀ (l : ℕ) [NeZero l] (η : ℝ), 3 ≤ l → 0 < (ApAllModuli.primSet l).card →
        D0 ≤ Real.log ((l : ℝ) * 20) → 1 / Real.log ((l : ℝ) * 20) ≤ η → η ≤ 1 / 4 →
        ∫ t in Icc (-10 : ℝ) 10,
          ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
            ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) ≤
          20 * C_sharp * η ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨C_low, D0_low, hC_low, hD0_low, hLow⟩ := SharpLow.sharp_moment_low hGRH flag
  obtain ⟨C_hyb, D0_hyb, hC_hyb, hD0_hyb, hHyb⟩ :=
    Conjectures.NegMoments.SingleModulusHybridMoment hGRH 1 1 1 zero_lt_one le_rfl zero_lt_one le_rfl zero_lt_one
  obtain ⟨C_zeta, D0_zeta, hC_zeta, hD0_zeta, hZeta⟩ := ZetaSharp.zeta_sharp_moment_flag hGRH flag
  let D0 : ℝ := max D0_low (max D0_hyb D0_zeta)
  let C_sharp : ℝ := max C_low (max C_hyb C_zeta)
  refine ⟨C_sharp, D0, lt_of_lt_of_le hC_low (le_max_left ..), hD0_low.trans (le_max_left ..), ?_, ?_⟩
  · intro l _ B η hcard_pos hB10 hD0_le hη_lo hη_hi
    have hB0 : 0 < B := by linarith
    have hη0 : 0 < η := lt_of_lt_of_le (div_pos zero_lt_one (lt_of_lt_of_le (Real.exp_pos 100) ((hD0_low.trans (le_max_left ..)).trans hD0_le))) hη_lo
    have hcard_r : (0 : ℝ) < ((ApAllModuli.primSet l).card : ℝ) := by exact_mod_cast hcard_pos
    have hrew : ∫ t in Icc B (2 * B), ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
          ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) =
        B * ((1 / (B * ((ApAllModuli.primSet l).card : ℝ))) *
          ∑ χ ∈ ApAllModuli.primSet l, ∫ t in Icc B (B + B), ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) := by
      rw [show 2 * B = B + B by ring, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_finsetSum _ (fun χ _ => (CoarseBounds.continuous_norm_Fg_lineS hGRH flag χ hη0 hη_hi).integrableOn_Icc)]
      field_simp [hB0.ne', hcard_r.ne']
    by_cases hl2 : l = 2
    · subst hl2
      have hcard_r0 : ((ApAllModuli.primSet 2).card : ℝ) = 0 := by
        rw [ApAllModuli.primSet_card_eq_primCount (by norm_num)]; unfold ApAllModuli.primCount
        rw [show (2 : ℕ).divisors = {1, 2} by decide, Finset.sum_pair (by decide)]
        norm_num [ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 2), ArithmeticFunction.moebius_apply_one]
      have : (ApAllModuli.primSet 2).card = 0 := by exact_mod_cast hcard_r0
      omega
    by_cases hl1 : l = 1
    · subst hl1
      have hcard1 : (ApAllModuli.primSet 1).card = 1 := by
        have h1 : ((ApAllModuli.primSet 1).card : ℝ) = 1 := by
          rw [ApAllModuli.primSet_card_eq_primCount le_rfl]; unfold ApAllModuli.primCount; norm_num
        exact_mod_cast h1
      obtain ⟨χ0, hχ0⟩ := Finset.card_eq_one.mp hcard1
      have hχ1 : χ0 = 1 := by ext a; rw [Subsingleton.elim a 1]; simp
      have hD_z : D0_zeta ≤ Real.log B := by simpa using ((le_max_right _ _).trans (le_max_right _ _)).trans hD0_le
      have hη_z : 1 / Real.log B ≤ η := by simpa using hη_lo
      have hz := hZeta B η hB10 hD_z hη_z hη_hi
      rw [hrew, hχ0, hχ1, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, mul_one, show B + B = 2 * B by ring]
      exact (mul_le_mul_of_nonneg_left (hz.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))) hB0.le).trans_eq (by ring)
    · have hl_pos : 0 < l := Nat.pos_of_ne_zero (NeZero.ne l)
      have hl3 : 3 ≤ l := by omega
      have hH := hHyb l B B η hl3 hB10 (by linarith) le_rfl hcard_pos
        (((le_max_left _ _).trans (le_max_right _ _)).trans hD0_le) (by linarith) hη_lo hη_hi
      have hbd : (1 / (B * ((ApAllModuli.primSet l).card : ℝ))) *
          ∑ χ ∈ ApAllModuli.primSet l, ∫ t in Icc B (B + B), ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖ ≤
          C_hyb * η ^ (-(1 / 4 : ℝ)) := by
        dsimp only [ApAllModuli.primSet, SingleModulusHybrid.primSet]
        cases flag
        · simpa only [ApAllModuli.Fg, Bool.false_eq_true, ↓reduceIte, SingleModulusHybrid.lineS,
            Real.rpow_one, one_mul, show -((1 : ℝ) ^ 2 / 4) = -(1 / 4 : ℝ) by norm_num] using hH.1
        · simpa only [ApAllModuli.Fg, ↓reduceIte, SingleModulusHybrid.lineS,
            Real.rpow_one, one_mul, show -((1 : ℝ) ^ 2 / 4) = -(1 / 4 : ℝ) by norm_num] using hH.2
      rw [hrew]
      exact (mul_le_mul_of_nonneg_left (hbd.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))) hB0.le).trans_eq (by ring)
  · intro l _ η hl3 hcard_pos hD0_le hη_lo hη_hi
    have hη0 : 0 < η := lt_of_lt_of_le (div_pos zero_lt_one (lt_of_lt_of_le (Real.exp_pos 100) ((hD0_low.trans (le_max_left ..)).trans hD0_le))) hη_lo
    have hcard_r : (0 : ℝ) < ((ApAllModuli.primSet l).card : ℝ) := by exact_mod_cast hcard_pos
    have hL := hLow l η hl3 hcard_pos ((le_max_left ..).trans hD0_le) hη_lo hη_hi
    have hrew : ∫ t in Icc (-10 : ℝ) 10, ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
          ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) =
        20 * ((1 / (20 * ((ApAllModuli.primSet l).card : ℝ))) *
          ∑ χ ∈ ApAllModuli.primSet l, ∫ t in Icc (-10 : ℝ) 10, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) := by
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_finsetSum _ (fun χ _ => (CoarseBounds.continuous_norm_Fg_lineS hGRH flag χ hη0 hη_hi).integrableOn_Icc)]
      field_simp [hcard_r.ne']
    rw [hrew]
    exact (mul_le_mul_of_nonneg_left (hL.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))) (by norm_num)).trans_eq (by ring)

end MertensRH
