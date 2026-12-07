import Conjectures.NegMoments.SingleModulusHybridMoment
import Conjectures.NegMoments.FejerFourierHybridIdentity
import Conjectures.NegMoments.ApAllModuliGrhClosure
import MertensRH.GRHBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Author: Anon.
Unified mean-square, Markov, compact layer-cake, and Dirichlet-polynomial support
infrastructure for supercritical single-modulus hybrid negative moments (`r = 1 > θ`),
valid uniformly for conductor `q = 1` (`ζ`) and `q ≥ 3` (primitive Dirichlet `L`-functions).
-/
namespace MertensRH
open MeasureTheory Complex Real Set Filter Finset SingleModulusHybrid
open scoped Topology

/-- Unified mean-square input for Dirichlet polynomials on `[T, T + b]` at conductor `q`. -/
structure SupercriticalMeanSquare (q : ℕ) (T b : ℝ) : Prop where
  dirEval_l2 : ∀ {N : ℝ}, 1 ≤ N →
    Real.log N ≤ Real.log ((q : ℝ) * b) -
      (8 / 10 : ℝ) * Real.log ((q : ℝ) * b) / Real.log (Real.log ((q : ℝ) * b)) →
    ∀ F : ℕ →₀ ℂ, DirSuppBound F N →
      hybridAvg q T b (fun χ t => ‖dirEval q χ t F‖ ^ 2) ≤
        32 * Real.pi * ∑ n ∈ F.support, ‖F n‖ ^ 2

private lemma primSet_one_eq_sc : primSet 1 = {(1 : DirichletCharacter ℂ 1)} := by
  have hcard_r : ((primSet 1).card : ℝ) = 1 := by
    have heq : primSet 1 = ApAllModuli.primSet 1 := rfl
    rw [heq, ApAllModuli.primSet_card_eq_primCount le_rfl]
    unfold ApAllModuli.primCount; norm_num
  have hcard : (primSet 1).card = 1 := by exact_mod_cast hcard_r
  obtain ⟨χ, hχ⟩ := Finset.card_eq_one.mp hcard
  have hχ1 : χ = 1 := by ext x; rw [Subsingleton.elim x 1]; simp
  rw [hχ, hχ1]

/-- Cardinality of `primSet 1` is `1`. -/
theorem primSet_one_card_sc : (primSet 1).card = 1 := by
  rw [primSet_one_eq_sc, Finset.card_singleton]

private lemma window_ge_quarter_sc {u : ℝ} (hu : |u| ≤ 1) :
    (1 / 4 : ℝ) ≤ if u = 0 then 1 else (Real.sin (u / 4) / (u / 4)) ^ 2 := by
  by_cases h0 : u = 0
  · simp only [h0, ite_true]; norm_num
  · simp only [h0, ite_false]
    have hne : u / 4 ≠ 0 := div_ne_zero h0 (by norm_num)
    rw [← Real.sinc_of_ne_zero hne]
    have hb : |u / 4| < Real.pi / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [Real.pi_gt_three]
    have hc := Real.cos_le_sinc hb
    have hh := Real.one_sub_sq_div_two_le_cos (x := u / 4)
    have hsq : u ^ 2 ≤ 1 := by
      nlinarith [sq_abs u, abs_nonneg u,
        mul_nonneg (sub_nonneg.mpr hu) (by positivity : 0 ≤ 1 + |u|)]
    nlinarith [sq_nonneg (Real.sinc (u / 4) - 1 / 2)]

/-- Mean-square discharge for primitive Dirichlet families `q ≥ 3`. -/
theorem supercriticalMeanSquare_dirichlet {q : ℕ} {T b : ℝ}
    (hq : 3 ≤ q) (hb : 1 ≤ b) (hprim : 0 < (primSet q).card)
    (hDb : Real.exp 100 ≤ Real.log ((q : ℝ) * b)) :
    SupercriticalMeanSquare q T b :=
  ⟨fun hN1 hNlen F hF => hybridAvg_dirEval_le hq hb hprim hDb hN1 hNlen F hF⟩

/-- Mean-square discharge for conductor `q = 1` on any interval `[T, T + b]` with `1 ≤ b`
and `exp 100 ≤ log b`. -/
theorem supercriticalMeanSquare_zeta {T b : ℝ} (hb : 1 ≤ b)
    (hDb : Real.exp 100 ≤ Real.log ((1 : ℕ) * b)) :
    SupercriticalMeanSquare 1 T b := by
  classical
  refine ⟨fun {N} hN1 hNlen F hF => ?_⟩
  have hb0 : 0 < b := by linarith
  have hNb : N ≤ b := by
    have hlogb : Real.exp 100 ≤ Real.log b := by simpa using hDb
    have hlogb_gt1 : 1 < Real.log b :=
      lt_of_lt_of_le (by linarith [Real.add_one_le_exp (100 : ℝ)]) hlogb
    have hloglog_pos : 0 < Real.log (Real.log b) := Real.log_pos hlogb_gt1
    have hsub_pos : 0 ≤ (8 / 10 : ℝ) * Real.log b / Real.log (Real.log b) := by positivity
    have hlog_le : Real.log N ≤ Real.log b := by
      have h1 : Real.log ((1 : ℕ) * b) = Real.log b := by simp
      rw [h1] at hNlen; linarith
    have hexp := Real.exp_le_exp.mpr hlog_le
    rwa [Real.exp_log (by linarith), Real.exp_log hb0] at hexp
  let S := F.support
  have hS_prop : ∀ n ∈ S, 1 ≤ n ∧ Nat.Coprime n 1 := fun n hn =>
    ⟨(hF n hn).1, Nat.coprime_one_right n⟩
  let tc : ℝ := T + b / 2
  have hfejer := Conjectures.NegMoments.FejerFourierHybridIdentity 1 b tc S F le_rfl hb hS_prop
  dsimp only at hfejer
  let W (u : ℝ) : ℝ := if u = 0 then 1 else (Real.sin (u / 4) / (u / 4)) ^ 2
  let G (m n : ℕ) : ℝ := ∑ d ∈ (1 : ℕ).divisors,
    if d ∣ Nat.dist m n then (ArithmeticFunction.moebius (1 / d) : ℝ) * (Nat.totient d : ℝ) else 0
  let M (m n : ℕ) : ℝ := max 0 (1 - 2 * b * |Real.log ((n : ℝ) / (m : ℝ))|)
  let c (n : ℕ) : ℂ := F n * dirWave n tc
  have hfejer_eq : (1 / (4 * Real.pi * b)) *
      (∑ χ ∈ primSet 1, ∫ t : ℝ, W ((t - tc) / b) * ‖dirEval 1 χ t F‖ ^ 2) =
      ∑ m ∈ S, ∑ n ∈ S, (G m n * M m n) * (c m * star (c n)).re := by
    have hsum_prim : (∑ χ ∈ primSet 1, ∫ t : ℝ, W ((t - tc) / b) * ‖dirEval 1 χ t F‖ ^ 2) =
        letI := Classical.propDecidable
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ 1)).filter (·.IsPrimitive),
          ∫ t : ℝ, (if (t - tc) / b = 0 then 1 else (Real.sin ((t - tc) / b / 4) / ((t - tc) / b / 4)) ^ 2) *
            ‖∑ n ∈ S, F n * χ (n : ZMod 1) * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ^ 2 := by
      refine Finset.sum_congr (by ext χ; simp [primSet]) fun χ _ => ?_
      refine integral_congr_ae (Filter.Eventually.of_forall fun _ => rfl)
    rw [hsum_prim]
    refine hfejer.trans ?_
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    dsimp only [G, M, c, dirWave]; congr 2
    refine Finset.sum_congr rfl fun d _ => by split_ifs <;> rfl
  have hW_nn (u : ℝ) : 0 ≤ W u := by dsimp [W]; split_ifs <;> positivity
  have hW_int (χ : DirichletCharacter ℂ 1) :
      Integrable (fun t : ℝ => W ((t - tc) / b) * ‖dirEval 1 χ t F‖ ^ 2) := by
    have hcont : Continuous (fun t : ℝ => ‖dirEval 1 χ t F‖ ^ 2) :=
      (continuous_dirEval χ (fun n hn => (hF n hn).1)).norm.pow 2
    have hW_eq (t : ℝ) : W ((t - tc) / b) = Real.sinc (((t - tc) / b) / 4) ^ 2 := by
      dsimp [W]
      by_cases h0 : (t - tc) / b = 0
      · simp [h0]
      · simp only [h0, ite_false]; rw [Real.sinc_of_ne_zero (div_ne_zero h0 (by norm_num))]
    simp_rw [hW_eq]
    have hsinc_int : Integrable (fun x : ℝ => Real.sinc x ^ 2) := by
      apply (integrable_inv_one_add_sq.const_mul 2).mono' (by fun_prop)
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← div_eq_mul_inv,
        le_div_iff₀ (by positivity)]
      have h1 : Real.sinc x ^ 2 ≤ 1 := by
        nlinarith [Real.abs_sinc_le_one x, sq_abs (Real.sinc x), abs_nonneg (Real.sinc x)]
      have h2 : (Real.sinc x * x) ^ 2 ≤ 1 := by
        by_cases hx : x = 0
        · simp [hx]
        · rw [Real.sinc_of_ne_zero hx, div_mul_cancel₀ _ hx]
          nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.cos x)]
      nlinarith
    have hw1 : Integrable (fun t : ℝ => Real.sinc (((t - tc) / b) / 4) ^ 2) := by
      have hscale : Integrable (fun t : ℝ => Real.sinc ((1 / (4 * b)) * t) ^ 2) :=
        hsinc_int.comp_mul_left' (by positivity : (1 / (4 * b) : ℝ) ≠ 0)
      refine (hscale.comp_sub_right tc).congr (Filter.Eventually.of_forall fun t => ?_)
      have harg : 1 / (4 * b) * (t - tc) = (t - tc) / b / 4 := by ring
      dsimp only [Function.comp_apply]
      rw [harg]
    refine hw1.mul_bdd (c := (∑ n ∈ S, ‖F n‖) ^ 2) hcont.aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    refine (norm_sum_le S _).trans (Finset.sum_le_sum fun n hn => ?_)
    rw [norm_mul, norm_mul, norm_dirWave (hS_prop n hn).1, mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
  have hhard : (1 / 4 : ℝ) * (∑ χ ∈ primSet 1, ∫ t in Icc T (T + b), ‖dirEval 1 χ t F‖ ^ 2) ≤
      ∑ χ ∈ primSet 1, ∫ t : ℝ, W ((t - tc) / b) * ‖dirEval 1 χ t F‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun χ _ => ?_
    rw [← integral_const_mul]
    have hcont : Continuous (fun t : ℝ => ‖dirEval 1 χ t F‖ ^ 2) :=
      (continuous_dirEval χ (fun n hn => (hF n hn).1)).norm.pow 2
    refine le_trans ?_ (setIntegral_le_integral (s := Icc T (T + b)) (hW_int χ)
      (Filter.Eventually.of_forall fun t => mul_nonneg (hW_nn _) (sq_nonneg _)))
    refine setIntegral_mono_on ((continuous_const.mul hcont).integrableOn_Icc)
      (hW_int χ).integrableOn measurableSet_Icc fun t ht => ?_
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply window_ge_quarter_sc
    rw [abs_le]; dsimp [tc]
    exact ⟨(le_div_iff₀ hb0).mpr (by linarith [ht.1]), (div_le_iff₀ hb0).mpr (by linarith [ht.2])⟩
  have hG1 (m n : ℕ) : G m n = 1 := by dsimp [G]; simp
  have hM_off {m n : ℕ} (hm : m ∈ S) (hn : n ∈ S) (hne : m ≠ n) : M m n = 0 := by
    dsimp [M]; apply max_eq_left
    have hmb : (m : ℝ) ≤ b := (hF m hm).2.trans hNb
    have hnb : (n : ℝ) ≤ b := (hF n hn).2.trans hNb
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by have := (hF m hm).1; omega)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := (hF n hn).1; omega)
    have hlog_ge : 1 / b ≤ |Real.log ((n : ℝ) / (m : ℝ))| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdiff : (1 : ℝ) ≤ (n : ℝ) - (m : ℝ) := by
          have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show m + 1 ≤ n from hlt)
          linarith
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hn0 hm0); rw [inv_div] at h1
        have h2 : 1 / b ≤ 1 - (m : ℝ) / (n : ℝ) := by
          rw [show 1 - (m : ℝ) / (n : ℝ) = ((n : ℝ) - (m : ℝ)) / (n : ℝ) by field_simp [hn0.ne']]
          exact (one_div_le_one_div_of_le hn0 hnb).trans (div_le_div_of_nonneg_right hdiff hn0.le)
        exact (h2.trans h1).trans (le_abs_self _)
      · have hdiff : (1 : ℝ) ≤ (m : ℝ) - (n : ℝ) := by
          have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show n + 1 ≤ m from hgt)
          linarith
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hm0 hn0); rw [inv_div] at h1
        have h2 : 1 / b ≤ 1 - (n : ℝ) / (m : ℝ) := by
          rw [show 1 - (n : ℝ) / (m : ℝ) = ((m : ℝ) - (n : ℝ)) / (m : ℝ) by field_simp [hm0.ne']]
          exact (one_div_le_one_div_of_le hm0 hmb).trans (div_le_div_of_nonneg_right hdiff hm0.le)
        have hsym : |Real.log ((n : ℝ) / (m : ℝ))| = |Real.log ((m : ℝ) / (n : ℝ))| := by
          rw [show (n : ℝ) / (m : ℝ) = ((m : ℝ) / (n : ℝ))⁻¹ by rw [inv_div], Real.log_inv, abs_neg]
        rw [hsym]; exact (h2.trans h1).trans (le_abs_self _)
    have hmul := mul_le_mul_of_nonneg_left hlog_ge (show (0 : ℝ) ≤ 2 * b by positivity)
    have heq : 2 * b * (1 / b) = 2 := by field_simp [hb0.ne']
    linarith
  have hrhs : ∑ m ∈ S, ∑ n ∈ S, (G m n * M m n) * (c m * star (c n)).re = ∑ m ∈ S, ‖F m‖ ^ 2 := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.sum_eq_single m]
    · have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by have := (hF m hm).1; omega)
      have hMmm : M m m = 1 := by simp [M, div_self hm0]
      have hcm : (c m * star (c m)).re = ‖F m‖ ^ 2 := by
        change (c m * (starRingEnd ℂ) (c m)).re = _
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        dsimp [c]; rw [norm_mul, norm_dirWave (hF m hm).1, mul_one]
      rw [hG1, hMmm, mul_one, one_mul, hcm]
    · intro n hn hne; rw [hM_off hm hn hne.symm, mul_zero, zero_mul]
    · intro hnot; exact absurd hm hnot
  have h1 : (1 / (4 * Real.pi * b)) *
      ((1 / 4 : ℝ) * (∑ χ ∈ primSet 1, ∫ t in Icc T (T + b), ‖dirEval 1 χ t F‖ ^ 2)) ≤
      ∑ m ∈ S, ‖F m‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hhard (by positivity)).trans (hfejer_eq.trans hrhs).le
  have havg_eq : hybridAvg 1 T b (fun χ t => ‖dirEval 1 χ t F‖ ^ 2) =
      (1 / b) * (∑ χ ∈ primSet 1, ∫ t in Icc T (T + b), ‖dirEval 1 χ t F‖ ^ 2) := by
    unfold hybridAvg; rw [primSet_one_card_sc, Nat.cast_one, mul_one]
  rw [havg_eq]
  have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 16 * Real.pi by positivity)
  have heq_lhs : 16 * Real.pi * ((1 / (4 * Real.pi * b)) *
      ((1 / 4 : ℝ) * (∑ χ ∈ primSet 1, ∫ t in Icc T (T + b), ‖dirEval 1 χ t F‖ ^ 2))) =
      (1 / b) * (∑ χ ∈ primSet 1, ∫ t in Icc T (T + b), ‖dirEval 1 χ t F‖ ^ 2) := by
    field_simp [Real.pi_ne_zero, hb0.ne']; ring
  rw [heq_lhs] at h2
  have hsum_nn : 0 ≤ ∑ m ∈ S, ‖F m‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact h2.trans (by nlinarith [Real.pi_pos, hsum_nn])

/-- Integrability of an indicator-gated continuous function on `[T, T + b]`. -/
theorem integrableOn_ite_continuous_sc {T b : ℝ} {P : ℝ → Prop} [DecidablePred P]
    {f : ℝ → ℝ} (hf : Continuous f) (hP : MeasurableSet {t : ℝ | P t}) :
    IntegrableOn (fun t => if P t then f t else 0) (Icc T (T + b)) := by
  have heq : (fun t => if P t then f t else 0) = Set.indicator {t : ℝ | P t} f := by
    ext t; simp [Set.indicator]
  rw [heq]
  exact (hf.continuousOn.integrableOn_compact isCompact_Icc).indicator hP

/-- Unified Markov bound from `SupercriticalMeanSquare`. -/
theorem hybridAvg_markov_gen {q : ℕ} {T b N τ : ℝ}
    (hms : SupercriticalMeanSquare q T b) (hb0 : 0 < b)
    (hN1 : 1 ≤ N)
    (hNlen : Real.log N ≤ Real.log ((q : ℝ) * b) -
      (8 / 10 : ℝ) * Real.log ((q : ℝ) * b) / Real.log (Real.log ((q : ℝ) * b)))
    (hτ : 0 < τ) (P X : ℕ →₀ ℂ) (m : ℕ)
    (hP1 : ∀ n ∈ P.support, 1 ≤ n) (hX1 : ∀ n ∈ X.support, 1 ≤ n)
    (hF : DirSuppBound (dirMul P (dirPow X m)) N) :
    letI := Classical.propDecidable
    hybridAvg q T b (fun χ t => if τ < ‖dirEval q χ t X‖ then ‖dirEval q χ t P‖ ^ 2 else 0) ≤
      (1 / τ ^ 2) ^ m * (32 * Real.pi * ∑ n ∈ (dirMul P (dirPow X m)).support,
        ‖dirMul P (dirPow X m) n‖ ^ 2) := by
  classical
  have hXm1 : ∀ n ∈ (dirPow X m).support, 1 ≤ n := by
    have hpow_ge : ∀ k n, n ∈ (dirPow X k).support → 1 ≤ n := by
      intro k; induction k with
      | zero =>
        intro n hn
        have : n = 1 := by
          by_contra hne; exact (Finsupp.mem_support_iff.mp hn) (Finsupp.single_eq_of_ne hne)
        omega
      | succ k ih =>
        intro n hn
        have hsub : (dirMul (dirPow X k) X).support ⊆
            (dirPow X k).support.biUnion fun a => X.support.biUnion fun c => {a * c} := by
          unfold dirMul
          exact Finsupp.support_sum.trans (Finset.biUnion_mono fun a _ =>
            Finsupp.support_sum.trans (Finset.biUnion_mono fun c _ => Finsupp.support_single_subset))
        obtain ⟨a, ha, hr1⟩ := Finset.mem_biUnion.mp (hsub hn)
        obtain ⟨c, hc, hrc⟩ := Finset.mem_biUnion.mp hr1
        have hmul : n = a * c := Finset.mem_singleton.mp hrc
        have ha1 := ih a ha
        have hc1 := hX1 c hc
        rw [hmul]; exact Nat.mul_pos ha1 hc1
    exact hpow_ge m
  have hF1 : ∀ n ∈ (dirMul P (dirPow X m)).support, 1 ≤ n := fun n hn => (hF n hn).1
  have hpt : hybridAvg q T b (fun χ t => if τ < ‖dirEval q χ t X‖ then ‖dirEval q χ t P‖ ^ 2 else 0) ≤
      (1 / τ ^ 2) ^ m * hybridAvg q T b (fun χ t => ‖dirEval q χ t (dirMul P (dirPow X m))‖ ^ 2) := by
    rw [← hybridAvg_const_mul]
    refine hybridAvg_mono hb0 ?_ ?_ ?_
    · intro χ _
      exact integrableOn_ite_continuous_sc ((continuous_dirEval χ hP1).norm.pow 2)
        (isOpen_lt continuous_const (continuous_dirEval χ hX1).norm).measurableSet
    · intro χ _
      exact (continuous_const.mul ((continuous_dirEval χ hF1).norm.pow 2)).continuousOn.integrableOn_compact isCompact_Icc
    · intro χ _ t _
      by_cases hgt : τ < ‖dirEval q χ t X‖
      · simp only [hgt, ↓reduceIte]
        rw [dirEval_mul χ t hP1 hXm1, dirEval_pow χ t hX1 m, norm_mul, norm_pow, mul_pow]
        have hτm : (1 : ℝ) ≤ (1 / τ ^ 2) ^ m * (‖dirEval q χ t X‖ ^ m) ^ 2 := by
          have h1 : 1 ≤ (1 / τ ^ 2) * ‖dirEval q χ t X‖ ^ 2 := by
            rw [one_div, inv_mul_eq_div, one_le_div (sq_pos_of_pos hτ)]
            exact pow_le_pow_left₀ hτ.le hgt.le 2
          calc (1 : ℝ) = 1 ^ m := (one_pow m).symm
            _ ≤ ((1 / τ ^ 2) * ‖dirEval q χ t X‖ ^ 2) ^ m := pow_le_pow_left₀ zero_le_one h1 m
            _ = (1 / τ ^ 2) ^ m * (‖dirEval q χ t X‖ ^ m) ^ 2 := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 m]
        calc ‖dirEval q χ t P‖ ^ 2 = 1 * ‖dirEval q χ t P‖ ^ 2 := (one_mul _).symm
          _ ≤ ((1 / τ ^ 2) ^ m * (‖dirEval q χ t X‖ ^ m) ^ 2) * ‖dirEval q χ t P‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hτm (sq_nonneg _)
          _ = (1 / τ ^ 2) ^ m * (‖dirEval q χ t P‖ ^ 2 * (‖dirEval q χ t X‖ ^ m) ^ 2) := by ring
      · simp only [hgt, ↓reduceIte]; positivity
  exact hpt.trans (mul_le_mul_of_nonneg_left (hms.dirEval_l2 hN1 hNlen _ hF) (by positivity))

/-- Support bound for `UOv`. -/
theorem dirSuppBound_UOv_sc (D η h : ℝ) (i : ℕ) : DirSuppBound (UOv D η h i) (zLayer D i) := by
  refine dirSuppBound_finset_sum (PLayer D i) _ fun p hp n hn => ?_
  have heq : p = n := by
    by_contra hne; exact (Finsupp.mem_support_iff.mp hn) (Finsupp.single_eq_of_ne (fun h => hne h.symm))
  subst heq
  obtain ⟨hIcc, hpr⟩ := Finset.mem_filter.mp hp
  exact ⟨hpr.one_le, (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hIcc).2⟩

/-- Support bound for `ULong0`. -/
theorem dirSuppBound_ULong0_sc (D η w h : ℝ) (i : ℕ) :
    DirSuppBound (ULong0 D η w h i) (Real.exp w) := by
  refine dirSuppBound_finset_sum (PLong0 D w i) _ fun p hp n hn => ?_
  have heq : p = n := by
    by_contra hne; exact (Finsupp.mem_support_iff.mp hn) (Finsupp.single_eq_of_ne (fun h => hne h.symm))
  subst heq
  obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
  exact ⟨hpr.one_le, (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp hIoc).2⟩

/-- Support bound for `ULongJ`. -/
theorem dirSuppBound_ULongJ_sc (η w h : ℝ) (j : ℕ) :
    DirSuppBound (ULongJ η w h j) (Real.exp (((j + 1 : ℕ) : ℝ) * w)) := by
  refine dirSuppBound_finset_sum (PLongJ w j) _ fun p hp n hn => ?_
  have heq : p = n := by
    by_contra hne; exact (Finsupp.mem_support_iff.mp hn) (Finsupp.single_eq_of_ne (fun h => hne h.symm))
  subst heq
  obtain ⟨hpr, _, hle⟩ := mem_primeBlock.mp hp
  refine ⟨hpr.one_le, ?_⟩
  have := Real.exp_le_exp.mpr hle
  rwa [Real.exp_log (by exact_mod_cast hpr.pos)] at this

/-- Linear prime sums are smooth on their prime set. -/
theorem dirSmooth_linear_sum_sc {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (d : ℕ → ℂ) :
    DirSmooth (∑ p ∈ Q, Finsupp.single p (d p)) Q := by
  refine dirSmooth_finset_sum Q _ fun p hp n hn => ?_
  have heq : p = n := by
    by_contra hne; exact (Finsupp.mem_support_iff.mp hn) (Finsupp.single_eq_of_ne (fun h => hne h.symm))
  subst heq
  refine ⟨(hQ p hp).one_le, fun q hq => ?_⟩
  have hqp : q = p :=
    (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq) (hQ p hp)).mp
      (Nat.dvd_of_mem_primeFactors hq)
  rwa [hqp]

/-- Support bound for `BPolyLin`. -/
theorem BPolyLin_suppBound_sc {D η : ℝ} (hD : 10 ≤ D) (j : ℕ) :
    DirSuppBound (BPolyLin D η j) (zLayer D j) := by
  refine dirSuppBound_finset_sum (QLayer D j) _ fun p hp n hn => ?_
  have heq : p = n := by
    by_contra hne; exact (Finsupp.mem_support_iff.mp hn) (Finsupp.single_eq_of_ne (fun h => hne h.symm))
  subst heq
  obtain ⟨hIcc, hpr⟩ := Finset.mem_filter.mp (QLayer_subset_PLayer hD le_rfl hp)
  exact ⟨hpr.one_le, (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hIcc).2⟩

/-- Disjointness of `PLayer D (i - 1)` and `QLayer D i`. -/
theorem PLayer_pred_disjoint_QLayer_sc {D : ℝ} {i : ℕ} (hi : 1 ≤ i) :
    Disjoint (PLayer D (i - 1)) (QLayer D i) := by
  rw [Finset.disjoint_left]; intro p hp1 hp2
  have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
  unfold QLayer at hp2; simp only [show i ≠ 0 by omega, ↓reduceIte] at hp2
  have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
  omega

/-- Disjointness of `PLayer D i` and `PLong0 D w i`. -/
theorem PLong0_disjoint_PLayer_sc (D w : ℝ) (i : ℕ) : Disjoint (PLayer D i) (PLong0 D w i) := by
  rw [Finset.disjoint_left]; intro p hp1 hp2
  have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
  have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
  omega

/-- Disjointness of `PLayer D i` and `PLongJ w j` for `j ≥ 1`. -/
theorem PLongJ_disjoint_PLayer_sc {D w : ℝ} {i j : ℕ}
    (hz_w : D / (LLayer D i) ^ 4 < w) (hj : 1 ≤ j) : Disjoint (PLayer D i) (PLongJ w j) := by
  rw [Finset.disjoint_left]; intro p hp1 hp2
  obtain ⟨hpr, hgt, _⟩ := mem_primeBlock.mp hp2
  have hp_le : (p : ℝ) ≤ zLayer D i :=
    (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
  have hlp : Real.log (p : ℝ) ≤ D / (LLayer D i) ^ 4 := by
    rw [zLayer] at hp_le
    have := Real.log_le_log (by exact_mod_cast hpr.pos) hp_le
    rwa [Real.log_exp] at this
  have hw0 : 0 < w := lt_of_le_of_lt
    (le_trans (Real.log_nonneg (by exact_mod_cast hpr.one_le : (1 : ℝ) ≤ p)) hlp) hz_w
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  nlinarith

/-- Equivalence between `gwWeight` and the Beurling--Selberg kernel weight. -/
theorem gwWeight_eq_bs_sc (η h y : ℝ) (hy : 0 < y) (hyh : y ≤ h) :
    gwWeight η h y = y * (if |y| ≤ h then 2 * Real.pi *
      ∫ u in Icc η 2, Real.sinh ((h - |y|) * u) / (Real.cosh (h * u) - 1) else 0) / (2 * Real.pi) := by
  unfold gwWeight
  rw [abs_of_pos hy]; simp only [hyh, ↓reduceIte]
  field_simp [Real.pi_ne_zero]

/-- Mean-square discharge for `q = 1` or `3 ≤ q`. -/
theorem supercriticalMeanSquare_unified {q : ℕ} {T b : ℝ}
    (hq : q = 1 ∨ 3 ≤ q) (hb : 1 ≤ b) (hprim : 0 < (primSet q).card)
    (hDb : Real.exp 100 ≤ Real.log ((q : ℝ) * b)) :
    SupercriticalMeanSquare q T b := by
  rcases hq with rfl | hq3
  · exact supercriticalMeanSquare_zeta hb hDb
  · exact supercriticalMeanSquare_dirichlet hq3 hb hprim hDb

end MertensRH
