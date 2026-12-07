import Conjectures.NegMoments.ZetaGuinandWeilInequality
import Conjectures.NegMoments.BeurlingSelbergMajorant
import MertensRH.SupercriticalHybridBase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Author: Anon.
Conductor-one (`q = 1`) Guinand--Weil upper bound and pointwise `YVal` cap on arbitrary
short windows `[T, T + b]` with `10 ≤ T` and `1 ≤ b ≤ T`.
-/
namespace MertensRH
open MeasureTheory Complex Real Set Filter Finset SingleModulusHybrid
open scoped Topology

/-- Uniform conductor-one Guinand--Weil inequality on `[T, T + b]` for any `0 < b ≤ T`
and `0 < h ≤ 4 * log T`. -/
theorem zeta_gw_uniform_any_b
    (hGRH : DirichletGRH) :
    ∃ CGW : ℝ, 0 < CGW ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T b η h t : ℝ),
        q = 1 → 10 ≤ T → 0 < b → b ≤ T → 0 < η → η ≤ 1 →
        0 < h → h ≤ 4 * Real.log ((q : ℝ) * T) → t ∈ Icc T (T + b) →
        let H1 : ℝ := -Real.log (1 - Real.exp (-(η * h)));
        let Dt : ℝ := Real.log ((q : ℝ) * (2 + |t|));
        (-Real.log ‖DirichletCharacter.LFunction χ (lineS η t)‖) ≤
          Dt * H1 / h - (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊, gwTerm χ η h t n).re +
          CGW * (1 + H1 / h + (1 + H1) / h ^ 2) := by
  have hRH := ApAllModuli.GRH_implies_RH hGRH
  obtain ⟨C0, hC0, hGW0⟩ := Conjectures.NegMoments.ZetaGuinandWeilInequality hRH
  refine ⟨3 * C0, by positivity, ?_⟩
  intro q _ χ T b η h t hq hT _hb0 _hbT hη0 hη1 hh0 hh4 ht
  subst hq
  have hχ1 : χ = 1 := by ext x; rw [Subsingleton.elim x 1]; simp
  subst hχ1
  have ht_ge : T ≤ t := ht.1
  have ht_pos : 0 < t := by linarith
  have ht10 : 10 ≤ |t| := by rw [abs_of_pos ht_pos]; linarith
  have hinst := hGW0 η h t hη0 hη1 hh0 ht10
  dsimp only at hinst ⊢
  set H1 : ℝ := -Real.log (1 - Real.exp (-(η * h)))
  have hH1_nn : 0 ≤ H1 := (HLoss_pos (mul_pos hη0 hh0)).le
  have hT_le_abs : T ≤ |t| := by rw [abs_of_pos ht_pos]; exact ht_ge
  have hsq_le : T ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ (by linarith) hT_le_abs 2
  have hexp_le : Real.exp (h / 2) ≤ |t| ^ 2 := by
    have hlog_eq : Real.log (((1 : ℕ) : ℝ) * T) = Real.log T := by simp
    rw [hlog_eq] at hh4
    have h1 : h / 2 ≤ 2 * Real.log T := by linarith
    have h2 : Real.exp (2 * Real.log T) = T ^ 2 := by
      rw [show 2 * Real.log T = ((2 : ℕ) : ℝ) * Real.log T by norm_num,
        Real.exp_nat_mul, Real.exp_log (by linarith)]
    exact ((Real.exp_le_exp.mpr h1).trans_eq h2).trans hsq_le
  have hPt_le : |t| ^ (-2 : ℤ) * (1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2) ≤
      1 + 2 * (1 + H1) / h ^ 2 := by
    have habs_sq_pos : 0 < |t| ^ 2 := by positivity
    have habs_sq_ge : 1 ≤ |t| ^ 2 := by nlinarith [ht10]
    rw [zpow_neg, zpow_two, ← sq]
    have h1 : (|t| ^ 2)⁻¹ * 1 ≤ 1 := by
      rw [mul_one]; exact inv_le_one_of_one_le₀ habs_sq_ge
    have h2 : (|t| ^ 2)⁻¹ * ((1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2) ≤ 2 * (1 + H1) / h ^ 2 := by
      have hnum : 1 + Real.exp (h / 2) ≤ 2 * |t| ^ 2 := by linarith [hexp_le, habs_sq_ge]
      have h3 : (|t| ^ 2)⁻¹ * (1 + Real.exp (h / 2)) ≤ 2 := by
        rw [inv_mul_le_iff₀ habs_sq_pos]; linarith
      have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ (1 + H1) / h ^ 2 by positivity)
      exact (le_of_eq (by ring)).trans (h4.trans_eq (by ring))
    linarith [show (|t| ^ 2)⁻¹ * (1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2) =
      (|t| ^ 2)⁻¹ * 1 + (|t| ^ 2)⁻¹ * ((1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2) by ring]
  have hL_eq : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (lineS η t) =
      riemannZeta (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    rw [DirichletCharacter.LFunction_modOne_eq]; rfl
  have hDt_eq : Real.log (((1 : ℕ) : ℝ) * (2 + |t|)) = Real.log (2 + |t|) := by simp
  have hsum_eq : (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊, gwTerm (1 : DirichletCharacter ℂ 1) η h t n).re =
      (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
        (((if |Real.log (n : ℝ)| ≤ h then Real.log (n : ℝ) *
            ∫ u in Icc η 2, Real.sinh ((h - |Real.log (n : ℝ)|) * u) / (Real.cosh (h * u) - 1) else 0) *
          ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
        ((n : ℂ) ^ (-(t : ℂ) * Complex.I))).re := by
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    have h1 : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
      rw [Subsingleton.elim (n : ZMod 1) 1, map_one]
    unfold gwTerm gwWeight dirWave
    rw [h1, mul_one]
  rw [hL_eq, hDt_eq, hsum_eq]
  have herr_pos1 : 0 ≤ H1 / h := div_nonneg hH1_nn hh0.le
  have herr_pos2 : 0 ≤ (1 + H1) / h ^ 2 := by positivity
  have hbr_le : 1 + H1 / h + (1 + H1) / h ^ 2 +
      |t| ^ (-2 : ℤ) * (1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2) ≤
      3 * (1 + H1 / h + (1 + H1) / h ^ 2) := by
    have h2eq : 2 * (1 + H1) / h ^ 2 = 2 * ((1 + H1) / h ^ 2) := by ring
    linarith only [hPt_le, herr_pos1, herr_pos2, h2eq]
  have hC_mul : C0 * (1 + H1 / h + (1 + H1) / h ^ 2 +
      |t| ^ (-2 : ℤ) * (1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2)) ≤
      3 * C0 * (1 + H1 / h + (1 + H1) / h ^ 2) := by
    have := mul_le_mul_of_nonneg_left hbr_le hC0.le
    linarith only [this, show C0 * (3 * (1 + H1 / h + (1 + H1) / h ^ 2)) =
      3 * C0 * (1 + H1 / h + (1 + H1) / h ^ 2) by ring]
  linarith only [hinst, hC_mul]

/-- Bound `‖L(2 * lineS η t, χ^2)‖ ≤ 1 + 1 / (2 * η)` from `ApAllModuli.norm_LFunction_le_one_add_inv`. -/
theorem norm_LFunction_two_lineS_le_sc {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {η : ℝ} (hη : 0 < η) (t : ℝ) :
    ‖DirichletCharacter.LFunction (χ ^ 2) (2 * lineS η t)‖ ≤ 1 + 1 / (2 * η) := by
  have h2s : 2 * lineS η t = ((1 + 2 * η : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I := by
    unfold lineS; push_cast; ring
  rw [h2s]
  have h := ApAllModuli.norm_LFunction_le_one_add_inv (χ ^ 2) (σ := 1 + 2 * η) (t := 2 * t) (by linarith)
  simpa only [add_sub_cancel_left] using h

private lemma sum_inv_sqrt_Icc_le_sc (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  by_cases hN2 : N < 2
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · have hN2' : 2 ≤ N := by omega
    clear hN2
    have htele : ∑ n ∈ Finset.Icc 2 N, (2 * (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ))) =
        2 * Real.sqrt (N : ℝ) - 2 := by
      induction N, hN2' using Nat.le_induction with
      | base => simp; ring
      | succ m _hm ihm =>
        have hs : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hs, Finset.sum_insert (by simp), ihm]
        have hcast : ((m + 1 - 1 : ℕ) : ℝ) = (m : ℝ) := by simp
        rw [hcast]; ring
    calc ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / Real.sqrt (n : ℝ)
        ≤ ∑ n ∈ Finset.Icc 2 N, (2 * (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ))) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
          have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
          have hnm0 : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
          rw [div_le_iff₀ hsn]
          have hsq1 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn0.le
          have hsq2 : (Real.sqrt (n : ℝ) * Real.sqrt ((n - 1 : ℕ) : ℝ)) ^ 2 = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
            rw [mul_pow, Real.sq_sqrt hn0.le, Real.sq_sqrt hnm0]
          have hprod : 2 * (Real.sqrt (n : ℝ) * Real.sqrt ((n - 1 : ℕ) : ℝ)) ≤ 2 * (n : ℝ) - 1 := by
            have hrhs : 0 ≤ 2 * (n : ℝ) - 1 := by
              have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
              linarith
            nlinarith [sq_nonneg (2 * (Real.sqrt (n : ℝ) * Real.sqrt ((n - 1 : ℕ) : ℝ)) - (2 * (n : ℝ) - 1)),
              hsq2, hcast, Real.sqrt_nonneg (n : ℝ), Real.sqrt_nonneg ((n - 1 : ℕ) : ℝ)]
          nlinarith [hsq1, hprod]
      _ = 2 * Real.sqrt (N : ℝ) - 2 := htele
      _ ≤ 2 * Real.sqrt (N : ℝ) := by linarith

private lemma pointwise_Y_cap_threshold_sc {c C2BS CGW : ℝ} :
    ∃ Dcap : ℝ, Real.exp 100 ≤ Dcap ∧
      ∀ D : ℝ, Dcap ≤ D →
        let K : ℝ := Real.log (1 + 1 / c)
        Real.exp 100 ≤ D ∧
        (D + 2) * (K + Real.log D) / (Real.log D * D) < 3 / 2 ∧
        2 * C2BS * (1 + K + Real.log D) * Real.sqrt D / D < 1 / 10 ∧
        CGW * (1 + (K + Real.log D) / Real.log D + (1 + K + Real.log D) / (Real.log D) ^ 2) / D < 1 / 10 ∧
        (K + Real.log D) / D < 1 / 10 := by
  let K : ℝ := Real.log (1 + 1 / c)
  have hsqrt_atTop : Filter.Tendsto Real.sqrt Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨max 0 b ^ 2, fun x hx => ?_⟩
    have h1 := Real.sqrt_le_sqrt hx
    rw [Real.sqrt_sq (le_max_left 0 b)] at h1
    exact (le_max_right 0 b).trans h1
  have hlog2_atTop : Filter.Tendsto (fun D : ℝ => (Real.log D) ^ 2) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨Real.exp (max 1 b), fun x hx => ?_⟩
    have hl : max 1 b ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) hx; rwa [Real.log_exp] at this
    have h1 : (1 : ℝ) ≤ Real.log x := (le_max_left 1 b).trans hl
    have hb : b ≤ Real.log x := (le_max_right 1 b).trans hl
    nlinarith
  have ht1 : Filter.Tendsto (fun D : ℝ => (D + 2) * (K + Real.log D) / (Real.log D * D)) Filter.atTop (𝓝 1) := by
    have ha : Filter.Tendsto (fun D : ℝ => 1 + 2 / D) Filter.atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Filter.tendsto_id)
    have hb : Filter.Tendsto (fun D : ℝ => K / Real.log D + 1) Filter.atTop (𝓝 (0 + 1)) :=
      (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add tendsto_const_nhds
    have hmul := ha.mul hb
    simp only [add_zero, zero_add, mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with D hD
    have hD0 : D ≠ 0 := by linarith
    have hl0 : Real.log D ≠ 0 := (Real.log_pos hD).ne'
    field_simp [hD0, hl0]
  have ht2 : Filter.Tendsto (fun D : ℝ => 2 * C2BS * (1 + K + Real.log D) * Real.sqrt D / D) Filter.atTop (𝓝 0) := by
    have hsqrt_div : Filter.Tendsto (fun D : ℝ => Real.log D / Real.sqrt D) Filter.atTop (𝓝 0) := by
      have h1 := (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero).comp hsqrt_atTop
      have h3 : Filter.Tendsto (fun D : ℝ => 2 * ((Real.log (Real.sqrt D)) ^ 1 / (1 * Real.sqrt D + 0)))
          Filter.atTop (𝓝 (2 * 0)) := h1.const_mul 2
      simp only [mul_zero] at h3
      refine h3.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with D hD
      have hD0 : 0 < D := by linarith
      rw [pow_one, one_mul, add_zero, Real.sqrt_eq_rpow, Real.log_rpow hD0, ← Real.sqrt_eq_rpow]
      ring
    have hinv_sqrt : Filter.Tendsto (fun D : ℝ => (1 + K) / Real.sqrt D) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt_atTop
    have hsum : Filter.Tendsto (fun D : ℝ => 2 * C2BS * ((1 + K) / Real.sqrt D + Real.log D / Real.sqrt D))
        Filter.atTop (𝓝 (2 * C2BS * (0 + 0))) := (hinv_sqrt.add hsqrt_div).const_mul (2 * C2BS)
    simp only [add_zero, mul_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with D hD
    have hD0 : 0 < D := by linarith
    have hs0 : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD0).ne'
    field_simp [hs0, hD0.ne']
    rw [Real.sq_sqrt hD0.le]; ring
  have ht3 : Filter.Tendsto (fun D : ℝ => CGW * (1 + (K + Real.log D) / Real.log D +
      (1 + K + Real.log D) / (Real.log D) ^ 2) / D) Filter.atTop (𝓝 0) := by
    have ha : Filter.Tendsto (fun D : ℝ => K / Real.log D + 1) Filter.atTop (𝓝 (0 + 1)) :=
      (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add tendsto_const_nhds
    have ha' : Filter.Tendsto (fun D : ℝ => (K + Real.log D) / Real.log D) Filter.atTop (𝓝 1) := by
      simpa only [zero_add] using ha.congr' (by
        filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with D hD
        have hl0 : Real.log D ≠ 0 := (Real.log_pos hD).ne'
        field_simp [hl0])
    have hb : Filter.Tendsto (fun D : ℝ => (1 + K) / (Real.log D) ^ 2 + 1 / Real.log D) Filter.atTop (𝓝 (0 + 0)) :=
      (tendsto_const_nhds.div_atTop hlog2_atTop).add (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
    have hb' : Filter.Tendsto (fun D : ℝ => (1 + K + Real.log D) / (Real.log D) ^ 2) Filter.atTop (𝓝 0) := by
      simpa only [add_zero] using hb.congr' (by
        filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with D hD
        have hl0 : Real.log D ≠ 0 := (Real.log_pos hD).ne'
        field_simp [hl0])
    have htop : Filter.Tendsto (fun D : ℝ => 1 + (K + Real.log D) / Real.log D +
        (1 + K + Real.log D) / (Real.log D) ^ 2) Filter.atTop (𝓝 (1 + 1 + 0)) :=
      (tendsto_const_nhds.add ha').add hb'
    simpa using (htop.const_mul CGW).div_atTop Filter.tendsto_id
  have ht4 : Filter.Tendsto (fun D : ℝ => (K + Real.log D) / D) Filter.atTop (𝓝 0) := by
    have hlogD : Filter.Tendsto (fun D : ℝ => Real.log D / D) Filter.atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
    have hsum : Filter.Tendsto (fun D : ℝ => K / D + Real.log D / D) Filter.atTop (𝓝 (0 + 0)) :=
      (tendsto_const_nhds.div_atTop Filter.tendsto_id).add hlogD
    simp only [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with D _
    ring
  have hev : ∀ᶠ D : ℝ in Filter.atTop,
      Real.exp 100 ≤ D ∧
      (D + 2) * (K + Real.log D) / (Real.log D * D) < 3 / 2 ∧
      2 * C2BS * (1 + K + Real.log D) * Real.sqrt D / D < 1 / 10 ∧
      CGW * (1 + (K + Real.log D) / Real.log D + (1 + K + Real.log D) / (Real.log D) ^ 2) / D < 1 / 10 ∧
      (K + Real.log D) / D < 1 / 10 := by
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 100),
      ht1.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2)),
      ht2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10)),
      ht3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10)),
      ht4.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))] with D h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨Dcap, hDcap⟩ := Filter.eventually_atTop.mp hev
  exact ⟨max (Real.exp 100) Dcap, le_max_left _ _, fun D hD => hDcap D ((le_max_right _ _).trans hD)⟩

/-- Pointwise cap `YVal flag χ η t ≤ 2 * log (q * T)` for `q = 1` on any short window
`[T, T + b]` with `10 ≤ T` and `1 ≤ b ≤ T`. -/
theorem pointwise_Y_cap_q1 (hGRH : DirichletGRH) {c : ℝ} (hc : 0 < c) :
    ∃ Dcap : ℝ, Real.exp 100 ≤ Dcap ∧
      ∀ (q : ℕ) [NeZero q] (T b η : ℝ), q = 1 → 10 ≤ T → 1 ≤ b → b ≤ T →
        Dcap ≤ Real.log ((q : ℝ) * T) →
        c / Real.log ((q : ℝ) * T) ≤ η → η ≤ 1 / 4 →
        ∀ (flag : Bool) (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
          ∀ t ∈ Icc T (T + b), YVal flag χ η t ≤ 2 * Real.log ((q : ℝ) * T) := by
  obtain ⟨CGW, hCGW, hGW⟩ := zeta_gw_uniform_any_b hGRH
  obtain ⟨_C1BS, C2BS, _C3BS, _hC1BS, hC2BS, _hC3BS, hBS⟩ := Conjectures.NegMoments.BeurlingSelbergMajorant
  obtain ⟨Dcap, hDcap_e100, hDcap_ev⟩ := pointwise_Y_cap_threshold_sc (c := c) (C2BS := C2BS) (CGW := CGW)
  let K : ℝ := Real.log (1 + 1 / c)
  refine ⟨Dcap, hDcap_e100, ?_⟩
  intro q _ T b η hq hT _hb hbT hD hη_lo hη_hi flag χ _hprim t ht
  set D : ℝ := Real.log ((q : ℝ) * T)
  obtain ⟨hD_e100, hb1, hb2, hb3, hb4⟩ := hDcap_ev D hD
  have hD_pos : 0 < D := lt_of_lt_of_le (Real.exp_pos 100) hD_e100
  have hD1 : 1 ≤ D := le_trans (by linarith [Real.add_one_le_exp (100 : ℝ)]) hD_e100
  have hlogD_ge : 100 ≤ Real.log D := by
    calc (100 : ℝ) = Real.log (Real.exp 100) := (Real.log_exp 100).symm
      _ ≤ Real.log D := Real.log_le_log (Real.exp_pos 100) hD_e100
  have hlogD_pos : 0 < Real.log D := by linarith
  have hη_pos : 0 < η := lt_of_lt_of_le (div_pos hc hD_pos) hη_lo
  have hlogD_le_4D : Real.log D ≤ 4 * D := by linarith [Real.log_le_sub_one_of_pos hD_pos]
  have hGW_inst := hGW q χ T b η (Real.log D) t hq hT (by linarith) hbT hη_pos (by linarith) hlogD_pos hlogD_le_4D ht
  dsimp only at hGW_inst
  set H1 : ℝ := HLoss (η * Real.log D)
  have hH1_pos : 0 < H1 := HLoss_pos (mul_pos hη_pos hlogD_pos)
  have hH1_le : H1 ≤ K + Real.log D := by
    refine (HLoss_le_log_one_add_inv (mul_pos hη_pos hlogD_pos)).trans ?_
    have hinv : (η * Real.log D)⁻¹ ≤ D / c := by
      have h1 : c / D ≤ η * Real.log D := by nlinarith [hη_lo, hη_pos, hlogD_ge]
      exact (inv_anti₀ (div_pos hc hD_pos) h1).trans_eq (inv_div c D)
    have h2 : 1 + (η * Real.log D)⁻¹ ≤ (1 + 1 / c) * D := by
      have : D / c = (1 / c) * D := by ring
      nlinarith [hinv, hD1, show (0 : ℝ) < 1 / c by positivity]
    exact (Real.log_le_log (by positivity) h2).trans_eq (Real.log_mul (by positivity) hD_pos.ne')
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
  have hDt_term : Real.log ((q : ℝ) * (2 + |t|)) * H1 / Real.log D ≤ (3 / 2 : ℝ) * D := by
    have h1 : Real.log ((q : ℝ) * (2 + |t|)) * H1 / Real.log D ≤ (D + 2) * (K + Real.log D) / Real.log D :=
      div_le_div_of_nonneg_right (mul_le_mul hDt_le hH1_le hH1_pos.le (by linarith)) hlogD_pos.le
    rw [div_lt_iff₀ (mul_pos hlogD_pos hD_pos)] at hb1
    exact h1.trans ((div_le_iff₀ hlogD_pos).mpr (by linarith))
  have hBS_inst := (hBS η (Real.log D) hη_pos (by linarith) hlogD_pos).2.2.2.2
  dsimp only at hBS_inst
  have hprime_term : -(∑ n ∈ Finset.Icc 2 ⌊Real.exp (Real.log D)⌋₊, gwTerm χ η (Real.log D) t n).re ≤
      (1 / 10 : ℝ) * D := by
    rw [Real.exp_log hD_pos]
    refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_))
    have hterm_le : ∀ n ∈ Finset.Icc 2 ⌊D⌋₊,
        ‖gwTerm χ η (Real.log D) t n‖ ≤ C2BS * (1 + H1) * (1 / Real.sqrt (n : ℝ)) := by
      intro n hn
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnD : (n : ℝ) ≤ D := (Nat.le_floor_iff hD_pos.le).mp (Finset.mem_Icc.mp hn).2
      have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hl_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hl_le : Real.log (n : ℝ) ≤ Real.log D := Real.log_le_log hnp hnD
      have hgw := hBS_inst (Real.log (n : ℝ)) hl_pos hl_le
      have hgw_eq := gwWeight_eq_bs_sc η (Real.log D) (Real.log (n : ℝ)) hl_pos hl_le
      have hgw_nn : 0 ≤ gwWeight η (Real.log D) (Real.log (n : ℝ)) := hgw_eq ▸ hgw.1
      have hgw_ub : gwWeight η (Real.log D) (Real.log (n : ℝ)) ≤ C2BS * (1 + H1) := by
        refine (hgw_eq ▸ hgw.2.1).trans (mul_le_mul_of_nonneg_left ?_ hC2BS.le)
        have hfrac_nn : 0 ≤ Real.log (n : ℝ) / Real.log D := div_nonneg hl_pos.le hlogD_pos.le
        have hfrac_le : Real.log (n : ℝ) / Real.log D ≤ 1 := (div_le_one hlogD_pos).mpr hl_le
        have hprod_le : (Real.log (n : ℝ) / Real.log D) * (1 - Real.log (n : ℝ) / Real.log D) ≤ 1 := by
          nlinarith only [hfrac_nn, hfrac_le]
        change 1 + Real.log (n : ℝ) / Real.log D * (1 - Real.log (n : ℝ) / Real.log D) * H1 ≤ 1 + H1
        nlinarith only [hH1_pos, hprod_le]
      unfold gwTerm
      rw [norm_mul, norm_mul, norm_dirWave (by omega : 1 ≤ n), mul_one]
      refine (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (mul_nonneg hgw_nn ArithmeticFunction.vonMangoldt_nonneg)
        (mul_nonneg hl_pos.le (Real.sqrt_nonneg _)))]
      have hvm : ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) ≤ 1 :=
        div_le_one_of_le₀ ArithmeticFunction.vonMangoldt_le_log hl_pos.le
      rw [show gwWeight η (Real.log D) (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n /
          (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) =
          gwWeight η (Real.log D) (Real.log (n : ℝ)) * (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
            (1 / Real.sqrt (n : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hgw_nn hvm).trans hgw_ub) (by positivity)
    calc ∑ n ∈ Finset.Icc 2 ⌊D⌋₊, ‖gwTerm χ η (Real.log D) t n‖
        ≤ C2BS * (1 + H1) * ∑ n ∈ Finset.Icc 2 ⌊D⌋₊, (1 / Real.sqrt (n : ℝ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_le
      _ ≤ C2BS * (1 + H1) * (2 * Real.sqrt (⌊D⌋₊ : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sqrt_Icc_le_sc ⌊D⌋₊) (by positivity)
      _ ≤ 2 * C2BS * (1 + K + Real.log D) * Real.sqrt D := by
          have h1 : C2BS * (1 + H1) ≤ C2BS * (1 + K + Real.log D) :=
            mul_le_mul_of_nonneg_left (by linarith only [hH1_le]) hC2BS.le
          exact (mul_le_mul h1 (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le hD_pos.le)) (by norm_num))
            (by positivity) (mul_nonneg hC2BS.le (by linarith only [hH1_pos, hH1_le]))).trans_eq (by ring)
      _ ≤ (1 / 10 : ℝ) * D := by rw [div_lt_iff₀ hD_pos] at hb2; linarith
  have herr_term : CGW * (1 + H1 / Real.log D + (1 + H1) / (Real.log D) ^ 2) ≤ (1 / 10 : ℝ) * D := by
    have h1 : CGW * (1 + H1 / Real.log D + (1 + H1) / (Real.log D) ^ 2) ≤
        CGW * (1 + (K + Real.log D) / Real.log D + (1 + K + Real.log D) / (Real.log D) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hCGW.le
      have ha := div_le_div_of_nonneg_right hH1_le hlogD_pos.le
      have hb' := div_le_div_of_nonneg_right (show 1 + H1 ≤ 1 + K + Real.log D by linarith only [hH1_le]) (sq_nonneg (Real.log D))
      linarith only [ha, hb']
    rw [div_lt_iff₀ hD_pos] at hb3; linarith only [h1, hb3]
  have hneg_log : -Real.log ‖DirichletCharacter.LFunction χ (lineS η t)‖ ≤ (17 / 10 : ℝ) * D := by
    change -Real.log ‖DirichletCharacter.LFunction χ (lineS η t)‖ ≤
      Real.log ((q : ℝ) * (2 + |t|)) * H1 / Real.log D -
        (∑ n ∈ Finset.Icc 2 ⌊Real.exp (Real.log D)⌋₊, gwTerm χ η (Real.log D) t n).re +
        CGW * (1 + H1 / Real.log D + (1 + H1) / (Real.log D) ^ 2) at hGW_inst
    linarith only [hGW_inst, hDt_term, hprime_term, herr_term]
  rw [YVal_eq_neg_log_add hGRH flag χ hη_pos hη_hi t]
  cases flag
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; linarith
  · simp only [↓reduceIte]
    have hL2_pos : 0 < ‖DirichletCharacter.LFunction (χ ^ 2) (2 * lineS η t)‖ :=
      norm_pos_iff.mpr (LFunction_two_lineS_ne_zero χ hη_pos t)
    have hnum_le : Real.log ‖DirichletCharacter.LFunction (χ ^ 2) (2 * lineS η t)‖ ≤ (1 / 10 : ℝ) * D := by
      have h1 : 1 + 1 / (2 * η) ≤ (1 + 1 / c) * D := by
        have hinv : 1 / (2 * η) ≤ D / (2 * c) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hmul := mul_le_mul_of_nonneg_left hη_lo (show (0 : ℝ) ≤ 2 * D by positivity)
          have hl : 2 * D * (c / D) = 2 * c := by field_simp [hD_pos.ne']
          linarith
        have hhalf : D / (2 * c) ≤ (1 / c) * D := by
          have : (0 : ℝ) < D / c := div_pos hD_pos hc
          linarith [show D / (2 * c) = (1 / 2) * (D / c) by ring, show (1 / c) * D = D / c by ring]
        nlinarith [hD1, hinv, hhalf]
      have h2 := (Real.log_le_log hL2_pos (norm_LFunction_two_lineS_le_sc χ hη_pos t)).trans
        (Real.log_le_log (by positivity) h1)
      rw [Real.log_mul (by positivity) hD_pos.ne'] at h2
      rw [div_lt_iff₀ hD_pos] at hb4; linarith
    linarith

end MertensRH
