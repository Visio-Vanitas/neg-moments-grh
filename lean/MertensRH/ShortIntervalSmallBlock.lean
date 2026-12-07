import Conjectures.NegMoments.ExpsumUniformGrhClosure
import MertensRH.EndToEndClosures

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Author: Anon.
Uniform small-block pointwise bound `‖F_g(1/2 + η + i t, χ)‖ ≤ x^(3/100)` valid for ALL
`100 / log x ≤ η ≤ 1 / 4`, all conductors `l ≥ 1`, primitive `χ`, and `l * (2 + |t|) ≤ 4 * x^(1/100)`.
-/
namespace MertensRH
open MeasureTheory Complex Real Set Filter Finset
open scoped Topology

private lemma zeta_compact_lower_si (rh : RiemannHypothesis) :
    ∃ (k : ℕ) (C : ℝ), 0 < C ∧ ∀ η t : ℝ, 0 < η → η ≤ 1 / 4 → |t| ≤ 10 →
      ‖(riemannZeta (SingleModulusHybrid.lineS η t))⁻¹‖ ≤ C / η ^ k := by
  let U0 : Set ℂ := {z : ℂ | z.re < 1}
  have hU0_open : IsOpen U0 := isOpen_lt Complex.continuous_re continuous_const
  have hU0_preconn : IsPreconnected U0 := by
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab => ?_
    show (a • x + b • y).re < 1
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hx' : x.re < 1 := hx; have hy' : y.re < 1 := hy
    rcases ha.eq_or_lt with rfl | _ <;> nlinarith
  have hzeta_an : AnalyticOnNhd ℂ riemannZeta U0 :=
    DifferentiableOn.analyticOnNhd (fun z hz =>
      (differentiableAt_riemannZeta (fun h => by subst h; norm_num [U0] at hz)).differentiableWithinAt) hU0_open
  have hzone_ne : ∀ z : ℂ, 1 / 2 < z.re → z.re < 1 → riemannZeta z ≠ 0 := fun z h1 h2 hz => by
    have htriv : ¬ ∃ n : ℕ, z = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, he⟩; have := congrArg Complex.re he; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
    have := rh z hz htriv (fun h => by subst h; norm_num at h2); linarith
  have h34_mem : ((3 / 4 : ℝ) : ℂ) ∈ U0 := by show ((3 / 4 : ℝ) : ℂ).re < 1; norm_num
  have h34_ne : riemannZeta ((3 / 4 : ℝ) : ℂ) ≠ 0 := hzone_ne _ (by norm_num) (by norm_num)
  let S : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ''
    (Icc (1 / 2 : ℝ) (3 / 4) ×ˢ Icc (-10 : ℝ) 10)
  have hS_comp : IsCompact S := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hS_sub : ∀ z ∈ S, 1 / 2 ≤ z.re ∧ z.re ≤ 3 / 4 := by
    rintro z ⟨⟨x, y⟩, ⟨hx, _⟩, rfl⟩; simpa using hx
  let P : Set ℂ → Prop := fun U => ∃ (k : ℕ) (C : ℝ), 0 < C ∧
    ∀ z ∈ U, 1 / 2 < z.re → z.re ≤ 3 / 4 → (z.re - 1 / 2) ^ k ≤ C * ‖riemannZeta z‖
  have hPS : P S := by
    apply hS_comp.induction_on (p := P)
    · exact ⟨0, 1, zero_lt_one, by simp⟩
    · intro U V huv ⟨k, C, hC, H⟩; exact ⟨k, C, hC, fun z hz => H z (huv hz)⟩
    · intro U V ⟨k, C, hC, H⟩ ⟨j, D, hD, G⟩
      refine ⟨k + j, C + D, by positivity, fun z hz hz1 hz2 => ?_⟩
      rcases hz with hz | hz
      · exact (pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.le_add_right k j)).trans
          ((H z hz hz1 hz2).trans (by gcongr; linarith))
      · exact (pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.le_add_left j k)).trans
          ((G z hz hz1 hz2).trans (by gcongr; linarith))
    · intro w hw
      have hw_mem : w ∈ U0 := by show w.re < 1; linarith [(hS_sub w hw).2]
      have horder : analyticOrderAt riemannZeta w ≠ ⊤ :=
        hzeta_an.analyticOrderAt_ne_top_of_isPreconnected hU0_preconn h34_mem hw_mem
          (by rw [analyticOrderAt_eq_zero.mpr (.inr h34_ne)]; simp)
      let k := analyticOrderNatAt riemannZeta w
      obtain ⟨C, hC, H⟩ := (hzeta_an w hw_mem).isTheta_pow_sub horder |>.2.exists_pos
      have hb : ∀ᶠ z in 𝓝 w, ‖z - w‖ ^ k ≤ C * ‖riemannZeta z‖ := by
        simpa only [k, Asymptotics.IsBigOWith, norm_pow] using H
      rcases (hS_sub w hw).1.eq_or_lt with he | hl
      · refine ⟨{z : ℂ | ‖z - w‖ ^ k ≤ C * ‖riemannZeta z‖}, mem_nhdsWithin_of_mem_nhds hb, k, C, hC,
          fun z hz hzr _ => (pow_le_pow_left₀ (by linarith) (by simpa [Complex.sub_re, ← he] using Complex.re_le_norm (z - w)) k).trans hz⟩
      · have hne : riemannZeta w ≠ 0 := hzone_ne w hl (by linarith [(hS_sub w hw).2])
        let δ0 := ‖riemannZeta w‖ / 2
        have hδ0 : 0 < δ0 := by dsimp [δ0]; positivity
        have hmem : ∀ᶠ z in 𝓝 w, δ0 < ‖riemannZeta z‖ :=
          (hzeta_an w hw_mem).continuousAt.norm (lt_mem_nhds (show δ0 < ‖riemannZeta w‖ by dsimp [δ0]; linarith [norm_pos_iff.mpr hne]))
        refine ⟨{z : ℂ | δ0 < ‖riemannZeta z‖}, mem_nhdsWithin_of_mem_nhds hmem, 0, δ0⁻¹, inv_pos.mpr hδ0,
          fun z hz _ _ => by rw [pow_zero, ← div_eq_inv_mul]; exact (one_le_div hδ0).mpr hz.le⟩
  obtain ⟨k, C, hC, H⟩ := hPS
  refine ⟨k, C, hC, fun η t hη0 hη1 ht => ?_⟩
  have hmem : SingleModulusHybrid.lineS η t ∈ S :=
    ⟨(1 / 2 + η, t), ⟨⟨by linarith, by linarith⟩, abs_le.mp ht⟩, rfl⟩
  have hre : (SingleModulusHybrid.lineS η t).re = 1 / 2 + η := by simp [SingleModulusHybrid.lineS]
  have hle := H _ hmem (by rw [hre]; linarith) (by rw [hre]; linarith)
  rw [hre, show (1 / 2 + η : ℝ) - 1 / 2 = η by ring] at hle
  have hpos : 0 < ‖riemannZeta (SingleModulusHybrid.lineS η t)‖ :=
    norm_pos_iff.mpr (hzone_ne _ (by rw [hre]; linarith) (by rw [hre]; linarith))
  rw [norm_inv, inv_eq_one_div, div_le_div_iff₀ hpos (pow_pos hη0 k)]; linarith

private lemma dirFull_bound_si {l : ℕ} (χ : DirichletCharacter ℂ l) {η h : ℝ}
    (hη : 0 < η) (hη2 : η ≤ 2) (hh : 0 < h) (t : ℝ) :
    -(CoarseBounds.dirFull χ η h t).re ≤ Real.exp h * (4 + 18 * SingleLineWeight.H (η * h)) := by
  let S := Finset.Icc 2 ⌊Real.exp h⌋₊
  let B := 4 + 18 * SingleLineWeight.H (η * h)
  have hL : 0 ≤ SingleLineWeight.H (η * h) := (MertensRH.H_pos (mul_pos hη hh)).le
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have hterm : ∀ n ∈ S, ‖(SingleLineMass.term η h n : ℂ) * χ (n : ZMod l) * SingleLinePrime.wave n t‖ ≤ B := fun n hn => by
    obtain ⟨hn2, hnH⟩ := Finset.mem_Icc.mp hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    let y := Real.log (n : ℝ)
    have hy : 0 < y := Real.log_pos hn1
    have hyh : y ≤ h := (Real.log_le_iff_le_exp (by linarith)).mpr
      ((Nat.cast_le.mpr hnH).trans (Nat.floor_le (Real.exp_pos _).le))
    have hv := SingleLineWeight.weight_bound hh hy hyh hη hη2
    have he : Real.exp (-(η * y)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_pos hη hy])
    have hcor := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (y / h - 1 / 2)] : y / h * (1 - y / h) ≤ 1) hL
    have hb : SingleLineWeight.weight η h y ≤ B := by dsimp [B]; linear_combination hv + 4 * he + 18 * hcor
    have hpos : 0 ≤ SingleLineMass.term η h n :=
      div_nonneg (mul_nonneg (SingleLineWeight.weight_nonneg hy.le hyh hη) ArithmeticFunction.vonMangoldt_nonneg)
        (mul_nonneg hy.le (Real.sqrt_nonneg _))
    have hphase : ‖SingleLinePrime.wave n t‖ = 1 := SingleModulusHybrid.norm_dirWave (by omega) t
    rw [norm_mul, norm_mul, hphase, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hpos]
    refine (mul_le_of_le_one_right hpos (χ.norm_le_one _)).trans ?_
    unfold SingleLineMass.term
    rw [div_le_iff₀ (mul_pos hy (Real.sqrt_pos.mpr (by linarith)))]
    exact (mul_le_mul hb ArithmeticFunction.vonMangoldt_le_log ArithmeticFunction.vonMangoldt_nonneg hB).trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hy.le (Real.one_le_sqrt.mpr hn1.le)) hB)
  have hcard : (S.card : ℝ) ≤ Real.exp h :=
    le_trans (by exact_mod_cast (show S.card ≤ ⌊Real.exp h⌋₊ by simp [S, Nat.card_Icc])) (Nat.floor_le (Real.exp_pos _).le)
  exact ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans
    ((norm_sum_le ..).trans ((Finset.sum_le_sum hterm).trans (by simpa using mul_le_mul_of_nonneg_right hcard hB)))

private lemma gw_sum_eq_dirFull_si {l : ℕ} (χ : DirichletCharacter ℂ l) {η h t : ℝ} :
    (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
      (((if |Real.log (n : ℝ)| ≤ h then Real.log (n : ℝ) * ∫ u in Icc η 2,
          Real.sinh ((h - |Real.log (n : ℝ)|) * u) / (Real.cosh (h * u) - 1) else 0) *
        ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
        χ (n : ZMod l) * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))) =
    CoarseBounds.dirFull χ η h t := by
  unfold CoarseBounds.dirFull
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨hn2, hnN⟩ := Finset.mem_Icc.mp hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlog := Real.log_pos hn1
  have hlog' : Real.log (n : ℝ) ≤ h := (Real.log_le_iff_le_exp (by linarith)).mpr
    ((Nat.cast_le.mpr hnN).trans (Nat.floor_le (Real.exp_pos _).le))
  simp only [abs_of_pos hlog, hlog', ↓reduceIte, SingleLineMass.term, SingleLineWeight.weight, SingleLinePrime.wave]

private lemma primSet_two_empty_si : ApAllModuli.primSet 2 = ∅ := by
  have hcard_r : ((ApAllModuli.primSet 2).card : ℝ) = 0 := by
    rw [ApAllModuli.primSet_card_eq_primCount (by norm_num)]
    unfold ApAllModuli.primCount
    rw [show (2 : ℕ).divisors = {1, 2} by decide, Finset.sum_pair (by decide)]
    norm_num [ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 2), ArithmeticFunction.moebius_apply_one]
  exact Finset.card_eq_zero.mp (by exact_mod_cast hcard_r)

/-- Uniform small-block pointwise bound on `Re s = 1/2 + η` for ANY `100 / log x ≤ η ≤ 1 / 4`
and any `(l, χ, t)` with `χ ∈ primSet l` and `l * (2 + |t|) ≤ 4 * x^(1/100)`. -/
theorem short_interval_small_block_pointwise
    (hGRH : DirichletGRH) (flag : Bool) :
    ∃ x0 : ℝ, Real.exp 2 ≤ x0 ∧
      ∀ (x η : ℝ), x0 ≤ x →
        100 / Real.log x ≤ η → η ≤ 1 / 4 →
        ∀ (l : ℕ) [NeZero l] (χ : DirichletCharacter ℂ l) (t : ℝ),
          χ ∈ ApAllModuli.primSet l →
          (l : ℝ) * (2 + |t|) ≤ 4 * x ^ (1 / 100 : ℝ) →
          ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖ ≤ x ^ (3 / 100 : ℝ) := by
  have hRH := ApAllModuli.GRH_implies_RH hGRH
  obtain ⟨C_z, hC_z, hGW_z⟩ := Conjectures.NegMoments.ZetaGuinandWeilInequality hRH
  obtain ⟨C_dir, hC_dir, hGW_dir⟩ := Conjectures.NegMoments.DirichletGuinandWeilInequality hGRH
  obtain ⟨k_comp, C_comp, hC_comp, hcomp⟩ := zeta_compact_lower_si hRH
  let C_gw : ℝ := max C_z C_dir
  have hC_gw : 0 < C_gw := lt_of_lt_of_le hC_z (le_max_left ..)
  let X0 : ℝ := max (Real.exp 20)
    (max ((84000 : ℝ) ^ 4)
      (max ((5000 * (C_gw + 1)) ^ 2) ((1000 * (|Real.log C_comp| + (k_comp : ℝ) + 1)) ^ 2)))
  have hX0_e20 : Real.exp 20 ≤ X0 := le_max_left ..
  refine ⟨Real.exp X0, Real.exp_le_exp.mpr (le_trans (by linarith [Real.add_one_le_exp (20 : ℝ)]) hX0_e20), ?_⟩
  intro x η hx hη_lo hη_hi l _ χ t hχ_mem hlt_bd
  set X : ℝ := Real.log x
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos X0) hx
  have hX_ge : X0 ≤ X := by have := Real.log_le_log (Real.exp_pos X0) hx; rwa [Real.log_exp] at this
  have hX_e20 : Real.exp 20 ≤ X := hX0_e20.trans hX_ge
  have hX_ge_84 : (84000 : ℝ) ^ 4 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX_ge
  have hX_ge_GW : (5000 * (C_gw + 1)) ^ 2 ≤ X :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hX_ge
  have hX_ge_comp : (1000 * (|Real.log C_comp| + (k_comp : ℝ) + 1)) ^ 2 ≤ X :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hX_ge
  have hX_4000 : (4000 : ℝ) ≤ X := le_trans (by norm_num) hX_ge_84
  have hX0_pos : 0 < X := by linarith only [hX_4000]
  have hlogX_20 : (20 : ℝ) ≤ Real.log X := by have := Real.log_le_log (Real.exp_pos 20) hX_e20; rwa [Real.log_exp] at this
  have hη0 : 0 < η := lt_of_lt_of_le (div_pos (by norm_num) hX0_pos) hη_lo
  have hfac_le_X : 1 + 1 / (2 * η) ≤ X := by
    have h1 : 1 / (2 * η) ≤ X / 200 := by
      have h2 := inv_anti₀ (div_pos (by norm_num) hX0_pos) hη_lo
      rw [inv_div] at h2
      have h3 : (1 : ℝ) / (2 * η) = (1 / 2) * η⁻¹ := by ring
      rw [h3]; linarith
    linarith only [h1, hX_4000]
  have hsqrtX_GW : 5000 * (C_gw + 1) ≤ Real.sqrt X := by
    have := Real.sqrt_le_sqrt hX_ge_GW; rwa [Real.sqrt_sq (by positivity)] at this
  have hsqrtX_comp : 1000 * (|Real.log C_comp| + (k_comp : ℝ) + 1) ≤ Real.sqrt X := by
    have := Real.sqrt_le_sqrt hX_ge_comp; rwa [Real.sqrt_sq (by positivity)] at this
  have hsqrtX_4000 : (4000 : ℝ) ≤ Real.sqrt X := by linarith only [hsqrtX_GW, hC_gw]
  have hX_q_ge : (84000 : ℝ) ≤ X ^ (1 / 4 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hX_ge_84 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h2 : ((84000 : ℝ) ^ 4) ^ (1 / 4 : ℝ) = 84000 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith only [h1, h2]
  have hlog_sq : Real.log X ≤ 2 * Real.sqrt X := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hX0_pos); rw [Real.log_sqrt hX0_pos.le] at h1; linarith
  have hlogX_small : Real.log X ≤ (1 / 1000 : ℝ) * X := by
    nlinarith only [hlog_sq, hsqrtX_4000, Real.mul_self_sqrt hX0_pos.le, Real.sqrt_nonneg X]
  have hxp_eq : x ^ (3 / 100 : ℝ) = Real.exp ((3 / 100 : ℝ) * X) := by
    rw [Real.rpow_def_of_pos hx_pos]; refine congrArg Real.exp ?_; dsimp [X]; ring
  have hFg_fac := CoarseBounds.norm_Fg_le_factor_mul_inv flag χ hη0 t
  -- Shared GW arithmetic for h = log X / 2
  set h : ℝ := Real.log X / 2
  have hh_10 : 10 ≤ h := by dsimp [h]; linarith only [hlogX_20]
  have hh0 : 0 < h := by linarith only [hh_10]
  set H1 : ℝ := SingleLineWeight.H (η * h)
  have hH1_pos : 0 < H1 := MertensRH.H_pos (mul_pos hη0 hh0)
  have hηh_ge : 1 / X ≤ η * h := by
    have h1 : (100 / X) * h ≤ η * h := mul_le_mul_of_nonneg_right hη_lo hh0.le
    have h2 : (1 : ℝ) / X ≤ (100 / X) * h := by
      rw [show (100 / X) * h = (100 * h) / X by ring]
      exact div_le_div_of_nonneg_right (by linarith only [hh_10]) hX0_pos.le
    exact h2.trans h1
  have hH1_le : H1 ≤ (11 / 10 : ℝ) * Real.log X := by
    have h1 : H1 ≤ Real.log (1 + (η * h)⁻¹) := SingleModulusHybrid.HLoss_le_log_one_add_inv (mul_pos hη0 hh0)
    have hinv : (η * h)⁻¹ ≤ X := by have := inv_anti₀ (div_pos zero_lt_one hX0_pos) hηh_ge; rwa [one_div, inv_inv] at this
    have h2 : Real.log (1 + (η * h)⁻¹) ≤ Real.log (2 * X) := Real.log_le_log (by positivity) (by linarith only [hinv, hX_4000])
    rw [Real.log_mul (by norm_num) hX0_pos.ne'] at h2
    linarith only [h1, h2, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2), hlogX_20]
  have hH1_div_h : H1 / h ≤ 11 / 5 := (div_le_iff₀ hh0).mpr (by dsimp [h]; linarith only [hH1_le])
  have h1pH1_h2 : (1 + H1) / h ^ 2 ≤ 1 := by
    rw [div_le_iff₀ (sq_pos_of_pos hh0)]
    have hH1_h : H1 ≤ (11 / 5 : ℝ) * h := by dsimp [h]; linarith only [hH1_le]
    nlinarith only [hH1_h, hh_10]
  have hdir_le : -(CoarseBounds.dirFull χ η h t).re ≤ (1 / 1000 : ℝ) * X := by
    have hb := dirFull_bound_si χ hη0 (by linarith only [hη_hi]) hh0 t
    have hexp_h : Real.exp h = X ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_def_of_pos hX0_pos]; refine congrArg Real.exp ?_; dsimp [h]; ring
    rw [hexp_h] at hb
    have hlq : Real.log X ≤ 4 * X ^ (1 / 4 : ℝ) := by
      have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX0_pos (1 / 4 : ℝ)); rw [Real.log_rpow hX0_pos] at this; linarith
    have hB_le : 4 + 18 * H1 ≤ 84 * X ^ (1 / 4 : ℝ) := by linarith only [hH1_le, hlq, hX_q_ge]
    have hmul := (mul_le_mul_of_nonneg_left hB_le (Real.rpow_nonneg hX0_pos.le (1 / 2 : ℝ))).trans_eq
      (by rw [mul_left_comm, ← Real.rpow_add hX0_pos]; norm_num : X ^ (1 / 2 : ℝ) * (84 * X ^ (1 / 4 : ℝ)) = 84 * X ^ (3 / 4 : ℝ))
    have hX34 : 84 * X ^ (3 / 4 : ℝ) ≤ (1 / 1000 : ℝ) * X := by
      have hm2 := mul_le_mul_of_nonneg_right hX_q_ge (Real.rpow_nonneg hX0_pos.le (3 / 4 : ℝ))
      rw [← Real.rpow_add hX0_pos, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one] at hm2
      linarith only [hm2]
    exact hb.trans (hmul.trans hX34)
  have hl_pos : 0 < l := Nat.pos_of_ne_zero (NeZero.ne l)
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl_pos
  have hDt_term : Real.log ((l : ℝ) * (2 + |t|)) * H1 / h ≤ 5 + (11 / 500 : ℝ) * X := by
    have hDt := Real.log_le_log (mul_pos hl0 (by positivity)) hlt_bd
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx_pos _).ne', Real.log_rpow hx_pos] at hDt
    have hlog4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := mul_le_mul (by linarith only [hDt, hlog4] : Real.log ((l : ℝ) * (2 + |t|)) ≤ 2 + (1 / 100 : ℝ) * X)
      hH1_div_h (div_nonneg hH1_pos.le hh0.le) (by linarith only [hX0_pos])
    rw [show Real.log ((l : ℝ) * (2 + |t|)) * H1 / h = Real.log ((l : ℝ) * (2 + |t|)) * (H1 / h) by ring]
    linarith only [h1]
  have hfinish : -Real.log ‖DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t)‖ ≤ (27 / 1000 : ℝ) * X →
      ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖ ≤ x ^ (3 / 100 : ℝ) := fun hY => by
    have hne : DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t) ≠ 0 := by
      have hre : (SingleModulusHybrid.lineS η t).re = 1 / 2 + η := by simp [SingleModulusHybrid.lineS]
      exact ApAllModuli.LFunction_ne_zero_of_GRH hGRH χ (by linarith)
        (Or.inr fun heq => by have := congrArg Complex.re heq; simp at this; linarith)
    have hinv_eq : ‖(DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t))⁻¹‖ =
        Real.exp (-Real.log ‖DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t)‖) := by
      rw [norm_inv, Real.exp_neg, Real.exp_log (norm_pos_iff.mpr hne)]
    rw [hinv_eq] at hFg_fac
    calc ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖
        ≤ (1 + 1 / (2 * η)) * Real.exp (-Real.log ‖DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t)‖) := hFg_fac
      _ ≤ X * Real.exp ((27 / 1000 : ℝ) * X) := mul_le_mul hfac_le_X (Real.exp_le_exp.mpr hY) (Real.exp_pos _).le hX0_pos.le
      _ = Real.exp (Real.log X + (27 / 1000 : ℝ) * X) := by rw [Real.exp_add, Real.exp_log hX0_pos]
      _ ≤ Real.exp ((3 / 100 : ℝ) * X) := Real.exp_le_exp.mpr (by linarith only [hlogX_small, hX0_pos])
      _ = x ^ (3 / 100 : ℝ) := hxp_eq.symm
  by_cases hl2 : l = 2
  · subst hl2; rw [primSet_two_empty_si] at hχ_mem; exact absurd hχ_mem (Finset.notMem_empty _)
  by_cases hl1 : l = 1
  · subst hl1
    have hχ1 : χ = 1 := by ext a; rw [Subsingleton.elim a 1]; simp
    subst hχ1
    have hL_eq : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (SingleModulusHybrid.lineS η t) =
        riemannZeta (SingleModulusHybrid.lineS η t) := congrFun DirichletCharacter.LFunction_modOne_eq _
    by_cases ht10 : |t| ≤ 10
    · have hc := hcomp η t hη0 hη_hi ht10
      rw [hL_eq] at hFg_fac
      have hinv_le : ‖(riemannZeta (SingleModulusHybrid.lineS η t))⁻¹‖ ≤ C_comp * X ^ k_comp := by
        refine hc.trans ?_
        rw [div_eq_mul_inv]
        have h1 : (η ^ k_comp)⁻¹ ≤ X ^ k_comp := by
          rw [← inv_pow]
          have hηinv : η⁻¹ ≤ X := by
            have := inv_anti₀ (div_pos (by norm_num) hX0_pos) hη_lo
            rw [inv_div] at this; linarith
          exact pow_le_pow_left₀ (by positivity) hηinv k_comp
        exact mul_le_mul_of_nonneg_left h1 hC_comp.le
      have hprod : ‖ApAllModuli.Fg flag (1 : DirichletCharacter ℂ 1) (SingleModulusHybrid.lineS η t)‖ ≤
          C_comp * X ^ (k_comp + 1) :=
        hFg_fac.trans ((mul_le_mul hfac_le_X hinv_le (norm_nonneg _) hX0_pos.le).trans_eq (by rw [pow_succ]; ring))
      refine hprod.trans ?_; rw [hxp_eq, ← Real.exp_log (mul_pos hC_comp (pow_pos hX0_pos _))]
      apply Real.exp_le_exp.mpr
      rw [Real.log_mul hC_comp.ne' (pow_ne_zero _ hX0_pos.ne'), Real.log_pow]; push_cast
      have h1 : Real.log C_comp ≤ |Real.log C_comp| := le_abs_self _
      have h4 := mul_le_mul_of_nonneg_left hlog_sq (by positivity : (0 : ℝ) ≤ (k_comp : ℝ) + 1)
      have ha : |Real.log C_comp| ≤ |Real.log C_comp| * Real.sqrt X :=
        le_mul_of_one_le_right (abs_nonneg _) (by linarith only [hsqrtX_4000])
      have h3 : |Real.log C_comp| + ((k_comp : ℝ) + 1) * (2 * Real.sqrt X) ≤ (3 / 100 : ℝ) * X := by
        nlinarith only [ha, hsqrtX_comp, Real.mul_self_sqrt hX0_pos.le, Real.sqrt_nonneg X, abs_nonneg (Real.log C_comp)]
      linarith only [h1, h3, h4]
    · have ht_ge10 : 10 ≤ |t| := le_of_not_ge ht10
      have hgw := hGW_z η h t hη0 (by linarith only [hη_hi]) hh0 ht_ge10
      dsimp only at hgw
      have hsum_z : (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
          (((if |Real.log (n : ℝ)| ≤ h then Real.log (n : ℝ) * ∫ u in Icc η 2,
              Real.sinh ((h - |Real.log (n : ℝ)|) * u) / (Real.cosh (h * u) - 1) else 0) *
            ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
            ((n : ℂ) ^ (-(t : ℂ) * Complex.I))) = CoarseBounds.dirFull (1 : DirichletCharacter ℂ 1) η h t := by
        rw [← gw_sum_eq_dirFull_si (1 : DirichletCharacter ℂ 1)]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [show (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 by rw [Subsingleton.elim (n : ZMod 1) 1, map_one], mul_one]
      rw [hsum_z] at hgw
      have hPt_le : |t| ^ (-2 : ℤ) * (1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2) ≤ 3 * X ^ (1 / 4 : ℝ) := by
        have hinv_t2 : |t| ^ (-2 : ℤ) ≤ 1 := by rw [zpow_neg, zpow_two]; exact inv_le_one_of_one_le₀ (by nlinarith only [ht_ge10])
        have hexp_h2 : Real.exp (h / 2) = X ^ (1 / 4 : ℝ) := by
          rw [Real.rpow_def_of_pos hX0_pos]; refine congrArg Real.exp ?_; dsimp [h]; ring
        rw [hexp_h2]
        have hbr : 1 + (1 + X ^ (1 / 4 : ℝ)) * (1 + H1) / h ^ 2 ≤ 3 * X ^ (1 / 4 : ℝ) := by
          have hm := mul_le_mul_of_nonneg_left h1pH1_h2 (by positivity : 0 ≤ 1 + X ^ (1 / 4 : ℝ))
          linarith only [hm, hX_q_ge, show (1 + X ^ (1 / 4 : ℝ)) * ((1 + H1) / h ^ 2) = (1 + X ^ (1 / 4 : ℝ)) * (1 + H1) / h ^ 2 by ring]
        exact (mul_le_of_le_one_left (by positivity) hinv_t2).trans hbr
      have herr_le : C_z * (1 + H1 / h + (1 + H1) / h ^ 2 +
          |t| ^ (-2 : ℤ) * (1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2)) ≤ (2 / 1000 : ℝ) * X := by
        have h1 : C_z * (1 + H1 / h + (1 + H1) / h ^ 2 +
            |t| ^ (-2 : ℤ) * (1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2)) ≤ 8 * C_gw * X ^ (1 / 4 : ℝ) := by
          have hsum_br : 1 + H1 / h + (1 + H1) / h ^ 2 +
              |t| ^ (-2 : ℤ) * (1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2) ≤ 8 * X ^ (1 / 4 : ℝ) := by
            linarith only [hH1_div_h, h1pH1_h2, hPt_le, hX_q_ge]
          exact (mul_le_mul (le_max_left C_z C_dir) hsum_br (by positivity) hC_gw.le).trans_eq (by ring)
        have hXq_sq : X ^ (1 / 4 : ℝ) ≤ Real.sqrt X := by
          rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hX_4000]) (by norm_num)
        have ha : 8 * C_gw * X ^ (1 / 4 : ℝ) ≤ 8 * C_gw * Real.sqrt X := mul_le_mul_of_nonneg_left hXq_sq (by positivity)
        exact h1.trans (by nlinarith only [ha, hsqrtX_GW, Real.mul_self_sqrt hX0_pos.le, Real.sqrt_nonneg X, hC_gw])
      apply hfinish; rw [hL_eq]
      have hDt1 : Real.log (2 + |t|) * H1 / h ≤ 5 + (11 / 500 : ℝ) * X := by
        simpa only [Nat.cast_one, one_mul] using hDt_term
      have h5small : (5 : ℝ) ≤ (2 / 1000 : ℝ) * X := by linarith only [hX_4000]
      change -Real.log ‖riemannZeta (SingleModulusHybrid.lineS η t)‖ ≤
        Real.log (2 + |t|) * H1 / h - (CoarseBounds.dirFull (1 : DirichletCharacter ℂ 1) η h t).re +
        C_z * (1 + H1 / h + (1 + H1) / h ^ 2 +
          |t| ^ (-2 : ℤ) * (1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2)) at hgw
      linarith only [hgw, hDt1, hdir_le, herr_le, h5small]
  · have hl3 : 3 ≤ l := by omega
    have hprim : χ.IsPrimitive := by classical exact (Finset.mem_filter.mp hχ_mem).2
    have hgw := hGW_dir l χ η h t hl3 hprim hη0 (by linarith only [hη_hi]) hh0
    dsimp only at hgw; rw [gw_sum_eq_dirFull_si χ] at hgw
    have herr_le : C_dir * (1 + H1 / h + (1 + H1) / h ^ 2) ≤ (1 / 1000 : ℝ) * X := by
      have h1 : C_dir * (1 + H1 / h + (1 + H1) / h ^ 2) ≤ 5 * C_gw := by
        exact (mul_le_mul (le_max_right C_z C_dir) (show 1 + H1 / h + (1 + H1) / h ^ 2 ≤ 5 by linarith only [hH1_div_h, h1pH1_h2]) (by positivity) hC_gw.le).trans_eq (by ring)
      exact h1.trans (by nlinarith only [hsqrtX_GW, Real.mul_self_sqrt hX0_pos.le, hsqrtX_4000, hC_gw])
    apply hfinish
    have h5small : (5 : ℝ) ≤ (2 / 1000 : ℝ) * X := by linarith only [hX_4000]
    change -Real.log ‖DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t)‖ ≤
      Real.log ((l : ℝ) * (2 + |t|)) * H1 / h - (CoarseBounds.dirFull χ η h t).re +
      C_dir * (1 + H1 / h + (1 + H1) / h ^ 2) at hgw
    linarith only [hgw, hDt_term, hdir_le, herr_le, h5small]

end MertensRH
