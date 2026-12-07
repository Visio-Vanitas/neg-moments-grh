import MertensRH.ShortIntervalShell

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Author: Anon.
Master short-interval exponential sum bound for arbitrary parameter `1/2 ≤ τ < 1`,
combining Dirichlet approximation (`J = ⌊y / √x⌋₊`), `short_interval_divisor_reduction`,
`short_interval_vertical_bound`, and `RationalArcTwistedWeight`.
-/
namespace MertensRH
open MeasureTheory Complex Real Set Filter Finset
open scoped Topology

/-- Unified short-interval master bound for `1/2 ≤ τ < 1` and `√x ≤ y ≤ x`. -/
theorem short_interval_master_bound
    (hGRH : DirichletGRH) {τ : ℝ} (hτ12 : 1 / 2 ≤ τ) (hτ1 : τ < 1) (flag : Bool) :
    ∃ C x0 : ℝ, 0 < C ∧ Real.exp 100 ≤ x0 ∧
      ∀ (x y α : ℝ), x0 ≤ x → Real.sqrt x ≤ y → y ≤ x →
        let X : ℝ := Real.log x
        ‖(∑ n ∈ Finset.Icc 1 ⌊x + y⌋₊,
            ((ApAllModuli.arithCoeff flag n : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))) -
         (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            ((ApAllModuli.arithCoeff flag n : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ)))‖ ≤
          Real.sqrt x * Real.exp (C * X ^ (1 - τ) / Real.log X) *
            (Real.sqrt y * x ^ (-(1 / 4 : ℝ)) + (20 * x ^ (3 / 2 : ℝ) / y) ^ (τ - 1 / 2)) := by
  obtain ⟨C_big, K_τ, x0_v, hC_big, hK400, hx0_v, hVert⟩ := short_interval_vertical_bound hGRH hτ12 hτ1 flag
  obtain ⟨hRat1, hRat2⟩ := Conjectures.NegMoments.RationalArcTwistedWeight
  obtain ⟨C_v_raw, hCv_raw⟩ := hRat1
  obtain ⟨C_12_raw, hC12_raw⟩ := hRat2 (1 / 2) le_rfl (by norm_num)
  obtain ⟨C_tw_raw, hCtw_raw⟩ := hRat2 τ hτ12 hτ1
  let C_v : ℝ := max 1 C_v_raw
  let C_12 : ℝ := max 1 C_12_raw
  let C_tw : ℝ := max 1 C_tw_raw
  have hCv_pos : 0 < C_v := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have hC12_pos : 0 < C_12 := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  let M_fac : ℝ := 500 + C_big * (6 * C_v + 1)
  have hM_fac_pos : 0 < M_fac := by positivity
  have h1m : 0 < 1 - τ := by linarith
  let X0 : ℝ := max (max (Real.log x0_v) (Real.exp 100))
    (max ((100 * C_12) ^ 2)
      ((max (|Real.log M_fac| + 1) (10 / (1 - τ))) ^ (4 / (1 - τ))))
  have hX0_e100 : Real.exp 100 ≤ X0 := (le_max_right ..).trans (le_max_left ..)
  have hX0_100 : 100 ≤ X0 := le_trans (by linarith [Real.add_one_le_exp (100 : ℝ)]) hX0_e100
  let C : ℝ := 2 * K_τ + C_tw + 2
  refine ⟨C, Real.exp X0, by positivity, Real.exp_le_exp.mpr hX0_100, ?_⟩
  intro x y α hx hy_lo hy_hi X
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos X0) hx
  have hx1 : 1 ≤ x := by linarith [Real.add_one_le_exp (100 : ℝ), Real.exp_le_exp.mpr hX0_100 |>.trans hx]
  have hx_e2 : Real.exp 2 ≤ x := (Real.exp_le_exp.mpr (by linarith : (2 : ℝ) ≤ X0)).trans hx
  have hX_ge : X0 ≤ X := by have := Real.log_le_log (Real.exp_pos X0) hx; rwa [Real.log_exp] at this
  have hX_e100 : Real.exp 100 ≤ X := hX0_e100.trans hX_ge
  have hX_100 : 100 ≤ X := hX0_100.trans hX_ge
  have hX_pos : 0 < X := by linarith
  have hlogX_100 : 100 ≤ Real.log X := by have := Real.log_le_log (Real.exp_pos 100) hX_e100; rwa [Real.log_exp] at this
  have hlogX_pos : 0 < Real.log X := by linarith
  have hx_v : x0_v ≤ x := by
    have h2 := Real.exp_le_exp.mpr (((le_max_left ..).trans (le_max_left ..)).trans hX_ge)
    rwa [Real.exp_log (lt_of_lt_of_le (Real.exp_pos 100) hx0_v), Real.exp_log hx_pos] at h2
  have hy0 : 0 < y := lt_of_lt_of_le (Real.sqrt_pos.mpr hx_pos) hy_lo
  -- Dirichlet approximation with J = ⌊y / √x⌋₊
  have hJ_ge1 : 1 ≤ y / Real.sqrt x := (one_le_div (Real.sqrt_pos.mpr hx_pos)).mpr hy_lo
  set J : ℕ := ⌊y / Real.sqrt x⌋₊
  have hJ_pos : 0 < J := Nat.floor_pos.mpr hJ_ge1
  obtain ⟨r, hr_approx, hr_den⟩ := exists_rat_abs_sub_le_and_den_le α hJ_pos
  set q : ℕ := r.den
  set a : ℤ := r.num
  have hq1 : 1 ≤ q := r.pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hcop : Nat.Coprime a.natAbs q := r.reduced
  have hq_le_ratio : (q : ℝ) ≤ y / Real.sqrt x :=
    (by exact_mod_cast hr_den : (q : ℝ) ≤ (J : ℝ)).trans (Nat.floor_le (by positivity))
  have hq_le_x : (q : ℝ) ≤ x := hq_le_ratio.trans ((div_le_self hy0.le (Real.one_le_sqrt.mpr hx1)).trans hy_hi)
  set β : ℝ := α - (a : ℝ) / (q : ℝ)
  have hβ_le : |β| ≤ Real.sqrt x / ((q : ℝ) * y) := by
    have hr_cast : (r : ℝ) = (a : ℝ) / (q : ℝ) := Rat.cast_def r
    rw [hr_cast] at hr_approx
    have h1 : 1 / (((J : ℝ) + 1) * (q : ℝ)) ≤ 1 / ((y / Real.sqrt x) * (q : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le hq0.le)
    exact hr_approx.trans (h1.trans_eq (by field_simp [(Real.sqrt_pos.mpr hx_pos).ne', hy0.ne', hq0.ne']))
  set z1 : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
  set z2 : ℝ := (⌊x + y⌋₊ : ℝ) + 1 / 2
  set ω : ℝ := 2 * Real.pi * β * z2
  set Ω : ℝ := |ω|
  have hz2_le : z2 ≤ 3 * x := by have := Nat.floor_le (by linarith : 0 ≤ x + y); dsimp [z2]; linarith
  have hz2_pos : 0 < z2 := by have h1 : (0 : ℝ) ≤ (⌊x + y⌋₊ : ℝ) := Nat.cast_nonneg _; dsimp [z2]; linarith only [h1]
  have hqΩ_le : (q : ℝ) * Ω ≤ 20 * x ^ (3 / 2 : ℝ) / y := by
    have hΩ_eq : Ω = 2 * Real.pi * |β| * z2 := by
      dsimp [Ω, ω]; rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_of_pos hz2_pos]
    have h1 : (q : ℝ) * Ω ≤ 2 * Real.pi * ((q : ℝ) * (Real.sqrt x / ((q : ℝ) * y))) * (3 * x) := by
      rw [hΩ_eq, show (q : ℝ) * (2 * Real.pi * |β| * z2) = ((q : ℝ) * (2 * Real.pi)) * (|β| * z2) by ring]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul hβ_le hz2_le hz2_pos.le (by positivity)) (by positivity : 0 ≤ (q : ℝ) * (2 * Real.pi))).trans_eq (by ring)
    have h2 : 2 * Real.pi * ((q : ℝ) * (Real.sqrt x / ((q : ℝ) * y))) * (3 * x) = 6 * Real.pi * x ^ (3 / 2 : ℝ) / y := by
      rw [Real.sqrt_eq_rpow]
      have h32 : x ^ (1 / 2 : ℝ) * x = x ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add_one hx_pos.ne']; norm_num
      field_simp [hq0.ne', hy0.ne']; rw [← h32]; ring
    exact h1.trans (h2 ▸ div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d4]) (Real.rpow_nonneg hx_pos.le _)) hy0.le)
  have hΩ_hi : Ω ≤ 20 * x := by
    have h1 : 20 * x ^ (3 / 2 : ℝ) / y ≤ 20 * x := by
      rw [div_le_iff₀ hy0]
      have hsq : x * Real.sqrt x = x ^ (3 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx_pos.le (by norm_num)]; norm_num
      nlinarith only [hy_lo, hsq, hx_pos]
    have hq1_r : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    nlinarith only [hqΩ_le, h1, abs_nonneg ω, hq1_r]
  set η : ℝ := K_τ * X ^ (-τ) / Real.log X
  have hprim1 : 0 < (ApAllModuli.primSet 1).card := by
    have h1 : ((ApAllModuli.primSet 1).card : ℝ) = 1 := by
      rw [ApAllModuli.primSet_card_eq_primCount le_rfl]; unfold ApAllModuli.primCount; norm_num
    have : (ApAllModuli.primSet 1).card = 1 := by exact_mod_cast h1
    omega
  obtain ⟨hη_lo400, hη_hi, _⟩ := hVert x y β 1 hx_v hy_lo hy_hi hΩ_hi hprim1
  have hη0 : 0 < η := lt_of_lt_of_le (div_pos (by norm_num) hX_pos) hη_lo400
  have hred := short_interval_divisor_reduction hGRH flag (α := α) hx_e2 hy0 hq1 hcop hη0 hη_hi
  dsimp only at hred
  refine hred.trans ?_
  have hinner_le :
      (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors,
        twistedV_si q d l * Real.sqrt (l : ℝ) *
          (if hl0 : l ≠ 0 then
            haveI : NeZero l := ⟨hl0⟩
            if 0 < (ApAllModuli.primSet l).card then
              (1 / ((ApAllModuli.primSet l).card : ℝ)) *
                ∑ χ ∈ ApAllModuli.primSet l,
                  ∫ t : ℝ, ‖Kint z1 z2 β (SingleModulusHybrid.lineS η t)‖ *
                    ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖
            else 0
          else 0)) ≤
      (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV_si q d l) * (500 * (y / x) * x ^ (4 / 100 : ℝ)) +
      (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV_si q d l * Real.sqrt (l : ℝ)) *
        (C_big * η ^ (-(1 / 4 : ℝ)) * (X + Real.sqrt Ω * (y / x))) +
      (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV_si q d l * ((l : ℝ) / (q : ℝ)) ^ (τ - 1 / 2)) *
        (C_big * η ^ (-(1 / 4 : ℝ)) * ((q : ℝ) * Ω) ^ (τ - 1 / 2)) := by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d hd => ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l hl => ?_
    have hd_dvd := Nat.dvd_of_mem_divisors hd
    have hh_pos := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) (Nat.pos_of_dvd_of_pos hd_dvd (by omega))
    have hl_pos := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hl) hh_pos
    have hl_ne0 : l ≠ 0 := hl_pos.ne'
    have : NeZero l := ⟨hl_ne0⟩
    simp only [eq_true hl_ne0, ↓reduceDIte]
    have hv_nn := twistedV_si_nonneg (q := q) (d := d) hl_pos
    by_cases hcp : 0 < (ApAllModuli.primSet l).card
    · simp only [hcp, ↓reduceIte]
      have hv_bd := (hVert x y β l hx_v hy_lo hy_hi hΩ_hi hcp).2.2
      have hsq_lΩ : Real.sqrt ((l : ℝ) * Ω) = Real.sqrt (l : ℝ) * Real.sqrt Ω := Real.sqrt_mul (Nat.cast_nonneg l) Ω
      have hpow_lΩ : ((l : ℝ) * Ω) ^ (τ - 1 / 2) = ((l : ℝ) / (q : ℝ)) ^ (τ - 1 / 2) * ((q : ℝ) * Ω) ^ (τ - 1 / 2) := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; field_simp [hq0.ne']
      rw [hsq_lΩ, hpow_lΩ] at hv_bd
      exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hv_bd hv_nn).trans_eq (by ring))
    · simp only [hcp, ↓reduceIte, mul_zero]
      have h1 : 0 ≤ twistedV_si q d l * (500 * (y / x) * x ^ (4 / 100 : ℝ)) := by positivity
      have h2 : 0 ≤ twistedV_si q d l * Real.sqrt (l : ℝ) * (C_big * η ^ (-(1 / 4 : ℝ)) * (X + Real.sqrt Ω * (y / x))) := by positivity
      have h3 : 0 ≤ twistedV_si q d l * ((l : ℝ) / (q : ℝ)) ^ (τ - 1 / 2) * (C_big * η ^ (-(1 / 4 : ℝ)) * ((q : ℝ) * Ω) ^ (τ - 1 / 2)) :=
        mul_nonneg (mul_nonneg hv_nn (Real.rpow_nonneg (by positivity) _))
          (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))
      linarith only [h1, h2, h3]
  have hv_eq : ∀ d l : ℕ, twistedV_si q d l =
      (letI := Classical.propDecidable
       let h := q / d
       if Squarefree (h / l) ∧ Nat.Coprime (h / l) l then
         ((d : ℝ) ^ (-(1 / 2 : ℝ))) *
           ((∑ d' ∈ l.divisors, (ArithmeticFunction.moebius (l / d') : ℝ) * (Nat.totient d' : ℝ)) / (Nat.totient h : ℝ)) *
           (∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ l), (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹)
       else 0) := fun d l => by
    unfold twistedV_si ApAllModuli.primCount ApAllModuli.Aql; dsimp only
    split_ifs
    · congr 1; refine Finset.prod_congr ?_ fun _ _ => rfl; ext p; simp
    · rfl
  have hsum_v : ∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV_si q d l ≤ x ^ (1 / 100 : ℝ) := by
    have h2 := hC12_raw x hx_e2 q hq1 hq_le_x; dsimp only at h2
    refine (le_of_eq (Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun l _ => ?_)).trans (h2.trans ?_)
    · rw [sub_self, Real.rpow_zero, mul_one, hv_eq d l]
    · rw [Real.rpow_def_of_pos hx_pos]; apply Real.exp_le_exp.mpr
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      have hX_C12 : (100 * C_12) ^ 2 ≤ X := ((le_max_left ..).trans (le_max_right ..)).trans hX_ge
      have hsq_ge : 100 * C_12 ≤ Real.sqrt X := by have := Real.sqrt_le_sqrt hX_C12; rwa [Real.sqrt_sq (by positivity)] at this
      have hdiv : C_12_raw * Real.sqrt X / Real.log X ≤ C_12 * Real.sqrt X :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.sqrt_nonneg _)) hlogX_pos.le).trans
          (div_le_self (by positivity) (by linarith only [hlogX_100]))
      nlinarith only [hdiv, hsq_ge, Real.mul_self_sqrt hX_pos.le, Real.sqrt_nonneg X, hC12_pos]
  have hsum_vsqrt : ∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV_si q d l * Real.sqrt (l : ℝ) ≤ C_v * Real.sqrt (q : ℝ) := by
    have h1 := hCv_raw q hq1; dsimp only at h1
    refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left (h1.trans (le_max_right 1 C_v_raw)) (Real.sqrt_nonneg _)).trans_eq (by ring))
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hv_eq d l, Real.sqrt_div (Nat.cast_nonneg l)]; field_simp [(Real.sqrt_pos.mpr hq0).ne']
  have hsum_vtau : ∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV_si q d l * ((l : ℝ) / (q : ℝ)) ^ (τ - 1 / 2) ≤
      Real.exp (C_tw * X ^ (1 - τ) / Real.log X) := by
    have h2 := hCtw_raw x hx_e2 q hq1 hq_le_x; dsimp only at h2
    refine (le_of_eq (Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun l _ => by rw [hv_eq d l])).trans ?_
    exact h2.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 1 C_tw_raw) (Real.rpow_nonneg hX_pos.le _)) hlogX_pos.le))
  set B_main : ℝ := Real.sqrt y * x ^ (-(1 / 4 : ℝ)) + (20 * x ^ (3 / 2 : ℝ) / y) ^ (τ - 1 / 2)
  have hB1_le : Real.sqrt y * x ^ (-(1 / 4 : ℝ)) ≤ B_main := le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) _)
  have hB2_le : (20 * x ^ (3 / 2 : ℝ) / y) ^ (τ - 1 / 2) ≤ B_main := le_add_of_nonneg_left (by positivity)
  have hB_nn : 0 ≤ B_main := le_trans (by positivity) hB1_le
  have hsqrtq_le : Real.sqrt (q : ℝ) ≤ Real.sqrt y * x ^ (-(1 / 4 : ℝ)) := by
    have h1 := Real.sqrt_le_sqrt hq_le_ratio
    rw [Real.sqrt_div hy0.le, Real.sqrt_eq_rpow (Real.sqrt x), Real.sqrt_eq_rpow x, ← Real.rpow_mul hx_pos.le,
      show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num, div_eq_mul_inv, ← Real.rpow_neg hx_pos.le] at h1
    exact h1
  have hsqrtqΩ_le : Real.sqrt (q : ℝ) * (Real.sqrt Ω * (y / x)) ≤ 5 * (Real.sqrt y * x ^ (-(1 / 4 : ℝ))) := by
    rw [← mul_assoc, ← Real.sqrt_mul hq0.le]
    have h1 := Real.sqrt_le_sqrt hqΩ_le
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 20), Real.sqrt_eq_rpow (x ^ (3 / 2 : ℝ)),
      ← Real.rpow_mul hx_pos.le, show (3 / 2 : ℝ) * (1 / 2) = 3 / 4 by norm_num] at h1
    have hsq20 : Real.sqrt 20 ≤ 5 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h2 := mul_le_mul_of_nonneg_right (h1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsq20 (Real.rpow_nonneg hx_pos.le _)) (Real.sqrt_nonneg _))) (by positivity : 0 ≤ y / x)
    refine h2.trans_eq ?_
    have hy_sq : y / Real.sqrt y = Real.sqrt y := by rw [div_eq_iff (Real.sqrt_pos.mpr hy0).ne', Real.mul_self_sqrt hy0.le]
    have hx_pow : x ^ (3 / 4 : ℝ) / x = x ^ (-(1 / 4 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hx_pos]; norm_num
    calc 5 * x ^ (3 / 4 : ℝ) / Real.sqrt y * (y / x) = 5 * (y / Real.sqrt y) * (x ^ (3 / 4 : ℝ) / x) := by ring
      _ = 5 * (Real.sqrt y * x ^ (-(1 / 4 : ℝ))) := by rw [hy_sq, hx_pow]; ring
  have hT1 : (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV_si q d l) * (500 * (y / x) * x ^ (4 / 100 : ℝ)) ≤ 500 * B_main := by
    have h1 := mul_le_mul_of_nonneg_right hsum_v (by positivity : 0 ≤ 500 * (y / x) * x ^ (4 / 100 : ℝ))
    have h2 : x ^ (1 / 100 : ℝ) * (500 * (y / x) * x ^ (4 / 100 : ℝ)) ≤ 500 * (Real.sqrt y * x ^ (-(1 / 4 : ℝ))) := by
      have hsqy : y = Real.sqrt y * Real.sqrt y := (Real.mul_self_sqrt hy0.le).symm
      have hsqy_le : Real.sqrt y ≤ x ^ (1 / 2 : ℝ) := by rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt hy_hi
      have h95 : x ^ (1 / 100 : ℝ) * x ^ (4 / 100 : ℝ) / x = x ^ (-(95 / 100 : ℝ)) := by
        rw [← Real.rpow_add hx_pos, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hx_pos]; norm_num
      have hcomb : x ^ (1 / 100 : ℝ) * (500 * (y / x) * x ^ (4 / 100 : ℝ)) = 500 * Real.sqrt y * (Real.sqrt y * x ^ (-(95 / 100 : ℝ))) := by
        calc x ^ (1 / 100 : ℝ) * (500 * (y / x) * x ^ (4 / 100 : ℝ))
            = 500 * (Real.sqrt y * Real.sqrt y) * (x ^ (1 / 100 : ℝ) * x ^ (4 / 100 : ℝ) / x) := by rw [← hsqy]; ring
          _ = 500 * Real.sqrt y * (Real.sqrt y * x ^ (-(95 / 100 : ℝ))) := by rw [h95]; ring
      rw [hcomb]
      have h3 : Real.sqrt y * x ^ (-(95 / 100 : ℝ)) ≤ x ^ (-(1 / 4 : ℝ)) :=
        (mul_le_mul_of_nonneg_right hsqy_le (Real.rpow_nonneg hx_pos.le _)).trans
          (by rw [← Real.rpow_add hx_pos]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
      exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by ring)
    exact h1.trans (h2.trans (by linarith only [hB1_le]))
  have hη_pow_le : η ^ (-(1 / 4 : ℝ)) ≤ X := by
    rw [Real.rpow_neg hη0.le, inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hη0 _)]
    have h1 := Real.rpow_le_rpow (by positivity) ((div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 400) hX_pos.le).trans hη_lo400) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h2 : X * (1 / X) ^ (1 / 4 : ℝ) = X ^ (3 / 4 : ℝ) := by
      rw [one_div, Real.inv_rpow hX_pos.le, ← Real.rpow_neg hX_pos.le, ← Real.rpow_one_add' hX_pos.le (by norm_num)]; norm_num
    exact (Real.one_le_rpow (by linarith only [hX_100]) (by norm_num : (0 : ℝ) ≤ 3 / 4)).trans (h2 ▸ mul_le_mul_of_nonneg_left h1 hX_pos.le)
  have hT2 : (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV_si q d l * Real.sqrt (l : ℝ)) *
        (C_big * η ^ (-(1 / 4 : ℝ)) * (X + Real.sqrt Ω * (y / x))) ≤ (6 * C_v * C_big) * X ^ 2 * B_main := by
    have h1 := mul_le_mul_of_nonneg_right hsum_vsqrt (by positivity : 0 ≤ C_big * η ^ (-(1 / 4 : ℝ)) * (X + Real.sqrt Ω * (y / x)))
    have h2 : Real.sqrt (q : ℝ) * (X + Real.sqrt Ω * (y / x)) ≤ 6 * X * B_main := by
      rw [mul_add]
      have ha : Real.sqrt (q : ℝ) * X ≤ X * B_main := (mul_le_mul_of_nonneg_right (hsqrtq_le.trans hB1_le) hX_pos.le).trans_eq (mul_comm _ _)
      have hb : Real.sqrt (q : ℝ) * (Real.sqrt Ω * (y / x)) ≤ 5 * X * B_main :=
        hsqrtqΩ_le.trans (by nlinarith only [hB1_le, hX_100, show 0 ≤ Real.sqrt y * x ^ (-(1 / 4 : ℝ)) by positivity])
      linarith only [ha, hb]
    calc _ ≤ (C_v * C_big * η ^ (-(1 / 4 : ℝ))) * (Real.sqrt (q : ℝ) * (X + Real.sqrt Ω * (y / x))) := h1.trans_eq (by ring)
      _ ≤ (C_v * C_big * X) * (6 * X * B_main) := mul_le_mul (mul_le_mul_of_nonneg_left hη_pow_le (by positivity)) h2 (by positivity) (by positivity)
      _ = (6 * C_v * C_big) * X ^ 2 * B_main := by ring
  have hT3 : (∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors, twistedV_si q d l * ((l : ℝ) / (q : ℝ)) ^ (τ - 1 / 2)) *
        (C_big * η ^ (-(1 / 4 : ℝ)) * ((q : ℝ) * Ω) ^ (τ - 1 / 2)) ≤
      C_big * X ^ 2 * Real.exp (C_tw * X ^ (1 - τ) / Real.log X) * B_main := by
    have hpow_le := Real.rpow_le_rpow (by positivity) hqΩ_le (by linarith : 0 ≤ τ - 1 / 2)
    have h1 := mul_le_mul hsum_vtau
      (mul_le_mul (mul_le_mul_of_nonneg_left hη_pow_le hC_big.le) (hpow_le.trans hB2_le) (Real.rpow_nonneg (by positivity) _) (by positivity))
      (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)) (Real.exp_pos _).le
    have hX_sq : X ≤ X ^ 2 := by nlinarith only [hX_100]
    exact h1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX_sq hC_big.le) (mul_nonneg (Real.exp_pos _).le hB_nn)).trans_eq' (by ring) |>.trans_eq (by ring))
  have hpref : Real.sqrt z2 / (2 * Real.pi) * z2 ^ η ≤ Real.sqrt x * Real.exp (2 * K_τ * X ^ (1 - τ) / Real.log X) := by
    have hsq_z2 : Real.sqrt z2 / (2 * Real.pi) ≤ Real.sqrt x := by
      have h1 : Real.sqrt z2 ≤ 2 * Real.sqrt x :=
        (Real.sqrt_le_sqrt (by linarith : z2 ≤ 4 * x)).trans_eq (by rw [Real.sqrt_mul (by norm_num)]; norm_num)
      exact ((div_le_div_of_nonneg_right h1 (by positivity)).trans (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0 : ℝ) < 2) (by linarith only [Real.pi_gt_three] : (2 : ℝ) ≤ 2 * Real.pi))).trans_eq (by ring)
    have hz2_pow : z2 ^ η ≤ Real.exp (2 * K_τ * X ^ (1 - τ) / Real.log X) := by
      rw [Real.rpow_def_of_pos hz2_pos]; apply Real.exp_le_exp.mpr
      have hlogz2 : Real.log z2 ≤ 2 * X := by
        have h1 := Real.log_le_log hz2_pos hz2_le; rw [Real.log_mul (by norm_num) hx_pos.ne'] at h1
        linarith only [h1, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3), hX_100]
      have hpow_mul : X * X ^ (-τ) = X ^ (1 - τ) := by
        rw [← Real.rpow_one_add' hX_pos.le (by linarith only [hτ1] : (1 : ℝ) + (-τ) ≠ 0), ← sub_eq_add_neg]
      calc Real.log z2 * η ≤ (2 * X) * (K_τ * X ^ (-τ) / Real.log X) := mul_le_mul_of_nonneg_right hlogz2 hη0.le
        _ = 2 * K_τ * (X * X ^ (-τ)) / Real.log X := by ring
        _ = 2 * K_τ * X ^ (1 - τ) / Real.log X := by rw [hpow_mul]
    exact mul_le_mul hsq_z2 hz2_pow (Real.rpow_nonneg hz2_pos.le _) (Real.sqrt_nonneg _)
  have habsorb : M_fac * X ^ 2 ≤ Real.exp (2 * X ^ (1 - τ) / Real.log X) := by
    have hlogX_le : Real.log X ≤ (4 / (1 - τ)) * X ^ ((1 - τ) / 4) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos ((1 - τ) / 4))
      rw [Real.log_rpow hX_pos] at h
      have hm := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4 / (1 - τ))
      have heq : 4 / (1 - τ) * (((1 - τ) / 4) * Real.log X) = Real.log X := by field_simp [h1m.ne']
      linarith only [hm, heq, show 0 ≤ 4 / (1 - τ) by positivity]
    have hX_lb : (max (|Real.log M_fac| + 1) (10 / (1 - τ))) ^ (4 / (1 - τ)) ≤ X :=
      ((le_max_right ..).trans (le_max_right ..)).trans hX_ge
    have hq4 : max (|Real.log M_fac| + 1) (10 / (1 - τ)) ≤ X ^ ((1 - τ) / 4) := by
      have h1 := Real.rpow_le_rpow (by positivity) hX_lb (by positivity : 0 ≤ (1 - τ) / 4)
      rwa [← Real.rpow_mul (by positivity), show (4 / (1 - τ)) * ((1 - τ) / 4) = 1 by field_simp [h1m.ne'], Real.rpow_one] at h1
    have hlogM_le : Real.log M_fac ≤ X ^ ((1 - τ) / 4) := (le_abs_self _).trans (by linarith only [le_max_left (|Real.log M_fac| + 1) (10 / (1 - τ)), hq4])
    have h10_le : 10 / (1 - τ) ≤ X ^ ((1 - τ) / 4) := (le_max_right ..).trans hq4
    have hsum_le : Real.log M_fac + 2 * Real.log X ≤ (9 / (1 - τ)) * X ^ ((1 - τ) / 4) := by
      have h1_inv : 1 ≤ 1 / (1 - τ) := (one_le_div h1m).mpr (by linarith only [hτ12])
      have : Real.log M_fac ≤ (1 / (1 - τ)) * X ^ ((1 - τ) / 4) :=
        hlogM_le.trans (le_mul_of_one_le_left (Real.rpow_nonneg hX_pos.le _) h1_inv)
      linarith only [hlogX_le, this, show (1 / (1 - τ)) * X ^ ((1 - τ) / 4) + 2 * ((4 / (1 - τ)) * X ^ ((1 - τ) / 4)) = (9 / (1 - τ)) * X ^ ((1 - τ) / 4) by ring]
    have hsq2 : X ^ ((1 - τ) / 4) * X ^ ((1 - τ) / 4) = X ^ ((1 - τ) / 2) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
    have hsq1 : X ^ ((1 - τ) / 2) * X ^ ((1 - τ) / 2) = X ^ (1 - τ) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
    have hdiv_ge : Real.log M_fac + 2 * Real.log X ≤ 2 * X ^ (1 - τ) / Real.log X := by
      rw [le_div_iff₀ hlogX_pos]
      have hmul1 : (Real.log M_fac + 2 * Real.log X) * Real.log X ≤ (36 / (1 - τ) ^ 2) * X ^ ((1 - τ) / 2) := by
        have hstep : (Real.log M_fac + 2 * Real.log X) * Real.log X ≤ ((9 / (1 - τ)) * X ^ ((1 - τ) / 4)) * ((4 / (1 - τ)) * X ^ ((1 - τ) / 4)) := by
          by_cases hnn : 0 ≤ Real.log M_fac + 2 * Real.log X
          · exact mul_le_mul hsum_le hlogX_le hlogX_pos.le (by positivity)
          · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hnn]) hlogX_pos.le).trans (by positivity)
        exact hstep.trans_eq (by rw [mul_mul_mul_comm, div_mul_div_comm, ← sq, hsq2]; norm_num)
      have h36 : 36 / (1 - τ) ^ 2 ≤ X ^ ((1 - τ) / 2) := by
        have h1 := mul_le_mul h10_le h10_le (by positivity) (Real.rpow_nonneg hX_pos.le _)
        rw [hsq2, div_mul_div_comm, ← sq, ← sq, show (10 : ℝ) ^ 2 = 100 by norm_num] at h1
        exact (div_le_div_of_nonneg_right (by norm_num : (36 : ℝ) ≤ 100) (sq_nonneg _)).trans h1
      have hmul2 := mul_le_mul_of_nonneg_right h36 (Real.rpow_nonneg hX_pos.le ((1 - τ) / 2))
      rw [hsq1] at hmul2; linarith only [hmul1, hmul2, Real.rpow_pos_of_pos hX_pos (1 - τ)]
    rw [← Real.exp_log (mul_pos hM_fac_pos (sq_pos_of_pos hX_pos)), Real.log_mul hM_fac_pos.ne' (sq_pos_of_pos hX_pos).ne', Real.log_pow]
    push_cast; exact Real.exp_le_exp.mpr hdiv_ge
  have hsum_all := hinner_le.trans (show _ ≤ M_fac * X ^ 2 * Real.exp (C_tw * X ^ (1 - τ) / Real.log X) * B_main by
    have hE1 : (1 : ℝ) ≤ Real.exp (C_tw * X ^ (1 - τ) / Real.log X) := Real.one_le_exp (by positivity)
    have hX2 : (1 : ℝ) ≤ X ^ 2 := by nlinarith only [hX_100]
    have h1 : 500 * B_main ≤ 500 * X ^ 2 * Real.exp (C_tw * X ^ (1 - τ) / Real.log X) * B_main := by
      have hXE : (1 : ℝ) ≤ X ^ 2 * Real.exp (C_tw * X ^ (1 - τ) / Real.log X) := one_le_mul_of_one_le_of_one_le hX2 hE1
      exact (le_mul_of_one_le_right (by positivity : 0 ≤ 500 * B_main) hXE).trans_eq (by ring)
    have h2 : (6 * C_v * C_big) * X ^ 2 * B_main ≤ (6 * C_v * C_big) * X ^ 2 * Real.exp (C_tw * X ^ (1 - τ) / Real.log X) * B_main :=
      (le_mul_of_one_le_right (by positivity : 0 ≤ (6 * C_v * C_big) * X ^ 2 * B_main) hE1).trans_eq (by ring)
    dsimp [M_fac]; linarith only [hT1, hT2, hT3, h1, h2])
  have hmul := mul_le_mul hpref (hsum_all.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right habsorb (Real.exp_pos _).le) hB_nn))
    (Finset.sum_nonneg fun d hd => Finset.sum_nonneg fun l hl => by
      have hd_dvd := Nat.dvd_of_mem_divisors hd
      have hh_pos := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) (Nat.pos_of_dvd_of_pos hd_dvd (by omega))
      have hl_pos := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hl) hh_pos
      refine mul_nonneg (mul_nonneg (twistedV_si_nonneg hl_pos) (Real.sqrt_nonneg _)) ?_
      split_ifs
      · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity)
      · exact le_rfl
      · exact le_rfl) (by positivity)
  refine hmul.trans_eq ?_
  dsimp [C]
  have hexp : Real.exp (2 * K_τ * X ^ (1 - τ) / Real.log X) *
      (Real.exp (2 * X ^ (1 - τ) / Real.log X) * Real.exp (C_tw * X ^ (1 - τ) / Real.log X)) =
      Real.exp ((2 * K_τ + C_tw + 2) * X ^ (1 - τ) / Real.log X) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc Real.sqrt x * Real.exp (2 * K_τ * X ^ (1 - τ) / Real.log X) *
        (Real.exp (2 * X ^ (1 - τ) / Real.log X) * Real.exp (C_tw * X ^ (1 - τ) / Real.log X) * B_main)
      = Real.sqrt x * (Real.exp (2 * K_τ * X ^ (1 - τ) / Real.log X) *
          (Real.exp (2 * X ^ (1 - τ) / Real.log X) * Real.exp (C_tw * X ^ (1 - τ) / Real.log X))) * B_main := by ring
    _ = Real.sqrt x * Real.exp ((2 * K_τ + C_tw + 2) * X ^ (1 - τ) / Real.log X) * B_main := by rw [hexp]

end MertensRH
