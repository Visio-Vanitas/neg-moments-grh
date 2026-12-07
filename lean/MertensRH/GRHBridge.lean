import MertensRH.EndToEndClosures

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Author: Anon.
Bridge from right-half-plane nonvanishing of Dirichlet `L`-functions
(matching the exported signature of `lsernau/grh-lean`) to `DirichletGRH` and
Mathlib's `RiemannHypothesis`, unifying all main closures under a single premise.
-/
namespace MertensRH

/-- Right-half-plane nonvanishing for all Dirichlet `L`-functions, matching the
exported statement of `lsernau/grh-lean` (`LFunction_ne_zero_of_half_lt_re`). -/
def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

private lemma neZero_conductor {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    NeZero χ.conductor :=
  ⟨fun h0 => NeZero.ne N (Nat.eq_zero_of_zero_dvd (h0 ▸ χ.conductor_dvd_level))⟩

private lemma gammaFactor_ne_zero_of_re_pos {N : ℕ} (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 0 < s.re) : DirichletCharacter.gammaFactor χ s ≠ 0 := by
  intro h0
  rcases χ.even_or_odd with heven | hodd
  · obtain ⟨n, hn⟩ := (DirichletCharacter.gammaFactor_eq_zero_iff_of_even heven).mp h0
    have hre : s.re = -(2 * (n : ℝ)) := by
      simpa using congrArg Complex.re hn
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · obtain ⟨n, hn⟩ := (DirichletCharacter.gammaFactor_eq_zero_iff_of_odd hodd).mp h0
    have hre : s.re + 1 = -(2 * (n : ℝ)) := by
      simpa using congrArg Complex.re hn
    linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma euler_factor_ne_zero_of_re_pos {M : ℕ} (χ : DirichletCharacter ℂ M)
    {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    (1 : ℂ) - χ (p : ZMod M) * (p : ℂ) ^ (-s) ≠ 0 := by
  intro h0
  have heq : χ (p : ZMod M) * (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h0).symm
  have hnorm_eq : ‖χ (p : ZMod M) * (p : ℂ) ^ (-s)‖ = 1 := by
    rw [heq, norm_one]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hcpow_norm : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos (-s), Complex.neg_re]
  have hcpow_lt : (p : ℝ) ^ (-s.re) < 1 := by
    rw [Real.rpow_neg hp_pos.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp_gt1 hs)
  have hχ_le : ‖χ (p : ZMod M)‖ ≤ 1 := χ.norm_le_one (p : ZMod M)
  have hprod_lt : ‖χ (p : ZMod M) * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, hcpow_norm]
    calc
      ‖χ (p : ZMod M)‖ * (p : ℝ) ^ (-s.re) ≤ 1 * (p : ℝ) ^ (-s.re) :=
        mul_le_mul_of_nonneg_right hχ_le (Real.rpow_nonneg hp_pos.le _)
      _ = (p : ℝ) ^ (-s.re) := one_mul _
      _ < 1 := hcpow_lt
  linarith

/-- Right-half-plane nonvanishing implies critical-strip `DirichletGRH` via
conductor reduction and the functional equation of primitive `L`-functions. -/
theorem dirichletGRH_of_nonvanishing_right (h : DirichletLNonvanishingRightOfHalf) :
    DirichletGRH := by
  intro N _ χ s hs0 hs1 hzero
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs_ne1 : s ≠ 1 := fun h1 => by rw [h1, Complex.one_re] at hs1; linarith
    have hs_ne0 : s ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hs0; linarith
    have : NeZero χ.conductor := neZero_conductor χ
    let χ₀ : DirichletCharacter ℂ χ.conductor := χ.primitiveCharacter
    have hprim : χ₀.IsPrimitive := χ.primitiveCharacter_isPrimitive
    have hfac := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level χ₀ (.inr hs_ne1)
    rw [χ.changeLevel_primitiveCharacter] at hfac
    have hprod_ne : (∏ p ∈ N.primeFactors, (1 - χ₀ (p : ZMod χ.conductor) * (p : ℂ) ^ (-s))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp =>
        euler_factor_ne_zero_of_re_pos χ₀ (Nat.prime_of_mem_primeFactors hp) hs0
    have hL0 : DirichletCharacter.LFunction χ₀ s = 0 := by
      have hmul : DirichletCharacter.LFunction χ₀ s *
          ∏ p ∈ N.primeFactors, (1 - χ₀ (p : ZMod χ.conductor) * (p : ℂ) ^ (-s)) = 0 := by
        rw [← hfac]; exact hzero
      exact (mul_eq_zero.mp hmul).resolve_right hprod_ne
    have hcomp0 : DirichletCharacter.completedLFunction χ₀ s = 0 := by
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ₀ s (.inl hs_ne0)] at hL0
      exact (div_eq_zero_iff.mp hL0).resolve_right (gammaFactor_ne_zero_of_re_pos χ₀ hs0)
    have hfe := hprim.completedLFunction_one_sub (1 - s)
    rw [sub_sub_cancel] at hfe
    have hM_ne : ((χ.conductor : ℂ) ^ ((1 - s) - 1 / 2)) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne χ.conductor)))
    have hroot_ne : DirichletCharacter.rootNumber χ₀ ≠ 0 :=
      DirichletCharacter.rootNumber_ne_zero hprim
    have hcomp_inv0 : DirichletCharacter.completedLFunction χ₀⁻¹ (1 - s) = 0 := by
      rw [hcomp0] at hfe
      exact (mul_eq_zero.mp hfe.symm).resolve_left (mul_ne_zero hM_ne hroot_ne)
    have h1s_re_gt : 1 / 2 < (1 - s).re := by simp [Complex.sub_re]; linarith
    have h1s_re_lt : (1 - s).re < 1 := by simp [Complex.sub_re]; linarith
    have h1s_ne0 : 1 - s ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0
      simp [Complex.sub_re] at this
      linarith
    have h1s_ne1 : 1 - s ≠ 1 := fun h1 => by
      have := congrArg Complex.re h1
      simp [Complex.sub_re] at this
      linarith
    have hL_inv0 : DirichletCharacter.LFunction χ₀⁻¹ (1 - s) = 0 := by
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ₀⁻¹ (1 - s) (.inl h1s_ne0),
        hcomp_inv0, zero_div]
    exact h χ.conductor χ₀⁻¹ (1 - s) h1s_re_gt (.inr h1s_ne1) hL_inv0
  · have hs_ne1 : s ≠ 1 := fun h1 => by rw [h1, Complex.one_re] at hs1; linarith
    exact h N χ s hgt (.inr hs_ne1) hzero

/-- `DirichletGRH` implies Mathlib's `RiemannHypothesis` via conductor `1`. -/
theorem dirichletGRH_implies_RH (hGRH : DirichletGRH) : RiemannHypothesis := by
  intro s hs hn _
  have hpos : 0 < s.re := lt_of_not_ge fun hle =>
    hn ((riemannZeta_eq_zero_iff_of_re_nonpos hle).mp hs)
  have hlt : s.re < 1 := lt_of_not_ge fun hle => riemannZeta_ne_zero_of_one_le_re hle hs
  exact hGRH 1 1 s hpos hlt (by simpa only [DirichletCharacter.LFunction_modOne_eq] using hs)

/-- Right-half-plane nonvanishing for Dirichlet `L`-functions implies `RiemannHypothesis`. -/
theorem riemannHypothesis_of_nonvanishing_right (h : DirichletLNonvanishingRightOfHalf) :
    RiemannHypothesis :=
  dirichletGRH_implies_RH (dirichletGRH_of_nonvanishing_right h)

/-- Theorem 1.1 under the unified `DirichletGRH` hypothesis. -/
theorem thm1_1_critical_endpoint_zeta_grh (hGRH : DirichletGRH) (c : ℝ) (hc : 0 < c) :
    ∃ c1 c2 T0 : ℝ, 0 < c1 ∧ 0 < c2 ∧ 10 ≤ T0 ∧
      ∀ T η : ℝ, T0 ≤ T → c / Real.log T ≤ η → η ≤ 1 / 4 →
        c1 * η ^ (-(1 / 4 : ℝ)) ≤
          (∫ t in Set.Icc T (2 * T),
            ‖riemannZeta ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I)‖ ^ (-(1 : ℝ))) / T ∧
        (∫ t in Set.Icc T (2 * T),
          ‖riemannZeta ((1 / 2 + η : ℝ) + (t : ℂ) * Complex.I)‖ ^ (-(1 : ℝ))) / T ≤
          c2 * η ^ (-(1 / 4 : ℝ)) :=
  thm1_1_critical_endpoint_zeta_rh (dirichletGRH_implies_RH hGRH) c hc

/-- Theorem 1.3 under the unified `DirichletGRH` hypothesis. -/
theorem thm1_3_mertens_liouville_grh (hGRH : DirichletGRH) :
    ∃ C K x0 : ℝ, 0 < C ∧ 0 < K ∧ Real.exp 2 ≤ x0 ∧
      ∀ x : ℝ, x0 ≤ x →
        |mertens x| ≤
          K * Real.sqrt x * Real.exp (C * Real.sqrt (Real.log x) / Real.log (Real.log x)) ∧
        |liouvilleSum x| ≤
          K * Real.sqrt x * Real.exp (C * Real.sqrt (Real.log x) / Real.log (Real.log x)) :=
  thm1_3_mertens_liouville_rh (dirichletGRH_implies_RH hGRH)

end MertensRH
