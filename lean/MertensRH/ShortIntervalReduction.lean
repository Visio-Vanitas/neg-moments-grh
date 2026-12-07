import MertensRH.ShortIntervalKernel
import MertensRH.EndToEndClosures

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Author: Anon.
GCD--Gauss divisor reduction and exact vertical contour shift for short-interval
exponential sums `T_g(x + y, α) - T_g(x, α)` in terms of `Kint` and primitive `L`-functions.
-/
namespace MertensRH
open MeasureTheory Complex Real Set Filter Finset
open scoped Topology

/-- Twisted rational-arc conductor weight matching `Conjectures.NegMoments.RationalArcTwistedWeight`. -/
noncomputable def twistedV_si (q d l : ℕ) : ℝ :=
  letI := Classical.propDecidable
  let h := q / d
  if Squarefree (h / l) ∧ Nat.Coprime (h / l) l then
    ((d : ℝ) ^ (-(1 / 2 : ℝ))) * (ApAllModuli.primCount l / (Nat.totient h : ℝ)) * ApAllModuli.Aql q l
  else 0

lemma twistedV_si_nonneg {q d l : ℕ} (hl : 1 ≤ l) : 0 ≤ twistedV_si q d l := by
  dsimp only [twistedV_si]
  split_ifs
  · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _)
      (div_nonneg (ApAllModuli.primCount_nonneg hl) (Nat.cast_nonneg _)))
      (ApAllModuli.Aql_pos q l).le
  · exact le_rfl

private lemma Aql_le_of_dvd_si {h q l : ℕ} (hhq : h ∣ q) (hq0 : q ≠ 0) :
    ApAllModuli.Aql h l ≤ ApAllModuli.Aql q l := by
  unfold ApAllModuli.Aql
  have hsub : h.primeFactors.filter (fun p => ¬ p ∣ l) ⊆ q.primeFactors.filter (fun p => ¬ p ∣ l) :=
    Finset.filter_subset_filter _ (Nat.primeFactors_mono hhq hq0)
  have hge1 : ∀ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ l), (1 : ℝ) ≤ (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := fun p hp => by
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
    have hsq_gt1 : 1 < Real.sqrt (p : ℝ) := by
      rw [Real.lt_sqrt (by norm_num)]; exact_mod_cast (show 1 < p by omega)
    have hinv_lt1 : (Real.sqrt (p : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsq_gt1
    exact (one_le_inv₀ (by linarith)).mpr (by linarith [inv_nonneg.mpr (Real.sqrt_nonneg (p : ℝ))])
  rw [← Finset.prod_sdiff hsub]
  have hprod_ge1 : 1 ≤ ∏ p ∈ (q.primeFactors.filter (fun p => ¬ p ∣ l)) \
      (h.primeFactors.filter (fun p => ¬ p ∣ l)), (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ :=
    Finset.prod_induction _ (fun y => 1 ≤ y) (fun _ _ ha hb => by nlinarith only [ha, hb]) le_rfl
      (fun p hp => hge1 p (Finset.mem_sdiff.mp hp).1)
  have hprod_nn : 0 ≤ ∏ p ∈ h.primeFactors.filter (fun p => ¬ p ∣ l), (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ :=
    Finset.prod_nonneg fun p hp => le_trans zero_le_one (hge1 p (hsub hp))
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hprod_ge1 hprod_nn

private lemma changeLevel_apply_coprime_si {l h : ℕ} [NeZero l] [NeZero h] (hlh : l ∣ h)
    (χ : DirichletCharacter ℂ l) (n : ℕ) (hcop : Nat.Coprime n h) :
    (DirichletCharacter.changeLevel hlh χ) (n : ZMod h) = χ (n : ZMod l) := by
  simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ hlh (Nat.isCoprime_iff_coprime.mpr hcop)

private lemma changeLevel_coprime_filter_si {d h q l : ℕ} [NeZero h] [NeZero q] [NeZero l]
    (hq_eq : d * h = q) (hlh : l ∣ h) (hlq : l ∣ q) (χ : DirichletCharacter ℂ l) (m : ℕ) :
    (if Nat.Coprime m d then (DirichletCharacter.changeLevel hlh χ) (m : ZMod h) else 0) =
      (DirichletCharacter.changeLevel hlq χ) (m : ZMod q) := by
  split_ifs with hmd
  · by_cases hmh : Nat.Coprime m h
    · rw [changeLevel_apply_coprime_si hlh χ m hmh,
        changeLevel_apply_coprime_si hlq χ m (hq_eq ▸ hmd.mul_right hmh)]
    · have hmq : ¬ Nat.Coprime m q := fun hc => hmh (hc.coprime_dvd_right (hq_eq ▸ dvd_mul_left h d))
      rw [MulChar.map_nonunit _ ((ZMod.isUnit_iff_coprime m h).not.mpr hmh),
        MulChar.map_nonunit _ ((ZMod.isUnit_iff_coprime m q).not.mpr hmq)]
  · have hmq : ¬ Nat.Coprime m q := fun hc => hmd (hc.coprime_dvd_right (hq_eq ▸ dvd_mul_right d h))
    rw [MulChar.map_nonunit _ ((ZMod.isUnit_iff_coprime m q).not.mpr hmq)]

private lemma norm_G_le_indicator_sqrt_si {h l : ℕ} [NeZero h] [NeZero l] {a : ℤ}
    (hl1 : 1 ≤ l) (hlh : l ∣ h) (hcop_a : Nat.Coprime a.natAbs h)
    (χ : DirichletCharacter ℂ l) (hprim : χ.IsPrimitive) :
    let e (u : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (u : ℂ))
    let G : ℂ := ∑ b ∈ (Finset.range h).filter (fun b => Nat.Coprime b h),
      e ((a : ℝ) * (b : ℝ) / (h : ℝ)) * star ((DirichletCharacter.changeLevel hlh χ) (b : ZMod h))
    ‖G‖ ≤ letI := Classical.propDecidable
      if Squarefree (h / l) ∧ Nat.Coprime (h / l) l then Real.sqrt (l : ℝ) else 0 := by
  intro e G
  obtain ⟨hG_eq, hτ_norm⟩ := (Conjectures.NegMoments.ImprimitiveGaussGcdSplit).1 h l a χ
    (DirichletCharacter.changeLevel hlh χ) hl1 hlh hcop_a hprim
    (fun n hn => changeLevel_apply_coprime_si hlh χ n hn)
  dsimp only at hG_eq hτ_norm
  dsimp only [G, e]
  rw [hG_eq, norm_mul, norm_mul, norm_mul, hτ_norm, Complex.norm_real, Real.norm_eq_abs, norm_star]
  split_ifs with hcond
  · have hμ1 : |(ArithmeticFunction.moebius (h / l) : ℝ)| ≤ 1 := by
      simpa [ApAllModuli.arithCoeff] using ApAllModuli.abs_arithCoeff_le_one false (h / l)
    have h1 : |(ArithmeticFunction.moebius (h / l) : ℝ)| * ‖χ ((h / l : ℕ) : ZMod l)‖ ≤ 1 :=
      (mul_le_mul hμ1 (χ.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    exact mul_le_of_le_one_left (Real.sqrt_nonneg (l : ℝ))
      ((mul_le_mul h1 (χ.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  · by_cases hsf : Squarefree (h / l)
    · have hnu : ¬ IsUnit ((h / l : ℕ) : ZMod l) :=
        (ZMod.isUnit_iff_coprime (h / l) l).not.mpr (fun hc => hcond ⟨hsf, hc⟩)
      rw [MulChar.map_nonunit χ hnu, norm_zero, mul_zero, zero_mul, zero_mul]
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; simp

private lemma short_interval_contour_shift_exact
    (hGRH : DirichletGRH) {N : ℕ} [NeZero N] (flag : Bool) (ψ : DirichletCharacter ℂ N)
    {x y β η : ℝ} {d : ℕ} (hx : 1 ≤ x) (hy : 0 < y) (hd : 1 ≤ d) (hη0 : 0 < η) (hη_hi : η ≤ 1 / 4) :
    let z1 : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
    let z2 : ℝ := (⌊x + y⌋₊ : ℝ) + 1 / 2
    Integrable (fun t : ℝ =>
        (((z2 / (d : ℝ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t)) *
          Kint z1 z2 β (SingleModulusHybrid.lineS η t) *
          ApAllModuli.Fg flag ψ (SingleModulusHybrid.lineS η t)) ∧
    ((∑ m ∈ Finset.Icc 1 (⌊x + y⌋₊ / d),
        ((ApAllModuli.arithCoeff flag m : ℝ) : ℂ) * ψ (m : ZMod N) *
          Complex.exp (2 * Real.pi * Complex.I * (((d * m : ℕ) : ℝ) * β : ℝ))) -
     (∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / d),
        ((ApAllModuli.arithCoeff flag m : ℝ) : ℂ) * ψ (m : ZMod N) *
          Complex.exp (2 * Real.pi * Complex.I * (((d * m : ℕ) : ℝ) * β : ℝ)))) =
      (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ,
        (((z2 / (d : ℝ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t)) *
          Kint z1 z2 β (SingleModulusHybrid.lineS η t) *
          ApAllModuli.Fg flag ψ (SingleModulusHybrid.lineS η t) := by
  intro z1 z2
  obtain ⟨hint2, heq2⟩ := ExpsumKernel.oscillatory_contour_shift_exact hGRH flag ψ (x := x + y) (β := β) (by linarith) hd hη0 hη_hi
  obtain ⟨hint1, heq1⟩ := ExpsumKernel.oscillatory_contour_shift_exact hGRH flag ψ (x := x) (β := β) hx hd hη0 hη_hi
  have hz1_pos : 0 < z1 := by
    have : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by norm_num; exact hx)
    dsimp [z1]; linarith
  have hz2_pos : 0 < z2 := by
    have : (1 : ℝ) ≤ (⌊x + y⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by norm_num; linarith)
    dsimp [z2]; linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hident : ∀ t : ℝ,
      (((z2 / (d : ℝ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t)) *
        Kint z1 z2 β (SingleModulusHybrid.lineS η t) *
        ApAllModuli.Fg flag ψ (SingleModulusHybrid.lineS η t) =
      (((z2 / (d : ℝ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t)) *
        ExpsumKernel.Kω (4 * z2) (2 * Real.pi * β * z2) (SingleModulusHybrid.lineS η t) *
        ApAllModuli.Fg flag ψ (SingleModulusHybrid.lineS η t) -
      (((z1 / (d : ℝ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t)) *
        ExpsumKernel.Kω (4 * z1) (2 * Real.pi * β * z1) (SingleModulusHybrid.lineS η t) *
        ApAllModuli.Fg flag ψ (SingleModulusHybrid.lineS η t) := fun t => by
    have hpow : (((z1 / (d : ℝ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t)) =
        (((z2 / (d : ℝ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t)) *
          (((z1 / z2 : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t)) := by
      have hmul : z1 / (d : ℝ) = (z2 / (d : ℝ)) * (z1 / z2) := by field_simp [hd0.ne', hz2_pos.ne']
      rw [hmul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (div_pos hz2_pos hd0).le (div_pos hz1_pos hz2_pos).le]
    unfold Kint; rw [hpow]; ring
  have hint_diff : Integrable (fun t : ℝ =>
      (((z2 / (d : ℝ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t)) *
        Kint z1 z2 β (SingleModulusHybrid.lineS η t) *
        ApAllModuli.Fg flag ψ (SingleModulusHybrid.lineS η t)) :=
    (hint2.sub hint1).congr (Filter.Eventually.of_forall fun t => (hident t).symm)
  refine ⟨hint_diff, ?_⟩
  rw [heq2, heq1, ← mul_sub, ← MeasureTheory.integral_sub hint2 hint1]
  congr 1; exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => (hident t).symm)

/-- Divisor-and-conductor reduction for the short-interval exponential sum difference
`T_g(x + y, α) - T_g(x, α)` around any reduced rational approximation `a / q`. -/
theorem short_interval_divisor_reduction
    (hGRH : DirichletGRH) (flag : Bool) {x y α η : ℝ} {q : ℕ} {a : ℤ}
    (hx : Real.exp 2 ≤ x) (hy : 0 < y) (hq : 1 ≤ q) (hcop : Nat.Coprime a.natAbs q)
    (hη0 : 0 < η) (hη_hi : η ≤ 1 / 4) :
    let β : ℝ := α - (a : ℝ) / (q : ℝ)
    let z1 : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
    let z2 : ℝ := (⌊x + y⌋₊ : ℝ) + 1 / 2
    ‖(∑ n ∈ Finset.Icc 1 ⌊x + y⌋₊,
        ((ApAllModuli.arithCoeff flag n : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))) -
     (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ((ApAllModuli.arithCoeff flag n : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ)))‖ ≤
      (Real.sqrt z2 / (2 * Real.pi)) * z2 ^ η *
        ∑ d ∈ q.divisors, ∑ l ∈ (q / d).divisors,
          twistedV_si q d l * Real.sqrt (l : ℝ) *
            (if hl0 : l ≠ 0 then
              haveI : NeZero l := ⟨hl0⟩
              if 0 < (ApAllModuli.primSet l).card then
                (1 / ((ApAllModuli.primSet l).card : ℝ)) *
                  ∑ χ ∈ ApAllModuli.primSet l,
                    ∫ t : ℝ, ‖Kint z1 z2 β (SingleModulusHybrid.lineS η t)‖ *
                      ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖
              else 0
            else 0) := by
  intro β z1 z2
  have hx1 : (1 : ℝ) ≤ x := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)).trans hx
  have hz2_pos : 0 < z2 := by
    have : (1 : ℝ) ≤ (⌊x + y⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by norm_num; linarith)
    dsimp [z2]; linarith
  have hq_ne0 : q ≠ 0 := by omega
  have : NeZero q := ⟨hq_ne0⟩
  let e (u : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (u : ℂ))
  let w (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * β : ℝ) : ℂ))
  have hsplit_exp : ∀ N : ℕ, (∑ n ∈ Finset.Icc 1 N,
      ((ApAllModuli.arithCoeff flag n : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))) =
      ∑ n ∈ Finset.Icc 1 N,
        ((ApAllModuli.arithCoeff flag n : ℝ) : ℂ) * e ((a : ℝ) * (n : ℝ) / (q : ℝ)) * w n := fun N => by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_assoc (((ApAllModuli.arithCoeff flag n : ℝ) : ℂ))]; congr 1
    dsimp only [e, w, β]; rw [← Complex.exp_add]; congr 1
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq_ne0
    have hreal : (a : ℝ) * (n : ℝ) / (q : ℝ) + (n : ℝ) * (α - (a : ℝ) / (q : ℝ)) = (n : ℝ) * α := by
      field_simp [hq0]; ring
    rw [← mul_add, ← Complex.ofReal_add, hreal]
  rw [hsplit_exp ⌊x + y⌋₊, hsplit_exp ⌊x⌋₊]
  let Gfun (h : ℕ) (ψ : DirichletCharacter ℂ h) : ℂ :=
    ∑ b ∈ (Finset.range h).filter (fun b => Nat.Coprime b h),
      e ((a : ℝ) * (b : ℝ) / (h : ℝ)) * star (ψ (b : ZMod h))
  let innerSum (N d : ℕ) (ψ : DirichletCharacter ℂ (q / d)) : ℂ :=
    if flag then
      ∑ m ∈ Finset.Icc 1 (N / d), ((ApAllModuli.arithCoeff true m : ℝ) : ℂ) * ψ (m : ZMod (q / d)) * w (d * m)
    else
      ∑ m ∈ (Finset.Icc 1 (N / d)).filter (fun m => Nat.Coprime m d),
        ((ApAllModuli.arithCoeff false m : ℝ) : ℂ) * ψ (m : ZMod (q / d)) * w (d * m)
  have hgcd_eq : ∀ N : ℕ, (∑ n ∈ Finset.Icc 1 N,
      ((ApAllModuli.arithCoeff flag n : ℝ) : ℂ) * e ((a : ℝ) * (n : ℝ) / (q : ℝ)) * w n) =
      ∑ d ∈ q.divisors, (((ApAllModuli.arithCoeff flag d : ℝ) : ℂ) / (Nat.totient (q / d) : ℂ)) *
        ∑ ψ : DirichletCharacter ℂ (q / d), Gfun (q / d) ψ * innerSum N d ψ := fun N => by
    have hgcd := (Conjectures.NegMoments.ImprimitiveGaussGcdSplit).2 q a w N hq hcop
    dsimp only at hgcd
    cases flag
    · simpa only [ApAllModuli.arithCoeff, innerSum, Gfun, e, Bool.false_eq_true, ↓reduceIte] using hgcd.1
    · simpa only [ApAllModuli.arithCoeff, innerSum, Gfun, e, ↓reduceIte] using hgcd.2
  rw [hgcd_eq ⌊x + y⌋₊, hgcd_eq ⌊x⌋₊, ← Finset.sum_sub_distrib]
  have hsub_d : ∀ d ∈ q.divisors,
      (((ApAllModuli.arithCoeff flag d : ℝ) : ℂ) / (Nat.totient (q / d) : ℂ)) *
          ∑ ψ : DirichletCharacter ℂ (q / d), Gfun (q / d) ψ * innerSum ⌊x + y⌋₊ d ψ -
      (((ApAllModuli.arithCoeff flag d : ℝ) : ℂ) / (Nat.totient (q / d) : ℂ)) *
          ∑ ψ : DirichletCharacter ℂ (q / d), Gfun (q / d) ψ * innerSum ⌊x⌋₊ d ψ =
      (((ApAllModuli.arithCoeff flag d : ℝ) : ℂ) / (Nat.totient (q / d) : ℂ)) *
        ∑ ψ : DirichletCharacter ℂ (q / d), Gfun (q / d) ψ * (innerSum ⌊x + y⌋₊ d ψ - innerSum ⌊x⌋₊ d ψ) := fun d _ => by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun ψ _ => (mul_sub _ _ _).symm
  rw [Finset.sum_congr rfl hsub_d]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd => ?_
  have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors hd
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd_pos
  set h := q / d
  have hdh_eq : d * h = q := Nat.mul_div_cancel' hd_dvd
  have hh_dvd : h ∣ q := hdh_eq ▸ dvd_mul_left h d
  have hh_pos : 0 < h := Nat.pos_of_dvd_of_pos hh_dvd (by omega)
  have : NeZero h := ⟨hh_pos.ne'⟩
  have hcop_ah : Nat.Coprime a.natAbs h := hcop.coprime_dvd_right hh_dvd
  have hφ_pos : (0 : ℝ) < (Nat.totient h : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hh_pos
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  have hcoef_le : |ApAllModuli.arithCoeff flag d| / (Nat.totient h : ℝ) ≤ 1 / (Nat.totient h : ℝ) :=
    div_le_div_of_nonneg_right (ApAllModuli.abs_arithCoeff_le_one flag d) hφ_pos.le
  rw [ApAllModuli.sum_all_eq_sum_divisors_prim (q := h)
    (F := fun ψ => Gfun h ψ * (innerSum ⌊x + y⌋₊ d ψ - innerSum ⌊x⌋₊ d ψ))]
  have hsum_norm : ‖∑ l ∈ h.divisors, if hlh : l ∣ h then
        ∑ χ ∈ ApAllModuli.primSet l, Gfun h (DirichletCharacter.changeLevel hlh χ) *
          (innerSum ⌊x + y⌋₊ d (DirichletCharacter.changeLevel hlh χ) -
           innerSum ⌊x⌋₊ d (DirichletCharacter.changeLevel hlh χ)) else 0‖ ≤
      ∑ l ∈ h.divisors, (Real.sqrt z2 / (2 * Real.pi)) * z2 ^ η *
        ((d : ℝ) ^ (-(1 / 2 : ℝ))) * ApAllModuli.Aql q l *
        (letI := Classical.propDecidable
          if Squarefree (h / l) ∧ Nat.Coprime (h / l) l then Real.sqrt (l : ℝ) else 0) *
        (if hl0 : l ≠ 0 then
          haveI : NeZero l := ⟨hl0⟩
          ∑ χ ∈ ApAllModuli.primSet l,
            ∫ t : ℝ, ‖Kint z1 z2 β (SingleModulusHybrid.lineS η t)‖ *
              ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖
        else 0) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
    have hlh : l ∣ h := Nat.dvd_of_mem_divisors hl
    have hlq : l ∣ q := hlh.trans hh_dvd
    have hl_pos : 0 < l := Nat.pos_of_dvd_of_pos hlh hh_pos
    have hl_ne0 : l ≠ 0 := hl_pos.ne'
    have : NeZero l := ⟨hl_ne0⟩
    simp only [hlh, eq_true hl_ne0, ↓reduceDIte]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun χ hχ => ?_
    have hprim : χ.IsPrimitive := by classical exact (Finset.mem_filter.mp hχ).2
    rw [norm_mul]
    have hG_bd := norm_G_le_indicator_sqrt_si hl_pos hlh hcop_ah χ hprim
    dsimp only at hG_bd
    have hinner_bd : ‖innerSum ⌊x + y⌋₊ d (DirichletCharacter.changeLevel hlh χ) -
          innerSum ⌊x⌋₊ d (DirichletCharacter.changeLevel hlh χ)‖ ≤
        (Real.sqrt z2 / (2 * Real.pi)) * z2 ^ η * ((d : ℝ) ^ (-(1 / 2 : ℝ))) * ApAllModuli.Aql q l *
          ∫ t : ℝ, ‖Kint z1 z2 β (SingleModulusHybrid.lineS η t)‖ *
            ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖ := by
      have hfactor_z : ∀ t : ℝ, ‖(((z2 / (d : ℝ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t))‖ ≤
          Real.sqrt z2 * z2 ^ η * ((d : ℝ) ^ (-(1 / 2 : ℝ))) := fun t => by
        have hzd0 : 0 < z2 / (d : ℝ) := div_pos hz2_pos hd0
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hzd0]
        have hre : (SingleModulusHybrid.lineS η t).re = 1 / 2 + η := by simp [SingleModulusHybrid.lineS]
        rw [hre, Real.div_rpow hz2_pos.le hd0.le, Real.rpow_add hz2_pos, Real.rpow_add hd0,
          ← Real.sqrt_eq_rpow, div_eq_mul_inv, mul_inv, ← Real.rpow_neg hd0.le]
        have hd_neg_le : ((d : ℝ) ^ η)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (Real.one_le_rpow (by exact_mod_cast hd_pos) hη0.le)
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd_neg_le (Real.rpow_nonneg hd0.le _))
          (by positivity)).trans_eq (by ring)
      have hne1_line : ∀ t : ℝ, SingleModulusHybrid.lineS η t ≠ 1 := fun t h1 => by
        have := congrArg Complex.re h1; simp [SingleModulusHybrid.lineS] at this; linarith
      have hint_χ : Integrable (fun t : ℝ =>
          ‖Kint z1 z2 β (SingleModulusHybrid.lineS η t)‖ *
            ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) := by
        have hcs_χ := (short_interval_contour_shift_exact hGRH flag χ (β := β) hx1 hy hd_pos hη0 hη_hi).1
        have hzd0 : 0 < z2 / (d : ℝ) := div_pos hz2_pos hd0
        have hpos_c : 0 < (z2 / (d : ℝ)) ^ (1 / 2 + η) := Real.rpow_pos_of_pos hzd0 _
        have heq_f : (fun t : ℝ => ‖Kint z1 z2 β (SingleModulusHybrid.lineS η t)‖ *
            ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) =
            fun t : ℝ => ((z2 / (d : ℝ)) ^ (1 / 2 + η))⁻¹ *
              ‖(((z2 / (d : ℝ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t)) *
                Kint z1 z2 β (SingleModulusHybrid.lineS η t) *
                ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖ := by
          ext t
          have hpow_c : ‖(((z2 / (d : ℝ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t))‖ =
              (z2 / (d : ℝ)) ^ (1 / 2 + η) := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hzd0]; simp [SingleModulusHybrid.lineS]
          rw [norm_mul, norm_mul, hpow_c, ← mul_assoc, inv_mul_cancel_left₀ hpos_c.ne']
        rw [heq_f]; exact hcs_χ.norm.const_mul _
      cases flag
      · let ψq := DirichletCharacter.changeLevel hlq χ
        have hsum_eq : ∀ N : ℕ, innerSum N d (DirichletCharacter.changeLevel hlh χ) =
            ∑ m ∈ Finset.Icc 1 (N / d),
              ((ApAllModuli.arithCoeff false m : ℝ) : ℂ) * ψq (m : ZMod q) * w (d * m) := fun N => by
          change (∑ m ∈ (Finset.Icc 1 (N / d)).filter (fun m => Nat.Coprime m d),
            ((ApAllModuli.arithCoeff false m : ℝ) : ℂ) * (DirichletCharacter.changeLevel hlh χ) (m : ZMod h) *
              w (d * m)) = _
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun m _ => ?_
          rw [← changeLevel_coprime_filter_si hdh_eq hlh hlq χ m]; split_ifs <;> simp
        rw [hsum_eq ⌊x + y⌋₊, hsum_eq ⌊x⌋₊]
        obtain ⟨hint_q, heq_q⟩ := short_interval_contour_shift_exact hGRH false ψq (β := β) hx1 hy hd_pos hη0 hη_hi
        rw [heq_q, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        have hint_le : ‖∫ t : ℝ, (((z2 / (d : ℝ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t)) *
            Kint z1 z2 β (SingleModulusHybrid.lineS η t) *
            ApAllModuli.Fg false ψq (SingleModulusHybrid.lineS η t)‖ ≤
            (Real.sqrt z2 * z2 ^ η * ((d : ℝ) ^ (-(1 / 2 : ℝ))) * ApAllModuli.Aql q l) *
              ∫ t : ℝ, ‖Kint z1 z2 β (SingleModulusHybrid.lineS η t)‖ *
                ‖ApAllModuli.Fg false χ (SingleModulusHybrid.lineS η t)‖ := by
          refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
          rw [← MeasureTheory.integral_const_mul]
          refine MeasureTheory.integral_mono hint_q.norm (hint_χ.const_mul _) fun t => ?_
          rw [norm_mul, norm_mul]
          have hch := ApAllModuli.Fg_changeLevel_norm_le hlq false χ
            (by simp [SingleModulusHybrid.lineS]; linarith) (Or.inr (hne1_line t))
          exact (mul_le_mul (mul_le_mul (hfactor_z t) le_rfl (norm_nonneg _) (by positivity)) hch
            (norm_nonneg _) (by positivity)).trans_eq (by ring)
        exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq (by ring)
      · let ψh := DirichletCharacter.changeLevel hlh χ
        obtain ⟨hint_h, heq_h⟩ := short_interval_contour_shift_exact hGRH true ψh (β := β) hx1 hy hd_pos hη0 hη_hi
        rw [show innerSum ⌊x + y⌋₊ d ψh - innerSum ⌊x⌋₊ d ψh = _ from heq_h,
          norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        have hAql_le : ApAllModuli.Aql h l ≤ ApAllModuli.Aql q l := Aql_le_of_dvd_si hh_dvd hq_ne0
        have hint_le : ‖∫ t : ℝ, (((z2 / (d : ℝ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t)) *
            Kint z1 z2 β (SingleModulusHybrid.lineS η t) *
            ApAllModuli.Fg true ψh (SingleModulusHybrid.lineS η t)‖ ≤
            (Real.sqrt z2 * z2 ^ η * ((d : ℝ) ^ (-(1 / 2 : ℝ))) * ApAllModuli.Aql q l) *
              ∫ t : ℝ, ‖Kint z1 z2 β (SingleModulusHybrid.lineS η t)‖ *
                ‖ApAllModuli.Fg true χ (SingleModulusHybrid.lineS η t)‖ := by
          refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
          rw [← MeasureTheory.integral_const_mul]
          refine MeasureTheory.integral_mono hint_h.norm (hint_χ.const_mul _) fun t => ?_
          rw [norm_mul, norm_mul]
          have hch := (ApAllModuli.Fg_changeLevel_norm_le hlh true χ
            (by simp [SingleModulusHybrid.lineS]; linarith) (Or.inr (hne1_line t))).trans
            (mul_le_mul_of_nonneg_right hAql_le (norm_nonneg _))
          exact (mul_le_mul (mul_le_mul (hfactor_z t) le_rfl (norm_nonneg _) (by positivity)) hch
            (norm_nonneg _) (by positivity)).trans_eq (by ring)
        exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq (by ring)
    have hG_nn : 0 ≤ (letI := Classical.propDecidable;
        if Squarefree (h / l) ∧ Nat.Coprime (h / l) l then Real.sqrt (l : ℝ) else 0) := by
      split_ifs <;> positivity
    exact (mul_le_mul hG_bd hinner_bd (norm_nonneg _) hG_nn).trans_eq (by ring)
  have hcomb := mul_le_mul hcoef_le hsum_norm (norm_nonneg _) (by positivity)
  refine hcomb.trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  have hlh : l ∣ h := Nat.dvd_of_mem_divisors hl
  have hl_pos : 0 < l := Nat.pos_of_dvd_of_pos hlh hh_pos
  have hl_ne0 : l ≠ 0 := hl_pos.ne'
  have : NeZero l := ⟨hl_ne0⟩
  simp only [eq_true hl_ne0, ↓reduceDIte]
  set S_int : ℝ := ∑ χ ∈ ApAllModuli.primSet l,
    ∫ t : ℝ, ‖Kint z1 z2 β (SingleModulusHybrid.lineS η t)‖ *
      ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖
  by_cases hcard_pos : 0 < (ApAllModuli.primSet l).card
  · simp only [hcard_pos, ↓reduceIte]
    have hcard_r_pos : (0 : ℝ) < ((ApAllModuli.primSet l).card : ℝ) := by exact_mod_cast hcard_pos
    have hprim_eq : ApAllModuli.primCount l = ((ApAllModuli.primSet l).card : ℝ) :=
      (ApAllModuli.primSet_card_eq_primCount hl_pos).symm
    dsimp only [twistedV_si]; rw [hprim_eq]
    split_ifs
    · apply le_of_eq
      change (1 / (Nat.totient h : ℝ)) * (Real.sqrt z2 / (2 * Real.pi) * z2 ^ η * (d : ℝ) ^ (-(1 / 2 : ℝ)) *
          ApAllModuli.Aql q l * Real.sqrt (l : ℝ) * S_int) =
        Real.sqrt z2 / (2 * Real.pi) * z2 ^ η * ((d : ℝ) ^ (-(1 / 2 : ℝ)) *
          (((ApAllModuli.primSet l).card : ℝ) / (Nat.totient h : ℝ)) * ApAllModuli.Aql q l *
          Real.sqrt (l : ℝ) * (1 / ((ApAllModuli.primSet l).card : ℝ) * S_int))
      have hcard_mul : ((ApAllModuli.primSet l).card : ℝ) * (1 / ((ApAllModuli.primSet l).card : ℝ)) = 1 :=
        mul_one_div_cancel hcard_r_pos.ne'
      linear_combination (Real.sqrt z2 / (2 * Real.pi) * z2 ^ η * (d : ℝ) ^ (-(1 / 2 : ℝ)) *
        ApAllModuli.Aql q l * Real.sqrt (l : ℝ) * S_int / (Nat.totient h : ℝ)) * hcard_mul.symm
    · simp only [mul_zero, zero_mul, le_rfl]
  · have hS0 : S_int = 0 := by
      dsimp [S_int]; rw [Finset.card_eq_zero.mp (show (ApAllModuli.primSet l).card = 0 by omega), Finset.sum_empty]
    simp only [hcard_pos, ↓reduceIte, hS0, mul_zero, le_rfl]

end MertensRH
