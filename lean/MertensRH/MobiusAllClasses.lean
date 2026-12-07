import MertensRH.APDischarges
import MertensRH.MobiusSmoothEuler

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Author: Anon.
All-residue-class polylogarithmic progression bound for the Möbius function
(`q ≥ x^δ`, coprime and non-coprime classes alike) discharged directly from
`DirichletGRH`.
-/
namespace MertensRH
open Finset

/-- All-residue-class polylogarithmic bound for `μ` given unit-class and coarse inputs. -/
theorem z13_ap_mobius_all_classes_polylog
    (p : APCharacterPerronInputs (fun n => (ArithmeticFunction.moebius n : ℝ)))
    (coarse : APCoarsePerronInputs (fun n => (ArithmeticFunction.moebius n : ℝ)))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 3 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ q a : ℕ, x ^ δ ≤ (q : ℝ) →
        |apSum (fun n => (ArithmeticFunction.moebius n : ℝ)) x q a| ≤
          C * Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) := by
  obtain ⟨Cu, hCu, U, hU, hunit⟩ :=
    ap_unit_polylog _ p (δ / 2) (by linarith only [hδ])
  obtain ⟨K, hK, hcoarse⟩ := coarse.coarse_perron (δ / 10) (by linarith only [hδ])
  let C : ℝ := 12 * (Cu + U + K + 1)
  have hC : 0 < C := by dsimp [C]; linarith only [hCu, hU, hK]
  refine ⟨C, hC, max U (Real.exp 1), hU.trans (le_max_left _ _), ?_⟩
  intro x hx q a hxq
  have hxU : U ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := by linarith only [hU, hxU]
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hqreal : (0 : ℝ) < q := (Real.rpow_pos_of_pos hxpos δ).trans_le hxq
  have hq : 1 ≤ q := by
    have ht : 0 < q := by exact_mod_cast hqreal
    omega
  have hL : 1 ≤ (Real.log x) ^ (5 / 4 : ℝ) := by
    have hlog : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr
      ((le_max_right _ _).trans hx)
    simpa only [Real.one_rpow] using Real.rpow_le_rpow
      (by norm_num : (0 : ℝ) ≤ 1) hlog (by norm_num : (0 : ℝ) ≤ 5 / 4)
  have hS : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  let d := Nat.gcd a q
  have hd : 0 < d := Nat.gcd_pos_of_pos_right a (by omega)
  have hd1_nat : 1 ≤ d := hd
  have hdreal : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1_nat
  by_cases hsq : Squarefree d
  · let q' := q / d
    let S0 := d.primeFactors.filter (fun r => ¬(r ∣ q'))
    have hdq : d ∣ q := Nat.gcd_dvd_right a q
    have hq' : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd (by omega) hdq) hd
    have hqcast : ((q' : ℕ) : ℝ) = q / d := Nat.cast_div hdq hdreal.ne'
    obtain ⟨c_of, hc_cop, hsum_le⟩ := apSum_mobius_smooth_bound x q a hq hsq
    have hS0_prime : ∀ r ∈ S0, r.Prime := fun r hr =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
    have hsmooth_sum :
        (Real.sqrt (d : ℝ))⁻¹ * ∑ k ∈ smoothSet S0 ⌊x / (d : ℝ)⌋₊, (Real.sqrt (k : ℝ))⁻¹ ≤
          12 * (d : ℝ) ^ (-(1 / 4 : ℝ)) := by
      calc
        _ ≤ (Real.sqrt (d : ℝ))⁻¹ * ∏ r ∈ S0, (1 - (Real.sqrt (r : ℝ))⁻¹)⁻¹ :=
          mul_le_mul_of_nonneg_left (sum_smoothSet_inv_sqrt_le_prod S0 hS0_prime _)
            (inv_nonneg.mpr (Real.sqrt_nonneg _))
        _ ≤ 12 * (d : ℝ) ^ (-(1 / 4 : ℝ)) :=
          inv_sqrt_mul_smooth_euler_le hd1_nat hsq (Finset.filter_subset _ _)
    by_cases hdsmall : (d : ℝ) ≤ x ^ (δ / 2)
    · have hpow : x ^ δ = x ^ (δ / 2) * x ^ (δ / 2) := by
        rw [← Real.rpow_add hxpos]; congr 1; ring
      have hquot : x ^ (δ / 2) ≤ (q' : ℝ) := by
        rw [hqcast]
        apply (le_div_iff₀ hdreal).mpr
        calc
          x ^ (δ / 2) * d ≤ x ^ (δ / 2) * x ^ (δ / 2) :=
            mul_le_mul_of_nonneg_left hdsmall (Real.rpow_pos_of_pos hxpos _).le
          _ = x ^ δ := hpow.symm
          _ ≤ q := hxq
      have hterm : ∀ k ∈ smoothSet S0 ⌊x / (d : ℝ)⌋₊,
          |apSum (fun n => (ArithmeticFunction.moebius n : ℝ))
            (x / ((d : ℝ) * (k : ℝ))) q' (c_of k)| ≤
          (Cu + U) * Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) *
            (Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (k : ℝ))⁻¹ := by
        intro k hk
        have hkI := (Finset.mem_filter.mp hk).1
        have hk1_nat : 1 ≤ k := (Finset.mem_Icc.mp hkI).1
        have hkN : k ≤ ⌊x / (d : ℝ)⌋₊ := (Finset.mem_Icc.mp hkI).2
        have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1_nat
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1_nat
        let y := x / ((d : ℝ) * (k : ℝ))
        have hy1 : 1 ≤ y := by
          dsimp [y]; rw [one_le_div (mul_pos hdreal hkpos)]
          have hk_le : (k : ℝ) ≤ x / (d : ℝ) :=
            (Nat.cast_le.mpr hkN).trans (Nat.floor_le (div_nonneg hxpos.le hdreal.le))
          have := (le_div_iff₀ hdreal).mp hk_le
          linarith
        have hyx : y ≤ x := div_le_self hxpos.le (by nlinarith)
        have hsqrt_y : Real.sqrt y =
            Real.sqrt x * (Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (k : ℝ))⁻¹ := by
          dsimp [y]
          rw [Real.sqrt_div hxpos.le, Real.sqrt_mul hdreal.le, div_eq_mul_inv, mul_inv, mul_assoc]
        by_cases hyU : y ≤ U
        · have htriv : |apSum (fun n => (ArithmeticFunction.moebius n : ℝ)) y q' (c_of k)| ≤ y := by
            unfold apSum
            calc
              _ ≤ ∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n => n % q' = (c_of k) % q'),
                  |(ArithmeticFunction.moebius n : ℝ)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n => n % q' = (c_of k) % q'), (1 : ℝ) :=
                Finset.sum_le_sum fun n _ => p.coefficient_bound n
              _ ≤ (⌊y⌋₊ : ℝ) := by
                have := Finset.card_filter_le (Finset.Icc 1 ⌊y⌋₊) (fun n => n % q' = (c_of k) % q')
                simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
                exact_mod_cast this.trans (by simp)
              _ ≤ y := Nat.floor_le (zero_le_one.trans hy1)
          have h1 : y ≤ U * Real.sqrt y := by
            have := Real.one_le_sqrt.mpr hy1; nlinarith
          have h2 : U * Real.sqrt y ≤ (Cu + U) * Real.sqrt y * (Real.log x) ^ (5 / 4 : ℝ) := by
            have hsy0 : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
            have : U * Real.sqrt y ≤ (Cu + U) * Real.sqrt y :=
              mul_le_mul_of_nonneg_right (by linarith only [hCu]) hsy0
            exact this.trans (by simpa only [mul_one] using
              mul_le_mul_of_nonneg_left hL (mul_nonneg (by linarith only [hCu, hU]) hsy0))
          calc
            _ ≤ (Cu + U) * Real.sqrt y * (Real.log x) ^ (5 / 4 : ℝ) := (htriv.trans h1).trans h2
            _ = (Cu + U) * Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) *
                (Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (k : ℝ))⁻¹ := by rw [hsqrt_y]; ring
        · have hyU' : U ≤ y := (lt_of_not_ge hyU).le
          have hyq : y ^ (δ / 2) ≤ (q' : ℝ) :=
            (Real.rpow_le_rpow (zero_le_one.trans hy1) hyx (by linarith only [hδ])).trans hquot
          have hb := hunit y hyU' q' (c_of k) hyq (hc_cop k hk)
          have hlog_le : (Real.log y) ^ (5 / 4 : ℝ) ≤ (Real.log x) ^ (5 / 4 : ℝ) :=
            Real.rpow_le_rpow (Real.log_nonneg hy1)
              (Real.log_le_log (lt_of_lt_of_le zero_lt_one hy1) hyx) (by norm_num)
          calc
            _ ≤ Cu * Real.sqrt y * (Real.log y) ^ (5 / 4 : ℝ) := hb
            _ ≤ Cu * Real.sqrt y * (Real.log x) ^ (5 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_left hlog_le (mul_nonneg hCu.le (Real.sqrt_nonneg _))
            _ ≤ (Cu + U) * Real.sqrt y * (Real.log x) ^ (5 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by linarith only [hU]) (Real.sqrt_nonneg _))
                (zero_le_one.trans hL)
            _ = (Cu + U) * Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) *
                (Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (k : ℝ))⁻¹ := by rw [hsqrt_y]; ring
      have hd_qtr_le : (d : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg hdreal.le]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hd1 (by norm_num))
      have hfac0 : 0 ≤ (Cu + U) * Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) := by
        have : 0 ≤ Cu + U := by linarith only [hCu, hU]
        positivity
      calc
        |apSum (fun n => (ArithmeticFunction.moebius n : ℝ)) x q a|
            ≤ ∑ k ∈ smoothSet S0 ⌊x / (d : ℝ)⌋₊,
                ((Cu + U) * Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) *
                  (Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (k : ℝ))⁻¹) :=
          hsum_le.trans (Finset.sum_le_sum hterm)
        _ = (Cu + U) * Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) *
              ((Real.sqrt (d : ℝ))⁻¹ * ∑ k ∈ smoothSet S0 ⌊x / (d : ℝ)⌋₊, (Real.sqrt (k : ℝ))⁻¹) := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ (Cu + U) * Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) * (12 * (d : ℝ) ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left hsmooth_sum hfac0
        _ ≤ (Cu + U) * Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) * 12 :=
          mul_le_mul_of_nonneg_left (by linarith only [hd_qtr_le]) hfac0
        _ ≤ C * Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) := by
          have : 12 * (Cu + U) ≤ C := by dsimp [C]; linarith only [hK]
          have hSL : 0 ≤ Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) :=
            mul_nonneg hS (zero_le_one.trans hL)
          have := mul_le_mul_of_nonneg_right this hSL
          linarith
    · have hdlarge : x ^ (δ / 2) ≤ (d : ℝ) := (lt_of_not_ge hdsmall).le
      have hterm : ∀ k ∈ smoothSet S0 ⌊x / (d : ℝ)⌋₊,
          |apSum (fun n => (ArithmeticFunction.moebius n : ℝ))
            (x / ((d : ℝ) * (k : ℝ))) q' (c_of k)| ≤
          K * x ^ (1 / 2 + δ / 10) * (Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (k : ℝ))⁻¹ := by
        intro k hk
        have hkI := (Finset.mem_filter.mp hk).1
        have hk1_nat : 1 ≤ k := (Finset.mem_Icc.mp hkI).1
        have hkN : k ≤ ⌊x / (d : ℝ)⌋₊ := (Finset.mem_Icc.mp hkI).2
        have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1_nat
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1_nat
        let y := x / ((d : ℝ) * (k : ℝ))
        have hy1 : 1 ≤ y := by
          dsimp [y]; rw [one_le_div (mul_pos hdreal hkpos)]
          have hk_le : (k : ℝ) ≤ x / (d : ℝ) :=
            (Nat.cast_le.mpr hkN).trans (Nat.floor_le (div_nonneg hxpos.le hdreal.le))
          have := (le_div_iff₀ hdreal).mp hk_le
          linarith
        have hcb := hcoarse y hy1 q' (c_of k) hq' (hc_cop k hk)
        have hdk_le : ((d : ℝ) * (k : ℝ)) ^ (-(1 / 2 + δ / 10)) ≤
            (Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (k : ℝ))⁻¹ := by
          have hdk1 : 1 ≤ (d : ℝ) * (k : ℝ) := by nlinarith
          have hdk0 : 0 < (d : ℝ) * (k : ℝ) := lt_of_lt_of_le zero_lt_one hdk1
          calc
            ((d : ℝ) * (k : ℝ)) ^ (-(1 / 2 + δ / 10))
                ≤ ((d : ℝ) * (k : ℝ)) ^ (-(1 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hdk1 (by linarith only [hδ])
            _ = (((d : ℝ) * (k : ℝ)) ^ (1 / 2 : ℝ))⁻¹ := Real.rpow_neg hdk0.le (1 / 2)
            _ = (Real.sqrt ((d : ℝ) * (k : ℝ)))⁻¹ := by rw [← Real.sqrt_eq_rpow]
            _ = (Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (k : ℝ))⁻¹ := by
              rw [Real.sqrt_mul hdreal.le, mul_inv]
        have hy_rpow : y ^ (1 / 2 + δ / 10) =
            x ^ (1 / 2 + δ / 10) * ((d : ℝ) * (k : ℝ)) ^ (-(1 / 2 + δ / 10)) := by
          dsimp [y]
          rw [Real.div_rpow hxpos.le (mul_pos hdreal hkpos).le, div_eq_mul_inv,
            ← Real.rpow_neg (mul_pos hdreal hkpos).le]
        calc
          _ ≤ K * (x ^ (1 / 2 + δ / 10) * ((d : ℝ) * (k : ℝ)) ^ (-(1 / 2 + δ / 10))) := by
            rw [← hy_rpow]; exact hcb
          _ ≤ K * (x ^ (1 / 2 + δ / 10) * ((Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (k : ℝ))⁻¹)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hdk_le (Real.rpow_pos_of_pos hxpos _).le) hK
          _ = _ := by ring
      have hd_qtr : (d : ℝ) ^ (-(1 / 4 : ℝ)) ≤ x ^ (-(δ / 8)) := by
        calc
          (d : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (x ^ (δ / 2)) ^ (-(1 / 4 : ℝ)) := by
            rw [Real.rpow_neg hdreal.le, Real.rpow_neg (Real.rpow_pos_of_pos hxpos _).le]
            exact inv_anti₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hxpos _) _)
              (Real.rpow_le_rpow (Real.rpow_pos_of_pos hxpos _).le hdlarge (by norm_num))
          _ = x ^ (-(δ / 8)) := by rw [← Real.rpow_mul hxpos.le]; congr 1; ring
      have hpow_le : x ^ (1 / 2 + δ / 10) * x ^ (-(δ / 8)) ≤ Real.sqrt x := by
        rw [← Real.rpow_add hxpos, Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hδ])
      have hKx0 : 0 ≤ K * x ^ (1 / 2 + δ / 10) :=
        mul_nonneg hK (Real.rpow_pos_of_pos hxpos _).le
      calc
        |apSum (fun n => (ArithmeticFunction.moebius n : ℝ)) x q a|
            ≤ ∑ k ∈ smoothSet S0 ⌊x / (d : ℝ)⌋₊,
                (K * x ^ (1 / 2 + δ / 10) * (Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (k : ℝ))⁻¹) :=
          hsum_le.trans (Finset.sum_le_sum hterm)
        _ = K * x ^ (1 / 2 + δ / 10) *
              ((Real.sqrt (d : ℝ))⁻¹ * ∑ k ∈ smoothSet S0 ⌊x / (d : ℝ)⌋₊, (Real.sqrt (k : ℝ))⁻¹) := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ K * x ^ (1 / 2 + δ / 10) * (12 * (d : ℝ) ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left hsmooth_sum hKx0
        _ ≤ K * x ^ (1 / 2 + δ / 10) * (12 * x ^ (-(δ / 8))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd_qtr (by norm_num)) hKx0
        _ = 12 * K * (x ^ (1 / 2 + δ / 10) * x ^ (-(δ / 8))) := by ring
        _ ≤ 12 * K * Real.sqrt x := mul_le_mul_of_nonneg_left hpow_le (by linarith only [hK])
        _ ≤ 12 * K * (Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith only [hK])
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hL hS
        _ ≤ C * Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) := by
          have : 12 * K ≤ C := by dsimp [C]; linarith only [hCu, hU]
          have hSL : 0 ≤ Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) :=
            mul_nonneg hS (zero_le_one.trans hL)
          have := mul_le_mul_of_nonneg_right this hSL
          linarith
  · have hzero : apSum (fun n => (ArithmeticFunction.moebius n : ℝ)) x q a = 0 := by
      unfold apSum
      refine Finset.sum_eq_zero fun n hn => ?_
      have hmod : Nat.ModEq q n a := (Finset.mem_filter.mp hn).2
      have hdn : d ∣ n := (hmod.dvd_iff (Nat.gcd_dvd_right a q)).mpr (Nat.gcd_dvd_left a q)
      have hnsq_n : ¬Squarefree n := fun hsq_n => hsq (hsq_n.squarefree_of_dvd hdn)
      simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq_n]
    rw [hzero, abs_zero]
    exact mul_nonneg (mul_nonneg hC.le hS) (zero_le_one.trans hL)

/-- Theorem 1.5 (Dirichlet GRH): polylogarithmic bound `O_δ(√x (log x)^{5/4})`
for `μ` on every residue class `a mod q` (coprime or non-coprime) with `q ≥ x^δ`. -/
theorem thm1_5_mobius_all_classes_polylog_grh (hGRH : DirichletGRH) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 3 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ q a : ℕ, x ^ δ ≤ (q : ℝ) →
        |apSum (fun n => (ArithmeticFunction.moebius n : ℝ)) x q a| ≤
          C * Real.sqrt x * (Real.log x) ^ (5 / 4 : ℝ) :=
  z13_ap_mobius_all_classes_polylog
    (mobius_apCharacterPerronInputs hGRH) (mobius_apCoarsePerronInputs hGRH) δ hδ

end MertensRH
