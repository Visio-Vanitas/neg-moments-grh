import MertensRH.MobiusSmoothIdentity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Author: Anon.
Finite smooth-number reciprocal square-root Euler product bound and uniform
quarter-power decay `(√d)⁻¹ ∏_{p ∈ S0} (1 - p^{-1/2})⁻¹ ≤ 12 d^{-1/4}` for
squarefree `d`.
-/
namespace MertensRH
open Finset

private lemma geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    (∑ e ∈ Finset.range (N + 1), r ^ e) ≤ (1 - r)⁻¹ := by
  have hpos : 0 < 1 - r := by linarith
  rw [← one_div, le_div_iff₀ hpos]
  have hmul : (∑ e ∈ Finset.range (N + 1), r ^ e) * (1 - r) = 1 - r ^ (N + 1) := by
    have := geom_sum_mul r (N + 1); linarith
  have hpow : 0 ≤ r ^ (N + 1) := pow_nonneg hr0 _
  linarith

/-- Finite smooth-number Euler product upper bound for `∑ k^{-1/2}`. -/
theorem sum_smoothSet_inv_sqrt_le_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (N : ℕ) :
    ∑ k ∈ smoothSet S N, (Real.sqrt (k : ℝ))⁻¹ ≤
      ∏ p ∈ S, (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hsub : smoothSet ∅ N ⊆ {1} := by
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkI, hemp⟩
      have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hkI).1; omega
      have hpf : k.primeFactors = ∅ := by
        ext q; simp only [Finset.notMem_empty, iff_false]
        exact fun hq => Finset.notMem_empty q (hemp q hq)
      rcases Nat.primeFactors_eq_empty.mp hpf with h0 | h1
      · exact absurd h0 hk0
      · exact Finset.mem_singleton.mpr h1
    calc
      ∑ k ∈ smoothSet ∅ N, (Real.sqrt (k : ℝ))⁻¹
          ≤ ∑ k ∈ ({1} : Finset ℕ), (Real.sqrt (k : ℝ))⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _)
      _ = 1 := by simp
      _ = ∏ p ∈ (∅ : Finset ℕ), (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := by simp
  | @insert p S hp_not ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    let split : ℕ → ℕ × ℕ := fun k => (k.factorization p, k / p ^ (k.factorization p))
    have hinj : Set.InjOn split (smoothSet (insert p S) N : Set ℕ) := by
      intro k1 _ k2 _ hpair
      have h1 : k1.factorization p = k2.factorization p := congrArg Prod.fst hpair
      have h2 : k1 / p ^ (k1.factorization p) = k2 / p ^ (k2.factorization p) :=
        congrArg Prod.snd hpair
      calc
        k1 = p ^ (k1.factorization p) * (k1 / p ^ (k1.factorization p)) :=
          (Nat.mul_div_cancel' (Nat.ordProj_dvd k1 p)).symm
        _ = p ^ (k1.factorization p) * (k2 / p ^ (k2.factorization p)) := by rw [h2]
        _ = p ^ (k2.factorization p) * (k2 / p ^ (k2.factorization p)) := by rw [h1]
        _ = k2 := Nat.mul_div_cancel' (Nat.ordProj_dvd k2 p)
    have himg_sub : (smoothSet (insert p S) N).image split ⊆
        Finset.range (N + 1) ×ˢ smoothSet S N := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      rcases Finset.mem_filter.mp hk with ⟨hkI, hks⟩
      rcases Finset.mem_Icc.mp hkI with ⟨hk1, hkN⟩
      have hk0 : k ≠ 0 := by omega
      let e := k.factorization p
      let k' := k / p ^ e
      have hpe_dvd : p ^ e ∣ k := Nat.ordProj_dvd k p
      have hkeq : p ^ e * k' = k := Nat.mul_div_cancel' hpe_dvd
      have he_le : e ≤ N := by
        have h1 : e < 2 ^ e := Nat.lt_two_pow_self
        have h2 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
        have h3 : p ^ e ≤ k := Nat.le_of_dvd (by omega) hpe_dvd
        omega
      have hk'1 : 1 ≤ k' := Nat.div_pos (Nat.le_of_dvd (by omega) hpe_dvd) (pow_pos hp.pos e)
      have hk'N : k' ≤ N := (Nat.div_le_self k _).trans hkN
      have hk'_notp : ¬(p ∣ k') := Nat.not_dvd_ordCompl hp hk0
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le he_le),
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk'1, hk'N⟩, ?_⟩⟩
      intro q hq
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hq_dvd : q ∣ k' := Nat.dvd_of_mem_primeFactors hq
      have hq_mem := hks q (Nat.mem_primeFactors.mpr
        ⟨hq_pr, hq_dvd.trans (hkeq ▸ dvd_mul_left k' (p ^ e)), hk0⟩)
      rcases Finset.mem_insert.mp hq_mem with rfl | hqS
      · exact absurd hq_dvd hk'_notp
      · exact hqS
    have hprod_le :
        ∑ k ∈ smoothSet (insert p S) N, (Real.sqrt (k : ℝ))⁻¹ ≤
        ∑ x ∈ Finset.range (N + 1) ×ˢ smoothSet S N,
          (Real.sqrt ((p ^ x.1 * x.2 : ℕ) : ℝ))⁻¹ := by
      calc
        ∑ k ∈ smoothSet (insert p S) N, (Real.sqrt (k : ℝ))⁻¹
            = ∑ k ∈ smoothSet (insert p S) N, (Real.sqrt ((p ^ (split k).1 * (split k).2 : ℕ) : ℝ))⁻¹ := by
              refine Finset.sum_congr rfl fun k _ => ?_
              dsimp [split]; rw [Nat.mul_div_cancel' (Nat.ordProj_dvd k p)]
        _ = ∑ x ∈ (smoothSet (insert p S) N).image split,
              (Real.sqrt ((p ^ x.1 * x.2 : ℕ) : ℝ))⁻¹ :=
          (Finset.sum_image (f := fun x : ℕ × ℕ => (Real.sqrt ((p ^ x.1 * x.2 : ℕ) : ℝ))⁻¹) hinj).symm
        _ ≤ ∑ x ∈ Finset.range (N + 1) ×ˢ smoothSet S N,
              (Real.sqrt ((p ^ x.1 * x.2 : ℕ) : ℝ))⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hsqrt_pow : ∀ e : ℕ, Real.sqrt ((p : ℝ) ^ e) = (Real.sqrt (p : ℝ)) ^ e := by
      intro e
      induction e with
      | zero => simp
      | succ e ih =>
        rw [pow_succ, Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg p) e), ih, pow_succ]
    have hsplit :
        ∑ x ∈ Finset.range (N + 1) ×ˢ smoothSet S N,
          (Real.sqrt ((p ^ x.1 * x.2 : ℕ) : ℝ))⁻¹ =
        (∑ e ∈ Finset.range (N + 1), ((Real.sqrt (p : ℝ))⁻¹) ^ e) *
        (∑ k' ∈ smoothSet S N, (Real.sqrt (k' : ℝ))⁻¹) := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg p) e),
        hsqrt_pow e, mul_inv, inv_pow]
    have hp_gt1 : (1 : ℝ) < Real.sqrt (p : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast hp.one_lt)
    have hr0 : 0 ≤ (Real.sqrt (p : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hr1 : (Real.sqrt (p : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
    rw [Finset.prod_insert hp_not]
    calc
      ∑ k ∈ smoothSet (insert p S) N, (Real.sqrt (k : ℝ))⁻¹
          ≤ (∑ e ∈ Finset.range (N + 1), ((Real.sqrt (p : ℝ))⁻¹) ^ e) *
            (∑ k' ∈ smoothSet S N, (Real.sqrt (k' : ℝ))⁻¹) := hsplit ▸ hprod_le
      _ ≤ (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ * ∏ q ∈ S, (1 - (Real.sqrt (q : ℝ))⁻¹)⁻¹ :=
        mul_le_mul (geom_sum_le_inv hr0 hr1 N) (ih hS')
          (Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _))
          (inv_nonneg.mpr (by linarith))

private lemma prime_quarter_euler_le {p : ℕ} (hp : p.Prime) :
    let u := Real.sqrt (Real.sqrt (p : ℝ))
    (u * (1 - (Real.sqrt (p : ℝ))⁻¹))⁻¹ ≤
      if p = 2 then 3 else if p = 3 then 2 else if p = 5 then 2 else 1 := by
  intro u
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hs_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hs_pos
  have hu2 : u ^ 2 = Real.sqrt (p : ℝ) := Real.sq_sqrt hs_pos.le
  have hu4 : (u ^ 2) ^ 2 = (p : ℝ) := by rw [hu2, Real.sq_sqrt hp0]
  have hs_gt1 : (1 : ℝ) < Real.sqrt (p : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast hp.one_lt)
  have hden_eq : u * (1 - (Real.sqrt (p : ℝ))⁻¹) = (u ^ 2 - 1) / u := by
    rw [← hu2]; field_simp [hu_pos.ne']
  by_cases h2 : p = 2
  · subst h2; simp only [ite_true]
    have hu4' : (u ^ 2) ^ 2 = (2 : ℝ) := by simpa using hu4
    rw [hden_eq, inv_div, div_le_iff₀ (by linarith [hu2, hs_gt1] : 0 < u ^ 2 - 1)]
    have hsq_gt : (141 / 100 : ℝ) < u ^ 2 := by
      by_contra hle
      have h1 : u ^ 2 ≤ 141 / 100 := le_of_not_gt hle
      have h2' : (u ^ 2) ^ 2 ≤ (141 / 100 : ℝ) ^ 2 := by nlinarith [hs_pos, hu2]
      norm_num at h2'; linarith
    have hu_lt : u < 12 / 10 := by
      by_contra hle
      have h1 : 12 / 10 ≤ u := le_of_not_gt hle
      have h2' : (12 / 10 : ℝ) ^ 2 ≤ u ^ 2 := by nlinarith [hu_pos]
      have h3' : ((12 / 10 : ℝ) ^ 2) ^ 2 ≤ (u ^ 2) ^ 2 := by nlinarith [hs_pos, hu2]
      norm_num at h3'; linarith
    nlinarith
  · simp only [h2, ite_false]
    by_cases h3 : p = 3
    · subst h3; simp only [ite_true]
      have hu4' : (u ^ 2) ^ 2 = (3 : ℝ) := by simpa using hu4
      rw [hden_eq, inv_div, div_le_iff₀ (by linarith [hu2, hs_gt1] : 0 < u ^ 2 - 1)]
      have hsq_gt : (173 / 100 : ℝ) < u ^ 2 := by
        by_contra hle
        have h1 : u ^ 2 ≤ 173 / 100 := le_of_not_gt hle
        have h2' : (u ^ 2) ^ 2 ≤ (173 / 100 : ℝ) ^ 2 := by nlinarith [hs_pos, hu2]
        norm_num at h2'; linarith
      have hu_lt : u < 132 / 100 := by
        by_contra hle
        have h1 : 132 / 100 ≤ u := le_of_not_gt hle
        have h2' : (132 / 100 : ℝ) ^ 2 ≤ u ^ 2 := by nlinarith [hu_pos]
        have h3' : ((132 / 100 : ℝ) ^ 2) ^ 2 ≤ (u ^ 2) ^ 2 := by nlinarith [hs_pos, hu2]
        norm_num at h3'; linarith
      nlinarith
    · simp only [h3, ite_false]
      by_cases h5 : p = 5
      · subst h5; simp only [ite_true]
        have hu4' : (u ^ 2) ^ 2 = (5 : ℝ) := by simpa using hu4
        rw [hden_eq, inv_div, div_le_iff₀ (by linarith [hu2, hs_gt1] : 0 < u ^ 2 - 1)]
        have hsq_gt : (223 / 100 : ℝ) < u ^ 2 := by
          by_contra hle
          have h1 : u ^ 2 ≤ 223 / 100 := le_of_not_gt hle
          have h2' : (u ^ 2) ^ 2 ≤ (223 / 100 : ℝ) ^ 2 := by nlinarith [hs_pos, hu2]
          norm_num at h2'; linarith
        have hu_lt : u < 15 / 10 := by
          by_contra hle
          have h1 : 15 / 10 ≤ u := le_of_not_gt hle
          have h2' : (15 / 10 : ℝ) ^ 2 ≤ u ^ 2 := by nlinarith [hu_pos]
          have h3' : ((15 / 10 : ℝ) ^ 2) ^ 2 ≤ (u ^ 2) ^ 2 := by nlinarith [hs_pos, hu2]
          norm_num at h3'; linarith
        nlinarith
      · simp only [h5, ite_false]
        have hp7 : 7 ≤ p := by
          have h2le := hp.two_le
          have hne4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
          have hne6 : p ≠ 6 := fun h => by subst h; exact absurd hp (by decide)
          omega
        have hp7r : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp7
        rw [hden_eq, inv_div, div_le_one (by linarith [hu2, hs_gt1] : 0 < u ^ 2 - 1)]
        have hu_ge : (162 / 100 : ℝ) ≤ u := by
          by_contra hlt
          have hlt' : u < 162 / 100 := lt_of_not_ge hlt
          have hu2_lt : u ^ 2 < (162 / 100 : ℝ) ^ 2 := by nlinarith [hu_pos]
          have hu4_lt : (u ^ 2) ^ 2 < ((162 / 100 : ℝ) ^ 2) ^ 2 := by nlinarith [hu2, hs_pos]
          have hnum : ((162 / 100 : ℝ) ^ 2) ^ 2 < 7 := by norm_num
          linarith
        nlinarith

/-- Uniform quarter-power decay bound for the smooth Euler product over prime divisors of
any squarefree `d ≥ 1`. -/
theorem inv_sqrt_mul_smooth_euler_le {d : ℕ} (hd : 1 ≤ d) (hsq : Squarefree d)
    {S0 : Finset ℕ} (hsub : S0 ⊆ d.primeFactors) :
    (Real.sqrt (d : ℝ))⁻¹ * ∏ p ∈ S0, (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ ≤
      12 * (d : ℝ) ^ (-(1 / 4 : ℝ)) := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd_prod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
    rw [Nat.cast_prod]
  have hsqrt_prod : Real.sqrt (d : ℝ) = ∏ p ∈ d.primeFactors, Real.sqrt (p : ℝ) := by
    rw [hd_prod, Real.sqrt_prod d.primeFactors (fun p _ => Nat.cast_nonneg p)]
  have hqtr_eq : (d : ℝ) ^ (1 / 4 : ℝ) = ∏ p ∈ d.primeFactors, Real.sqrt (Real.sqrt (p : ℝ)) := by
    have h1 : (d : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt (d : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hd_pos.le]; norm_num
    rw [h1, hsqrt_prod, Real.sqrt_prod d.primeFactors (fun p _ => Real.sqrt_nonneg _)]
  rw [Real.rpow_neg hd_pos.le (1 / 4), ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hd_pos _)]
  let f : ℕ → ℝ := fun p =>
    (Real.sqrt (Real.sqrt (p : ℝ)))⁻¹ *
      (if p ∈ S0 then (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ else 1)
  have hLHS :
      (Real.sqrt (d : ℝ))⁻¹ * (∏ p ∈ S0, (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹) * (d : ℝ) ^ (1 / 4 : ℝ) =
      ∏ p ∈ d.primeFactors, f p := by
    have hfilt : d.primeFactors.filter (fun p => p ∈ S0) = S0 := by
      ext p; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
    have hprod_ite : ∏ p ∈ S0, (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ =
        ∏ p ∈ d.primeFactors, (if p ∈ S0 then (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ else 1) := by
      rw [← Finset.prod_filter]; exact Finset.prod_congr hfilt.symm (fun _ _ => rfl)
    rw [hprod_ite, hsqrt_prod, hqtr_eq, ← Finset.prod_inv_distrib,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    have hu_pos : 0 < Real.sqrt (Real.sqrt (p : ℝ)) :=
      Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hp_pos)
    have hsq_u : Real.sqrt (p : ℝ) = Real.sqrt (Real.sqrt (p : ℝ)) * Real.sqrt (Real.sqrt (p : ℝ)) :=
      (Real.mul_self_sqrt (Real.sqrt_nonneg _)).symm
    dsimp [f]
    set x := if p ∈ S0 then (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ else 1
    set u := Real.sqrt (Real.sqrt (p : ℝ))
    have hinv_eq : (Real.sqrt (p : ℝ))⁻¹ = u⁻¹ * u⁻¹ := by rw [hsq_u, mul_inv]
    rw [hinv_eq]
    field_simp [hu_pos.ne']
  rw [hLHS]
  let g : ℕ → ℝ := fun p => if p = 2 then 3 else if p = 3 then 2 else if p = 5 then 2 else 1
  have hfg : ∀ p ∈ d.primeFactors, 0 ≤ f p ∧ f p ≤ g p := by
    intro p hp
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hu_pos : 0 < Real.sqrt (Real.sqrt (p : ℝ)) :=
      Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hp_pr.pos))
    have hs_gt1 : (1 : ℝ) < Real.sqrt (p : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast hp_pr.one_lt)
    dsimp [f, g]
    by_cases hpS : p ∈ S0
    · simp only [hpS, ↓reduceIte]
      refine ⟨mul_nonneg (inv_nonneg.mpr hu_pos.le)
        (inv_nonneg.mpr (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ hs_gt1).le)), ?_⟩
      rw [← mul_inv]; exact prime_quarter_euler_le hp_pr
    · simp only [hpS, ↓reduceIte, mul_one]
      refine ⟨inv_nonneg.mpr hu_pos.le, ?_⟩
      have h1 : (Real.sqrt (Real.sqrt (p : ℝ)))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hs_gt1.le)
      have hg1 : 1 ≤ if p = 2 then (3 : ℝ) else if p = 3 then 2 else if p = 5 then 2 else 1 := by
        split_ifs <;> norm_num
      exact h1.trans hg1
  calc
    ∏ p ∈ d.primeFactors, f p ≤ ∏ p ∈ d.primeFactors, g p :=
      Finset.prod_le_prod₀ (fun p hp => (hfg p hp).1) (fun p hp => (hfg p hp).2)
    _ ≤ ∏ p ∈ d.primeFactors ∪ ({2, 3, 5} : Finset ℕ), g p :=
      Finset.prod_le_prod_of_subset_of_one_le₀ Finset.subset_union_left
        (fun p _ => by dsimp [g]; split_ifs <;> norm_num)
        (fun p _ _ => by dsimp [g]; split_ifs <;> norm_num)
    _ = ∏ p ∈ ({2, 3, 5} : Finset ℕ), g p := by
      symm
      refine Finset.prod_subset Finset.subset_union_right ?_
      intro p _ hp_not
      have h2 : p ≠ 2 := fun h => hp_not (by simp [h])
      have h3 : p ≠ 3 := fun h => hp_not (by simp [h])
      have h5 : p ≠ 5 := fun h => hp_not (by simp [h])
      simp [g, h2, h3, h5]
    _ = 12 := by norm_num [g]

end MertensRH
