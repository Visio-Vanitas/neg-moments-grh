import MertensRH.SupercriticalZetaGW

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Author: Anon.
Prime-power splitting and elementary harmonic/prime-square sums for the conductor-one
residual Guinand--Weil cover on arbitrary short windows `[T, T + b]`.
-/
namespace MertensRH
open MeasureTheory Complex Real Set Filter Finset SingleModulusHybrid

/-- Telescoping bound `∑_{2 ≤ n ≤ N} 1 / n² ≤ 1`. -/
theorem sum_inv_sq_Icc_le_sc (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 := by
  by_cases hN2 : N < 2
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
  · have hN2' : 2 ≤ N := by omega
    clear hN2
    have htele : ∑ n ∈ Finset.Icc 2 N, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
        1 - 1 / (N : ℝ) := by
      induction N, hN2' using Nat.le_induction with
      | base => norm_num
      | succ m _hm ihm =>
        have hs : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hs, Finset.sum_insert (by simp), ihm]
        have hcast : ((m + 1 - 1 : ℕ) : ℝ) = (m : ℝ) := by simp
        rw [hcast]; push_cast; ring
    have hle : ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) ^ 2) ≤
        ∑ n ∈ Finset.Icc 2 N, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
      rw [hcast]
      have h1 : (1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) := by
        field_simp [show (n : ℝ) - 1 ≠ 0 by linarith [(show (2 : ℝ) ≤ n by exact_mod_cast hn2)], hn_pos.ne']
        ring
      rw [h1]
      exact one_div_le_one_div_of_le (mul_pos (by linarith [(show (2 : ℝ) ≤ n by exact_mod_cast hn2)]) hn_pos)
        (by nlinarith)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    linarith [htele, hle, div_pos one_pos hN_pos]

private lemma sum_inv_n_sqrt_Icc_le_sc (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤ 2 := by
  by_cases hN2 : N < 2
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
  · have hN2' : 2 ≤ N := by omega
    clear hN2
    have htele : ∑ n ∈ Finset.Icc 2 N, (2 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ))) =
        2 - 2 / Real.sqrt (N : ℝ) := by
      induction N, hN2' using Nat.le_induction with
      | base =>
        simp
        have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hs2]
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      | succ m _hm ihm =>
        have hs : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hs, Finset.sum_insert (by simp), ihm]
        have hcast : ((m + 1 - 1 : ℕ) : ℝ) = (m : ℝ) := by simp
        rw [hcast]; ring
    calc ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ))
        ≤ ∑ n ∈ Finset.Icc 2 N, (2 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ))) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
          have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
          have hnm0 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
          have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
          have hsnm : 0 < Real.sqrt ((n - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hnm0
          have hsn_le : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
            Real.sqrt_le_sqrt (by rw [hcast]; linarith)
          have hdiff : (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) *
              (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) = 1 := by
            have h1 := Real.mul_self_sqrt hn0.le
            have h2 : Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
              rw [Real.mul_self_sqrt hnm0.le, hcast]
            nlinarith
          have hpos_sum : 0 < Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ) := by positivity
          have hsub_eq : 1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ) =
              1 / (Real.sqrt (n : ℝ) * Real.sqrt ((n - 1 : ℕ) : ℝ) *
                (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ))) := by
            field_simp [hsn.ne', hsnm.ne', hpos_sum.ne']; linarith [hdiff]
          rw [hsub_eq, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hsq := Real.mul_self_sqrt hn0.le
          have h1 : Real.sqrt ((n - 1 : ℕ) : ℝ) * (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) ≤
              2 * (n : ℝ) := by nlinarith [hsn_le, hsq]
          nlinarith [mul_le_mul_of_nonneg_left h1 hsn.le]
      _ = 2 - 2 / Real.sqrt (N : ℝ) := htele
      _ ≤ 2 := by linarith [show (0 : ℝ) ≤ 2 / Real.sqrt (N : ℝ) by positivity]

/-- Bound on higher prime powers `p^k` (`k ≥ 3`) weighted by `Λ(n) / (log n * √n)`. -/
theorem sum_higher_primePow_le_sc (F : Finset ℕ) :
    ∑ n ∈ F.filter (fun n => 2 ≤ n ∧ IsPrimePow n ∧ ¬ n.Prime ∧ ∀ p ≤ n, p.Prime → n ≠ p ^ 2),
      (ArithmeticFunction.vonMangoldt n : ℝ) / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) ≤ 8 := by
  classical
  let A := F.filter (fun n => 2 ≤ n ∧ IsPrimePow n ∧ ¬ n.Prime ∧ ∀ p ≤ n, p.Prime → n ≠ p ^ 2)
  by_cases hAe : A = ∅
  · simp [A, hAe]
  have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAe
  let N := A.max' hAne
  have hrepr (n : ℕ) (hn : n ∈ A) :
      ∃ z : ℕ × ℕ, z ∈ (Finset.Icc 2 N).filter Nat.Prime ×ˢ Finset.range (N + 1) ∧
        z.1 ^ (z.2 + 3) = n := by
    obtain ⟨_, hn2, hpp, hnP, hnSq⟩ := Finset.mem_filter.mp hn
    obtain ⟨p, hpn, k, hkn, hp, _, hpk⟩ := (isPrimePow_nat_iff_bounded _).mp hpp
    have hk : 3 ≤ k := by
      by_contra hh
      have hk0 : k ≠ 0 := by intro h0; subst h0; simp at hpk; omega
      have hk1 : k ≠ 1 := by intro h1; subst h1; simp at hpk; exact hnP (hpk ▸ hp)
      have hk2 : k ≠ 2 := by intro h2; subst h2; exact hnSq p hpn hp hpk.symm
      omega
    have hnN : n ≤ N := Finset.le_max' A n hn
    refine ⟨(p, k - 3), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hpn.trans hnN⟩, hp⟩,
      Finset.mem_range.mpr (by omega)⟩, ?_⟩
    simpa [Nat.sub_add_cancel hk] using hpk
  choose g hg1 hg2 using hrepr
  let g' (n : ℕ) := if hn : n ∈ A then g n hn else (0, 0)
  have hmem {n : ℕ} (hn : n ∈ A) :
      g' n ∈ (Finset.Icc 2 N).filter Nat.Prime ×ˢ Finset.range (N + 1) := by simpa [g', hn] using hg1 n hn
  have hid {n : ℕ} (hn : n ∈ A) : (g' n).1 ^ ((g' n).2 + 3) = n := by simpa [g', hn] using hg2 n hn
  let G (z : ℕ × ℕ) : ℝ := (1 / ((z.1 : ℝ) * Real.sqrt (z.1 : ℝ))) * (3 / 4 : ℝ) ^ z.2
  have hterm (n : ℕ) (hn : n ∈ A) :
      (ArithmeticFunction.vonMangoldt n : ℝ) / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) ≤ G (g' n) := by
    have hpr : (g' n).1.Prime := (Finset.mem_filter.mp (Finset.mem_product.mp (hmem hn)).1).2
    have hp0 : (0 : ℝ) < (g' n).1 := by exact_mod_cast hpr.pos
    have hp2 : (2 : ℝ) ≤ (g' n).1 := by exact_mod_cast hpr.two_le
    have hn2 : 2 ≤ n := (Finset.mem_filter.mp hn).2.1
    have hl0 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hvm : ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) ≤ 1 :=
      div_le_one_of_le₀ ArithmeticFunction.vonMangoldt_le_log hl0.le
    have hsqrt_ge : ((g' n).1 : ℝ) * Real.sqrt ((g' n).1 : ℝ) * (4 / 3 : ℝ) ^ (g' n).2 ≤ Real.sqrt (n : ℝ) := by
      have hnc : (n : ℝ) = ((g' n).1 : ℝ) ^ ((g' n).2 + 3) := by exact_mod_cast (hid hn).symm
      have hrhs : Real.sqrt (n : ℝ) = ((g' n).1 : ℝ) * Real.sqrt ((g' n).1 : ℝ) * (Real.sqrt ((g' n).1 : ℝ)) ^ (g' n).2 := by
        rw [hnc, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
        have hexp : (((g' n).2 + 3 : ℕ) : ℝ) * (1 / 2) = (3 / 2 : ℝ) + ((g' n).2 : ℝ) * (1 / 2) := by
          push_cast; ring
        rw [hexp, Real.rpow_add hp0]
        have h32 : ((g' n).1 : ℝ) ^ (3 / 2 : ℝ) = ((g' n).1 : ℝ) * Real.sqrt ((g' n).1 : ℝ) := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp0, Real.rpow_one, Real.sqrt_eq_rpow]
        have hk2 : ((g' n).1 : ℝ) ^ (((g' n).2 : ℝ) * (1 / 2)) = (Real.sqrt ((g' n).1 : ℝ)) ^ (g' n).2 := by
          rw [mul_comm, Real.rpow_mul hp0.le, ← Real.sqrt_eq_rpow, Real.rpow_natCast]
        rw [h32, hk2]
      rw [hrhs]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (by norm_num)
      have h43 : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      exact h43.trans (Real.sqrt_le_sqrt hp2)
    have hdiv_le : 1 / Real.sqrt (n : ℝ) ≤ G (g' n) := by
      dsimp [G]
      rw [show (3 / 4 : ℝ) ^ (g' n).2 = 1 / (4 / 3 : ℝ) ^ (g' n).2 by rw [one_div, ← inv_pow]; norm_num,
        one_div_mul_one_div]
      exact one_div_le_one_div_of_le (by positivity) hsqrt_ge
    calc (ArithmeticFunction.vonMangoldt n : ℝ) / (Real.log (n : ℝ) * Real.sqrt (n : ℝ))
        = (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) * (1 / Real.sqrt (n : ℝ)) := by ring
      _ ≤ 1 * (1 / Real.sqrt (n : ℝ)) := mul_le_mul_of_nonneg_right hvm (by positivity)
      _ ≤ G (g' n) := by rw [one_mul]; exact hdiv_le
  have hinj : Set.InjOn g' (A : Set ℕ) := fun x hx y hy hxy => (hid hx).symm.trans (hxy ▸ hid hy)
  calc ∑ n ∈ A, (ArithmeticFunction.vonMangoldt n : ℝ) / (Real.log (n : ℝ) * Real.sqrt (n : ℝ))
      ≤ ∑ n ∈ A, G (g' n) := Finset.sum_le_sum hterm
    _ = ∑ z ∈ A.image g', G z := (Finset.sum_image (fun x hx y hy h => hinj hx hy h)).symm
    _ ≤ ∑ z ∈ (Finset.Icc 2 N).filter Nat.Prime ×ˢ Finset.range (N + 1), G z := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) (fun _ _ _ => by dsimp [G]; positivity)
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz; exact hmem hn
    _ = (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ))) *
          (∑ k ∈ Finset.range (N + 1), (3 / 4 : ℝ) ^ k) := by
        rw [Finset.sum_product, Finset.sum_mul]
        exact Finset.sum_congr rfl fun p _ => by dsimp only [G]; rw [← Finset.mul_sum]
    _ ≤ 2 * 4 := by
        have h1 : ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤ 2 :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)).trans
            (sum_inv_n_sqrt_Icc_le_sc N)
        have h2 : ∑ k ∈ Finset.range (N + 1), (3 / 4 : ℝ) ^ k ≤ 4 := by
          have H := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
            (by norm_num : (3 / 4 : ℝ) < 1)).sum_le_tsum (Finset.range (N + 1)) (fun _ _ => by positivity)
          rwa [tsum_geometric_of_lt_one (by norm_num) (by norm_num),
            show (1 - (3 / 4 : ℝ))⁻¹ = 4 by norm_num] at H
        exact mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
    _ = 8 := by norm_num

/-- `primeAmp` exponential form. -/
theorem primeAmp_eq_exp_div_sqrt_sc {η : ℝ} {p : ℕ} (hp : 0 < p) :
    primeAmp η p = Real.exp (-(η * Real.log (p : ℝ))) / Real.sqrt (p : ℝ) := by
  unfold primeAmp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [Real.rpow_def_of_pos hp0, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp0, ← Real.exp_sub]
  congr 1; ring

/-- `primeAmp²` exponential form. -/
theorem primeAmp_sq_eq_exp_div_sc {η : ℝ} {p : ℕ} (hp : 0 < p) :
    (primeAmp η p) ^ 2 = Real.exp (-(2 * η * Real.log (p : ℝ))) / (p : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [primeAmp_eq_exp_div_sqrt_sc hp, div_pow, ← Real.exp_nat_mul, Real.sq_sqrt hp0.le]
  congr 2; push_cast; ring

/-- `primeAmp²` power form. -/
theorem primeAmp_sq_eq_rpow_sc {η : ℝ} {p : ℕ} (hp : 0 < p) :
    (primeAmp η p) ^ 2 = (p : ℝ) ^ (-(1 + 2 * η)) := by
  unfold primeAmp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
  congr 1; push_cast; ring

/-- `gwTerm` at a prime `p`. -/
theorem gwTerm_prime_sc {q : ℕ} (χ : DirichletCharacter ℂ q) {η h t : ℝ} {p : ℕ} (hp : p.Prime) :
    gwTerm χ η h t p = ((gwWeight η h (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
      χ (p : ZMod q) * dirWave p t := by
  unfold gwTerm
  have hl0 : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
  congr 2
  exact_mod_cast (show gwWeight η h (Real.log (p : ℝ)) * Real.log (p : ℝ) /
    (Real.log (p : ℝ) * Real.sqrt (p : ℝ)) = gwWeight η h (Real.log (p : ℝ)) / Real.sqrt (p : ℝ) by
    field_simp [hl0])

/-- `gwTerm` at a prime square `p²`. -/
theorem gwTerm_prime_sq_sc {q : ℕ} (χ : DirichletCharacter ℂ q) {η h t : ℝ} {p : ℕ} (hp : p.Prime) :
    gwTerm χ η h t (p ^ 2) = ((gwWeight η h (2 * Real.log (p : ℝ)) / (2 * (p : ℝ)) : ℝ) : ℂ) *
      χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t := by
  unfold gwTerm
  have hl0 : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlog2 : Real.log ((p ^ 2 : ℕ) : ℝ) = 2 * Real.log (p : ℝ) := by
    push_cast; rw [Real.log_pow]; push_cast; ring
  have hsq : Real.sqrt ((p ^ 2 : ℕ) : ℝ) = (p : ℝ) := by push_cast; exact Real.sqrt_sq hp0.le
  rw [ArithmeticFunction.vonMangoldt_apply_pow (by norm_num : 2 ≠ 0),
    ArithmeticFunction.vonMangoldt_apply_prime hp, hlog2, hsq]
  congr 2
  exact_mod_cast (show gwWeight η h (2 * Real.log (p : ℝ)) * Real.log (p : ℝ) /
    (2 * Real.log (p : ℝ) * (p : ℝ)) = gwWeight η h (2 * Real.log (p : ℝ)) / (2 * (p : ℝ)) by
    field_simp [hl0, hp0.ne'])

private lemma PLongJ_pairwise_disjoint_sc {w : ℝ} (hw : 0 < w) (J : ℕ) :
    Set.PairwiseDisjoint (Finset.Ico 1 J : Set ℕ) (PLongJ w) := by
  intro j1 _ j2 _ hne
  rw [Function.onFun, Finset.disjoint_left]; intro p hp1 hp2
  obtain ⟨_, h1l, h1r⟩ := mem_primeBlock.mp hp1
  obtain ⟨_, h2l, h2r⟩ := mem_primeBlock.mp hp2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := mul_le_mul_of_nonneg_right (show (((j1 + 1 : ℕ) : ℝ)) ≤ (j2 : ℝ) by exact_mod_cast hlt) hw.le
    linarith
  · have := mul_le_mul_of_nonneg_right (show (((j2 + 1 : ℕ) : ℝ)) ≤ (j1 : ℝ) by exact_mod_cast hgt) hw.le
    linarith

/-- Decomposition of the Guinand--Weil prime-power sum into short primes, long prime blocks,
prime squares, and higher prime powers. -/
theorem gw_sum_split_sc {q : ℕ} (χ : DirichletCharacter ℂ q) {D η w : ℝ}
    {i J : ℕ} (hw : 0 < w) (hz_w : D / (LLayer D i) ^ 4 < w) (hJ : 4 ≤ J) (t : ℝ) :
    let h : ℝ := (J : ℝ) * w
    let S_sq_long : Finset ℕ := (Finset.Ioc ⌊zLayer D i⌋₊ ⌊Real.exp (h / 2)⌋₊).filter Nat.Prime
    let S_hi : Finset ℕ := (Finset.Icc 2 ⌊Real.exp h⌋₊).filter
      (fun n => 2 ≤ n ∧ IsPrimePow n ∧ ¬ n.Prime ∧ ∀ p ≤ n, p.Prime → n ≠ p ^ 2)
    ∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊, gwTerm χ η h t n =
      (∑ p ∈ PLayer D i, gwTerm χ η h t p) +
      (∑ p ∈ PLong0 D w i, gwTerm χ η h t p) +
      (∑ j ∈ Finset.Ico 1 J, ∑ p ∈ PLongJ w j, gwTerm χ η h t p) +
      (∑ p ∈ PLayer D i, gwTerm χ η h t (p ^ 2)) +
      (∑ p ∈ S_sq_long, gwTerm χ η h t (p ^ 2)) +
      (∑ n ∈ S_hi, gwTerm χ η h t n) := by
  intro h S_sq_long S_hi
  have hJ4 : (4 : ℝ) ≤ J := by exact_mod_cast hJ
  have hz_lt_ew : zLayer D i < Real.exp w := Real.exp_lt_exp.mpr hz_w
  have hew_le_eh2 : Real.exp w ≤ Real.exp (h / 2) := Real.exp_le_exp.mpr (by dsimp [h]; nlinarith)
  have heh2_le_eh : Real.exp (h / 2) ≤ Real.exp h := Real.exp_le_exp.mpr (by dsimp [h]; nlinarith)
  have hfl_z_w : ⌊zLayer D i⌋₊ ≤ ⌊Real.exp w⌋₊ := Nat.floor_mono hz_lt_ew.le
  have hfl_z_h2 : ⌊zLayer D i⌋₊ ≤ ⌊Real.exp (h / 2)⌋₊ := Nat.floor_mono (hz_lt_ew.le.trans hew_le_eh2)
  have hfl_w_h : ⌊Real.exp w⌋₊ ≤ ⌊Real.exp h⌋₊ := Nat.floor_mono (hew_le_eh2.trans heh2_le_eh)
  have hfl_z_h : ⌊zLayer D i⌋₊ ≤ ⌊Real.exp h⌋₊ := hfl_z_w.trans hfl_w_h
  set S_h := Finset.Icc 2 ⌊Real.exp h⌋₊
  have hdrop : ∑ n ∈ S_h, gwTerm χ η h t n = ∑ n ∈ S_h.filter IsPrimePow, gwTerm χ η h t n := by
    rw [← Finset.sum_filter_add_sum_filter_not S_h IsPrimePow]
    have h0 : ∑ n ∈ S_h.filter (fun n => ¬ IsPrimePow n), gwTerm χ η h t n = 0 :=
      Finset.sum_eq_zero fun n hn => by
        simp [gwTerm, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (Finset.mem_filter.mp hn).2]
    rw [h0, add_zero]
  rw [hdrop, ← Finset.sum_filter_add_sum_filter_not (S_h.filter IsPrimePow) Nat.Prime]
  have hpr_eq : (S_h.filter IsPrimePow).filter Nat.Prime = S_h.filter Nat.Prime := by
    ext n; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, h3.isPrimePow⟩, h3⟩⟩
  rw [hpr_eq]
  have hnp_split : ∑ n ∈ (S_h.filter IsPrimePow).filter (fun n => ¬ n.Prime), gwTerm χ η h t n =
      (∑ n ∈ ((S_h.filter IsPrimePow).filter (fun n => ¬ n.Prime)).filter (fun n => ∃ p ≤ n, p.Prime ∧ n = p ^ 2),
        gwTerm χ η h t n) +
      (∑ n ∈ S_hi, gwTerm χ η h t n) := by
    rw [← Finset.sum_filter_add_sum_filter_not ((S_h.filter IsPrimePow).filter (fun n => ¬ n.Prime))
      (fun n => ∃ p ≤ n, p.Prime ∧ n = p ^ 2)]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n; simp only [Finset.mem_filter, S_hi, S_h, Finset.mem_Icc]
    exact ⟨fun ⟨⟨⟨⟨h2, hle⟩, hpp⟩, hnp⟩, hnsq⟩ => ⟨⟨h2, hle⟩, h2, hpp, hnp, fun p hpn hp hsq => hnsq ⟨p, hpn, hp, hsq⟩⟩,
      fun ⟨⟨h2, hle⟩, _, hpp, hnp, hnsq⟩ => ⟨⟨⟨⟨h2, hle⟩, hpp⟩, hnp⟩, fun ⟨p, hpn, hp, hsq⟩ => hnsq p hpn hp hsq⟩⟩
  rw [hnp_split]
  have hpr_part : ∑ p ∈ S_h.filter Nat.Prime, gwTerm χ η h t p =
      (∑ p ∈ PLayer D i, gwTerm χ η h t p) +
      (∑ p ∈ PLong0 D w i, gwTerm χ η h t p) +
      (∑ j ∈ Finset.Ico 1 J, ∑ p ∈ PLongJ w j, gwTerm χ η h t p) := by
    rw [← Finset.sum_filter_add_sum_filter_not (S_h.filter Nat.Prime) (fun p => p ≤ ⌊zLayer D i⌋₊)]
    have h1 : (S_h.filter Nat.Prime).filter (fun p => p ≤ ⌊zLayer D i⌋₊) = PLayer D i := by
      ext p; simp only [Finset.mem_filter, S_h, PLayer, Finset.mem_Icc]
      exact ⟨fun ⟨⟨⟨h2, _⟩, hp⟩, hle⟩ => ⟨⟨h2, hle⟩, hp⟩,
        fun ⟨⟨h2, hle⟩, hp⟩ => ⟨⟨⟨h2, hle.trans hfl_z_h⟩, hp⟩, hle⟩⟩
    rw [h1, ← Finset.sum_filter_add_sum_filter_not ((S_h.filter Nat.Prime).filter (fun p => ¬ p ≤ ⌊zLayer D i⌋₊))
      (fun p => p ≤ ⌊Real.exp w⌋₊)]
    have h2 : ((S_h.filter Nat.Prime).filter (fun p => ¬ p ≤ ⌊zLayer D i⌋₊)).filter (fun p => p ≤ ⌊Real.exp w⌋₊) =
        PLong0 D w i := by
      ext p; simp only [Finset.mem_filter, S_h, PLong0, Finset.mem_Icc, Finset.mem_Ioc]
      exact ⟨fun ⟨⟨⟨⟨_, _⟩, hpr⟩, hgt⟩, hle⟩ => ⟨⟨by omega, hle⟩, hpr⟩,
        fun ⟨⟨hgt, hle⟩, hpr⟩ => ⟨⟨⟨⟨hpr.two_le, hle.trans hfl_w_h⟩, hpr⟩, by omega⟩, hle⟩⟩
    have h3 : ((S_h.filter Nat.Prime).filter (fun p => ¬ p ≤ ⌊zLayer D i⌋₊)).filter (fun p => ¬ p ≤ ⌊Real.exp w⌋₊) =
        (Finset.Ico 1 J).biUnion (PLongJ w) := by
      ext p
      simp only [Finset.mem_filter, S_h, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_Ico,
        PLongJ, mem_primeBlock]
      constructor
      · intro ⟨⟨⟨⟨_, hle⟩, hpr⟩, _⟩, hgt⟩
        have hew_lt : Real.exp w < (p : ℝ) := (Nat.floor_lt (Real.exp_pos _).le).mp (by omega)
        have hw_lt : w < Real.log (p : ℝ) := by
          have := Real.log_lt_log (Real.exp_pos _) hew_lt; rwa [Real.log_exp] at this
        have hlp_le : Real.log (p : ℝ) ≤ h := by
          have := Real.log_le_log (by exact_mod_cast hpr.pos) ((Nat.le_floor_iff (Real.exp_pos _).le).mp hle)
          rwa [Real.log_exp] at this
        let k := ⌈Real.log (p : ℝ) / w⌉₊
        have hk2 : 2 ≤ k := by have : 1 < k := Nat.lt_ceil.mpr (by exact_mod_cast (one_lt_div hw).mpr hw_lt); omega
        have hkJ : k ≤ J := Nat.ceil_le.mpr ((div_le_iff₀ hw).mpr hlp_le)
        refine ⟨k - 1, ⟨by omega, by omega⟩, hpr, (lt_div_iff₀ hw).mp (Nat.lt_ceil.mp (by omega)), ?_⟩
        rw [show k - 1 + 1 = k by omega]; exact (div_le_iff₀ hw).mp (Nat.le_ceil _)
      · intro ⟨j, ⟨hj1, hjJ⟩, hpr, hgt, hle⟩
        have hlp_le_h : Real.log (p : ℝ) ≤ h :=
          hle.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hjJ) hw.le)
        have hp_le_eh : (p : ℝ) ≤ Real.exp h := by
          have := Real.exp_le_exp.mpr hlp_le_h; rwa [Real.exp_log (by exact_mod_cast hpr.pos)] at this
        have hw_lt : w < Real.log (p : ℝ) := by
          have h1j : (1 : ℝ) ≤ j := by exact_mod_cast hj1
          nlinarith
        have hew_lt : Real.exp w < (p : ℝ) := by
          have := Real.exp_lt_exp.mpr hw_lt; rwa [Real.exp_log (by exact_mod_cast hpr.pos)] at this
        have hgt_w : ⌊Real.exp w⌋₊ < p := (Nat.floor_lt (Real.exp_pos _).le).mpr hew_lt
        have hgt_z : ⌊zLayer D i⌋₊ < p := lt_of_le_of_lt hfl_z_w hgt_w
        exact ⟨⟨⟨⟨hpr.two_le, (Nat.le_floor_iff (Real.exp_pos _).le).mpr hp_le_eh⟩, hpr⟩, by omega⟩, by omega⟩
    rw [h2, h3, Finset.sum_biUnion (PLongJ_pairwise_disjoint_sc hw J), add_assoc]
  have hsq_part : ∑ n ∈ ((S_h.filter IsPrimePow).filter (fun n => ¬ n.Prime)).filter
        (fun n => ∃ p ≤ n, p.Prime ∧ n = p ^ 2), gwTerm χ η h t n =
      (∑ p ∈ PLayer D i, gwTerm χ η h t (p ^ 2)) +
      (∑ p ∈ S_sq_long, gwTerm χ η h t (p ^ 2)) := by
    let S_sq_pr := (Finset.Icc 2 ⌊Real.exp (h / 2)⌋₊).filter Nat.Prime
    have hbij : ((S_h.filter IsPrimePow).filter (fun n => ¬ n.Prime)).filter
        (fun n => ∃ p ≤ n, p.Prime ∧ n = p ^ 2) = S_sq_pr.image (fun p => p ^ 2) := by
      ext n; simp only [Finset.mem_filter, S_h, Finset.mem_Icc, Finset.mem_image, S_sq_pr]
      constructor
      · intro ⟨⟨⟨⟨_, hle⟩, _⟩, _⟩, ⟨p, _, hp, hsq⟩⟩
        subst hsq
        have hp2_eh : ((p ^ 2 : ℕ) : ℝ) ≤ Real.exp h := (Nat.le_floor_iff (Real.exp_pos _).le).mp hle
        have hp_eh2 : (p : ℝ) ≤ Real.exp (h / 2) := by
          have hsq_eq : (Real.exp (h / 2)) ^ 2 = Real.exp h := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          have hp2_le : (p : ℝ) ^ 2 ≤ (Real.exp (h / 2)) ^ 2 := by simpa [hsq_eq] using hp2_eh
          nlinarith [Real.exp_pos (h / 2), (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
        exact ⟨p, ⟨⟨hp.two_le, (Nat.le_floor_iff (Real.exp_pos _).le).mpr hp_eh2⟩, hp⟩, rfl⟩
      · intro ⟨p, ⟨⟨_, hle⟩, hp⟩, hsq⟩
        subst hsq
        have hp_eh2 : (p : ℝ) ≤ Real.exp (h / 2) := (Nat.le_floor_iff (Real.exp_pos _).le).mp hle
        have hp2_eh : ((p ^ 2 : ℕ) : ℝ) ≤ Real.exp h := by
          have hsq_eq : (Real.exp (h / 2)) ^ 2 = Real.exp h := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          push_cast; rw [← hsq_eq]; exact pow_le_pow_left₀ (Nat.cast_nonneg p) hp_eh2 2
        refine ⟨⟨⟨⟨by have := hp.two_le; nlinarith, (Nat.le_floor_iff (Real.exp_pos _).le).mpr hp2_eh⟩,
          hp.isPrimePow.pow (by norm_num)⟩, Nat.Prime.not_prime_pow (by norm_num)⟩,
          ⟨p, by have := hp.two_le; nlinarith, hp, rfl⟩⟩
    rw [hbij, Finset.sum_image (fun x _ y _ hxy => Nat.pow_left_injective (by norm_num : 2 ≠ 0) hxy)]
    rw [← Finset.sum_filter_add_sum_filter_not S_sq_pr (fun p => p ≤ ⌊zLayer D i⌋₊)]
    have h1 : S_sq_pr.filter (fun p => p ≤ ⌊zLayer D i⌋₊) = PLayer D i := by
      ext p; simp only [Finset.mem_filter, S_sq_pr, PLayer, Finset.mem_Icc]
      exact ⟨fun ⟨⟨⟨h2, _⟩, hp⟩, hle⟩ => ⟨⟨h2, hle⟩, hp⟩,
        fun ⟨⟨h2, hle⟩, hp⟩ => ⟨⟨⟨h2, hle.trans hfl_z_h2⟩, hp⟩, hle⟩⟩
    have h2 : S_sq_pr.filter (fun p => ¬ p ≤ ⌊zLayer D i⌋₊) = S_sq_long := by
      ext p; simp only [Finset.mem_filter, S_sq_pr, S_sq_long, Finset.mem_Icc, Finset.mem_Ioc]
      exact ⟨fun ⟨⟨⟨_, hle⟩, hp⟩, hgt⟩ => ⟨⟨by omega, hle⟩, hp⟩,
        fun ⟨⟨hgt, hle⟩, hp⟩ => ⟨⟨⟨hp.two_le, hle⟩, hp⟩, by omega⟩⟩
    rw [h1, h2]
  rw [hpr_part, hsq_part]; ring

/-- Expansion of `SVal` over `PLayer D i`. -/
theorem SVal_eq_sum_PLayer_sc {q : ℕ} {D η ε : ℝ} (hD : 10 ≤ D) (i : ℕ)
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    SVal D η ε i χ t =
      (∑ p ∈ PLayer D i, ((-(primeAmp η p : ℝ) : ℂ)) * χ (p : ZMod q) * dirWave p t) +
      (∑ p ∈ PLayer D i, (((ε * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ)) * χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t) := by
  have hB (j : ℕ) : dirEval q χ t (BPoly D η ε j) =
      ∑ p ∈ QLayer D j,
        (((-(primeAmp η p : ℝ) : ℂ)) * χ (p : ZMod q) * dirWave p t +
          (((ε * (primeAmp η p) ^ 2 / 2 : ℝ) : ℂ)) * χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t) := by
    unfold BPoly layerBPoly
    rw [dirEval_finset_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [dirEval_add, dirEval_single, dirEval_single]
  have hdisj : Set.PairwiseDisjoint (Finset.range (i + 1) : Set ℕ) (QLayer D) := by
    intro j1 _ j2 _ hne
    have hlt_disj : ∀ a b : ℕ, a < b → Disjoint (QLayer D a) (QLayer D b) := fun a b hab => by
      rw [Finset.disjoint_left]; intro p hpa hpb
      have ha0 : a ≠ 0 := fun h0 => by subst h0; rw [QLayer_zero_empty hD] at hpa; exact Finset.notMem_empty _ hpa
      have hb0 : b ≠ 0 := by omega
      unfold QLayer at hpa hpb
      simp only [ha0, hb0, ↓reduceIte] at hpa hpb
      have h1' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpa).1).2
      have h2' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpb).1).1
      have hmono := Nat.floor_mono (zLayer_mono (by linarith) (show a ≤ b - 1 by omega))
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_disj j1 j2 hlt
    · exact (hlt_disj j2 j1 hgt).symm
  unfold SVal
  simp_rw [hB]
  rw [← Finset.sum_biUnion hdisj, QLayer_biUnion_eq_PLayer hD i, Finset.sum_add_distrib]

end MertensRH
