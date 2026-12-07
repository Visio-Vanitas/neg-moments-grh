import MertensRH.SupercriticalHybridTail

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Author: Anon.
Supercritical (`r = 1`, `0 < θ < 1`) long-prime Markov bounds for `ULong0` and `ULongJ`,
unified over `q = 1` and `3 ≤ q`.
-/
namespace MertensRH
open MeasureTheory Complex Real Set Filter Finset SingleModulusHybrid

/-- Markov bound on `ULong0` from `SupercriticalMeanSquare` (`r = 1`). -/
theorem supercritical_ULong0 {q : ℕ} {T b η V θ C2BS Mbound ε : ℝ} {i J m0 : ℕ}
    (hms : SupercriticalMeanSquare q T b) (hb0 : 0 < b)
    (hD_ge10 : 10 ≤ Real.log ((q : ℝ) * T)) (hC2BS : 0 < C2BS) (hM_nn : 0 ≤ Mbound)
    (hLi : 10 ≤ LLayer (Real.log ((q : ℝ) * T)) i)
    (hV_lo : LLayer (Real.log ((q : ℝ) * T)) i / 2 ≤ V) (hV_hi : V ≤ 2 * LLayer (Real.log ((q : ℝ) * T)) i)
    (hJ4 : 4 ≤ J) (hJH : HLoss (η * Real.log ((q : ℝ) * T) * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    (hθms_nn : 0 ≤ θ - 1 / Real.log V) (hm0_le : (m0 : ℝ) ≤ (θ - 1 / Real.log V) * V) (hm0_le_V : (m0 : ℝ) ≤ V)
    (hlen_main : 26 * Real.log ((q : ℝ) * T) / (LLayer (Real.log ((q : ℝ) * T)) i) ^ 3 +
      (θ - 1 / Real.log V) * Real.log ((q : ℝ) * T) ≤
      Real.log ((q : ℝ) * b) - (8 / 10 : ℝ) * Real.log ((q : ℝ) * b) / Real.log (Real.log ((q : ℝ) * b)))
    (hJ_le_Jmax : (J : ℝ) ≤ (1 / (1 / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * T)) i))
    (hU0_base : 1024 * C2BS ^ 2 * ((1 / (1 / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * T)) i)) ^ 2 *
      (8 + 6 * Real.log (LLayer (Real.log ((q : ℝ) * T)) i)) / (LLayer (Real.log ((q : ℝ) * T)) i / 2) ≤
      Real.exp (-(2 / θ) * 4))
    (hexp_m0 : (Real.exp (-(2 / θ) * 4)) ^ m0 ≤ Real.exp (-V - 3 * V / (J : ℝ)))
    (hBS2 : ∀ y : ℝ, 0 < y → y ≤ (J : ℝ) * (Real.log ((q : ℝ) * T) / V) →
      0 ≤ gwWeight η ((J : ℝ) * (Real.log ((q : ℝ) * T) / V)) y ∧
      gwWeight η ((J : ℝ) * (Real.log ((q : ℝ) * T) / V)) y ≤
        C2BS * (1 + (y / ((J : ℝ) * (Real.log ((q : ℝ) * T) / V))) * (1 - y / ((J : ℝ) * (Real.log ((q : ℝ) * T) / V))) *
          HLoss (η * ((J : ℝ) * (Real.log ((q : ℝ) * T) / V)))))
    (hP_l2 : ∑ n ∈ (PPoly (Real.log ((q : ℝ) * T)) η ε (1 / 2) i).support,
      ‖PPoly (Real.log ((q : ℝ) * T)) η ε (1 / 2) i n‖ ^ 2 ≤ Mbound) :
    let D : ℝ := Real.log ((q : ℝ) * T)
    let w : ℝ := D / V
    let h : ℝ := (J : ℝ) * w
    letI := Classical.propDecidable
    hybridAvg q T b (fun χ t => if V / (16 * (J : ℝ)) < ‖dirEval q χ t (ULong0 D η w h i)‖ then
      ‖dirEval q χ t (PPoly D η ε (1 / 2) i)‖ ^ 2 else 0) ≤
      32 * Real.pi * Mbound * Real.exp (-V - 3 * V / (J : ℝ)) := by
  intro D w h
  set L : ℝ := LLayer D i
  have hD0 : 0 < D := by linarith
  have hV0 : 0 < V := by linarith
  have hw0 : 0 < w := div_pos hD0 hV0
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hP_supp := PPoly_suppBound (η := η) (ε := ε) (k := 1 / 2) hD_ge10 hLi
  have hsupp : DirSuppBound (dirMul (PPoly D η ε (1 / 2) i) (dirPow (ULong0 D η w h i) m0))
      (Real.exp (26 * D / L ^ 3 + (θ - 1 / Real.log V) * D)) := by
    have h1 := dirSuppBound_mul hP_supp (dirSuppBound_pow (Real.one_le_exp hw0.le) (dirSuppBound_ULong0_sc D η w h i) m0)
    refine fun n hn => ⟨(h1 n hn).1, (h1 n hn).2.trans ?_⟩
    rw [← Real.exp_nat_mul, ← Real.exp_add]; apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_right hm0_le hw0.le
    rw [show (θ - 1 / Real.log V) * V * w = (θ - 1 / Real.log V) * D by dsimp [w]; field_simp [hV0.ne']] at hm
    linarith
  have hmk := hybridAvg_markov_gen hms hb0
    (Real.one_le_exp (by have : 0 ≤ (θ - 1 / Real.log V) * D := mul_nonneg hθms_nn hD0.le; positivity))
    (by rwa [Real.log_exp]) (by positivity : 0 < V / (16 * (J : ℝ))) _ _ m0
    (fun n hn => (hP_supp n hn).1) (fun n hn => (dirSuppBound_ULong0_sc D η w h i n hn).1) hsupp
  refine hmk.trans ?_
  have hdisj := dirMul_l2_disjoint (PPoly_smooth (η := η) (ε := ε) (k := 1 / 2) hD_ge10 i)
    (dirSmooth_pow (dirSmooth_linear_sum_sc (Q := PLong0 D w i) (fun p hp => (Finset.mem_filter.mp hp).2) (dLong η h)) m0)
    (PLong0_disjoint_PLayer_sc D w i)
  have hlin := linear_pow_l2_le (Q := PLong0 D w i) (fun p hp => (Finset.mem_filter.mp hp).2) (dLong η h) m0
  have hl2_0 := ULong0_l2_bound hC2BS hD_ge10 hLi hV_lo hV_hi hJ4 hJH hBS2
  dsimp only at hl2_0
  have hfac_le : (m0.factorial : ℝ) ≤ V ^ m0 :=
    (by exact_mod_cast Nat.factorial_le_pow m0 : (m0.factorial : ℝ) ≤ (m0 : ℝ) ^ m0).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hm0_le_V m0)
  have hprod_l2 : ∑ n ∈ (dirMul (PPoly D η ε (1 / 2) i) (dirPow (ULong0 D η w h i) m0)).support,
      ‖dirMul (PPoly D η ε (1 / 2) i) (dirPow (ULong0 D η w h i) m0) n‖ ^ 2 ≤
      Mbound * (V * (4 * C2BS ^ 2 * (8 + 6 * Real.log L))) ^ m0 := by
    unfold ULong0; rw [hdisj, mul_pow]
    exact mul_le_mul hP_l2 (hlin.trans (mul_le_mul hfac_le (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hl2_0 m0)
      (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) m0) (pow_nonneg hV0.le m0)))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) hM_nn
  have h86_nn : 0 ≤ 8 + 6 * Real.log L := by linarith [Real.log_nonneg (show (1 : ℝ) ≤ L by linarith)]
  have hbase : (1 / (V / (16 * (J : ℝ))) ^ 2) * (V * (4 * C2BS ^ 2 * (8 + 6 * Real.log L))) ≤ Real.exp (-(2 / θ) * 4) := by
    rw [show (1 / (V / (16 * (J : ℝ))) ^ 2) * (V * (4 * C2BS ^ 2 * (8 + 6 * Real.log L))) =
        1024 * C2BS ^ 2 * (J : ℝ) ^ 2 * (8 + 6 * Real.log L) / V by field_simp [hV0.ne', hJ0.ne']; ring]
    exact (div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hJ0.le hJ_le_Jmax 2) (by positivity)) h86_nn)
      (by positivity) hV_lo).trans hU0_base
  have hpow := pow_le_pow_left₀ (by positivity) hbase m0
  rw [mul_pow] at hpow
  calc (1 / (V / (16 * (J : ℝ))) ^ 2) ^ m0 * (32 * Real.pi * ∑ n ∈ (dirMul (PPoly D η ε (1 / 2) i) (dirPow (ULong0 D η w h i) m0)).support,
          ‖dirMul (PPoly D η ε (1 / 2) i) (dirPow (ULong0 D η w h i) m0) n‖ ^ 2)
      ≤ 32 * Real.pi * Mbound * ((1 / (V / (16 * (J : ℝ))) ^ 2) ^ m0 * (V * (4 * C2BS ^ 2 * (8 + 6 * Real.log L))) ^ m0) :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_l2 (by positivity)) (by positivity)).trans_eq (by ring)
    _ ≤ 32 * Real.pi * Mbound * Real.exp (-V - 3 * V / (J : ℝ)) :=
        mul_le_mul_of_nonneg_left (hpow.trans hexp_m0) (by positivity)

/-- Markov bound on `∑_{1 ≤ j < J} ULongJ` from `SupercriticalMeanSquare` (`r = 1`). -/
theorem supercritical_ULongJ {q : ℕ} {T b η V θ C2BS Mbound ε : ℝ} {i J : ℕ}
    (hms : SupercriticalMeanSquare q T b) (hb0 : 0 < b)
    (hD_ge10 : 10 ≤ Real.log ((q : ℝ) * T))
    (hη0 : 0 < η) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hC2BS : 0 < C2BS) (hM_nn : 0 ≤ Mbound)
    (hLi : 10 ≤ LLayer (Real.log ((q : ℝ) * T)) i)
    (hV_lo : LLayer (Real.log ((q : ℝ) * T)) i / 2 ≤ V) (hV_hi : V ≤ 2 * LLayer (Real.log ((q : ℝ) * T)) i)
    (hJ4 : 4 ≤ J) (hJH : HLoss (η * Real.log ((q : ℝ) * T) * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    (hs_pos : 0 < Real.log V) (hθms_nn : 0 ≤ θ - 1 / Real.log V)
    (hlen_main : 26 * Real.log ((q : ℝ) * T) / (LLayer (Real.log ((q : ℝ) * T)) i) ^ 3 +
      (θ - 1 / Real.log V) * Real.log ((q : ℝ) * T) ≤
      Real.log ((q : ℝ) * b) - (8 / 10 : ℝ) * Real.log ((q : ℝ) * b) / Real.log (Real.log ((q : ℝ) * b)))
    (hJ_le_Jmax : (J : ℝ) ≤ (1 / (1 / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * T)) i))
    (hsJ_le1 : Real.log (2 * LLayer (Real.log ((q : ℝ) * T)) i) *
      ((1 / (1 / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * T)) i)) / (LLayer (Real.log ((q : ℝ) * T)) i / 2) ≤ 1)
    (hJ_exp : (1 / (1 / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * T)) i) ≤
      Real.exp ((LLayer (Real.log ((q : ℝ) * T)) i / 2) / ((1 / (1 / θ)) * Real.log (2 * LLayer (Real.log ((q : ℝ) * T)) i))))
    (hSWA_gap : (Real.log (max (Real.exp 1) (256 * 60 * C2BS ^ 2)) +
      6 * Real.log (6 / min (1 / 3 : ℝ) ((1 / θ) / 2)) + 12 / θ) ≤ Real.log V - (1 / θ) * (J : ℝ))
    (hBS2 : ∀ y : ℝ, 0 < y → y ≤ (J : ℝ) * (Real.log ((q : ℝ) * T) / V) →
      0 ≤ gwWeight η ((J : ℝ) * (Real.log ((q : ℝ) * T) / V)) y ∧
      gwWeight η ((J : ℝ) * (Real.log ((q : ℝ) * T) / V)) y ≤
        C2BS * (1 + (y / ((J : ℝ) * (Real.log ((q : ℝ) * T) / V))) * (1 - y / ((J : ℝ) * (Real.log ((q : ℝ) * T) / V))) *
          HLoss (η * ((J : ℝ) * (Real.log ((q : ℝ) * T) / V)))))
    (hP_l2 : ∑ n ∈ (PPoly (Real.log ((q : ℝ) * T)) η ε (1 / 2) i).support,
      ‖PPoly (Real.log ((q : ℝ) * T)) η ε (1 / 2) i n‖ ^ 2 ≤ Mbound) :
    let D : ℝ := Real.log ((q : ℝ) * T)
    let w : ℝ := D / V
    let h : ℝ := (J : ℝ) * w
    letI := Classical.propDecidable
    ∑ j ∈ Finset.Ico 1 J, hybridAvg q T b (fun χ t =>
      if V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖dirEval q χ t (ULongJ η w h j)‖ then
        ‖dirEval q χ t (PPoly D η ε (1 / 2) i)‖ ^ 2 else 0) ≤
      32 * Real.pi * Mbound * Real.exp (-V - 3 * V / (J : ℝ)) := by
  intro D w h
  set L : ℝ := LLayer D i
  set s : ℝ := Real.log V
  let ρ : ℝ := 1 / θ
  let C_block : ℝ := max (Real.exp 1) (256 * 60 * C2BS ^ 2)
  let κ : ℝ := min (1 / 3 : ℝ) (ρ / 2)
  let C' : ℝ := Real.log C_block + 6 * Real.log (6 / κ)
  have hD0 : 0 < D := by linarith only [hD_ge10]
  have hL0 : 0 < L := by linarith only [hLi]
  have hV0 : 0 < V := by linarith only [hLi, hV_lo]
  have hw0 : 0 < w := div_pos hD0 hV0
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hρ0 : 0 < ρ := div_pos zero_lt_one hθ0
  have hCblock_ge : Real.exp 1 ≤ C_block := le_max_left _ _
  have hCblock_pos : 0 < C_block := lt_of_lt_of_le (Real.exp_pos 1) hCblock_ge
  have hκ0 : 0 < κ := lt_min (by norm_num) (div_pos hρ0 (by norm_num))
  have hκ_le1 : κ ≤ 1 / 3 := min_le_left _ _
  have hκ_leρ : κ ≤ ρ / 2 := min_le_right _ _
  have hC'_pos : 0 < C' := by
    have h1 : 1 ≤ Real.log C_block := by have := Real.log_le_log (Real.exp_pos 1) hCblock_ge; rwa [Real.log_exp] at this
    have h2 : 0 < Real.log (6 / κ) := Real.log_pos (by rw [one_lt_div hκ0]; linarith only [hκ_le1])
    dsimp [C']; linarith only [h1, h2]
  have hV_le_4D : V ≤ 4 * D := by linarith only [hV_hi, LLayer_le_two_D hD0.le i]
  have hs_le_log2L : s ≤ Real.log (2 * L) := Real.log_le_log hV0 hV_hi
  have hP_supp := PPoly_suppBound (η := η) (ε := ε) (k := 1 / 2) hD_ge10 hLi
  have hP_smooth := PPoly_smooth (η := η) (ε := ε) (k := 1 / 2) hD_ge10 i
  have hθms_le1 : θ - 1 / s ≤ 1 := by linarith only [hθ1, div_nonneg zero_le_one hs_pos.le]
  have hz_w : D / L ^ 4 < w := by
    dsimp [w]; rw [div_lt_div_iff₀ (by positivity) hV0]
    have hL2 : 100 ≤ L ^ 2 := by nlinarith only [hLi]
    have hL4eq : L ^ 4 = L ^ 2 * L ^ 2 := by ring
    exact mul_lt_mul_of_pos_left (by nlinarith only [hLi, hV_hi, hL2, hL4eq]) hD0
  have hterm_J : ∀ j ∈ Finset.Ico 1 J,
      hybridAvg q T b (fun χ t =>
        if V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) < ‖dirEval q χ t (ULongJ η w h j)‖ then
          ‖dirEval q χ t (PPoly D η ε (1 / 2) i)‖ ^ 2 else 0) ≤
        32 * Real.pi * Mbound * Real.exp (-V - 10 * V / (J : ℝ)) := fun j hj => by
    obtain ⟨hj1, hjJ⟩ := Finset.mem_Ico.mp hj
    set d : ℝ := ((J - j : ℕ) : ℝ)
    have hd1 : (1 : ℝ) ≤ d := by dsimp [d]; exact_mod_cast (show 1 ≤ J - j by omega)
    have hd_eq : d = (J : ℝ) - (j : ℝ) := by dsimp [d]; rw [Nat.cast_sub hjJ.le]
    have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    let mj : ℕ := ⌊(θ - 1 / s) * V / ((j + 1 : ℕ) : ℝ)⌋₊
    have hmj_le : (mj : ℝ) ≤ (θ - 1 / s) * V / ((j + 1 : ℕ) : ℝ) := Nat.floor_le (by positivity)
    have hmj_le_Vj : (mj : ℝ) ≤ V / ((j + 1 : ℕ) : ℝ) :=
      hmj_le.trans (div_le_div_of_nonneg_right (by nlinarith only [hθms_le1, hV0]) hj1_pos.le)
    have hsupp : DirSuppBound (dirMul (PPoly D η ε (1 / 2) i) (dirPow (ULongJ η w h j) mj))
        (Real.exp (26 * D / L ^ 3 + (θ - 1 / s) * D)) := by
      have h1 := dirSuppBound_mul hP_supp (dirSuppBound_pow (Real.one_le_exp (by positivity)) (dirSuppBound_ULongJ_sc η w h j) mj)
      refine fun n hn => ⟨(h1 n hn).1, (h1 n hn).2.trans ?_⟩
      rw [← Real.exp_nat_mul, ← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hm := mul_le_mul_of_nonneg_right hmj_le (by positivity : 0 ≤ ((j + 1 : ℕ) : ℝ) * w)
      rw [show (θ - 1 / s) * V / ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) * w) = (θ - 1 / s) * D by
        dsimp [w]; field_simp [hj1_pos.ne', hV0.ne']] at hm
      change 26 * D / L ^ 3 + (mj : ℝ) * (((j + 1 : ℕ) : ℝ) * w) ≤ 26 * D / L ^ 3 + (θ - 1 / s) * D
      linarith only [hm]
    have hmk := hybridAvg_markov_gen hms hb0
      (Real.one_le_exp (by have : 0 ≤ (θ - 1 / s) * D := mul_nonneg hθms_nn hD0.le; positivity))
      (by rwa [Real.log_exp]) (by positivity : 0 < V / (16 * (J : ℝ) * d ^ 2)) _ _ mj
      (fun n hn => (hP_supp n hn).1) (fun n hn => (dirSuppBound_ULongJ_sc η w h j n hn).1) hsupp
    refine hmk.trans ?_
    have hdisj := dirMul_l2_disjoint hP_smooth
      (dirSmooth_pow (dirSmooth_linear_sum_sc (Q := PLongJ w j) (fun p hp => (mem_primeBlock.mp hp).1) (dLong η h)) mj)
      (PLongJ_disjoint_PLayer_sc hz_w hj1)
    have hlin := linear_pow_l2_le (Q := PLongJ w j) (fun p hp => (mem_primeBlock.mp hp).1) (dLong η h) mj
    have hl2_j := ULongJ_l2_bound hC2BS hD_ge10 hη0 hV0 hV_le_4D hJ4 hj1 hjJ hJH hBS2
    dsimp only at hl2_j
    have hfac_le : (mj.factorial : ℝ) ≤ (V / ((j + 1 : ℕ) : ℝ)) ^ mj :=
      (by exact_mod_cast Nat.factorial_le_pow mj : (mj.factorial : ℝ) ≤ (mj : ℝ) ^ mj).trans
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hmj_le_Vj mj)
    have hprod_l2 : ∑ n ∈ (dirMul (PPoly D η ε (1 / 2) i) (dirPow (ULongJ η w h j) mj)).support,
        ‖dirMul (PPoly D η ε (1 / 2) i) (dirPow (ULongJ η w h j) mj) n‖ ^ 2 ≤
        Mbound * ((V / ((j + 1 : ℕ) : ℝ)) * (60 * C2BS ^ 2 * ((j + 1 : ℕ) : ℝ) * d ^ 2 / (J : ℝ) ^ 2)) ^ mj := by
      unfold ULongJ; rw [hdisj, mul_pow]
      exact mul_le_mul hP_l2 (hlin.trans (mul_le_mul hfac_le (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hl2_j mj)
        (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) mj) (by positivity)))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) hM_nn
    have hbase_le : (1 / (V / (16 * (J : ℝ) * d ^ 2)) ^ 2) *
        ((V / ((j + 1 : ℕ) : ℝ)) * (60 * C2BS ^ 2 * ((j + 1 : ℕ) : ℝ) * d ^ 2 / (J : ℝ) ^ 2)) ≤ C_block * d ^ 6 / V := by
      rw [show (1 / (V / (16 * (J : ℝ) * d ^ 2)) ^ 2) *
          ((V / ((j + 1 : ℕ) : ℝ)) * (60 * C2BS ^ 2 * ((j + 1 : ℕ) : ℝ) * d ^ 2 / (J : ℝ) ^ 2)) =
          (256 * 60 * C2BS ^ 2) * d ^ 6 / V by field_simp [hV0.ne', hJ0.ne', (show d ≠ 0 by linarith), hj1_pos.ne']; ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hV0.le
    have h6logd : 6 * Real.log d - κ * (d - 1) ≤ 6 * Real.log (6 / κ) := by
      have h1 : Real.log d = Real.log ((κ / 6) * d) + Real.log (6 / κ) := by
        rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp [hκ0.ne']
      linarith only [h1, Real.log_le_sub_one_of_pos (show 0 < (κ / 6) * d by positivity), hκ_le1]
    have hslope : κ ≤ (s - C') / (J : ℝ) := by
      rw [le_div_iff₀ hJ0]
      have h12 : 0 < 12 / θ := div_pos (by norm_num) hθ0
      have hgap' : C' + 12 / θ ≤ s - ρ * (J : ℝ) := hSWA_gap
      nlinarith only [hgap', hκ_leρ, hJ0, h12, hρ0]
    have hgap_j : ((j + 1 : ℕ) : ℝ) * (s - C') / (J : ℝ) ≤ s - 6 * Real.log d - Real.log C_block := by
      have hrel : ((j + 1 : ℕ) : ℝ) = (J : ℝ) - (d - 1) := by rw [hd_eq]; push_cast; ring
      rw [show ((j + 1 : ℕ) : ℝ) * (s - C') / (J : ℝ) = (s - C') - (d - 1) * ((s - C') / (J : ℝ)) by
        rw [hrel]; field_simp [hJ0.ne']]
      have hm := mul_le_mul_of_nonneg_left hslope (show 0 ≤ d - 1 by linarith only [hd1])
      dsimp [C'] at h6logd ⊢; linarith only [hm, h6logd]
    have hgap_pos : 0 < s - 6 * Real.log d - Real.log C_block := by
      have hsc' : 0 < s - C' := by rw [le_div_iff₀ hJ0] at hslope; linarith only [mul_pos hJ0 hκ0, hslope]
      exact lt_of_lt_of_le (div_pos (mul_pos hj1_pos hsc') hJ0) hgap_j
    have hgap_le_s : s - 6 * Real.log d - Real.log C_block ≤ s := by
      have h2 : 0 ≤ Real.log C_block := Real.log_nonneg (le_trans (by linarith only [Real.add_one_le_exp (1 : ℝ)]) hCblock_ge)
      linarith only [Real.log_nonneg hd1, h2]
    have hexp_base : (C_block * d ^ 6 / V) ^ mj ≤ Real.exp (-V - 10 * V / (J : ℝ)) := by
      have heq_base : C_block * d ^ 6 / V = Real.exp (-(s - 6 * Real.log d - Real.log C_block)) := by
        have h1 : Real.exp (-(s - 6 * Real.log d - Real.log C_block)) =
            Real.exp (Real.log C_block) * Real.exp (6 * Real.log d) / Real.exp s := by
          rw [← Real.exp_add, ← Real.exp_sub]; congr 1; ring
        rw [h1, Real.exp_log hCblock_pos, Real.exp_log hV0,
          show (6 : ℝ) * Real.log d = ((6 : ℕ) : ℝ) * Real.log d by norm_num, ← Real.log_pow,
          Real.exp_log (by positivity : 0 < d ^ 6)]
      rw [heq_base, ← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
      have hprod_lb : ((θ - 1 / s) * V / (J : ℝ)) * (s - C') - s ≤ (mj : ℝ) * (s - 6 * Real.log d - Real.log C_block) := by
        have h1 := mul_le_mul_of_nonneg_right (Nat.sub_one_lt_floor ((θ - 1 / s) * V / ((j + 1 : ℕ) : ℝ))).le hgap_pos.le
        have h2 := mul_le_mul_of_nonneg_left hgap_j (show 0 ≤ (θ - 1 / s) * V / ((j + 1 : ℕ) : ℝ) by positivity)
        rw [show ((θ - 1 / s) * V / ((j + 1 : ℕ) : ℝ)) * (((j + 1 : ℕ) : ℝ) * (s - C') / (J : ℝ)) =
            ((θ - 1 / s) * V / (J : ℝ)) * (s - C') by field_simp [hj1_pos.ne', hJ0.ne']] at h2
        linarith only [h1, h2, hgap_le_s]
      have hθ_part : V + 12 * V / (J : ℝ) ≤ (θ * V / (J : ℝ)) * (s - C') := by
        have hgap' : C' + 12 / θ ≤ s - ρ * (J : ℝ) := hSWA_gap
        have hm := mul_le_mul_of_nonneg_left (show ρ * (J : ℝ) + 12 / θ ≤ s - C' by linarith only [hgap'])
          (by positivity : 0 ≤ θ * V / (J : ℝ))
        linarith only [hm, show θ * V / (J : ℝ) * (ρ * (J : ℝ) + 12 / θ) = V + 12 * V / (J : ℝ) by
          dsimp [ρ]; field_simp [hθ0.ne', hJ0.ne']]
      have h1s_part : (1 / s * V / (J : ℝ)) * (s - C') ≤ V / (J : ℝ) := by
        have hratio : (s - C') / s ≤ 1 := (div_le_one hs_pos).mpr (by linarith only [hC'_pos])
        have hm := mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ V / (J : ℝ))
        linarith only [hm, show 1 / s * V / (J : ℝ) * (s - C') = V / (J : ℝ) * ((s - C') / s) by ring]
      have hs_part : s ≤ V / (J : ℝ) := by
        have hlog2L_nn : 0 ≤ Real.log (2 * L) := Real.log_nonneg (by linarith only [hLi])
        have ha := mul_le_mul hs_le_log2L hJ_le_Jmax hJ0.le hlog2L_nn
        have h1 := (div_le_div₀ (mul_nonneg hlog2L_nn (mul_nonneg (div_nonneg zero_le_one hρ0.le) hlog2L_nn)) ha
          (by linarith only [hLi]) hV_lo).trans hsJ_le1
        rw [div_le_iff₀ hV0] at h1; rw [le_div_iff₀ hJ0]; linarith only [h1]
      linarith only [hprod_lb, hθ_part, h1s_part, hs_part,
        show ((θ - 1 / s) * V / (J : ℝ)) * (s - C') = (θ * V / (J : ℝ)) * (s - C') - (1 / s * V / (J : ℝ)) * (s - C') by ring,
        show (mj : ℝ) * -(s - 6 * Real.log d - Real.log C_block) = -((mj : ℝ) * (s - 6 * Real.log d - Real.log C_block)) by ring,
        show 12 * V / (J : ℝ) - V / (J : ℝ) - V / (J : ℝ) = 10 * V / (J : ℝ) by ring]
    have hpow := (pow_le_pow_left₀ (by positivity) hbase_le mj).trans hexp_base
    rw [mul_pow] at hpow
    calc (1 / (V / (16 * (J : ℝ) * d ^ 2)) ^ 2) ^ mj *
          (32 * Real.pi * ∑ n ∈ (dirMul (PPoly D η ε (1 / 2) i) (dirPow (ULongJ η w h j) mj)).support,
            ‖dirMul (PPoly D η ε (1 / 2) i) (dirPow (ULongJ η w h j) mj) n‖ ^ 2)
        ≤ 32 * Real.pi * Mbound * ((1 / (V / (16 * (J : ℝ) * d ^ 2)) ^ 2) ^ mj *
            ((V / ((j + 1 : ℕ) : ℝ)) * (60 * C2BS ^ 2 * ((j + 1 : ℕ) : ℝ) * d ^ 2 / (J : ℝ) ^ 2)) ^ mj) :=
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_l2 (by positivity)) (by positivity)).trans_eq (by ring)
      _ ≤ 32 * Real.pi * Mbound * Real.exp (-V - 10 * V / (J : ℝ)) := mul_le_mul_of_nonneg_left hpow (by positivity)
  refine (Finset.sum_le_sum hterm_J).trans ?_
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hcard : ((J - 1 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast Nat.sub_le J 1
  have hJ_le_exp : (J : ℝ) ≤ Real.exp (V / (J : ℝ)) :=
    (hJ_le_Jmax.trans hJ_exp).trans (Real.exp_le_exp.mpr (div_le_div₀ (by positivity) hV_lo hJ0 hJ_le_Jmax))
  calc ((J - 1 : ℕ) : ℝ) * (32 * Real.pi * Mbound * Real.exp (-V - 10 * V / (J : ℝ)))
      ≤ Real.exp (V / (J : ℝ)) * (32 * Real.pi * Mbound * Real.exp (-V - 10 * V / (J : ℝ))) :=
        mul_le_mul_of_nonneg_right (hcard.trans hJ_le_exp) (by positivity)
    _ = 32 * Real.pi * Mbound * Real.exp (-V - 9 * V / (J : ℝ)) := by
        rw [← show Real.exp (V / (J : ℝ)) * Real.exp (-V - 10 * V / (J : ℝ)) = Real.exp (-V - 9 * V / (J : ℝ)) by
          rw [← Real.exp_add]; congr 1; ring]; ring
    _ ≤ 32 * Real.pi * Mbound * Real.exp (-V - 3 * V / (J : ℝ)) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
        have hnn : 0 ≤ V / (J : ℝ) := by positivity
        linarith only [hnn, show 9 * V / (J : ℝ) = 9 * (V / (J : ℝ)) by ring, show 3 * V / (J : ℝ) = 3 * (V / (J : ℝ)) by ring]

end MertensRH
