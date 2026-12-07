import MertensRH.SupercriticalZetaSplit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Author: Anon.
Residual prime-square and Liouville numerator-tail bounds for the conductor-one
Guinand--Weil cover on arbitrary short windows `[T, T + b]`.
-/
namespace MertensRH
open MeasureTheory Complex Real Set Filter Finset SingleModulusHybrid

/-- Tail sum for the `L(2s, χ²)` numerator when `flag = true` (`λ`). -/
theorem flag_true_num_tail_sc {D η c : ℝ} (hD : 10 ≤ D) (hc : 0 < c)
    (hη_lo : c / D ≤ η) (hη_hi : η ≤ 1 / 4) {i : ℕ} (hLi : 10 ≤ LLayer D i)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ zLayer D i < (p : ℝ)) :
    ∑ p ∈ P, (p : ℝ) ^ (-(1 + 2 * η)) ≤ 8 + 8 * Real.log (LLayer D i) + 2 * |Real.log c| := by
  have hD0 : 0 < D := by linarith
  have hη_pos : 0 < η := lt_of_lt_of_le (div_pos hc hD0) hη_lo
  have hL_pos : 0 < LLayer D i := by linarith
  have hL1 : 1 ≤ LLayer D i := by linarith
  have hlogz_pos : 0 < D / (LLayer D i) ^ 4 := by positivity
  have hz1 : 1 < zLayer D i := Real.one_lt_exp_iff.mpr hlogz_pos
  rw [← Finset.sum_filter_add_sum_filter_not P (fun p : ℕ => Real.log (p : ℝ) ≤ 1 / η)]
  have hpart2 : ∑ p ∈ P.filter (fun p : ℕ => ¬ Real.log (p : ℝ) ≤ 1 / η), (p : ℝ) ^ (-(1 + 2 * η)) ≤ 2 :=
    sum_prime_tail_damped_le hη_pos hη_hi _ fun p hp => by
      obtain ⟨hpP, hgt⟩ := Finset.mem_filter.mp hp
      exact ⟨(hP p hpP).1, lt_of_not_ge hgt⟩
  have hpart1 : ∑ p ∈ P.filter (fun p : ℕ => Real.log (p : ℝ) ≤ 1 / η), (p : ℝ) ^ (-(1 + 2 * η)) ≤
      6 + 8 * Real.log (LLayer D i) + 2 * |Real.log c| := by
    by_cases hcmp : D / (LLayer D i) ^ 4 ≤ 1 / η
    · have hle_inv : ∑ p ∈ P.filter (fun p : ℕ => Real.log (p : ℝ) ≤ 1 / η), (p : ℝ) ^ (-(1 + 2 * η)) ≤
          ∑ p ∈ P.filter (fun p : ℕ => Real.log (p : ℝ) ≤ 1 / η), (p : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hP p (Finset.mem_filter.mp hp).1).1.one_le
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
      have hlogz_eq : Real.log (zLayer D i) = D / (LLayer D i) ^ 4 := Real.log_exp _
      have h2 := sum_inv_prime_gt_le (B := 1 / η) hz1 (by rwa [hlogz_eq])
        (P.filter (fun p : ℕ => Real.log (p : ℝ) ≤ 1 / η)) fun p hp => by
          obtain ⟨hpP, hle⟩ := Finset.mem_filter.mp hp
          exact ⟨(hP p hpP).1, (hP p hpP).2, hle⟩
      rw [hlogz_eq] at h2
      have hratio : (1 / η) / (D / (LLayer D i) ^ 4) ≤ (LLayer D i) ^ 4 / c := by
        have h1 : 1 / η ≤ D / c := by
          rw [div_le_div_iff₀ hη_pos hc]
          have hmul := mul_le_mul_of_nonneg_left hη_lo hD0.le
          rw [mul_div_cancel₀ _ hD0.ne'] at hmul; linarith
        exact (div_le_div_of_nonneg_right h1 hlogz_pos.le).trans_eq (by field_simp [hc.ne', hD0.ne', hL_pos.ne'])
      have hlog_ratio : Real.log ((1 / η) / (D / (LLayer D i) ^ 4)) ≤ 4 * Real.log (LLayer D i) + |Real.log c| := by
        have hl1 := Real.log_le_log (div_pos (by positivity) hlogz_pos) hratio
        rw [Real.log_div (by positivity) hc.ne', Real.log_pow] at hl1
        have : -Real.log c ≤ |Real.log c| := neg_le_abs _
        push_cast at hl1; linarith
      linarith [hle_inv.trans h2]
    · have hemp : P.filter (fun p : ℕ => Real.log (p : ℝ) ≤ 1 / η) = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
        obtain ⟨hpP, hle⟩ := Finset.mem_filter.mp hp
        have hgt := (hP p hpP).2
        rw [zLayer] at hgt
        have hl := Real.log_lt_log (Real.exp_pos _) hgt
        rw [Real.log_exp] at hl; linarith
      rw [hemp, Finset.sum_empty]
      linarith [Real.log_nonneg hL1, abs_nonneg (Real.log c)]
  linarith

/-- Short prime-square residual bound on `PLayer D i`. -/
theorem residual_short_sq_le_sc {q : ℕ} {C3BS D η V : ℝ} {i J : ℕ}
    (hC3BS : 0 < C3BS) (hD : 10 ≤ D) (hLi : 10 ≤ LLayer D i)
    (hV_hi : V ≤ 2 * LLayer D i) (hJ4 : 4 ≤ J)
    (hJH : HLoss (η * D * (J : ℝ) / V) ≤ (J : ℝ) - 2) (hV0 : 0 < V)
    (hBS3 : ∀ y : ℝ, 0 < y → y ≤ (J : ℝ) * (D / V) →
      |gwWeight η ((J : ℝ) * (D / V)) y - (Real.exp (-(η * y)) - Real.exp (-(2 * y)))| ≤
        C3BS * (y / ((J : ℝ) * (D / V))) * (1 + HLoss (η * ((J : ℝ) * (D / V)))))
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    let h : ℝ := (J : ℝ) * (D / V)
    (∑ p ∈ PLayer D i,
      (((Real.exp (-(2 * η * Real.log (p : ℝ))) - gwWeight η h (2 * Real.log (p : ℝ))) / (2 * (p : ℝ)) : ℝ) : ℂ) *
        χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t).re ≤ 1 + 10 * C3BS := by
  intro h
  set L : ℝ := LLayer D i
  set w : ℝ := D / V
  have hD0 : 0 < D := by linarith
  have hL0 : 0 < L := by linarith
  have hw0 : 0 < w := div_pos hD0 hV0
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hJ4r : (4 : ℝ) ≤ J := by exact_mod_cast hJ4
  have hh0 : 0 < h := mul_pos hJ0 hw0
  have hL2 : 100 ≤ L ^ 2 := by nlinarith
  have hL4eq : L ^ 4 = L ^ 2 * L ^ 2 := by ring
  have hz_w : D / L ^ 4 < w := by
    dsimp [w]; rw [div_lt_div_iff₀ (by positivity) hV0]
    exact mul_lt_mul_of_pos_left (by nlinarith [hLi, hV_hi, hL2, hL4eq]) hD0
  have h1pH1_h : (1 + HLoss (η * h)) / h ≤ 1 / w := by
    have heq : η * h = η * D * (J : ℝ) / V := by dsimp [h, w]; ring
    rw [heq]; dsimp [h, w]
    rw [div_le_div_iff₀ (mul_pos hJ0 (div_pos hD0 hV0)) (div_pos hD0 hV0)]
    nlinarith [hJH, div_pos hD0 hV0]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  have hterm : ∀ p ∈ PLayer D i,
      ‖(((Real.exp (-(2 * η * Real.log (p : ℝ))) - gwWeight η h (2 * Real.log (p : ℝ))) / (2 * (p : ℝ)) : ℝ) : ℂ) *
        χ ((p ^ 2 : ℕ) : ZMod q) * dirWave (p ^ 2) t‖ ≤
        (1 : ℝ) / ((p : ℝ) ^ 2) + (C3BS / w) * (Real.log (p : ℝ) / (p : ℝ)) := by
    intro p hp
    have hpr := (Finset.mem_filter.mp hp).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have hl0 : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpr.one_lt)
    have hpz : (p : ℝ) ≤ zLayer D i :=
      (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have hlp_z : Real.log (p : ℝ) ≤ D / L ^ 4 := by
      rw [zLayer] at hpz; have := Real.log_le_log hp0 hpz; rwa [Real.log_exp] at this
    have h2lp_h : 2 * Real.log (p : ℝ) ≤ h := by dsimp [h]; nlinarith [hz_w, hJ4r]
    have hbs := hBS3 (2 * Real.log (p : ℝ)) (by linarith) h2lp_h
    rw [norm_mul, norm_mul, norm_dirWave (Nat.one_le_pow 2 p hpr.one_le), mul_one]
    refine (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (p : ℝ))]
    set a1 := Real.exp (-(2 * η * Real.log (p : ℝ)))
    set a2 := Real.exp (-(4 * Real.log (p : ℝ)))
    set bw := gwWeight η h (2 * Real.log (p : ℝ))
    have habs_bs : |bw - (a1 - a2)| ≤ C3BS * (2 * Real.log (p : ℝ) / h) * (1 + HLoss (η * h)) := by
      have e1 : -(η * (2 * Real.log (p : ℝ))) = -(2 * η * Real.log (p : ℝ)) := by ring
      have e2 : -(2 * (2 * Real.log (p : ℝ))) = -(4 * Real.log (p : ℝ)) := by ring
      simpa only [a1, a2, bw, e1, e2] using hbs
    have habs_diff : |a1 - bw| ≤ a2 + C3BS * (2 * Real.log (p : ℝ) / h) * (1 + HLoss (η * h)) := by
      have htri : |a1 - bw| ≤ |bw - (a1 - a2)| + |a2| := by
        rw [show a1 - bw = -(bw - (a1 - a2)) + a2 by ring]
        exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
      rw [abs_of_pos (Real.exp_pos _)] at htri; linarith
    have hexp4 : a2 / (2 * (p : ℝ)) ≤ 1 / ((p : ℝ) ^ 2) := by
      have h1 : a2 ≤ 1 / (p : ℝ) := by
        dsimp [a2]; rw [Real.exp_neg, one_div]
        apply inv_anti₀ hp0
        simpa [Real.exp_log hp0] using Real.exp_le_exp.mpr (show Real.log (p : ℝ) ≤ 4 * Real.log (p : ℝ) by linarith)
      calc a2 / (2 * (p : ℝ)) ≤ (1 / (p : ℝ)) / (2 * (p : ℝ)) := div_le_div_of_nonneg_right h1 (by positivity)
        _ = (1 / 2 : ℝ) * (1 / ((p : ℝ) ^ 2)) := by field_simp [hp0.ne']
        _ ≤ 1 / ((p : ℝ) ^ 2) := by linarith [show (0 : ℝ) ≤ 1 / ((p : ℝ) ^ 2) by positivity]
    have hsec : C3BS * (2 * Real.log (p : ℝ) / h) * (1 + HLoss (η * h)) / (2 * (p : ℝ)) ≤
        (C3BS / w) * (Real.log (p : ℝ) / (p : ℝ)) := by
      rw [show C3BS * (2 * Real.log (p : ℝ) / h) * (1 + HLoss (η * h)) / (2 * (p : ℝ)) =
          C3BS * ((1 + HLoss (η * h)) / h) * (Real.log (p : ℝ) / (p : ℝ)) by field_simp [hh0.ne', hp0.ne']]
      have h1 := mul_le_mul_of_nonneg_left h1pH1_h hC3BS.le
      rw [mul_one_div] at h1
      exact mul_le_mul_of_nonneg_right h1 (div_nonneg hl0.le hp0.le)
    calc |a1 - bw| / (2 * (p : ℝ))
        ≤ (a2 + C3BS * (2 * Real.log (p : ℝ) / h) * (1 + HLoss (η * h))) / (2 * (p : ℝ)) :=
          div_le_div_of_nonneg_right habs_diff (by positivity)
      _ = a2 / (2 * (p : ℝ)) + C3BS * (2 * Real.log (p : ℝ) / h) * (1 + HLoss (η * h)) / (2 * (p : ℝ)) := add_div _ _ _
      _ ≤ 1 / ((p : ℝ) ^ 2) + (C3BS / w) * (Real.log (p : ℝ) / (p : ℝ)) := by linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ p ∈ PLayer D i, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)).trans
      (sum_inv_sq_Icc_le_sc ⌊zLayer D i⌋₊)
  have h2 : (C3BS / w) * ∑ p ∈ PLayer D i, Real.log (p : ℝ) / (p : ℝ) ≤ 10 * C3BS := by
    have hsum := sum_log_div_prime_le_z (z := zLayer D i) (Real.one_le_exp (by positivity))
    rw [zLayer, Real.log_exp] at hsum
    have hm := mul_le_mul_of_nonneg_left hsum (div_nonneg hC3BS.le hw0.le)
    refine hm.trans ?_
    rw [show C3BS / w * (5 * (D / L ^ 4)) = 5 * C3BS * (V / L ^ 4) by dsimp [w]; field_simp [hD0.ne', hV0.ne', hL0.ne']]
    have hVL4 : V / L ^ 4 ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by nlinarith [hV_hi, hLi, hL2, hL4eq])
    nlinarith
  linarith

/-- Long prime-square residual bound on `(zLayer D i, exp (h / 2)]`. -/
theorem residual_long_sq_le_sc {q : ℕ} {C2BS D η V : ℝ} {i J : ℕ}
    (hC2BS : 0 < C2BS) (hD : 10 ≤ D) (hLi : 10 ≤ LLayer D i)
    (hV_lo : LLayer D i / 2 ≤ V) (hV_hi : V ≤ 2 * LLayer D i)
    (hJ4 : 4 ≤ J) (hη0 : 0 < η) (hJH : HLoss (η * D * (J : ℝ) / V) ≤ (J : ℝ) - 2)
    (hBS2 : ∀ y : ℝ, 0 < y → y ≤ (J : ℝ) * (D / V) →
      0 ≤ gwWeight η ((J : ℝ) * (D / V)) y ∧
      gwWeight η ((J : ℝ) * (D / V)) y ≤
        C2BS * (1 + (y / ((J : ℝ) * (D / V))) * (1 - y / ((J : ℝ) * (D / V))) * HLoss (η * ((J : ℝ) * (D / V)))))
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    -(∑ p ∈ (Finset.Ioc ⌊zLayer D i⌋₊ ⌊Real.exp (((J : ℝ) * (D / V)) / 2)⌋₊).filter Nat.Prime,
      gwTerm χ η ((J : ℝ) * (D / V)) t (p ^ 2)).re ≤
      C2BS * (3 + 4 * (J : ℝ) + 3 * Real.log (LLayer D i)) := by
  set L : ℝ := LLayer D i
  set w : ℝ := D / V
  set h : ℝ := (J : ℝ) * w
  set S_sq_long := (Finset.Ioc ⌊zLayer D i⌋₊ ⌊Real.exp (h / 2)⌋₊).filter Nat.Prime
  have hD0 : 0 < D := by linarith
  have hL0 : 0 < L := by linarith
  have hV0 : 0 < V := by linarith
  have hw0 : 0 < w := div_pos hD0 hV0
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hJ4r : (4 : ℝ) ≤ J := by exact_mod_cast hJ4
  have hh0 : 0 < h := mul_pos hJ0 hw0
  have hL2 : 100 ≤ L ^ 2 := by nlinarith
  have hL4eq : L ^ 4 = L ^ 2 * L ^ 2 := by ring
  have hz_w : D / L ^ 4 < w := by
    dsimp [w]; rw [div_lt_div_iff₀ (by positivity) hV0]
    exact mul_lt_mul_of_pos_left (by nlinarith [hLi, hV_hi, hL2, hL4eq]) hD0
  set H1 : ℝ := HLoss (η * h)
  have hH1_pos : 0 < H1 := HLoss_pos (mul_pos hη0 hh0)
  have hH1_w : H1 / h ≤ 1 / w := by
    have hH1_le : H1 ≤ (J : ℝ) - 2 := by
      have heq : η * h = η * D * (J : ℝ) / V := by dsimp [h, w]; ring
      simpa [H1, heq] using hJH
    dsimp [h, w]; rw [div_le_div_iff₀ (mul_pos hJ0 (div_pos hD0 hV0)) (div_pos hD0 hV0)]
    nlinarith [div_pos hD0 hV0]
  refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_))
  have hterm : ∀ p ∈ S_sq_long,
      ‖gwTerm χ η h t (p ^ 2)‖ ≤
        (C2BS / 2) * (p : ℝ)⁻¹ + (C2BS / w) * (Real.log (p : ℝ) / (p : ℝ)) := by
    intro p hp
    obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have hl0 : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpr.one_lt)
    have hp_eh2 : (p : ℝ) ≤ Real.exp (h / 2) := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp hIoc).2
    have h2lp_h : 2 * Real.log (p : ℝ) ≤ h := by
      have := Real.log_le_log hp0 hp_eh2; rw [Real.log_exp] at this; linarith
    have hbs := hBS2 (2 * Real.log (p : ℝ)) (by linarith) h2lp_h
    have hgw_ub : gwWeight η h (2 * Real.log (p : ℝ)) ≤ C2BS * (1 + 2 * Real.log (p : ℝ) / w) := by
      refine hbs.2.trans (mul_le_mul_of_nonneg_left ?_ hC2BS.le)
      have h1m : 1 - 2 * Real.log (p : ℝ) / h ≤ 1 := by
        linarith [div_nonneg (show 0 ≤ 2 * Real.log (p : ℝ) by linarith) hh0.le]
      have h1 : 2 * Real.log (p : ℝ) / h * (1 - 2 * Real.log (p : ℝ) / h) * H1 ≤
          2 * Real.log (p : ℝ) / h * H1 :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) h1m) hH1_pos.le
      have h2 : 2 * Real.log (p : ℝ) / h * H1 ≤ 2 * Real.log (p : ℝ) / w := by
        rw [show 2 * Real.log (p : ℝ) / h * H1 = 2 * Real.log (p : ℝ) * (H1 / h) by ring,
          div_eq_mul_inv (2 * Real.log (p : ℝ)) w]
        exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hH1_w) (by linarith)
      change 1 + 2 * Real.log (p : ℝ) / h * (1 - 2 * Real.log (p : ℝ) / h) * H1 ≤ 1 + 2 * Real.log (p : ℝ) / w
      linarith
    rw [gwTerm_prime_sq_sc χ hpr, norm_mul, norm_mul, norm_dirWave (Nat.one_le_pow 2 p hpr.one_le), mul_one]
    refine (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hbs.1 (by positivity))]
    exact (div_le_div_of_nonneg_right hgw_ub (by positivity)).trans_eq (by field_simp [hp0.ne', hw0.ne'])
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hinv_sum : ∑ p ∈ S_sq_long, (p : ℝ)⁻¹ ≤ 6 + 2 * (J : ℝ) + 6 * Real.log L := by
    have hz1 : 1 < zLayer D i := Real.one_lt_exp_iff.mpr (by positivity)
    have hlogz_le : Real.log (zLayer D i) ≤ h / 2 := by rw [zLayer, Real.log_exp]; dsimp [h]; nlinarith [hz_w, hJ4r]
    have h1 := sum_inv_prime_gt_le hz1 hlogz_le S_sq_long fun p hp => by
      obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
      refine ⟨hpr, (Nat.floor_lt (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp hIoc).1, ?_⟩
      have hle := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp hIoc).2
      have := Real.log_le_log (by exact_mod_cast hpr.pos) hle; rwa [Real.log_exp] at this
    rw [zLayer, Real.log_exp] at h1
    have hratio : (h / 2) / (D / L ^ 4) ≤ (J : ℝ) * L ^ 3 := by
      rw [show (h / 2) / (D / L ^ 4) = ((J : ℝ) * L ^ 4) / (2 * V) by dsimp [h, w]; field_simp [hD0.ne', hV0.ne', hL0.ne'],
        div_le_iff₀ (by positivity)]
      have : (J : ℝ) * L ^ 4 = (J : ℝ) * L ^ 3 * L := by ring
      nlinarith [hV_lo, show (0 : ℝ) < (J : ℝ) * L ^ 3 by positivity]
    have hlog_r : Real.log ((h / 2) / (D / L ^ 4)) ≤ (J : ℝ) + 3 * Real.log L := by
      have h1' := Real.log_le_log (by positivity) hratio
      rw [Real.log_mul hJ0.ne' (by positivity), Real.log_pow] at h1'
      have hlogJ : Real.log (J : ℝ) ≤ (J : ℝ) := by linarith [Real.log_le_sub_one_of_pos hJ0]
      push_cast at h1'; linarith
    linarith
  have hlog_sum : ∑ p ∈ S_sq_long, Real.log (p : ℝ) / (p : ℝ) ≤ 5 * (h / 2) := by
    have hsub : S_sq_long ⊆ (Finset.Icc 2 ⌊Real.exp (h / 2)⌋₊).filter Nat.Prime := fun p hp => by
      obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, (Finset.mem_Ioc.mp hIoc).2⟩, hpr⟩
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
      div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)) (Nat.cast_nonneg _)).trans
      (sum_log_div_prime_le_z (Real.one_le_exp (by linarith)))
    rwa [Real.log_exp] at h1
  have hpart1 : (C2BS / 2) * ∑ p ∈ S_sq_long, (p : ℝ)⁻¹ ≤ C2BS * (3 + (J : ℝ) + 3 * Real.log L) := by
    linarith [mul_le_mul_of_nonneg_left hinv_sum (by positivity : 0 ≤ C2BS / 2)]
  have hpart2 : (C2BS / w) * ∑ p ∈ S_sq_long, Real.log (p : ℝ) / (p : ℝ) ≤ C2BS * (3 * (J : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_left hlog_sum (div_nonneg hC2BS.le hw0.le)
    rw [show (C2BS / w) * (5 * (h / 2)) = C2BS * ((5 / 2 : ℝ) * (J : ℝ)) by dsimp [h]; field_simp [hw0.ne']] at hm
    nlinarith [hC2BS, hJ0]
  linarith

end MertensRH
