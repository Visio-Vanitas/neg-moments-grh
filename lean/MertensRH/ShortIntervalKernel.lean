import Conjectures.NegMoments.ExpsumUniformGrhClosure

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Author: Anon.
Short-interval oscillatory Mellin kernel `Kint` and its four uniform bounds
(support length, stationary phase, off-stationary monotone phase, and high-height decay).
-/
namespace MertensRH
open MeasureTheory Complex Real Set Filter Finset
open scoped Topology

/-- Short-interval oscillatory Mellin kernel obtained by subtracting the smooth prefix
    kernels at `z2 = ⌊x + y⌋₊ + 1/2` and `z1 = ⌊x⌋₊ + 1/2`. -/
noncomputable def Kint (z1 z2 β : ℝ) (s : ℂ) : ℂ :=
  ExpsumKernel.Kω (4 * z2) (2 * Real.pi * β * z2) s -
    ((z1 / z2 : ℝ) : ℂ) ^ s * ExpsumKernel.Kω (4 * z1) (2 * Real.pi * β * z1) s

private lemma wH_antitone_si {H : ℝ} (hH : 0 < H) : Antitone (ExpsumKernel.wH H) :=
  (MellinBounds.wt_props ExpsumKernel.f0_contDiff.continuous ExpsumKernel.f0_nonneg
    ExpsumKernel.f0_integral hH).2.2

private lemma Kint_eq_diff_kern {z1 z2 β σ t : ℝ} (hz1 : 1 ≤ z1) (h12 : z1 < z2)
    (hσ_lo : 1 / 2 ≤ σ) :
    let v0 : ℝ := z1 / z2
    let v_lo : ℝ := (z1 - 1 / 4) / z2
    let ω : ℝ := 2 * Real.pi * β * z2
    let w2 : ℝ → ℝ := ExpsumKernel.wH (4 * z2)
    let w1 : ℝ → ℝ := fun v => ExpsumKernel.wH (4 * z1) (v / v0)
    Kint z1 z2 β ((σ : ℂ) + (t : ℂ) * Complex.I) =
      (∫ v in v_lo..1, MellinBounds.kern w2 σ ω t v) -
        (∫ v in v_lo..1, MellinBounds.kern w1 σ ω t v) := by
  intro v0 v_lo ω w2 w1
  have hz1_pos : 0 < z1 := by linarith
  have hz2_pos : 0 < z2 := by linarith
  have hv0_pos : 0 < v0 := div_pos hz1_pos hz2_pos
  have hv0_le1 : v0 ≤ 1 := (div_le_one hz2_pos).mpr h12.le
  have hvlo_pos : 0 < v_lo := div_pos (by linarith) hz2_pos
  have hvlo_le_v0 : v_lo ≤ v0 := div_le_div_of_nonneg_right (by linarith) hz2_pos.le
  have hvlo_le1 : v_lo ≤ 1 := hvlo_le_v0.trans hv0_le1
  have hw2_anti : Antitone w2 := wH_antitone_si (by linarith)
  have hw2_nn : ∀ v, 0 ≤ w2 v := ExpsumKernel.wH_nonneg (by linarith)
  have hw2_le1 : ∀ v, w2 v ≤ 1 := ExpsumKernel.wH_le_one (by linarith)
  have hw1_anti : Antitone w1 := fun a b hab =>
    wH_antitone_si (by linarith) (div_le_div_of_nonneg_right hab hv0_pos.le)
  have hw1_nn : ∀ v, 0 ≤ w1 v := fun v => ExpsumKernel.wH_nonneg (by linarith) (v / v0)
  have hw1_le1 : ∀ v, w1 v ≤ 1 := fun v => ExpsumKernel.wH_le_one (by linarith) (v / v0)
  have hK2 : ExpsumKernel.Kω (4 * z2) ω ((σ : ℂ) + (t : ℂ) * Complex.I) =
      ∫ v in (0 : ℝ)..1, MellinBounds.kern w2 σ ω t v :=
    ExpsumKernel.Kω_eq_kern_integral
  have hK1 : ((v0 : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) *
      ExpsumKernel.Kω (4 * z1) (2 * Real.pi * β * z1) ((σ : ℂ) + (t : ℂ) * Complex.I) =
      ∫ v in (0 : ℝ)..1, MellinBounds.kern w1 σ ω t v := by
    rw [ExpsumKernel.Kω_eq_kern_integral, ← intervalIntegral.integral_const_mul]
    have hcongr : ∫ u in (0 : ℝ)..1,
          ((v0 : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) *
            MellinBounds.kern (MellinBounds.wt ExpsumKernel.f0 (4 * z1)) σ (2 * Real.pi * β * z1) t u =
        ∫ u in (0 : ℝ)..1, v0 • MellinBounds.kern w1 σ ω t (v0 * u) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => ?_)
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      have hu0 : 0 < u := hu.1
      have hcpow : ((v0 : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) =
          ((v0 ^ σ : ℝ) : ℂ) * Complex.exp (((t * Real.log v0 : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hv0_pos.ne'),
          ← Complex.ofReal_log hv0_pos.le, Real.rpow_def_of_pos hv0_pos, Complex.ofReal_exp,
          ← Complex.exp_add]
        congr 1; push_cast; ring
      have hrpow : v0 ^ σ * u ^ (σ - 1) = v0 * (v0 * u) ^ (σ - 1) := by
        rw [Real.mul_rpow hv0_pos.le hu0.le, ← mul_assoc, mul_comm v0 (v0 ^ (σ - 1)),
          ← Real.rpow_add_one hv0_pos.ne', sub_add_cancel]
      have hω1 : 2 * Real.pi * β * z1 = ω * v0 := by dsimp [ω, v0]; field_simp [hz2_pos.ne']
      have hph : Complex.exp (((t * Real.log v0 : ℝ) : ℂ) * Complex.I) *
          MellinBounds.ph (2 * Real.pi * β * z1) t u = MellinBounds.ph ω t (v0 * u) := by
        unfold MellinBounds.ph
        rw [hω1, ← Complex.exp_add, Real.log_mul hv0_pos.ne' hu0.ne']
        congr 1; push_cast; ring
      have hw1_u : w1 (v0 * u) = MellinBounds.wt ExpsumKernel.f0 (4 * z1) u := by
        show ExpsumKernel.wH (4 * z1) (v0 * u / v0) = ExpsumKernel.wH (4 * z1) u
        rw [mul_div_cancel_left₀ u hv0_pos.ne']
      unfold MellinBounds.kern
      rw [Complex.real_smul, Complex.real_smul, Complex.real_smul, hcpow, hw1_u]
      have hre : ((v0 ^ σ : ℝ) : ℂ) * ((MellinBounds.wt ExpsumKernel.f0 (4 * z1) u * u ^ (σ - 1) : ℝ) : ℂ) =
          ((v0 : ℝ) : ℂ) * ((MellinBounds.wt ExpsumKernel.f0 (4 * z1) u * (v0 * u) ^ (σ - 1) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
        calc v0 ^ σ * (MellinBounds.wt ExpsumKernel.f0 (4 * z1) u * u ^ (σ - 1))
            = MellinBounds.wt ExpsumKernel.f0 (4 * z1) u * (v0 ^ σ * u ^ (σ - 1)) := by ring
          _ = MellinBounds.wt ExpsumKernel.f0 (4 * z1) u * (v0 * (v0 * u) ^ (σ - 1)) := by rw [hrpow]
          _ = v0 * (MellinBounds.wt ExpsumKernel.f0 (4 * z1) u * (v0 * u) ^ (σ - 1)) := by ring
      calc ((v0 ^ σ : ℝ) : ℂ) * Complex.exp (((t * Real.log v0 : ℝ) : ℂ) * Complex.I) *
            (((MellinBounds.wt ExpsumKernel.f0 (4 * z1) u * u ^ (σ - 1) : ℝ) : ℂ) *
              MellinBounds.ph (2 * Real.pi * β * z1) t u)
          = (((v0 ^ σ : ℝ) : ℂ) * ((MellinBounds.wt ExpsumKernel.f0 (4 * z1) u * u ^ (σ - 1) : ℝ) : ℂ)) *
              (Complex.exp (((t * Real.log v0 : ℝ) : ℂ) * Complex.I) *
                MellinBounds.ph (2 * Real.pi * β * z1) t u) := by ring
        _ = ((v0 : ℝ) : ℂ) * (((MellinBounds.wt ExpsumKernel.f0 (4 * z1) u * (v0 * u) ^ (σ - 1) : ℝ) : ℂ) *
              MellinBounds.ph ω t (v0 * u)) := by rw [hre, hph]; ring
    rw [hcongr, intervalIntegral.integral_smul,
      intervalIntegral.integral_comp_mul_left (fun v => MellinBounds.kern w1 σ ω t v) hv0_pos.ne',
      smul_smul, mul_inv_cancel₀ hv0_pos.ne', one_smul, mul_zero, mul_one]
    have hzero : ∫ v in v0..1, MellinBounds.kern w1 σ ω t v = 0 := by
      have h0 : ∫ v in v0..1, MellinBounds.kern w1 σ ω t v = ∫ _v in v0..1, (0 : ℂ) := by
        refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun v hv => ?_)
        rw [uIoc_of_le hv0_le1] at hv
        have h1le : 1 ≤ v / v0 := (one_le_div hv0_pos).mpr hv.1.le
        have hw0 : w1 v = 0 := ExpsumKernel.wH_eq_zero (by linarith) h1le
        simp [MellinBounds.kern, hw0]
      rw [h0, intervalIntegral.integral_zero]
    rw [← add_zero (∫ v in (0 : ℝ)..v0, MellinBounds.kern w1 σ ω t v), ← hzero,
      intervalIntegral.integral_add_adjacent_intervals
        (MellinBounds.kern_int hw1_anti hw1_nn hw1_le1 hσ_lo ω t le_rfl hv0_pos.le)
        (MellinBounds.kern_int hw1_anti hw1_nn hw1_le1 hσ_lo ω t hv0_pos.le hv0_le1)]
  unfold Kint
  rw [show 2 * Real.pi * β * z2 = ω from rfl, hK2, show z1 / z2 = v0 from rfl, hK1]
  rw [← intervalIntegral.integral_add_adjacent_intervals
        (MellinBounds.kern_int hw2_anti hw2_nn hw2_le1 hσ_lo ω t le_rfl hvlo_pos.le)
        (MellinBounds.kern_int hw2_anti hw2_nn hw2_le1 hσ_lo ω t hvlo_pos.le hvlo_le1),
      ← intervalIntegral.integral_add_adjacent_intervals
        (MellinBounds.kern_int hw1_anti hw1_nn hw1_le1 hσ_lo ω t le_rfl hvlo_pos.le)
        (MellinBounds.kern_int hw1_anti hw1_nn hw1_le1 hσ_lo ω t hvlo_pos.le hvlo_le1)]
  have heq_lo : ∫ v in (0 : ℝ)..v_lo, MellinBounds.kern w2 σ ω t v =
      ∫ v in (0 : ℝ)..v_lo, MellinBounds.kern w1 σ ω t v := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun v hv => ?_)
    rw [uIoc_of_le hvlo_pos.le] at hv
    have hv2 : v ≤ 1 - 1 / (4 * z2) := by
      refine hv.2.trans ?_
      dsimp [v_lo]; field_simp [hz2_pos.ne']; linarith
    have hv1 : v / v0 ≤ 1 - 1 / (4 * z1) := by
      refine (div_le_div_of_nonneg_right hv.2 hv0_pos.le).trans ?_
      dsimp [v_lo, v0]; field_simp [hz1_pos.ne', hz2_pos.ne']; linarith
    have hw2_1 : w2 v = 1 := ExpsumKernel.wH_eq_one (by linarith) hv2
    have hw1_1 : w1 v = 1 := ExpsumKernel.wH_eq_one (by linarith) hv1
    simp [MellinBounds.kern, hw2_1, hw1_1]
  rw [heq_lo]; ring

private lemma norm_Kint_le_of_phase_bound {z1 z2 β σ t M : ℝ}
    (hz1 : 1 ≤ z1) (h12 : z1 < z2) (hvlo_ge : 1 / 4 ≤ (z1 - 1 / 4) / z2)
    (hσ_lo : 1 / 2 ≤ σ) (hσ_hi : σ ≤ 3 / 4) (_hM : 0 ≤ M)
    (hph : ∀ c ∈ Icc ((z1 - 1 / 4) / z2) 1,
      ‖∫ v in ((z1 - 1 / 4) / z2)..c, MellinBounds.ph (2 * Real.pi * β * z2) t v‖ ≤ M) :
    ‖Kint z1 z2 β ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 4 * M := by
  set v0 : ℝ := z1 / z2
  set v_lo : ℝ := (z1 - 1 / 4) / z2
  set ω : ℝ := 2 * Real.pi * β * z2
  set w2 : ℝ → ℝ := ExpsumKernel.wH (4 * z2)
  set w1 : ℝ → ℝ := fun v => ExpsumKernel.wH (4 * z1) (v / v0)
  have hz1_pos : 0 < z1 := by linarith
  have hz2_pos : 0 < z2 := by linarith
  have hv0_pos : 0 < v0 := div_pos hz1_pos hz2_pos
  have hvlo_pos : 0 < v_lo := by linarith
  have hvlo_le1 : v_lo ≤ 1 := (div_le_div_of_nonneg_right (by linarith) hz2_pos.le).trans
    ((div_le_one hz2_pos).mpr h12.le)
  have hphi_int : IntervalIntegrable (MellinBounds.ph ω t) volume v_lo 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hvlo_le1]; unfold MellinBounds.ph
    have hl : ContinuousOn Real.log (Icc v_lo 1) :=
      Real.continuousOn_log.mono fun v hv => (hvlo_pos.trans_le hv.1).ne'
    fun_prop
  have hvlo_pow : v_lo ^ (σ - 1) ≤ 2 := by
    have h1 : v_lo ^ (σ - 1) ≤ (1 / 4 : ℝ) ^ (σ - 1) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hvlo_ge (by linarith)
    have h2 : (1 / 4 : ℝ) ^ (σ - 1) ≤ (1 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    have h3 : (1 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) = 2 := by
      rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
        ← Real.sqrt_eq_rpow]; norm_num
    linarith
  have hbound_w : ∀ (w : ℝ → ℝ), Antitone w → (∀ v, 0 ≤ w v) → (∀ v, w v ≤ 1) →
      ‖∫ v in v_lo..1, MellinBounds.kern w σ ω t v‖ ≤ 2 * M := fun w hanti hnn hle1 => by
    have he : AntitoneOn (fun v => w v * v ^ (σ - 1)) (Icc v_lo 1) := fun a ha b hb hab =>
      mul_le_mul (hanti hab) (Real.rpow_le_rpow_of_nonpos (hvlo_pos.trans_le ha.1) hab (by linarith))
        (Real.rpow_nonneg (hvlo_pos.le.trans hb.1) _) (hnn a)
    obtain ⟨c, hc, habel⟩ := exists_le_const_mul_norm_intervalIntegral_of_nonneg_of_antitoneOn
      (f := fun v => w v * v ^ (σ - 1)) hvlo_le1 (mul_nonneg (hnn 1) (Real.rpow_nonneg zero_le_one _))
      he hphi_int
    have hcoef : w v_lo * v_lo ^ (σ - 1) ≤ 2 :=
      (mul_le_of_le_one_left (Real.rpow_nonneg hvlo_pos.le _) (hle1 v_lo)).trans hvlo_pow
    exact habel.trans (mul_le_mul hcoef (hph c hc) (norm_nonneg _) (by norm_num))
  rw [Kint_eq_diff_kern hz1 h12 hσ_lo]
  have hb2 := hbound_w w2 (wH_antitone_si (by linarith)) (ExpsumKernel.wH_nonneg (by linarith))
    (ExpsumKernel.wH_le_one (by linarith))
  have hb1 := hbound_w w1 (fun a b hab => wH_antitone_si (by linarith) (div_le_div_of_nonneg_right hab hv0_pos.le))
    (fun v => ExpsumKernel.wH_nonneg (by linarith) (v / v0))
    (fun v => ExpsumKernel.wH_le_one (by linarith) (v / v0))
  have hsub := norm_sub_le (∫ v in v_lo..1, MellinBounds.kern w2 σ ω t v)
    (∫ v in v_lo..1, MellinBounds.kern w1 σ ω t v)
  exact hsub.trans (by linarith [hb2, hb1])

private lemma phase_derivs_si {v_lo c ω t : ℝ} (hvlo_pos : 0 < v_lo) :
    let F : ℝ → ℝ := fun v => ω * v + t * Real.log v
    let P : ℝ → ℝ := fun v => ω + t / v
    let Q : ℝ → ℝ := fun v => -t / v ^ 2
    (∀ v ∈ Icc v_lo c, HasDerivAt F (P v) v) ∧
    (∀ v ∈ Icc v_lo c, HasDerivAt P (Q v) v) ∧
    ContinuousOn Q (Icc v_lo c) := by
  intro F P Q
  have hvpos : ∀ v ∈ Icc v_lo c, 0 < v := fun v hv => lt_of_lt_of_le hvlo_pos hv.1
  refine ⟨fun v hv => ?_, fun v hv => ?_,
    continuousOn_const.div (continuousOn_id.pow 2) fun v hv => pow_ne_zero 2 (hvpos v hv).ne'⟩
  · have h1 := ((hasDerivAt_id v).const_mul ω).add ((Real.hasDerivAt_log (hvpos v hv).ne').const_mul t)
    have hEq : ω * 1 + t * v⁻¹ = P v := by dsimp [P]; rw [mul_one, div_eq_mul_inv]
    exact hEq ▸ h1
  · have h1 := ((hasDerivAt_const v t).div (hasDerivAt_id v) (hvpos v hv).ne').const_add ω
    have hEq : (0 * v - t * 1) / v ^ 2 = Q v := by dsimp [Q]; ring
    exact hEq ▸ h1

/-- Unified four-regime bounds on the short-interval oscillatory Mellin kernel `Kint`:
(1) support-length bound `≤ 9 * (y / x)` (and `≤ 9`);
(2) off-stationary monotone-phase bound `≤ 16 / m` whenever `|ω v + t| ≥ m` on `[v_lo, 1]`;
(3) stationary-phase bound `≤ 256 / √(1 + |ω|)`;
(4) high-height decay `≤ 840 * (4 z2 + |ω|)^2 / t^2`. -/
theorem Kint_bounds {x y β σ t : ℝ} (hx : 4 ≤ x) (hy1 : 1 ≤ y) (hyx : y ≤ x)
    (hσ_lo : 1 / 2 ≤ σ) (hσ_hi : σ ≤ 3 / 4) :
    let z1 : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
    let z2 : ℝ := (⌊x + y⌋₊ : ℝ) + 1 / 2
    let v_lo : ℝ := (z1 - 1 / 4) / z2
    let ω : ℝ := 2 * Real.pi * β * z2
    ‖Kint z1 z2 β ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 9 * (y / x) ∧
    (∀ m : ℝ, 0 < m → (∀ v ∈ Icc v_lo 1, m ≤ |ω * v + t|) →
      ‖Kint z1 z2 β ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 16 / m) ∧
    ‖Kint z1 z2 β ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 256 / Real.sqrt (1 + |ω|) ∧
    (t ≠ 0 → ‖Kint z1 z2 β ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 840 * (4 * z2 + |ω|) ^ 2 / t ^ 2) := by
  intro z1 z2 v_lo ω
  have hx0 : 0 < x := by linarith
  have hfl1_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0.le
  have hfl1_gt : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
  have hfl2_le : (⌊x + y⌋₊ : ℝ) ≤ x + y := Nat.floor_le (by linarith)
  have hfl2_gt : x + y - 1 < (⌊x + y⌋₊ : ℝ) := Nat.sub_one_lt_floor (x + y)
  have hz1_ge : 1 ≤ z1 := by dsimp [z1]; linarith
  have hz1_pos : 0 < z1 := by linarith
  have h12 : z1 < z2 := by
    have hlt : ⌊x⌋₊ < ⌊x + y⌋₊ := by
      have : ⌊x⌋₊ + 1 ≤ ⌊x + y⌋₊ := Nat.le_floor (by push_cast; linarith)
      omega
    have hlt_r : (⌊x⌋₊ : ℝ) < (⌊x + y⌋₊ : ℝ) := by exact_mod_cast hlt
    dsimp [z1, z2]; linarith
  have hz2_pos : 0 < z2 := by linarith
  have hvlo_ge : 1 / 4 ≤ v_lo := by
    rw [show v_lo = (z1 - 1 / 4) / z2 from rfl, div_le_div_iff₀ (by norm_num) hz2_pos]
    dsimp [z1, z2]; linarith
  have hvlo_pos : 0 < v_lo := by linarith
  have hvlo_le1 : v_lo ≤ 1 := (div_le_one hz2_pos).mpr (by linarith)
  have hlen : 1 - v_lo ≤ (9 / 4 : ℝ) * (y / x) := by
    have hnum : z2 - z1 + 1 / 4 ≤ (9 / 4 : ℝ) * y := by dsimp [z1, z2]; linarith
    have hz2_ge : x ≤ z2 := by dsimp [z2]; linarith
    have h1 : 1 - v_lo = (z2 - z1 + 1 / 4) / z2 := by dsimp [v_lo]; field_simp [hz2_pos.ne']; ring
    rw [h1]
    exact ((div_le_div_of_nonneg_right hnum hz2_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) hx0 hz2_ge)).trans_eq (by ring)
  -- (1) Support-length bound
  have hbd1 : ‖Kint z1 z2 β ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 9 * (y / x) := by
    have hph_len : ∀ c ∈ Icc v_lo 1, ‖∫ v in v_lo..c, MellinBounds.ph ω t v‖ ≤ 1 - v_lo := fun c hc => by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := v_lo) (b := c)
        (fun v _ => (MellinBounds.norm_ph ω t v).le)
      rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hc.1)] at h1
      linarith [hc.2]
    exact (norm_Kint_le_of_phase_bound hz1_ge h12 hvlo_ge hσ_lo hσ_hi (sub_nonneg.mpr hvlo_le1) hph_len).trans
      (by linarith)
  -- (2) Off-stationary monotone-phase bound
  have hbd2 : ∀ m : ℝ, 0 < m → (∀ v ∈ Icc v_lo 1, m ≤ |ω * v + t|) →
      ‖Kint z1 z2 β ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 16 / m := fun m hm hphase => by
    have hph : ∀ c ∈ Icc v_lo 1, ‖∫ v in v_lo..c, MellinBounds.ph ω t v‖ ≤ 4 / m := fun c hc => by
      obtain ⟨dF, dP, cQ⟩ := phase_derivs_si (c := c) (ω := ω) (t := t) hvlo_pos
      have hmono : (∀ v ∈ Icc v_lo c, 0 ≤ -t / v ^ 2) ∨ (∀ v ∈ Icc v_lo c, -t / v ^ 2 ≤ 0) := by
        rcases le_total t 0 with ht | ht
        · exact Or.inl fun v _ => div_nonneg (by linarith) (sq_nonneg _)
        · exact Or.inr fun v _ => div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      refine MellinBounds.vanDerCorput_integral_first_deriv hc.1 hm dF dP cQ hmono fun v hv => ?_
      have hv_in : v ∈ Icc v_lo 1 := ⟨hv.1, hv.2.trans hc.2⟩
      have hv0 : 0 < v := lt_of_lt_of_le hvlo_pos hv.1
      have hPeq : ω + t / v = (ω * v + t) / v := by field_simp [hv0.ne']
      rw [hPeq, abs_div, abs_of_pos hv0]
      exact (hphase v hv_in).trans (le_div_self (abs_nonneg _) hv0 hv_in.2)
    exact (norm_Kint_le_of_phase_bound hz1_ge h12 hvlo_ge hσ_lo hσ_hi (by positivity) hph).trans_eq (by ring)
  -- (3) Stationary-phase bound
  have hbd3 : ‖Kint z1 z2 β ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 256 / Real.sqrt (1 + |ω|) := by
    by_cases hω1 : |ω| ≤ 1
    · have hsq : Real.sqrt (1 + |ω|) ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith
      have hyx_le : y / x ≤ 1 := (div_le_one hx0).mpr hyx
      calc ‖Kint z1 z2 β ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 9 * (y / x) := hbd1
        _ ≤ 9 := by linarith
        _ ≤ 256 / 2 := by norm_num
        _ ≤ 256 / Real.sqrt (1 + |ω|) := div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by positivity)) hsq
    · have hω_gt1 : 1 < |ω| := lt_of_not_ge hω1
      have hsq_le : Real.sqrt (1 + |ω|) ≤ Real.sqrt 2 * Real.sqrt |ω| := by
        rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith)
      by_cases ht_ge : |ω| / 8 ≤ |t|
      · have ht_pos : 0 < |t| := by linarith
        have hph2 : ∀ c ∈ Icc v_lo 1, ‖∫ v in v_lo..c, MellinBounds.ph ω t v‖ ≤ 8 / Real.sqrt |t| := fun c hc => by
          obtain ⟨dF, dP, cQ⟩ := phase_derivs_si (c := c) (ω := ω) (t := t) hvlo_pos
          refine MellinBounds.vanDerCorput_integral_second_deriv hc.1 ht_pos dF dP cQ fun v hv => ?_
          have hv0 : 0 < v := lt_of_lt_of_le hvlo_pos hv.1
          have hv1 : v ≤ 1 := hv.2.trans hc.2
          rw [abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hv0)]
          exact le_div_self (abs_nonneg _) (sq_pos_of_pos hv0) (by nlinarith)
        have h32 := norm_Kint_le_of_phase_bound hz1_ge h12 hvlo_ge hσ_lo hσ_hi (by positivity) hph2
        have hsq_t : Real.sqrt |ω| / Real.sqrt 8 ≤ Real.sqrt |t| := by
          rw [← Real.sqrt_div (abs_nonneg _)]; exact Real.sqrt_le_sqrt ht_ge
        have hsq_comb : Real.sqrt (1 + |ω|) ≤ 4 * Real.sqrt |t| := by
          have h8 : Real.sqrt 2 * Real.sqrt 8 = 4 := by
            rw [← Real.sqrt_mul (by norm_num)]; norm_num
          have h1 : Real.sqrt 2 * Real.sqrt |ω| ≤ Real.sqrt 2 * (Real.sqrt 8 * Real.sqrt |t|) := by
            apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
            exact (div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 8))).mp hsq_t |>.trans_eq (mul_comm _ _)
          linarith [hsq_le, h1, show Real.sqrt 2 * (Real.sqrt 8 * Real.sqrt |t|) = 4 * Real.sqrt |t| by rw [← mul_assoc, h8]]
        calc ‖Kint z1 z2 β ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 4 * (8 / Real.sqrt |t|) := h32
          _ = 128 / (4 * Real.sqrt |t|) := by ring
          _ ≤ 128 / Real.sqrt (1 + |ω|) := div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by positivity)) hsq_comb
          _ ≤ 256 / Real.sqrt (1 + |ω|) := div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
      · have ht_lt : |t| < |ω| / 8 := lt_of_not_ge ht_ge
        have hm : ∀ v ∈ Icc v_lo 1, |ω| / 8 ≤ |ω * v + t| := fun v hv => by
          have h1 : |ω * v| - |t| ≤ |ω * v + t| := by
            have := abs_sub_abs_le_abs_sub (ω * v) (-t); simpa only [abs_neg, sub_neg_eq_add] using this
          have h2 : |ω| / 4 ≤ |ω * v| := by
            rw [abs_mul ω v, abs_of_pos (lt_of_lt_of_le hvlo_pos hv.1)]
            nlinarith [hvlo_ge, hv.1, abs_nonneg ω]
          linarith
        have h128 := hbd2 (|ω| / 8) (by linarith) hm
        have hsq_le_w : Real.sqrt (1 + |ω|) ≤ 2 * |ω| := by
          have h1 : 1 + |ω| ≤ (2 * |ω|) ^ 2 := by nlinarith
          exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by linarith))
        calc ‖Kint z1 z2 β ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 16 / (|ω| / 8) := h128
          _ = 256 / (2 * |ω|) := by ring
          _ ≤ 256 / Real.sqrt (1 + |ω|) := div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by positivity)) hsq_le_w
  exact ⟨hbd1, hbd2, hbd3, fun ht => by
    unfold Kint
    rw [show 2 * Real.pi * β * z2 = ω from rfl]
    have hK2 := ExpsumKernel.norm_Kω_le_high (H := 4 * z2) (ω := ω) (σ := σ) (t := t)
      (by linarith) (by linarith) ht
    have hK1 := ExpsumKernel.norm_Kω_le_high (H := 4 * z1) (ω := 2 * Real.pi * β * z1) (σ := σ) (t := t)
      (by linarith) (by linarith) ht
    have hv0_le1 : z1 / z2 ≤ 1 := (div_le_one hz2_pos).mpr h12.le
    have hcp_le1 : ‖((z1 / z2 : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hz1_pos hz2_pos)]
      have hre : (((σ : ℂ) + (t : ℂ) * Complex.I)).re = σ := by simp
      rw [hre]; exact Real.rpow_le_one (div_pos hz1_pos hz2_pos).le hv0_le1 (by linarith)
    have hω1_le : |2 * Real.pi * β * z1| ≤ |ω| := by
      have heq : 2 * Real.pi * β * z1 = ω * (z1 / z2) := by dsimp [ω]; field_simp [hz2_pos.ne']
      rw [heq, abs_mul, abs_of_pos (div_pos hz1_pos hz2_pos)]
      exact mul_le_of_le_one_right (abs_nonneg _) hv0_le1
    have hK1' : ‖ExpsumKernel.Kω (4 * z1) (2 * Real.pi * β * z1) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        420 * (4 * z2 + |ω|) ^ 2 / t ^ 2 := by
      refine hK1.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg t))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by norm_num)
    have hprod : ‖((z1 / z2 : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) *
        ExpsumKernel.Kω (4 * z1) (2 * Real.pi * β * z1) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        420 * (4 * z2 + |ω|) ^ 2 / t ^ 2 := by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hcp_le1).trans hK1'
    have hsub := norm_sub_le (ExpsumKernel.Kω (4 * z2) ω ((σ : ℂ) + (t : ℂ) * Complex.I))
      (((z1 / z2 : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) *
        ExpsumKernel.Kω (4 * z1) (2 * Real.pi * β * z1) ((σ : ℂ) + (t : ℂ) * Complex.I))
    exact hsub.trans ((add_le_add hK2 hprod).trans_eq (by ring))⟩

end MertensRH
