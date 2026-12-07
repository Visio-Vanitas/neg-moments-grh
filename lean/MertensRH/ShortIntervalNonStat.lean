import MertensRH.ShortIntervalKernel
import MertensRH.ShortIntervalDyadic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Author: Anon.
Non-stationary dyadic-block bounds and kernel-weighted average continuity/integrability
helpers for the short-interval vertical integral.
-/
namespace MertensRH
open MeasureTheory Complex Real Set Filter Finset
open scoped Topology

private lemma abs_add_ge_abs_of_mul_nonneg_si {a b : ℝ} (h : 0 ≤ a * b) : |b| ≤ |a + b| := by
  rcases le_total 0 b with hb | hb
  · rcases eq_or_lt_of_le hb with rfl | hb'
    · simp
    · have ha : 0 ≤ a := nonneg_of_mul_nonneg_left h hb'
      rw [abs_of_nonneg hb, abs_of_nonneg (by linarith)]; linarith
  · rcases eq_or_lt_of_le hb with rfl | hb'
    · simp
    · have ha : a ≤ 0 := nonpos_of_mul_nonneg_left h hb'
      rw [abs_of_nonpos hb, abs_of_nonpos (by linarith)]; linarith

/-- Continuous + integrable setup for `f(t) = ‖Kint(lineS η t)‖ * g(t)`. -/
lemma short_interval_kernel_integrable_setup
    (hGRH : DirichletGRH) (flag : Bool) {x y β η : ℝ} {l : ℕ} [NeZero l]
    (hx : 4 ≤ x) (hy1 : 1 ≤ y) (hη0 : 0 < η) (hη_hi : η ≤ 1 / 4) :
    let z1 : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
    let z2 : ℝ := (⌊x + y⌋₊ : ℝ) + 1 / 2
    let g (t : ℝ) : ℝ := (1 / ((ApAllModuli.primSet l).card : ℝ)) *
      ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖
    let f (t : ℝ) : ℝ := ‖Kint z1 z2 β (SingleModulusHybrid.lineS η t)‖ * g t
    Continuous g ∧ Continuous f ∧ (∀ t, g (-t) = g t) ∧ Integrable f ∧
    ((1 / ((ApAllModuli.primSet l).card : ℝ)) *
      ∑ χ ∈ ApAllModuli.primSet l,
        ∫ t : ℝ, ‖Kint z1 z2 β (SingleModulusHybrid.lineS η t)‖ *
          ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖ = ∫ t : ℝ, f t) := by
  intro z1 z2 g f
  have hz1_pos : 0 < z1 := by
    have : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by norm_num; linarith)
    dsimp [z1]; linarith
  have hz2_pos : 0 < z2 := by
    have : (1 : ℝ) ≤ (⌊x + y⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by norm_num; linarith)
    dsimp [z2]; linarith
  have hg_cont : Continuous g := continuous_const.mul (continuous_finsetSum _ fun χ _ =>
    CoarseBounds.continuous_norm_Fg_lineS hGRH flag χ hη0 hη_hi)
  have hg_even : ∀ t, g (-t) = g t := fun t => by
    dsimp only [g]; apply congrArg ((1 / ((ApAllModuli.primSet l).card : ℝ)) * ·)
    have h1 : ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η (-t))‖ =
        ∑ χ ∈ ApAllModuli.primSet l, ‖ApAllModuli.Fg flag χ⁻¹ (SingleModulusHybrid.lineS η t)‖ :=
      Finset.sum_congr rfl fun χ _ => ApAllModuli.norm_Fg_neg_t flag χ (σ := 1 / 2 + η) (t := t)
        (by linarith) (Or.inr fun h => by have := congrArg Complex.re h; simp at this; linarith)
    rw [h1]; exact CoarseBounds.primSet_inv_sum_eq l (fun χ => ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖)
  have hK_cont : Continuous (fun t : ℝ => ‖Kint z1 z2 β (SingleModulusHybrid.lineS η t)‖) := by
    have hline : Continuous (fun t : ℝ => SingleModulusHybrid.lineS η t) := by unfold SingleModulusHybrid.lineS; fun_prop
    have hopen : ∀ t, (0 : ℝ) < (SingleModulusHybrid.lineS η t).re := fun t => by simp [SingleModulusHybrid.lineS]; linarith
    have hK2 : Continuous (fun t => ExpsumKernel.Kω (4 * z2) (2 * Real.pi * β * z2) (SingleModulusHybrid.lineS η t)) :=
      continuous_iff_continuousAt.mpr fun t => ((ExpsumKernel.Kω_differentiableOn (by linarith)).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (hopen t))).continuousAt.comp hline.continuousAt
    have hK1 : Continuous (fun t => ExpsumKernel.Kω (4 * z1) (2 * Real.pi * β * z1) (SingleModulusHybrid.lineS η t)) :=
      continuous_iff_continuousAt.mpr fun t => ((ExpsumKernel.Kω_differentiableOn (by linarith)).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (hopen t))).continuousAt.comp hline.continuousAt
    have hcp : Continuous (fun t => ((z1 / z2 : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t)) :=
      continuous_iff_continuousAt.mpr fun t =>
        (differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr (div_pos hz1_pos hz2_pos).ne'))).continuousAt.comp
          hline.continuousAt
    exact (hK2.sub (hcp.mul hK1)).norm
  have hf_cont : Continuous f := hK_cont.mul hg_cont
  have hint_χ : ∀ χ ∈ ApAllModuli.primSet l, Integrable (fun t : ℝ =>
      ‖Kint z1 z2 β (SingleModulusHybrid.lineS η t)‖ * ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) := by
    intro χ _
    have hcs2 := (ExpsumKernel.oscillatory_contour_shift_exact hGRH flag χ (β := β) (by linarith : 1 ≤ x + y) le_rfl hη0 hη_hi).1
    have hcs1 := (ExpsumKernel.oscillatory_contour_shift_exact hGRH flag χ (β := β) (by linarith : 1 ≤ x) le_rfl hη0 hη_hi).1
    have hpos_z2 : 0 < z2 ^ (1 / 2 + η) := Real.rpow_pos_of_pos hz2_pos _
    have heq : (fun t : ℝ => ‖Kint z1 z2 β (SingleModulusHybrid.lineS η t)‖ * ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖) =
        fun t : ℝ => (z2 ^ (1 / 2 + η))⁻¹ *
          ‖(((z2 / (1 : ℕ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t)) *
              ExpsumKernel.Kω (4 * z2) (2 * Real.pi * β * z2) (SingleModulusHybrid.lineS η t) *
              ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t) -
            (((z1 / (1 : ℕ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t)) *
              ExpsumKernel.Kω (4 * z1) (2 * Real.pi * β * z1) (SingleModulusHybrid.lineS η t) *
              ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖ := by
      ext t
      have hcp1 : ((z1 : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t) =
          ((z2 : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t) * ((z1 / z2 : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t) := by
        rw [← Complex.mul_cpow_ofReal_nonneg hz2_pos.le (div_pos hz1_pos hz2_pos).le, ← Complex.ofReal_mul, mul_div_cancel₀ _ hz2_pos.ne']
      have hfac : (((z2 / (1 : ℕ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t)) *
            ExpsumKernel.Kω (4 * z2) (2 * Real.pi * β * z2) (SingleModulusHybrid.lineS η t) *
            ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t) -
          (((z1 / (1 : ℕ) : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t)) *
            ExpsumKernel.Kω (4 * z1) (2 * Real.pi * β * z1) (SingleModulusHybrid.lineS η t) *
            ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t) =
          ((z2 : ℝ) : ℂ) ^ (SingleModulusHybrid.lineS η t) * Kint z1 z2 β (SingleModulusHybrid.lineS η t) *
            ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t) := by
        simp only [Nat.cast_one, div_one]; rw [hcp1]; unfold Kint; ring
      rw [hfac, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hz2_pos,
        show (SingleModulusHybrid.lineS η t).re = 1 / 2 + η by simp [SingleModulusHybrid.lineS],
        ← mul_assoc, inv_mul_cancel_left₀ hpos_z2.ne']
    rw [heq]; exact (hcs2.sub hcs1).norm.const_mul _
  have heq : f = fun t => (1 / ((ApAllModuli.primSet l).card : ℝ)) *
      ∑ χ ∈ ApAllModuli.primSet l, ‖Kint z1 z2 β (SingleModulusHybrid.lineS η t)‖ *
        ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖ := by
    ext t; dsimp [f, g]
    rw [← mul_assoc, mul_comm ‖Kint z1 z2 β (SingleModulusHybrid.lineS η t)‖, mul_assoc, Finset.mul_sum]
  have hrew : (1 / ((ApAllModuli.primSet l).card : ℝ)) *
      ∑ χ ∈ ApAllModuli.primSet l, ∫ t : ℝ, ‖Kint z1 z2 β (SingleModulusHybrid.lineS η t)‖ *
        ‖ApAllModuli.Fg flag χ (SingleModulusHybrid.lineS η t)‖ = ∫ t : ℝ, f t := by
    rw [← MeasureTheory.integral_finsetSum _ hint_χ, ← MeasureTheory.integral_const_mul, ← heq]
  have hf_int : Integrable f := by
    rw [heq]; exact (MeasureTheory.integrable_finsetSum _ hint_χ).const_mul _
  exact ⟨hg_cont, hf_cont, hg_even, hf_int, hrew⟩

/-- Non-stationary kernel decay `‖Kint(lineS η t)‖ ≤ 128 / B` on a dyadic block `[B, 2B]` or
`[-2B, -B]` that avoids the stationary half-axis shell `[Ω/8, 2Ω]`. -/
lemma nonstat_Kint_le_div_B {x y β η B t : ℝ} (hx : 4 ≤ x) (hy1 : 1 ≤ y) (hyx : y ≤ x)
    (hη0 : 0 < η) (hη_hi : η ≤ 1 / 4) (hB0 : 0 < B) :
    let z1 : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
    let z2 : ℝ := (⌊x + y⌋₊ : ℝ) + 1 / 2
    let ω : ℝ := 2 * Real.pi * β * z2
    let Ω : ℝ := |ω|
    ((t ∈ Icc B (2 * B) ∧ (0 ≤ ω ∨ ¬ (Ω / 8 ≤ B ∧ B ≤ 2 * Ω))) ∨
     (t ∈ Icc (-(2 * B)) (-B) ∧ (ω ≤ 0 ∨ ¬ (Ω / 8 ≤ B ∧ B ≤ 2 * Ω)))) →
    ‖Kint z1 z2 β (SingleModulusHybrid.lineS η t)‖ ≤ 128 / B := by
  intro z1 z2 ω Ω hcase
  have hz2_pos : 0 < z2 := by
    have : (1 : ℝ) ≤ (⌊x + y⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by norm_num; linarith)
    dsimp [z2]; linarith
  have hvlo_ge13 : 1 / 3 ≤ (z1 - 1 / 4) / z2 := by
    have hfl1 := Nat.sub_one_lt_floor x; have hfl2 := Nat.floor_le (by linarith : 0 ≤ x + y)
    rw [div_le_div_iff₀ (by norm_num) hz2_pos]; dsimp [z1, z2]; linarith
  refine ((Kint_bounds (σ := 1 / 2 + η) (t := t) hx hy1 hyx (by linarith) (by linarith)).2.1 (B / 8) (by positivity) fun v hv => ?_).trans_eq (by ring)
  change B / 8 ≤ |ω * v + t|
  have hv_ge : 1 / 3 ≤ v := hvlo_ge13.trans hv.1
  rcases hcase with ⟨ht, hcond⟩ | ⟨ht, hcond⟩
  · rcases hcond with hω_nn | hnot
    · have h1 := abs_add_ge_abs_of_mul_nonneg_si (show 0 ≤ (ω * v) * t from
        mul_nonneg (mul_nonneg hω_nn (by linarith)) (by linarith [ht.1]))
      rw [abs_of_nonneg (show 0 ≤ t by linarith [ht.1])] at h1; linarith [ht.1]
    · by_cases hlt : B < Ω / 8
      · have h1 : |ω * v| - |t| ≤ |ω * v + t| := by simpa only [abs_neg, sub_neg_eq_add] using abs_sub_abs_le_abs_sub (ω * v) (-t)
        rw [abs_mul ω v, abs_of_pos (by linarith : 0 < v), abs_of_nonneg (show 0 ≤ t by linarith [ht.1])] at h1
        have hΩ_eq : |ω| = Ω := rfl
        nlinarith [ht.2, hv_ge, hlt, hΩ_eq]
      · have hgt : 2 * Ω < B := by by_contra hle; exact hnot ⟨le_of_not_gt hlt, le_of_not_gt hle⟩
        have h1 : |t| - |ω * v| ≤ |ω * v + t| := by simpa only [abs_neg, sub_neg_eq_add, add_comm] using abs_sub_abs_le_abs_sub t (-(ω * v))
        rw [abs_mul ω v, abs_of_pos (by linarith : 0 < v), abs_of_nonneg (show 0 ≤ t by linarith [ht.1])] at h1
        have hΩ_eq : |ω| = Ω := rfl
        nlinarith [ht.1, hv.2, hgt, hΩ_eq, abs_nonneg ω]
  · rcases hcond with hω_np | hnot
    · have h1 := abs_add_ge_abs_of_mul_nonneg_si (show 0 ≤ (ω * v) * t from
        mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hω_np (by linarith)) (by linarith [ht.2]))
      rw [abs_of_nonpos (show t ≤ 0 by linarith [ht.2])] at h1; linarith [ht.2]
    · by_cases hlt : B < Ω / 8
      · have h1 : |ω * v| - |t| ≤ |ω * v + t| := by simpa only [abs_neg, sub_neg_eq_add] using abs_sub_abs_le_abs_sub (ω * v) (-t)
        rw [abs_mul ω v, abs_of_pos (by linarith : 0 < v), abs_of_nonpos (show t ≤ 0 by linarith [ht.2])] at h1
        have hΩ_eq : |ω| = Ω := rfl
        nlinarith [ht.1, hv_ge, hlt, hΩ_eq]
      · have hgt : 2 * Ω < B := by by_contra hle; exact hnot ⟨le_of_not_gt hlt, le_of_not_gt hle⟩
        have h1 : |t| - |ω * v| ≤ |ω * v + t| := by simpa only [abs_neg, sub_neg_eq_add, add_comm] using abs_sub_abs_le_abs_sub t (-(ω * v))
        rw [abs_mul ω v, abs_of_pos (by linarith : 0 < v), abs_of_nonpos (show t ≤ 0 by linarith [ht.2])] at h1
        have hΩ_eq : |ω| = Ω := rfl
        nlinarith [ht.2, hv.2, hgt, hΩ_eq, abs_nonneg ω]

end MertensRH
