import MertensRH.APArithmetic
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Author: Anon.
Smooth-divisor convolution identity for the Möbius function and the exact
gcd-to-coprime decomposition of `apSum moebius` over smooth shifts.
-/
namespace MertensRH
open Finset

/-- `S`-smooth positive integers up to `N`. -/
def smoothSet (S : Finset ℕ) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun k => ∀ p ∈ k.primeFactors, p ∈ S)

/-- `S`-smooth positive divisors of `m`. -/
def smoothDivs (S : Finset ℕ) (m : ℕ) : Finset ℕ :=
  m.divisors.filter (fun k => ∀ p ∈ k.primeFactors, p ∈ S)

private lemma moebius_prime_pow_sum (p E : ℕ) (hp : p.Prime) :
    (∑ e ∈ Finset.range (E + 1),
      (ArithmeticFunction.moebius (p ^ (E - e)) : ℝ)) = if E = 0 then 1 else 0 := by
  cases E with
  | zero => simp
  | succ E' =>
    have hsplit : ∑ e ∈ Finset.range (E' + 2),
        (ArithmeticFunction.moebius (p ^ (E' + 1 - e)) : ℝ) =
        (∑ e ∈ Finset.range E', (ArithmeticFunction.moebius (p ^ (E' + 1 - e)) : ℝ)) +
        (ArithmeticFunction.moebius (p ^ (E' + 1 - E')) : ℝ) +
        (ArithmeticFunction.moebius (p ^ (E' + 1 - (E' + 1))) : ℝ) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
    rw [hsplit, show E' + 1 - (E' + 1) = 0 by omega, show E' + 1 - E' = 1 by omega]
    have hzero : ∑ e ∈ Finset.range E',
        (ArithmeticFunction.moebius (p ^ (E' + 1 - e)) : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      have he' : e < E' := Finset.mem_range.mp he
      have hne0 : E' + 1 - e ≠ 0 := by omega
      have hne1 : E' + 1 - e ≠ 1 := by omega
      simp [ArithmeticFunction.moebius_apply_prime_pow hp hne0, hne1]
    rw [hzero, zero_add, pow_zero, pow_one, ArithmeticFunction.moebius_apply_one,
      ArithmeticFunction.moebius_apply_prime hp]
    simp

/-- Exact convolution identity restricting `μ` to integers coprime to a finite prime set `S`. -/
theorem moebius_coprime_eq_sum_smoothDivs (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) : ∀ m : ℕ, 1 ≤ m →
      (if ∀ p ∈ S, ¬(p ∣ m) then (ArithmeticFunction.moebius m : ℝ) else 0) =
        ∑ k ∈ smoothDivs S m, (ArithmeticFunction.moebius (m / k) : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro m hm
    have hm0 : m ≠ 0 := by omega
    have hset : smoothDivs ∅ m = {1} := by
      ext k
      simp only [smoothDivs, Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton,
        Finset.notMem_empty, imp_false]
      constructor
      · rintro ⟨⟨hk, _⟩, hemp⟩
        have hk0 : k ≠ 0 := fun h0 => hm0 (Nat.eq_zero_of_zero_dvd (h0 ▸ hk))
        have hpf : k.primeFactors = ∅ := by
          ext q; simp only [Finset.notMem_empty, iff_false]; exact hemp q
        rcases Nat.primeFactors_eq_empty.mp hpf with h0 | h1
        · exact absurd h0 hk0
        · exact h1
      · rintro rfl
        exact ⟨⟨one_dvd m, hm0⟩, by simp⟩
    rw [hset, Finset.sum_singleton, Nat.div_one]
    simp
  | @insert p S hp_not ih =>
    intro m hm
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hm0 : m ≠ 0 := by omega
    let E : ℕ := m.factorization p
    let u : ℕ := m / p ^ E
    have hpow_dvd : p ^ E ∣ m := Nat.ordProj_dvd m p
    have hmu : p ^ E * u = m := Nat.mul_div_cancel' hpow_dvd
    have hu0 : u ≠ 0 := fun h0 => hm0 (by rw [← hmu, h0, mul_zero])
    have hu1 : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr hu0
    have hp_not_u : ¬(p ∣ u) := Nat.not_dvd_ordCompl hp hm0
    have hsum_bij :
        ∑ k ∈ smoothDivs (insert p S) m, (ArithmeticFunction.moebius (m / k) : ℝ) =
        ∑ x ∈ Finset.range (E + 1) ×ˢ smoothDivs S u,
          (ArithmeticFunction.moebius (m / (p ^ x.1 * x.2)) : ℝ) := by
      symm
      refine Finset.sum_bij (fun x _ => p ^ x.1 * x.2) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro x hx
        rcases Finset.mem_product.mp hx with ⟨he, hk'⟩
        have heE : x.1 ≤ E := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
        rcases Finset.mem_filter.mp hk' with ⟨hk'd, hk's⟩
        have hk'u : x.2 ∣ u := (Nat.mem_divisors.mp hk'd).1
        refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hm0⟩, ?_⟩
        · rw [← hmu]; exact mul_dvd_mul (Nat.pow_dvd_pow p heE) hk'u
        · intro q hq
          have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
          have hq_dvd : q ∣ p ^ x.1 * x.2 := Nat.dvd_of_mem_primeFactors hq
          rcases hq_pr.dvd_mul.mp hq_dvd with hqp | hqk'
          · have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hq_pr hp).mp (hq_pr.dvd_of_dvd_pow hqp)
            exact hqeq ▸ Finset.mem_insert_self p S
          · have hx2_ne : x.2 ≠ 0 := fun h0 => hu0 (Nat.eq_zero_of_zero_dvd (h0 ▸ hk'u))
            exact Finset.mem_insert_of_mem (hk's q (Nat.mem_primeFactors.mpr ⟨hq_pr, hqk', hx2_ne⟩))
      · intro x hx y hy hxy
        have hx_dvd : x.2 ∣ u := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_product.mp hx).2).1).1
        have hy_dvd : y.2 ∣ u := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_product.mp hy).2).1).1
        have hx_ne : x.2 ≠ 0 := fun h0 => hu0 (Nat.eq_zero_of_zero_dvd (h0 ▸ hx_dvd))
        have hy_ne : y.2 ≠ 0 := fun h0 => hu0 (Nat.eq_zero_of_zero_dvd (h0 ▸ hy_dvd))
        have hfx : (p ^ x.1 * x.2).factorization p = x.1 := by
          rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hx_ne, Finsupp.add_apply,
            hp.factorization_pow, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd (fun hd => hp_not_u (hd.trans hx_dvd)), add_zero]
        have hfy : (p ^ y.1 * y.2).factorization p = y.1 := by
          rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hy_ne, Finsupp.add_apply,
            hp.factorization_pow, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd (fun hd => hp_not_u (hd.trans hy_dvd)), add_zero]
        have h1 : x.1 = y.1 := by rw [← hfx, hxy, hfy]
        exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) (h1 ▸ hxy))
      · intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkd, hks⟩
        have hkm : k ∣ m := (Nat.mem_divisors.mp hkd).1
        have hk0 : k ≠ 0 := fun h0 => hm0 (Nat.eq_zero_of_zero_dvd (h0 ▸ hkm))
        let e : ℕ := k.factorization p
        let k' : ℕ := k / p ^ e
        have hkeq : p ^ e * k' = k := Nat.mul_div_cancel' (Nat.ordProj_dvd k p)
        have heE : e ≤ E := (Nat.factorization_le_iff_dvd hk0 hm0).mpr hkm p
        have hk'_notp : ¬(p ∣ k') := Nat.not_dvd_ordCompl hp hk0
        have hk'_dvd_u : k' ∣ u :=
          ((hp.coprime_iff_not_dvd.mpr hk'_notp).symm.pow_right E).dvd_of_dvd_mul_left
            (hmu.symm ▸ (dvd_mul_left k' (p ^ e)).trans (hkeq.symm ▸ hkm))
        have hk'_mem : k' ∈ smoothDivs S u := by
          refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hk'_dvd_u, hu0⟩, ?_⟩
          intro q hq
          have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
          have hq_dvd : q ∣ k' := Nat.dvd_of_mem_primeFactors hq
          have hq_mem := hks q (Nat.mem_primeFactors.mpr
            ⟨hq_pr, hq_dvd.trans (hkeq ▸ dvd_mul_left k' (p ^ e)), hk0⟩)
          rcases Finset.mem_insert.mp hq_mem with rfl | hqS
          · exact absurd hq_dvd hk'_notp
          · exact hqS
        exact ⟨(e, k'), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le heE), hk'_mem⟩, hkeq⟩
    have hfactor :
        ∑ x ∈ Finset.range (E + 1) ×ˢ smoothDivs S u,
          (ArithmeticFunction.moebius (m / (p ^ x.1 * x.2)) : ℝ) =
        (∑ e ∈ Finset.range (E + 1), (ArithmeticFunction.moebius (p ^ (E - e)) : ℝ)) *
        (∑ k' ∈ smoothDivs S u, (ArithmeticFunction.moebius (u / k') : ℝ)) := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k' hk' => ?_
      have heE : e ≤ E := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
      have hk'u : k' ∣ u := (Nat.mem_divisors.mp (Finset.mem_filter.mp hk').1).1
      have hdiv_eq : m / (p ^ e * k') = p ^ (E - e) * (u / k') := by
        have hpos : 0 < p ^ e * k' := mul_pos (pow_pos hp.pos e)
          (Nat.pos_of_ne_zero fun h0 => hu0 (Nat.eq_zero_of_zero_dvd (h0 ▸ hk'u)))
        refine Nat.div_eq_of_eq_mul_left hpos ?_
        calc
          m = p ^ E * u := hmu.symm
          _ = (p ^ (E - e) * p ^ e) * (u / k' * k') := by
            rw [← pow_add, Nat.sub_add_cancel heE, Nat.div_mul_cancel hk'u]
          _ = p ^ (E - e) * (u / k') * (p ^ e * k') := by ring
      have hcop : Nat.Coprime (p ^ (E - e)) (u / k') :=
        (hp.coprime_iff_not_dvd.mpr fun hd => hp_not_u (hd.trans (Nat.div_dvd_of_dvd hk'u))).pow_left _
      rw [hdiv_eq, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop]
      push_cast; rfl
    rw [hsum_bij, hfactor, moebius_prime_pow_sum p E hp, ← ih hS' u hu1]
    by_cases hE : E = 0
    · have hp_not_m : ¬(p ∣ m) := by
        intro hd
        have hpos : 0 < m.factorization p := hp.factorization_pos_of_dvd hm0 hd
        have : 0 < E := hpos
        omega
      have hum : u = m := by dsimp [u]; rw [hE, pow_zero, Nat.div_one]
      simp only [hE, ↓reduceIte, one_mul, hum]
      have hiff : (∀ q ∈ insert p S, ¬(q ∣ m)) ↔ (∀ q ∈ S, ¬(q ∣ m)) := by
        constructor
        · intro h q hq; exact h q (Finset.mem_insert_of_mem hq)
        · intro h q hq
          rcases Finset.mem_insert.mp hq with rfl | hqS
          · exact hp_not_m
          · exact h q hqS
      by_cases hall : ∀ q ∈ S, ¬(q ∣ m)
      · have hall' : ∀ q ∈ insert p S, ¬(q ∣ m) := hiff.mpr hall
        simp [hall']
      · have hall' : ¬(∀ q ∈ insert p S, ¬(q ∣ m)) := fun h => hall (hiff.mp h)
        simp [hall]
    · have hp_dvd_m : p ∣ m :=
        (pow_one p ▸ Nat.pow_dvd_pow p (Nat.pos_of_ne_zero hE)).trans hpow_dvd
      have hnot_all : ¬(∀ q ∈ insert p S, ¬(q ∣ m)) :=
        fun hall => hall p (Finset.mem_insert_self p S) hp_dvd_m
      simp only [hE, hnot_all, ↓reduceIte, zero_mul]

private lemma exists_coprime_mod_inv {q' k b : ℕ} (hq' : 1 ≤ q')
    (hcop_k : Nat.Coprime k q') (hcop_b : Nat.Coprime b q') :
    ∃ c : ℕ, Nat.Coprime c q' ∧ ∀ r : ℕ, (k * r) % q' = b % q' ↔ r % q' = c % q' := by
  have : NeZero q' := ⟨by omega⟩
  let u : (ZMod q')ˣ := ZMod.unitOfCoprime k hcop_k
  let c : ℕ := (b * (u⁻¹ : (ZMod q')ˣ).val.val) % q'
  have hc_cast : (c : ZMod q') = (b : ZMod q') * (u⁻¹ : (ZMod q')ˣ).val := by
    dsimp [c]; rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]
  have hkc_mod : (k * c) % q' = b % q' := by
    apply (ZMod.natCast_eq_natCast_iff' (k * c) b q').mp
    rw [Nat.cast_mul, hc_cast, show (k : ZMod q') = (u : ZMod q') from
      (ZMod.coe_unitOfCoprime k hcop_k).symm]
    calc
      (u : ZMod q') * ((b : ZMod q') * (u⁻¹ : (ZMod q')ˣ).val)
          = (b : ZMod q') * ((u : ZMod q') * (u⁻¹ : (ZMod q')ˣ).val) := by ring
      _ = (b : ZMod q') := by rw [Units.mul_inv, mul_one]
  have hcop_kc : Nat.Coprime (k * c) q' :=
    Nat.coprime_iff_gcd_eq_one.mpr
      (by rw [(show Nat.ModEq q' (k * c) b from hkc_mod).gcd_eq, hcop_b])
  refine ⟨c, (Nat.coprime_mul_iff_left.mp hcop_kc).2, fun r => ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff', ← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, hc_cast,
    show (k : ZMod q') = (u : ZMod q') from (ZMod.coe_unitOfCoprime k hcop_k).symm]
  constructor
  · intro h
    calc
      (r : ZMod q') = (u⁻¹ : (ZMod q')ˣ).val * ((u : ZMod q') * (r : ZMod q')) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (b : ZMod q') * (u⁻¹ : (ZMod q')ˣ).val := by rw [h, mul_comm]
  · intro h
    rw [h]
    calc
      (u : ZMod q') * ((b : ZMod q') * (u⁻¹ : (ZMod q')ˣ).val)
          = (b : ZMod q') * ((u : ZMod q') * (u⁻¹ : (ZMod q')ˣ).val) := by ring
      _ = (b : ZMod q') := by rw [Units.mul_inv, mul_one]

/-- Decomposition of an arbitrary progression sum of `μ` (with squarefree `gcd a q`)
into coprime progression sums indexed by smooth shifts. -/
theorem apSum_mobius_smooth_bound (x : ℝ) (q a : ℕ) (hq : 1 ≤ q)
    (hsq : Squarefree (Nat.gcd a q)) :
    let d := Nat.gcd a q
    let q' := q / d
    let S0 := d.primeFactors.filter (fun p => ¬(p ∣ q'))
    ∃ c_of : ℕ → ℕ, (∀ k ∈ smoothSet S0 ⌊x / (d : ℝ)⌋₊, Nat.Coprime (c_of k) q') ∧
      |apSum (fun n => (ArithmeticFunction.moebius n : ℝ)) x q a| ≤
        ∑ k ∈ smoothSet S0 ⌊x / (d : ℝ)⌋₊,
          |apSum (fun n => (ArithmeticFunction.moebius n : ℝ))
            (x / ((d : ℝ) * (k : ℝ))) q' (c_of k)| := by
  classical
  intro d q' S0
  have hd : 0 < d := Nat.gcd_pos_of_pos_right a (by omega)
  have hdq : d ∣ q := Nat.gcd_dvd_right a q
  have hda : d ∣ a := Nat.gcd_dvd_left a q
  have hq' : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd (by omega) hdq) hd
  let b := a / d
  have hcop_b : Nat.Coprime b q' := Nat.coprime_div_gcd_div_gcd hd
  have hS0_prime : ∀ p ∈ S0, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hcop_smooth : ∀ k ∈ smoothSet S0 ⌊x / (d : ℝ)⌋₊, Nat.Coprime k q' := by
    intro k hk
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1; omega
    have hpS0 := (Finset.mem_filter.mp hk).2 p
      (Nat.mem_primeFactors.mpr ⟨hp, hpd.trans (Nat.gcd_dvd_left k q'), hk0⟩)
    exact (Finset.mem_filter.mp hpS0).2 (hpd.trans (Nat.gcd_dvd_right k q'))
  let c_of : ℕ → ℕ := fun k =>
    if hk : k ∈ smoothSet S0 ⌊x / (d : ℝ)⌋₊ then
      Classical.choose (exists_coprime_mod_inv hq' (hcop_smooth k hk) hcop_b)
    else 0
  have hc_spec : ∀ k (hk : k ∈ smoothSet S0 ⌊x / (d : ℝ)⌋₊),
      Nat.Coprime (c_of k) q' ∧ ∀ r : ℕ, (k * r) % q' = b % q' ↔ r % q' = (c_of k) % q' := by
    intro k hk; simp only [c_of, hk, ↓reduceDIte]
    exact Classical.choose_spec (exists_coprime_mod_inv hq' (hcop_smooth k hk) hcop_b)
  refine ⟨c_of, fun k hk => (hc_spec k hk).1, ?_⟩
  let Mset := (Finset.Icc 1 ⌊x / (d : ℝ)⌋₊).filter (fun m => m % q' = b % q')
  have hstep1 : apSum (fun n => (ArithmeticFunction.moebius n : ℝ)) x q a =
      (ArithmeticFunction.moebius d : ℝ) *
        ∑ m ∈ Mset, ∑ k ∈ smoothDivs S0 m, (ArithmeticFunction.moebius (m / k) : ℝ) := by
    unfold apSum; rw [Finset.mul_sum]
    have hbij :
        ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q),
          (ArithmeticFunction.moebius n : ℝ) =
        ∑ m ∈ Mset, (ArithmeticFunction.moebius (d * m) : ℝ) := by
      symm
      refine Finset.sum_bij (fun m _ => d * m) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro m hm
        obtain ⟨hmI, hmR⟩ := Finset.mem_filter.mp hm
        obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hmI
        rw [Nat.floor_div_natCast] at hmN
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith,
          by simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd).mp hmN⟩, ?_⟩
        change Nat.ModEq q (d * m) a
        have hmR' : Nat.ModEq (q / d) m (a / d) := hmR
        simpa only [Nat.mul_div_cancel' hdq, Nat.mul_div_cancel' hda] using
          (Nat.ModEq.mul_left_cancel_iff' (a := m) (b := a / d) (m := q / d) hd.ne').mpr hmR'
      · intro m _ n _ hmn; exact Nat.eq_of_mul_eq_mul_left hd hmn
      · intro n hn
        obtain ⟨hnI, hnR⟩ := Finset.mem_filter.mp hn
        obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hnI
        have hdn : d ∣ n := (show Nat.ModEq q n a from hnR).dvd_iff hdq |>.mpr hda
        have hnEq : d * (n / d) = n := Nat.mul_div_cancel' hdn
        refine ⟨n / d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hd,
           by rw [Nat.floor_div_natCast]; exact Nat.div_le_div_right hnN⟩, ?_⟩, hnEq⟩
        change Nat.ModEq (q / d) (n / d) (a / d)
        apply (Nat.ModEq.mul_left_cancel_iff' (a := n / d) (b := a / d) (m := q / d) hd.ne').mp
        simpa only [Nat.mul_div_cancel' hdq, Nat.mul_div_cancel' hda, hnEq] using
          (show Nat.ModEq q n a from hnR)
    rw [hbij]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hmq' : Nat.Coprime m q' :=
      Nat.coprime_iff_gcd_eq_one.mpr
        (by rw [(show Nat.ModEq q' m b from (Finset.mem_filter.mp hm).2).gcd_eq, hcop_b])
    have hcop_iff : Nat.Coprime d m ↔ ∀ p ∈ S0, ¬(p ∣ m) := by
      constructor
      · intro hdm p hp hpm
        exact (hS0_prime p hp).not_dvd_one (hdm ▸ Nat.dvd_gcd
          (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1) hpm)
      · intro hall
        rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
        have hpm := hpd.trans (Nat.gcd_dvd_right d m)
        exact hall p (Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hp, hpd.trans (Nat.gcd_dvd_left d m), hd.ne'⟩,
           fun hpq' => hp.not_dvd_one (hmq' ▸ Nat.dvd_gcd hpm hpq')⟩) hpm
    rw [← moebius_coprime_eq_sum_smoothDivs S0 hS0_prime m hm1]
    by_cases hdm : Nat.Coprime d m
    · have hall : ∀ p ∈ S0, ¬(p ∣ m) := hcop_iff.mp hdm
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hdm]
      split_ifs
      push_cast; rfl
    · have hnot : ¬(∀ p ∈ S0, ¬(p ∣ m)) := fun h => hdm (hcop_iff.mpr h)
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree
        (fun h => hdm (Nat.squarefree_mul_iff.mp h).1)]
      split_ifs
      simp
  have hstep2 :
      ∑ m ∈ Mset, ∑ k ∈ smoothDivs S0 m, (ArithmeticFunction.moebius (m / k) : ℝ) =
      ∑ k ∈ smoothSet S0 ⌊x / (d : ℝ)⌋₊,
        apSum (fun n => (ArithmeticFunction.moebius n : ℝ))
          (x / ((d : ℝ) * (k : ℝ))) q' (c_of k) := by
    unfold apSum
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun mk _ => ⟨mk.2, mk.1 / mk.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨m, k⟩ hmk
      rcases Finset.mem_sigma.mp hmk with ⟨hm, hk⟩
      dsimp only at hm hk
      rcases Finset.mem_filter.mp hm with ⟨hmI, hmR⟩
      rcases Finset.mem_Icc.mp hmI with ⟨hm1, hmN⟩
      rcases Finset.mem_filter.mp hk with ⟨hkd, hks⟩
      have hkm : k ∣ m := (Nat.mem_divisors.mp hkd).1
      have hmpos : 0 < m := by omega
      have hkpos : 0 < k := Nat.pos_of_ne_zero fun h0 =>
        hmpos.ne' (Nat.eq_zero_of_zero_dvd (h0 ▸ hkm))
      have hk_mem : k ∈ smoothSet S0 ⌊x / (d : ℝ)⌋₊ :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hkpos, (Nat.le_of_dvd hmpos hkm).trans hmN⟩, hks⟩
      refine Finset.mem_sigma.mpr ⟨hk_mem, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd hmpos hkm) hkpos,
         by rw [← div_div, Nat.floor_div_natCast]; exact Nat.div_le_div_right hmN⟩, ?_⟩⟩
      apply (hc_spec k hk_mem).2 (m / k) |>.mp
      rw [Nat.mul_div_cancel' hkm]; exact hmR
    · rintro ⟨m1, k1⟩ h1 ⟨m2, k2⟩ h2 heq
      have hk1 : k1 ∣ m1 := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp h1).2).1).1
      have hk2 : k2 ∣ m2 := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp h2).2).1).1
      have hk_eq : k1 = k2 := congrArg Sigma.fst heq
      have hr_eq : m1 / k1 = m2 / k2 := by simpa [hk_eq] using congrArg Sigma.snd heq
      have hm_eq : m1 = m2 := by
        calc
          m1 = k1 * (m1 / k1) := (Nat.mul_div_cancel' hk1).symm
          _ = k1 * (m2 / k2) := by rw [hr_eq]
          _ = k2 * (m2 / k2) := by rw [hk_eq]
          _ = m2 := Nat.mul_div_cancel' hk2
      exact Sigma.ext hm_eq (heq_of_eq hk_eq)
    · rintro ⟨k, r⟩ hkr
      rcases Finset.mem_sigma.mp hkr with ⟨hk, hr⟩
      rcases Finset.mem_filter.mp hk with ⟨hkI, hks⟩
      rcases Finset.mem_filter.mp hr with ⟨hrI, hrR⟩
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hkI).1
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hrI).1
      have hrN : r ≤ ⌊x / (d : ℝ)⌋₊ / k := by
        have := (Finset.mem_Icc.mp hrI).2; rwa [← div_div, Nat.floor_div_natCast] at this
      have hkr_le : k * r ≤ ⌊x / (d : ℝ)⌋₊ := by
        simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le (by omega : 0 < k)).mp hrN
      refine ⟨⟨k * r, k⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by nlinarith, hkr_le⟩, (hc_spec k hk).2 r |>.mpr hrR⟩,
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right k r, by nlinarith⟩, hks⟩⟩, ?_⟩
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left r (by omega)))
  rw [hstep1, hstep2, abs_mul]
  have hmd : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]
  calc
    |(ArithmeticFunction.moebius d : ℝ)| * _ ≤ 1 * _ :=
      mul_le_mul_of_nonneg_right hmd (abs_nonneg _)
    _ = _ := one_mul _
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _

end MertensRH
