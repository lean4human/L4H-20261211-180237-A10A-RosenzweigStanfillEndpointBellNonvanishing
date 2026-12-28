/- Adapted from trureturing, revision 716c2c4ca7c7757615aa991f3880ba673c2f1a58,
D5/S3/ArithSums/LogLaplacianEvenResidueVanishing.lean, Apache-2.0.
Extracted the Bell profile argument, specialized to rational scalars. -/
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic
namespace Residues
open Finset Nat PowerSeries
noncomputable def bellProfiles (n k : ℕ) : Finset (Fin (n-k+1) → Fin (k+1)) :=
  Finset.univ.filter fun j =>
    (∑ i, (j i : ℕ)) = k ∧ (∑ i, (i.val+1) * (j i : ℕ)) = n
noncomputable def bell (n k : ℕ) (s : ℕ → ℚ) : ℚ :=
  ∑ j ∈ bellProfiles n k, ((k.factorial : ℚ) / ∏ i, ((j i).val.factorial : ℚ)) * ∏ i, s (i.val+1) ^ (j i).val
noncomputable def residuePolynomial (n : ℕ) (s : ℕ → ℚ) (t : ℚ) : ℚ :=
  ∑ k ∈ range (n+1), ((-1 : ℚ)^k / (k.factorial : ℚ)) * bell n k s * t^k
noncomputable def entrySeries (s : ℕ → ℚ) : PowerSeries ℚ := mk fun n => if n=0 then 0 else s n
noncomputable def pSeries (s : ℕ → ℚ) (t : ℚ) : PowerSeries ℚ :=
  (exp ℚ).subst (C (-t) * entrySeries s)
theorem bell_truncated_coefficient (n k : ℕ) (s : ℕ → ℚ) : bell n k s = coeff n ((∑ i : Fin (n-k+1), monomial (i.val+1) (s (i.val+1)))^k) := by
    classical
    let L := n-k+1
    let T : PowerSeries ℚ := ∑ i : Fin L, monomial (i.val+1) (s (i.val+1))
    let ps := (Finset.univ : Finset (Fin L)).piAntidiag k
    let qs := ps.filter fun q => (∑ i, (i.val+1)*q i) = n
    have hcoeff : coeff n (T^k) = ∑ q ∈ qs, (Nat.multinomial univ q : ℚ) * ∏ i, s (i.val+1) ^ q i := by
      dsimp [T]; rw [Finset.sum_pow_eq_sum_piAntidiag, map_sum]; simp only [qs, ps, sum_filter]; apply sum_congr rfl; intro q hq; simp_rw [monomial_pow]; rw [prod_monomial]
      have hncast : (Nat.multinomial univ q : PowerSeries ℚ) = C (Nat.multinomial univ q : ℚ) := by simp
      rw [hncast, coeff_C_mul, coeff_monomial]
      have hw : ∑ i : Fin L, q i * (i.val+1) = ∑ i : Fin L, (i.val+1) * q i := by apply sum_congr rfl; intro i hi; ring
      rw [hw]
      by_cases h : (∑ i : Fin L, (i.val+1)*q i) = n
      · simp only [h, ↓reduceIte]
      · simp only [h, Ne.symm h, ↓reduceIte, mul_zero]
    rw [hcoeff]; unfold bell; symm
    let toProfile (q : Fin L → ℕ) (hq : q ∈ qs) : Fin L → Fin (k+1) := fun i =>
      ⟨q i, by
        have hsum : (∑ i : Fin L, q i) = k := (mem_piAntidiag.mp (mem_filter.mp hq).1).1
        have hle : q i ≤ ∑ i : Fin L, q i := single_le_sum (fun i _ => Nat.zero_le (q i)) (mem_univ i)
        omega⟩
    apply sum_bij toProfile
    · intro q hq
      simp only [bellProfiles, mem_filter, mem_univ, true_and]; exact ⟨(mem_piAntidiag.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
    · intro q hq q' hq' he
      ext i
      have hh := congrFun he i
      exact congrArg Fin.val hh
    · intro j hj
      have hj' := (mem_filter.mp hj).2
      refine ⟨fun i => (j i).val, ?_, ?_⟩
      · apply mem_filter.mpr
        exact ⟨mem_piAntidiag.mpr ⟨hj'.1, fun _ _ => mem_univ _⟩, hj'.2⟩
      · ext i; rfl
    · intro q hq
      have hsum : (∑ i : Fin L, q i) = k := (mem_piAntidiag.mp (mem_filter.mp hq).1).1
      have hm := Nat.multinomial_spec (Finset.univ : Finset (Fin L)) q
      rw [hsum] at hm
      have hprod : (∏ i : Fin L, ((q i)! : ℚ)) ≠ 0 := by
        apply prod_ne_zero_iff.mpr; intro i hi
        exact_mod_cast factorial_ne_zero (q i)
      have hmult : (Nat.multinomial univ q : ℚ) = (k ! : ℚ)/(∏ i : Fin L, ((q i)! : ℚ)) := by
        apply (eq_div_iff hprod).mpr
        have hm' : (∏ i : Fin L, ((q i)! : ℚ)) * (Nat.multinomial univ q : ℚ) = (k ! : ℚ) := by exact_mod_cast hm
        simpa [mul_comm] using hm'
      simp only [toProfile]; rw [hmult]
theorem bell_coefficient (n k : ℕ) (s : ℕ → ℚ) : bell n k s = coeff n (entrySeries s ^ k) := by
    classical
    let L := n-k+1
    let T : PowerSeries ℚ := ∑ i : Fin L, monomial (i.val+1) (s (i.val+1))
    have hT0 : coeff 0 T = 0 := by simp [T, coeff_monomial]
    have hT (v : ℕ) (hv : 0 < v) (hvL : v ≤ L) : coeff v T = s v := by
      dsimp [T]; rw [map_sum]
      let i : Fin L := ⟨v-1, by omega⟩
      rw [sum_eq_single i]
      · rw [coeff_monomial]
        have hi : i.val+1 = v := by dsimp [i]; omega
        simp [hi]
      · intro j hj hji
        rw [coeff_monomial, ite_eq_right]; intro he; apply hji; apply Fin.ext; dsimp [i]; omega
      · simp
    rw [bell_truncated_coefficient, coeff_pow, coeff_pow]; apply sum_congr rfl; intro q hq
    have hsum : ∑ i ∈ range k, q i = n := (mem_finsuppAntidiag.mp hq).1
    by_cases hzero : ∃ i ∈ range k, q i = 0
    · obtain ⟨i, hi, hiz⟩ := hzero
      have hzT : ∏ j ∈ range k, coeff (q j) T = 0 := by apply prod_eq_zero hi; rw [hiz, hT0]
      have hzS : ∏ j ∈ range k, coeff (q j) (entrySeries s) = 0 := by apply prod_eq_zero hi; simp [hiz, entrySeries]
      exact hzT.trans hzS.symm
    · push Not at hzero
      apply prod_congr rfl; intro i hi
      have hqi : 0 < q i := Nat.pos_of_ne_zero (hzero i hi)
      have hbound : q i ≤ L := by
        have he : (∑ j ∈ (range k).erase i, q j) + q i = n :=
          (sum_erase_add _ _ hi).trans hsum
        have hrest : k-1 ≤ ∑ j ∈ (range k).erase i, q j := by
          have hcard : ∑ j ∈ (range k).erase i, (1 : ℕ) = k-1 := by simp [card_erase_of_mem hi]
          rw [← hcard]; apply sum_le_sum; intro j hj; exact Nat.pos_of_ne_zero (hzero j (mem_of_mem_erase hj))
        dsimp [L]
        have hik : i < k := mem_range.mp hi
        omega
      change coeff (q i) T = _; rw [hT _ hqi hbound]; simp [entrySeries, hqi.ne']
theorem p_coefficient (n : ℕ) (s : ℕ → ℚ) (t : ℚ) : residuePolynomial n s t = coeff n (pSeries s t) := by
    classical
    let g := C (-t) * entrySeries s
    have hg0 : constantCoeff g = 0 := by simp [g, entrySeries]
    have hg : HasSubst g := HasSubst.of_constantCoeff_zero' hg0
    have hz (k : ℕ) (hk : n < k) : coeff n (g^k) = 0 := by apply coeff_of_lt_order; exact lt_of_lt_of_le (by exact_mod_cast hk) (le_order_pow_of_constantCoeff_eq_zero k hg0)
    have hsupp : Function.support (fun k => coeff k (exp ℚ) • coeff n (g^k)) ⊆ ↑(range (n+1)) := by
      intro k hk
      by_contra hn
      have hkn : n < k := by simp only [Finset.mem_coe, mem_range] at hn; omega
      exact hk (by simp [hz k hkn])
    rw [pSeries, coeff_subst' hg, finsum_eq_sum_of_support_subset _ hsupp]; unfold residuePolynomial; apply sum_congr rfl; intro k hk; rw [bell_coefficient]; change _ = coeff k (exp ℚ) * coeff n ((C (-t) * entrySeries s)^k); rw [mul_pow, ← map_pow, coeff_C_mul]
    simp only [coeff_exp, map_div₀, map_one, map_natCast]; rw [neg_pow]; ring
end Residues
