import Tail
namespace Residues
open PowerSeries Real Finset
noncomputable section

def term (m r : ℕ) : ℚ :=
  coeff r (PowerSeries.exp ℚ) * coeff (2*m+2) ((S (2*m) (1/2))^r)

lemma expand (m : ℕ) :
    coeff (2*m+2) (F (2*m) (1/2)) =
      coeff (2*m+2) (S (2*m) (1/2)) + ∑ r ∈ Ico 2 (m+2), term m r := by
  have hg : HasSubst (S (2*m) (1/2)) := HasSubst.of_constantCoeff_zero' (by simp [S])
  have hsupp : Function.support (fun k => coeff k (PowerSeries.exp ℚ) • coeff (2*m+2) ((S (2*m) (1/2))^k))
      ⊆ ↑(Ico 1 (m+2)) := by
    intro k hk
    by_contra hn
    simp only [mem_coe,mem_Ico] at hn
    rcases (show k=0 ∨ 2*m+2 < 2*k by omega) with rfl|h
    · exact hk (by simp)
    exact hk (by simp only [support m h,smul_zero])
  rw [F, coeff_subst' hg, finsum_eq_sum_of_support_subset _ hsupp,
    sum_eq_sum_Ico_succ_bot (by omega)]
  simp [term,coeff_exp,smul_eq_mul]

lemma term_est (m r : ℕ) (hr : r ∈ Ico 2 (m+2)) :
    |(term m r:ℝ) * (2*π)^(2*m+2)| ≤ D m r := by
  rw [mem_Ico] at hr
  have h := powers m (m+1) r (by omega) (by omega)
  rw [Nat.add_sub_cancel,show 2*(m+1)=2*m+2 by omega,
    show 2*m+2-2*r+1=2*m+3-2*r by omega] at h
  rw [term,coeff_exp,show algebraMap ℚ ℚ = RingHom.id ℚ from rfl,RingHom.id_apply,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,
    mul_assoc,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/r.factorial),
    one_div,inv_mul_eq_div,D]
  exact div_le_div_of_nonneg_right h (by positivity)

theorem nonzero (m : ℕ) (hm : 1 ≤ m) :
    residuePolynomial (2*m+2) s2 (-(2*(m:ℚ))) ≠ 0 := by
  rw [endpoint_shift,expand]
  intro hz
  have h := eq_neg_of_add_eq_zero_left hz
  have a := main_bound (show 2 ≤ m+1 by omega) m
  rw [show 2*(m+1)=2*m+2 by omega, show 2*m+2-1=2*m+1 by omega, mag,h,
    Rat.cast_neg,neg_mul,abs_neg,Rat.cast_sum,Finset.sum_mul] at a
  have b := a.trans ((abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (term_est m)).trans (tail_est hm)))
  rw [D,pow_one,show 2*m+3-2*1=2*m+1 by omega,Nat.sub_self,
    Nat.choose_zero_right,Nat.cast_one,mul_one,Nat.factorial_one,Nat.cast_one,div_one] at b
  exact (not_le_of_gt (mul_lt_mul_of_pos_right (by norm_num : (9:ℝ)/14 < 15/16)
    (by positivity : (0:ℝ) < 4*m*((2*m+1).factorial:ℝ)))) b
end
end Residues
