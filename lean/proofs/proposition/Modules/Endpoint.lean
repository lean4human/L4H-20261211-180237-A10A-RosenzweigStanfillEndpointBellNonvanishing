import Midpoint
namespace Residues
open PowerSeries Real
noncomputable section

def mag (p : PowerSeries ℚ) (n : ℕ) : ℝ := |((coeff n p : ℚ) : ℝ) * (2*π)^n|

theorem mag_nn (p : PowerSeries ℚ) (n : ℕ) : 0 ≤ mag p n := abs_nonneg _

theorem entry_bound {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    mag (S (2*m) (1/2)) n ≤ 4*m*((n-1).factorial:ℝ) := by
  rcases Nat.even_or_odd n with e|e
  · obtain ⟨k,rfl⟩ := e
    rw [← two_mul k]
    exact coeff_upper (by omega) m
  · have href := Polynomial.bernoulli_eval_one_sub n (1/2)
    have h : (Polynomial.bernoulli n).eval (1/2) = 0 := by
      rw [show (1:ℚ)-1/2=1/2 by norm_num,e.neg_one_pow] at href
      linarith
    simp only [mag,S,coeff_mk,ite_eq_right (show n ≠ 0 by omega)]
    simp only [one_div] at h
    simp [Polynomial.aeval_def,h]
    positivity

theorem main_bound {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    15/16*(4*m*((2*k-1).factorial:ℝ)) ≤ mag (S (2*m) (1/2)) (2*k) := by
  have a := eta_lower hk
  rw [mag,gamma_coeff (by omega),abs_mul,abs_mul,abs_mul,abs_neg,abs_pow,abs_neg,
    abs_one,one_pow,one_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 4*m),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ (2*k-1).factorial),abs_of_nonneg (by linarith : 0 ≤ eta k)]
  rw [mul_comm (15/16:ℝ)]
  exact mul_le_mul_of_nonneg_left a (by positivity)

theorem reflect (m : ℕ) : rescale (-1) (S (2*m) (1/2)) = S (2*m) (1/2) := by
  ext n
  rw [coeff_rescale]
  rcases Nat.even_or_odd n with e|e
  · rw [e.neg_one_pow,one_mul]
  have href := Polynomial.bernoulli_eval_one_sub n (1/2)
  have h : (Polynomial.bernoulli n).eval (1/2) = 0 := by
    rw [show (1:ℚ)-1/2=1/2 by norm_num,e.neg_one_pow] at href
    linarith
  simp only [one_div] at h
  simp [S,Polynomial.aeval_def,h]

theorem support {n k : ℕ} (m : ℕ) (h : n < 2*k) :
    coeff n ((S (2*m) (1/2))^k) = 0 := by
  have h2 : X^2 ∣ S (2*m) (1/2) := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · simp [S]
    exact local_RS16Series_odd_zero_of_reflection (reflect m) 1 (by decide)
  apply X_pow_dvd_iff.mp _ n h
  rw [pow_mul]
  exact pow_dvd_pow_of_dvd h2 k
end
end Residues
namespace Residues
theorem fac_transfer (a b : ℕ) :
    (a+1).factorial * (b+1).factorial ≤ (a+b+1).factorial := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.factorial_succ (b+1), ← Nat.add_assoc, Nat.factorial_succ (a+b+1)]
    rw [mul_left_comm]
    exact Nat.mul_le_mul (by omega) ih

theorem hockey (j r : ℕ) :
    ∑ i ∈ Finset.range j, i.choose r = j.choose (r+1) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ,add_comm]
end Residues
