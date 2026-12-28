import Center
import Eta
namespace Residues
open PowerSeries Real
noncomputable section

theorem gamma_coeff {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    (↑(coeff (2*k) (S (2*m) (1/2))) : ℝ) * (2*π)^(2*k) =
      -((-1:ℝ)^k) * (4*m) * ((2*k-1).factorial:ℝ) * eta k := by
  have hn : 2*k ≠ 0 := by omega
  have ha : Polynomial.aeval (1/2:ℚ) (Polynomial.bernoulli (2*k)) =
      (Polynomial.bernoulli (2*k)).eval (1/2) := by
    rw [Polynomial.aeval_def]
    simp
  have f : (2*k).factorial = 2*k*(2*k-1).factorial := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ 2*k by omega)] using Nat.factorial_succ (2*k-1)
  have p : 0 < (k:ℝ) := by exact_mod_cast hk
  have q : 0 < ((2*k-1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [S,coeff_mk,ite_eq_right hn,ha,eta,f]
  push_cast
  field_simp
  ring_nf
  rw [pow_mul, show ((-1:ℝ)^k)^2 = 1 by rw [← pow_mul,mul_comm,pow_mul,neg_one_sq,one_pow],mul_one]

theorem eta_lower {k : ℕ} (hk : 2 ≤ k) : 15/16 ≤ eta k := by
  refine le_trans ?_ (eta_est (show 1 ≤ k by omega)).1
  have h : (16:ℝ) ≤ 2^(2*k) := by
    calc
      _ = (2:ℝ)^4 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 16) h]

theorem coeff_upper {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    |(↑(coeff (2*k) (S (2*m) (1/2))) : ℝ) * (2*π)^(2*k)| ≤
      4*m*((2*k-1).factorial:ℝ) := by
  obtain ⟨l,u⟩ := eta_est hk
  have a : 0 ≤ eta k := by
    have h : (1:ℝ) ≤ 2^(2*k) := one_le_pow₀ (by norm_num)
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) h]
  rw [gamma_coeff hk,abs_mul,abs_mul,abs_mul,abs_neg,abs_pow,abs_neg,abs_one,one_pow,
    one_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 4*m),abs_of_nonneg (by positivity :
      (0:ℝ) ≤ (2*k-1).factorial),abs_of_nonneg a]
  exact mul_le_of_le_one_right (by positivity) u
end
end Residues
