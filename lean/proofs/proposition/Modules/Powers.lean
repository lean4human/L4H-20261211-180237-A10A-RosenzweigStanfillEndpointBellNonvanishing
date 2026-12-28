import Convolution
namespace Residues
open PowerSeries Real Finset
noncomputable section

theorem powers (m j r : ℕ) (hr : 1 ≤ r) (hj : r ≤ j) :
    mag ((S (2*m) (1/2))^r) (2*j) ≤ (4*(m:ℝ))^r * ((j-1).choose (r-1):ℝ) *
      ((2*j-2*r+1).factorial:ℝ) := by
  induction r, hr using Nat.le_induction generalizing j with
  | base =>
    rw [pow_one,pow_one,Nat.sub_self,Nat.choose_zero_right,Nat.cast_one,mul_one,
      show 2*j-2*1+1=2*j-1 by omega]
    exact entry_bound (by omega) m
  | succ r hr ih =>
    apply (convolution m j r hr).trans
    rw [show r+1-1=r by omega,show (j-1).choose r = ∑ i ∈ range (j-1), i.choose (r-1) by
      rw [hockey, Nat.sub_add_cancel hr], Nat.cast_sum, Finset.mul_sum,Finset.sum_mul]
    apply sum_le_sum
    intro i hi
    rw [mem_range] at hi
    by_cases h : i+1 < r
    · rw [mag,support m (by omega),Rat.cast_zero,zero_mul,abs_zero,zero_mul]
      positivity
    have a := ih (i+1) (by omega)
    simp only [Nat.add_sub_cancel] at a
    apply (mul_le_mul a (entry_bound (show 1 ≤ 2*j-2*(i+1) by omega) m)
      (mag_nn _ _) (by positivity)).trans
    have f := fac_transfer (2*(i+1)-2*r) (2*j-2*(i+1)-2)
    rw [show 2*j-2*(i+1)-2+1=2*j-2*(i+1)-1 by omega,
      show 2*(i+1)-2*r+(2*j-2*(i+1)-2)+1=2*j-2*(r+1)+1 by omega] at f
    have w := Nat.cast_le (α:=ℝ) |>.mpr f
    rw [Nat.cast_mul] at w
    convert mul_le_mul_of_nonneg_left w
      (by positivity : (0:ℝ) ≤ (4*(m:ℝ))^(r+1) * (i.choose (r-1):ℝ)) using 1
    ring
end
end Residues
