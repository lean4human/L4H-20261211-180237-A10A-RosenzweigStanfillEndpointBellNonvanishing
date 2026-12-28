import Powers
import Ratios
namespace Residues
open Finset
noncomputable section

def D (m r : ℕ) : ℝ := (4*(m:ℝ))^r * (m.choose (r-1):ℝ) *
    ((2*m+3-2*r).factorial:ℝ) / r.factorial

lemma D_nn (m r : ℕ) : 0 ≤ D m r := by unfold D; positivity

lemma recurrence {m r : ℕ} (h : 1 ≤ r) (l : r ≤ m) :
    D m (r+1) * (r * (r+1) * ((2*m+3-2*r:ℕ):ℝ)) = D m r * (2*m) := by
  have c := Nat.choose_succ_right_eq m (r-1)
  rw [Nat.sub_add_cancel h] at c
  have d : (m.choose r:ℝ)*r = (m.choose (r-1):ℝ)*↑(m-(r-1)) := by exact_mod_cast c
  let k := 2*m+3-2*(r+1)
  have u : 2*m+3-2*r = k+2 := by dsimp [k]; omega
  have v : ((k:ℝ)+1)=2*↑(m-(r-1)) := by
    exact_mod_cast (show k+1=2*(m-(r-1)) by dsimp [k]; omega)
  unfold D
  rw [Nat.add_sub_cancel, u,Nat.factorial_succ (k+1),Nat.factorial_succ k,
    Nat.factorial_succ r,pow_succ]
  change (_ * _ * (k.factorial:ℝ) / _) * _ = _
  push_cast
  rw [v, show 2*↑(m-(r-1)) + (1:ℝ) = k+2 by linarith]
  field_simp
  linear_combination (norm := ring) (4*(m:ℝ))^r * 4*m * d

lemma step {m r : ℕ} (h : 2 ≤ r) (l : r ≤ m) :
    9 * D m (r+1) ≤ 2 * D m r := by
  let A : ℝ := r * ((r:ℝ)+1) * ((2*m+3-2*r:ℕ):ℝ)
  have ha : 0 < A := by
    have : 0 < 2*m+3-2*r := by omega
    unfold A
    positivity
  apply le_of_mul_le_mul_right _ ha
  rw [mul_assoc,show D m (r+1)*A = _ from recurrence (by omega) l]
  have u : 9*(2*(m:ℝ)) ≤ 2*A := by unfold A; exact_mod_cast endpoint h l
  nlinarith only [mul_le_mul_of_nonneg_left u (D_nn m r)]

lemma first {m : ℕ} (h : 1 ≤ m) : 2 * D m 2 ≤ D m 1 := by
  have u := recurrence (r:=1) (by decide) h
  rw [show 2*m+3-2*1=2*m+1 by omega] at u
  push_cast at u
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<2*m+1)
  nlinarith only [u,D_nn m 1]

lemma tail_est {m : ℕ} (hm : 1 ≤ m) :
    ∑ r ∈ Ico 2 (m+2), D m r ≤ 9/14 * D m 1 := by
  have aux (b : ℕ) (hb : 2 ≤ b) (hu : b ≤ m+1) :
      7 * (∑ r ∈ Ico 2 (b+1), D m r) + 2*D m b ≤ 9*D m 2 := by
    induction b,hb using Nat.le_induction with
    | base => rw [Nat.Ico_succ_singleton,sum_singleton]; linarith
    | succ b hb ih =>
      rw [sum_Ico_succ_top (by omega)]
      linarith only [ih (by omega),step hb (by omega : b ≤ m)]
  linarith only [aux (m+1) (by omega) le_rfl, D_nn m (m+1),first hm]

end
end Residues
