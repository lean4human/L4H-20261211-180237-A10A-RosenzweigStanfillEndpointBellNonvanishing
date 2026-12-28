import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Residues

theorem endpoint {m r : ℕ} (a : 2 ≤ r) (b : r ≤ m) :
    9*(2*m) ≤ 2*(r*(r+1)*(2*m+3-2*r)) := by
  have e : (2*m+3-2*r)+2*r=2*m+3 := by omega
  have l : 3*m ≤ r*(2*m+3-2*r) := by nlinarith
  have k := Nat.mul_le_mul_left (r*(2*m+3-2*r)) (show 3 ≤ r+1 by omega)
  nlinarith only [l,k]

theorem left {n r : ℕ} (hn : 9 ≤ n) (a : 1 ≤ r) (b : r+2 ≤ n) :
    4*(2*n) ≤ (r+1)*(2*n-2*r)*(2*n-2*r-1) := by
  have e : (2*n-2*r)+2*r=2*n := by omega
  have f : (2*n-2*r-1)+1=2*n-2*r := by omega
  have l : 4*(n-1) ≤ (r+1)*(2*n-2*r) := by
    have g : n-1+1=n := by omega
    nlinarith
  have u := Nat.mul_le_mul l (show 3 ≤ 2*n-2*r-1 by omega)
  omega

theorem right {n r : ℕ} (hn : 9 ≤ n) (a : 1 ≤ r) (b : r < n) :
    5*(2*n) ≤ 3*(r*(r+1)*(2*n-2*r+1)) := by
  have e : (2*n-2*r)+2*r=2*n := by omega
  have l : 2*n ≤ r*(2*n-2*r+1)+1 := by nlinarith
  have u := Nat.mul_le_mul_left (r*(2*n-2*r+1)) (show 2 ≤ r+1 by omega)
  nlinarith only [hn,l,u]

theorem error {n : ℕ} (hn : 9 ≤ n) :
    3*n*2^n + 10*n*(2*n-1) < 2*(2*n-1)*2^n := by
  have h : 50*n ≤ 2^n := by
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; omega
  have a : 2*n-1+1=2*n := by omega
  nlinarith [Nat.mul_le_mul_left (n-2) h,show n-2+2=n by omega]
end Residues
