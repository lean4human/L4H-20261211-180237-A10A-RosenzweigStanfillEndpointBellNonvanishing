import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.Linarith
namespace Residues
open Real Finset
noncomputable section

def eta (k : ℕ) : ℝ :=
  (-1:ℝ)^k*(2*π)^(2*k)/2/((2*k).factorial:ℝ)*
    ((Polynomial.bernoulli (2*k)).eval (1/2):ℚ)

def alt (k i : ℕ) := 1/(i:ℝ)^(2*k)*(-1:ℝ)^i

theorem has_alt {k : ℕ} (hk : 1 ≤ k) : HasSum (alt k) (-eta k) := by
  have h := hasSum_one_div_nat_pow_mul_cos (k:=k) (by omega)
    (show (1/2:ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
  rw [Polynomial.eval_map_algebraMap,Polynomial.aeval_def,
    show (1/2:ℝ) = algebraMap ℚ ℝ (1/2:ℚ) by norm_num,Polynomial.eval₂_at_apply] at h
  convert h using 1
  · ext n
    rw [show 2*π*(n:ℝ)*algebraMap ℚ ℝ (1/2:ℚ) = n*π by norm_num; ring,Real.cos_nat_mul_pi]
    rfl
  · unfold eta
    rw [pow_succ]
    simp [eq_ratCast]
    ring

theorem paired {f : ℕ → ℝ} {s : ℝ} (h : HasSum f s)
    (a : ∀ n, 0 ≤ f (2*n) + f (2*n+1)) : 0 ≤ s := by
  have e := h.summable.comp_injective (show Function.Injective (fun n : ℕ => 2*n) by intro i j e; dsimp at e; omega)
  have o := h.summable.comp_injective (show Function.Injective (fun n : ℕ => 2*n+1) by intro i j e; dsimp at e; omega)
  have v := HasSum.even_add_odd (f:=f) e.hasSum o.hasSum
  rw [h.unique v]
  exact (e.hasSum.add o.hasSum).nonneg a

theorem eta_est {k : ℕ} (hk : 1 ≤ k) : 1-1/(2:ℝ)^(2*k) ≤ eta k ∧ eta k ≤ 1 := by
  have a : ∀ i, 1 ≤ i → 1/((i:ℕ)+1:ℝ)^(2*k) ≤ 1/(i:ℝ)^(2*k) := by
    intro i hi
    have p : (0:ℝ) < i := by exact_mod_cast hi
    exact one_div_le_one_div_of_le (by positivity) (by gcongr; linarith)
  have e := (hasSum_nat_add_iff' 2).mpr (has_alt hk)
  have o := (hasSum_nat_add_iff' 3).mpr (has_alt hk)
  have z : alt k 0 = 0 := by simp [alt,show 2*k ≠ 0 by omega]
  have y : alt k 1 = -1 := by simp [alt]
  have w : alt k 2 = 1/(2:ℝ)^(2*k) := by norm_num [alt]
  rw [sum_range_succ,sum_range_one,z,y] at e
  rw [sum_range_succ,sum_range_succ,sum_range_one,z,y,w] at o
  have t := paired e (by
    intro n
    have l := a (2*n+2) (by omega)
    simp only [alt,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
      pow_add,pow_mul,neg_one_sq,one_pow,pow_one] at l ⊢
    rw [show 2*(n:ℝ)+1+2=2*n+2+1 by ring]
    linarith)
  have u := paired o.neg (by
    intro n
    have l := a (2*n+3) (by omega)
    simp only [alt,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
      pow_add,pow_mul,neg_one_sq,one_pow,pow_one,show (-1:ℝ)^3 = -1 by norm_num] at l ⊢
    rw [show 2*(n:ℝ)+1+3=2*n+3+1 by ring]
    linarith)
  constructor <;> linarith
end
end Residues
