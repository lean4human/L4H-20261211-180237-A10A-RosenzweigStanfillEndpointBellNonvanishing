/- Adapted from trureturing, revision 716c2c4ca7c7757615aa991f3880ba673c2f1a58,
D5/S3/ArithSums/LogLaplacianEvenResidueVanishing.lean, Apache-2.0.
Extracted the translation and linear ODE arguments, specialized to rational scalars. -/
import Mathlib.RingTheory.PowerSeries.WellKnown
import Bell
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.RingTheory.PowerSeries.Derivative
namespace Residues
open PowerSeries Finset Nat
private lemma linear_ODE_unique (F G R : PowerSeries ℚ) (hF : PowerSeries.derivative (R := ℚ) F = F*R) (hG : PowerSeries.derivative (R := ℚ) G = G*R) (h0 : constantCoeff F = constantCoeff G) : F = G := by
  have local_RS16Series_coeff_product (f g : PowerSeries ℚ) (n : ℕ) : coeff n (f*g) = ∑ q ∈ range (n+1), coeff q f * coeff (n-q) g := by rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using h0
    | succ n =>
      have hFn := congrArg (coeff n) hF
      have hGn := congrArg (coeff n) hG
      rw [coeff_derivative, local_RS16Series_coeff_product] at hFn hGn
      have he : (∑ q ∈ range (n+1), coeff q F * coeff (n-q) R) = ∑ q ∈ range (n+1), coeff q G * coeff (n-q) R := by apply sum_congr rfl; intro q hq; rw [ih q (mem_range.mp hq)]
      have hn : (n+1 : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      exact mul_right_cancel₀ hn (hFn.trans (he.trans hGn.symm))

noncomputable def mobius (t : ℚ) : PowerSeries ℚ := X * rescale t (mk 1)
noncomputable def U (t : ℚ) : PowerSeries ℚ := rescale t (mk 1)
noncomputable def BT (t : ℚ) : PowerSeries ℚ :=
  mk fun n => (Polynomial.aeval t) (Polynomial.bernoulli (n+1))
noncomputable def S (m : ℕ) (t : ℚ) : PowerSeries ℚ :=
  mk fun n => if n=0 then 0 else -(m : ℚ)*(Polynomial.aeval t) (Polynomial.bernoulli n)/(n : ℚ)
noncomputable def F (m : ℕ) (t : ℚ) : PowerSeries ℚ := (exp ℚ).subst (S m t)
lemma F_translation (m : ℕ) (t : ℚ) : F m t = (1 - C t * X) ^ m * (F m 0).subst (mobius t) := by
  have local_RS16Series_coeff_mul_subst (F G V : PowerSeries ℚ) (hG : constantCoeff G = 0) (n : ℕ) : coeff n (V * F.subst G) = ∑ r ∈ range (n+1), coeff r F * coeff n (V * G^r) := by
    have local_RS16Series_coeff_product (f g : PowerSeries ℚ) (n : ℕ) : coeff n (f*g) = ∑ q ∈ range (n+1), coeff q f * coeff (n-q) g := by rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    classical
    have hg : HasSubst G := HasSubst.of_constantCoeff_zero' hG
    have hex (q : ℕ) (hq : q ≤ n) : coeff q (F.subst G) = ∑ r ∈ range (n+1), coeff r F * coeff q (G^r) := by
      rw [coeff_subst' hg]; apply finsum_eq_sum_of_support_subset; intro r hr
      by_contra hnr
      have hnr' : n < r := by simp only [Finset.mem_coe, mem_range] at hnr; omega
      have hz : coeff q (G^r) = 0 := by apply coeff_of_lt_order; exact lt_of_lt_of_le (by exact_mod_cast (lt_of_le_of_lt hq hnr')) (le_order_pow_of_constantCoeff_eq_zero r hG)
      exact hr (by simp [hz])
    rw [local_RS16Series_coeff_product]
    have hterms : ∀ q ∈ range (n+1), coeff (n-q) (F.subst G) = ∑ r ∈ range (n+1), coeff r F * coeff (n-q) (G^r) := by intro q hq; exact hex _ (Nat.sub_le _ _)
    have hs : (∑ q ∈ range (n+1), coeff q V * coeff (n-q) (F.subst G)) = ∑ q ∈ range (n+1), coeff q V * (∑ r ∈ range (n+1), coeff r F * coeff (n-q) (G^r)) := by apply sum_congr rfl; intro q hq; rw [hterms q hq]
    rw [hs]; simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro r hr; rw [local_RS16Series_coeff_product, mul_sum]; apply sum_congr rfl; intro q hq; ring
  have local_bernoulli_tail_translation (t : ℚ) : BT t = C t * U t + U t ^ 2 * (BT 0).subst (mobius t) := by
    have hY0 : constantCoeff (mobius t) = 0 := by simp [mobius]
    have hcU (n : ℕ) : coeff n (U t) = t^n := by simp [U]
    have hcUp (d n : ℕ) : coeff n (U t ^ (d+1)) = t^n*(Nat.choose (d+n) d : ℚ) := by dsimp [U]; rw [← map_pow, mk_one_pow_eq_mk_choose_add]; simp
    have hBT0 (r : ℕ) : coeff r (BT 0) = (bernoulli (r+1) : ℚ) := by simp [BT, Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_bernoulli]
    have hcUY (n r : ℕ) (hr : r ≤ n) : coeff n (U t ^ 2 * (mobius t)^r) = t^(n-r)*(Nat.choose (n+1) (r+1) : ℚ) := by
      have he : U t ^ 2 * (mobius t)^r = X^r * U t^(r+2) := by change U t ^ 2 * (X * U t)^r = X^r * U t^(r+2); rw [mul_pow, pow_add]; ring
      rw [he]
      have hn : n = (n-r)+r := by omega
      conv_lhs => arg 1; rw [hn]
      rw [coeff_X_pow_mul]
      have he' : r+2 = (r+1)+1 := by omega
      rw [he', hcUp, show r+1+(n-r) = n+1 by omega]
    ext n; rw [map_add, coeff_C_mul, hcU, local_RS16Series_coeff_mul_subst _ _ _ hY0]
    have hh : (∑ r ∈ range (n+1), coeff r (BT 0) * coeff n (U t ^ 2 * mobius t^r)) = ∑ r ∈ range (n+1), (bernoulli (r+1) : ℚ)* (t^(n-r)*(Nat.choose (n+1) (r+1) : ℚ)) := by apply sum_congr rfl; intro r hr; rw [hBT0, hcUY _ _ (Nat.le_of_lt_succ (mem_range.mp hr))]
    rw [hh]; simp only [BT, coeff_mk, Polynomial.bernoulli, map_sum, Polynomial.aeval_monomial]; rw [sum_range_succ']; simp only [Nat.add_sub_add_right, Nat.choose_zero_right, bernoulli_zero, map_mul, map_natCast, Nat.sub_zero, one_mul]
    rw [add_comm]; apply congrArg₂ (·+·)
    · norm_num only [Rat.cast_one]
      rw [pow_succ]; ring
    · apply sum_congr rfl
      intro r hr; change ((bernoulli (r+1) : ℚ)*(Nat.choose (n+1) (r+1) : ℚ))*t^(n-r) = _; ring
  have local_RS16Translation_F_differential (m : ℕ) (t : ℚ) : PowerSeries.derivative (R := ℚ) (F m t) = F m t * (C (-(m : ℚ))*BT t) ∧ constantCoeff (F m t) = 1 := by
    have hs0 : constantCoeff (S m t) = 0 := by simp [S]
    have hs : HasSubst (S m t) := HasSubst.of_constantCoeff_zero' hs0
    have hD : PowerSeries.derivative (R := ℚ) (S m t) = C (-(m : ℚ))*BT t := by
      ext n; rw [coeff_derivative, coeff_C_mul]; simp only [S, BT, coeff_mk, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      have hn : (n+1 : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      field_simp
    constructor
    · rw [F, derivative_subst hs, derivative_exp, hD]
    · rw [← coeff_zero_eq_constantCoeff_apply, F]
      have hh := local_RS16Series_coeff_mul_subst (exp ℚ) (S m t) 1 hs0 0
      simpa using hh
  have hUV : U t * (1 - C t * X) = 1 := by
    have hh := congrArg (rescale t) (mk_one_mul_one_sub_eq_one (S := ℚ))
    have hX := rescale_X t
    simpa only [U, map_mul, map_sub, map_one, hX] using hh
  have hDU : PowerSeries.derivative (R := ℚ) (U t) = C t * U t^2 := by
    ext n; simp only [coeff_derivative, U, coeff_rescale, coeff_mk, Pi.one_apply, mul_one, coeff_C_mul]; rw [← map_pow, show (2:ℕ) = 1+1 by rfl, mk_one_pow_eq_mk_choose_add]
    simp only [coeff_rescale, coeff_mk, Nat.choose_one_right, Nat.cast_add, Nat.cast_one, pow_succ]; ring
  have hDY : PowerSeries.derivative (R := ℚ) (mobius t) = U t^2 := by
    change PowerSeries.derivative (R := ℚ) (X * U t) = U t^2
    rw [Derivation.leibniz, derivative_X, hDU]; simp only [smul_eq_mul, mul_one]
    have hh : U t^2 * (1 - C t * X) = U t := by rw [pow_two, mul_assoc, hUV, mul_one]
    linear_combination -hh
  have hDV : PowerSeries.derivative (R := ℚ) ((1 - C t * X)) = -C t := by simp [map_sub, Derivation.leibniz, smul_eq_mul]
  have hY0 : constantCoeff (mobius t) = 0 := by simp [mobius]
  have hY : HasSubst (mobius t) := HasSubst.of_constantCoeff_zero' hY0
  have hF0 := (local_RS16Translation_F_differential m 0).1
  have hFs : PowerSeries.derivative (R := ℚ) ((F m 0).subst (mobius t)) = (F m 0).subst (mobius t) * (C (-(m : ℚ))*(BT 0).subst (mobius t)) * U t^2 := by
    rw [derivative_subst hY, hF0, subst_mul hY, subst_mul hY, subst_C, hDY]
    rfl
  have hT : PowerSeries.derivative (R := ℚ) ((1 - C t * X) ^ m * (F m 0).subst (mobius t)) = ((1 - C t * X) ^ m * (F m 0).subst (mobius t))*(C (-(m : ℚ))*BT t) := by
    rw [Derivation.leibniz, hFs, derivative_pow, hDV, local_bernoulli_tail_translation t]; simp only [smul_eq_mul]
    have hmcast : (m : PowerSeries ℚ) = C (m : ℚ) := by simp
    rw [hmcast]; simp only [map_neg]
    cases m with
    | zero => simp
    | succ a =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have hh : (1 - C t * X) ^ (a+1)*U t = (1 - C t * X)^a := by rw [pow_succ, mul_assoc, mul_comm ((1 - C t * X)) (U t), hUV, mul_one]
      have hc : C (-(a+1 : ℚ)) = -C (a+1 : ℚ) := by rw [map_neg]
      linear_combination (C (a+1 : ℚ)*C t*(F (a+1) 0).subst (mobius t)) * hh
  have hT0 : constantCoeff ((1 - C t * X) ^ m * (F m 0).subst (mobius t)) = 1 := by
    rw [map_mul, map_pow]; simp only [map_sub, map_one, map_mul, constantCoeff_X, mul_zero, sub_zero, one_pow, one_mul]; rw [← coeff_zero_eq_constantCoeff_apply]
    have hh := local_RS16Series_coeff_mul_subst (F m 0) (mobius t) 1 hY0 0
    calc
      coeff 0 ((F m 0).subst (mobius t)) = coeff 0 (F m 0) := by simpa using hh
      _ = 1 := by simpa only [coeff_zero_eq_constantCoeff] using (local_RS16Translation_F_differential m 0).2
  apply linear_ODE_unique _ _ _ (local_RS16Translation_F_differential m t).1 hT; rw [(local_RS16Translation_F_differential m t).2, hT0]
end Residues
