/- Adapted from trureturing, revision 716c2c4ca7c7757615aa991f3880ba673c2f1a58,
D5/S3/ArithSums/LogLaplacianEvenResidueVanishing.lean, Apache-2.0.
Extracted the translation and linear ODE arguments, specialized to rational scalars. -/
import Translate
namespace Residues
open PowerSeries Finset Nat
noncomputable def s2 (j : ℕ) : ℚ := -bernoulli j / (j:ℚ)
lemma mul_subst_coeff (F G V : PowerSeries ℚ) (hG : constantCoeff G = 0) (n : ℕ) : coeff n (V * F.subst G) = ∑ r ∈ range (n+1), coeff r F * coeff n (V * G^r) := by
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
lemma local_RS16Series_odd_zero_of_reflection {F : PowerSeries ℚ} (hF : rescale (-1) F = F) (n : ℕ) (hn : Odd n) : coeff n F = 0 := by
  have h := congrArg (coeff n) hF
  rw [coeff_rescale, hn.neg_one_pow] at h; linear_combination -1/2 * h
lemma local_RS16Translation_F_half_odd (m n : ℕ) (hn : Odd n) : coeff n (F m (1/2)) = 0 := by
  have hs0 : constantCoeff (S m (1/2)) = 0 := by simp [S]
  have hs : HasSubst (S m (1/2)) := HasSubst.of_constantCoeff_zero' hs0
  have hSref : rescale (-1) (S m (1/2)) = S m (1/2) := by
    ext r; rw [coeff_rescale]
    rcases Nat.even_or_odd r with he | ho
    · rw [he.neg_one_pow, one_mul]
    · have href := Polynomial.bernoulli_eval_one_sub r (1/2)
      have hhalf : (Polynomial.bernoulli r).eval (1/2) = 0 := by norm_num only [show (1:ℚ)-1/2 = 1/2 by norm_num] at href; rw [ho.neg_one_pow] at href; linear_combination 1/2 * href
      have hp : (Polynomial.aeval (1/2 : ℚ)) (Polynomial.bernoulli r) = 0 := by
        have ht : (1/2 : ℚ) = algebraMap ℚ ℚ (1/2 : ℚ) := by norm_num
        rw [Polynomial.aeval_def, ht, Polynomial.eval₂_at_apply, hhalf]; simp
      simp only [S, coeff_mk]; rw [hp]; simp
  have hFref : rescale (-1) (F m (1/2)) = F m (1/2) := by rw [rescale_eq_subst]; unfold F; rw [subst_comp_subst_apply hs (HasSubst.smul_X' (-1 : ℚ))]; rw [← rescale_eq_subst, hSref]
  exact local_RS16Series_odd_zero_of_reflection hFref n hn
lemma base_eq (m : ℕ) : pSeries s2 (-(m : ℚ)) = F m 0 := by
  unfold pSeries F; congr 1; ext n
  by_cases hn : n = 0
  · subst n
    simp [entrySeries, S]
  · simp only [coeff_C_mul, coeff_mk, entrySeries, S, hn, ↓reduceIte, s2, neg_neg]
    simp only [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_bernoulli, Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.choose_zero_right]
    have hb : (algebraMap ℚ ℚ) (bernoulli n) = (bernoulli n : ℚ) := by simpa only [Rat.cast_id] using (map_ratCast (algebraMap ℚ ℚ) (bernoulli n))
    simp only [Nat.cast_one, mul_one]; rw [hb]; ring
lemma low {m n r : ℕ} (hr : r ≤ m) (hn : m < n) (t : ℚ) :
    coeff n ((1 - C t * X)^m * (mobius t)^r) = 0 := by
    have hUV : U t * (1 - C t * X) = 1 := by
      have hh := congrArg (rescale t) (mk_one_mul_one_sub_eq_one (S := ℚ))
      simpa only [U, map_mul, map_sub, map_one, rescale_X] using hh
    have hpow (r : ℕ) (hr : r ≤ m) : (1 - C t * X)^m*(mobius t)^r = X^r*(1 - C t * X)^(m-r) := by
      dsimp [mobius]; rw [mul_pow, show m = (m-r)+r by omega, pow_add]
      change (1 - C t * X)^(m-r)*(1 - C t * X)^r*(X^r*U t^r) = X^r*(1 - C t * X)^(m-r+r-r)
      have hh : (1 - C t * X)^(m-r)*(1 - C t * X)^r*(X^r*U t^r) = X^r*(1 - C t * X)^(m-r)*(U t*(1 - C t * X))^r := by rw [mul_pow]; ring
      change (1 - C t * X)^(m-r)*(1 - C t * X)^r*(X^r*U t^r) = X^r*(1 - C t * X)^(m-r)*(U t*(1 - C t * X))^r at hh
      rw [hh, hUV, one_pow, mul_one]; simp only [Nat.add_sub_cancel]
    have hV : (1 - C t * X) = rescale (-t) (1+X) := by rw [map_add, map_one, rescale_X, map_neg]; ring
    have hcoeff (a q : ℕ) : coeff q ((1 - C t * X)^a) = (-t)^q*(Nat.choose a q : ℚ) := by
      rw [hV, ← map_pow, coeff_rescale]; congr 1
      have hpoly : ((1+X : PowerSeries ℚ)^a) = (((1+Polynomial.X : Polynomial ℚ)^a) : PowerSeries ℚ) := by simp
      rw [hpoly, ← Polynomial.coe_pow, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]
    rw [hpow r hr]
    have he : n = (n-r)+r := by omega
    conv_lhs => arg 1; rw [he]
    rw [coeff_X_pow_mul,hcoeff,Nat.choose_eq_zero_of_lt (by omega : m-r < n-r)]
    simp

lemma top (m : ℕ) (r : ℕ) (t : ℚ) :
    coeff r ((1 - C t * X)^m * (mobius t)^r) = 1 := by
  rw [mobius,mul_pow,← mul_assoc,mul_comm _ (X^r),mul_assoc]
  have e : r = 0+r := by omega
  conv_lhs => arg 1; rw [e]
  rw [coeff_X_pow_mul]
  simp
  rw [← coeff_zero_eq_constantCoeff,coeff_rescale,coeff_mk]
  simp

lemma endpoint_shift (m : ℕ) :
    residuePolynomial (2*m+2) s2 (-(2*(m:ℚ))) = coeff (2*m+2) (F (2*m) (1/2)) := by
  have high (n : ℕ) (hn : 2*m < n) :
      coeff n (F (2*m) (1/2)) = ∑ r ∈ Ico (2*m+1) (n+1),
        coeff r (F (2*m) 0) * coeff n ((1-C (1/2:ℚ)*X)^(2*m)*mobius (1/2)^r) := by
    rw [F_translation,mul_subst_coeff _ _ _ (by simp [mobius]),
      ← sum_range_add_sum_Ico _ (by omega : 2*m+1 ≤ n+1)]
    rw [sum_eq_zero (fun r hr => by rw [low (by have := mem_range.mp hr;omega) hn,mul_zero]),zero_add]
  have e := high (2*m+1) (by omega)
  rw [local_RS16Translation_F_half_odd _ _ (by exact ⟨m,rfl⟩),Nat.Ico_succ_singleton,sum_singleton,top,mul_one] at e
  rw [p_coefficient,show (2:ℚ)*m=↑(2*m:ℕ) by push_cast; rfl,base_eq,high _ (by omega),
    sum_Ico_succ_top (by omega),Nat.Ico_succ_singleton,sum_singleton,← e,zero_mul,zero_add,top,mul_one]
end Residues
