import Endpoint
namespace Residues
open PowerSeries Real Finset
noncomputable section

theorem convolution (m j r : ℕ) (hn : 0 < r) :
    mag ((S (2*m) (1/2))^(r+1)) (2*j) ≤
    ∑ i ∈ range (j-1), mag ((S (2*m) (1/2))^r) (2*(i+1)) * mag (S (2*m) (1/2)) (2*j-2*(i+1)) := by
  let f := fun i : ℕ => 2*(i+1)
  have sub : (range (j-1)).image f ⊆ range (2*j+1) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    simp only [mem_range,f] at *
    omega
  rw [mag,pow_succ,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a ((S (2*m) (1/2))^r) * coeff b (S (2*m) (1/2))),
    ← sum_subset sub]
  · rw [sum_image (by intro i _ k _ h; dsimp [f] at h; omega),Rat.cast_sum,Finset.sum_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i hi
    rw [mem_range] at hi
    dsimp [f,mag]
    rw [Rat.cast_mul,show (2*π)^(2*j) = (2*π)^(2*(i+1))*(2*π)^(2*j-2*(i+1)) by
      rw [← pow_add,Nat.add_sub_of_le (by omega)],← abs_mul]
    exact le_of_eq (congrArg abs (by ring))
  intro x hx hu
  rw [mem_range] at hx
  by_cases a : x < 2*r
  · rw [support m a,zero_mul]
  by_cases b : 2*j-x < 2
  · have z := support (k:=1) m (n:=2*j-x) (by omega)
    rw [pow_one] at z
    rw [z,mul_zero]
  have ho : Odd x := by
    rcases Nat.even_or_odd x with ⟨k,hk⟩|hh
    · exact (hu (mem_image.mpr ⟨k-1,mem_range.mpr (by omega),by dsimp [f]; omega⟩)).elim
    exact hh
  have h := local_RS16Series_odd_zero_of_reflection
    (show rescale (-1) ((S (2*m) (1/2))^r) = (S (2*m) (1/2))^r by rw [map_pow,reflect]) x ho
  rw [h,zero_mul]
end
end Residues
