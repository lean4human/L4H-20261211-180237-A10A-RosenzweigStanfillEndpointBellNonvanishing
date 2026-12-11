import Mathlib

def wishpool_target_prop : Prop :=
  let s₂ (k : ℕ) : ℚ := -(bernoulli k) / (k : ℚ)
  let ordinaryBell (n k : ℕ) (s : ℕ → ℚ) : ℚ :=
    let positions : Finset (Fin (n - k + 1)) := Finset.univ
    let profiles :=
      (Finset.univ : Finset (Fin (n - k + 1) → Fin (k + 1))).filter fun r =>
        positions.sum (fun i => (r i).val) = k ∧
          positions.sum (fun i => (i.val + 1) * (r i).val) = n
    profiles.sum fun r =>
      ((Nat.factorial k : ℚ) / positions.prod (fun i => (Nat.factorial (r i).val : ℚ))) *
        positions.prod (fun i => s (i.val + 1) ^ (r i).val)
  let pBell (n : ℕ) (s : ℕ → ℚ) (t : ℚ) : ℚ :=
    (Finset.range (n + 1)).sum fun k =>
      ((-1 : ℚ) ^ k / (Nat.factorial k : ℚ)) * ordinaryBell n k s * t ^ k
  ∀ m : ℕ, 1 ≤ m → pBell (2 + 2 * m) s₂ (-(2 * (m : ℚ))) ≠ 0
