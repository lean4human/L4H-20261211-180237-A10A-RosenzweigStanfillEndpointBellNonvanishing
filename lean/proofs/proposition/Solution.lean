import Target
import Expand

theorem wishpool_solution : wishpool_target_prop := by
  intro m hm
  rw [Nat.add_comm 2 (2*m)]
  exact Residues.nonzero m hm
