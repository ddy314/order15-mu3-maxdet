import Det15.Model
import Mathlib.Algebra.BigOperators.Fin

namespace Det15

open Finset

/-- Exact Laplace expansion, skipping zero entries of the first row. -/
def exactDet {R : Type*} [CommRing R] [DecidableEq R] :
    {n : ℕ} → Matrix (Fin n) (Fin n) R → R
  | 0, _ => 1
  | n + 1, A => ∑ j : Fin (n + 1),
      if A 0 j = 0 then 0 else (-1)^j.val * A 0 j * exactDet (A.submatrix Fin.succ j.succAbove)

theorem exactDet_eq_det {R : Type*} [CommRing R] [DecidableEq R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) : exactDet A = A.det := by
  induction n with
  | zero => simp [exactDet]
  | succ n ih =>
    rw [exactDet, Matrix.det_succ_row_zero]
    apply sum_congr rfl
    intro j _
    rw [ih]
    split_ifs with h
    · simp [h]
    · rfl

end Det15
