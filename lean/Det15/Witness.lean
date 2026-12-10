import Det15.Model
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.BigOperators.Fin

namespace Det15

theorem checkEntries {n : ℕ} {P : Fin n → Fin n → Prop}
    (d : ∀ i j, Decidable (P i j))
    (h : ((List.finRange n).all fun i => (List.finRange n).all fun j =>
      @decide (P i j) (d i j)) = true) : ∀ i j, P i j := by
  intro i j
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i))
    j (List.mem_finRange j))

private def weighing : Matrix (Fin 7) (Fin 7) ℤ :=
  ![![0, 0, 1, -1, 0, 1, 1],
    ![-1, 0, 0, 1, -1, 0, 1],
    ![-1, 0, 1, 0, 1, -1, 0],
    ![0, -1, 0, 1, 1, 1, 0],
    ![0, 1, -1, 0, 1, 0, 1],
    ![1, -1, 0, 0, 0, -1, 1],
    ![-1, -1, -1, -1, 0, 0, 0]]

/-- The block construction from the paper's displayed `W₇`. -/
def paperWitness : Exponents 15 := fun i j =>
  if hi : i.val < 14 then
    if hj : j.val < 14 then
      let w := weighing ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩
      if i.val % 2 = j.val % 2 then (w : Phase) else ((-w : ℤ) : Phase)
    else 2
  else 0

def friendshipGram : Matrix (Fin 15) (Fin 15) Eisenstein := fun i j =>
  if i = j then 15
  else if i.val = 14 then ⟨2, 1⟩
  else if j.val = 14 then ⟨1, -1⟩
  else if i.val / 2 = j.val / 2 then 3
  else 0

/-- The exact row operations that triangularize `friendshipGram`. -/
private def elimination : Matrix (Fin 15) (Fin 15) Eisenstein := fun i j =>
  if i.val = 14 then
    if i = j then 18 else ⟨-2, -1⟩
  else if i.val % 2 = 0 then
    if i = j then 1 else 0
  else if i = j then 5
  else if j.val + 1 = i.val then -1
  else 0

private def triangular : Matrix (Fin 15) (Fin 15) Eisenstein := fun i j =>
  if i = j then
    if i.val = 14 then 228 else if i.val % 2 = 0 then 15 else 72
  else if j.val = 14 then
    if i.val % 2 = 0 then ⟨1, -1⟩ else ⟨4, -4⟩
  else if i.val % 2 = 0 ∧ j.val = i.val + 1 then 3
  else 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem rowGram_paperWitness : rowGram paperWitness = friendshipGram := by
  exact Matrix.ext (checkEntries (fun _ _ => inferInstance) (by rfl))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem elimination_mul : elimination * friendshipGram = triangular := by
  exact Matrix.ext (checkEntries (fun _ _ => inferInstance) (by rfl))

set_option maxRecDepth 4096 in
theorem det_friendshipGram : friendshipGram.det = algebraMap ℤ Eisenstein bound := by
  have hL : elimination.IsLowerTriangular := fun i j =>
    checkEntries (P := fun i j => i < j → elimination i j = 0) (fun _ _ => inferInstance) (by rfl) i j
  have hU : triangular.IsUpperTriangular := fun i j =>
    checkEntries (P := fun i j => j < i → triangular i j = 0) (fun _ _ => inferInstance) (by rfl) i j
  have h := congrArg Matrix.det elimination_mul
  rw [Matrix.det_mul, Matrix.det_of_isLowerTriangular _ hL, Matrix.det_of_isUpperTriangular hU] at h
  have hdL : (∏ i : Fin 15, elimination i i).re = 1406250 := by decide
  have hiL : (∏ i : Fin 15, elimination i i).im = 0 := by decide
  have hdU : (∏ i : Fin 15, triangular i i).re = 390751933281730560000000 := by decide
  have hiU : (∏ i : Fin 15, triangular i i).im = 0 := by decide
  have hRe := congrArg QuadraticAlgebra.re h
  have hIm := congrArg QuadraticAlgebra.im h
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, hdL, hiL, hdU, hiU,
    mul_zero, zero_mul, add_zero] at hRe hIm
  apply QuadraticAlgebra.ext
  · change friendshipGram.det.re = bound
    unfold bound
    omega
  · change friendshipGram.det.im = 0
    omega

theorem squaredDet_of_friendshipGram {H : Exponents 15} (h : rowGram H = friendshipGram) :
    squaredDet H = bound := by
  exact congrArg QuadraticAlgebra.re ((det_rowGram H).symm.trans (h ▸ det_friendshipGram))

theorem paperWitness_attains : squaredDet paperWitness = bound :=
  squaredDet_of_friendshipGram rowGram_paperWitness

end Det15
