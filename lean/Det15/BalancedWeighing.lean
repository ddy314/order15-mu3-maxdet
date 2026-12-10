import Det15.Witness
import Mathlib.Tactic.NormNum

namespace Det15

open scoped Matrix

/-- Explicit balanced weighing matrix `BW(7,4)` from Section 2. -/
def weighing7 : Matrix (Fin 7) (Fin 7) ℤ :=
  ![![0, 0, 1, -1, 0, 1, 1],
    ![-1, 0, 0, 1, -1, 0, 1],
    ![-1, 0, 1, 0, 1, -1, 0],
    ![0, -1, 0, 1, 1, 1, 0],
    ![0, 1, -1, 0, 1, 0, 1],
    ![1, -1, 0, 0, 0, -1, 1],
    ![-1, -1, -1, -1, 0, 0, 0]]

def zeroIncidence7 : Matrix (Fin 7) (Fin 7) ℤ :=
  weighing7.map fun x => if x = 0 then 1 else 0

theorem weighing7_orth : weighing7 * weighing7ᵀ = (4 : ℤ) • 1 := by
  exact Matrix.ext (checkEntries (fun _ _ => inferInstance) (by rfl))

theorem zeroIncidence7_design :
    zeroIncidence7 * zeroIncidence7ᵀ = (2 : ℤ) • 1 + Matrix.of (fun _ _ => (1 : ℤ)) := by
  exact Matrix.ext (checkEntries (fun _ _ => inferInstance) (by rfl))

/-- Explicit balanced weighing matrix `BW(25,16)` from Section 2. -/
def weighing25 : Matrix (Fin 25) (Fin 25) ℤ :=
  ![
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![1, 1, 1, 0, 0, 0, 1, 1, 1, 1, -1, 1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, -1],
    ![1, -1, 1, 0, 0, 0, 1, 1, 1, -1, 1, -1, 1, 1, 1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0],
    ![1, -1, 0, 1, 1, 0, -1, 1, 0, 0, 0, -1, -1, 0, 0, 1, 1, -1, 1, 0, 0, 1, -1, 1, -1],
    ![1, 1, 0, 1, 1, 0, -1, 1, 0, 1, 1, 0, 0, -1, -1, 0, 0, 0, 0, 1, -1, -1, 1, -1, 1],
    ![0, 1, -1, -1, 0, 1, 1, 1, 0, 0, 0, -1, 1, 1, -1, 1, -1, 0, 0, 1, -1, 1, -1, 0, 0],
    ![0, 1, 1, 1, 0, -1, -1, -1, 0, -1, 1, 0, 0, 1, -1, 1, -1, 1, -1, 0, 0, 0, 0, 1, -1],
    ![0, 1, -1, -1, 1, 0, -1, 0, 1, 0, 0, 1, -1, 1, 1, 0, 0, -1, -1, -1, -1, 0, 0, 1, 1],
    ![0, 1, 1, 1, -1, 0, 1, 0, -1, 1, -1, 0, 0, 0, 0, 1, 1, -1, -1, -1, -1, 1, 1, 0, 0],
    ![1, 0, -1, 0, -1, -1, -1, -1, 0, 0, -1, 0, 1, 1, 0, -1, 0, -1, 1, 1, -1, 0, 1, 0, -1],
    ![1, 0, 1, 0, -1, 1, -1, 1, 0, -1, 0, 1, 0, 0, 1, 0, -1, 1, 1, -1, -1, 1, 0, -1, 0],
    ![1, 0, -1, -1, 0, -1, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 1, 0, -1, 0, 1, 1, -1, -1],
    ![1, 0, 1, -1, 0, -1, -1, 0, -1, 1, 0, -1, 0, 1, 0, -1, 0, 0, -1, 0, 1, 1, -1, -1, 1],
    ![1, 0, -1, 1, 1, 0, 0, -1, 1, 0, -1, 0, 1, -1, 1, 1, -1, 0, -1, 0, 1, 1, 0, -1, 0],
    ![1, 0, 1, -1, -1, 0, 0, -1, 1, -1, 0, 1, 0, -1, -1, 1, 1, -1, 0, 1, 0, 0, -1, 0, 1],
    ![1, -1, 0, 0, 1, -1, 1, 0, -1, 0, -1, 1, 0, 1, -1, 1, -1, 0, 1, -1, 0, -1, 0, 0, 1],
    ![1, 1, 0, 0, 1, -1, 1, 0, -1, -1, 0, 0, 1, -1, 1, -1, 1, 1, 0, 0, -1, 0, -1, 1, 0],
    ![1, 1, 0, -1, 0, 1, 0, -1, -1, 0, 1, -1, 0, -1, 0, 0, -1, -1, 1, -1, 1, 0, 1, 1, 0],
    ![1, -1, 0, -1, 0, 1, 0, -1, -1, 1, 0, 0, -1, 0, 1, 1, 0, 1, -1, 1, -1, -1, 0, 0, -1],
    ![0, 1, -1, 0, -1, -1, 0, 1, -1, 0, 1, 1, 0, 0, 1, 1, 0, -1, 0, 0, 1, -1, -1, -1, -1],
    ![0, 1, 1, 0, 1, 1, 0, -1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, -1, 0, -1, -1, -1, -1],
    ![0, 0, 0, 1, -1, -1, 1, -1, 1, 1, 1, -1, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1],
    ![0, 0, 0, 1, 1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0],
    ![1, -1, -1, 1, -1, 1, 0, 0, 0, 1, 1, 1, 1, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, 1, 0],
    ![1, 1, -1, 1, -1, 1, 0, 0, 0, -1, -1, -1, -1, 1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0, 1]]

def support25 : Matrix (Fin 25) (Fin 25) ℤ :=
  weighing25.map fun x => if x = 0 then 0 else 1

def zeroIncidence25 : Matrix (Fin 25) (Fin 25) ℤ :=
  weighing25.map fun x => if x = 0 then 1 else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem weighing25_orth_left : weighing25 * weighing25ᵀ = (16 : ℤ) • 1 := by
  exact Matrix.ext (checkEntries (fun _ _ => inferInstance) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem weighing25_orth_right : weighing25ᵀ * weighing25 = (16 : ℤ) • 1 := by
  exact Matrix.ext (checkEntries (fun _ _ => inferInstance) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem support25_balanced_left :
    support25 * support25ᵀ = (6 : ℤ) • 1 + Matrix.of (fun _ _ => (10 : ℤ)) := by
  exact Matrix.ext (checkEntries (fun _ _ => inferInstance) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem support25_balanced_right :
    support25ᵀ * support25 = (6 : ℤ) • 1 + Matrix.of (fun _ _ => (10 : ℤ)) := by
  exact Matrix.ext (checkEntries (fun _ _ => inferInstance) (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem zeroIncidence25_design :
    zeroIncidence25 * zeroIncidence25ᵀ = (6 : ℤ) • 1 + Matrix.of (fun _ _ => (3 : ℤ)) := by
  exact Matrix.ext (checkEntries (fun _ _ => inferInstance) (by decide +kernel))

end Det15
