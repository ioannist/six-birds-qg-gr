import SixBirdsQGGR.Process.Validity
import SixBirdsQGGR.Foundation.States

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.Controls

def zeroTarget : Qubit → ℂ := fun a => if a = 0 then 1 else 0

def complexTarget : Qubit → ℂ := fun a => if a = 0 then 3/5 else 4/5 * Complex.I

theorem zeroTarget_normalized : Normalized zeroTarget := by
  simp [Normalized, zeroTarget]

theorem complexTarget_normalized : Normalized complexTarget := by
  norm_num [Normalized, complexTarget, Fin.sum_univ_two, map_mul, map_ofNat,
    Complex.mul_re, Complex.mul_im, Complex.ext_iff]

def boundaryControl : Density Qubit := Density.pure zeroTarget (by
  simp [zeroTarget])

def coherentControl : Density Qubit := Density.pure complexTarget (by
  norm_num [complexTarget, Fin.sum_univ_two, map_mul, map_ofNat,
    Complex.mul_re, Complex.mul_im, Complex.ext_iff])

def abIndex : Wire := (0,0,0,0,0,0)
def baIndex : Wire := (0,0,0,0,0,1)

theorem boundary_trace_four : Matrix.trace (switch zeroTarget boundaryControl.matrix) = 4 :=
  switch_trace _ zeroTarget_normalized _

theorem complex_target_trace_four :
    Matrix.trace (switch complexTarget coherentControl.matrix) = 4 :=
  switch_trace _ complexTarget_normalized _

theorem actual_imaginary_coherence :
    switch zeroTarget coherentControl.matrix abIndex baIndex = -(12/25 : ℂ) * Complex.I := by
  norm_num [switch_entry, amplitude, gamma, zeroTarget, coherentControl, Density.pure,
    complexTarget, abIndex, baIndex, Matrix.vecMulVec, map_mul, map_ofNat,
    Complex.mul_re, Complex.mul_im, Complex.ext_iff]

theorem erased_imaginary_coherence :
    dephase (switch zeroTarget coherentControl.matrix) abIndex baIndex = 0 := by
  simp [dephase, abIndex, baIndex]

theorem actual_dephasing_changes_matrix :
    dephase (switch zeroTarget coherentControl.matrix) ≠ switch zeroTarget coherentControl.matrix := by
  intro h
  have he := congrFun (congrFun h abIndex) baIndex
  rw [erased_imaginary_coherence, actual_imaginary_coherence] at he
  norm_num [Complex.ext_iff] at he

theorem traced_final_cannot_distinguish :
    discardFinal (switch zeroTarget coherentControl.matrix) =
      discardFinal (dephase (switch zeroTarget coherentControl.matrix)) :=
  (discardFinal_dephase _).symm

theorem zero_target_gives_zero_process (ρ : CMatrix Qubit Qubit) :
    switch (fun _ => 0) ρ = 0 := by
  ext i j
  rw [switch_entry]
  simp [amplitude, gamma]

theorem normalization_is_required :
    Matrix.trace (switch (fun _ => 0) boundaryControl.matrix) ≠ 4 := by
  rw [zero_target_gives_zero_process]
  norm_num

end SixBirdsQGGR.Process.Controls
