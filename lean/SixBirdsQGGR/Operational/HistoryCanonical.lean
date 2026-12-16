import SixBirdsQGGR.Operational.HistoryKrausRouting
import SixBirdsQGGR.Operational.HistoryWiringProbability

/-! The actual canonical noncommuting trusted words, with the source-Choi
orientation derived from native path routing. The final target is traced. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsQGGR.Operational.History.Wiring
open Process

def quarterScale : ℝ := Real.sqrt 2 / 2

theorem quarter_scale_squared : quarterScale ^ 2 = 1/2 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  dsimp [quarterScale]
  nlinarith

theorem quarter_scale_inverse : quarterScale = (Real.sqrt 2)⁻¹ := by
  have hp : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  rw [inv_eq_one_div]
  apply (eq_div_iff hp.ne').mpr
  dsimp [quarterScale]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- (I+iX)/sqrt(2), in the trusted target basis. -/
def unitaryA : CMatrix Qubit Qubit := fun a b =>
  if a=b then (quarterScale : ℂ) else quarterScale * Complex.I

/-- (I+iY)/sqrt(2); the lower-left sign fixes the overlap orientation. -/
def unitaryB : CMatrix Qubit Qubit := fun a b =>
  if a=b then (quarterScale : ℂ) else if a=0 then quarterScale else -quarterScale

theorem unitary_a_complete : unitaryA.conjTranspose * unitaryA = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    norm_num [unitaryA,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fin.sum_univ_two,Matrix.one_apply,Complex.mul_re,Complex.mul_im] <;>
      nlinarith [quarter_scale_squared]

theorem unitary_b_complete : unitaryB.conjTranspose * unitaryB = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    norm_num [unitaryB,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fin.sum_univ_two,Matrix.one_apply,Complex.mul_re,Complex.mul_im] <;>
      nlinarith [quarter_scale_squared]

theorem canonical_a_tp : ChoiTP (singleChoi unitaryA) :=
  sourceChoi_qubit_tp _ (by simpa using unitary_a_complete)

theorem canonical_b_tp : ChoiTP (singleChoi unitaryB) :=
  sourceChoi_qubit_tp _ (by simpa using unitary_b_complete)

def canonicalPath (c t : Qubit) : ℂ :=
  if t=0 then if c=0 then (1+Complex.I)/2 else (1-Complex.I)/2
  else (-1+Complex.I)/2

theorem canonical_path (c t : Qubit) :
    pathAmplitude WitnessModel.target unitaryA unitaryB c t = canonicalPath c t := by
  fin_cases c
  · change pathAmplitude WitnessModel.target unitaryA unitaryB 0 t = canonicalPath 0 t
    rw [path_zero]
    fin_cases t <;> apply Complex.ext <;>
      norm_num [unitaryA,unitaryB,canonicalPath,Matrix.mulVec,dotProduct,
        Fin.sum_univ_two,WitnessModel.target,Complex.mul_re,Complex.mul_im] <;>
        nlinarith [quarter_scale_squared]
  · change pathAmplitude WitnessModel.target unitaryA unitaryB 1 t = canonicalPath 1 t
    rw [path_one]
    fin_cases t <;> apply Complex.ext <;>
      norm_num [unitaryA,unitaryB,canonicalPath,Matrix.mulVec,dotProduct,
        Fin.sum_univ_two,WitnessModel.target,Complex.mul_re,Complex.mul_im] <;>
        nlinarith [quarter_scale_squared]

theorem canonical_kernel (c d : Qubit) :
    kernel WitnessModel.target (singleChoi unitaryA) (singleChoi unitaryB) 1 c d =
      if c=d then 1 else if c=0 then (1+Complex.I)/2 else (1-Complex.I)/2 := by
  rw [kernel_identity_target]
  simp_rw [canonical_path]
  fin_cases c <;> fin_cases d <;> norm_num [Fin.sum_univ_two,canonicalPath,
    Complex.ext_iff,Complex.mul_re,Complex.mul_im,Complex.star_def,map_ofNat]

theorem identity_kernel (c d : Qubit) :
    kernel WitnessModel.target (singleChoi 1) (singleChoi 1) 1 c d = 1 := by
  rw [kernel_identity_target]
  fin_cases c <;> fin_cases d <;>
    simp [path_zero,path_one,Matrix.one_mulVec,Fin.sum_univ_two,WitnessModel.target]

def zReadout (s : Data) : ℝ :=
  probability s WitnessModel.target (singleChoi 1) (singleChoi 1) 1 .sector 0

def xReadout (s : Data) : ℝ :=
  probability s WitnessModel.target (singleChoi 1) (singleChoi 1) 1 .interference 0

def contextReadout (s : Data) : ℝ :=
  probability s WitnessModel.target (singleChoi unitaryA) (singleChoi unitaryB)
    1 .interference 0

theorem z_readout (s : Data) : zReadout s = s.1 0 := by
  simp [zReadout,probability,response_sector,identity_kernel,weight]

theorem x_readout (s : Data) : xReadout s = mass s/2 + s.2.re := by
  simp [xReadout,probability,response_interference,identity_kernel,mass] <;> ring

theorem context_readout (s : Data) :
    contextReadout s = mass s/2 + (s.2.re-s.2.im)/2 := by
  simp [contextReadout,probability,response_interference,canonical_kernel,mass,
    Complex.mul_re,Complex.mul_im]
  ring

end SixBirdsQGGR.Operational.History.Wiring
