import SixBirdsQGGR.Foundation.KrausAmplification
import SixBirdsQGGR.Foundation.States
import SixBirdsQGGR.OperatorAlgebra.Expectations

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def unitaryPush (V : CMatrix κ ι) (M : CMatrix ι ι) := V*M*Vᴴ
def unitaryPull (V : CMatrix κ ι) (M : CMatrix κ κ) := Vᴴ*M*V

theorem unitaryPull_push (V : CMatrix κ ι) (hV : IsEncoding V) (M : CMatrix ι ι) :
    unitaryPull V (unitaryPush V M)=M := by
  simp only [unitaryPull,unitaryPush,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᴴ V,hV,Matrix.one_mul,Matrix.mul_one]

theorem unitaryPush_pull (V : CMatrix κ ι) (hV : V*Vᴴ=1) (M : CMatrix κ κ) :
    unitaryPush V (unitaryPull V M)=M := by
  simp only [unitaryPull,unitaryPush,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc V Vᴴ,hV,Matrix.one_mul,Matrix.mul_one]

theorem unitaryPush_mul (V : CMatrix κ ι) (hV : IsEncoding V) (M N : CMatrix ι ι) :
    unitaryPush V M*unitaryPush V N=unitaryPush V (M*N) := by
  simp only [unitaryPush,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᴴ V,hV,Matrix.one_mul]

theorem unitaryPush_adjoint (V : CMatrix κ ι) (M : CMatrix ι ι) :
    (unitaryPush V M)ᴴ=unitaryPush V Mᴴ := by
  simp only [unitaryPush,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem unitaryPush_sum {γ : Type*} [Fintype γ] (V : CMatrix κ ι) (M : γ → CMatrix ι ι) :
    unitaryPush V (∑ r, M r)=∑ r, unitaryPush V (M r) := by
  simp only [unitaryPush,Matrix.mul_sum,Matrix.sum_mul]

theorem unitaryPush_smul (V : CMatrix κ ι) (z : ℂ) (M : CMatrix ι ι) :
    unitaryPush V (z • M)=z • unitaryPush V M := by
  simp only [unitaryPush,Matrix.mul_smul,Matrix.smul_mul]

theorem unitaryPush_sandwich (V : CMatrix κ ι) (K : CMatrix ι ι) (M : CMatrix κ κ) :
    unitaryPush V K*M*(unitaryPush V K)ᴴ=
      unitaryPush V (K*unitaryPull V M*Kᴴ) := by
  rw [unitaryPush_adjoint]
  simp only [unitaryPush,unitaryPull,Matrix.mul_assoc]

theorem unitaryPush_kraus {γ : Type*} [Fintype γ] (V : CMatrix κ ι)
    (K : γ → CMatrix ι ι) (M : CMatrix κ κ) :
    unitaryPush V (krausMap K (unitaryPull V M))=krausMap (fun r => unitaryPush V (K r)) M := by
  simp only [krausMap,unitaryPush_sum,unitaryPush_sandwich]

namespace KrausChannel

def transport (C : KrausChannel ι) (V : CMatrix κ ι) (hV : IsEncoding V) (hOnto : V*Vᴴ=1) :
    KrausChannel κ where
  count := C.count
  operator r := unitaryPush V (C.operator r)
  complete := by
    have hr (r : Fin C.count) :
        (unitaryPush V (C.operator r))ᴴ*unitaryPush V (C.operator r)=
          unitaryPush V ((C.operator r)ᴴ*C.operator r) := by
      rw [unitaryPush_adjoint,unitaryPush_mul V hV]
    change (∑ r, (unitaryPush V (C.operator r))ᴴ*unitaryPush V (C.operator r))=1
    simp only [hr,← unitaryPush_sum,C.complete]
    simp [unitaryPush,hOnto]

theorem transport_formula (C : KrausChannel ι) (V : CMatrix κ ι) (hV : IsEncoding V)
    (hOnto : V*Vᴴ=1) (M : CMatrix κ κ) :
    krausMap (transport C V hV hOnto).operator M=
      unitaryPush V (krausMap C.operator (unitaryPull V M)) :=
  (unitaryPush_kraus V C.operator M).symm

end KrausChannel

def densityUnitaryEquiv (V : CMatrix κ ι) (hV : IsEncoding V) (hOnto : V*Vᴴ=1) :
    Density ι ≃ Density κ where
  toFun ρ := ρ.encode V hV
  invFun ρ := ρ.encode Vᴴ (by simpa [IsEncoding] using hOnto)
  left_inv ρ := by
    apply density_eq_of_matrix_eq
    change Vᴴ*(V*ρ.matrix*Vᴴ)*(Vᴴ)ᴴ=ρ.matrix
    rw [Matrix.conjTranspose_conjTranspose]
    exact unitaryPull_push V hV ρ.matrix
  right_inv ρ := by
    apply density_eq_of_matrix_eq
    change V*(Vᴴ*ρ.matrix*(Vᴴ)ᴴ)*Vᴴ=ρ.matrix
    rw [Matrix.conjTranspose_conjTranspose]
    exact unitaryPush_pull V hOnto ρ.matrix

theorem transport_apply (C : KrausChannel ι) (V : CMatrix κ ι) (hV : IsEncoding V)
    (hOnto : V*Vᴴ=1) (ρ : Density κ) :
    (C.transport V hV hOnto).apply ρ=
      densityUnitaryEquiv V hV hOnto (C.apply ((densityUnitaryEquiv V hV hOnto).symm ρ)) := by
  apply density_eq_of_matrix_eq
  change krausMap (C.transport V hV hOnto).operator ρ.matrix=
    V*krausMap C.operator (Vᴴ*ρ.matrix*(Vᴴ)ᴴ)*Vᴴ
  rw [Matrix.conjTranspose_conjTranspose]
  exact KrausChannel.transport_formula C V hV hOnto ρ.matrix

end SixBirdsQGGR
