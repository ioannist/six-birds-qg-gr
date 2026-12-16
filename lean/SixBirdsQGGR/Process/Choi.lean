import SixBirdsQGGR.Process.Born

/-! Source-convention Choi representation of actual finite rectangular Kraus
maps. The transpose in Araújo's CJ definition is explicit, not suppressed. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process

variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α]

/-- The conjugated pure-CJ vectors of the rectangular Kraus operators. -/
def sourceChoi (K : α → CMatrix κ ι) : CMatrix (ι × κ) (ι × κ) :=
  ∑ r, Matrix.vecMulVec (fun p => star (K r p.2 p.1))
    (star (fun p => star (K r p.2 p.1)))

theorem sourceChoi_positive (K : α → CMatrix κ ι) : (sourceChoi K).PosSemidef :=
  Matrix.posSemidef_sum _ (fun r _ => Matrix.posSemidef_vecMulVec_self_star (fun p : ι × κ => star (K r p.2 p.1)))

theorem sourceChoi_entry (K : α → CMatrix κ ι) (a b : ι) (x y : κ) :
    sourceChoi K (a,x) (b,y) = ∑ r, star (K r x a) * K r y b := by
  simp [sourceChoi,Matrix.sum_apply,Matrix.vecMulVec]

/-- Full transpose of the ordinary Choi block matrix, in input/output order. -/
def choiFromMap [DecidableEq ι] (Φ : CMatrix ι ι → CMatrix κ κ) :
    CMatrix (ι × κ) (ι × κ) := fun p q => Φ (Matrix.single q.1 p.1 1) q.2 p.2

theorem sourceChoi_krausMap [DecidableEq ι] (K : α → CMatrix κ ι) :
    sourceChoi K = choiFromMap (krausMap K) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  rw [sourceChoi_entry]
  simp [choiFromMap,krausMap,Matrix.sum_apply,Matrix.mul_apply,Matrix.single_apply,
    Matrix.conjTranspose_apply,ite_and,ite_mul,mul_ite,mul_comm]

theorem sourceChoi_partialTrace (K : α → CMatrix κ ι) (a b : ι) :
    (∑ x : κ, sourceChoi K (a,x) (b,x)) = (∑ r, (K r).conjTranspose * K r) a b := by
  simp only [sourceChoi_entry,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
  exact Finset.sum_comm

theorem sourceChoi_tp [DecidableEq ι] (K : α → CMatrix κ ι)
    (hK : ∑ r, (K r).conjTranspose * K r = 1) (a b : ι) :
    (∑ x : κ, sourceChoi K (a,x) (b,x)) = if a = b then 1 else 0 := by
  rw [sourceChoi_partialTrace,hK,Matrix.one_apply]

/-- Every finite qubit CPTP Kraus family has a source-convention TP Choi matrix. -/
theorem sourceChoi_qubit_tp (K : α → CMatrix Qubit Qubit)
    (hK : ∑ r, (K r).conjTranspose * K r = 1) : ChoiTP (sourceChoi K) :=
  sourceChoi_tp K hK

theorem born_kraus_normalized {β : Type*} [Fintype β]
    (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit)
    (K : α → CMatrix Qubit Qubit) (L : β → CMatrix Qubit Qubit)
    (hK : ∑ r, (K r).conjTranspose * K r = 1)
    (hL : ∑ r, (L r).conjTranspose * L r = 1) :
    born (sourceChoi K) (sourceChoi L) (switch ψ ρ.matrix) = 1 :=
  born_switch_normalized ψ hψ ρ _ _ (sourceChoi_qubit_tp K hK) (sourceChoi_qubit_tp L hL)

end SixBirdsQGGR.Process
