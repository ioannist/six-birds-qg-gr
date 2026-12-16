import SixBirdsQGGR.Process.AssignedContext

/-! Mixed-density sequential interpretation of a canonical circuit. This
connects the physical context's nested channel action to the existing full
native output, rather than assigning a represented readout by definition. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker
namespace SixBirdsQGGR.Process.AssignedPorts
open LocalOperation Comb
variable {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]

theorem outer_image (K : CMatrix O I) (v : I → ℂ) :
    K*Matrix.vecMulVec v (star v)*K.conjTranspose=
      Matrix.vecMulVec (K *ᵥ v) (star (K *ᵥ v)) := by
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]

theorem history_outer (h : History I O) (v : I → ℂ) :
    h.output (Matrix.vecMulVec v (star v))=
      ∑ r,Matrix.vecMulVec (h.operator r *ᵥ v) (star (h.operator r *ᵥ v)) := by
  simp only [History.output,krausMap,outer_image]

theorem kraus_outer {S : Type} [Fintype S] (K : S → CMatrix O I) (v : I → ℂ) :
    krausMap K (Matrix.vecMulVec v (star v))=
      ∑ r,Matrix.vecMulVec (K r *ᵥ v) (star (K r *ᵥ v)) := by
  simp only [krausMap,outer_image]

theorem kraus_sum {S A : Type} [Fintype S] [Fintype A]
    (K : S → CMatrix O I) (X : A → CMatrix I I) :
    krausMap K (∑ a,X a)=∑ a,krausMap K (X a) := by
  simp only [krausMap,Matrix.mul_sum,Matrix.sum_mul]
  exact Finset.sum_comm

theorem memory_vec {E : Type} [Fintype E] [DecidableEq E]
    (K : CMatrix O I) (v : I×E → ℂ) :
    (K ⊗ₖ (1:CMatrix E E)) *ᵥ v=fun p => ∑ i,K p.1 i*v (i,p.2) := by
  ext ⟨o,e⟩
  simp [Matrix.mulVec,dotProduct,Matrix.kroneckerMap_apply,Matrix.one_apply,Fintype.sum_prod_type]

variable {R E D U V : Type} [Fintype R] [Fintype E] [Fintype D] [Fintype U] [Fintype V]
  [DecidableEq E] [DecidableEq D] (C : Circuit R E D U V)

def densityOutput (a b : History Qubit Qubit) : CMatrix Final Final :=
  krausMap C.last ((withMemory (E:=D) b).output
    (krausMap C.link ((withMemory (E:=E) a).output C.sourceDensity.matrix)))

def outputVector (a b : History Qubit Qubit) (r : R) (u : U) (v : V)
    (i : Fin a.count) (j : Fin b.count) : Final → ℂ :=
  C.last v *ᵥ ((b.operator j ⊗ₖ (1:CMatrix D D)) *ᵥ
    (C.link u *ᵥ ((a.operator i ⊗ₖ (1:CMatrix E E)) *ᵥ C.source r)))

def unitOperator (K : CMatrix Qubit Qubit) : CMatrix Qubit (Unit×Qubit) := fun o p => K o p.2

theorem vector_return (a b : History Qubit Qubit) (r : R) (u : U) (v : V)
    (i : Fin a.count) (j : Fin b.count) : outputVector C a b r u v i j=
      fun f => finalAmplitude C (unitOperator (a.operator i)) (unitOperator (b.operator j)) r u v f ((),()) := by
  funext f
  unfold outputVector
  rw [memory_vec,memory_vec]
  rfl

theorem density_output_gram (a b : History Qubit Qubit) : densityOutput C a b=
    ∑ r,∑ i,∑ u,∑ j,∑ v,
      Matrix.vecMulVec (outputVector C a b r u v i j) (star (outputVector C a b r u v i j)) := by
  simp only [densityOutput,withMemory,ofFamily_output,Circuit.sourceDensity]
  simp only [kraus_sum,kraus_outer]
  rfl

end SixBirdsQGGR.Process.AssignedPorts
