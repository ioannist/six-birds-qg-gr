import SixBirdsQGGR.Codes.RecoveryEdgeGram
import SixBirdsQGGR.Entropy.PositiveGramEntropy
import SixBirdsQGGR.Entropy.RecoveredCode

/-! Edge entropy and central area as readouts on the original encoder's fixed
reference-Gram carriers. No spectral support type appears in these readouts. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsQGGR.AbstractRecovery
variable {S P Q : Type*} [Fintype S] [Fintype P] [Fintype Q]
  [DecidableEq S] [DecidableEq P] [DecidableEq Q]
variable {A B : S → Type*} [∀ a, Fintype (A a)] [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]
  [∀ a, Nonempty (A a)] [∀ a, Nonempty (B a)]

def gramEdgeEntropy (W : CMatrix (P × Q) (OAQEC.Logical A B)) (a : S) : ℝ :=
  vonNeumannEntropy (sectorGram W a)/(Fintype.card (B a) : ℝ)+Real.log (Fintype.card (B a))

def gramArea (W : CMatrix (P × Q) (OAQEC.Logical A B)) :
    CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B) := OAQEC.centralDiagonal (gramEdgeEntropy W)

def originalEntropy (W : CMatrix (P × Q) (OAQEC.Logical A B))
    (N : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B)) : ℝ :=
  vonNeumannEntropy (partialTraceRight (W*N*Wᴴ))

theorem sectorGram_entropy (W : CMatrix (P × Q) (OAQEC.Logical A B)) (hW : IsEncoding W)
    (hL : LeftAlgebra W) (hR : RightAlgebra W) (a : S) :
    vonNeumannEntropy (sectorGram W a)=Real.negMulLog (Fintype.card (B a))+
      (Fintype.card (B a) : ℝ)*vonNeumannEntropy (OAQEC.edgeMatrix (recoveredEdge W) a) := by
  have he := PositiveGramFactor.entropy_reverse_gram (sectorGram W a) (sectorGram_positive W a)
  change vonNeumannEntropy (sectorGram W a)=vonNeumannEntropy (recoveryFactor W a*(recoveryFactor W a)ᴴ) at he
  rw [recoveryFactor_reverse_gram W hL hR,vonNeumannEntropy_smul (Fintype.card (B a) : ℝ)
    (OAQEC.edgeMatrix (recoveredEdge W) a) (OAQEC.edgeMatrix_positive (recoveredEdge W) a).isHermitian,OAQEC.edgeMatrix_trace,
    recoveredEdge_normalized W hW hL hR,Complex.one_re,one_mul] at he
  exact he

theorem gramEdgeEntropy_eq (W : CMatrix (P × Q) (OAQEC.Logical A B)) (hW : IsEncoding W)
    (hL : LeftAlgebra W) (hR : RightAlgebra W) (a : S) :
    gramEdgeEntropy W a=vonNeumannEntropy (OAQEC.edgeMatrix (recoveredEdge W) a) := by
  have hd : (Fintype.card (B a) : ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [gramEdgeEntropy,sectorGram_entropy W hW hL hR,Real.negMulLog]
  field_simp [hd]
  ring

theorem gramArea_eq (W : CMatrix (P × Q) (OAQEC.Logical A B)) (hW : IsEncoding W)
    (hL : LeftAlgebra W) (hR : RightAlgebra W) :
    gramArea W=OAQEC.area (recoveredEdge W) (recoveredEdge_normalized W hW hL hR) := by
  change Matrix.diagonal (fun q : OAQEC.Logical A B => (gramEdgeEntropy W q.1 : ℂ))=
    Matrix.diagonal (fun q : OAQEC.Logical A B => (vonNeumannEntropy (OAQEC.edgeMatrix (recoveredEdge W) q.1) : ℂ))
  congr 1
  funext q
  rw [gramEdgeEntropy_eq W hW hL hR]

theorem gramArea_central (W : CMatrix (P × Q) (OAQEC.Logical A B)) (hW : IsEncoding W)
    (hL : LeftAlgebra W) (hR : RightAlgebra W) :
    gramArea W ∈ NormalForm.ambientCenter (NormalForm.leftAlgebra A B) := by
  rw [gramArea_eq W hW hL hR]
  exact recovered_area_central W hW hL hR

theorem gram_harlow (W : CMatrix (P × Q) (OAQEC.Logical A B)) (hW : IsEncoding W)
    (hL : LeftAlgebra W) (hR : RightAlgebra W) (ρ : Density (OAQEC.Logical A B)) :
    originalEntropy W ρ.matrix=(Matrix.trace (ρ.matrix*gramArea W)).re+OAQEC.algebraEntropy ρ := by
  rw [gramArea_eq W hW hL hR]
  exact recovered_harlow W hW hL hR ρ

/-- The raw-matrix readout is defined everywhere; legality is needed only at
points where the original physical state and its Harlow law are interpreted. -/
theorem gram_matrix_harlow (W : CMatrix (P × Q) (OAQEC.Logical A B)) (hW : IsEncoding W)
    (hL : LeftAlgebra W) (hR : RightAlgebra W)
    (N : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B))
    (hN : N.PosSemidef) (htr : Matrix.trace N=1) :
    originalEntropy W N=(Matrix.trace (N*gramArea W)).re+OAQEC.matrixAlgebraEntropy N :=
  gram_harlow W hW hL hR ⟨N,hN,htr⟩

end SixBirdsQGGR.AbstractRecovery
