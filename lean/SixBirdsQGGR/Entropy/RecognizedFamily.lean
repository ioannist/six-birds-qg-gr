import SixBirdsQGGR.Entropy.RecoveryGramVariation

/-! First law for an arbitrary original encoder family with complementary
recovery. Certified data are primitive matrices and actual support laws, not
physical normal-form choices or entropy/derivative conclusions. -/
noncomputable section
open scoped BigOperators Matrix Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open Filter Topology
namespace SixBirdsQGGR.AbstractRecovery
variable {S : Type*} [Fintype S] [DecidableEq S]

structure RecognizedFamily (A B D G : S → Type*) (P Q : Type*)
    [∀ a, Fintype (A a)] [∀ a, Fintype (B a)] [∀ a, Fintype (D a)] [∀ a, Fintype (G a)]
    [Fintype P] [Fintype Q] where
  encoding : ℝ → CMatrix (P × Q) (OAQEC.Logical A B)
  logical : ℝ → EntropyVariation.SelfAdjointMatrix (OAQEC.Logical A B)
  logicalEmbedding : ℝ → ∀ a, CMatrix (A a) (D a)
  logicalCoordinates : ℝ → ∀ a, EntropyVariation.SelfAdjointMatrix (D a)
  gramEmbedding : ℝ → ∀ a, CMatrix (B a × Q) (G a)
  gramCoordinates : ℝ → ∀ a, EntropyVariation.SelfAdjointMatrix (G a)

structure RecognizedTangent (A B D G : S → Type*) (P Q : Type*)
    [∀ a, Fintype (A a)] [∀ a, Fintype (B a)] [∀ a, Fintype (D a)] [∀ a, Fintype (G a)]
    [Fintype P] [Fintype Q] where
  encoding : CMatrix (P × Q) (OAQEC.Logical A B)
  logical : EntropyVariation.SelfAdjointMatrix (OAQEC.Logical A B)
  logicalEmbedding : ∀ a, CMatrix (A a) (D a)
  logicalCoordinates : ∀ a, EntropyVariation.SelfAdjointMatrix (D a)
  gramEmbedding : ∀ a, CMatrix (B a × Q) (G a)
  gramCoordinates : ∀ a, EntropyVariation.SelfAdjointMatrix (G a)

variable {A B D G : S → Type*} {P Q : Type*}
  [∀ a, Fintype (A a)] [∀ a, Fintype (B a)] [∀ a, Fintype (D a)] [∀ a, Fintype (G a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)] [∀ a, DecidableEq (D a)] [∀ a, DecidableEq (G a)]
  [∀ a, Nonempty (A a)] [∀ a, Nonempty (B a)]
  [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
namespace RecognizedFamily
variable (C : RecognizedFamily A B D G P Q)

structure Certified (t : ℝ) : Prop where
  encoding : IsEncoding (C.encoding t)
  leftRecovery : LeftAlgebra (C.encoding t)
  rightRecovery : RightAlgebra (C.encoding t)
  logicalPositive : (C.logical t : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B)).PosSemidef
  logicalTrace : Matrix.trace (C.logical t : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B))=1
  logicalIsometry : ∀ a, IsEncoding (C.logicalEmbedding t a)
  logicalReduction : ∀ a, OAQEC.logicalMarginal (C.logical t : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B)) a=
    C.logicalEmbedding t a*(C.logicalCoordinates t a : CMatrix (D a) (D a))*(C.logicalEmbedding t a)ᴴ
  gramIsometry : ∀ a, IsEncoding (C.gramEmbedding t a)
  gramReduction : ∀ a, sectorGram (C.encoding t) a=
    C.gramEmbedding t a*(C.gramCoordinates t a : CMatrix (G a) (G a))*(C.gramEmbedding t a)ᴴ

structure Differentiates (Δ : RecognizedTangent A B D G P Q) (t : ℝ) : Prop where
  encoding : HasDerivAt C.encoding Δ.encoding t
  logical : HasDerivAt C.logical Δ.logical t
  logicalEmbedding : ∀ a, HasDerivAt (fun s => C.logicalEmbedding s a) (Δ.logicalEmbedding a) t
  logicalCoordinates : ∀ a, HasDerivAt (fun s => C.logicalCoordinates s a) (Δ.logicalCoordinates a) t
  gramEmbedding : ∀ a, HasDerivAt (fun s => C.gramEmbedding s a) (Δ.gramEmbedding a) t
  gramCoordinates : ∀ a, HasDerivAt (fun s => C.gramCoordinates s a) (Δ.gramCoordinates a) t

structure Regular (t : ℝ) : Prop where
  logical : ∀ a, (C.logicalCoordinates t a : CMatrix (D a) (D a)).PosDef
  gram : ∀ a, (C.gramCoordinates t a : CMatrix (G a) (G a)).PosDef

def entropy (t : ℝ) : ℝ := originalEntropy (C.encoding t) (C.logical t : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B))

def state (t : ℝ) (ht : C.Certified t) : Density (P × Q) :=
  (⟨C.logical t,ht.logicalPositive,ht.logicalTrace⟩ : Density (OAQEC.Logical A B)).encode (C.encoding t) ht.encoding

theorem entropy_eq_state (t : ℝ) (ht : C.Certified t) :
    C.entropy t=vonNeumannEntropy (C.state t ht).marginalRight.matrix := rfl

/-- Full ambient density tangent of the original encoder, including both
encoder-motion terms and the logical-state term. -/
theorem physicalMatrix_hasDerivAt (Δ : RecognizedTangent A B D G P Q) (t : ℝ)
    (hd : C.Differentiates Δ t) :
    HasDerivAt (fun s => C.encoding s*
      (C.logical s : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B))*(C.encoding s)ᴴ)
      (Δ.encoding*(C.logical t : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B))*(C.encoding t)ᴴ+
        C.encoding t*(Δ.logical : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B))*(C.encoding t)ᴴ+
        C.encoding t*(C.logical t : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B))*Δ.encodingᴴ) t := by
  have hN : HasDerivAt (fun s => (C.logical s : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B)))
      (Δ.logical : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B)) t :=
    (EntropyVariation.selfAdjointCoe (ι := OAQEC.Logical A B)).hasFDerivAt.comp_hasDerivAt t hd.logical
  have h1 := MatrixCalculus.hasDerivAt_mul _ _ _ _ t hd.encoding hN
  have h2 := MatrixCalculus.hasDerivAt_mul _ _ _ _ t h1
    (MatrixCalculus.hasDerivAt_adjoint C.encoding Δ.encoding t hd.encoding)
  simpa only [Matrix.add_mul,Matrix.mul_assoc,add_assoc] using h2

theorem zero_sector (t : ℝ) (ht : C.Certified t) (a : S) [IsEmpty (D a)] :
    OAQEC.logicalMarginal (C.logical t : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B)) a=0 := by
  rw [ht.logicalReduction a]
  have hz : (C.logicalCoordinates t a : CMatrix (D a) (D a))=0 := Subsingleton.elim _ _
  rw [hz,Matrix.mul_zero,Matrix.zero_mul]

def edgeSlope (Δ : RecognizedTangent A B D G P Q) (t : ℝ) : S → ℝ :=
  gramEdgeSlope (C.encoding t) Δ.encoding

def stateTerm (Δ : RecognizedTangent A B D G P Q) (t : ℝ) : ℝ :=
  (Matrix.trace ((Δ.logical : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B))*gramArea (C.encoding t))).re

def areaTerm (Δ : RecognizedTangent A B D G P Q) (t : ℝ) : ℝ :=
  (Matrix.trace ((C.logical t : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B))*OAQEC.centralDiagonal (C.edgeSlope Δ t))).re

def bulkSlope (Δ : RecognizedTangent A B D G P Q) (t : ℝ) : ℝ :=
  OAQEC.matrixBulkSlope (C.logical t : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B))
    (Δ.logical : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B))

theorem marginal_hasDerivAt (Δ : RecognizedTangent A B D G P Q) (t : ℝ)
    (hd : C.Differentiates Δ t) (a : S) :
    HasDerivAt (fun s => OAQEC.logicalMarginal (C.logical s : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B)) a)
      (OAQEC.logicalMarginal (Δ.logical : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B)) a) t := by
  have hm := (OAQEC.marginalMap (A := A) (B := B) a).hasFDerivAt.comp_hasDerivAt t hd.logical
  exact (EntropyVariation.selfAdjointCoe (ι := A a)).hasFDerivAt.comp_hasDerivAt t hm

theorem algebraEntropy_hasDerivAt (Δ : RecognizedTangent A B D G P Q) (t : ℝ)
    (hd : C.Differentiates Δ t) (hp : C.Regular t) (hc : ∀ᶠ s in 𝓝 t, C.Certified s) :
    HasDerivAt (fun s => OAQEC.matrixAlgebraEntropy (C.logical s : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B)))
      (C.bulkSlope Δ t) t := by
  have hs : HasDerivAt
      (fun s => ∑ a, vonNeumannEntropy (OAQEC.logicalMarginal (C.logical s : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B)) a))
      (C.bulkSlope Δ t) t := by
    unfold bulkSlope OAQEC.matrixBulkSlope
    apply HasDerivAt.fun_sum
    intro a _
    apply EntropyVariation.support_stratum_entropy_hasDerivAt _ _ (C.marginal_hasDerivAt Δ t hd a)
      (fun s => C.logicalEmbedding s a) (Δ.logicalEmbedding a)
      (fun s => C.logicalCoordinates s a) (Δ.logicalCoordinates a)
      (hd.logicalEmbedding a) (hd.logicalCoordinates a) (hp.logical a)
    filter_upwards [hc] with s hs
    exact ⟨hs.logicalIsometry a,hs.logicalReduction a⟩
  apply hs.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun s => OAQEC.matrixAlgebraEntropy_eq_sum _
    (EntropyVariation.selfAdjoint_isHermitian (C.logical s)))

theorem edgeEntropy_hasDerivAt (Δ : RecognizedTangent A B D G P Q) (t : ℝ)
    (hd : C.Differentiates Δ t) (hp : C.Regular t) (hc : ∀ᶠ s in 𝓝 t, C.Certified s) (a : S) :
    HasDerivAt (fun s => gramEdgeEntropy (C.encoding s) a) (C.edgeSlope Δ t a) t := by
  apply gramEdgeEntropy_hasDerivAt C.encoding Δ.encoding t hd.encoding
    (hc.mono fun _ hs => hs.encoding) a (fun s => C.gramEmbedding s a) (Δ.gramEmbedding a)
    (fun s => C.gramCoordinates s a) (Δ.gramCoordinates a)
    (hd.gramEmbedding a) (hd.gramCoordinates a) (hp.gram a)
  filter_upwards [hc] with s hs
  exact ⟨hs.gramIsometry a,hs.gramReduction a⟩

/-- Every component derivative is constructed from actual original matrix
curves. No spectral eigenbasis or physical normal-form family is supplied. -/
theorem firstLaw (Δ : RecognizedTangent A B D G P Q) (t : ℝ)
    (hd : C.Differentiates Δ t) (hp : C.Regular t) (hc : ∀ᶠ s in 𝓝 t, C.Certified s) :
    HasDerivAt C.entropy (C.stateTerm Δ t+C.areaTerm Δ t+C.bulkSlope Δ t) t := by
  have hN : HasDerivAt (fun s => (C.logical s : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B)))
      (Δ.logical : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B)) t :=
    (EntropyVariation.selfAdjointCoe (ι := OAQEC.Logical A B)).hasFDerivAt.comp_hasDerivAt t hd.logical
  have hL := gramArea_hasDerivAt C.encoding (C.edgeSlope Δ t) t (C.edgeEntropy_hasDerivAt Δ t hd hp hc)
  have hm := MatrixCalculus.hasDerivAt_mul _ _ _ _ t hN hL
  have ht := EntropyVariation.matrixRealTrace.hasFDerivAt.comp_hasDerivAt t hm
  change HasDerivAt (fun s => (Matrix.trace ((C.logical s : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B))*gramArea (C.encoding s))).re)
    (Matrix.trace ((Δ.logical : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B))*gramArea (C.encoding t)+
      (C.logical t : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B))*OAQEC.centralDiagonal (C.edgeSlope Δ t))).re t at ht
  rw [Matrix.trace_add,Complex.add_re] at ht
  apply (ht.add (C.algebraEntropy_hasDerivAt Δ t hd hp hc)).congr_of_eventuallyEq
  filter_upwards [hc] with s hs
  exact gram_matrix_harlow (C.encoding s) hs.encoding hs.leftRecovery hs.rightRecovery
    (C.logical s : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B)) hs.logicalPositive hs.logicalTrace

theorem firstLaw_on (U : Set ℝ) (hU : IsOpen U) (Δ : ℝ → RecognizedTangent A B D G P Q)
    (hd : ∀ t ∈ U, C.Differentiates (Δ t) t) (hp : ∀ t ∈ U, C.Regular t)
    (hc : ∀ t ∈ U, C.Certified t) :
    ∀ t ∈ U, deriv C.entropy t=C.stateTerm (Δ t) t+C.areaTerm (Δ t) t+C.bulkSlope (Δ t) t := by
  intro t ht
  apply (C.firstLaw (Δ t) t (hd t ht) (hp t ht) _).deriv
  filter_upwards [hU.mem_nhds ht] with s hs
  exact hc s hs

end RecognizedFamily
end SixBirdsQGGR.AbstractRecovery
