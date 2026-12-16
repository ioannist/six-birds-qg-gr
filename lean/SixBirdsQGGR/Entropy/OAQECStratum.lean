import SixBirdsQGGR.Entropy.OAQECLocal
import SixBirdsQGGR.Entropy.SupportStratum

/-! A local support-stratum first law for the actual general sector code.
Records contain matrix curves and primitive matrix laws, never entropy laws. -/
noncomputable section
open scoped BigOperators Matrix Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open Filter Topology
namespace SixBirdsQGGR.OAQEC
variable {S : Type*} [Fintype S] [DecidableEq S]

structure StratumFamily (A B E F D G : S → Type*)
    [∀ a, Fintype (A a)] [∀ a, Fintype (B a)] [∀ a, Fintype (E a)] [∀ a, Fintype (F a)]
    [∀ a, Fintype (D a)] [∀ a, Fintype (G a)] where
  logical : ℝ → EntropyVariation.SelfAdjointMatrix (Logical A B)
  ket : ℝ → ∀ a, E a × F a → ℂ
  logicalEmbedding : ℝ → ∀ a, CMatrix (A a) (D a)
  logicalCoordinates : ℝ → ∀ a, EntropyVariation.SelfAdjointMatrix (D a)
  edgeEmbedding : ℝ → ∀ a, CMatrix (E a) (G a)
  edgeCoordinates : ℝ → ∀ a, EntropyVariation.SelfAdjointMatrix (G a)

structure StratumTangent (A B E F D G : S → Type*)
    [∀ a, Fintype (A a)] [∀ a, Fintype (B a)] [∀ a, Fintype (E a)] [∀ a, Fintype (F a)]
    [∀ a, Fintype (D a)] [∀ a, Fintype (G a)] where
  logical : EntropyVariation.SelfAdjointMatrix (Logical A B)
  logicalEmbedding : ∀ a, CMatrix (A a) (D a)
  logicalCoordinates : ∀ a, EntropyVariation.SelfAdjointMatrix (D a)
  edgeEmbedding : ∀ a, CMatrix (E a) (G a)
  edgeCoordinates : ∀ a, EntropyVariation.SelfAdjointMatrix (G a)

variable {A B E F D G : S → Type*}
  [∀ a, Fintype (A a)] [∀ a, Fintype (B a)] [∀ a, Fintype (E a)] [∀ a, Fintype (F a)]
  [∀ a, Fintype (D a)] [∀ a, Fintype (G a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]
  [∀ a, DecidableEq (E a)] [∀ a, DecidableEq (F a)]
  [∀ a, DecidableEq (D a)] [∀ a, DecidableEq (G a)]

namespace StratumFamily
variable (C : StratumFamily A B E F D G)

/-- Local legality, normalization and actual support identifications. In a zero
sector D a can be empty. No conditional state at that sector is constructed. -/
structure Certified (t : ℝ) : Prop where
  logicalPositive : (C.logical t : CMatrix (Logical A B) (Logical A B)).PosSemidef
  logicalTrace : Matrix.trace (C.logical t : CMatrix (Logical A B) (Logical A B))=1
  edgeNormalized : ∀ a, ∑ x, C.ket t a x*star (C.ket t a x)=1
  logicalIsometry : ∀ a, IsEncoding (C.logicalEmbedding t a)
  logicalReduction : ∀ a, logicalMarginal (C.logical t : CMatrix (Logical A B) (Logical A B)) a=
    C.logicalEmbedding t a*(C.logicalCoordinates t a : CMatrix (D a) (D a))*(C.logicalEmbedding t a)ᴴ
  edgeIsometry : ∀ a, IsEncoding (C.edgeEmbedding t a)
  edgeReduction : ∀ a, edgeMatrix (C.ket t) a=
    C.edgeEmbedding t a*(C.edgeCoordinates t a : CMatrix (G a) (G a))*(C.edgeEmbedding t a)ᴴ

structure Differentiates (Δ : StratumTangent A B E F D G) (t : ℝ) : Prop where
  logical : HasDerivAt C.logical Δ.logical t
  logicalEmbedding : ∀ a, HasDerivAt (fun s => C.logicalEmbedding s a) (Δ.logicalEmbedding a) t
  logicalCoordinates : ∀ a, HasDerivAt (fun s => C.logicalCoordinates s a) (Δ.logicalCoordinates a) t
  edgeEmbedding : ∀ a, HasDerivAt (fun s => C.edgeEmbedding s a) (Δ.edgeEmbedding a) t
  edgeCoordinates : ∀ a, HasDerivAt (fun s => C.edgeCoordinates s a) (Δ.edgeCoordinates a) t

structure Regular (t : ℝ) : Prop where
  logical : ∀ a, (C.logicalCoordinates t a : CMatrix (D a) (D a)).PosDef
  edge : ∀ a, (C.edgeCoordinates t a : CMatrix (G a) (G a)).PosDef

def entropy (t : ℝ) : ℝ :=
  matrixPhysicalEntropy (C.ket t) (C.logical t : CMatrix (Logical A B) (Logical A B))

def state (t : ℝ) (ht : C.Certified t) : Density (Left A E × Right B F) :=
  encode (C.ket t) ht.edgeNormalized ⟨C.logical t,ht.logicalPositive,ht.logicalTrace⟩

theorem entropy_eq_state (t : ℝ) (ht : C.Certified t) :
    C.entropy t=vonNeumannEntropy (C.state t ht).marginalRight.matrix := rfl

theorem zero_sector (t : ℝ) (ht : C.Certified t) (a : S) [IsEmpty (D a)] :
    logicalMarginal (C.logical t : CMatrix (Logical A B) (Logical A B)) a=0 := by
  rw [ht.logicalReduction a]
  have hz : (C.logicalCoordinates t a : CMatrix (D a) (D a))=0 := Subsingleton.elim _ _
  rw [hz,Matrix.mul_zero,Matrix.zero_mul]

def edgeTangent (Δ : StratumTangent A B E F D G) (t : ℝ) (a : S) : CMatrix (E a) (E a) :=
  EntropyVariation.movingTangent (C.edgeEmbedding t a) (Δ.edgeEmbedding a)
    (C.edgeCoordinates t a : CMatrix (G a) (G a)) (Δ.edgeCoordinates a : CMatrix (G a) (G a))

def edgeSlope (Δ : StratumTangent A B E F D G) (t : ℝ) (a : S) : ℝ :=
  (Matrix.trace (C.edgeTangent Δ t a*(-supportedLog (edgeMatrix (C.ket t) a)))).re

def stateTerm (Δ : StratumTangent A B E F D G) (t : ℝ) : ℝ :=
  (Matrix.trace ((Δ.logical : CMatrix (Logical A B) (Logical A B))*matrixArea (C.ket t))).re

def areaTerm (Δ : StratumTangent A B E F D G) (t : ℝ) : ℝ :=
  (Matrix.trace ((C.logical t : CMatrix (Logical A B) (Logical A B))*centralDiagonal (C.edgeSlope Δ t))).re

def bulkSlope (Δ : StratumTangent A B E F D G) (t : ℝ) : ℝ :=
  matrixBulkSlope (C.logical t : CMatrix (Logical A B) (Logical A B))
    (Δ.logical : CMatrix (Logical A B) (Logical A B))

theorem marginal_hasDerivAt (Δ : StratumTangent A B E F D G) (t : ℝ)
    (hd : C.Differentiates Δ t) (a : S) :
    HasDerivAt (fun s => logicalMarginal (C.logical s : CMatrix (Logical A B) (Logical A B)) a)
      (logicalMarginal (Δ.logical : CMatrix (Logical A B) (Logical A B)) a) t := by
  have hm : HasDerivAt (fun s => marginalMap (A := A) (B := B) a (C.logical s))
      (marginalMap (A := A) (B := B) a Δ.logical) t :=
    (marginalMap (A := A) (B := B) a).hasFDerivAt.comp_hasDerivAt t hd.logical
  have hv := (EntropyVariation.selfAdjointCoe (ι := A a)).hasFDerivAt.comp_hasDerivAt t hm
  exact hv

theorem algebraEntropy_hasDerivAt (Δ : StratumTangent A B E F D G) (t : ℝ)
    (hd : C.Differentiates Δ t) (hp : C.Regular t) (hc : ∀ᶠ s in 𝓝 t, C.Certified s) :
    HasDerivAt (fun s => matrixAlgebraEntropy (C.logical s : CMatrix (Logical A B) (Logical A B)))
      (C.bulkSlope Δ t) t := by
  have hs : HasDerivAt
      (fun s => ∑ a, vonNeumannEntropy (logicalMarginal (C.logical s : CMatrix (Logical A B) (Logical A B)) a))
      (C.bulkSlope Δ t) t := by
    unfold bulkSlope matrixBulkSlope
    apply HasDerivAt.fun_sum
    intro a _
    apply EntropyVariation.support_stratum_entropy_hasDerivAt _ _ (C.marginal_hasDerivAt Δ t hd a)
      (fun s => C.logicalEmbedding s a) (Δ.logicalEmbedding a)
      (fun s => C.logicalCoordinates s a) (Δ.logicalCoordinates a)
      (hd.logicalEmbedding a) (hd.logicalCoordinates a) (hp.logical a)
    filter_upwards [hc] with s hs
    exact ⟨hs.logicalIsometry a,hs.logicalReduction a⟩
  apply hs.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun s => matrixAlgebraEntropy_eq_sum _
    (EntropyVariation.selfAdjoint_isHermitian (C.logical s)))

theorem edgeMatrix_hasDerivAt (Δ : StratumTangent A B E F D G) (t : ℝ)
    (hd : C.Differentiates Δ t) (hc : ∀ᶠ s in 𝓝 t, C.Certified s) (a : S) :
    HasDerivAt (fun s => edgeMatrix (C.ket s) a) (C.edgeTangent Δ t a) t := by
  have hx : HasDerivAt (fun s => (C.edgeCoordinates s a : CMatrix (G a) (G a)))
      (Δ.edgeCoordinates a : CMatrix (G a) (G a)) t :=
    (EntropyVariation.selfAdjointCoe (ι := G a)).hasFDerivAt.comp_hasDerivAt t (hd.edgeCoordinates a)
  apply (EntropyVariation.moving_encoding_hasDerivAt _ _ _ _ t (hd.edgeEmbedding a) hx).congr_of_eventuallyEq
  filter_upwards [hc] with s hs
  exact hs.edgeReduction a

theorem edgeEntropy_hasDerivAt (Δ : StratumTangent A B E F D G) (t : ℝ)
    (hd : C.Differentiates Δ t) (hp : C.Regular t) (hc : ∀ᶠ s in 𝓝 t, C.Certified s) (a : S) :
    HasDerivAt (fun s => vonNeumannEntropy (edgeMatrix (C.ket s) a)) (C.edgeSlope Δ t a) t := by
  apply EntropyVariation.support_stratum_normalized_entropy_hasDerivAt _ _
    (C.edgeMatrix_hasDerivAt Δ t hd hc a) (fun s => C.edgeEmbedding s a) (Δ.edgeEmbedding a)
    (fun s => C.edgeCoordinates s a) (Δ.edgeCoordinates a)
    (hd.edgeEmbedding a) (hd.edgeCoordinates a) (hp.edge a)
  · filter_upwards [hc] with s hs
    exact ⟨hs.edgeIsometry a,hs.edgeReduction a⟩
  · filter_upwards [hc] with s hs
    rw [edgeMatrix_trace,hs.edgeNormalized a]

/-- All three terms for a lawful local family, including zero-weight sectors
and proper moving internal supports. Every component entropy derivative is
derived from actual matrix tangents and certified matrix factorizations. -/
theorem firstLaw (Δ : StratumTangent A B E F D G) (t : ℝ)
    (hd : C.Differentiates Δ t) (hp : C.Regular t) (hc : ∀ᶠ s in 𝓝 t, C.Certified s) :
    HasDerivAt C.entropy (C.stateTerm Δ t+C.areaTerm Δ t+C.bulkSlope Δ t) t := by
  exact matrix_harlow_local_hasDerivAt C.ket (hc.mono fun _ hs => hs.edgeNormalized)
    C.logical Δ.logical hd.logical (C.edgeSlope Δ t) (C.bulkSlope Δ t)
    (C.edgeEntropy_hasDerivAt Δ t hd hp hc) (C.algebraEntropy_hasDerivAt Δ t hd hp hc)

/-- Any open parameter interval carries the full first law at every point.
Normalization and isometries are certified only on that open parameter set. -/
theorem firstLaw_on (U : Set ℝ) (hU : IsOpen U)
    (Δ : ℝ → StratumTangent A B E F D G)
    (hd : ∀ t ∈ U, C.Differentiates (Δ t) t)
    (hp : ∀ t ∈ U, C.Regular t) (hc : ∀ t ∈ U, C.Certified t) :
    ∀ t ∈ U, deriv C.entropy t=C.stateTerm (Δ t) t+C.areaTerm (Δ t) t+C.bulkSlope (Δ t) t := by
  intro t ht
  apply (C.firstLaw (Δ t) t (hd t ht) (hp t ht) _).deriv
  filter_upwards [hU.mem_nhds ht] with s hs
  exact hc s hs

end StratumFamily
end SixBirdsQGGR.OAQEC
