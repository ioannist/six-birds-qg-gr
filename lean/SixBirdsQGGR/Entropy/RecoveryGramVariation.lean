import SixBirdsQGGR.Entropy.RecoveryGramEntropy
import SixBirdsQGGR.Entropy.SupportStratum

/-! Differentiate the actual encoder's fixed-carrier sector Gram and its
basis-independent edge entropy. Supports are certified matrix factorizations. -/
noncomputable section
open scoped BigOperators Matrix Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open Filter Topology
namespace SixBirdsQGGR.AbstractRecovery
variable {S P Q : Type*} [Fintype S] [Fintype P] [Fintype Q]
  [DecidableEq S] [DecidableEq P] [DecidableEq Q]
variable {A B : S → Type*} [∀ a, Fintype (A a)] [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]
  [∀ a, Nonempty (A a)] [∀ a, Nonempty (B a)]

def sectorMapCLM (a : S) : CMatrix (P × Q) (OAQEC.Logical A B) →L[ℝ] CMatrix P (B a × Q) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun W => sectorMap W a
    map_add' := by intro W Z; rfl
    map_smul' := by intro r W; rfl }

def gramTangent (W Z : CMatrix (P × Q) (OAQEC.Logical A B)) (a : S) : CMatrix (B a × Q) (B a × Q) :=
  (sectorMap Z a)ᴴ*sectorMap W a+(sectorMap W a)ᴴ*sectorMap Z a

theorem sectorGram_hasDerivAt (W : ℝ → CMatrix (P × Q) (OAQEC.Logical A B))
    (Z : CMatrix (P × Q) (OAQEC.Logical A B)) (t : ℝ) (hW : HasDerivAt W Z t) (a : S) :
    HasDerivAt (fun s => sectorGram (W s) a) (gramTangent (W t) Z a) t := by
  have hm : HasDerivAt (fun s => sectorMap (W s) a) (sectorMap Z a) t :=
    (sectorMapCLM (P := P) (Q := Q) (A := A) (B := B) a).hasFDerivAt.comp_hasDerivAt t hW
  exact MatrixCalculus.hasDerivAt_mul _ _ _ _ t (MatrixCalculus.hasDerivAt_adjoint _ _ t hm) hm

theorem gramTangent_trace_zero (W : ℝ → CMatrix (P × Q) (OAQEC.Logical A B))
    (Z : CMatrix (P × Q) (OAQEC.Logical A B)) (t : ℝ) (hW : HasDerivAt W Z t)
    (hIso : ∀ᶠ s in 𝓝 t, IsEncoding (W s)) (a : S) :
    (Matrix.trace (gramTangent (W t) Z a)).re=0 := by
  have hd := EntropyVariation.matrixRealTrace.hasFDerivAt.comp_hasDerivAt t (sectorGram_hasDerivAt W Z t hW a)
  have hc : HasDerivAt (fun s => (Matrix.trace (sectorGram (W s) a)).re) 0 t := by
    apply (hasDerivAt_const t (Fintype.card (B a) : ℝ)).congr_of_eventuallyEq
    filter_upwards [hIso] with s hs
    simp [sectorGram_trace (W s) hs a]
  exact hd.unique hc

def gramEdgeSlope (W Z : CMatrix (P × Q) (OAQEC.Logical A B)) (a : S) : ℝ :=
  (Matrix.trace (gramTangent W Z a*(-supportedLog (sectorGram W a)))).re/(Fintype.card (B a) : ℝ)

/-- Both Gram tangent terms come from the actual W derivative. The fixed
support frame may move and need not be a chosen spectral eigenbasis. -/
theorem gramEdgeEntropy_hasDerivAt {D : Type*} [Fintype D] [DecidableEq D]
    (W : ℝ → CMatrix (P × Q) (OAQEC.Logical A B))
    (Z : CMatrix (P × Q) (OAQEC.Logical A B)) (t : ℝ) (hW : HasDerivAt W Z t)
    (hIso : ∀ᶠ s in 𝓝 t, IsEncoding (W s)) (a : S)
    (J : ℝ → CMatrix (B a × Q) D) (dJ : CMatrix (B a × Q) D)
    (x : ℝ → EntropyVariation.SelfAdjointMatrix D) (H : EntropyVariation.SelfAdjointMatrix D)
    (hJ : HasDerivAt J dJ t) (hx : HasDerivAt x H t)
    (hp : (x t : CMatrix D D).PosDef)
    (hs : ∀ᶠ s in 𝓝 t, IsEncoding (J s) ∧ sectorGram (W s) a=J s*(x s : CMatrix D D)*(J s)ᴴ) :
    HasDerivAt (fun s => gramEdgeEntropy (W s) a) (gramEdgeSlope (W t) Z a) t := by
  have hd := EntropyVariation.support_stratum_entropy_hasDerivAt _ _
    (sectorGram_hasDerivAt W Z t hW a) J dJ x H hJ hx hp hs
  rw [gramTangent_trace_zero W Z t hW hIso a,sub_zero] at hd
  exact (hd.div_const (Fintype.card (B a) : ℝ)).add_const (Real.log (Fintype.card (B a)))

theorem gramArea_hasDerivAt (W : ℝ → CMatrix (P × Q) (OAQEC.Logical A B))
    (d : S → ℝ) (t : ℝ)
    (hd : ∀ a, HasDerivAt (fun s => gramEdgeEntropy (W s) a) (d a) t) :
    HasDerivAt (fun s => gramArea (W s)) (OAQEC.centralDiagonal d) t :=
  OAQEC.centralDiagonal.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr hd)

end SixBirdsQGGR.AbstractRecovery
