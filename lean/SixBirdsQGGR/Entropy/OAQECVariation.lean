import SixBirdsQGGR.Entropy.OAQEC
import SixBirdsQGGR.Entropy.MatrixCalculus
import SixBirdsQGGR.Cuts.Response

noncomputable section
open scoped BigOperators Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open Filter Topology
namespace SixBirdsQGGR.OAQEC
variable {S : Type*} [Fintype S] [DecidableEq S]
variable {A B E F : S → Type*}
  [∀ a, Fintype (A a)] [∀ a, Fintype (B a)] [∀ a, Fintype (E a)] [∀ a, Fintype (F a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]
  [∀ a, DecidableEq (E a)] [∀ a, DecidableEq (F a)]

theorem logicalMarginal_hermitian (N : CMatrix (Logical A B) (Logical A B))
    (hN : N.IsHermitian) (a : S) : (logicalMarginal N a).IsHermitian := by
  ext i k
  simp only [Matrix.conjTranspose_apply,logicalMarginal_apply,star_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact congrFun (congrFun hN ⟨a,(i,j)⟩) ⟨a,(k,j)⟩

def marginalMap (a : S) :
    EntropyVariation.SelfAdjointMatrix (Logical A B) →L[ℝ] EntropyVariation.SelfAdjointMatrix (A a) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun (N : EntropyVariation.SelfAdjointMatrix (Logical A B)) =>
      ⟨logicalMarginal (N : CMatrix (Logical A B) (Logical A B)) a,
        logicalMarginal_hermitian (N : CMatrix (Logical A B) (Logical A B))
          (EntropyVariation.selfAdjoint_isHermitian N) a⟩
    map_add' := by
      intro N M
      apply Subtype.ext
      ext i k
      simp [logicalMarginal_apply,Finset.sum_add_distrib]
    map_smul' := by
      intro r N
      apply Subtype.ext
      ext i k
      simp [logicalMarginal_apply,Finset.smul_sum] }

def bulkSlope (ρ : Density (Logical A B)) (H : EntropyVariation.SelfAdjointMatrix (Logical A B)) : ℝ :=
  ∑ a, (-(Matrix.trace ((marginalMap a H : CMatrix (A a) (A a))*
    supportedLog (logicalMarginal ρ.matrix a))).re-
      (Matrix.trace (marginalMap a H : CMatrix (A a) (A a))).re)

theorem algebraEntropy_hasDerivAt (ρ : ℝ → Density (Logical A B))
    (H : EntropyVariation.SelfAdjointMatrix (Logical A B)) (t : ℝ)
    (hρ : HasDerivAt (fun s => ModularCut.densitySelfAdjoint (ρ s)) H t)
    (hpos : ∀ a, (logicalMarginal (ρ t).matrix a).PosDef) :
    HasDerivAt (fun s => algebraEntropy (ρ s)) (bulkSlope (ρ t) H) t := by
  have hd : HasDerivAt (fun s => ∑ a, vonNeumannEntropy (logicalMarginal (ρ s).matrix a))
      (bulkSlope (ρ t) H) t := by
    unfold bulkSlope
    apply HasDerivAt.fun_sum
    intro a _
    exact EntropyVariation.entropy_hasDerivAt
      (fun s => marginalMap a (ModularCut.densitySelfAdjoint (ρ s))) (marginalMap a H) t
      ((marginalMap a).hasFDerivAt.comp_hasDerivAt t hρ) (hpos a)
  simpa only [algebraEntropy_eq_sum] using hd

def centralDiagonal : (S → ℝ) →L[ℝ] CMatrix (Logical A B) (Logical A B) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun c => Matrix.diagonal (fun q => (c q.1 : ℂ))
    map_add' := by
      intro c d
      ext i j
      by_cases h : i=j <;> simp [Matrix.diagonal_apply,h]
    map_smul' := by
      intro r c
      ext i j
      by_cases h : i=j <;> simp [Matrix.diagonal_apply,h] }

theorem area_hasDerivAt (χ : ℝ → ∀ a, E a × F a → ℂ)
    (hχ : ∀ s a, ∑ x, χ s a x*star (χ s a x)=1) (d : S → ℝ) (t : ℝ)
    (hd : ∀ a, HasDerivAt (fun s => vonNeumannEntropy (edgeDensity (χ s) (hχ s) a).matrix) (d a) t) :
    HasDerivAt (fun s => area (χ s) (hχ s) (A := A) (B := B)) (centralDiagonal d) t := by
  exact (centralDiagonal (A := A) (B := B)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr hd)

theorem edgeEntropy_hasDerivAt (χ : ℝ → ∀ a, E a × F a → ℂ)
    (hχ : ∀ s a, ∑ x, χ s a x*star (χ s a x)=1) (a : S)
    (H : EntropyVariation.SelfAdjointMatrix (E a)) (t : ℝ)
    (hτ : HasDerivAt (fun s => ModularCut.densitySelfAdjoint (edgeDensity (χ s) (hχ s) a)) H t)
    (hpos : (edgeDensity (χ t) (hχ t) a).matrix.PosDef) :
    HasDerivAt (fun s => vonNeumannEntropy (edgeDensity (χ s) (hχ s) a).matrix)
      (Matrix.trace ((H : CMatrix (E a) (E a))*(-supportedLog (edgeDensity (χ t) (hχ t) a).matrix))).re t :=
  EntropyVariation.normalized_entropy_hasDerivAt _ H t hτ hpos
    (Filter.Eventually.of_forall fun s => (edgeDensity (χ s) (hχ s) a).trace_one)

/-- Differentiate the proved actual Harlow identity, with a fixed logical
algebra. Both area product-rule terms and the full bulk entropy term remain.
The edge entropy derivatives are actual derivatives, with support-aware
constructors supplied by the separate moving-isometry calculus. -/
theorem harlow_hasDerivAt (χ : ℝ → ∀ a, E a × F a → ℂ)
    (hχ : ∀ s a, ∑ x, χ s a x*star (χ s a x)=1)
    (ρ : ℝ → Density (Logical A B)) (H : EntropyVariation.SelfAdjointMatrix (Logical A B))
    (d : S → ℝ) (t : ℝ)
    (hρ : HasDerivAt (fun s => ModularCut.densitySelfAdjoint (ρ s)) H t)
    (hpos : ∀ a, (logicalMarginal (ρ t).matrix a).PosDef)
    (hd : ∀ a, HasDerivAt (fun s => vonNeumannEntropy (edgeDensity (χ s) (hχ s) a).matrix) (d a) t) :
    HasDerivAt (fun s => vonNeumannEntropy (encode (χ s) (hχ s) (ρ s)).marginalRight.matrix)
      ((Matrix.trace ((H : CMatrix (Logical A B) (Logical A B))*area (χ t) (hχ t))).re+
        (Matrix.trace ((ρ t).matrix*centralDiagonal d)).re+bulkSlope (ρ t) H) t := by
  have hmat : HasDerivAt (fun s => (ρ s).matrix) (H : CMatrix (Logical A B) (Logical A B)) t :=
    by simpa [Function.comp_def,EntropyVariation.selfAdjointCoe,ModularCut.densitySelfAdjoint] using
      (EntropyVariation.selfAdjointCoe (ι := Logical A B)).hasFDerivAt.comp_hasDerivAt t hρ
  have hp := MatrixCalculus.hasDerivAt_mul (fun s => (ρ s).matrix)
    (fun s => area (χ s) (hχ s)) (H : CMatrix (Logical A B) (Logical A B))
    (centralDiagonal d) t hmat (area_hasDerivAt χ hχ d t hd)
  have ht := EntropyVariation.matrixRealTrace.hasFDerivAt.comp_hasDerivAt t hp
  change HasDerivAt (fun s => (Matrix.trace ((ρ s).matrix*area (χ s) (hχ s))).re)
    (Matrix.trace ((H : CMatrix (Logical A B) (Logical A B))*area (χ t) (hχ t)+
      (ρ t).matrix*centralDiagonal d)).re t at ht
  rw [Matrix.trace_add,Complex.add_re] at ht
  have hs := ht.add (algebraEntropy_hasDerivAt ρ H t hρ hpos)
  simpa only [harlow,Pi.add_apply] using hs

/-- An actual three-term first law with all edge derivatives constructed by
matrix entropy calculus. This core requires positive logical sector blocks and
positive actual left-edge densities on their declared carriers. -/
theorem harlow_firstLaw (χ : ℝ → ∀ a, E a × F a → ℂ)
    (hχ : ∀ s a, ∑ x, χ s a x*star (χ s a x)=1)
    (ρ : ℝ → Density (Logical A B)) (H : EntropyVariation.SelfAdjointMatrix (Logical A B))
    (edgeH : ∀ a, EntropyVariation.SelfAdjointMatrix (E a)) (t : ℝ)
    (hρ : HasDerivAt (fun s => ModularCut.densitySelfAdjoint (ρ s)) H t)
    (hpos : ∀ a, (logicalMarginal (ρ t).matrix a).PosDef)
    (hτ : ∀ a, HasDerivAt (fun s => ModularCut.densitySelfAdjoint (edgeDensity (χ s) (hχ s) a))
      (edgeH a) t) (hτpos : ∀ a, (edgeDensity (χ t) (hχ t) a).matrix.PosDef) :
    let d : S → ℝ := fun a =>
      (Matrix.trace ((edgeH a : CMatrix (E a) (E a))*
        (-supportedLog (edgeDensity (χ t) (hχ t) a).matrix))).re
    HasDerivAt (fun s => vonNeumannEntropy (encode (χ s) (hχ s) (ρ s)).marginalRight.matrix)
      ((Matrix.trace ((H : CMatrix (Logical A B) (Logical A B))*area (χ t) (hχ t))).re+
        (Matrix.trace ((ρ t).matrix*centralDiagonal d)).re+bulkSlope (ρ t) H) t := by
  apply harlow_hasDerivAt χ hχ ρ H _ t hρ hpos
  intro a
  exact edgeEntropy_hasDerivAt χ hχ a (edgeH a) t (hτ a) (hτpos a)

end SixBirdsQGGR.OAQEC
