import SixBirdsQGGR.Entropy.OAQECAmbient

/-! Matrix-valued code/area readouts that can be evaluated outside a local
normalization interval. Their physical density and Harlow laws are proved where
the actual edge kets are normalized; no normalized global extension is assumed. -/
noncomputable section
open scoped BigOperators Matrix Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open Filter Topology
namespace SixBirdsQGGR.OAQEC
variable {S : Type*} [Fintype S] [DecidableEq S]
variable {A B E F : S → Type*}
  [∀ a, Fintype (A a)] [∀ a, Fintype (B a)] [∀ a, Fintype (E a)] [∀ a, Fintype (F a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]
  [∀ a, DecidableEq (E a)] [∀ a, DecidableEq (F a)]

def edgeMatrix (χ : ∀ a, E a × F a → ℂ) (a : S) : CMatrix (E a) (E a) :=
  partialTraceRight (Matrix.vecMulVec (χ a) (star (χ a)))

def matrixArea (χ : ∀ a, E a × F a → ℂ) : CMatrix (Logical A B) (Logical A B) :=
  Matrix.diagonal (fun q => (vonNeumannEntropy (edgeMatrix χ q.1) : ℂ))

def matrixAlgebraEntropy (N : CMatrix (Logical A B) (Logical A B)) : ℝ :=
  vonNeumannEntropy (Matrix.blockDiagonal' (logicalMarginal N))

def physicalMatrix (χ : ∀ a, E a × F a → ℂ)
    (N : CMatrix (Logical A B) (Logical A B)) : CMatrix (Left A E × Right B F) (Left A E × Right B F) :=
  encoding χ (A := A) (B := B)*N*(encoding χ (A := A) (B := B))ᴴ

def matrixPhysicalEntropy (χ : ∀ a, E a × F a → ℂ)
    (N : CMatrix (Logical A B) (Logical A B)) : ℝ :=
  vonNeumannEntropy (partialTraceRight (physicalMatrix χ N))

theorem edgeMatrix_eq (χ : ∀ a, E a × F a → ℂ)
    (hχ : ∀ a, ∑ x, χ a x*star (χ a x)=1) (a : S) :
    edgeMatrix χ a=(edgeDensity χ hχ a).matrix := rfl

theorem edgeMatrix_positive (χ : ∀ a, E a × F a → ℂ) (a : S) :
    (edgeMatrix χ a).PosSemidef :=
  partialTraceRight_positive _ (Matrix.posSemidef_vecMulVec_self_star (χ a))

theorem edgeMatrix_trace (χ : ∀ a, E a × F a → ℂ) (a : S) :
    Matrix.trace (edgeMatrix χ a)=∑ x, χ a x*star (χ a x) := by
  rw [edgeMatrix,trace_partialTraceRight,Matrix.trace_vecMulVec]
  rfl

theorem matrixArea_eq (χ : ∀ a, E a × F a → ℂ)
    (hχ : ∀ a, ∑ x, χ a x*star (χ a x)=1) :
    matrixArea χ (A := A) (B := B)=area χ hχ := rfl

theorem matrixAlgebraEntropy_eq (ρ : Density (Logical A B)) :
    matrixAlgebraEntropy ρ.matrix=algebraEntropy ρ := rfl

theorem matrixAlgebraEntropy_eq_sum (N : CMatrix (Logical A B) (Logical A B))
    (hN : N.IsHermitian) :
    matrixAlgebraEntropy N=∑ a, vonNeumannEntropy (logicalMarginal N a) :=
  vonNeumannEntropy_blockDiagonal _ (logicalMarginal_hermitian N hN)

/-- Actual state legality is derived at each legal parameter, without requiring
that the raw matrices or kets are normalized away from the parameter interval. -/
theorem physicalMatrix_density (χ : ∀ a, E a × F a → ℂ)
    (hχ : ∀ a, ∑ x, χ a x*star (χ a x)=1)
    (N : CMatrix (Logical A B) (Logical A B)) (hN : N.PosSemidef) (hn : Matrix.trace N=1) :
    ∃ ρ : Density (Left A E × Right B F), ρ.matrix=physicalMatrix χ N :=
  ⟨encode χ hχ ⟨N,hN,hn⟩,rfl⟩

/-- Harlow's actual matrix identity needs only Hermiticity of N. Density
normalization/positivity is separately established when interpreting N as a state. -/
theorem matrix_harlow (χ : ∀ a, E a × F a → ℂ)
    (hχ : ∀ a, ∑ x, χ a x*star (χ a x)=1)
    (N : CMatrix (Logical A B) (Logical A B)) (hN : N.IsHermitian) :
    matrixPhysicalEntropy χ N=(Matrix.trace (N*matrixArea χ)).re+matrixAlgebraEntropy N := by
  unfold matrixPhysicalEntropy physicalMatrix
  have hh (a : S) : (logicalMarginal N a ⊗ₖ (edgeDensity χ hχ a).matrix).IsHermitian := by
    change (logicalMarginal N a ⊗ₖ (edgeDensity χ hχ a).matrix)ᴴ=_
    rw [Matrix.conjTranspose_kronecker,logicalMarginal_hermitian N hN a,
      (edgeDensity χ hχ a).positive.isHermitian]
  rw [reduction χ hχ N,
    vonNeumannEntropy_blockDiagonal _ hh]
  simp_rw [entropy_tensor_density _ (logicalMarginal_hermitian N hN _)]
  rw [Finset.sum_add_distrib,matrixAlgebraEntropy_eq_sum N hN,matrixArea_eq χ hχ,
    area_expectation,add_comm]

def matrixBulkSlope (N H : CMatrix (Logical A B) (Logical A B)) : ℝ :=
  ∑ a, ((Matrix.trace (logicalMarginal H a*(-supportedLog (logicalMarginal N a)))).re-
    (Matrix.trace (logicalMarginal H a)).re)

theorem matrixArea_hasDerivAt (χ : ℝ → ∀ a, E a × F a → ℂ) (d : S → ℝ) (t : ℝ)
    (hd : ∀ a, HasDerivAt (fun s => vonNeumannEntropy (edgeMatrix (χ s) a)) (d a) t) :
    HasDerivAt (fun s => matrixArea (χ s) (A := A) (B := B)) (centralDiagonal d) t :=
  (centralDiagonal (A := A) (B := B)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr hd)

/-- Composition over actual entropy component derivatives. The support-stratum
constructor supplies those derivatives from actual matrix curves. Normalization
of the original edge kets is needed only near the point of differentiation. -/
theorem matrix_harlow_local_hasDerivAt (χ : ℝ → ∀ a, E a × F a → ℂ)
    (hχ : ∀ᶠ s in 𝓝 t, ∀ a, ∑ x, χ s a x*star (χ s a x)=1)
    (N : ℝ → EntropyVariation.SelfAdjointMatrix (Logical A B))
    (H : EntropyVariation.SelfAdjointMatrix (Logical A B)) (hN : HasDerivAt N H t)
    (d : S → ℝ) (b : ℝ)
    (hd : ∀ a, HasDerivAt (fun s => vonNeumannEntropy (edgeMatrix (χ s) a)) (d a) t)
    (hb : HasDerivAt (fun s => matrixAlgebraEntropy (N s : CMatrix (Logical A B) (Logical A B))) b t) :
    HasDerivAt (fun s => matrixPhysicalEntropy (χ s) (N s : CMatrix (Logical A B) (Logical A B)))
      ((Matrix.trace ((H : CMatrix (Logical A B) (Logical A B))*matrixArea (χ t))).re+
        (Matrix.trace ((N t : CMatrix (Logical A B) (Logical A B))*centralDiagonal d)).re+b) t := by
  have hmat : HasDerivAt (fun s => (N s : CMatrix (Logical A B) (Logical A B)))
      (H : CMatrix (Logical A B) (Logical A B)) t := by
    simpa only [Function.comp_def] using
      (EntropyVariation.selfAdjointCoe (ι := Logical A B)).hasFDerivAt.comp_hasDerivAt t hN
  have hp := MatrixCalculus.hasDerivAt_mul (fun s => (N s : CMatrix (Logical A B) (Logical A B)))
    (fun s => matrixArea (χ s)) (H : CMatrix (Logical A B) (Logical A B))
    (centralDiagonal d) t hmat (matrixArea_hasDerivAt χ d t hd)
  have ht := EntropyVariation.matrixRealTrace.hasFDerivAt.comp_hasDerivAt t hp
  change HasDerivAt (fun s => (Matrix.trace ((N s : CMatrix (Logical A B) (Logical A B))*matrixArea (χ s))).re)
    (Matrix.trace ((H : CMatrix (Logical A B) (Logical A B))*matrixArea (χ t)+
      (N t : CMatrix (Logical A B) (Logical A B))*centralDiagonal d)).re t at ht
  rw [Matrix.trace_add,Complex.add_re] at ht
  apply (ht.add hb).congr_of_eventuallyEq
  filter_upwards [hχ] with s hs
  exact matrix_harlow (χ s) hs (N s : CMatrix (Logical A B) (Logical A B))
    (EntropyVariation.selfAdjoint_isHermitian (N s))

end SixBirdsQGGR.OAQEC
