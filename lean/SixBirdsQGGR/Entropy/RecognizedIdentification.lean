import SixBirdsQGGR.Entropy.RecognizedFamily

/-! Return the sector-coordinate first law through a declared fixed logical
unitary identification. No represented-algebra classification is assumed. -/
noncomputable section
open scoped BigOperators Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open Filter Topology
namespace SixBirdsQGGR
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem fixed_conjugation_hasDerivAt (U : CMatrix I J) (N : ℝ → CMatrix J J)
    (H : CMatrix J J) (t : ℝ) (hN : HasDerivAt N H t) :
    HasDerivAt (fun s => U*N s*Uᴴ) (U*H*Uᴴ) t := by
  have h1 := MatrixCalculus.hasDerivAt_mul (fun _ : ℝ => U) N 0 H t (hasDerivAt_const t U) hN
  simp only [Matrix.zero_mul,zero_add] at h1
  have h2 := MatrixCalculus.hasDerivAt_mul (fun s => U*N s) (fun _ : ℝ => Uᴴ) (U*H) 0 t h1 (hasDerivAt_const t Uᴴ)
  simpa only [Matrix.mul_zero,add_zero] using h2

theorem trace_identification_pairing (U : CMatrix I J) (N : CMatrix I I) (L : CMatrix J J) :
    Matrix.trace ((Uᴴ*N*U)*L)=Matrix.trace (N*(U*L*Uᴴ)) := by
  calc
    _ = Matrix.trace (Uᴴ*(N*(U*L))) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((N*(U*L))*Uᴴ) := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

namespace AbstractRecovery.RecognizedFamily
variable {S P Q : Type*} [Fintype S] [DecidableEq S]
  [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
variable {A B D G : S → Type*}
  [∀ a, Fintype (A a)] [∀ a, Fintype (B a)] [∀ a, Fintype (D a)] [∀ a, Fintype (G a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)] [∀ a, DecidableEq (D a)] [∀ a, DecidableEq (G a)]
  [∀ a, Nonempty (A a)] [∀ a, Nonempty (B a)]
variable (C : RecognizedFamily A B D G P Q)

/-- Literal original logical carrier, with a fixed declared unitary from the
sector coordinates. The premises identify actual matrices, never entropies. -/
theorem identified_firstLaw (U : CMatrix I (OAQEC.Logical A B)) (hU : IsEncoding U) (hU' : IsEncoding Uᴴ)
    (W : ℝ → CMatrix (P × Q) I) (N : ℝ → CMatrix I I) (H : CMatrix I I)
    (Δ : RecognizedTangent A B D G P Q) (t : ℝ)
    (hd : C.Differentiates Δ t) (hp : C.Regular t) (hc : ∀ᶠ s in 𝓝 t, C.Certified s)
    (hN : HasDerivAt N H t)
    (he : ∀ᶠ s in 𝓝 t, C.encoding s=W s*U ∧
      (C.logical s : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B))=Uᴴ*N s*U) :
    HasDerivAt (fun s => vonNeumannEntropy (partialTraceRight (W s*N s*(W s)ᴴ)))
      ((Matrix.trace (H*(U*gramArea (C.encoding t)*Uᴴ))).re+
        (Matrix.trace (N t*(U*OAQEC.centralDiagonal (A := A) (B := B) (C.edgeSlope Δ t)*Uᴴ))).re+C.bulkSlope Δ t) t := by
  have hi : U*Uᴴ=1 := by simpa only [IsEncoding,Matrix.conjTranspose_conjTranspose] using hU'
  have hmat : HasDerivAt (fun s => (C.logical s : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B)))
      (Δ.logical : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B)) t :=
    (EntropyVariation.selfAdjointCoe (ι := OAQEC.Logical A B)).hasFDerivAt.comp_hasDerivAt t hd.logical
  have heN := he.mono (fun _ hs => hs.2)
  have hOrig : HasDerivAt (fun s => Uᴴ*N s*U) (Uᴴ*H*U) t := by
    simpa only [Matrix.conjTranspose_conjTranspose] using fixed_conjugation_hasDerivAt Uᴴ N H t hN
  have hD := hmat.unique (hOrig.congr_of_eventuallyEq heN)
  have hs := C.firstLaw Δ t hd hp hc
  have ht := he.self_of_nhds
  change HasDerivAt C.entropy
    ((Matrix.trace ((Δ.logical : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B))*gramArea (C.encoding t))).re+
      (Matrix.trace ((C.logical t : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B))*
        OAQEC.centralDiagonal (A := A) (B := B) (C.edgeSlope Δ t))).re+C.bulkSlope Δ t) t at hs
  rw [hD,ht.2,trace_identification_pairing,trace_identification_pairing] at hs
  apply hs.congr_of_eventuallyEq
  filter_upwards [he] with s hs
  change vonNeumannEntropy (partialTraceRight (W s*N s*(W s)ᴴ))=originalEntropy (C.encoding s)
    (C.logical s : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B))
  unfold originalEntropy
  rw [hs.1,hs.2,Matrix.conjTranspose_mul]
  congr 2
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc U Uᴴ,hi,Matrix.one_mul]

theorem identified_firstLaw_on (U : CMatrix I (OAQEC.Logical A B))
    (hU : IsEncoding U) (hU' : IsEncoding Uᴴ)
    (W : ℝ → CMatrix (P × Q) I) (N : ℝ → CMatrix I I) (H : ℝ → CMatrix I I)
    (O : Set ℝ) (hO : IsOpen O) (Δ : ℝ → RecognizedTangent A B D G P Q)
    (hd : ∀ t ∈ O, C.Differentiates (Δ t) t) (hp : ∀ t ∈ O, C.Regular t)
    (hc : ∀ t ∈ O, C.Certified t) (hN : ∀ t ∈ O, HasDerivAt N (H t) t)
    (he : ∀ t ∈ O, C.encoding t=W t*U ∧
      (C.logical t : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B))=Uᴴ*N t*U) :
    ∀ t ∈ O,
    deriv (fun s => vonNeumannEntropy (partialTraceRight (W s*N s*(W s)ᴴ))) t=
      (Matrix.trace (H t*(U*gramArea (C.encoding t)*Uᴴ))).re+
        (Matrix.trace (N t*(U*OAQEC.centralDiagonal (A := A) (B := B) (C.edgeSlope (Δ t) t)*Uᴴ))).re+
          C.bulkSlope (Δ t) t := by
  intro t ht
  have germ (p : ℝ → Prop) (h : ∀ s ∈ O, p s) : ∀ᶠ s in 𝓝 t, p s := by
    filter_upwards [hO.mem_nhds ht] with s hs
    exact h s hs
  exact (C.identified_firstLaw U hU hU' W N (H t) (Δ t) t (hd t ht) (hp t ht)
    (germ _ hc) (hN t ht) (germ _ he)).deriv

end AbstractRecovery.RecognizedFamily
end SixBirdsQGGR
