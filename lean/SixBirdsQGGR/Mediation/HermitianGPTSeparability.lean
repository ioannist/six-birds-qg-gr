import SixBirdsQGGR.Mediation.FiniteGPTOperationalDictionary
import SixBirdsQGGR.Mediation.Classification
import Mathlib.Algebra.Star.Module
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order

/-! P2954 UNEXECUTED SOURCE. Quantum matter as a real GPT, with its ORIGINAL
complex Hermitian matrices, ordinary trace, native Density preparations and
Kronecker composition. Framework separability is proved equivalent to the
independent native finite mixed-density predicate, not defined by PPT.
No classicality or CQ preservation of a Hilbert mediator is asserted.
-/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsQGGR.Mediation.HermitianGPTSeparability
open FiniteGPTOperationalDictionary

/-- The entire real vector space of complex Hermitian matrices. -/
abbrev Hermitian (ι : Type*) := ↥(selfAdjoint.submodule ℝ (CMatrix ι ι))

/-- Actual matrix coordinates; a real-linear inclusion, not a representation
whose correctness or positivity is an input field. -/
def matrix {ι : Type*} : Hermitian ι →ₗ[ℝ] CMatrix ι ι :=
  (selfAdjoint.submodule ℝ (CMatrix ι ι)).subtype

theorem matrix_hermitian {ι : Type*} (h : Hermitian ι) : (matrix h).IsHermitian :=
  (show IsSelfAdjoint (matrix h) from h.property).isHermitian

section PhysicalStates
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exactly ordinary-trace-one PSD complex matrices. Singular states remain. -/
def states (ι : Type*) [Fintype ι] [DecidableEq ι] : Set (Hermitian ι) :=
  {h | (matrix h).PosSemidef ∧ Matrix.trace (matrix h)=1}

def unit (ι : Type*) [Fintype ι] [DecidableEq ι] : Hermitian ι →ₗ[ℝ] ℝ where
  toFun h := (Matrix.trace (matrix h)).re
  map_add' h k := by
    simp only [map_add,Matrix.trace_add,Complex.add_re]
  map_smul' r h := by
    change (Matrix.trace (r • matrix h)).re = r • (Matrix.trace (matrix h)).re
    rw [Matrix.trace_smul,Complex.smul_re]

theorem trace_real (h : Hermitian ι) : Matrix.trace (matrix h)=(unit ι h : ℂ) := by
  change (∑ i, matrix h i i)=(((∑ i, matrix h i i).re : ℝ) : ℂ)
  rw [Complex.re_sum,Complex.ofReal_sum]
  exact Finset.sum_congr rfl (fun i _ => ((matrix_hermitian h).coe_re_apply_self i).symm)

theorem trace_im_zero (h : Hermitian ι) : (Matrix.trace (matrix h)).im=0 := by
  simpa only [Complex.ofReal_im] using congrArg Complex.im (trace_real h)

theorem states_convex : Convex ℝ (states ι) := by
  intro h hh k hk r s hr hs hrs
  change (r • matrix h+s • matrix k).PosSemidef ∧
    Matrix.trace (r • matrix h+s • matrix k)=1
  refine ⟨(hh.1.smul hr).add (hk.1.smul hs),?_⟩
  rw [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,hh.2,hk.2]
  calc
    r • (1 : ℂ)+s • (1 : ℂ)=((r+s : ℝ) : ℂ) := by
      simp only [Complex.real_smul,mul_one,Complex.ofReal_add]
    _ = 1 := by rw [hrs]; rfl

/-- No assumed faithfulness or separability property: these fields are only
the actual normalized quantum preparations and their actual total effect. -/
def system (ι : Type*) [Fintype ι] [DecidableEq ι] : NormalizedSystem (Hermitian ι) where
  states := states ι
  convex := states_convex
  unit := unit ι
  unit_states := by
    intro h hh
    change (Matrix.trace (matrix h)).re=1
    rw [hh.2]
    rfl

def ofPSD (R : CMatrix ι ι) (hR : R.PosSemidef) : Hermitian ι :=
  ⟨R,hR.isHermitian.isSelfAdjoint⟩

def ofDensity (ρ : Density ι) : Hermitian ι := ofPSD ρ.matrix ρ.positive

theorem ofDensity_matrix (ρ : Density ι) : matrix (ofDensity ρ)=ρ.matrix := rfl

theorem ofDensity_state (ρ : Density ι) : ofDensity ρ ∈ states ι :=
  ⟨ρ.positive,ρ.trace_one⟩

def toDensity (h : Hermitian ι) (hh : h ∈ states ι) : Density ι :=
  ⟨matrix h,hh.1,hh.2⟩

/-- Both directions use exactly the native density carrier, with no change of
normalization, matrix entries or preparation family. -/
def densityEquiv : Density ι ≃ {h : Hermitian ι // h ∈ states ι} where
  toFun ρ := ⟨ofDensity ρ,ofDensity_state ρ⟩
  invFun h := toDensity h.val h.property
  left_inv ρ := by cases ρ; rfl
  right_inv h := by apply Subtype.ext; apply Subtype.ext; rfl

theorem state_iff_native_density (h : Hermitian ι) :
    h ∈ states ι ↔ ∃ ρ : Density ι, ρ.matrix=matrix h := by
  constructor
  · intro hh
    exact ⟨toDensity h hh,rfl⟩
  · rintro ⟨ρ,hρ⟩
    exact ⟨hρ ▸ ρ.positive,hρ ▸ ρ.trace_one⟩

theorem ofDensity_unit (ρ : Density ι) : unit ι (ofDensity ρ)=1 := by
  change (Matrix.trace ρ.matrix).re=1
  rw [ρ.trace_one]
  rfl

/-- The generated physical positive cone is EXACTLY the native PSD cone.
The zero-trace branch is handled before any inverse is formed. -/
theorem cone_iff_positive (h : Hermitian ι) : h ∈ (system ι).cone ↔ (matrix h).PosSemidef := by
  constructor
  · intro hh
    change h ∈ PointedCone.span ℝ (states ι) at hh
    refine Submodule.span_induction (p := fun h _ => (matrix h).PosSemidef)
      ?_ ?_ ?_ ?_ hh
    · intro h hh
      exact hh.1
    · exact Matrix.PosSemidef.zero
    · intro h k _hh _hk ih ik
      simpa only [map_add] using ih.add ik
    · intro r h _hh ih
      change (r.val • matrix h).PosSemidef
      exact ih.smul r.property
  · intro hh
    have hn : 0 ≤ unit ι h := (Complex.nonneg_iff.mp hh.trace_nonneg).1
    by_cases hz : unit ι h=0
    · have ht : Matrix.trace (matrix h)=0 := by
        rw [trace_real,hz,Complex.ofReal_zero]
      have hm : matrix h=0 := hh.trace_eq_zero_iff.mp ht
      have hzero : h=0 := Subtype.ext hm
      rw [hzero]
      exact (system ι).cone.zero_mem
    · have hp : 0 < unit ι h := lt_of_le_of_ne hn (Ne.symm hz)
      have hs : (unit ι h)⁻¹ • h ∈ states ι := by
        refine ⟨hh.smul (inv_nonneg.mpr hp.le),?_⟩
        change Matrix.trace ((unit ι h)⁻¹ • matrix h)=1
        rw [Matrix.trace_smul,trace_real]
        simp only [Complex.real_smul,← Complex.ofReal_mul,inv_mul_cancel₀ hp.ne',
          Complex.ofReal_one]
      have hc : unit ι h • ((unit ι h)⁻¹ • h) ∈ (system ι).cone :=
        PointedCone.smul_mem _ hp.le (PointedCone.subset_span hs)
      simpa only [smul_smul,mul_inv_cancel₀ hp.ne',one_smul] using hc

/-- Ordinary native Born trace, for any supplied complex matrix effect. -/
def pairing (E : CMatrix ι ι) : Hermitian ι →ₗ[ℝ] ℝ where
  toFun h := (Matrix.trace (E * matrix h)).re
  map_add' h k := by
    simp only [map_add,Matrix.mul_add,Matrix.trace_add,Complex.add_re]
  map_smul' r h := by
    change (Matrix.trace (E * (r • matrix h))).re =
      r • (Matrix.trace (E * matrix h)).re
    rw [Matrix.mul_smul,Matrix.trace_smul,Complex.smul_re]

theorem pairing_ofDensity (E : CMatrix ι ι) (ρ : Density ι) :
    pairing E (ofDensity ρ)=Classification.born ρ E := rfl

theorem pairing_identity (h : Hermitian ι) : pairing (1 : CMatrix ι ι) h=unit ι h := by
  change (Matrix.trace (1 * matrix h)).re=(Matrix.trace (matrix h)).re
  rw [Matrix.one_mul]

theorem pairing_positive (E : CMatrix ι ι) (hE : E.PosSemidef)
    (h : Hermitian ι) (hh : h ∈ states ι) : 0 ≤ pairing E h :=
  Classification.born_nonnegative (toDensity h hh) E hE

theorem pairing_total {O : Type*} [Fintype O] (E : O → CMatrix ι ι)
    (hE : Classification.LegalPOVM E) (h : Hermitian ι) (hh : h ∈ states ι) :
    (∑ o, pairing (E o) h)=1 :=
  Classification.born_total (toDensity h hh) E hE
end PhysicalStates

section Composition
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Actual complex matrix Kronecker product, bundled REAL-bilinearly on the
Hermitian vector spaces. No PPT or entanglement condition is a field. -/
def product (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] :
    Hermitian ι →ₗ[ℝ] Hermitian κ →ₗ[ℝ] Hermitian (ι × κ) where
  toFun h := {
    toFun := fun k => ⟨matrix h ⊗ₖ matrix k,by
      have hp : (matrix h ⊗ₖ matrix k).IsHermitian := by
        change (matrix h ⊗ₖ matrix k)ᴴ=matrix h ⊗ₖ matrix k
        rw [Matrix.conjTranspose_kronecker,(matrix_hermitian h).eq,(matrix_hermitian k).eq]
      exact hp.isSelfAdjoint⟩
    map_add' := by
      intro k l
      apply Subtype.ext
      exact Matrix.kronecker_add (matrix h) (matrix k) (matrix l)
    map_smul' := by
      intro r k
      apply Subtype.ext
      exact Matrix.kronecker_smul r (matrix h) (matrix k) }
  map_add' := by
    intro h k
    apply LinearMap.ext
    intro l
    apply Subtype.ext
    exact Matrix.add_kronecker (matrix h) (matrix k) (matrix l)
  map_smul' := by
    intro r h
    apply LinearMap.ext
    intro k
    apply Subtype.ext
    exact Matrix.smul_kronecker r (matrix h) (matrix k)

theorem product_matrix (h : Hermitian ι) (k : Hermitian κ) :
    matrix (product ι κ h k)=matrix h ⊗ₖ matrix k := rfl

theorem product_valid (h : Hermitian ι) (hh : h ∈ states ι)
    (k : Hermitian κ) (hk : k ∈ states κ) : product ι κ h k ∈ states (ι × κ) := by
  refine ⟨hh.1.kronecker hk.1,?_⟩
  change Matrix.trace (matrix h ⊗ₖ matrix k)=1
  rw [Matrix.trace_kronecker,hh.2,hk.2,mul_one]

theorem product_mass (h : Hermitian ι) (k : Hermitian κ) :
    unit (ι × κ) (product ι κ h k)=unit ι h*unit κ k := by
  change (Matrix.trace (matrix h ⊗ₖ matrix k)).re=
    (Matrix.trace (matrix h)).re*(Matrix.trace (matrix k)).re
  rw [Matrix.trace_kronecker,Complex.mul_re,trace_im_zero h,trace_im_zero k,zero_mul,sub_zero]

/-- Equality to the ORIGINAL native finite mixed-density separability
predicate. Finite convex witnesses are transported both ways, not assumed. -/
theorem framework_separable_iff (h : Hermitian (ι × κ)) :
    FrameworkSeparable (system ι) (system κ) (product ι κ) h ↔
      Classification.SeparableMatrix (matrix h) := by
  classical
  constructor
  · intro hh
    change h ∈ convexHull ℝ
      (Set.image2 (fun a b => product ι κ a b) (states ι) (states κ)) at hh
    obtain ⟨I,instI,w,z,hw,hws,hz,hsum⟩ := mem_convexHull_iff_exists_fintype.mp hh
    letI : Fintype I := instI
    have hz' : ∀ i : I, ∃ a : Hermitian ι, a ∈ states ι ∧
        ∃ b : Hermitian κ, b ∈ states κ ∧ product ι κ a b=z i := by
      intro i
      exact hz i
    choose a ha b hb hab using hz'
    let α : I → Density ι := fun i => toDensity (a i) (ha i)
    let β : I → Density κ := fun i => toDensity (b i) (hb i)
    have hpoint (i : I) : matrix (z i)=(α i).matrix ⊗ₖ (β i).matrix := by
      change matrix (z i)=matrix (a i) ⊗ₖ matrix (b i)
      rw [← hab i]
      rfl
    have heq : matrix h=∑ i, w i • ((α i).matrix ⊗ₖ (β i).matrix) := by
      calc
        _ = ∑ i, w i • matrix (z i) := by
          simpa only [map_sum,map_smul] using congrArg (fun x : Hermitian (ι × κ) => matrix x) hsum.symm
        _ = _ := Finset.sum_congr rfl (fun i _ => congrArg (fun x => w i • x) (hpoint i))
    let e := Fintype.equivFin I
    refine ⟨Fintype.card I,w ∘ e.symm,α ∘ e.symm,β ∘ e.symm,
      (fun i => hw (e.symm i)),(e.symm.sum_comp w).trans hws,?_⟩
    exact heq.trans (e.symm.sum_comp
      (fun i => w i • ((α i).matrix ⊗ₖ (β i).matrix))).symm
  · rintro ⟨n,p,α,β,hp,hps,hreturn⟩
    change h ∈ convexHull ℝ
      (Set.image2 (fun a b => product ι κ a b) (states ι) (states κ))
    apply mem_convexHull_of_exists_fintype p
      (fun i => product ι κ (ofDensity (α i)) (ofDensity (β i))) hp hps
    · intro i
      exact ⟨ofDensity (α i),ofDensity_state (α i),
        ofDensity (β i),ofDensity_state (β i),rfl⟩
    · apply Subtype.ext
      change matrix (∑ i, p i • product ι κ (ofDensity (α i)) (ofDensity (β i)))=matrix h
      simpa only [map_sum,map_smul,product_matrix,ofDensity_matrix] using hreturn.symm

theorem framework_separable_physical (h : Hermitian (ι × κ))
    (hh : FrameworkSeparable (system ι) (system κ) (product ι κ) h) :
    h ∈ states (ι × κ) :=
  separable_is_physical (system ι) (system κ) (system (ι × κ)) (product ι κ)
    (fun a ha b hb => product_valid a ha b hb) hh

/-- A cone-level sum with arbitrary PSD factors is normalized using the
already proved abstract bridge. Zero factors/weights require no fallback
density or local inverse; singular positive factors are unrestricted. -/
theorem framework_separable_of_positive_product_sum {I : Type*} [Fintype I]
    (h : Hermitian (ι × κ)) (p : I → ℝ) (a : I → Hermitian ι) (b : I → Hermitian κ)
    (hp : ∀ i, 0 ≤ p i) (ha : ∀ i, (matrix (a i)).PosSemidef)
    (hb : ∀ i, (matrix (b i)).PosSemidef)
    (hsum : ∑ i, p i • product ι κ (a i) (b i)=h) (hmass : unit (ι × κ) h=1) :
    FrameworkSeparable (system ι) (system κ) (product ι κ) h := by
  have hc : h ∈ FiniteGPTMediation.CompositeSeparableCone (system ι).cone (system κ).cone
      (product ι κ) := by
    rw [← hsum]
    apply (FiniteGPTMediation.CompositeSeparableCone (system ι).cone (system κ).cone
      (product ι κ)).sum_mem
    intro i _hi
    exact PointedCone.smul_mem _ (hp i) (PointedCone.subset_span
      ⟨a i,(cone_iff_positive (a i)).mpr (ha i),
        b i,(cone_iff_positive (b i)).mpr (hb i),rfl⟩)
  rw [separability_dictionary (system ι) (system κ) (product ι κ)]
  exact NormalizedGPTBridge.unit_cone_mem_convex (system ι).cone (system κ).cone
    (unit ι) (unit κ) (product ι κ) (unit (ι × κ))
    (system ι).faithful (system κ).faithful (fun a b => product_mass a b) hc hmass

theorem framework_entangled_iff (h : Hermitian (ι × κ)) (hh : h ∈ states (ι × κ)) :
    FrameworkEntangled (system ι) (system κ) (system (ι × κ)) (product ι κ) h ↔
      ¬ Classification.SeparableMatrix (matrix h) := by
  change (h ∈ states (ι × κ) ∧
    ¬ FrameworkSeparable (system ι) (system κ) (product ι κ) h) ↔ _
  rw [framework_separable_iff]
  exact ⟨And.right,fun hn => ⟨hh,hn⟩⟩
end Composition

/-- Original two-qubit/path density comparison, with the native mixed-state
predicate on the SAME full complex matrix. This is not a PPT definition. -/
theorem two_qubit_density_separable_iff (ρ : Density (Fin 2 × Fin 2)) :
    FrameworkSeparable (system (Fin 2)) (system (Fin 2)) (product (Fin 2) (Fin 2))
      (ofDensity ρ) ↔ Classification.SeparableMatrix ρ.matrix :=
  framework_separable_iff (ofDensity ρ)

theorem two_qubit_density_entangled_iff (ρ : Density (Fin 2 × Fin 2)) :
    FrameworkEntangled (system (Fin 2)) (system (Fin 2)) (system (Fin 2 × Fin 2))
      (product (Fin 2) (Fin 2)) (ofDensity ρ) ↔ ¬ Classification.SeparableMatrix ρ.matrix :=
  framework_entangled_iff (ofDensity ρ) (ofDensity_state ρ)

end SixBirdsQGGR.Mediation.HermitianGPTSeparability

#print axioms SixBirdsQGGR.Mediation.HermitianGPTSeparability.matrix_hermitian
#print axioms SixBirdsQGGR.Mediation.HermitianGPTSeparability.trace_real
#print axioms SixBirdsQGGR.Mediation.HermitianGPTSeparability.states_convex
#print axioms SixBirdsQGGR.Mediation.HermitianGPTSeparability.densityEquiv
#print axioms SixBirdsQGGR.Mediation.HermitianGPTSeparability.state_iff_native_density
#print axioms SixBirdsQGGR.Mediation.HermitianGPTSeparability.cone_iff_positive
#print axioms SixBirdsQGGR.Mediation.HermitianGPTSeparability.pairing_ofDensity
#print axioms SixBirdsQGGR.Mediation.HermitianGPTSeparability.pairing_identity
#print axioms SixBirdsQGGR.Mediation.HermitianGPTSeparability.pairing_positive
#print axioms SixBirdsQGGR.Mediation.HermitianGPTSeparability.pairing_total
#print axioms SixBirdsQGGR.Mediation.HermitianGPTSeparability.product_matrix
#print axioms SixBirdsQGGR.Mediation.HermitianGPTSeparability.product_valid
#print axioms SixBirdsQGGR.Mediation.HermitianGPTSeparability.product_mass
#print axioms SixBirdsQGGR.Mediation.HermitianGPTSeparability.framework_separable_iff
#print axioms SixBirdsQGGR.Mediation.HermitianGPTSeparability.framework_separable_physical
#print axioms SixBirdsQGGR.Mediation.HermitianGPTSeparability.framework_separable_of_positive_product_sum
#print axioms SixBirdsQGGR.Mediation.HermitianGPTSeparability.framework_entangled_iff
#print axioms SixBirdsQGGR.Mediation.HermitianGPTSeparability.two_qubit_density_separable_iff
#print axioms SixBirdsQGGR.Mediation.HermitianGPTSeparability.two_qubit_density_entangled_iff
end
