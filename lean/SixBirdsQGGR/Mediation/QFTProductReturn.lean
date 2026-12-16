import Lean.Util.CollectAxioms
import SixBirdsQGGR.Mediation.OriginalNCQFTApplicability
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! P6073 ROOT candidate from frozen P6069; original acceptance is separate.
The actual occupation-space product, its same-M finite-code dictionary,
normalized product ensembles, and the joint-word/mediator-only branch link.
No physical tensor locality on the unused occupation complement is asserted.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function
open scoped Classical BigOperators Matrix Kronecker ComplexOrder InnerProductSpace

namespace SixBirdsQGGR.Mediation.QFTProductReturn
open ProcessEmbedding FixedMediatorWords Tier3AdmissionAdapter FullTier3RecordTransport
open SixBirdsQGGR.Continuum C2KerrNativeCellQuantum
open OriginalNCQFTApplicability

/-! The composite rule is fixed independently of all preparations, alphabets,
words, branch tables, Conventions, or comparator classification. Its domain
contains EVERY mediator occupation vector, including the entire code complement.
The range is the already-used actual JointField, not a coefficient surrogate. -/

theorem product_square_summable (a : EuclideanSpace ℂ Path) (φ : MediatorField) :
    Summable (fun j : Path × QFTHilbertReturn.Occupation =>
      ‖a j.1 * φ j.2‖ ^ (2 : ℕ)) := by
  have hφ : Summable (fun n => ‖φ n‖ ^ (2 : ℕ)) := by
    simpa (config := {congrConsts := false}) using (lp.memℓp φ).summable (by norm_num)
  have h : Summable (fun j : Path × QFTHilbertReturn.Occupation =>
      ‖a j.1‖^2 * ‖φ j.2‖^2) := by
    apply (summable_prod_of_nonneg (fun j => mul_nonneg (sq_nonneg _) (sq_nonneg _))).2
    exact ⟨fun x => hφ.mul_left (‖a x‖^2), Summable.of_finite⟩
  simpa (config := {congrConsts := false}) only [norm_mul,mul_pow] using h

def product (a : EuclideanSpace ℂ Path) (φ : MediatorField) : JointField :=
  ⟨fun j => a j.1 * φ j.2, memℓp_gen (by
    simpa (config := {congrConsts := false}) using product_square_summable a φ)⟩

theorem product_coordinate (a : EuclideanSpace ℂ Path) (φ : MediatorField)
    (x : Path) (n : QFTHilbertReturn.Occupation) :
    product a φ (x,n) = a x * φ n := rfl

theorem product_norm_sq (a : EuclideanSpace ℂ Path) (φ : MediatorField) :
    ‖product a φ‖^2 = ‖a‖^2 * ‖φ‖^2 := by
  have hφ : (∑' n, ‖φ n‖^2) = ‖φ‖^2 := by
    simpa (config := {congrConsts := false}) using (lp.norm_rpow_eq_tsum (by norm_num) φ).symm
  have hp : ‖product a φ‖^2 =
      ∑' j : Path × QFTHilbertReturn.Occupation, ‖a j.1 * φ j.2‖^2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.norm_rpow_eq_tsum (by norm_num) (product a φ)
  rw [hp,(product_square_summable a φ).tsum_prod]
  simp_rw (config := {congrConsts := false}) [norm_mul,mul_pow,tsum_mul_left,hφ]
  rw [tsum_fintype,← Finset.sum_mul,← EuclideanSpace.norm_sq_eq]

/-! The native preparation/composite map is independently fixed by literal
finite tensor coefficients. The following equality earns its identification
with the actual physical product, on ALL occupation coordinates. -/
section
variable {M Code : Type} [Fintype M] [DecidableEq M]

def nativeProduct (a : EuclideanSpace ℂ Path) (v : EuclideanSpace ℂ M) :
    EuclideanSpace ℂ (Whole M) := WithLp.toLp 2 (fun j => a j.1 * v j.2)

theorem mediatorCode_coordinate (v : EuclideanSpace ℂ M) (m : M) :
    (mediatorCode (M := M)) v (placement m) = v m := by
  change (∑ j : M, v j • (lp.single 2 (placement j) (1 : ℂ) : MediatorField))
    (placement m) = v m
  simp (config := {congrConsts := false}) [lp.coeFn_sum,lp.coeFn_smul,
    lp.single_apply,Pi.single_apply,(placement_injective (M := M)).eq_iff,smul_eq_mul]

theorem mediatorCode_outside (v : EuclideanSpace ℂ M)
    (n : QFTHilbertReturn.Occupation) (hn : n ∉ Set.range (placement (M := M))) :
    (mediatorCode (M := M)) v n = 0 := by
  have hne (m : M) : placement m ≠ n := fun h => hn ⟨m,h⟩
  change (∑ j : M, v j • (lp.single 2 (placement j) (1 : ℂ) : MediatorField)) n = 0
  simp (config := {congrConsts := false}) [lp.coeFn_sum,lp.coeFn_smul,
    lp.single_apply,hne,fun m => (hne m).symm,smul_eq_mul]

theorem jointCode_product (a : EuclideanSpace ℂ Path) (v : EuclideanSpace ℂ M) :
    jointCode (nativeProduct a v) = product a ((mediatorCode (M := M)) v) := by
  ext j
  rcases j with ⟨x,n⟩
  by_cases hn : n ∈ Set.range (placement (M := M))
  · obtain ⟨m,rfl⟩ := hn
    change QFTHilbertReturn.J placement placement_injective (nativeProduct a v)
      (x,placement m) = _
    rw [QFTHilbertReturn.J_coordinate placement placement_injective (nativeProduct a v) (x,m)]
    simp (config := {congrConsts := false}) only [nativeProduct,product_coordinate,
      mediatorCode_coordinate]
  · change QFTHilbertReturn.J placement placement_injective (nativeProduct a v) (x,n) = _
    rw [QFTHilbertReturn.J_outside placement placement_injective _ x n hn]
    simp (config := {congrConsts := false}) only [product_coordinate,mediatorCode_outside _ n hn,mul_zero]

theorem nativeProduct_path (x : Path) (v : EuclideanSpace ℂ M) :
    nativeProduct (EuclideanSpace.single x (1 : ℂ)) v = pathPack x v := by
  ext j
  change (EuclideanSpace.single x (1 : ℂ)) j.1 * v j.2 =
    if j.1 = x then v j.2 else 0
  rw [EuclideanSpace.single_apply]
  split <;> simp_all only [one_mul,zero_mul]

theorem jointCode_path_product (x : Path) (v : EuclideanSpace ℂ M) :
    jointCode (pathPack x v) =
      product (EuclideanSpace.single x (1 : ℂ)) ((mediatorCode (M := M)) v) := by
  rw [← nativeProduct_path,jointCode_product]

/-- Actual chronological global word on an arbitrary physical source product.
The output need not remain a product. -/
theorem word_product (A : NativeAlphabet Code M) (w : List Code)
    (a : EuclideanSpace ℂ Path) (v : EuclideanSpace ℂ M) :
    fieldWord A w (product a ((mediatorCode (M := M)) v)) =
      jointCode (FiniteOperator.matrixOperator (circuit A w) (nativeProduct a v)) := by
  rw [← jointCode_product,fieldWord_return,QFTHilbertReturn.extend_intertwines]

/-- Here x is an INPUT path preparation, never a selected measurement outcome.
Both sides contain the SAME actual mediator field object and actual bounded
operators. This is the previously missing joint/mediator product identity. -/
theorem word_branch_product (A : NativeAlphabet Code M) (w : List Code)
    (U : Path → CMatrix M M) (hc : circuit A w = ControlledSchur.controlled U)
    (x : Path) (v : EuclideanSpace ℂ M) :
    fieldWord A w (product (EuclideanSpace.single x (1 : ℂ)) ((mediatorCode (M := M)) v)) =
      product (EuclideanSpace.single x (1 : ℂ))
        (QFTHilbertReturn.extend (mediatorCode (M := M)) (U x) ((mediatorCode (M := M)) v)) := by
  rw [← jointCode_path_product,actual_word_branch_return A w U hc,
    jointCode_path_product,QFTHilbertReturn.extend_intertwines]

theorem word_branch_all_occupations (A : NativeAlphabet Code M) (w : List Code)
    (U : Path → CMatrix M M) (hc : circuit A w = ControlledSchur.controlled U)
    (x y : Path) (v : EuclideanSpace ℂ M) (n : QFTHilbertReturn.Occupation) :
    fieldWord A w (product (EuclideanSpace.single x (1 : ℂ)) ((mediatorCode (M := M)) v)) (y,n) =
      (if y=x then 1 else 0) *
        QFTHilbertReturn.extend (mediatorCode (M := M)) (U x) ((mediatorCode (M := M)) v) n := by
  rw [word_branch_product A w U hc,product_coordinate,EuclideanSpace.single_apply]

/-! Independent finite product-factorization calculation; neither desired
unitary nor product return is supplied as a field. -/
theorem product_outer_sum {r s : ℕ} (ρ : Density Path) (σ : Density M)
    (a : Fin r → EuclideanSpace ℂ Path) (v : Fin s → EuclideanSpace ℂ M)
    (hρ : ρ.matrix = ∑ i, Matrix.vecMulVec (a i) (star (a i)))
    (hσ : σ.matrix = ∑ j, Matrix.vecMulVec (v j) (star (v j))) :
    (ρ.tensor σ).matrix = ∑ k : Fin r × Fin s,
      Matrix.vecMulVec (nativeProduct (a k.1) (v k.2))
        (star (nativeProduct (a k.1) (v k.2))) := by
  change ρ.matrix ⊗ₖ σ.matrix = _
  ext ⟨x,m⟩ ⟨y,n⟩
  simp (config := {congrConsts := false}) only [Matrix.kroneckerMap_apply]
  rw [hρ,hσ]
  simp (config := {congrConsts := false}) only [Matrix.sum_apply,Matrix.vecMulVec_apply,Pi.star_apply,
    nativeProduct,Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp (config := {congrConsts := false}) only [star_mul]
  ring

/-- For every source product density, independent decompositions of its two
factors give actual product vectors in the existing full JointField, total
mass one, and the exact lifted composite. No conditioning or renormalization.
ρ may be any AB density; original GGS applications retain their own hsep. -/
theorem product_ensemble_return (ρ : Density Path) (σ : Density M) :
    ∃ (r s : ℕ) (a : Fin r → EuclideanSpace ℂ Path) (v : Fin s → EuclideanSpace ℂ M),
      ρ.matrix = ∑ i, Matrix.vecMulVec (a i) (star (a i)) ∧
      σ.matrix = ∑ j, Matrix.vecMulVec (v j) (star (v j)) ∧
      FiniteOperator.lift jointCode (ρ.tensor σ).matrix =
        ∑ k : Fin r × Fin s, InnerProductSpace.rankOne ℂ
          (product (a k.1) ((mediatorCode (M := M)) (v k.2)))
          (product (a k.1) ((mediatorCode (M := M)) (v k.2))) ∧
      (∑ k : Fin r × Fin s, ‖product (a k.1) ((mediatorCode (M := M)) (v k.2))‖^2) = 1 ∧
      ∀ B : JointField →L[ℂ] JointField,
        FiniteOperator.readout jointCode B (ρ.tensor σ).matrix =
          ∑ k : Fin r × Fin s, inner ℂ
            (product (a k.1) ((mediatorCode (M := M)) (v k.2)))
            (B (product (a k.1) ((mediatorCode (M := M)) (v k.2)))) := by
  obtain ⟨r,a,hρ,_,ha,_⟩ := QFTHilbertReturn.finite_ensemble_return
    (LinearIsometry.id : EuclideanSpace ℂ Path →ₗᵢ[ℂ] EuclideanSpace ℂ Path) ρ
  obtain ⟨s,v,hσ,_,hv,_⟩ := QFTHilbertReturn.finite_ensemble_return (mediatorCode (M := M)) σ
  have ht := product_outer_sum ρ σ a v hρ hσ
  refine ⟨r,s,a,v,hρ,hσ,?_,?_,?_⟩
  · rw [ht,FiniteOperator.lift_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [QFTHilbertReturn.lift_outer,jointCode_product]
  · simp_rw (config := {congrConsts := false}) [product_norm_sq]
    rw [Fintype.sum_prod_type]
    simp_rw (config := {congrConsts := false}) [← Finset.mul_sum,hv,mul_one]
    simpa (config := {congrConsts := false}) only [LinearIsometry.id_apply] using ha
  · intro B
    rw [ht,QFTHilbertReturn.readout_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [QFTHilbertReturn.readout_outer,jointCode_product]

/-! Actual full occupation kernels distinguish a physical product from an
unrelated pair of source equalities. They include all off-code coordinates. -/
def kernel {I : Type} [DecidableEq I] (R : lp (fun _ : I => ℂ) 2 →L[ℂ] lp (fun _ : I => ℂ) 2)
    (i j : I) : ℂ := R (lp.single 2 j 1) i

theorem kernel_sum {I T : Type} [DecidableEq I] [Fintype T]
    (R : T → lp (fun _ : I => ℂ) 2 →L[ℂ] lp (fun _ : I => ℂ) 2) (i j : I) :
    kernel (∑ t, R t) i j = ∑ t, kernel (R t) i j := by
  simp (config := {congrConsts := false}) [kernel,ContinuousLinearMap.sum_apply,lp.coeFn_sum]

theorem kernel_outer {I : Type} [DecidableEq I] (φ : lp (fun _ : I => ℂ) 2) (i j : I) :
    kernel (InnerProductSpace.rankOne ℂ φ φ) i j = φ i * star (φ j) := by
  simp (config := {congrConsts := false}) [kernel,InnerProductSpace.rankOne_apply,
    lp.inner_single_right,lp.coeFn_smul,RCLike.inner_apply,smul_eq_mul,mul_comm]

theorem product_outer_kernel (a : EuclideanSpace ℂ Path) (φ : MediatorField)
    (x y : Path) (n m : QFTHilbertReturn.Occupation) :
    kernel (InnerProductSpace.rankOne ℂ (product a φ) (product a φ)) (x,n) (y,m) =
      (a x * star (a y)) * kernel (InnerProductSpace.rankOne ℂ φ φ) n m := by
  simp (config := {congrConsts := false}) only [kernel_outer,product_coordinate,star_mul]
  ring

/-- The full actual physical density kernel is the source path density times
the actual mediator-only field density kernel. This is not a finite marginal
or a projection equality: n,m run over ALL occupations. -/
theorem product_kernel_return (ρ : Density Path) (σ : Density M)
    (x y : Path) (n m : QFTHilbertReturn.Occupation) :
    kernel (FiniteOperator.lift jointCode (ρ.tensor σ).matrix) (x,n) (y,m) =
      ρ.matrix x y * kernel (FiniteOperator.lift (mediatorCode (M := M)) σ.matrix) n m := by
  obtain ⟨r,a,hρ,_,_,_⟩ := QFTHilbertReturn.finite_ensemble_return
    (LinearIsometry.id : EuclideanSpace ℂ Path →ₗᵢ[ℂ] EuclideanSpace ℂ Path) ρ
  obtain ⟨s,v,hσ,hσfield,_,_⟩ := QFTHilbertReturn.finite_ensemble_return (mediatorCode (M := M)) σ
  have ht := product_outer_sum ρ σ a v hρ hσ
  have hlift : FiniteOperator.lift jointCode (ρ.tensor σ).matrix =
      ∑ k : Fin r × Fin s, InnerProductSpace.rankOne ℂ
        (product (a k.1) ((mediatorCode (M := M)) (v k.2)))
        (product (a k.1) ((mediatorCode (M := M)) (v k.2))) := by
    rw [ht,FiniteOperator.lift_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [QFTHilbertReturn.lift_outer,jointCode_product]
  rw [hlift,kernel_sum]
  simp_rw (config := {congrConsts := false}) [product_outer_kernel]
  rw [Fintype.sum_prod_type]
  simp_rw (config := {congrConsts := false}) [← Finset.mul_sum]
  rw [← kernel_sum,← hσfield,← Finset.sum_mul]
  have hxy : (∑ i, a i x * star (a i y)) = ρ.matrix x y := by
    simpa (config := {congrConsts := false}) only [Matrix.sum_apply,Matrix.vecMulVec_apply,Pi.star_apply] using
      congrArg (fun R : CMatrix Path Path => R x y) hρ.symm
  rw [hxy]

/-- Exact product/separability inputs for the original local-AG/BG process.
The native source hsep is retained, not replaced by a favorable path input. -/
theorem initial_separable_product (ρ : Density Path)
    (hsep : Classification.SeparableMatrix ρ.matrix) (σ : Density M) :
    Classification.SeparableMatrix ρ.matrix ∧
    ∀ (x y : Path) (n m : QFTHilbertReturn.Occupation),
      kernel (FiniteOperator.lift jointCode (ρ.tensor σ).matrix) (x,n) (y,m) =
        ρ.matrix x y * kernel (FiniteOperator.lift (mediatorCode (M := M)) σ.matrix) n m :=
  ⟨hsep,product_kernel_return ρ σ⟩

theorem initial_AB_product (α β : Density Qubit) (σ : Density M) :
    Classification.SeparableMatrix (α.tensor β).matrix ∧
    ∀ (a b c d : Qubit) (n m : QFTHilbertReturn.Occupation),
      kernel (FiniteOperator.lift jointCode ((α.tensor β).tensor σ).matrix) ((a,b),n) ((c,d),m) =
        (α.matrix a c * β.matrix b d) *
          kernel (FiniteOperator.lift (mediatorCode (M := M)) σ.matrix) n m := by
  refine ⟨(ProcessEmbedding.initial_product α β σ).1,?_⟩
  intro a b c d n m
  exact product_kernel_return (α.tensor β) σ (a,b) (c,d) n m

/-- The global source density for a fixed INPUT path remains a product with
that path. This uses the accepted full controlled-conjugation entry law,
not a partial-trace/postselection identity. -/
theorem fixed_path_native_density (A : NativeAlphabet Code M) (w : List Code)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (hc : circuit A w = ControlledSchur.controlled U) (σ : Density M) (x : Path) :
    (nativeState A w ((pathDensity x).tensor σ)).matrix =
      ((pathDensity x).tensor (stage0Conditional U hU σ x)).matrix := by
  ext ⟨y,m⟩ ⟨z,n⟩
  change (circuit A w * ((pathDensity x).matrix ⊗ₖ σ.matrix) * (circuit A w)ᴴ) (y,m) (z,n) =
    (pathDensity x).matrix y z * (U x * σ.matrix * (U x)ᴴ) m n
  rw [hc,ControlledSchur.controlled_conjugation_entry]
  change ((if y=x then (1 : ℂ) else 0) * star (if z=x then (1 : ℂ) else 0)) *
      (U y * σ.matrix * (U z)ᴴ) m n =
    ((if y=x then (1 : ℂ) else 0) * star (if z=x then (1 : ℂ) else 0)) *
      (U x * σ.matrix * (U x)ᴴ) m n
  by_cases hy : y=x <;> by_cases hz : z=x <;>
    simp (config := {congrConsts := false}) [hy,hz]

/-- The actual full joint output is path × actual mediator-only branchField,
at EVERY occupation kernel entry. In particular the decoder and observations
refer to the mediator factor of this same global preparation and evolution. -/
theorem fixed_path_global_branch_kernel (A : NativeAlphabet Code M) (w : List Code)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (hc : circuit A w = ControlledSchur.controlled U) (σ : Density M) (x y z : Path)
    (n m : QFTHilbertReturn.Occupation) :
    kernel (((fieldWord A w).comp
        (FiniteOperator.lift jointCode ((pathDensity x).tensor σ).matrix)).comp
          (fieldWord A w).adjoint) (y,n) (z,m) =
      (pathDensity x).matrix y z * kernel (branchField U σ x) n m := by
  rw [actual_joint_density_return,fixed_path_native_density A w U hU hc,
    product_kernel_return,branch_density_return U hU]

theorem fixed_path_lift_sum {N : ℕ} (σ : Density M) (x : Path)
    (v : Fin N → EuclideanSpace ℂ M)
    (hσ : σ.matrix = ∑ k, Matrix.vecMulVec (v k) (star (v k))) :
    FiniteOperator.lift jointCode ((pathDensity x).tensor σ).matrix =
      ∑ k, InnerProductSpace.rankOne ℂ
        (product (EuclideanSpace.single x (1 : ℂ)) ((mediatorCode (M := M)) (v k)))
        (product (EuclideanSpace.single x (1 : ℂ)) ((mediatorCode (M := M)) (v k))) := by
  have ht : ((pathDensity x).tensor σ).matrix =
      ∑ k, Matrix.vecMulVec (pathPack x (v k)) (star (pathPack x (v k))) := by
    change (pathDensity x).matrix ⊗ₖ σ.matrix = _
    ext ⟨y,m⟩ ⟨z,n⟩
    simp (config := {congrConsts := false}) only [Matrix.kroneckerMap_apply]
    rw [hσ]
    simp (config := {congrConsts := false}) only [Matrix.sum_apply,Matrix.vecMulVec_apply,Pi.star_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    change ((if y=x then (1 : ℂ) else 0) * star (if z=x then (1 : ℂ) else 0)) *
        (v k m * star (v k n)) =
      (if y=x then v k m else 0) * star (if z=x then v k n else 0)
    by_cases hy : y=x <;> by_cases hz : z=x <;>
      simp (config := {congrConsts := false}) [hy,hz]
  rw [ht,FiniteOperator.lift_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [QFTHilbertReturn.lift_outer,jointCode_path_product]

theorem fixed_path_global_lift_sum {N : ℕ} (A : NativeAlphabet Code M) (w : List Code)
    (U : Path → CMatrix M M) (hc : circuit A w = ControlledSchur.controlled U)
    (σ : Density M) (x : Path) (v : Fin N → EuclideanSpace ℂ M)
    (hσ : σ.matrix = ∑ k, Matrix.vecMulVec (v k) (star (v k))) :
    ((fieldWord A w).comp (FiniteOperator.lift jointCode ((pathDensity x).tensor σ).matrix)).comp
      (fieldWord A w).adjoint = ∑ k, InnerProductSpace.rankOne ℂ
        (product (EuclideanSpace.single x (1 : ℂ))
          (QFTHilbertReturn.extend (mediatorCode (M := M)) (U x) ((mediatorCode (M := M)) (v k))))
        (product (EuclideanSpace.single x (1 : ℂ))
          (QFTHilbertReturn.extend (mediatorCode (M := M)) (U x) ((mediatorCode (M := M)) (v k)))) := by
  rw [fixed_path_lift_sum σ x v hσ,ContinuousLinearMap.comp_finset_sum,
    ContinuousLinearMap.finset_sum_comp]
  apply Finset.sum_congr rfl
  intro k _
  simp (config := {congrConsts := false}) only [InnerProductSpace.comp_rankOne,InnerProductSpace.rankOne_comp,
    ContinuousLinearMap.adjoint_adjoint,word_branch_product A w U hc]

/-! The same factorized ensemble follows the ORIGINAL chronological word.
No new schedule is synthesized and all bounded ambient observables are retained. -/
theorem product_ensemble_evolution (A : NativeAlphabet Code M) (w : List Code)
    (ρ : Density Path) (σ : Density M) :
    ∃ (r s : ℕ) (a : Fin r → EuclideanSpace ℂ Path) (v : Fin s → EuclideanSpace ℂ M),
      ρ.matrix = ∑ i, Matrix.vecMulVec (a i) (star (a i)) ∧
      σ.matrix = ∑ j, Matrix.vecMulVec (v j) (star (v j)) ∧
      FiniteOperator.lift jointCode (ρ.tensor σ).matrix =
        ∑ k : Fin r × Fin s, InnerProductSpace.rankOne ℂ
          (product (a k.1) ((mediatorCode (M := M)) (v k.2)))
          (product (a k.1) ((mediatorCode (M := M)) (v k.2))) ∧
      (∑ k : Fin r × Fin s, ‖product (a k.1) ((mediatorCode (M := M)) (v k.2))‖^2) = 1 ∧
      (∑ k : Fin r × Fin s, ‖fieldWord A w
        (product (a k.1) ((mediatorCode (M := M)) (v k.2)))‖^2) = 1 ∧
      ((fieldWord A w).comp (FiniteOperator.lift jointCode (ρ.tensor σ).matrix)).comp
        (fieldWord A w).adjoint = FiniteOperator.lift jointCode (nativeState A w (ρ.tensor σ)).matrix ∧
      ∀ B : JointField →L[ℂ] JointField,
        FiniteOperator.readout jointCode B (nativeState A w (ρ.tensor σ)).matrix =
          ∑ k : Fin r × Fin s, inner ℂ
            (fieldWord A w (product (a k.1) ((mediatorCode (M := M)) (v k.2))))
            (B (fieldWord A w (product (a k.1) ((mediatorCode (M := M)) (v k.2))))) := by
  obtain ⟨r,s,a,v,hρ,hσ,hlift,hmass,_⟩ := product_ensemble_return ρ σ
  refine ⟨r,s,a,v,hρ,hσ,hlift,hmass,?_,actual_joint_density_return A w (ρ.tensor σ),?_⟩
  · simp_rw (config := {congrConsts := false}) [fieldWord_return,QFTHilbertReturn.extend_norm jointCode _ (circuit_valid A w)]
    exact hmass
  · intro B
    change FiniteOperator.readout jointCode B
      (circuit A w * (ρ.tensor σ).matrix * (circuit A w)ᴴ) = _
    rw [product_outer_sum ρ σ a v hρ hσ,Finset.mul_sum,Finset.sum_mul,
      QFTHilbertReturn.readout_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [QFTHilbertReturn.outer_conjugation,QFTHilbertReturn.readout_outer,
      word_product A w]

/-- SAME finite mediator ensemble: global physical product preparations and
actual branchField are now linked by the actual product identity, not just
parallel source equations. Completeness/reject remains the accepted decoder;
zero reject is stated for every evolved ensemble vector, without selection. -/
theorem mixed_branch_product_application (A : NativeAlphabet Code M) (w : List Code)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (hc : circuit A w = ControlledSchur.controlled U) (σ : Density M) (x : Path) :
    ∃ (N : ℕ) (v : Fin N → EuclideanSpace ℂ M),
      σ.matrix = ∑ k, Matrix.vecMulVec (v k) (star (v k)) ∧
      (∑ k, ‖(mediatorCode (M := M)) (v k)‖^2) = 1 ∧
      branchField U σ x = ∑ k, InnerProductSpace.rankOne ℂ
        (QFTHilbertReturn.extend (mediatorCode (M := M)) (U x) ((mediatorCode (M := M)) (v k)))
        (QFTHilbertReturn.extend (mediatorCode (M := M)) (U x) ((mediatorCode (M := M)) (v k))) ∧
      FiniteOperator.lift jointCode ((pathDensity x).tensor σ).matrix =
        ∑ k, InnerProductSpace.rankOne ℂ
          (product (EuclideanSpace.single x (1 : ℂ)) ((mediatorCode (M := M)) (v k)))
          (product (EuclideanSpace.single x (1 : ℂ)) ((mediatorCode (M := M)) (v k))) ∧
      ((fieldWord A w).comp (FiniteOperator.lift jointCode ((pathDensity x).tensor σ).matrix)).comp
        (fieldWord A w).adjoint = ∑ k, InnerProductSpace.rankOne ℂ
          (product (EuclideanSpace.single x (1 : ℂ))
            (QFTHilbertReturn.extend (mediatorCode (M := M)) (U x) ((mediatorCode (M := M)) (v k))))
          (product (EuclideanSpace.single x (1 : ℂ))
            (QFTHilbertReturn.extend (mediatorCode (M := M)) (U x) ((mediatorCode (M := M)) (v k)))) ∧
      (∀ k, fieldWord A w
        (product (EuclideanSpace.single x (1 : ℂ)) ((mediatorCode (M := M)) (v k))) =
          product (EuclideanSpace.single x (1 : ℂ))
            (QFTHilbertReturn.extend (mediatorCode (M := M)) (U x) ((mediatorCode (M := M)) (v k)))) ∧
      (∀ k, (reject (M := M))
        (QFTHilbertReturn.extend (mediatorCode (M := M)) (U x) ((mediatorCode (M := M)) (v k))) = 0) := by
  obtain ⟨N,v,hσ,hmass,hbranch,_,hreject⟩ := every_mixed_branch_application A w U hU hc σ x
  exact ⟨N,v,hσ,hmass,hbranch,fixed_path_lift_sum σ x v hσ,
    fixed_path_global_lift_sum A w U hc σ x v hσ,
    fun k => word_branch_product A w U hc x (v k),hreject⟩

/-! Typed consumption at the existing family endpoint: same native M, same
schedule and admission, every original Convention, and all source products.
This changes the product/composite bridge; it changes no comparator meaning. -/
theorem declared_family_product_application (hM : 2 ≤ Fintype.card M)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x)) :
    ∃ w : List (DeclaredQuantumMediator.Code M),
      ScheduledAdmission DeclaredQuantumMediator.alphabet w w.toFinset
        DeclaredQuantumMediator.declaredQuantumPermitted ∧
      ∀ {K' : Type} [Fintype K'] [DecidableEq K']
        {F' : K' → Type} [∀ k, Fintype (F' k)] [∀ k, DecidableEq (F' k)]
        {O' : Type} [Fintype O'] (C : Convention M F' O'),
      Returns DeclaredQuantumMediator.alphabet w U hU C ∧
      (∀ (ρ : Density Path) (σ : Density M) (x y : Path)
        (n m : QFTHilbertReturn.Occupation),
        kernel (FiniteOperator.lift jointCode (ρ.tensor σ).matrix) (x,n) (y,m) =
          ρ.matrix x y * kernel (FiniteOperator.lift (mediatorCode (M := M)) σ.matrix) n m) ∧
      (∀ (x : Path) (v : EuclideanSpace ℂ M),
        fieldWord DeclaredQuantumMediator.alphabet w
          (product (EuclideanSpace.single x (1 : ℂ)) ((mediatorCode (M := M)) v)) =
        product (EuclideanSpace.single x (1 : ℂ))
          (QFTHilbertReturn.extend (mediatorCode (M := M)) (U x) ((mediatorCode (M := M)) v))) ∧
      (∀ (σ : Density M) (x y z : Path) (n m : QFTHilbertReturn.Occupation),
        kernel (((fieldWord DeclaredQuantumMediator.alphabet w).comp
          (FiniteOperator.lift jointCode ((pathDensity x).tensor σ).matrix)).comp
          (fieldWord DeclaredQuantumMediator.alphabet w).adjoint) (y,n) (z,m) =
            (pathDensity x).matrix y z * kernel (branchField U σ x) n m) ∧
      ∀ σ : Density M, physicalObservations C U σ =
        observations C.readouts C.future (nativeBlocks DeclaredQuantumMediator.alphabet w σ) := by
  obtain ⟨w,hw,hR⟩ := every_declared_finite_model hM U hU
  refine ⟨w,hw,?_⟩
  intro K' _ _ F' _ _ O' _ C
  obtain ⟨R,_,hobs⟩ := hR C
  exact ⟨R,product_kernel_return,
    word_branch_product _ w U R.operator,
    fixed_path_global_branch_kernel _ w U hU R.operator,hobs⟩


end

/-- Concrete dim16 copy family: the original two-letter schedule and the
literal original subset/access/future/task/time Convention are retained. -/
theorem copy_product_application (times : Finset ℕ) :
    Returns ConcreteTier3Records.alphabet ConcreteTier3Records.schedule
      P2606.branchOperator Stage0DilationInstances.Copy.copyBranch_valid
      (Stage0DilationInstances.Copy.copyConvention times) ∧
    (∀ (ρ : Density Path) (σ : Density Stage0DilationInstances.Copy.M) (x y : Path)
      (n m : QFTHilbertReturn.Occupation),
      kernel (FiniteOperator.lift jointCode (ρ.tensor σ).matrix) (x,n) (y,m) =
        ρ.matrix x y * kernel
          (FiniteOperator.lift (mediatorCode (M := Stage0DilationInstances.Copy.M)) σ.matrix) n m) ∧
    (∀ (σ : Density Stage0DilationInstances.Copy.M) (x y z : Path)
      (n m : QFTHilbertReturn.Occupation),
      kernel (((fieldWord ConcreteTier3Records.alphabet ConcreteTier3Records.schedule).comp
        (FiniteOperator.lift jointCode ((pathDensity x).tensor σ).matrix)).comp
        (fieldWord ConcreteTier3Records.alphabet ConcreteTier3Records.schedule).adjoint) (y,n) (z,m) =
          (pathDensity x).matrix y z * kernel (branchField P2606.branchOperator σ x) n m) ∧
    ∀ σ : Density Stage0DilationInstances.Copy.M,
      physicalObservations (Stage0DilationInstances.Copy.copyConvention times) P2606.branchOperator σ =
        observations (Stage0DilationInstances.Copy.copyConvention times).readouts
          (Stage0DilationInstances.Copy.copyConvention times).future
          (nativeBlocks ConcreteTier3Records.alphabet ConcreteTier3Records.schedule σ) := by
  obtain ⟨R,_,hobs⟩ := OriginalNCQFTApplicability.Copy.actual_copy_application times
  exact ⟨R,product_kernel_return,
    fixed_path_global_branch_kernel _ _ _ Stage0DilationInstances.Copy.copyBranch_valid R.operator,hobs⟩

end SixBirdsQGGR.Mediation.QFTProductReturn

end
