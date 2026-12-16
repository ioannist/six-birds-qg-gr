import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedMaster

/-! # Order separation for product preparations

Applying the shared clock after a one-site gate encodes the output order
in the untouched qubit. The temporal guard gives two independent encodings.
-/

noncomputable section
set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1CloseAll

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2NativeR1MixedClose

open private orderMatter orderMatter_liftA_unit product_spectator_independent
  spectator_summands_zero pow_conj_zero temporalInput L
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedClose
open private inQuantumShadowKernel_swap_iff swapWholeMatrix_localLiftA
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close
open private matterBlock
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev QMat := CMatrix Qubit Qubit
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)

variable {B : Type} [Fintype B] [DecidableEq B]

/-- The Site-A or Site-B active readout restricted to a physical output order. -/
def orderReadout (g : SiteGate B) (A : QMat) (X : BusMat B) (c : Qubit) : QMat :=
  ∑ i, ∑ j, X i j • orderUnitReadout g A i j c

private theorem orderMatter_liftA (g : SiteGate B) (A S : QMat) (X : BusMat B)
    (c : Qubit) :
    orderMatter (localLiftA g * ((A ⊗ₖ S) ⊗ₖ X) * (localLiftA g)ᴴ) c =
      orderReadout g A X c ⊗ₖ S := by
  let F : BusMat B →ₗ[ℂ] CMatrix Path Path :=
    { toFun := fun Y => orderMatter (localLiftA g * ((A ⊗ₖ S) ⊗ₖ Y) * (localLiftA g)ᴴ) c
      map_add' := by
        intro Y Z
        ext p q
        simp only [Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul, orderMatter,
          matterBlock, Matrix.sum_apply, Matrix.submatrix_apply, Matrix.add_apply,
          Finset.sum_add_distrib]
      map_smul' := by
        intro z Y
        ext p q
        simp only [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, orderMatter,
          matterBlock, Matrix.sum_apply, Matrix.submatrix_apply, Matrix.smul_apply,
          smul_eq_mul, Finset.mul_sum, RingHom.id_apply] }
  change F X = _
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  have hs (i j : Label B) :
      Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : ℂ) := by
    ext k l
    simp [Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [map_sum, hs, map_smul]
  have hu (i j : Label B) : F (Matrix.single i j 1) =
      orderUnitReadout g A i j c ⊗ₖ S :=
    orderMatter_liftA_unit g A S i j c
  simp only [hu, orderReadout]
  ext ⟨a,b⟩ ⟨p,q⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    smul_eq_mul, Finset.sum_mul, mul_assoc]

variable [Nonempty B]

/-- Every kernel probe has zero Site-A readout in each physical output
order separately, for every admitted Site-A gate and positive product source. -/
theorem r1_siteA_order_separation (ctx : QuantumContext B)
    (A S : QMat) (hA : A.PosSemidef) (hS : S.PosSemidef)
    (hω : ctx.ω.matrix = A ⊗ₖ S) (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) (c : Qubit) :
    orderReadout g A X c = 0 := by
  have h := ctx_two_sided_order_sum ctx (localLiftA g) hg X hX 1 0
  simp only [temporalInput, L, pow_one, pow_zero, Matrix.conjTranspose_one, Matrix.one_mul,
    Matrix.mul_one, hω, orderMatter_liftA, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul] at h
  exact pow_conj_zero (ctx.hLA_unit c).1 1 (by
    simpa only [pow_one] using
      spectator_summands_zero _ _ (product_spectator_independent ctx A S hA hS hω) h c)

/-- The Alice spectator gives the corresponding separation for every
admitted Site-B gate, with the same kernel and output-order labels. -/
theorem r1_siteB_order_separation (ctx : QuantumContext B)
    (A S : QMat) (hA : A.PosSemidef) (hS : S.PosSemidef)
    (hω : ctx.ω.matrix = A ⊗ₖ S) (g : SiteGate B) (hg : localLiftB g ∈ ctx.G)
    (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) (c : Qubit) :
    orderReadout g S X c = 0 := by
  have hω' : ctx.swap.ω.matrix = S ⊗ₖ A := by
    change swapPathMatrix ctx.ω.matrix = _
    rw [hω, swapPathMatrix_kronecker]
  have hg' : localLiftA g ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftA g) ∈ ctx.G
    rwa [swapWholeMatrix_localLiftA]
  exact r1_siteA_order_separation ctx.swap S A hS hA hω' g hg' X
    ((inQuantumShadowKernel_swap_iff ctx X).mpr hX) c

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1CloseAll

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1CloseAll

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponentsClose HeadlineShadowGQuantumB2NativeR12ActiveClose

open private strict_phase_not_diagonal
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12ActiveClose

/-- At a singleton bus, the literal reached comparison has only one sign
per input order. Strictness would require two distinct signs in each order. -/
theorem quantum_model_one_bus_isDiagonalB1 (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin 1) (hOrder : m.core.order = .shared 1 e)
    (ctx : QuantumContext (Fin 1)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word) :
    IsDiagonalB1 ctx := by
  by_contra hStrict
  obtain ⟨K, f, hf, hOpp, hK, hComm, _, hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hB hG hBg e hOrder ctx hω hT
  have hHerm : (K * ctx.ω.matrix).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hK.eq, ctx.ω.positive.isHermitian.eq]
    exact hComm.eq.symm
  obtain ⟨b, c, hDiff⟩ := ctx_strict_terminal_comparison_sign_nonconstant ctx hStrict
    (K * ctx.ω.matrix) hHerm f hf hOpp hCompare 0
  exact hDiff (congrArg (fun x : Fin 1 => f (0, x)) (Subsingleton.elim b c))

/-- The singleton-bus strict cell is empty for every preparation, including
pure–mixed and mixed–pure. Thus the native output has the separability return. -/
theorem quantum_strict_b2_one_bus_sep (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin 1) (hOrder : m.core.order = .shared 1 e)
    (ctx : QuantumContext (Fin 1)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : BusMat (Fin 1)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    IsPSDProductSum (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix :=
  (strict_phase_not_diagonal ctx H hDiag hNe hKer
    (quantum_model_one_bus_isDiagonalB1 kappa m hB hG hBg e hOrder ctx hω hT)).elim

/-- The singleton-bus strict cell excludes the literal positive GIE threshold. -/
theorem quantum_strict_b2_one_bus_not_gie (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin 1) (hOrder : m.core.order = .shared 1 e)
    (ctx : QuantumContext (Fin 1)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : BusMat (Fin 1)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  not_gie_of_ppt m (isPSDProductSum_ppt
    (quantum_strict_b2_one_bus_sep kappa m hB hG hBg e hOrder ctx hω hT H hDiag hNe hKer))

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1CloseAll
