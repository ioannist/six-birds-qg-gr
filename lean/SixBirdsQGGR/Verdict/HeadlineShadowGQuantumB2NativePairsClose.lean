import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativePairsInvariant

/-!
# Four-label parity sectors of the native quantum shadow

The two sectors have input labels `00,11` and `01,10`. A terminal word
that transports the parity sign to its own sign or to its negative has
diagonal B1. More generally, the parity pullback need only be block
diagonal after multiplication by the matter density tensored with identity.
The comparison identity is used on that weighted support.
-/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativePairsClose

open ConcreteSemantics Mediation Process
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativePairsInvariant
open HeadlineShadowGQuantumB2NativePairs
  (native_reached_comparison_sign native_reached_parity_commutation
   ctx_four_label_edges_cross_both_coordinates)
open FixedMediatorWords hiding Qubit

open private traceMatter effect_eq_traceMatter outputProj uniform_bus_sign_isDiagonalB1
  diagonal_commute_entry trace_mul_unit
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativePairs
open private heisenberg_apply heisenberg_label_entry shadowCompression_kronecker
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativePairsInvariant
open private native_same_order_unit_in_kernel
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativePairsMixed

local notation "Label" => Labels Qubit
local notation "WholeMatrix" => Total Qubit

/-- The parity fibers are exactly the two cross-order pairs. -/
theorem fourLabel_parity_fibers (i : Label) :
    (i.1 = i.2 ↔ i = (0, 0) ∨ i = (1, 1)) ∧
      (i.1 ≠ i.2 ↔ i = (0, 1) ∨ i = (1, 0)) := by
  rcases i with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> decide

/-- The comparison sign in the canonical four-label frame. -/
def parityValue (i : Label) : ℂ := if i.1 = i.2 then 1 else -1

/-- The whole-space lift of the label parity sign. -/
def parityObservable : WholeMatrix :=
  (1 : CMatrix Path Path) ⊗ₖ Matrix.diagonal parityValue

/-- The literal comparison sign is the canonical parity sign up to a
global sign. The weighted identity retains the same matter comparison. -/
theorem native_fourLabel_comparison_parity (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Label) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext Qubit) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word) (hStrict : ¬ IsDiagonalB1 ctx) :
    ∃ (ε : ℂ) (K : CMatrix Path Path), (ε = 1 ∨ ε = -1) ∧
      K.IsHermitian ∧ Commute K ctx.ω.matrix ∧ K * K * ctx.ω.matrix = ctx.ω.matrix ∧
      reachedOrderObservable ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix Label Label)) =
        (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal (fun i : Label => ε * parityValue i) := by
  obtain ⟨f,_,rfl,hf,hOpp,_,_,_,_,_,K,hCmp,_,hK,hComm,hSq⟩ :=
    native_reached_comparison_sign kappa m hB hG hBg e hOrder ctx hω hT 0 (Submodule.zero_mem _)
  have hNon (h : f (0,0) = f (0,1)) : False :=
    hStrict (uniform_bus_sign_isDiagonalB1 ctx K f hCmp hf hOpp h)
  have hNeg : f (0,1) = -f (0,0) := by
    rcases hf (0,0) with h | h <;> rcases hf (0,1) with g | g <;>
      first | exact (hNon (h.trans g.symm)).elim | simp [h,g]
  have hF : f = fun i : Label => f (0,0) * parityValue i := by
    funext i
    rcases i with ⟨a,b⟩
    fin_cases a <;> fin_cases b
    · simp [parityValue]
    · simpa [parityValue] using hNeg
    · simpa [parityValue] using congrArg Neg.neg (hOpp 0).symm
    · simpa [parityValue, hNeg] using congrArg Neg.neg (hOpp 1).symm
  refine ⟨f (0,0),K,hf _,hK,hComm,hSq,?_⟩
  calc
    _ = (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f := hCmp
    _ = _ := congrArg (fun g => (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal g) hF

/-- The nonzero entries of the strict shadow direction cross order and bus.
Each orbit compression is diagonal plus a multiple of this same direction. -/
theorem native_fourLabel_orbit_parity (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Label) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext Qubit) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word) (hStrict : ¬ IsDiagonalB1 ctx) :
    ∃ H : CMatrix Label Label, H.IsHermitian ∧ H ≠ 0 ∧
      (∀ i j, H i j ≠ 0 → i.1 ≠ j.1 ∧ i.2 ≠ j.2) ∧
      (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0) ∧
      ∀ A ∈ observableSubspace ctx,
        (∀ i j, (i.1 = i.2) ≠ (j.1 = j.2) → shadowCompression ctx A i j = 0) ∧
        (∀ i j, i ≠ j → H i j = 0 → shadowCompression ctx A i j = 0) ∧
        shadowCompression ctx A (0,0) (1,1) * H (0,1) (1,0) =
          shadowCompression ctx A (0,1) (1,0) * H (0,0) (1,1) := by
  rcases quantum_shadow_dichotomy ctx with hd | ⟨H,hH,hDiag,hNe,_,hKern,_⟩
  · exact (hStrict hd).elim
  have hParity := native_reached_parity_commutation kappa m hB hG hBg e hOrder ctx hω hT hStrict
  have hSupport := ctx_four_label_edges_cross_both_coordinates ctx H hDiag hKern hParity
  refine ⟨H,hH,hNe,hSupport,hKern,?_⟩
  intro A hA
  obtain ⟨d,z,hCompression⟩ := shadowCompression_diagonal_add ctx H hDiag hNe hKern hA
  have offDiag (i j : Label) (hij : i ≠ j) :
      shadowCompression ctx A i j = z * H i j := by
    rw [hCompression]
    simp [Matrix.diagonal_apply_ne _ hij]
  refine ⟨?_,fun i j hij hz => by rw [offDiag i j hij, hz, mul_zero],?_⟩
  · intro i j hDifferent
    have hij : i ≠ j := fun h => hDifferent (congrArg (fun k : Label => k.1 = k.2) h)
    rw [offDiag i j hij]
    have hz : H i j = 0 := by
      by_contra hne
      obtain ⟨hFirst,hSecond⟩ := hSupport i j hne
      rcases i with ⟨a,b⟩
      rcases j with ⟨c,d⟩
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
        first | exact hFirst rfl | exact hSecond rfl |
          exact hDifferent (propext (by decide))
    rw [hz, mul_zero]
  · rw [offDiag _ _ (by decide), offDiag _ _ (by decide)]
    ring

private def labelBlockDiagonal (A : WholeMatrix) : Prop :=
  ∀ i j, i.2 ≠ j.2 → A i j = 0

private theorem labelBlockDiagonal_kronecker (A : CMatrix Path Path) (d : Label → ℂ) :
    labelBlockDiagonal (A ⊗ₖ Matrix.diagonal d) := by
  intro i j hij
  simp [Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hij]

private theorem labelBlockDiagonal_smul {A : WholeMatrix} (z : ℂ)
    (hA : labelBlockDiagonal A) : labelBlockDiagonal (z • A) := by
  intro i j hij
  simp [hA i j hij]

private theorem labelBlockDiagonal_mul {A B : WholeMatrix}
    (hA : labelBlockDiagonal A) (hB : labelBlockDiagonal B) : labelBlockDiagonal (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : i.2 = k.2
  · rw [hB k j (h ▸ hij), mul_zero]
  · rw [hA i k h, zero_mul]

private abbrev orderValue (c : Qubit) : ℂ := if c = 0 then 1 else -1

private abbrev orderObservable : WholeMatrix :=
  (1 : CMatrix Path Path) ⊗ₖ (orderProj 0 - orderProj 1)

private theorem orderProj_sub :
    (orderProj 0 - orderProj 1 : CMatrix Label Label) =
      Matrix.diagonal (fun i : Label => orderValue i.1) := by
  rw [orderProj, orderProj, Matrix.diagonal_sub]
  congr 1
  funext i
  rcases i with ⟨a,b⟩
  fin_cases a <;> norm_num

private theorem outputProj_order_parity (k : Label) :
    outputProj k =
      (4 : ℂ)⁻¹ • ((1 + parityValue k • parityObservable) *
        (1 + orderValue k.1 • orderObservable)) := by
  have h : Matrix.single k k (1 : ℂ) =
      (4 : ℂ)⁻¹ • ((1 + parityValue k • Matrix.diagonal parityValue) *
        (1 + orderValue k.1 • Matrix.diagonal (fun i : Label => orderValue i.1))) := by
    rw [← Matrix.diagonal_one', ← Matrix.diagonal_smul, ← Matrix.diagonal_smul,
      Matrix.diagonal_add, Matrix.diagonal_add, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_smul]
    ext i j
    by_cases hij : i = j
    · subst j
      rcases i with ⟨a,b⟩
      rcases k with ⟨c,d⟩
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
        norm_num [Matrix.single_apply, Prod.mk.injEq, Pi.smul_apply, smul_eq_mul,
          parityValue, orderValue]
    · simp [Matrix.diagonal_apply_ne _ hij,
        show ¬ (k = i ∧ k = j) from fun h => hij (h.1.symm.trans h.2)]
  have lift_mul (A B : CMatrix Label Label) :
      (1 : CMatrix Path Path) ⊗ₖ (A * B) =
        ((1 : CMatrix Path Path) ⊗ₖ A) * ((1 : CMatrix Path Path) ⊗ₖ B) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  simpa only [Matrix.kronecker_smul, lift_mul,
    Matrix.kronecker_add, Matrix.one_kronecker_one, outputProj, parityObservable,
    orderObservable, orderProj_sub] using congrArg (fun M => (1 : CMatrix Path Path) ⊗ₖ M) h

private theorem heisenberg_mul_unitary (ctx : QuantumContext Qubit) (P Q : WholeMatrix) :
    heisenberg ctx.T (P * Q) = heisenberg ctx.T P * heisenberg ctx.T Q := by
  simp only [heisenberg_apply, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ctx.T ctx.Tᴴ, (ctx.hG_unit _ ctx.hT_mem).2, Matrix.one_mul]

/-- The whole-space sign of the bus coordinate. Its two sectors also
have one label per order. -/
def busObservable : WholeMatrix :=
  (1 : CMatrix Path Path) ⊗ₖ Matrix.diagonal (fun i : Label => orderValue i.2)

private theorem bus_mul_order : busObservable * orderObservable = parityObservable := by
  unfold busObservable parityObservable
  dsimp only [orderObservable]
  rw [orderProj_sub, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
  congr 2
  funext i
  rcases i with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> norm_num [parityValue, orderValue]

private theorem orderObservable_square : orderObservable * orderObservable = 1 := by
  have h : Matrix.diagonal (fun i : Label => orderValue i.1 * orderValue i.1) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext i
    by_cases hi : i.1 = 0 <;> simp [orderValue, hi]
  dsimp only [orderObservable]
  rw [orderProj_sub, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.diagonal_mul_diagonal, h, Matrix.one_kronecker_one]

private theorem reached_parity_mul_order (ctx : QuantumContext Qubit) :
    heisenberg ctx.T parityObservable * reachedOrderObservable ctx =
      heisenberg ctx.T busObservable := by
  change heisenberg ctx.T parityObservable * heisenberg ctx.T orderObservable = _
  rw [← heisenberg_mul_unitary, ← bus_mul_order, Matrix.mul_assoc, orderObservable_square,
    Matrix.mul_one]

private theorem reached_population_expansion (ctx : QuantumContext Qubit) (k : Label) :
    heisenberg ctx.T (outputProj k) =
      (4 : ℂ)⁻¹ • ((1 + parityValue k • heisenberg ctx.T parityObservable) +
        orderValue k.1 • (reachedOrderObservable ctx +
          parityValue k • heisenberg ctx.T busObservable)) := by
  have hOne : heisenberg ctx.T (1 : WholeMatrix) = 1 := by
    rw [heisenberg_apply, Matrix.mul_one, (ctx.hG_unit _ ctx.hT_mem).1]
  rw [outputProj_order_parity, map_smul, heisenberg_mul_unitary, map_add, map_add, map_smul,
    map_smul, hOne]
  change (4 : ℂ)⁻¹ • ((1 + parityValue k • heisenberg ctx.T parityObservable) *
    (1 + orderValue k.1 • reachedOrderObservable ctx)) = _
  simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.add_mul, Matrix.one_mul,
    Matrix.smul_mul, reached_parity_mul_order]

/-- In the presence of the weighted order comparison, the parity and bus
readouts are exactly the two remaining population probes for diagonal B1. -/
theorem fourLabel_isDiagonalB1_iff_parity_bus_readouts (ctx : QuantumContext Qubit)
    (K : CMatrix Path Path) (f : Label → ℂ)
    (hJ : reachedOrderObservable ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix Label Label)) = (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) :
    IsDiagonalB1 ctx ↔ ∀ i j, i ≠ j →
      shadowCompression ctx (heisenberg ctx.T parityObservable) i j = 0 ∧
      shadowCompression ctx (heisenberg ctx.T busObservable) i j = 0 := by
  constructor
  · intro hd i j hij
    have h := (diagonalB1_iff_all_observables_compress_diagonal ctx).mp hd
    exact ⟨h _ (diagonalObservable_mem ctx ctx.hT_mem _) i j hij,
      h _ (diagonalObservable_mem ctx ctx.hT_mem _) i j hij⟩
  · intro h
    apply (isDiagonalB1_iff_effects_diag ctx).mpr
    intro k i j hij
    have hOne : shadowCompression ctx (1 : WholeMatrix) = 1 := by
      simpa only [Matrix.diagonal_one, Matrix.one_kronecker_one] using
        shadowCompression_identityTensorDiagonal ctx (fun _ => 1)
    change compressedEffect ctx.ω.matrix ctx.T k i j = 0
    rw [show compressedEffect ctx.ω.matrix ctx.T k =
        shadowCompression ctx (heisenberg ctx.T (outputProj k)) by rw [effect_eq_traceMatter]; rfl,
      reached_population_expansion]
    simp only [map_smul, map_add, hOne, reachedOrderObservable_compression ctx K f hJ,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij,
      (h i j hij).1, (h i j hij).2, smul_zero, add_zero]

private theorem compression_offdiag_of_labelBlockDiagonal (ctx : QuantumContext Qubit)
    (A : WholeMatrix)
    (hA : labelBlockDiagonal (A * (ctx.ω.matrix ⊗ₖ (1 : CMatrix Label Label))))
    (i j : Label) (hij : i ≠ j) : shadowCompression ctx A i j = 0 := by
  change (∑ p : Path, (A * (ctx.ω.matrix ⊗ₖ (1 : CMatrix Label Label))) (p,i) (p,j)) = 0
  exact Finset.sum_eq_zero fun p _ => hA (p,i) (p,j) hij

/-- Four-label comparison reduces diagonal B1 to a weighted parity
condition. The pullback need only be label-block-diagonal on the support
weighted by the input density. -/
theorem fourLabel_isDiagonalB1_of_weightedParity (ctx : QuantumContext Qubit)
    (K : CMatrix Path Path) (f : Label → ℂ) (hComm : Commute K ctx.ω.matrix)
    (hJ : reachedOrderObservable ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix Label Label)) = (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hParity : ∀ i j : Whole Label, i.2 ≠ j.2 →
      (heisenberg ctx.T parityObservable * (ctx.ω.matrix ⊗ₖ (1 : CMatrix Label Label))) i j = 0) :
    IsDiagonalB1 ctx := by
  apply (fourLabel_isDiagonalB1_iff_parity_bus_readouts ctx K f hJ).mpr
  have hBus : labelBlockDiagonal (heisenberg ctx.T busObservable *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix Label Label))) := by
    rw [← reached_parity_mul_order, Matrix.mul_assoc, hJ, hComm.eq,
      ← Matrix.one_mul (Matrix.diagonal f), Matrix.mul_kronecker_mul, ← Matrix.mul_assoc]
    exact labelBlockDiagonal_mul hParity (labelBlockDiagonal_kronecker _ _)
  intro i j hij
  exact ⟨compression_offdiag_of_labelBlockDiagonal ctx _ hParity i j hij,
    compression_offdiag_of_labelBlockDiagonal ctx _ hBus i j hij⟩

/-- The same diagonal B1 criterion can use the weighted bus pullback. -/
theorem fourLabel_isDiagonalB1_of_weightedBus (ctx : QuantumContext Qubit)
    (K : CMatrix Path Path) (f : Label → ℂ) (hComm : Commute K ctx.ω.matrix)
    (hJ : reachedOrderObservable ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix Label Label)) = (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hBus : ∀ i j : Whole Label, i.2 ≠ j.2 →
      (heisenberg ctx.T busObservable * (ctx.ω.matrix ⊗ₖ (1 : CMatrix Label Label))) i j = 0) :
    IsDiagonalB1 ctx := by
  apply fourLabel_isDiagonalB1_of_weightedParity ctx K f hComm hJ
  rw [← bus_mul_order, heisenberg_mul_unitary, Matrix.mul_assoc]
  change labelBlockDiagonal (heisenberg ctx.T busObservable *
    (reachedOrderObservable ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix Label Label))))
  rw [hJ, hComm.eq, ← Matrix.one_mul (Matrix.diagonal f),
    Matrix.mul_kronecker_mul, ← Matrix.mul_assoc]
  exact labelBlockDiagonal_mul hBus (labelBlockDiagonal_kronecker _ _)

private def signMonomial (S W : WholeMatrix) : Prop :=
  ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ S * W = ε • (W * S)

/-- A matrix either preserves the parity sectors or exchanges them. -/
def ParityMonomial (W : WholeMatrix) : Prop := signMonomial parityObservable W

/-- A matrix either preserves the bus sectors or exchanges them. -/
def BusMonomial (W : WholeMatrix) : Prop := signMonomial busObservable W

private theorem signMonomial_mul {S V W : WholeMatrix} (hV : signMonomial S V)
    (hW : signMonomial S W) : signMonomial S (V * W) := by
  obtain ⟨s,hs,hSV⟩ := hV
  obtain ⟨t,ht,hTW⟩ := hW
  refine ⟨s * t, ?_, ?_⟩
  · rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num
  · rw [← Matrix.mul_assoc, hSV, Matrix.smul_mul, Matrix.mul_assoc, hTW,
      Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc]

theorem parityMonomial_mul {V W : WholeMatrix} (hV : ParityMonomial V)
    (hW : ParityMonomial W) : ParityMonomial (V * W) :=
  signMonomial_mul hV hW

private theorem signMonomial_one (S : WholeMatrix) : signMonomial S (1 : WholeMatrix) :=
  ⟨1, Or.inl rfl, by simp⟩

private theorem weighted_diagonal_of_signMonomial (ctx : QuantumContext Qubit)
    (d : Label → ℂ)
    (h : signMonomial ((1 : CMatrix Path Path) ⊗ₖ Matrix.diagonal d) ctx.T) :
    labelBlockDiagonal (heisenberg ctx.T ((1 : CMatrix Path Path) ⊗ₖ Matrix.diagonal d) *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix Label Label))) := by
  obtain ⟨ε,_,hε⟩ := h
  have hPull : heisenberg ctx.T ((1 : CMatrix Path Path) ⊗ₖ Matrix.diagonal d) =
      ε • ((1 : CMatrix Path Path) ⊗ₖ Matrix.diagonal d) := by
    rw [heisenberg_apply, Matrix.mul_assoc, hε, Matrix.mul_smul, ← Matrix.mul_assoc,
      (ctx.hG_unit _ ctx.hT_mem).1, Matrix.one_mul]
  rw [hPull, Matrix.smul_mul]
  apply labelBlockDiagonal_smul
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  exact labelBlockDiagonal_kronecker _ _

private theorem two_plus_two_signs (d : Label → ℂ)
    (hSign : ∀ i, d i = 1 ∨ d i = -1) (hTrace : ∑ i, d i = 0)
    (hPair : d (0,0) = d (1,1) ∨ d (0,1) = d (1,0)) :
    d = fun i => d (0,0) * parityValue i := by
  have ht : d (0,0) + d (0,1) + (d (1,0) + d (1,1)) = 0 := by
    simpa [Fintype.sum_prod_type, Fin.sum_univ_two] using hTrace
  have he : d (0,1) = -d (0,0) ∧ d (1,0) = -d (0,0) ∧ d (1,1) = d (0,0) := by
    rcases hSign (0,0) with a | a <;> rcases hSign (0,1) with b | b <;>
      rcases hSign (1,0) with c | c <;> rcases hSign (1,1) with e | e <;>
      (revert ht hPair; norm_num [a,b,c,e])
  funext i
  rcases i with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> simp [parityValue, he.1, he.2.1, he.2.2]

/-- A reached factorized transport that stabilizes the matter density
must preserve or exchange the two parity sectors whenever the shadow is
strict. One nonzero visible edge already suffices. -/
theorem native_fourLabel_stabilizing_factorized_parityMonomial (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Label) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext Qubit) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word) (hStrict : ¬ IsDiagonalB1 ctx)
    (U : CMatrix Path Path) (V : CMatrix Label Label)
    (hU : U * ctx.ω.matrix * Uᴴ = ctx.ω.matrix)
    (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1) (hMem : U ⊗ₖ V ∈ ctx.G) :
    ParityMonomial (U ⊗ₖ V) := by
  obtain ⟨H,_,hNe,hSupport,hKern,hOrbit⟩ :=
    native_fourLabel_orbit_parity kappa m hB hG hBg e hOrder ctx hω hT hStrict
  let F := Matrix.diagonal parityValue
  let Y := V * F * Vᴴ
  have hComm (A : WholeMatrix) (hA : A ∈ observableSubspace ctx) :
      Commute Y (shadowCompression ctx A) := by
    let C := shadowCompression ctx A
    have hW : heisenberg (U ⊗ₖ V) A ∈ observableSubspace ctx := by
      rw [← observableSubspace_invariant ctx hMem]
      exact ⟨A,hA,rfl⟩
    have hf : Commute F (shadowCompression ctx (heisenberg (U ⊗ₖ V) A)) := by
      change F * _ = _ * F
      ext i j
      simp only [F, Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases he : (i.1 = i.2) = (j.1 = j.2)
      · simp [parityValue, he, mul_comm]
      · rw [(hOrbit _ hW).1 i j he, mul_zero, zero_mul]
    rw [shadowCompression_stabilizing_transport ctx U V hU, heisenberg_apply] at hf
    change Y * C = C * Y
    calc
      _ = V * (F * (Vᴴ * C * V)) * Vᴴ := by
        simp only [Y, Matrix.mul_assoc, hV.2, Matrix.mul_one]
      _ = V * ((Vᴴ * C * V) * F) * Vᴴ := congrArg (fun X => V * X * Vᴴ) hf.eq
      _ = _ := by
        simp only [Y, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc V Vᴴ, hV.2, Matrix.one_mul]
  have hDiag (d : Label → ℂ) : Commute Y (Matrix.diagonal d) := by
    simpa only [shadowCompression_identityTensorDiagonal] using
      hComm _ (identityTensorDiagonal_mem ctx d)
  let d : Label → ℂ := fun i => Y i i
  have hY : Y = Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [d]
    · rw [Matrix.diagonal_apply_ne _ hij]
      have hh := congrFun (congrFun (hDiag (fun k => if k = i then 1 else 0)).eq i) j
      simpa [Matrix.mul_diagonal, Matrix.diagonal_mul, Ne.symm hij] using hh.symm
  have hSquareF : F * F = 1 := by
    change Matrix.diagonal parityValue * Matrix.diagonal parityValue = 1
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    by_cases h : i.1 = i.2 <;> simp [parityValue, h]
  have hTraceF : F.trace = 0 := by
    simp [F, Matrix.trace, parityValue, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hSquareY : Y * Y = 1 := by
    simp only [Y, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, hV.1, Matrix.one_mul, ← Matrix.mul_assoc F F,
      hSquareF, Matrix.one_mul, hV.2]
  have hSign (i : Label) : d i = 1 ∨ d i = -1 := by
    rw [hY, Matrix.diagonal_mul_diagonal] at hSquareY
    have he := congrFun (congrFun hSquareY i) i
    exact sq_eq_one_iff.mp (by simpa [pow_two] using he)
  have hTrace : ∑ i, d i = 0 := by
    have h : Y.trace = F.trace := by
      simp only [Y]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV.1, Matrix.one_mul]
    rw [hY, hTraceF] at h
    simpa [Matrix.trace] using h
  have hDiagH (i : Label) : H i i = 0 := by
    by_contra hn
    exact (hSupport i i hn).1 rfl
  obtain ⟨A,hA,hAH⟩ : H ∈ (observableSubspace ctx).map (shadowCompression ctx) :=
    (shadowCompression_image_iff ctx hStrict H hDiagH hNe hKern H).mpr ⟨0,1,by simp⟩
  have hDH : Commute (Matrix.diagonal d) H := by
    simpa only [hY, hAH] using hComm A hA
  obtain ⟨i,j,hij⟩ : ∃ i j, H i j ≠ 0 := by
    by_contra! hn
    exact hNe (Matrix.ext hn)
  have hPair : d (0,0) = d (1,1) ∨ d (0,1) = d (1,0) := by
    have hd := diagonal_commute_entry hDH hij
    obtain ⟨ho,hb⟩ := hSupport i j hij
    rcases i with ⟨a,b⟩
    rcases j with ⟨c,k⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases k <;>
      first | exact (ho rfl).elim | exact (hb rfl).elim |
        exact Or.inl hd | exact Or.inl hd.symm | exact Or.inr hd | exact Or.inr hd.symm
  let ε := d (0,0)
  have hE : Y = ε • F := by
    have he := two_plus_two_signs d hSign hTrace hPair
    rw [hY, he]
    change Matrix.diagonal (ε • parityValue) = _
    rw [Matrix.diagonal_smul]
  have hVIntertwine : F * V = ε • (V * F) := by
    have h : V * F = ε • (F * V) := by
      simpa only [Y, Matrix.mul_assoc, hV.1, Matrix.mul_one, Matrix.smul_mul] using
        congrArg (· * V) hE
    rcases hSign (0,0) with hp | hm
    · rw [show ε = 1 from hp] at h ⊢
      simpa only [one_smul] using h.symm
    · rw [show ε = -1 from hm] at h ⊢
      simpa using (congrArg Neg.neg h).symm
  refine ⟨ε,hSign _,?_⟩
  change ((1 : CMatrix Path Path) ⊗ₖ F) * (U ⊗ₖ V) =
    ε • ((U ⊗ₖ V) * ((1 : CMatrix Path Path) ⊗ₖ F))
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, hVIntertwine, Matrix.kronecker_smul]

/-- A parity-monomial terminal cannot realize a strict four-label shadow,
even when the native word contains intermediate letters that mix sectors. -/
theorem native_fourLabel_isDiagonalB1_of_parityMonomial (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Label) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext Qubit) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word) (hParity : ParityMonomial ctx.T) :
    IsDiagonalB1 ctx := by
  obtain ⟨f,_,rfl,_,_,_,_,_,_,_,K,hCmp,_,_,hComm,_⟩ :=
    native_reached_comparison_sign kappa m hB hG hBg e hOrder ctx hω hT 0 (Submodule.zero_mem _)
  exact fourLabel_isDiagonalB1_of_weightedParity ctx K f hComm hCmp
    (weighted_diagonal_of_signMonomial ctx parityValue hParity)

/-- A bus-monomial terminal also forces diagonal B1. It can mix the
parity sectors, since the bus partition is a different cross-order partition. -/
theorem native_fourLabel_isDiagonalB1_of_busMonomial (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Label) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext Qubit) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word) (hBus : BusMonomial ctx.T) :
    IsDiagonalB1 ctx := by
  obtain ⟨f,_,rfl,_,_,_,_,_,_,_,K,hCmp,_,_,hComm,_⟩ :=
    native_reached_comparison_sign kappa m hB hG hBg e hOrder ctx hω hT 0 (Submodule.zero_mem _)
  exact fourLabel_isDiagonalB1_of_weightedBus ctx K f hComm hCmp
    (weighted_diagonal_of_signMonomial ctx _ hBus)

private theorem reindexedCircuit_signMonomial (m : Model) (S : WholeMatrix)
    (e : Fin m.core.mediatorSize ≃ Label) (word : List (Fin m.core.primitiveCount))
    (hLetters : ∀ c ∈ word, signMonomial S (reindexedCircuit m e [c])) :
    signMonomial S (reindexedCircuit m e word) := by
  induction word with
  | nil => rw [reindexedCircuit_nil]; exact signMonomial_one S
  | cons c w ih =>
    rw [show c :: w = [c] ++ w from rfl, reindexedCircuit_append]
    exact signMonomial_mul (ih fun k hk => hLetters k (List.mem_cons_of_mem c hk))
      (hLetters c List.mem_cons_self)

/-- A word of parity-monomial letters has diagonal B1 at arbitrary depth. -/
theorem native_fourLabel_isDiagonalB1_of_parityMonomialAlphabet (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Label) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext Qubit) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (hLetters : ∀ c ∈ m.core.word, ParityMonomial (reindexedCircuit m e [c])) :
    IsDiagonalB1 ctx := by
  apply native_fourLabel_isDiagonalB1_of_parityMonomial kappa m hB hG hBg e hOrder ctx hω hT
  rw [hT]
  exact reindexedCircuit_signMonomial m parityObservable e _ hLetters

/-- A word of bus-monomial letters has diagonal B1 at arbitrary depth. -/
theorem native_fourLabel_isDiagonalB1_of_busMonomialAlphabet (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Label) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext Qubit) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (hLetters : ∀ c ∈ m.core.word, BusMonomial (reindexedCircuit m e [c])) :
    IsDiagonalB1 ctx := by
  apply native_fourLabel_isDiagonalB1_of_busMonomial kappa m hB hG hBg e hOrder ctx hω hT
  rw [hT]
  exact reindexedCircuit_signMonomial m busObservable e _ hLetters

/-- A strict model with a non-PPT matter output needs non-product
letters at both sites and letters outside each of the three monomial classes.
The existential witnesses are allowed to coincide. -/
theorem native_fourLabel_nonPPT_strict_alphabet (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Label) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext Qubit) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word) (hStrict : ¬ IsDiagonalB1 ctx)
    (hNPT : ¬ (Classification.partialTranspose
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix).PosSemidef) :
    (∃ c ∈ m.core.word, m.core.alphabet.lab c = .a ∧
      ¬ SiteMediatorProduct (m.core.alphabet.operation c)) ∧
    (∃ c ∈ m.core.word, m.core.alphabet.lab c = .b ∧
      ¬ SiteMediatorProduct (m.core.alphabet.operation c)) ∧
    (∃ c ∈ m.core.word, ¬ LabelMonomialProduct (reindexedCircuit m e [c])) ∧
    (∃ c ∈ m.core.word, ¬ ParityMonomial (reindexedCircuit m e [c])) ∧
    (∃ c ∈ m.core.word, ¬ BusMonomial (reindexedCircuit m e [c])) := by
  classical
  obtain ⟨hA,hB'⟩ := quantum_model_nonPPT_has_both_nonproduct_letters kappa m hB hG hNPT
  refine ⟨hA,hB',?_,?_,?_⟩
  · by_contra! hLetters
    exact hStrict (native_labelMonomialAlphabet_isDiagonalB1 m e ctx hT hLetters)
  · by_contra! hLetters
    exact hStrict
      (native_fourLabel_isDiagonalB1_of_parityMonomialAlphabet kappa m hB hG hBg e hOrder
        ctx hω hT hLetters)
  · by_contra! hLetters
    exact hStrict
      (native_fourLabel_isDiagonalB1_of_busMonomialAlphabet kappa m hB hG hBg e hOrder
        ctx hω hT hLetters)

/-- Matter-weighted compression without trace normalization. -/
def fourLabelCompression (w : CMatrix Path Path) (A : WholeMatrix) : CMatrix Label Label :=
  traceMatter (A * (w ⊗ₖ (1 : CMatrix Label Label)))

private theorem fourLabelCompression_add (u v : CMatrix Path Path) (A : WholeMatrix) :
    fourLabelCompression (u + v) A = fourLabelCompression u A + fourLabelCompression v A := by
  ext i j
  simp [fourLabelCompression, traceMatter, Matrix.add_kronecker, Matrix.mul_add,
    Finset.sum_add_distrib]

private theorem fourLabelCompression_sub (u v : CMatrix Path Path) (A : WholeMatrix) :
    fourLabelCompression (u - v) A = fourLabelCompression u A - fourLabelCompression v A := by
  have h : (u - v) ⊗ₖ (1 : CMatrix Label Label) =
      u ⊗ₖ (1 : CMatrix Label Label) - v ⊗ₖ (1 : CMatrix Label Label) := by
    ext i j
    simp [Matrix.kroneckerMap_apply, sub_mul]
  ext i j
  simp [fourLabelCompression, traceMatter, h, Matrix.mul_sub, Finset.sum_sub_distrib]

private theorem fourLabelCompression_smul (s : ℂ) (w : CMatrix Path Path) (A : WholeMatrix) :
    fourLabelCompression (s • w) A = s • fourLabelCompression w A := by
  ext i j
  simp [fourLabelCompression, traceMatter, Matrix.smul_kronecker, Finset.mul_sum]

/-- The unnormalized matter component for sign `s`. The positivity and
support identities use `s = 1` or `s = -1`. -/
def comparisonComponent (w K : CMatrix Path Path) (s : ℂ) : CMatrix Path Path :=
  (2 : ℂ)⁻¹ • (w + s • (K * w))

/-- Signed components are positive, including for a singular input.
The support equation is an exact left-eigenspace condition. -/
theorem comparisonComponent_posSemidef_and_eigen {w K : CMatrix Path Path}
    (hw : w.PosSemidef) (hK : K.IsHermitian) (hComm : Commute K w)
    (hSq : K * K * w = w) (s : ℂ) (hs : s = 1 ∨ s = -1) :
    (comparisonComponent w K s).PosSemidef ∧
    K * comparisonComponent w K s = s • comparisonComponent w K s := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> simp
  have hstar : star s = s := by rcases hs with rfl | rfl <;> simp
  have hKWK : K * w * K = w := by
    rw [Matrix.mul_assoc, ← hComm.eq, ← Matrix.mul_assoc, hSq]
  have hWKK : w * K * K = w := by rw [← hComm.eq, hKWK]
  let E : CMatrix Path Path := (2 : ℂ)⁻¹ • (1 + s • K)
  have hE : Eᴴ = E := by
    simp [E, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hK.eq, hstar]
  have hsand : E * w * Eᴴ = comparisonComponent w K s := by
    rw [hE]
    simp only [E, comparisonComponent, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul,
      hComm.eq, hWKK]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (w i j / 4) * hs2
  refine ⟨hsand ▸ hw.mul_mul_conjTranspose_same E, ?_⟩
  simp only [comparisonComponent, Matrix.mul_smul, Matrix.mul_add, ← Matrix.mul_assoc K K w,
    hSq, smul_add, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination -(K * w) i j / 2 * hs2

/-- The two signed measures recover both the source and its weighted sign. -/
theorem comparisonComponent_sum_sub (w K : CMatrix Path Path) :
    comparisonComponent w K 1 + comparisonComponent w K (-1) = w ∧
    comparisonComponent w K 1 - comparisonComponent w K (-1) = K * w := by
  constructor <;> ext i j <;>
    simp only [comparisonComponent, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul] <;> ring

private theorem traceMatter_mul_labelDiagonal (A : WholeMatrix) (f : Label → ℂ) (i j : Label) :
    traceMatter (A * ((1 : CMatrix Path Path) ⊗ₖ Matrix.diagonal f)) i j =
      traceMatter A i j * f j := by
  have h : (1 : CMatrix Path Path) ⊗ₖ Matrix.diagonal f =
      Matrix.diagonal (fun x : Whole Label => f x.2) := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
    simp
  rw [h]
  simp [traceMatter, Matrix.mul_diagonal, Finset.sum_mul]

/-- Right multiplication by the comparison changes the weight to `Kω`
and multiplies the compressed column by its mediator sign. -/
theorem fourLabel_comparison_compression (ctx : QuantumContext Qubit)
    (K : CMatrix Path Path) (ε : ℂ)
    (hJ : reachedOrderObservable ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix Label Label)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal (fun i => ε * parityValue i))
    (A : WholeMatrix) (i j : Label) :
    shadowCompression ctx (A * reachedOrderObservable ctx) i j =
      fourLabelCompression (K * ctx.ω.matrix) A i j * (ε * parityValue j) := by
  change traceMatter ((A * reachedOrderObservable ctx) *
    (ctx.ω.matrix ⊗ₖ (1 : CMatrix Label Label))) i j = _
  rw [Matrix.mul_assoc, hJ, ← Matrix.mul_one (K * ctx.ω.matrix),
    ← Matrix.one_mul (Matrix.diagonal (fun i => ε * parityValue i)), Matrix.mul_kronecker_mul,
    ← Matrix.mul_assoc, traceMatter_mul_labelDiagonal, Matrix.mul_one]
  rfl

/-- The two signed compression identities are valid for every whole-space
matrix. Orbit membership is only needed when using the ratio lock. -/
theorem fourLabel_splitK_compressions (ctx : QuantumContext Qubit)
    (K : CMatrix Path Path) (ε : ℂ)
    (hJ : reachedOrderObservable ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix Label Label)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal (fun i => ε * parityValue i))
    (A : WholeMatrix) :
    let p := fourLabelCompression (comparisonComponent ctx.ω.matrix K 1) A
    let n := fourLabelCompression (comparisonComponent ctx.ω.matrix K (-1)) A
    shadowCompression ctx A = p + n ∧
      shadowCompression ctx (A * reachedOrderObservable ctx) =
        ε • ((p - n) * Matrix.diagonal parityValue) := by
  dsimp only
  obtain ⟨hSum,hSub⟩ := comparisonComponent_sum_sub ctx.ω.matrix K
  constructor
  · change fourLabelCompression ctx.ω.matrix A = _
    rw [← fourLabelCompression_add, hSum]
  · ext i j
    rw [fourLabel_comparison_compression ctx K ε hJ, ← fourLabelCompression_sub, hSub]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal]
    ring

private theorem fourLabel_orbit_ratio_of_kernel (ctx : QuantumContext Qubit)
    (H : CMatrix Label Label) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {A : WholeMatrix} (hA : A ∈ observableSubspace ctx) :
    shadowCompression ctx A (0,0) (1,1) * H (0,1) (1,0) =
      shadowCompression ctx A (0,1) (1,0) * H (0,0) (1,1) := by
  obtain ⟨d,c,h⟩ := shadowCompression_diagonal_add ctx H hDiag hNe hKern hA
  rw [h]
  simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ (by decide : ((0,0) : Label) ≠ (1,1)),
    Matrix.diagonal_apply_ne _ (by decide : ((0,1) : Label) ≠ (1,0)), zero_add,
    Matrix.smul_apply, smul_eq_mul]
  ring

/-- The plus sign on one input edge pairs with the minus sign on the
other. Both premises certify membership in the linear observable orbit. -/
theorem fourLabel_splitK_cross_lock (ctx : QuantumContext Qubit)
    (K : CMatrix Path Path) (ε : ℂ) (hε : ε ≠ 0)
    (hJ : reachedOrderObservable ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix Label Label)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal (fun i => ε * parityValue i))
    (H : CMatrix Label Label) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (A : WholeMatrix) (hA : A ∈ observableSubspace ctx)
    (hAJ : A * reachedOrderObservable ctx ∈ observableSubspace ctx) :
    let p := fourLabelCompression (comparisonComponent ctx.ω.matrix K 1) A
    let n := fourLabelCompression (comparisonComponent ctx.ω.matrix K (-1)) A
    p (0,0) (1,1) * H (0,1) (1,0) = n (0,1) (1,0) * H (0,0) (1,1) ∧
    n (0,0) (1,1) * H (0,1) (1,0) = p (0,1) (1,0) * H (0,0) (1,1) := by
  have ha := fourLabel_orbit_ratio_of_kernel ctx H hDiag hNe hKern hA
  have hj := fourLabel_orbit_ratio_of_kernel ctx H hDiag hNe hKern hAJ
  obtain ⟨hAdd,hDiff⟩ := fourLabel_splitK_compressions ctx K ε hJ A
  rw [hAdd] at ha
  rw [hDiff] at hj
  simp only [Matrix.add_apply] at ha
  simp [Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, Matrix.sub_apply, parityValue] at hj
  let p := fourLabelCompression (comparisonComponent ctx.ω.matrix K 1) A
  let n := fourLabelCompression (comparisonComponent ctx.ω.matrix K (-1)) A
  have hdiff : (p (0,0) (1,1) - n (0,0) (1,1)) * H (0,1) (1,0) =
      (n (0,1) (1,0) - p (0,1) (1,0)) * H (0,0) (1,1) := by
    apply mul_left_cancel₀ hε
    dsimp only [p,n]
    linear_combination hj
  dsimp only [p,n] at hdiff
  constructor
  · linear_combination (ha + hdiff) / 2
  · linear_combination (ha - hdiff) / 2

/-- A vanishing total and signed readout at a label entry implies separate
vanishing of both matter-sign contributions. -/
theorem fourLabel_splitK_zero_at_entry (ctx : QuantumContext Qubit)
    (K : CMatrix Path Path) (ε : ℂ) (hε : ε ≠ 0)
    (hJ : reachedOrderObservable ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix Label Label)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal (fun i => ε * parityValue i))
    (A : WholeMatrix) (i j : Label)
    (ha : shadowCompression ctx A i j = 0)
    (hj : shadowCompression ctx (A * reachedOrderObservable ctx) i j = 0) :
    fourLabelCompression (comparisonComponent ctx.ω.matrix K 1) A i j = 0 ∧
    fourLabelCompression (comparisonComponent ctx.ω.matrix K (-1)) A i j = 0 := by
  obtain ⟨hAdd,hDiff⟩ := fourLabel_splitK_compressions ctx K ε hJ A
  rw [hAdd, Matrix.add_apply] at ha
  rw [hDiff, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, Matrix.sub_apply] at hj
  have hn : parityValue j ≠ 0 := by by_cases h : j.1 = j.2 <;> simp [parityValue, h]
  have hd := (mul_eq_zero.mp ((mul_eq_zero.mp hj).resolve_left hε)).resolve_right hn
  exact ⟨by linear_combination (ha + hd) / 2, by linear_combination (ha - hd) / 2⟩

private theorem fourLabel_orbit_diagonal_of_edge_zero (ctx : QuantumContext Qubit)
    (H : CMatrix Label Label) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {A : WholeMatrix} (hA : A ∈ observableSubspace ctx) {i j : Label}
    (hij : i ≠ j) (hH : H i j ≠ 0) (hz : shadowCompression ctx A i j = 0) :
    ∀ a b, a ≠ b → shadowCompression ctx A a b = 0 := by
  obtain ⟨d,c,h⟩ := shadowCompression_diagonal_add ctx H hDiag hNe hKern hA
  have he : c * H i j = 0 := by simpa [h, Matrix.diagonal_apply_ne _ hij] using hz
  have hc := (mul_eq_zero.mp he).resolve_right hH
  intro a b hab
  simp [h, hc, Matrix.diagonal_apply_ne _ hab]

private theorem reached_parity_bus_mem (ctx : QuantumContext Qubit) :
    heisenberg ctx.T parityObservable ∈ observableSubspace ctx ∧
    heisenberg ctx.T busObservable ∈ observableSubspace ctx :=
  ⟨diagonalObservable_mem ctx ctx.hT_mem _, diagonalObservable_mem ctx ctx.hT_mem _⟩

/-- A uniform weighted comparison flips the ratio between two active
edges when the parity pullback is multiplied by `J`. -/
theorem fourLabel_twoEdge_scalarK_isDiagonalB1 (ctx : QuantumContext Qubit)
    (K : CMatrix Path Path) (ε s : ℂ) (hε : ε ≠ 0) (hs : s ≠ 0)
    (hScalar : K * ctx.ω.matrix = s • ctx.ω.matrix)
    (hJ : reachedOrderObservable ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix Label Label)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal (fun i => ε * parityValue i))
    (H : CMatrix Label Label) (hDiag : ∀ i, H i i = 0)
    (hp : H (0,0) (1,1) ≠ 0) (hn : H (0,1) (1,0) ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    IsDiagonalB1 ctx := by
  have hNe : H ≠ 0 := fun h => hp (by rw [h]; rfl)
  let P := heisenberg ctx.T parityObservable
  let Q := heisenberg ctx.T busObservable
  have hPQ : P * reachedOrderObservable ctx = Q := reached_parity_mul_order ctx
  obtain ⟨hP,hQ⟩ := reached_parity_bus_mem ctx
  have hEntry (i j : Label) :
      shadowCompression ctx Q i j = s * shadowCompression ctx P i j * (ε * parityValue j) := by
    rw [← hPQ, fourLabel_comparison_compression ctx K ε hJ, hScalar,
      fourLabelCompression_smul, Matrix.smul_apply, smul_eq_mul]
    rfl
  have ha := fourLabel_orbit_ratio_of_kernel ctx H hDiag hNe hKern hP
  have hb := fourLabel_orbit_ratio_of_kernel ctx H hDiag hNe hKern hQ
  change shadowCompression ctx Q (0,0) (1,1) * H (0,1) (1,0) =
    shadowCompression ctx Q (0,1) (1,0) * H (0,0) (1,1) at hb
  rw [hEntry, hEntry] at hb
  simp [parityValue] at hb
  have hz : shadowCompression ctx P (0,0) (1,1) = 0 := by
    have hprod : (2 * s * ε * H (0,1) (1,0)) *
        shadowCompression ctx P (0,0) (1,1) = 0 := by
      linear_combination hb + s * ε * ha
    exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) hs) hε) hn)
  have hqz : shadowCompression ctx Q (0,0) (1,1) = 0 := by rw [hEntry, hz]; ring
  apply (fourLabel_isDiagonalB1_iff_parity_bus_readouts ctx K _ hJ).mpr
  intro i j hij
  exact ⟨fourLabel_orbit_diagonal_of_edge_zero ctx H hDiag hNe hKern hP (by decide) hp hz i j hij,
    fourLabel_orbit_diagonal_of_edge_zero ctx H hDiag hNe hKern hQ (by decide) hp hqz i j hij⟩

/-- A genuinely strict shadow with scalar weighted sign has at most one
active edge. Its direction is nonzero, so exactly one pair is active. -/
theorem fourLabel_singleEdge_of_scalarK (ctx : QuantumContext Qubit)
    (hStrict : ¬ IsDiagonalB1 ctx) (K : CMatrix Path Path) (ε : ℂ) (hε : ε ≠ 0)
    (hScalar : K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix)
    (hJ : reachedOrderObservable ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix Label Label)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal (fun i => ε * parityValue i))
    (H : CMatrix Label Label) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    H (0,0) (1,1) = 0 ∨ H (0,1) (1,0) = 0 := by
  by_contra! hn
  rcases hScalar with hp | hm
  · exact hStrict (fourLabel_twoEdge_scalarK_isDiagonalB1 ctx K ε 1 hε one_ne_zero
      (by simpa using hp) hJ H hDiag hn.1 hn.2 hKern)
  · exact hStrict (fourLabel_twoEdge_scalarK_isDiagonalB1 ctx K ε (-1) hε (by norm_num)
      (by simpa using hm) hJ H hDiag hn.1 hn.2 hKern)

/-- Two visible edges at strict B2 require both matter signs to have
nonzero weight. This also applies to singular sources. -/
theorem fourLabel_twoEdge_nonzero_comparisonComponents (ctx : QuantumContext Qubit)
    (hStrict : ¬ IsDiagonalB1 ctx) (K : CMatrix Path Path) (ε : ℂ) (hε : ε ≠ 0)
    (hJ : reachedOrderObservable ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix Label Label)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal (fun i => ε * parityValue i))
    (H : CMatrix Label Label) (hDiag : ∀ i, H i i = 0)
    (hp : H (0,0) (1,1) ≠ 0) (hn : H (0,1) (1,0) ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    comparisonComponent ctx.ω.matrix K 1 ≠ 0 ∧
      comparisonComponent ctx.ω.matrix K (-1) ≠ 0 := by
  have hNon (hScalar : K * ctx.ω.matrix = ctx.ω.matrix ∨
      K * ctx.ω.matrix = -ctx.ω.matrix) : False :=
    (fourLabel_singleEdge_of_scalarK ctx hStrict K ε hε hScalar hJ H hDiag hKern).elim hp hn
  obtain ⟨hSum,hSub⟩ := comparisonComponent_sum_sub ctx.ω.matrix K
  constructor <;> intro hz <;> rw [hz] at hSum hSub
  · rw [zero_add] at hSum
    rw [zero_sub, hSum] at hSub
    exact hNon (Or.inr hSub.symm)
  · rw [add_zero] at hSum
    rw [sub_zero, hSum] at hSub
    exact hNon (Or.inl hSub.symm)

/-- A trace-one flat source satisfying `ω² = ω/2` has the same
single-edge restriction under the native comparison. -/
theorem fourLabel_singleEdge_of_flat (ctx : QuantumContext Qubit)
    (hStrict : ¬ IsDiagonalB1 ctx) (K : CMatrix Path Path) (ε : ℂ) (hε : ε ≠ 0)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix) (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hFlat : ctx.ω.matrix * ctx.ω.matrix = (1 / 2 : ℂ) • ctx.ω.matrix)
    (hJ : reachedOrderObservable ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix Label Label)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal (fun i => ε * parityValue i))
    (H : CMatrix Label Label) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    H (0,0) (1,1) = 0 ∨ H (0,1) (1,0) = 0 :=
  fourLabel_singleEdge_of_scalarK ctx hStrict K ε hε
    (HeadlineShadowGQuantumB2NativePairsMixed.ctx_flat_rank_two_comparison_uniform
      ctx hFlat K _ hK hComm hSq hJ hStrict)
    hJ H hDiag hKern

/-- Reached diagonal mediator probes stay in the observable orbit after
right multiplication by reached order. -/
theorem fourLabel_reached_diagonal_probe_pair (ctx : QuantumContext Qubit) (d : Label → ℂ) :
    let A := heisenberg ctx.T ((1 : CMatrix Path Path) ⊗ₖ Matrix.diagonal d)
    A ∈ observableSubspace ctx ∧ A * reachedOrderObservable ctx ∈ observableSubspace ctx := by
  dsimp only
  refine ⟨diagonalObservable_mem ctx ctx.hT_mem d, ?_⟩
  change heisenberg ctx.T ((1 : CMatrix Path Path) ⊗ₖ Matrix.diagonal d) *
    heisenberg ctx.T orderObservable ∈ _
  rw [← heisenberg_mul_unitary, ← Matrix.mul_kronecker_mul, Matrix.mul_one, orderProj_sub,
    Matrix.diagonal_mul_diagonal]
  exact diagonalObservable_mem ctx ctx.hT_mem _

/-- Clock branch differences give an explicit part of the matter-observable
family for which both reached products belong to the observable orbit. -/
theorem fourLabel_reached_clockDifference_probe_pair (ctx : QuantumContext Qubit)
    (O : CMatrix Path Path) :
    let X := (ctx.LA 0 ⊗ₖ ctx.LB 0)ᴴ * O * (ctx.LA 0 ⊗ₖ ctx.LB 0) -
      (ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ * O * (ctx.LA 1 ⊗ₖ ctx.LB 1)
    let A := heisenberg ctx.T (X ⊗ₖ (1 : CMatrix Label Label))
    A ∈ observableSubspace ctx ∧ A * reachedOrderObservable ctx ∈ observableSubspace ctx := by
  intro X A
  refine ⟨matterObservable_mem ctx ctx.hT_mem X, ?_⟩
  change heisenberg ctx.T (X ⊗ₖ (1 : CMatrix Label Label)) *
    heisenberg ctx.T orderObservable ∈ _
  rw [← heisenberg_mul_unitary, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have h (c : Qubit) : heisenberg ctx.T (X ⊗ₖ orderProj c) ∈ observableSubspace ctx := by
    rw [← observableSubspace_invariant ctx ctx.hT_mem]
    exact ⟨_, temporalBranchDifference_mem ctx O c, rfl⟩
  have he : X ⊗ₖ (orderProj 0 - orderProj 1 : CMatrix Label Label) =
      X ⊗ₖ orderProj 0 - X ⊗ₖ orderProj 1 := by
    ext i j
    simp [Matrix.kroneckerMap_apply, mul_sub]
  rw [he, map_sub]
  exact (observableSubspace ctx).sub_mem (h 0) (h 1)

/-- For two active edges, a single matter sign whose reached parity
compression vanishes on both edges suffices to collapse the shadow. -/
theorem fourLabel_twoEdge_isDiagonalB1_of_one_sign_parity_zero (ctx : QuantumContext Qubit)
    (K : CMatrix Path Path) (ε : ℂ) (hε : ε ≠ 0)
    (hJ : reachedOrderObservable ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix Label Label)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal (fun i => ε * parityValue i))
    (H : CMatrix Label Label) (hDiag : ∀ i, H i i = 0)
    (hp : H (0,0) (1,1) ≠ 0) (hn : H (0,1) (1,0) ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (s : ℂ) (hs : s = 1 ∨ s = -1)
    (hZero :
      let C := fourLabelCompression (comparisonComponent ctx.ω.matrix K s)
        (heisenberg ctx.T parityObservable)
      C (0,0) (1,1) = 0 ∧ C (0,1) (1,0) = 0) :
    IsDiagonalB1 ctx := by
  have hNe : H ≠ 0 := fun h => hp (by rw [h]; rfl)
  let P := heisenberg ctx.T parityObservable
  let Q := heisenberg ctx.T busObservable
  let p := fourLabelCompression (comparisonComponent ctx.ω.matrix K 1) P
  let n := fourLabelCompression (comparisonComponent ctx.ω.matrix K (-1)) P
  have hPQ : P * reachedOrderObservable ctx = Q := reached_parity_mul_order ctx
  obtain ⟨hP,hQ⟩ := reached_parity_bus_mem ctx
  obtain ⟨h₁,h₂⟩ := fourLabel_splitK_cross_lock ctx K ε hε hJ H hDiag hNe hKern P hP
    (by rw [hPQ]; exact hQ)
  change p (0,0) (1,1) * _ = n (0,1) (1,0) * _ at h₁
  change n (0,0) (1,1) * _ = p (0,1) (1,0) * _ at h₂
  have hz : p (0,0) (1,1) = 0 ∧ n (0,0) (1,1) = 0 := by
    rcases hs with rfl | rfl
    · change p (0,0) (1,1) = 0 ∧ p (0,1) (1,0) = 0 at hZero
      exact ⟨hZero.1, (mul_eq_zero.mp (by simpa [hZero.2] using h₂)).resolve_right hn⟩
    · change n (0,0) (1,1) = 0 ∧ n (0,1) (1,0) = 0 at hZero
      exact ⟨(mul_eq_zero.mp (by simpa [hZero.2] using h₁)).resolve_right hn, hZero.1⟩
  obtain ⟨hAdd,hDiff⟩ := fourLabel_splitK_compressions ctx K ε hJ P
  change shadowCompression ctx P = p + n at hAdd
  change shadowCompression ctx (P * reachedOrderObservable ctx) =
    ε • ((p - n) * Matrix.diagonal parityValue) at hDiff
  have hzp : shadowCompression ctx P (0,0) (1,1) = 0 := by
    simp [hAdd, hz.1, hz.2]
  have hzq : shadowCompression ctx Q (0,0) (1,1) = 0 := by
    rw [← hPQ, hDiff]
    simp [Matrix.mul_diagonal, Matrix.sub_apply, hz.1, hz.2]
  apply (fourLabel_isDiagonalB1_iff_parity_bus_readouts ctx K _ hJ).mpr
  intro i j hij
  exact ⟨fourLabel_orbit_diagonal_of_edge_zero ctx H hDiag hNe hKern hP (by decide) hp hzp i j hij,
    fourLabel_orbit_diagonal_of_edge_zero ctx H hDiag hNe hKern hQ (by decide) hp hzq i j hij⟩

private theorem orderValue_injective : Function.Injective orderValue := by
  intro a b h
  fin_cases a <;> fin_cases b <;> (revert h; norm_num [orderValue])

private theorem outputProj_diagonal (k : Label) :
    outputProj k = (1 : CMatrix Path Path) ⊗ₖ
      Matrix.diagonal (fun r : Label => if r = k then (1 : ℂ) else 0) := by
  unfold outputProj
  congr 1
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hi : i = k <;> simp [Matrix.single_apply, hi, eq_comm]
  · simp [Matrix.diagonal_apply_ne _ hij,
      show ¬ (k = i ∧ k = j) from fun h => hij (h.1.symm.trans h.2)]

private theorem twoArm_pullback
    (E : Qubit → CMatrix Path Path)
    (hHerm : ∀ a, (E a).IsHermitian)
    (hOrth : ∀ a b, E a * E b = if a = b then E a else 0)
    (V : Qubit → CMatrix Label Label) (M : CMatrix Label Label) :
    heisenberg (E 0 ⊗ₖ V 0 + E 1 ⊗ₖ V 1) ((1 : CMatrix Path Path) ⊗ₖ M) =
      E 0 ⊗ₖ heisenberg (V 0) M + E 1 ⊗ₖ heisenberg (V 1) M := by
  have h0 : E 0 * E 0 = E 0 := by simpa using hOrth 0 0
  have h1 : E 1 * E 1 = E 1 := by simpa using hOrth 1 1
  have h01 : E 0 * E 1 = 0 := by simpa using hOrth 0 1
  have h10 : E 1 * E 0 = 0 := by simpa using hOrth 1 0
  simp only [heisenberg_apply, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
    (hHerm 0).eq, (hHerm 1).eq, Matrix.add_mul, Matrix.mul_add,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, h0, h1, h01, h10,
    Matrix.zero_kronecker, add_zero, zero_add]

private theorem twoArm_label_entry (ctx : QuantumContext Qubit)
    (E : Qubit → CMatrix Path Path)
    (hHerm : ∀ a, (E a).IsHermitian)
    (hOrth : ∀ a b, E a * E b = if a = b then E a else 0)
    (V : Qubit → CMatrix Label Label) (k i j : Label) :
    shadowCompression ctx
      (heisenberg (E 0 ⊗ₖ V 0 + E 1 ⊗ₖ V 1) (outputProj k)) i j =
      ∑ a : Qubit, (E a * ctx.ω.matrix).trace * (star (V a k i) * V a k j) := by
  rw [outputProj_diagonal, twoArm_pullback E hHerm hOrth, map_add,
    shadowCompression_kronecker, shadowCompression_kronecker]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, heisenberg_label_entry,
    Fin.sum_univ_two]

/-- A two-arm terminal controlled by orthogonal matter projections has
diagonal B1 when its arms route each input label to opposite output
orders. The projections may be in an entangled matter basis.
The inverse population at a same-order pair isolates the sole arm
that can contribute to that pair. -/
theorem native_fourLabel_twoArm_routing_isDiagonalB1 (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Label) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext Qubit) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (E : Qubit → CMatrix Path Path) (hHerm : ∀ a, (E a).IsHermitian)
    (hOrth : ∀ a b, E a * E b = if a = b then E a else 0)
    (V : Qubit → CMatrix Label Label) (hV : ∀ a, (V a)ᴴ * V a = 1)
    (hArms : ctx.T = E 0 ⊗ₖ V 0 + E 1 ⊗ₖ V 1)
    (f : Label → ℂ) (hf : ∀ k, f k ≠ 0)
    (hRoute : ∀ a, (E a * ctx.ω.matrix).trace ≠ 0 →
      ∀ i k, V a i k ≠ 0 → orderValue i.1 = orderValue a * f k) :
    IsDiagonalB1 ctx := by
  let w (a : Qubit) := (E a * ctx.ω.matrix).trace
  have hAdj : ctx.Tᴴ = E 0 ⊗ₖ (V 0)ᴴ + E 1 ⊗ₖ (V 1)ᴴ := by
    rw [hArms, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, (hHerm 0).eq, (hHerm 1).eq]
  have hInv (k i j : Label) (hij : i ≠ j) (hOrd : i.1 = j.1) :
      ∑ a : Qubit, w a * (V a i k * star (V a j k)) = 0 := by
    have hKer := native_same_order_unit_in_kernel kappa m hB hG hBg e hOrder
      ctx hω hT i j hij hOrd
    have hz := (ctx.hAnn _ (ctx.hG_adj _ ctx.hT_mem) _ hKer).2 k
    rw [trace_mul_unit, effect_eq_traceMatter] at hz
    change shadowCompression ctx (heisenberg ctx.Tᴴ (outputProj k)) i j = 0 at hz
    rw [hAdj, twoArm_label_entry ctx E hHerm hOrth (fun a => (V a)ᴴ)] at hz
    simpa only [w, Matrix.conjTranspose_apply, star_star] using hz
  have hCol (a : Qubit) (ha : w a ≠ 0) (k i j : Label) (hij : i ≠ j) :
      V a i k * star (V a j k) = 0 := by
    by_contra h
    have hi := (mul_ne_zero_iff.mp h).1
    have hj := star_ne_zero.mp (mul_ne_zero_iff.mp h).2
    have hOrd := orderValue_injective ((hRoute a ha i k hi).trans (hRoute a ha j k hj).symm)
    have hz := hInv k i j hij hOrd
    rw [Finset.sum_eq_single a] at hz
    · exact (mul_ne_zero ha h) hz
    · intro b _ hba
      by_cases hb₀ : w b = 0
      · simp [hb₀]
      · have hbi : V b i k = 0 := by
          by_contra hb
          have he := (hRoute b hb₀ i k hb).symm.trans (hRoute a ha i k hi)
          exact hba (orderValue_injective (mul_right_cancel₀ (hf k) he))
        simp [hbi]
    · simp
  have hRow (a : Qubit) (ha : w a ≠ 0) (k i j : Label) (hij : i ≠ j) :
      star (V a k i) * V a k j = 0 := by
    by_contra h
    have hi := star_ne_zero.mp (mul_ne_zero_iff.mp h).1
    have hz (l : Label) (hl : l ≠ k) : V a l i = 0 :=
      (mul_eq_zero.mp (hCol a ha i l k hl)).resolve_right (star_ne_zero.mpr hi)
    have hh := congrFun (congrFun (hV a) i) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_ne hij] at hh
    rw [Finset.sum_eq_single k] at hh
    · exact h hh
    · intro l _ hl
      simp [hz l hl]
    · simp
  apply (isDiagonalB1_iff_effects_diag ctx).mpr
  intro k i j hij
  rw [effect_eq_traceMatter]
  change shadowCompression ctx (heisenberg ctx.T (outputProj k)) i j = 0
  rw [hArms, twoArm_label_entry ctx E hHerm hOrth V]
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : w a = 0
  · change w a * _ = 0
    rw [ha, zero_mul]
  · rw [hRow a ha k i j hij, mul_zero]

/-- For a two-arm terminal whose matter projections lie in opposite
weighted comparison signs, the reached order identity supplies the
routing on every occupied arm. -/
theorem native_fourLabel_twoArm_comparison_isDiagonalB1 (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Label) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext Qubit) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (E : Qubit → CMatrix Path Path)
    (hHerm : ∀ a, (E a).IsHermitian)
    (hOrth : ∀ a b, E a * E b = if a = b then E a else 0)
    (V : Qubit → CMatrix Label Label) (hV : ∀ a, (V a)ᴴ * V a = 1 ∧ V a * (V a)ᴴ = 1)
    (hArms : ctx.T = E 0 ⊗ₖ V 0 + E 1 ⊗ₖ V 1)
    (K : CMatrix Path Path) (f : Label → ℂ) (hf : ∀ k, f k ≠ 0)
    (hSign : ∀ a, E a * (K * ctx.ω.matrix) = orderValue a • (E a * ctx.ω.matrix))
    (hJ : reachedOrderObservable ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix Label Label)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) :
    IsDiagonalB1 ctx := by
  apply native_fourLabel_twoArm_routing_isDiagonalB1 kappa m hB hG hBg e hOrder ctx hω hT
    E hHerm hOrth V (fun a => (hV a).1) hArms f hf
  intro a ha i k hik
  let Z := (orderProj 0 - orderProj 1 : CMatrix Label Label)
  have hJF : reachedOrderObservable ctx = E 0 ⊗ₖ heisenberg (V 0) Z +
      E 1 ⊗ₖ heisenberg (V 1) Z := by
    change heisenberg ctx.T ((1 : CMatrix Path Path) ⊗ₖ Z) = _
    rw [hArms, twoArm_pullback E hHerm hOrth]
  have h0 : E 0 * E 0 = E 0 := by simpa using hOrth 0 0
  have h1 : E 1 * E 1 = E 1 := by simpa using hOrth 1 1
  have h01 : E 0 * E 1 = 0 := by simpa using hOrth 0 1
  have h10 : E 1 * E 0 = 0 := by simpa using hOrth 1 0
  have hs : (E a * ctx.ω.matrix) ⊗ₖ heisenberg (V a) Z =
      (E a * ctx.ω.matrix) ⊗ₖ (orderValue a • Matrix.diagonal f) := by
    have h := congrArg (fun W => (E a ⊗ₖ (1 : CMatrix Label Label)) * W) hJ
    dsimp only at h
    rw [← Matrix.mul_assoc, hJF] at h
    have ha' : a = 0 ∨ a = 1 := by fin_cases a <;> decide
    rcases ha' with rfl | rfl <;>
      simpa only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one, h0,h1,h01,h10, Matrix.zero_kronecker, add_zero,
        zero_add, hSign, Matrix.smul_kronecker, Matrix.kronecker_smul] using h
  have hne : ∃ p q : Path, (E a * ctx.ω.matrix) p q ≠ 0 := by
    by_contra! hn
    exact ha (by rw [show E a * ctx.ω.matrix = 0 from Matrix.ext hn, Matrix.trace_zero])
  obtain ⟨p,q,hpq⟩ := hne
  have hm : heisenberg (V a) Z = orderValue a • Matrix.diagonal f := by
    ext b c
    apply mul_left_cancel₀ hpq
    simpa only [Matrix.kroneckerMap_apply] using congrFun (congrFun hs (p,b)) (q,c)
  have hz : Z * V a = V a * (orderValue a • Matrix.diagonal f) := by
    rw [← hm, heisenberg_apply, Matrix.mul_assoc (V a)ᴴ,
      ← Matrix.mul_assoc (V a) (V a)ᴴ, (hV a).2, Matrix.one_mul]
  have hh := congrFun (congrFun hz i) k
  dsimp only [Z] at hh
  rw [orderProj_sub, Matrix.diagonal_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_diagonal] at hh
  apply mul_right_cancel₀ hik
  linear_combination hh

/-- For an invertible matter density, the reached order pulled back once
more by the shared clock has diagonal compression. The comparison already
makes the whole operator block diagonal in the mediator labels. -/
theorem fourLabel_clockDressedOrder_diagonal_of_rightInverse (ctx : QuantumContext Qubit)
    (K R : CMatrix Path Path) (f : Label → ℂ) (hR : ctx.ω.matrix * R = 1)
    (hJ : reachedOrderObservable ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix Label Label)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) :
    ∀ i j : Label, i ≠ j → shadowCompression ctx
      (heisenberg (sharedTemporalOp (B := Qubit) ctx.LA ctx.LB) (reachedOrderObservable ctx)) i j = 0 := by
  let D := sharedTemporalOp (B := Qubit) ctx.LA ctx.LB
  have hD : labelBlockDiagonal D := by
    intro i j hij
    unfold D sharedTemporalOp
    simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, orderProj, Matrix.diagonal_apply_ne _ hij]
  have hDA : labelBlockDiagonal Dᴴ := by
    intro i j hij
    rw [Matrix.conjTranspose_apply, hD j i (Ne.symm hij), star_zero]
  have hJF := reachedOrderObservable_factor_of_rightInverse ctx K R f hR hJ
  have hΩ : labelBlockDiagonal (ctx.ω.matrix ⊗ₖ (1 : CMatrix Label Label)) := by
    rw [← Matrix.diagonal_one]
    exact labelBlockDiagonal_kronecker _ _
  have h : labelBlockDiagonal
      (heisenberg D (reachedOrderObservable ctx) * (ctx.ω.matrix ⊗ₖ (1 : CMatrix Label Label))) := by
    rw [heisenberg_apply, hJF]
    exact labelBlockDiagonal_mul (labelBlockDiagonal_mul
      (labelBlockDiagonal_mul hDA (labelBlockDiagonal_kronecker _ _)) hD) hΩ
  exact compression_offdiag_of_labelBlockDiagonal ctx _ h

/-- For a probe with reached output-order sign `t`, the two matter signs
occupy opposite input parity columns in its compression. -/
theorem fourLabel_splitK_orderMatched (ctx : QuantumContext Qubit)
    (K : CMatrix Path Path) (ε t : ℂ) (ht : t ≠ 0)
    (hJ : reachedOrderObservable ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix Label Label)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal (fun i => ε * parityValue i))
    (A : WholeMatrix) (hAJ : A * reachedOrderObservable ctx = t • A) (i j : Label) :
    (ε * parityValue j = t →
      fourLabelCompression (comparisonComponent ctx.ω.matrix K (-1)) A i j = 0) ∧
    (ε * parityValue j = -t →
      fourLabelCompression (comparisonComponent ctx.ω.matrix K 1) A i j = 0) := by
  let p := fourLabelCompression (comparisonComponent ctx.ω.matrix K 1) A
  let n := fourLabelCompression (comparisonComponent ctx.ω.matrix K (-1)) A
  obtain ⟨hAdd,hDiff⟩ := fourLabel_splitK_compressions ctx K ε hJ A
  have h : (shadowCompression ctx) (A * reachedOrderObservable ctx) =
      t • shadowCompression ctx A := by rw [hAJ, map_smul]
  rw [hAdd, hDiff] at h
  have hh := congrFun (congrFun h i) j
  simp only [Matrix.smul_apply, Matrix.mul_diagonal, Matrix.sub_apply, Matrix.add_apply,
    smul_eq_mul] at hh
  have he : (ε * parityValue j) * (p i j - n i j) = t * (p i j + n i j) := by
    dsimp only [p,n]
    linear_combination hh
  constructor <;> intro hj <;> rw [hj] at he
  · have hn : (2 * t) * n i j = 0 := by linear_combination -he
    exact (mul_eq_zero.mp hn).resolve_left (mul_ne_zero (by norm_num) ht)
  · have hp : (2 * t) * p i j = 0 := by linear_combination -he
    exact (mul_eq_zero.mp hp).resolve_left (mul_ne_zero (by norm_num) ht)

section InverseClock

open private matterBlock matterBlock_mul matterBlock_kronecker
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativePairs
open private temporal_pow_mem temporal_power_block
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativePairsMixed
open private trace_conjugation_pair clockBranch_unitary heisenberg_iSup_eigenspace
  heisenberg_mul_apply
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativePairsInvariant
open private trace_mul_partialTraceRight
  from SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion

private abbrev clockLetter (ctx : QuantumContext Qubit) : WholeMatrix :=
  sharedTemporalOp ctx.LA ctx.LB

private abbrev orderClock (ctx : QuantumContext Qubit) (c : Qubit) : CMatrix Path Path :=
  ctx.LA c ⊗ₖ ctx.LB c

private abbrev relativeClock (ctx : QuantumContext Qubit) : CMatrix Path Path :=
  (orderClock ctx 1)ᴴ * orderClock ctx 0

private theorem adjoint_mul_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : CMatrix ι ι} (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    (A * B)ᴴ * (A * B) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A,
    hA, Matrix.one_mul, hB]

private theorem adjoint_pow_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : CMatrix ι ι} (hA : Aᴴ * A = 1) (n : ℕ) : (A ^ n)ᴴ * A ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact adjoint_mul_unitary ih hA

private theorem negSucc_zpow_eq_adjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : CMatrix ι ι} (hA : Aᴴ * A = 1) (n : ℕ) :
    A ^ (Int.negSucc n) = (A ^ (n + 1))ᴴ := by
  rw [zpow_negSucc, Matrix.inv_eq_left_inv (adjoint_pow_unitary hA _)]

private theorem unitary_zpow_adjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : CMatrix ι ι} (hA : Aᴴ * A = 1) (n : ℤ) : (A ^ n)ᴴ = A ^ (-n) := by
  have hd : IsUnit A.det := Matrix.isUnit_det_of_left_inverse hA
  rw [Matrix.zpow_neg hd]
  apply (Matrix.inv_eq_left_inv ?_).symm
  cases n with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using adjoint_pow_unitary hA n
  | negSucc n =>
    rw [negSucc_zpow_eq_adjoint hA, Matrix.conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp (adjoint_pow_unitary hA _)

private theorem clock_zpow_mem (ctx : QuantumContext Qubit) (n : ℤ) :
    clockLetter ctx ^ n ∈ ctx.G := by
  cases n with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using temporal_pow_mem ctx n
  | negSucc n =>
    rw [negSucc_zpow_eq_adjoint (ctx.hG_unit _ ctx.hD_mem).1]
    exact ctx.hG_adj _ (temporal_pow_mem ctx (n + 1))

private theorem matterBlock_adjoint (A : WholeMatrix) (i j : Label) :
    matterBlock Aᴴ i j = (matterBlock A j i)ᴴ := by
  ext p q
  rfl

private theorem clock_zpow_block (ctx : QuantumContext Qubit) (n : ℤ) (i j : Label) :
    matterBlock (clockLetter ctx ^ n) i j = if i = j then orderClock ctx i.1 ^ n else 0 := by
  cases n with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using temporal_power_block ctx n i j
  | negSucc n =>
    rw [negSucc_zpow_eq_adjoint (ctx.hG_unit _ ctx.hD_mem).1, matterBlock_adjoint,
      temporal_power_block, negSucc_zpow_eq_adjoint (clockBranch_unitary ctx i.1).1]
    by_cases he : i = j
    · subst j
      simp
    · simp [he, Ne.symm he]

/-- The inverse terminal followed on the input side by a signed clock
power. Integer powers are the matrix powers of the unitary clock. -/
def fourLabelInverseClockWord (ctx : QuantumContext Qubit) (n : ℤ) : WholeMatrix :=
  ctx.Tᴴ * clockLetter ctx ^ n

theorem fourLabel_inverseClockWord_mem (ctx : QuantumContext Qubit) (n : ℤ) :
    fourLabelInverseClockWord ctx n ∈ ctx.G :=
  ctx.hG_mul _ (ctx.hG_adj _ ctx.hT_mem) _ (clock_zpow_mem ctx n)

/-- Explicit Heisenberg action of an inverse-clock word at signed time. -/
theorem fourLabel_inverseClockWord_heisenberg
    (ctx : QuantumContext Qubit) (n : ℤ) (A : WholeMatrix) :
    heisenberg (fourLabelInverseClockWord ctx n) A =
      clockLetter ctx ^ (-n) * ctx.T * A * ctx.Tᴴ * clockLetter ctx ^ n := by
  rw [heisenberg_apply, fourLabelInverseClockWord, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, unitary_zpow_adjoint (ctx.hG_unit _ ctx.hD_mem).1]
  simp only [Matrix.mul_assoc]

theorem fourLabel_inverseMatter_mem (ctx : QuantumContext Qubit) (n : ℤ) (O : CMatrix Path Path) :
    heisenberg (fourLabelInverseClockWord ctx n) (O ⊗ₖ (1 : CMatrix Label Label)) ∈
      observableSubspace ctx :=
  matterObservable_mem ctx (fourLabel_inverseClockWord_mem ctx n) O

theorem fourLabel_inverseClocked_nonfixed_mem (ctx : QuantumContext Qubit) (n : ℤ)
    (O : CMatrix Path Path) (c : Qubit) :
    heisenberg (fourLabelInverseClockWord ctx n)
      ((O - heisenbergSpectralProjection (relativeClock ctx) 1 O) ⊗ₖ orderProj c) ∈
        observableSubspace ctx := by
  rw [← observableSubspace_invariant ctx (fourLabel_inverseClockWord_mem ctx n)]
  exact ⟨_, temporalRelativeNonfixed_mem ctx O c, rfl⟩

private theorem inverseClockWord_block (ctx : QuantumContext Qubit) (n : ℤ) (m i : Label) :
    matterBlock (fourLabelInverseClockWord ctx n) m i =
      (matterBlock ctx.T i m)ᴴ * orderClock ctx i.1 ^ n := by
  rw [fourLabelInverseClockWord, matterBlock_mul, Finset.sum_eq_single i]
  · simp only [clock_zpow_block, ↓reduceIte, matterBlock_adjoint]
  · intro k _ hk
    rw [clock_zpow_block, if_neg hk, Matrix.mul_zero]
  · simp

private theorem wholeDiagonalLift (d : Label → ℂ) :
    (1 : CMatrix Path Path) ⊗ₖ Matrix.diagonal d =
      Matrix.diagonal (fun i : Whole Label => d i.2) := by
  rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
  simp

private theorem weighted_partialTrace (Y : WholeMatrix) (d : Label → ℂ) :
    partialTraceRight (((1 : CMatrix Path Path) ⊗ₖ Matrix.diagonal d) * Y) =
      ∑ m : Label, d m • matterBlock Y m m := by
  rw [wholeDiagonalLift]
  ext p q
  simp only [partialTraceRight, Matrix.diagonal_mul, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, matterBlock, Matrix.submatrix_apply]

private theorem inverse_pair_block (W : WholeMatrix) (w : CMatrix Path Path)
    (i j m : Label) :
    matterBlock (W * (w ⊗ₖ matUnit j i) * Wᴴ) m m =
      matterBlock W m j * w * (matterBlock W m i)ᴴ := by
  have h (l : Label) : matterBlock (W * (w ⊗ₖ matUnit j i)) m l =
      if l = i then matterBlock W m j * w else 0 := by
    rw [matterBlock_mul, Finset.sum_eq_single j]
    · rw [matterBlock_kronecker]
      by_cases hl : l = i
      · simp [matUnit, hl]
      · simp [matUnit, hl]
    · intro a _ ha
      simp [matterBlock_kronecker, matUnit, ha]
    · simp
  rw [matterBlock_mul, Finset.sum_eq_single i]
  · simp only [h, ↓reduceIte, matterBlock_adjoint]
  · intro l _ hl
    rw [h, if_neg hl, Matrix.zero_mul]
  · simp

private theorem compression_dressed_tensor_diag (ctx : QuantumContext Qubit) (W : WholeMatrix)
    (O : CMatrix Path Path) (d : Label → ℂ) (i j : Label) :
    shadowCompression ctx (heisenberg W (O ⊗ₖ Matrix.diagonal d)) i j =
      (O * ∑ m : Label, d m • (matterBlock W m j * ctx.ω.matrix * (matterBlock W m i)ᴴ)).trace := by
  rw [← trace_mul_unit (shadowCompression ctx (heisenberg W (O ⊗ₖ Matrix.diagonal d))) j i,
    shadowCompression_trace, trace_conjugation_pair]
  have hO : O ⊗ₖ Matrix.diagonal d =
      (O ⊗ₖ (1 : CMatrix Label Label)) * ((1 : CMatrix Path Path) ⊗ₖ Matrix.diagonal d) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hO, Matrix.mul_assoc, ← trace_mul_partialTraceRight, weighted_partialTrace]
  simp_rw [inverse_pair_block]

/-- Matter weight after the inverse signed branch clock, with the original
normalization retained. -/
def fourLabelInverseClockWeight (ctx : QuantumContext Qubit) (n : ℤ) (c : Qubit) :
    CMatrix Path Path := orderClock ctx c ^ (-n) * ctx.ω.matrix * orderClock ctx c ^ n

/-- The inverse terminal block contraction with an arbitrary diagonal
filter on its input labels. -/
def fourLabelInverseMatterSum (ctx : QuantumContext Qubit)
    (n : ℤ) (d : Label → ℂ) (i j : Label) : CMatrix Path Path :=
  ∑ m : Label, d m •
    ((matterBlock ctx.T j m)ᴴ * fourLabelInverseClockWeight ctx n i.1 * matterBlock ctx.T i m)

theorem fourLabel_inverseClocked_tensor_pairing (ctx : QuantumContext Qubit) (n : ℤ)
    (O : CMatrix Path Path) (d : Label → ℂ) {i j : Label} (hOrd : i.1 = j.1) :
    shadowCompression ctx (heisenberg (fourLabelInverseClockWord ctx (-n))
      (O ⊗ₖ Matrix.diagonal d)) i j =
      (O * fourLabelInverseMatterSum ctx n d i j).trace := by
  rw [compression_dressed_tensor_diag, fourLabelInverseMatterSum]
  congr 2
  apply Finset.sum_congr rfl
  intro m _
  rw [inverseClockWord_block, inverseClockWord_block, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, ← hOrd,
    unitary_zpow_adjoint (clockBranch_unitary ctx i.1).1, neg_neg]
  simp only [fourLabelInverseClockWeight, Matrix.mul_assoc]

private theorem trace_pair_matrix_zero (A : CMatrix Path Path)
    (h : ∀ O : CMatrix Path Path, (O * A).trace = 0) : A = 0 := by
  ext i j
  have he := h (matUnit j i)
  rw [Matrix.trace_mul_comm, trace_mul_unit] at he
  exact he

/-- Vanishing against every matter matrix is equivalent to vanishing of
the entire inverse block contraction, for any diagonal label filter. -/
theorem fourLabel_inverseClocked_vanish_iff (ctx : QuantumContext Qubit) (n : ℤ)
    (d : Label → ℂ) {i j : Label} (hOrd : i.1 = j.1) :
    (∀ O : CMatrix Path Path,
      shadowCompression ctx (heisenberg (fourLabelInverseClockWord ctx (-n))
        (O ⊗ₖ Matrix.diagonal d)) i j = 0) ↔ fourLabelInverseMatterSum ctx n d i j = 0 := by
  simp_rw [fourLabel_inverseClocked_tensor_pairing ctx n _ _ hOrd]
  exact ⟨trace_pair_matrix_zero _, fun hz O => by rw [hz, Matrix.mul_zero, Matrix.trace_zero]⟩

private theorem sameOrder_compression_zero (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Label) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext Qubit) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (A : WholeMatrix) (hA : A ∈ observableSubspace ctx)
    (i j : Label) (hij : i ≠ j) (hOrd : i.1 = j.1) :
    shadowCompression ctx A i j = 0 := by
  have h := shadowCompression_annihilates ctx hA
    (native_same_order_unit_in_kernel kappa m hB hG hBg e hOrder ctx hω hT i j hij hOrd)
  rwa [trace_mul_unit] at h

/-- The unfiltered inverse matter contraction vanishes on every distinct
same-order pair for every integer clock power. -/
theorem fourLabel_inverseMatter_sameOrder_sum_zero (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Label) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext Qubit) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (n : ℤ) (i j : Label) (hij : i ≠ j) (hOrd : i.1 = j.1) :
    fourLabelInverseMatterSum ctx n (fun _ => 1) i j = 0 := by
  apply (fourLabel_inverseClocked_vanish_iff ctx n _ hOrd).mp
  intro O
  rw [Matrix.diagonal_one]
  exact sameOrder_compression_zero kappa m hB hG hBg e hOrder ctx hω hT _
    (fourLabel_inverseMatter_mem ctx (-n) O) i j hij hOrd

/-- The order-restricted inverse matter contraction. -/
def fourLabelInverseHalfSum (ctx : QuantumContext Qubit)
    (n : ℤ) (c : Qubit) (i j : Label) : CMatrix Path Path :=
  fourLabelInverseMatterSum ctx n (fun m => if m.1 = c then 1 else 0) i j

theorem fourLabel_inverseHalfSum_add (ctx : QuantumContext Qubit) (n : ℤ) (i j : Label) :
    fourLabelInverseHalfSum ctx n 0 i j + fourLabelInverseHalfSum ctx n 1 i j =
      fourLabelInverseMatterSum ctx n (fun _ => 1) i j := by
  unfold fourLabelInverseHalfSum fourLabelInverseMatterSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h : m.1 = 0 ∨ m.1 = 1 := by
    rcases m with ⟨a,b⟩
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases h with h | h <;> simp [h]

private theorem relative_unit (ctx : QuantumContext Qubit) :
    (relativeClock ctx)ᴴ * relativeClock ctx = 1 ∧
      relativeClock ctx * (relativeClock ctx)ᴴ = 1 := by
  constructor
  · change ((orderClock ctx 1)ᴴ * orderClock ctx 0)ᴴ *
        ((orderClock ctx 1)ᴴ * orderClock ctx 0) = 1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_assoc, Matrix.mul_assoc (orderClock ctx 0)ᴴ,
      (clockBranch_unitary ctx 1).2, Matrix.mul_one, (clockBranch_unitary ctx 0).1]
  · change ((orderClock ctx 1)ᴴ * orderClock ctx 0) *
        ((orderClock ctx 1)ᴴ * orderClock ctx 0)ᴴ = 1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_assoc, Matrix.mul_assoc (orderClock ctx 1)ᴴ,
      (clockBranch_unitary ctx 0).2, Matrix.mul_one, (clockBranch_unitary ctx 1).1]

private theorem trace_pair_relative_commute (ctx : QuantumContext Qubit)
    (A : CMatrix Path Path)
    (h : ∀ O : CMatrix Path Path,
      ((O - heisenbergSpectralProjection (relativeClock ctx) 1 O) * A).trace = 0) :
    Commute (relativeClock ctx) A := by
  let R := relativeClock ctx
  have hA : R * A * Rᴴ = A := by
    apply sub_eq_zero.mp
    apply trace_pair_matrix_zero
    intro O
    have hProj : heisenbergSpectralProjection R 1 (heisenberg R O - O) = 0 := by
      let S := (heisenbergSpectralProjection R 1).comp (heisenberg R - 1)
      have hs : (⨆ μ : ℂ, (heisenberg R).eigenspace μ) ≤ LinearMap.ker S := by
        apply iSup_le
        intro μ C hC
        change heisenbergSpectralProjection R 1 (heisenberg R C - C) = 0
        have he := Module.End.mem_eigenspace_iff.mp hC
        rw [he, map_sub, map_smul, heisenbergSpectralProjection_apply_eigen R 1 μ hC]
        by_cases hz : (1 : ℂ) = μ
        · subst μ
          simp
        · simp [hz]
      rw [heisenberg_iSup_eigenspace R (relative_unit ctx)] at hs
      exact hs Submodule.mem_top
    have he := h (heisenberg R O - O)
    change ((heisenberg R O - O - heisenbergSpectralProjection R 1
      (heisenberg R O - O)) * A).trace = 0 at he
    rwa [hProj, sub_zero, Matrix.sub_mul, Matrix.trace_sub, trace_conjugation_pair,
      ← Matrix.trace_sub, ← Matrix.mul_sub] at he
  change R * A = A * R
  calc
    R * A = (R * A * Rᴴ) * R := by
      rw [Matrix.mul_assoc (R * A), show Rᴴ * R = 1 from (relative_unit ctx).1, Matrix.mul_one]
    _ = A * R := by rw [hA]

/-- Each inverse half-sum commutes with the relative clock. This is the
bilinear trace dual of the reached temporal nonfixed probe. -/
theorem fourLabel_inverseClocked_commute_R (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Label) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext Qubit) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (n : ℤ) (c : Qubit) (i j : Label) (hij : i ≠ j) (hOrd : i.1 = j.1) :
    Commute (relativeClock ctx) (fourLabelInverseHalfSum ctx n c i j) := by
  apply trace_pair_relative_commute ctx
  intro O
  rw [fourLabelInverseHalfSum, ← fourLabel_inverseClocked_tensor_pairing ctx n _ _ hOrd]
  exact sameOrder_compression_zero kappa m hB hG hBg e hOrder ctx hω hT _
    (fourLabel_inverseClocked_nonfixed_mem ctx (-n) O c) i j hij hOrd

private theorem orderObservable_diagonal :
    orderObservable = Matrix.diagonal (fun i : Whole Label => orderValue i.2.1) := by
  change (1 : CMatrix Path Path) ⊗ₖ (orderProj 0 - orderProj 1) = _
  rw [orderProj_sub, wholeDiagonalLift]

private theorem clock_zpow_commute_order (ctx : QuantumContext Qubit) (n : ℤ) :
    Commute orderObservable (clockLetter ctx ^ n) := by
  change orderObservable * clockLetter ctx ^ n = clockLetter ctx ^ n * orderObservable
  rw [orderObservable_diagonal]
  ext ⟨p,i⟩ ⟨q,j⟩
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : i = j
  · subst j
    exact mul_comm _ _
  · have he := clock_zpow_block ctx n i j
    rw [if_neg h] at he
    have hz : (clockLetter ctx ^ n) (p,i) (q,j) = 0 := congrFun (congrFun he p) q
    rw [hz, mul_zero, zero_mul]

private theorem orderObservable_commutes_density (ctx : QuantumContext Qubit) :
    Commute orderObservable (ctx.ω.matrix ⊗ₖ (1 : CMatrix Label Label)) := by
  change ((1 : CMatrix Path Path) ⊗ₖ _) * _ = _ * ((1 : CMatrix Path Path) ⊗ₖ _)
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.one_mul, Matrix.mul_one]

private theorem compression_zero_of_weighted_orderCommute (ctx : QuantumContext Qubit)
    (A : WholeMatrix)
    (hA : Commute orderObservable (A * (ctx.ω.matrix ⊗ₖ (1 : CMatrix Label Label))))
    (i j : Label) (hij : i.1 ≠ j.1) : shadowCompression ctx A i j = 0 := by
  have hw := hA.eq
  rw [orderObservable_diagonal] at hw
  change (∑ p : Path, (A * (ctx.ω.matrix ⊗ₖ (1 : CMatrix Label Label))) (p,i) (p,j)) = 0
  refine Finset.sum_eq_zero fun p _ => ?_
  have he := congrFun (congrFun hw (p,i)) (p,j)
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at he
  have hn : orderValue i.1 ≠ orderValue j.1 := fun he => hij (orderValue_injective he)
  apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hn)
  linear_combination he

private theorem compression_zero_of_orderCommute (ctx : QuantumContext Qubit)
    (A : WholeMatrix) (hA : Commute orderObservable A) (i j : Label) (hij : i.1 ≠ j.1) :
    shadowCompression ctx A i j = 0 :=
  compression_zero_of_weighted_orderCommute ctx A
    (hA.mul_right (orderObservable_commutes_density ctx)) i j hij

private theorem order_intertwines_terminal (ctx : QuantumContext Qubit) :
    orderObservable * ctx.T = ctx.T * reachedOrderObservable ctx := by
  change orderObservable * ctx.T = ctx.T * (ctx.Tᴴ * orderObservable * ctx.T)
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ctx.T ctx.Tᴴ, (ctx.hG_unit _ ctx.hT_mem).2, Matrix.one_mul]

private theorem outputProj_commutes_tensorDiagonal (K : CMatrix Path Path)
    (f : Label → ℂ) (k : Label) :
    Commute (K ⊗ₖ Matrix.diagonal f) (outputProj k) := by
  rw [outputProj_diagonal]
  change (K ⊗ₖ _) * _ = _ * (K ⊗ₖ _)
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  simp only [mul_comm]

private theorem comparison_adjoint_terminal (ctx : QuantumContext Qubit) :
    ctx.Tᴴ * orderObservable = reachedOrderObservable ctx * ctx.Tᴴ := by
  change ctx.Tᴴ * orderObservable = (ctx.Tᴴ * orderObservable * ctx.T) * ctx.Tᴴ
  rw [Matrix.mul_assoc (ctx.Tᴴ * orderObservable), (ctx.hG_unit _ ctx.hT_mem).2, Matrix.mul_one]


/-- With a right inverse for the matter density, every clock-dressed
inverse population commutes with the lifted output-order sign. This
is a whole-matrix identity. -/
theorem fourLabel_inversePopulation_order_commute_of_rightInverse
    (ctx : QuantumContext Qubit) (K Q : CMatrix Path Path) (f : Label → ℂ)
    (hQ : ctx.ω.matrix * Q = 1)
    (hJ : reachedOrderObservable ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix Label Label)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (n : ℤ) (k : Label) :
    Commute orderObservable (heisenberg (fourLabelInverseClockWord ctx n) (outputProj k)) := by
  have hJF := reachedOrderObservable_factor_of_rightInverse ctx K Q f hQ hJ
  have hProj : Commute (reachedOrderObservable ctx) (outputProj k) := by
    rw [hJF]
    exact outputProj_commutes_tensorDiagonal _ _ _
  have hc : Commute orderObservable (ctx.T * outputProj k * ctx.Tᴴ) := by
    change orderObservable * (ctx.T * outputProj k * ctx.Tᴴ) =
      (ctx.T * outputProj k * ctx.Tᴴ) * orderObservable
    calc
      _ = (orderObservable * ctx.T) * outputProj k * ctx.Tᴴ := by simp only [Matrix.mul_assoc]
      _ = ctx.T * (reachedOrderObservable ctx * outputProj k) * ctx.Tᴴ := by
        rw [order_intertwines_terminal, Matrix.mul_assoc ctx.T]
      _ = (ctx.T * outputProj k) * (reachedOrderObservable ctx * ctx.Tᴴ) := by
        rw [hProj.eq]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [← comparison_adjoint_terminal]; simp only [Matrix.mul_assoc]
  have hD := clock_zpow_commute_order ctx n
  have hDA := clock_zpow_commute_order ctx (-n)
  rw [← unitary_zpow_adjoint (ctx.hG_unit _ ctx.hD_mem).1 n] at hDA
  have hAll := (hDA.mul_right hc).mul_right hD
  rw [heisenberg_apply, fourLabelInverseClockWord, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  convert hAll using 1
  simp only [Matrix.mul_assoc]

/-- All inverse populations have diagonal shadow compression for an
invertible matter density, at every integer clock time. -/
theorem fourLabel_inversePopulation_diagonal_of_rightInverse
    (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Label) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext Qubit) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (Q : CMatrix Path Path) (hQ : ctx.ω.matrix * Q = 1)
    (n : ℤ) (k i j : Label) (hij : i ≠ j) :
    shadowCompression ctx (heisenberg (fourLabelInverseClockWord ctx n) (outputProj k)) i j = 0 := by
  by_cases he : i.1 = j.1
  · apply sameOrder_compression_zero kappa m hB hG hBg e hOrder ctx hω hT _ _ i j hij he
    rw [outputProj_diagonal]
    exact diagonalObservable_mem ctx (fourLabel_inverseClockWord_mem ctx n) _
  · obtain ⟨f,_,rfl,_,_,_,_,_,_,_,K,hCmp,_⟩ :=
      native_reached_comparison_sign kappa m hB hG hBg e hOrder ctx hω hT 0 (Submodule.zero_mem _)
    exact compression_zero_of_orderCommute ctx _
      (fourLabel_inversePopulation_order_commute_of_rightInverse ctx K Q f hQ hCmp n k) i j he

/-- At a signed time when the inverse word preserves the lifted input
density, its inverse populations have diagonal compression at any input rank. -/
theorem fourLabel_inversePopulation_diagonal_of_invariantDensity
    (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Label) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext Qubit) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (n : ℤ)
    (hInvariant : Commute (fourLabelInverseClockWord ctx n)
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix Label Label)))
    (k i j : Label) (hij : i ≠ j) :
    shadowCompression ctx (heisenberg (fourLabelInverseClockWord ctx n) (outputProj k)) i j = 0 := by
  let Ω := ctx.ω.matrix ⊗ₖ (1 : CMatrix Label Label)
  let Z := orderObservable
  let J := reachedOrderObservable ctx
  let W := fourLabelInverseClockWord ctx n
  let E := outputProj k
  change Commute W Ω at hInvariant
  by_cases hOrd : i.1 = j.1
  · apply sameOrder_compression_zero kappa m hB hG hBg e hOrder ctx hω hT _ _ i j hij hOrd
    rw [outputProj_diagonal]
    exact diagonalObservable_mem ctx (fourLabel_inverseClockWord_mem ctx n) _
  · obtain ⟨f,_,rfl,_,_,_,_,_,_,_,K,hCmp,_⟩ :=
      native_reached_comparison_sign kappa m hB hG hBg e hOrder ctx hω hT 0 (Submodule.zero_mem _)
    have hJ : Commute (J * Ω) E := by
      rw [show J * Ω = (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f from hCmp]
      exact outputProj_commutes_tensorDiagonal _ _ _
    have hE : Commute Ω E := by
      change Commute (ctx.ω.matrix ⊗ₖ (1 : CMatrix Label Label)) (outputProj k)
      rw [← Matrix.diagonal_one]
      exact outputProj_commutes_tensorDiagonal _ _ _
    have hΩZ : Commute Ω Z := (orderObservable_commutes_density ctx).symm
    have hRight : W * Z = J * W := by
      change (ctx.Tᴴ * clockLetter ctx ^ n) * Z = J * (ctx.Tᴴ * clockLetter ctx ^ n)
      rw [Matrix.mul_assoc, ← (clock_zpow_commute_order ctx n).eq,
        ← Matrix.mul_assoc, comparison_adjoint_terminal, Matrix.mul_assoc]
    have hLeft : Z * Wᴴ = Wᴴ * J := by
      change Z * (ctx.Tᴴ * clockLetter ctx ^ n)ᴴ = (ctx.Tᴴ * clockLetter ctx ^ n)ᴴ * J
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        unitary_zpow_adjoint (ctx.hG_unit _ ctx.hD_mem).1, ← Matrix.mul_assoc,
        (clock_zpow_commute_order ctx (-n)).eq, Matrix.mul_assoc,
        order_intertwines_terminal, ← Matrix.mul_assoc]
    have hMiddle : J * (E * Ω) = E * (J * Ω) := by
      rw [← hE.eq, ← Matrix.mul_assoc, hJ.eq]
    apply compression_zero_of_weighted_orderCommute ctx _ _ i j hOrd
    change Z * ((Wᴴ * E * W) * Ω) = ((Wᴴ * E * W) * Ω) * Z
    have hFactor : (Wᴴ * E * W) * Ω = Wᴴ * (E * Ω) * W := by
      rw [Matrix.mul_assoc (Wᴴ * E), hInvariant.eq]
      simp only [Matrix.mul_assoc]
    calc
      _ = Z * (Wᴴ * (E * Ω) * W) := by rw [hFactor]
      _ = Wᴴ * (J * (E * Ω)) * W := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hLeft]
        simp only [Matrix.mul_assoc]
      _ = Wᴴ * (E * (J * Ω)) * W := by rw [hMiddle]
      _ = Wᴴ * (E * ((W * Z) * Ω)) := by
        rw [hRight, Matrix.mul_assoc J, hInvariant.eq]
        simp only [Matrix.mul_assoc]
      _ = Wᴴ * (E * ((W * Ω) * Z)) := by
        rw [Matrix.mul_assoc W Z Ω, Matrix.mul_assoc W Ω Z, hΩZ.eq]
      _ = _ := by simp only [Matrix.mul_assoc]

private theorem parity_eq_of_sameOrder (i j : Label)
    (hOrd : i.1 = j.1) (h : parityValue i = parityValue j) : i = j := by
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  change a = c at hOrd
  subst c
  fin_cases a <;> fin_cases b <;> fin_cases d <;>
    first | rfl | (exfalso; norm_num [parityValue] at h)

/-- Under an invertible input and scalar weighted sign, the comparison
routes each nonzero terminal block to a prescribed output order. -/
theorem fourLabel_scalar_terminal_block_route (ctx : QuantumContext Qubit)
    (K Q : CMatrix Path Path) (ε s : ℂ) (hQ : ctx.ω.matrix * Q = 1)
    (hScalar : K * ctx.ω.matrix = s • ctx.ω.matrix)
    (hJ : reachedOrderObservable ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix Label Label)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal (fun i => ε * parityValue i))
    (i m : Label) (hNe : matterBlock ctx.T i m ≠ 0) :
    orderValue i.1 = s * (ε * parityValue m) := by
  have hK : K = s • (1 : CMatrix Path Path) := by
    calc
      _ = K * (ctx.ω.matrix * Q) := by rw [hQ, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, hScalar, Matrix.smul_mul, hQ]
  have hF := reachedOrderObservable_factor_of_rightInverse ctx K Q _ hQ hJ
  rw [hK, Matrix.smul_kronecker, wholeDiagonalLift] at hF
  have he := order_intertwines_terminal ctx
  rw [orderObservable_diagonal, hF, Matrix.mul_smul] at he
  obtain ⟨p,q,hpq⟩ : ∃ p q : Path, matterBlock ctx.T i m p q ≠ 0 := by
    by_contra! hn
    exact hNe (Matrix.ext hn)
  have h := congrFun (congrFun he (p,i)) (q,m)
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul] at h
  apply mul_right_cancel₀ hpq
  change orderValue i.1 * ctx.T (p,i) (q,m) =
    (s * (ε * parityValue m)) * ctx.T (p,i) (q,m)
  linear_combination h

/-- A rank-free test on an individual inverse block product, obtained by
taking a single population filter on a distinct same-order pair. -/
theorem fourLabel_inverseBlock_trace_zero
    (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Label) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext Qubit) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (n : ℤ) (i j k : Label) (hij : i ≠ j) (hOrd : i.1 = j.1) :
    ((matterBlock ctx.T j k)ᴴ * fourLabelInverseClockWeight ctx n i.1 * matterBlock ctx.T i k).trace = 0 := by
  let d (m : Label) : ℂ := if m = k then 1 else 0
  have hOne : fourLabelInverseMatterSum ctx n d i j =
      (matterBlock ctx.T j k)ᴴ * fourLabelInverseClockWeight ctx n i.1 * matterBlock ctx.T i k := by
    rw [fourLabelInverseMatterSum, Finset.sum_eq_single k]
    · simp [d]
    · intro l _ hl
      simp [d, hl]
    · simp
  rw [← hOne, ← Matrix.one_mul (fourLabelInverseMatterSum ctx n d i j),
    ← fourLabel_inverseClocked_tensor_pairing ctx n _ d hOrd, ← outputProj_diagonal]
  apply sameOrder_compression_zero kappa m hB hG hBg e hOrder ctx hω hT _ _ i j hij hOrd
  rw [outputProj_diagonal]
  exact diagonalObservable_mem ctx (fourLabel_inverseClockWord_mem ctx (-n)) _


/-- In the scalar comparison, each input-order half has at most one
contributing label for a given output order. The inverse population
gives trace zero for that individual matrix, and the relative-clock
probe puts it in the commutant. -/
theorem fourLabel_scalar_inverseBlock_trace_zero_and_commute
    (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Label) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext Qubit) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (K Q : CMatrix Path Path) (ε s : ℂ) (hε : ε ≠ 0) (hs : s ≠ 0)
    (hQ : ctx.ω.matrix * Q = 1) (hScalar : K * ctx.ω.matrix = s • ctx.ω.matrix)
    (hJ : reachedOrderObservable ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix Label Label)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal (fun i => ε * parityValue i))
    (n : ℤ) (i j k : Label) (hij : i ≠ j) (hOrd : i.1 = j.1) :
    let A := (matterBlock ctx.T j k)ᴴ * fourLabelInverseClockWeight ctx n i.1 * matterBlock ctx.T i k
    A.trace = 0 ∧ Commute (relativeClock ctx) A := by
  intro A
  refine ⟨fourLabel_inverseBlock_trace_zero kappa m hB hG hBg e hOrder ctx hω hT n i j k hij hOrd, ?_⟩
  by_cases hZero : matterBlock ctx.T i k = 0
  · simp [A, hZero]
  · have hOff (l : Label) (hl : l ≠ k) (ho : l.1 = k.1) :
        matterBlock ctx.T i l = 0 := by
      by_contra hn
      have h₁ := fourLabel_scalar_terminal_block_route ctx K Q ε s hQ hScalar hJ i k hZero
      have h₂ := fourLabel_scalar_terminal_block_route ctx K Q ε s hQ hScalar hJ i l hn
      exact hl (parity_eq_of_sameOrder l k ho
        (mul_left_cancel₀ hε (mul_left_cancel₀ hs (h₂.symm.trans h₁))))
    have hSingle : fourLabelInverseHalfSum ctx n k.1 i j = A := by
      rw [fourLabelInverseHalfSum, fourLabelInverseMatterSum, Finset.sum_eq_single k]
      · simp [A]
      · intro l _ hl
        by_cases he : l.1 = k.1
        · simp [he, hOff l hl he]
        · simp [he]
      · simp
    rw [← hSingle]
    exact fourLabel_inverseClocked_commute_R kappa m hB hG hBg e hOrder ctx hω hT n k.1 i j hij hOrd

private theorem clockCorrectedSquare_populations_to_isDiagonalB1
    (ctx : QuantumContext Qubit) (n : ℤ) (π : Equiv.Perm Label)
    (hSquare : ∀ k : Label,
      heisenberg (ctx.T * clockLetter ctx ^ (-n) * ctx.T) (outputProj k) = outputProj (π k))
    (hInverse : ∀ k i j : Label, i ≠ j →
      shadowCompression ctx (heisenberg (fourLabelInverseClockWord ctx n) (outputProj k)) i j = 0) :
    IsDiagonalB1 ctx := by
  let C := clockLetter ctx
  let S := ctx.T * C ^ (-n) * ctx.T
  let W := fourLabelInverseClockWord ctx n
  have hTT := (ctx.hG_unit _ ctx.hT_mem).2
  have hC : IsUnit C.det := Matrix.isUnit_det_of_left_inverse (ctx.hG_unit _ ctx.hD_mem).1
  have hCinv : C ^ (-n) * C ^ n = 1 := by rw [← Matrix.zpow_add hC, neg_add_cancel, zpow_zero]
  have hSW : S * W = ctx.T := by
    change (ctx.T * C ^ (-n) * ctx.T) * (ctx.Tᴴ * C ^ n) = ctx.T
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ctx.T ctx.Tᴴ, hTT, Matrix.one_mul, hCinv,
      Matrix.mul_one]
  apply (isDiagonalB1_iff_effects_diag ctx).mpr
  intro k i j hij
  rw [effect_eq_traceMatter]
  change shadowCompression ctx (heisenberg ctx.T (outputProj k)) i j = 0
  rw [← hSW, ← heisenberg_mul_apply, show heisenberg S (outputProj k) = _ from hSquare k]
  exact hInverse (π k) i j hij

/-- If a clock-corrected square permutes the population projectors,
the forward populations are inverse-clocked populations up to relabelling.
This closes the whole four-label shadow under an invertible matter input. -/
theorem native_fourLabel_isDiagonalB1_of_clockCorrectedSquare_populations
    (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Label) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext Qubit) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (Q : CMatrix Path Path) (hQ : ctx.ω.matrix * Q = 1)
    (n : ℤ) (π : Equiv.Perm Label)
    (hSquare : ∀ k : Label,
      heisenberg (ctx.T * clockLetter ctx ^ (-n) * ctx.T) (outputProj k) = outputProj (π k)) :
    IsDiagonalB1 ctx := by
  exact clockCorrectedSquare_populations_to_isDiagonalB1 ctx n π hSquare
    (fourLabel_inversePopulation_diagonal_of_rightInverse kappa m hB hG hBg e hOrder
      ctx hω hT Q hQ n)

/-- The same population normalizer closes a singular input whenever the
matching inverse-clock word preserves its lifted matter density. -/
theorem native_fourLabel_isDiagonalB1_of_clockCorrectedSquare_invariantDensity
    (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Label) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext Qubit) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (n : ℤ) (π : Equiv.Perm Label)
    (hInvariant : Commute (fourLabelInverseClockWord ctx n)
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix Label Label)))
    (hSquare : ∀ k : Label,
      heisenberg (ctx.T * clockLetter ctx ^ (-n) * ctx.T) (outputProj k) = outputProj (π k)) :
    IsDiagonalB1 ctx := by
  exact clockCorrectedSquare_populations_to_isDiagonalB1 ctx n π hSquare
    (fourLabel_inversePopulation_diagonal_of_invariantDensity kappa m hB hG hBg e hOrder
      ctx hω hT n hInvariant)

private def frameDiagonal (U : CMatrix Path Path) (d : Path → ℂ) : CMatrix Path Path :=
  U * Matrix.diagonal d * Uᴴ

private theorem frameDiagonal_mul (U : CMatrix Path Path) (hU : Uᴴ * U = 1) (d e : Path → ℂ) :
    frameDiagonal U d * frameDiagonal U e = frameDiagonal U (fun p => d p * e p) := by
  unfold frameDiagonal
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal d), Matrix.diagonal_mul_diagonal]

private theorem frameDiagonal_adjoint (U : CMatrix Path Path) (d : Path → ℂ) :
    (frameDiagonal U d)ᴴ = frameDiagonal U (fun p => star (d p)) := by
  simp only [frameDiagonal, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  rfl

private theorem frameDiagonal_smul (U : CMatrix Path Path) (z : ℂ) (d : Path → ℂ) :
    z • frameDiagonal U d = frameDiagonal U (fun p => z * d p) := by
  unfold frameDiagonal
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
  rfl

private theorem frameDiagonal_sum {ι : Type*} [Fintype ι] (U : CMatrix Path Path) (d : ι → Path → ℂ) :
    (∑ i : ι, frameDiagonal U (d i)) = frameDiagonal U (fun p => ∑ i : ι, d i p) := by
  unfold frameDiagonal
  rw [← Matrix.sum_mul, ← Matrix.mul_sum]
  congr 2
  ext p q
  by_cases h : p = q
  · subst q
    simp [Matrix.sum_apply]
  · simp [Matrix.sum_apply, Matrix.diagonal_apply_ne _ h]

private theorem frameDiagonal_pullback (U : CMatrix Path Path) (hU : Uᴴ * U = 1) (d : Path → ℂ) :
    Uᴴ * frameDiagonal U d * U = Matrix.diagonal d := by
  unfold frameDiagonal
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul, Matrix.mul_one]

private theorem frameDiagonal_trace (U : CMatrix Path Path) (hU : Uᴴ * U = 1) (d : Path → ℂ) :
    (frameDiagonal U d).trace = ∑ p : Path, d p := by
  rw [frameDiagonal, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.trace_diagonal]

private theorem frameDiagonal_zero_of_commute_trace (U R : CMatrix Path Path)
    (hU : Uᴴ * U = 1)
    (p₀ : Path) (hReach : ∀ p : Path, Relation.ReflTransGen
      (fun a b : Path => (Uᴴ * R * U) a b ≠ 0 ∨ (Uᴴ * R * U) b a ≠ 0) p₀ p)
    (d : Path → ℂ) (hComm : Commute R (frameDiagonal U d))
    (hTrace : (frameDiagonal U d).trace = 0) :
    ∀ p : Path, d p = 0 := by
  have hC : Commute (Uᴴ * R * U) (Matrix.diagonal d) := by
    change (Uᴴ * R * U) * Matrix.diagonal d = Matrix.diagonal d * (Uᴴ * R * U)
    have h := congrArg (fun A : CMatrix Path Path => Uᴴ * A * U) hComm.eq
    change Uᴴ * (R * (U * Matrix.diagonal d * Uᴴ)) * U =
      Uᴴ * ((U * Matrix.diagonal d * Uᴴ) * R) * U at h
    simpa only [Matrix.mul_assoc, hU, Matrix.mul_one, Matrix.one_mul,
      ← Matrix.mul_assoc Uᴴ U] using h
  have hStep (a b : Path) (hab : (Uᴴ * R * U) a b ≠ 0) : d b = d a := by
    have hh := congrFun (congrFun hC.eq a) b
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at hh
    apply mul_left_cancel₀ hab
    simpa only [mul_comm (d a)] using hh
  have hConst (p : Path) : d p = d p₀ := by
    induction hReach p with
    | refl => rfl
    | @tail a b _ hab ih =>
      rcases hab with hab | hba
      · exact (hStep a b hab).trans ih
      · exact (hStep b a hba).symm.trans ih
  have hn : (Fintype.card Path : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card Path ≠ 0)
  rw [frameDiagonal_trace U hU, show d = fun _ => d p₀ from funext hConst] at hTrace
  have hZ : d p₀ = 0 := (mul_eq_zero.mp (by simpa using hTrace : (Fintype.card Path : ℂ) * d p₀ = 0)).resolve_left hn
  intro p
  rw [hConst, hZ]

private theorem block_mul_diagonal_tensor_right (A : WholeMatrix)
    (M : CMatrix Path Path) (d : Label → ℂ) (i j : Label) :
    matterBlock (A * (M ⊗ₖ Matrix.diagonal d)) i j = d j • (matterBlock A i j * M) := by
  rw [matterBlock_mul, Finset.sum_eq_single j]
  · rw [matterBlock_kronecker, Matrix.diagonal_apply_eq, Matrix.mul_smul]
  · intro l _ hl
    rw [matterBlock_kronecker, Matrix.diagonal_apply_ne _ hl, zero_smul, Matrix.mul_zero]
  · simp

private theorem block_orderObservable_mul (A : WholeMatrix) (i j : Label) :
    matterBlock (orderObservable * A) i j = orderValue i.1 • matterBlock A i j := by
  rw [orderObservable_diagonal]
  ext p q
  simp only [matterBlock, Matrix.submatrix_apply, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]

/-- Any finite number of occupied control arms closes under a common
matter basis when the graph of nonzero relative-clock entries is connected.
The same frame diagonalizes the input and each terminal matter block.
This hypothesis allows either comparison sign on each occupied arm,
with no full-rank assumption. -/
theorem native_fourLabel_isDiagonalB1_of_commonFrame_connectedClock
    (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Label) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext Qubit) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (U : CMatrix Path Path) (hU : Uᴴ * U = 1)
    (p₀ : Path) (hReach : ∀ p : Path, Relation.ReflTransGen
      (fun a b : Path => (Uᴴ * relativeClock ctx * U) a b ≠ 0 ∨
        (Uᴴ * relativeClock ctx * U) b a ≠ 0) p₀ p)
    (w : Path → ℂ) (hDensity : ctx.ω.matrix = U * Matrix.diagonal w * Uᴴ)
    (V : Path → CMatrix Label Label)
    (hBlocks : ∀ i j : Label, matterBlock ctx.T i j =
      U * Matrix.diagonal (fun p => V p i j) * Uᴴ) :
    IsDiagonalB1 ctx := by
  by_contra hStrict
  obtain ⟨ε,K,hε,_,_,_,hJ⟩ :=
    native_fourLabel_comparison_parity kappa m hB hG hBg e hOrder ctx hω hT hStrict
  have hε' : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hRoute (p : Path) (i k : Label) (hv : V p i k ≠ 0) :
      orderValue i.1 * w p = (ε * parityValue k) * (Uᴴ * (K * ctx.ω.matrix) * U) p p := by
    have hJ' := congrArg (fun A : WholeMatrix => ctx.T * A) hJ
    change ctx.T * (reachedOrderObservable ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix Label Label))) =
      ctx.T * ((K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal (fun k => ε * parityValue k)) at hJ'
    rw [← Matrix.mul_assoc, ← order_intertwines_terminal, Matrix.mul_assoc orderObservable,
      ← Matrix.diagonal_one] at hJ'
    have h := congrArg (fun A : WholeMatrix => matterBlock A i k) hJ'
    change matterBlock (orderObservable * (ctx.T * (ctx.ω.matrix ⊗ₖ Matrix.diagonal (fun _ => 1)))) i k =
      matterBlock (ctx.T * ((K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal (fun k => ε * parityValue k))) i k at h
    rw [block_orderObservable_mul, block_mul_diagonal_tensor_right, one_smul,
      block_mul_diagonal_tensor_right, hBlocks] at h
    have hh := congrArg (fun A : CMatrix Path Path => (Uᴴ * A * U) p p) h
    change (Uᴴ * (orderValue i.1 • (frameDiagonal U (fun p => V p i k) * ctx.ω.matrix)) * U) p p =
      (Uᴴ * ((ε * parityValue k) •
        (frameDiagonal U (fun p => V p i k) * (K * ctx.ω.matrix))) * U) p p at hh
    have hL : frameDiagonal U (fun p => V p i k) * ctx.ω.matrix =
        frameDiagonal U (fun p => V p i k * w p) := by
      rw [show ctx.ω.matrix = frameDiagonal U w from hDensity, frameDiagonal_mul U hU]
    rw [hL, frameDiagonal_smul, frameDiagonal_pullback U hU, Matrix.diagonal_apply_eq] at hh
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, frameDiagonal,
      ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ, hU,
      Matrix.one_mul, Matrix.mul_assoc (Matrix.diagonal _), Matrix.mul_assoc (Matrix.diagonal _),
      Matrix.diagonal_mul] at hh
    apply mul_left_cancel₀ hv
    linear_combination hh
  have hParity (k l : Label) (hne : k ≠ l) (ho : k.1 = l.1) :
      parityValue k ≠ parityValue l := fun he => hne (parity_eq_of_sameOrder k l ho he)
  have hSeparate (p : Path) (hp : w p ≠ 0) (i k l : Label)
      (hne : k ≠ l) (ho : k.1 = l.1) (hk : V p i k ≠ 0) : V p i l = 0 := by
    by_contra hl
    have hh := (hRoute p i k hk).symm.trans (hRoute p i l hl)
    let x := (Uᴴ * (K * ctx.ω.matrix) * U) p p
    have hx : x ≠ 0 := by
      intro hx
      have hz := hRoute p i k hk
      change orderValue i.1 * w p = (ε * parityValue k) * x at hz
      rw [hx, mul_zero] at hz
      have ho : orderValue i.1 ≠ 0 := by unfold orderValue; split <;> norm_num
      exact (mul_ne_zero ho hp) hz
    exact hParity k l hne ho (mul_left_cancel₀ hε' (mul_right_cancel₀ hx hh))
  have hContract (i j : Label) (hij : i ≠ j) (hOrd : i.1 = j.1) (c : Qubit) :
      ∀ p : Path, (∑ k : Label, (if k.1 = c then (1 : ℂ) else 0) *
          (star (V p j k) * w p * V p i k)) = 0 := by
    let d (p : Path) := ∑ k : Label, (if k.1 = c then (1 : ℂ) else 0) *
      (star (V p j k) * w p * V p i k)
    have hWeight : fourLabelInverseClockWeight ctx 0 i.1 = frameDiagonal U w := by
      simpa [fourLabelInverseClockWeight] using hDensity
    have hF (k : Label) : (matterBlock ctx.T j k)ᴴ * fourLabelInverseClockWeight ctx 0 i.1 *
        matterBlock ctx.T i k = frameDiagonal U (fun p => star (V p j k) * w p * V p i k) := by
      rw [hWeight, hBlocks, hBlocks]
      change (frameDiagonal U (fun p => V p j k))ᴴ * frameDiagonal U w *
        frameDiagonal U (fun p => V p i k) = _
      rw [frameDiagonal_adjoint, frameDiagonal_mul U hU, frameDiagonal_mul U hU]
    have hHalf : fourLabelInverseHalfSum ctx 0 c i j = frameDiagonal U d := by
      simp_rw [fourLabelInverseHalfSum, fourLabelInverseMatterSum, hF, frameDiagonal_smul]
      exact frameDiagonal_sum U _
    apply frameDiagonal_zero_of_commute_trace U (relativeClock ctx) hU p₀ hReach d
    · rw [← hHalf]
      exact fourLabel_inverseClocked_commute_R kappa m hB hG hBg e hOrder ctx hω hT 0 c i j hij hOrd
    · rw [← hHalf, fourLabelInverseHalfSum, fourLabelInverseMatterSum, Matrix.trace_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Matrix.trace_smul, fourLabel_inverseBlock_trace_zero kappa m hB hG hBg e hOrder
        ctx hω hT 0 i j k hij hOrd, smul_zero]
  have hColumn (p : Path) (hp : w p ≠ 0) (i j k : Label)
      (hne : i ≠ j) (hi : V p i k ≠ 0) : V p j k = 0 := by
    by_contra hj
    have hOrd : i.1 = j.1 := orderValue_injective (mul_right_cancel₀ hp
      ((hRoute p i k hi).trans (hRoute p j k hj).symm))
    have hh := hContract i j hne hOrd k.1 p
    rw [Finset.sum_eq_single k] at hh
    · have he : star (V p j k) * w p * V p i k = 0 := by simpa using hh
      exact (mul_ne_zero (mul_ne_zero (by simpa using hj) hp) hi) he
    · intro l _ hl
      by_cases ho : l.1 = k.1
      · simp [hSeparate p hp i k l (Ne.symm hl) ho.symm hi]
      · simp [ho]
    · simp
  have hRowZero (p : Path) (hp : w p ≠ 0) (k i j : Label) (hij : i ≠ j) :
      star (V p k i) * V p k j = 0 := by
    by_cases hi : V p k i = 0
    · simp [hi]
    · have hOne : matterBlock (1 : WholeMatrix) i j = 0 := by
        ext a b
        simp [matterBlock, Prod.mk.injEq, hij]
      have hGram := congrArg (fun A : WholeMatrix => matterBlock A i j) (ctx.hG_unit _ ctx.hT_mem).1
      change matterBlock (ctx.Tᴴ * ctx.T) i j = matterBlock (1 : WholeMatrix) i j at hGram
      rw [matterBlock_mul, hOne] at hGram
      simp_rw [matterBlock_adjoint, hBlocks] at hGram
      change (∑ l : Label, (frameDiagonal U (fun p => V p l i))ᴴ *
        frameDiagonal U (fun p => V p l j)) = 0 at hGram
      simp_rw [frameDiagonal_adjoint, frameDiagonal_mul U hU, frameDiagonal_sum] at hGram
      have hh := congrArg (fun A : CMatrix Path Path => (Uᴴ * A * U) p p) hGram
      dsimp only at hh
      rw [frameDiagonal_pullback U hU, Matrix.diagonal_apply_eq,
        Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply, Finset.sum_eq_single k] at hh
      · exact hh
      · intro l _ hl
        simp [hColumn p hp k l i (Ne.symm hl) hi]
      · simp
  apply hStrict
  apply (isDiagonalB1_iff_effects_diag ctx).mpr
  intro k i j hij
  rw [effect_eq_traceMatter]
  change shadowCompression ctx (heisenberg ctx.T (outputProj k)) i j = 0
  rw [outputProj_diagonal, compression_dressed_tensor_diag, Matrix.one_mul, Finset.sum_eq_single k]
  · simp only [↓reduceIte, one_smul]
    rw [hBlocks, hBlocks]
    change (frameDiagonal U (fun p => V p k j) * ctx.ω.matrix *
      (frameDiagonal U (fun p => V p k i))ᴴ).trace = 0
    rw [show ctx.ω.matrix = frameDiagonal U w from hDensity, frameDiagonal_adjoint,
      frameDiagonal_mul U hU, frameDiagonal_mul U hU, frameDiagonal_trace U hU]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hp : w p = 0
    · simp [hp]
    · calc
        _ = w p * (star (V p k i) * V p k j) := by ring
        _ = 0 := by rw [hRowZero p hp k i j hij, mul_zero]
  · intro l _ hl
    simp [hl]
  · simp

end InverseClock

/-!
## Exact sector controls

Use order-first mediator labels `00,01,10,11` and matter basis `00,01,10,11`.
The sources are the Type I weights `(3/4,1/4,0,0)`, the product of two
`diag(7/8,1/8)` factors, the classical-classical weights `(3/4,0,0,1/4)`,
and the equal mixture of `u ⊗ u` and `v ⊗ v` projectors with
`u = (√3,1)/2` and `v = (√3,-1)/2`.

The distinguishing clock `D` uses `X,X` at order zero and `Z,Z` at order
one. For every source, both marginal matrices fail to commute with the
respective relative clock `ZX`. The aligned clock uses `P,P` and
`Pᴴ,Pᴴ` with `P = diag(1,i)`. The terminal `C` flips order controlled by
bus and has order pullback `I ⊗ F`. The A-controlled letter `R` rotates
`00,11` on matter bit zero, with cosine `3/5` and sine `4/5`. The
A-controlled letter `W` transposes `00,01` on matter bit one. The letter
`W₀` is the same transposition independent of matter.

Exact Gaussian-rational elimination closed the span of the sixteen
matter matrix units and four mediator populations under conjugation
by the listed generators. Invariance under adjoints follows from
finite dimensionality and injectivity. The reported compressed ranks
include the four diagonal seeds.

| Generators | Orbit rank | Compressed rank | Cross-sector leakage |
| --- | ---: | ---: | --- |
| `D,W₀,C`, all sources | 43 | 4 | none |
| Aligned clock, `R,W`, first three sources | 88 | 5 | none |
| Aligned clock, `R,W`, nonorthogonal source | 88 | 10 | present |
| Aligned clock, `R,W,C`, first three sources | 125 | 7 | present |
| Aligned clock, `R,W,C`, nonorthogonal source | 125 | 10 | present |
| `D,R,W,C`, all sources | 157 | 10 | present |

Neither `W` nor `W₀` preserves or cleanly exchanges parity. In the
rank-five case the only active pair is `00,11`, and the candidate
terminal `W` preserves the order sign. The rank-four example has the
literal parity comparison and a diagonal shadow. These examples test
the implications from cross-sector vanishing and from the single-edge
lock, with the stated hypotheses in each row.

For a parity-preserving comparison control, swap matter bit A with
order within each fixed parity and then flip order in negative parity.
Its order pullback is `Z_A ⊗ I_B ⊗ F`. Adding an output bus flip gives a
parity-exchanging terminal with the same order pullback. A bus-preserving
terminal flipping order by the XOR of A and bus also has this comparison
and mixes parity. All three have diagonal weighted population effects
and PPT output on the maximally mixed mediator for each tested source.
The orbit of the first terminal and `D` has rank 99 and compressed rank
8, with all cross-sector entries zero.

For the enlarged-domain entangling control, use the Bell encoder on
matter with the mediator unchanged. A parity-preserving local circuit
implements it by swapping A with order inside each sector, using that
order as the control of a CNOT on B, and swapping back, preceded by
Hadamard on A. On the same maximally mixed mediator its least partial
transpose eigenvalues are `-1/4,-17/64,-1/4,-1/8` in source order.
Its order pullback is the initial order sign, which differs on the
two labels in either parity sector.
-/

/-!
## Exact comparison and inverse population controls

Use the four source states from the previous section. Let `C` be the
bus-controlled order flip and `Xo` the unconditional order flip.
The real rotations `Rp` and `Rm` act on the positive and negative
parity pairs, with cosine `3/5` and upper-right entry `-4/5`.
The scalar control is `I ⊗ C Rp`. The split controls are
`Π ⊗ C Rp + (I-Π) ⊗ Xo C R`, with `R = I` for a single edge
and `R = Rm` for two edges. The plus matter projection `Π` is the
bit-zero projector at B for Type I and at A for mixed–mixed and
classical–classical. For nonorthogonal Type II it projects onto
`(3,0,0,1)/√10`. Write `wp = tr(Π ω)` and `wm = 1-wp`, with
`wp = 1` in the scalar control.

Each terminal obeys the exact weighted comparison. Its compressed
population span with the four diagonal seeds has rank five and
each of the four Gram matrices passes all block principal-minor tests.
For output `00` the active entries are `-12 wp / 25` and, in the
two-edge control, `12 wm / 25`. The inverse output-`00` population
has forbidden entry `12 wp / 25` at `00,01`. The dressed order
comparison `Dᴴ J D` compresses diagonally in every control.
The full orbit and compressed ranks for the alphabet generated by
`D` and the terminal are as follows.

| Source | Scalar single edge | Split single edge | Split two edges |
| --- | --- | --- | --- |
| Type I | (99,10) | (245,16) | (169,16) |
| Mixed–mixed | (99,10) | (245,16) | (169,16) |
| Classical–classical | (99,10) | (245,16) | (169,16) |
| Nonorthogonal Type II | (99,10) | (183,16) | (207,16) |

A controlled terminal with more than one arm per sign can cancel the
bare inverse overlaps. In a computational matter basis, use the rotations
`(3/5,4/5)` and `(5/13,-12/13)` in the two B-basis arms of each
sign and left-multiply the second arm by the `00,01` output transposition.
The B weights `(125,169)/294` make every bare inverse population
diagonal. For Type I and mixed–mixed scalar controls the forward
output-`00` positive edge is (-20/49). For a mixed–mixed split
control with A weights ((7/8,1/8)) the two edges are (-5/14,5/98).
The clock-dressed inverse `Tᴴ D` returns the forbidden entry
(528/4225) in the scalar controls and (66/4225) in the split one.

A second clock on the same tuned circuit keeps these inverse population
weights fixed. Use A branches `(Z,X)` and B branches `(U,Z)`,
where `U = (4X+3Z)/5` and the B Bloch vector is
`((4/3) rz,1/7,rz)` with `rz = -22/147`. Both powered inverse
population probes are diagonal, since this clock squares to identity.
The inverse matter probe `E_{00,01} ⊗ I` has forbidden entry
(484/9555-33i/910) for scalar Type I and (121/2730-33i/1040)
for split mixed–mixed. Their full orbit and compressed ranks are
`(159,10)` and `(254,16)`.

Postcompose the scalar single-edge and split two-edge terminals with
the Bell encoder on matter. This leaves the reached comparison and
all four terminal Gram matrices unchanged. On mediator `I/4`, the
least partial-transpose eigenvalues are `-1/4, -17/64, -1/4, -1/8`
for the four sources, for either terminal family. With the clock
`D`, the orbit and compressed ranks are `(160,10)` for the scalar
controls and `(256,16)` for the split controls. Each has a forbidden
same-order inverse population entry already at output label `00`.

Finally, for the orbit generated by `D` and `I ⊗ C`, the comparison
is literal and the orbit rank is 43. The matter probe with
`O = Z ⊗ Z` lies in the orbit. Its product with reached order
and the reached probe `O ⊗ F` are outside it. The diagonal
label blocks of any orbit element have constant pairing with `O`,
because the two clock branches commute with `O` and
the population seeds have zero pairing with it.
-/

/-!
## Exact signed inverse controls

These SymPy controls test the inverse conditions on a single unitary and
a single state per row. Mediator and matter indices are both ordered
`00,01,10,11`. Write `C` for the column permutation `[0,3,2,1]`,
`Xo` for `[2,3,0,1]`, `S` for `[1,0,2,3]`, and `G` for
`diag(1,-1,1,1)`, all on the mediator. Let `Rij(t)` be the identity
off the ordered pair `i,j` and have block `[[c,-s],[s,c]]` there, where
`c=(√(1+2t)+√(1-2t))/2` and `s=(√(1+2t)-√(1-2t))/2`.
Use `ctrl(V) = ∑a |a⟩⟨a| ⊗ V_a` in the computational matter basis.
Let `U` be the real Hadamard on each matter pair `(00,11),(01,10)`.
The clock branches `L0 = Z⊗Z, L1 = X⊗X` are used except where specified.

* For scalar comparison on Type I, mixed–mixed and classical–classical,
  let `a,b` be the first two occupied indices with weights `w_a,w_b`.
  Take `V_a = C R03(w_b/10)`, `V_b = S C R03(-w_a/10)` and the
  other arms `C`. Use `T = ctrl(V)(Uᴴ⊗I)` and `K = I`.
* For split comparison on mixed–mixed, use `T = ctrl(V)(Uᴴ⊗I)`
  and `K=Z⊗Z`. Use the preceding two-arm tuning on the even
  matter pair `(0,3)`, and on the odd pair `(1,2)` use `Xo C`
  in place of `C` and rotate `(1,2)` for the two-edge control.
  The single-edge control uses `Xo C` in both odd matter arms.
* For split comparison on Type I, take `T = ctrl(V)(U_iᴴ⊗I)`,
  where `U_i` is `U` with columns reordered as `[0,3,1,2]`.
  The arms are `C R03(1/40), S C R03(-3/40), M, M` with
  `M = Xo C` or `Xo C R12(12/25)`. Use `K=Z⊗Z`.
* For split comparison on classical–classical, use
  `T=(I⊗X⊗I_mediator)ctrl(V)` with `K=Z⊗I`.
  The arms are `C R03(12/25), C, Xo C, M` with `M` as above.
  The matter output flip sends the two occupied input arms to the
  zero-weight inverse arms. Both branch clocks preserve this separation.
* For nonorthogonal Type II, the columns of the matter frame `E` are
  `(3,0,0,1)/√10, (1,0,0,-3)/√10, (0,1,1,0)/√2, (0,1,-1,0)/√2`.
  Let `Vout` be `E` times a real Hadamard on each successive pair.
  Take `T=(Vout⊗I)ctrl(V)(Eᴴ⊗I)` with the first two arms
  `C R03(12/25), G C R03(12/25)`. The last two are
  `C,C` (scalar), `Xo C,Xo C` (split single), or
  `M,G M` (split two). Use `K=I` or `K=Z⊗Z` as applicable.
  The clock branches are `diag(1,i)⊗diag(1,-i)` and
  `diag(i,1)⊗diag(-i,1)`. The relative clock is `Z⊗Z`;
  the source has coherence between distinct relative eigenrays on
  each individual site.

All controls below pass unitarity, the literal weighted comparison
with `ε=1`, both same-order inverse matter identities, both
order-filtered relative commutators, and inverse population diagonality.
Each individual same-order inverse block product also has trace zero.
The powers checked are `0,1,2,3`, with `D^4=I` checked exactly,
so these certificates cover every signed power. In every row both
terminal readouts have the displayed pair of entries.

| Source | Scalar single edge | Split single edge | Split two edges |
| --- | --- | --- | --- |
| Type I | `(-3/80,0)` | `(-3/40,0)` | `(-3/40,6/25)` |
| Mixed–mixed | `(-259/10240,0)` | `(-125/2048,0)` | `(-125/2048,49/10240)` |
| Classical–classical | `(-1/10,0)` | `(-18/25,0)` | `(-18/25,6/25)` |
| Nonorthogonal Type II | `(-3/5,0)` | `(-3/5,0)` | `(-3/5,9/25)` |

All terminal population seeds pass the line test. All terminal matter
seeds also pass for scalar and split classical–classical, every
nonorthogonal Type II row, and split single-edge Type I and mixed–mixed.
The other rows have earlier terminal matter failures. In the passing
rows the off-diagonal line is generated by the terminal output-`00`
population. Longer signed-word tests give the following obstructions.

* The output-`00` population pulled back by `T²` has a forbidden entry
  on `(00,01)` in the scalar rows and in the split mixed–mixed and
  nonorthogonal rows. The latter give `-6/25` or `-12/125` in the
  split single- and two-edge cases. Mixed–mixed split two also gives
  `49√1565/1638400` on `(00,10)`.
* For split Type I, the same population gives `-1/160` on `(10,11)`
  in the single-edge case and
  `(-36+9√85+9√115)/1000` on `(00,10)` in the two-edge case.
* For split classical–classical, the single-edge control survives
  the `T²` seed checks. Pulling back the matter unit `E_{00,11}⊗I`
  by `T D Tᴴ` gives `-1` on `(00,10)`. The split two-edge control
  fails the ratio lock on the `T²` output-`00` population, with
  residual `-27/625` when `H` is the terminal output-`00` population
  with its diagonal removed.
* Adjoining either one-site matter/bus swap violates confinement.
  Both local swaps have operator Schmidt rank four. Each pulls back its
  site's Pauli `X` to bus `X`, with compressed entry `1` on `(00,01)`
  for each source.

The common-frame closure uses zero trace and relative commutation
jointly. In the common frame, commutation makes the diagonal of every
half-sum constant along a nonzero matrix entry of the relative clock.
Connectivity gives one constant and zero trace sets it to zero.
On an occupied arm, the weighted comparison routes each input label
to one order and gives opposite routing on the two labels of a fixed
input order. This isolates one term per half-sum and makes the
occupied terminal arms label-monomial. With `L0=Z⊗Z, L1=H⊗H` and
`H` the qubit Hadamard, every relative-clock entry is nonzero in the
computational frame. On the mixed–mixed source the common-frame arms
`C R03(12/25), C, C, C` give commutator entry `147/800` at matter
`(00,01)` in the order-zero half-sum for output pair `(00,01)`.
-/

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativePairsClose
