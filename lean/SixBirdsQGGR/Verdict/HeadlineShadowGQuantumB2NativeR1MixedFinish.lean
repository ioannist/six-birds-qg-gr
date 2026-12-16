import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedUncond
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12SingleOrderClose

/-!
# Local-word returns and controls for low-rank strict B2

An admitted circuit can have active letters at both sites while each
invariant mediator block factors across its own matter cut. Coherences
between invariant blocks are invisible to the terminal partial trace.

For the four-label scalar comparison, faithfulness and a whole-order
transporting terminal square give two simultaneous sign intertwinings.
The two input signs then determine the input mediator label of each
nonzero terminal row. The terminal populations are diagonal.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedFinish

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGQuantumContext HeadlineShadowGQFTExclusion HeadlineShadowGDecision
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2Ge3ZeroWrapper
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR12ActiveClose HeadlineShadowGQuantumB2NativeR12Master
open HeadlineShadowGQuantumB2NativeR1Mixed HeadlineShadowGQuantumB2NativeR1MixedClose
open HeadlineShadowGQuantumB2NativeR1MixedUncond

open private opposite_bus_pair terminal_population_zero_of_sign_ne
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedUncond
open private matterBlock matterBlock_mul matterBlock_kronecker
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private unitPopulation_zero_power_eq_effect trace_mul_unit
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedClose
open private strict_phase_not_diagonal
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12ActiveClose

private abbrev Label (B : Type) := Qubit × B
private abbrev QMat := CMatrix Qubit Qubit
private abbrev Matter := CMatrix Path Path
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))

section BlockLocalWord

variable {B S : Type} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]

private def blockEmbedding (block : Label B → S) (c : S) :
    {i : Label B // block i = c} ↪ Label B :=
  ⟨Subtype.val, Subtype.val_injective⟩

omit [DecidableEq B] [Fintype S] in
private theorem block_preservation_mul (block : Label B → S) (V W : Gate B)
    (hV : ∀ p q : Whole (Label B), block p.2 ≠ block q.2 → V p q = 0)
    (hW : ∀ p q : Whole (Label B), block p.2 ≠ block q.2 → W p q = 0) :
    ∀ p q : Whole (Label B), block p.2 ≠ block q.2 → (V * W) p q = 0 := by
  intro p q hn
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro r _
  by_cases hr : block r.2 = block q.2
  · rw [hV p r (hr ▸ hn), zero_mul]
  · rw [hW r q hr, mul_zero]

omit [Fintype S] in
private theorem localCircuit_preserves_blocks (block : Label B → S)
    (word : List (LocalLetter B))
    (hWord : ∀ l ∈ word, ∀ p q : Whole (Label B),
      block p.2 ≠ block q.2 → l.toMatrix p q = 0) :
    ∀ p q : Whole (Label B),
      block p.2 ≠ block q.2 → localCircuit word p q = 0 := by
  induction word with
  | nil =>
    exact fun p q h => Matrix.one_apply_ne (fun e => h (e ▸ rfl))
  | cons l tail ih =>
    exact block_preservation_mul block _ _
      (ih fun l hl => hWord l (List.mem_cons_of_mem _ hl))
      (hWord l (List.mem_cons_self ..))

private def siteCutLayout (M : Type) : ProcessEmbedding.Lab → Whole M ≃ Qubit × (Qubit × M)
  | .a => bgLayout
  | .b => agLayout

/-- The tensor product across the cut separating the specified matter
site from the other site and the bus. -/
def siteCutTensor {M : Type} (site : ProcessEmbedding.Lab) (U : QMat)
    (V : CMatrix (Qubit × M) (Qubit × M)) : CMatrix (Whole M) (Whole M) :=
  (U ⊗ₖ V).submatrix (siteCutLayout M site) (siteCutLayout M site)

private theorem siteCutTensor_one {M : Type} [DecidableEq M] (site : ProcessEmbedding.Lab) :
    siteCutTensor site 1 (1 : CMatrix (Qubit × M) (Qubit × M)) = 1 := by
  rw [siteCutTensor, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

private theorem siteCutTensor_mul {M : Type} [Fintype M]
    (site : ProcessEmbedding.Lab) (U A : QMat) (V C : CMatrix (Qubit × M) (Qubit × M)) :
    siteCutTensor site U V * siteCutTensor site A C = siteCutTensor site (U * A) (V * C) := by
  simp only [siteCutTensor, Matrix.submatrix_mul_equiv, Matrix.mul_kronecker_mul]

private theorem siteCutTensor_adj {M : Type} (site : ProcessEmbedding.Lab) (U : QMat)
    (V : CMatrix (Qubit × M) (Qubit × M)) :
    (siteCutTensor site U V)ᴴ = siteCutTensor site Uᴴ Vᴴ := by
  rw [siteCutTensor, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker]
  rfl

private theorem siteCut_product_output {M : Type} [Fintype M]
    (site : ProcessEmbedding.Lab) (U : QMat) (V : CMatrix (Qubit × M) (Qubit × M))
    (L R : QMat) (hL : L.PosSemidef) (hR : R.PosSemidef)
    (ρ : CMatrix M M) (hρ : ρ.PosSemidef) :
    IsPSDProductSum (partialTraceRight
      (siteCutTensor site U V * ((L ⊗ₖ R) ⊗ₖ ρ) * (siteCutTensor site U V)ᴴ)) := by
  have hIn : (L ⊗ₖ R) ⊗ₖ ρ = match site with
      | .a => siteCutTensor .a L (R ⊗ₖ ρ)
      | .b => siteCutTensor .b R (L ⊗ₖ ρ) := by
    cases site <;> ext ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩ <;>
      simp only [siteCutTensor, siteCutLayout, agLayout, bgLayout, Matrix.submatrix_apply,
        Equiv.coe_fn_mk, Matrix.kroneckerMap_apply] <;> ring
  have hRead (X : QMat) (Y : CMatrix (Qubit × M) (Qubit × M)) :
      partialTraceRight (siteCutTensor site X Y) = match site with
      | .a => X ⊗ₖ partialTraceRight Y
      | .b => partialTraceRight Y ⊗ₖ X := by
    cases site <;> ext ⟨a,b⟩ ⟨c,d⟩ <;>
      simp only [partialTraceRight, siteCutTensor, siteCutLayout, agLayout, bgLayout,
        Matrix.submatrix_apply, Equiv.coe_fn_mk, Matrix.kroneckerMap_apply, Finset.mul_sum,
        Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [siteCutTensor_adj, hIn]
  cases site
  · rw [siteCutTensor_mul, siteCutTensor_mul, hRead]
    exact isPSDProductSum_single (hL.mul_mul_conjTranspose_same U)
      (partialTraceRight_positive _ ((hR.kronecker hρ).mul_mul_conjTranspose_same V))
  · rw [siteCutTensor_mul, siteCutTensor_mul, hRead]
    exact isPSDProductSum_single
      (partialTraceRight_positive _ ((hL.kronecker hρ).mul_mul_conjTranspose_same V))
      (hR.mul_mul_conjTranspose_same U)

private theorem siteCut_output_sep {M : Type} [Fintype M]
    (site : ProcessEmbedding.Lab) (U : QMat) (V : CMatrix (Qubit × M) (Qubit × M))
    (ω : Matter) (hω : Classification.SeparableMatrix ω)
    (ρ : CMatrix M M) (hρ : ρ.PosSemidef) :
    IsPSDProductSum (partialTraceRight
      (siteCutTensor site U V * (ω ⊗ₖ ρ) * (siteCutTensor site U V)ᴴ)) := by
  obtain ⟨ι, _, L, R, hL, hR, hSum⟩ := isPSDProductSum_of_separable hω
  let W := siteCutTensor site U V
  let F : Matter →ₗ[ℂ] CMatrix (Whole M) (Whole M) :=
    { toFun := fun X => W * (X ⊗ₖ ρ) * Wᴴ
      map_add' := by intros; simp only [Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul]
      map_smul' := by
        intros
        simp only [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  let readout := (partialTraceRightLinear M).comp F
  change IsPSDProductSum (readout ω)
  rw [hSum, map_sum]
  exact Finset.sum_induction _ IsPSDProductSum (fun _ _ => isPSDProductSum_add)
    isPSDProductSum_zero fun i _ => siteCut_product_output site U V _ _ (hL i) (hR i) ρ hρ

omit [Fintype S] [DecidableEq S] in
private theorem restrict_localCircuit_siteCut
    (block : Label B → S) (c : S) (site : ProcessEmbedding.Lab)
    (word : List (LocalLetter B))
    (hWord : ∀ l ∈ word, ∀ p q : Whole (Label B),
      block p.2 ≠ block q.2 → l.toMatrix p q = 0)
    (hFact : ∀ l ∈ word, ∃ U V, componentRestriction (blockEmbedding block c)
      (blockEmbedding block c) l.toMatrix = siteCutTensor site U V) :
    ∃ U V, componentRestriction (blockEmbedding block c) (blockEmbedding block c)
      (localCircuit word) = siteCutTensor site U V := by
  let e := blockEmbedding block c
  change ∃ U V, componentRestriction e e (localCircuit word) = siteCutTensor site U V
  induction word with
  | nil =>
    refine ⟨1, 1, ?_⟩
    rw [localCircuit, siteCutTensor_one]
    ext ⟨p,i⟩ ⟨q,j⟩
    simp [componentRestriction, e, Matrix.one_apply, Prod.mk.injEq, blockEmbedding,
      Subtype.coe_inj]
  | cons l tail ih =>
    obtain ⟨U,V,hTail⟩ := ih
      (fun x hx => hWord x (List.mem_cons_of_mem _ hx))
      (fun x hx => hFact x (List.mem_cons_of_mem _ hx))
    obtain ⟨A,C,hLetter⟩ := hFact l (List.mem_cons_self ..)
    change componentRestriction e e l.toMatrix = _ at hLetter
    refine ⟨U * A,V * C,?_⟩
    rw [localCircuit, componentRestriction_mul e e e _ _, hTail, hLetter, siteCutTensor_mul]
    intro p q j i hj
    exact hWord l (List.mem_cons_self ..) _ _ (fun h => hj ⟨⟨j,h.trans i.property⟩,rfl⟩)

private theorem partialTraceRight_pinch_of_preserves_blocks
    (block : Label B → S) (W : Gate B)
    (hW : ∀ p q : Whole (Label B), block p.2 ≠ block q.2 → W p q = 0)
    (ω : Matter) (ρ : CMatrix (Label B) (Label B)) :
    partialTraceRight (W * (ω ⊗ₖ ρ) * Wᴴ) =
      ∑ c, partialTraceRight (W * (ω ⊗ₖ componentBlock block c ρ) * Wᴴ) := by
  rw [← partialTraceRight_sum]
  simp_rw [← Matrix.sum_mul, ← Matrix.mul_sum]
  have hSum : (∑ c, ω ⊗ₖ componentBlock block c ρ) = ω ⊗ₖ componentPinch block ρ := by
    ext ⟨p,i⟩ ⟨q,j⟩
    simp [componentPinch, Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
  rw [hSum]
  ext p q
  simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : block k ≠ block x.2
  · rw [hW (q,k) x hx, star_zero, mul_zero, mul_zero]
  · congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : block k ≠ block y.2
    · rw [hW (p,k) y hy, zero_mul, zero_mul]
    · rw [componentPinch_apply, if_pos ((not_not.mp hy).symm.trans (not_not.mp hx))]

/-- Every mediator block can have its own fixed matter cut. Within that
block the other matter qubit may undergo arbitrary local operations.
The conclusion holds for coherent inputs across the blocks. -/
theorem localCircuit_blockwise_siteCut_sep
    (block : Label B → S) (site : S → ProcessEmbedding.Lab)
    (word : List (LocalLetter B))
    (hWord : ∀ l ∈ word, ∀ p q : Whole (Label B),
      block p.2 ≠ block q.2 → l.toMatrix p q = 0)
    (hFact : ∀ c, ∀ l ∈ word, ∃ U V,
      componentRestriction (blockEmbedding block c) (blockEmbedding block c) l.toMatrix =
        siteCutTensor (site c) U V)
    (ω : Matter) (hω : Classification.SeparableMatrix ω)
    (ρ : CMatrix (Label B) (Label B)) (hρ : ρ.PosSemidef) :
    IsPSDProductSum (partialTraceRight
      (localCircuit word * (ω ⊗ₖ ρ) * (localCircuit word)ᴴ)) := by
  let W := localCircuit word
  have hW := localCircuit_preserves_blocks block word hWord
  change IsPSDProductSum (partialTraceRight (W * (ω ⊗ₖ ρ) * Wᴴ))
  rw [partialTraceRight_pinch_of_preserves_blocks block W hW]
  refine Finset.sum_induction _ IsPSDProductSum (fun _ _ => isPSDProductSum_add)
    isPSDProductSum_zero fun c _ => ?_
  let e := blockEmbedding block c
  have hSupport (j : Label B) : j ∈ Set.range e ↔ block j = c := by
    constructor
    · rintro ⟨i,rfl⟩
      exact i.property
    · exact fun h => ⟨⟨j,h⟩,rfl⟩
  have hOut (p q : Path) (j : Label B) (i : {i : Label B // block i = c})
      (hj : j ∉ Set.range e) : W (p,j) (q,e i) = 0 :=
    hW _ _ (fun h => hj ((hSupport j).mpr (h.trans i.property)))
  have hIn (i j : Label B) (h : i ∉ Set.range e ∨ j ∉ Set.range e) :
      componentBlock block c ρ i j = 0 := by
    rw [componentBlock_apply]
    exact if_neg (fun hh => h.elim (fun hi => hi ((hSupport i).mpr hh.1))
      (fun hj => hj ((hSupport j).mpr hh.2)))
  have hρ' : (componentBlock block c ρ).submatrix e e = ρ.submatrix e e := by
    ext i j
    simp [Matrix.submatrix_apply, componentBlock_apply, e, blockEmbedding, i.property, j.property]
  obtain ⟨U,V,hFactW⟩ := restrict_localCircuit_siteCut block c (site c) word hWord (hFact c)
  rw [componentRestriction_partialTrace_eq e e W hOut ω _ hIn, hρ', hFactW]
  exact siteCut_output_sep (site c) U V ω hω _ (hρ.submatrix e)

end BlockLocalWord

/-- A blockwise spectator cut for the actual terminal circuit rules
out the positive headline entanglement threshold. -/
theorem quantum_model_blockwise_siteCut_not_gie
    {B S : Type} [Fintype B] [DecidableEq B] [Nonempty B] [Fintype S] [DecidableEq S]
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (block : Label B → S) (site : S → ProcessEmbedding.Lab)
    (word : List (LocalLetter B)) (hT : ctx.T = localCircuit word)
    (hWord : ∀ l ∈ word, ∀ p q : Whole (Label B),
      block p.2 ≠ block q.2 → l.toMatrix p q = 0)
    (hFact : ∀ c, ∀ l ∈ word, ∃ U V,
      componentRestriction (blockEmbedding block c) (blockEmbedding block c) l.toMatrix =
        siteCutTensor (site c) U V)
    (ρ : Density (Label B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut, terminalMatter, hT]
  exact isPSDProductSum_ppt (localCircuit_blockwise_siteCut_sep block site word hWord hFact
    ctx.ω.matrix ctx.hSep ρ.matrix ρ.positive)

section TerminalSquare

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private def physicalSign (c : Qubit) : ℂ := if c = 0 then 1 else -1

private theorem physicalSign_injective : Function.Injective physicalSign := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | norm_num [physicalSign] at h

private theorem physicalSign_star (c : Qubit) : star (physicalSign c) = physicalSign c := by
  fin_cases c <;> simp [physicalSign]

omit [Nonempty B] in
private theorem orderSign_mul_of_whole_order_transport
    (W : Gate B) (hW : TransportsWholeOrders W) :
    ∃ ε : ℂ, ε ≠ 0 ∧ star ε = ε ∧
      outputOrderSign Prod.fst * W = ε • (W * outputOrderSign Prod.fst) := by
  obtain ⟨π,hπ⟩ := hW
  have hParity (a : Qubit) :
      physicalSign (π a) = physicalSign (π 0) * physicalSign a := by
    fin_cases a
    · simp [physicalSign]
    · have hne : π 1 ≠ π 0 := fun h => (by decide : (1 : Qubit) ≠ 0) (π.injective h)
      rcases h0 : π 0 with x
      rcases h1 : π 1 with y
      fin_cases x <;> fin_cases y <;> simp_all [physicalSign]
  refine ⟨physicalSign (π 0), by unfold physicalSign; split <;> norm_num, physicalSign_star _, ?_⟩
  ext p q
  change (Matrix.diagonal (fun x : Whole (Label B) => physicalSign x.2.1) * W) p q =
    (physicalSign (π 0) • (W * Matrix.diagonal (fun x : Whole (Label B) => physicalSign x.2.1))) p q
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases h : W p q = 0
  · simp [h]
  · rw [hπ p q h, hParity]
    ring

/-- The terminal readout is diagonal if each whole output row has
support in one input mediator label, independently of input matter. -/
theorem ctx_isDiagonalB1_of_terminal_row_label_unique (ctx : QuantumContext B)
    (hRow : ∀ (p q r : Path) (k i j : Label B),
      ctx.T (p,k) (q,i) ≠ 0 → ctx.T (p,k) (r,j) ≠ 0 → i = j) :
    IsDiagonalB1 ctx := by
  rw [isDiagonalB1_iff_effects_diag]
  intro k i j hij
  rw [← trace_mul_matUnit (compressedEffect ctx.ω.matrix ctx.T k) j i,
    compressedEffect_trace_eq_diag_sum]
  apply Finset.sum_eq_zero
  intro p _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
  apply Finset.sum_eq_zero
  rintro ⟨r,l⟩ _
  by_cases hl : l = i
  · subst l
    by_cases hr : ctx.T (p,k) (r,i) = 0
    · rw [hr, star_zero, mul_zero]
    · suffices h : ∑ x : Whole (Label B), ctx.T (p,k) x *
          (ctx.ω.matrix x.1 r * matUnit j i x.2 i) = 0 by
        rw [h, zero_mul]
      apply Finset.sum_eq_zero
      rintro ⟨q,m⟩ _
      by_cases hm : m = j
      · subst m
        have hz : ctx.T (p,k) (q,j) = 0 :=
          by_contra fun h => hij (hRow p r q k i j hr h)
        rw [hz, zero_mul]
      · simp [matUnit,hm]
  · suffices h : ∑ x : Whole (Label B), ctx.T (p,k) x *
        (ctx.ω.matrix x.1 r * matUnit j i x.2 l) = 0 by
      rw [h, zero_mul]
    exact Finset.sum_eq_zero fun x _ => by simp [matUnit,hl]

/-- Faithful scalar reached comparison and whole-order transport of the
terminal square force a diagonal shadow. The comparison sign is required
to distinguish labels within each physical order. -/
theorem ctx_faithful_scalar_comparison_interposed_square_isDiagonalB1 (ctx : QuantumContext B)
    (hω : IsUnit ctx.ω.matrix) (f : Label B → ℂ)
    (hInj : ∀ i j : Label B, i.1 = j.1 → f i = f j → i = j)
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Label B) (Label B))) =
      ctx.ω.matrix ⊗ₖ Matrix.diagonal f)
    (C : Gate B) (hC : IsUnit C)
    (hComm : Commute ((1 : Matter) ⊗ₖ Matrix.diagonal f) C)
    (hSquare : TransportsWholeOrders (ctx.T * C * ctx.T)) :
    IsDiagonalB1 ctx := by
  let Z : Gate B := outputOrderSign Prod.fst
  let F : Gate B := (1 : Matter) ⊗ₖ Matrix.diagonal f
  let P : Gate B := ctx.ω.matrix ⊗ₖ (1 : CMatrix (Label B) (Label B))
  have hP : IsUnit P := by
    obtain ⟨Q,hQ⟩ := hω.exists_right_inv
    apply IsUnit.of_mul_eq_one (b := Q ⊗ₖ (1 : CMatrix (Label B) (Label B)))
    rw [show P = _ from rfl, ← Matrix.mul_kronecker_mul, hQ,
      Matrix.one_mul, Matrix.one_kronecker_one]
  have hPull : ctx.Tᴴ * Z * ctx.T = F := by
    apply hP.mul_right_cancel
    change reachedOrderReflection ctx * P = F * P
    dsimp only [F,P]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    exact hCompare
  have hZT : Z * ctx.T = ctx.T * F := by
    rw [← hPull, ← Matrix.mul_assoc ctx.T, ← Matrix.mul_assoc ctx.T,
      (ctx.hG_unit _ ctx.hT_mem).2, Matrix.one_mul]
  obtain ⟨ε,hε,_,hSquareEq⟩ := orderSign_mul_of_whole_order_transport _ hSquare
  change Z * (ctx.T * C * ctx.T) = ε • ((ctx.T * C * ctx.T) * Z) at hSquareEq
  have hFT : F * ctx.T = ε • (ctx.T * Z) := by
    have hT : IsUnit ctx.T :=
      IsUnit.of_mul_eq_one ctx.Tᴴ ((ctx.hG_unit _ ctx.hT_mem).2)
    apply (hT.mul hC).mul_left_cancel
    calc
      _ = Z * (ctx.T * C * ctx.T) := by
        change Commute F C at hComm
        rw [← Matrix.mul_assoc Z, ← Matrix.mul_assoc Z, hZT,
          Matrix.mul_assoc ctx.T F C, hComm.eq]
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hSquareEq, Matrix.mul_smul]
        simp only [Matrix.mul_assoc]
  have hZ : Z = Matrix.diagonal (fun p : Whole (Label B) => physicalSign p.2.1) := rfl
  have hF : F = Matrix.diagonal (fun p : Whole (Label B) => f p.2) := by
    ext ⟨p,i⟩ ⟨q,j⟩
    by_cases e : p = q <;> by_cases t : i = j <;>
      simp [F, Matrix.kroneckerMap_apply, e, t]
  have hSign₁ (p q : Whole (Label B)) (h : ctx.T p q ≠ 0) :
      physicalSign p.2.1 = f q.2 := by
    have he := congrFun (congrFun hZT p) q
    rw [hZ,hF, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (ctx.T p q)] at he
    exact mul_right_cancel₀ h he
  have hSign₂ (p q : Whole (Label B)) (h : ctx.T p q ≠ 0) :
      f p.2 = ε * physicalSign q.2.1 := by
    have he := congrFun (congrFun hFT p) q
    rw [hZ,hF] at he
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul] at he
    exact mul_right_cancel₀ h (by linear_combination he)
  apply ctx_isDiagonalB1_of_terminal_row_label_unique ctx
  intro p q r k i j hi hj
  have ho : i.1 = j.1 := physicalSign_injective
    (mul_left_cancel₀ hε ((hSign₂ (p,k) (q,i) hi).symm.trans (hSign₂ (p,k) (r,j) hj)))
  exact hInj i j ho ((hSign₁ (p,k) (q,i) hi).symm.trans (hSign₁ (p,k) (r,j) hj))

/-- The uncorrected square is the identity-interposer instance. -/
theorem ctx_faithful_scalar_comparison_square_isDiagonalB1 (ctx : QuantumContext B)
    (hω : IsUnit ctx.ω.matrix) (f : Label B → ℂ)
    (hInj : ∀ i j : Label B, i.1 = j.1 → f i = f j → i = j)
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Label B) (Label B))) =
      ctx.ω.matrix ⊗ₖ Matrix.diagonal f)
    (hSquare : TransportsWholeOrders (ctx.T * ctx.T)) :
    IsDiagonalB1 ctx :=
  ctx_faithful_scalar_comparison_interposed_square_isDiagonalB1 ctx hω f hInj hCompare 1
    isUnit_one (Commute.one_right _) (by simpa only [Matrix.mul_one] using hSquare)

/-- The square-transport criterion rules out every nonzero strict phase
on the same terminal carrier. -/
theorem ctx_no_strict_phase_of_faithful_scalar_comparison_square (ctx : QuantumContext B)
    (hω : IsUnit ctx.ω.matrix) (f : Label B → ℂ)
    (hInj : ∀ i j : Label B, i.1 = j.1 → f i = f j → i = j)
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Label B) (Label B))) =
      ctx.ω.matrix ⊗ₖ Matrix.diagonal f)
    (hSquare : TransportsWholeOrders (ctx.T * ctx.T))
    (H : CMatrix (Label B) (Label B)) (hDiag : ∀ i, H i i = 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    H = 0 := by
  have hB1 := ctx_faithful_scalar_comparison_square_isDiagonalB1 ctx hω f hInj hCompare hSquare
  ext i j
  by_cases h : i = j
  · subst j
    exact hDiag i
  · exact (trace_mul_matUnit H j i).symm.trans ((hKer _).mp (hB1 j i (Ne.symm h))).2

private theorem clock_commutes_lifted_label_diagonal (ctx : QuantumContext B)
    (f : Label B → ℂ) :
    Commute ((1 : Matter) ⊗ₖ Matrix.diagonal f) (sharedTemporalOp ctx.LA ctx.LB) := by
  unfold sharedTemporalOp
  change (1 : Matter) ⊗ₖ Matrix.diagonal f * (∑ a, _) =
    (∑ a, _) * ((1 : Matter) ⊗ₖ Matrix.diagonal f)
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, orderProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 2
  funext i
  exact mul_comm _ _

private theorem two_bus_sign_injective_within_order (f : Label (Fin 2) → ℂ)
    (hMixed : ∀ a, ∃ b c : Fin 2, f (a,b) ≠ f (a,c))
    (i j : Label (Fin 2)) (ho : i.1 = j.1) (hs : f i = f j) :
    i = j := by
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  change a = c at ho
  subst c
  by_contra hn
  have hbd : b ≠ d := fun h => hn (Prod.ext rfl h)
  obtain ⟨u,v,huv⟩ := hMixed a
  have hConst (x : Fin 2) : f (a,x) = f (a,b) := by
    by_cases hx : x = b
    · rw [hx]
    · have hd : x = d := by omega
      rw [hd]
      exact hs.symm
  exact huv ((hConst u).trans (hConst v).symm)

/-- On four labels the strict sign is mixed on each physical order.
For a faithful scalar comparison this supplies row uniqueness whenever
any clock-corrected square transports entire physical orders. -/
theorem ctx_two_bus_faithful_scalar_comparison_no_strict_phase_of_clock_square
    (ctx : QuantumContext (Fin 2)) (hω : IsUnit ctx.ω.matrix)
    (f : Label (Fin 2) → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hOpp : ∀ b, f (0,b) = -f (1,b))
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Label (Fin 2)) (Label (Fin 2)))) =
      ctx.ω.matrix ⊗ₖ Matrix.diagonal f)
    (n : ℕ)
    (hSquare : TransportsWholeOrders (ctx.T * (sharedTemporalOp ctx.LA ctx.LB)^n * ctx.T))
    (H : CMatrix (Label (Fin 2)) (Label (Fin 2)))
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    False := by
  have hStrict := strict_phase_not_diagonal ctx H hDiag hNe hKer
  have hInj := two_bus_sign_injective_within_order f
    (ctx_strict_terminal_comparison_sign_nonconstant ctx hStrict _
      ctx.ω.positive.isHermitian f hf hOpp hCompare)
  have hD : IsUnit (sharedTemporalOp (B := Fin 2) ctx.LA ctx.LB) :=
    IsUnit.of_mul_eq_one _ ((ctx.hG_unit _ ctx.hD_mem).2)
  exact hStrict (ctx_faithful_scalar_comparison_interposed_square_isDiagonalB1 ctx hω f
    hInj hCompare _ (hD.pow n) ((clock_commutes_lifted_label_diagonal ctx f).pow_right n) hSquare)

/-- A faithful split comparison also has diagonal populations when
the terminal square transports whole physical orders. The two possible
input orders arrive in orthogonal matter-sign eigenspaces at a fixed
destination. -/
theorem ctx_faithful_comparison_square_isDiagonalB1 (ctx : QuantumContext B)
    (hω : IsUnit ctx.ω.matrix) (K : Matter) (hK : K.IsHermitian)
    (hComm : Commute K ctx.ω.matrix) (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hInj : ∀ i j : Label B, i.1 = j.1 → f i = f j → i = j)
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Label B) (Label B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hSquare : TransportsWholeOrders (ctx.T * ctx.T)) :
    IsDiagonalB1 ctx := by
  let Z : Gate B := outputOrderSign Prod.fst
  let J : Gate B := K ⊗ₖ Matrix.diagonal f
  let P : Gate B := ctx.ω.matrix ⊗ₖ (1 : CMatrix (Label B) (Label B))
  have hP : IsUnit P := by
    obtain ⟨Q,hQ⟩ := hω.exists_right_inv
    apply IsUnit.of_mul_eq_one (b := Q ⊗ₖ (1 : CMatrix (Label B) (Label B)))
    rw [show P = _ from rfl, ← Matrix.mul_kronecker_mul, hQ,
      Matrix.one_mul, Matrix.one_kronecker_one]
  have hPull : ctx.Tᴴ * Z * ctx.T = J := by
    apply hP.mul_right_cancel
    change reachedOrderReflection ctx * P = J * P
    dsimp only [J,P]
    rwa [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  obtain ⟨ε,hε,hεStar,hTrans⟩ := orderSign_mul_of_whole_order_transport _ hSquare
  change Z * (ctx.T * ctx.T) = ε • ((ctx.T * ctx.T) * Z) at hTrans
  have hJT : J * ctx.T = ε • (ctx.T * Z) := by
    calc
      _ = ctx.Tᴴ * (Z * (ctx.T * ctx.T)) := by
        rw [← hPull]
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hTrans, Matrix.mul_smul]
        simp only [← Matrix.mul_assoc, (ctx.hG_unit _ ctx.hT_mem).1, Matrix.one_mul]
  have hBlock (k i : Label B) :
      f k • (K * matterBlock ctx.T k i) =
        (ε * physicalSign i.1) • matterBlock ctx.T k i := by
    have he := congrArg (fun W => matterBlock W k i) hJT
    change matterBlock (J * ctx.T) k i = matterBlock (ε • (ctx.T * Z)) k i at he
    have hL : matterBlock (J * ctx.T) k i = f k • (K * matterBlock ctx.T k i) := by
      rw [matterBlock_mul, Finset.sum_eq_single k]
      · rw [show J = _ from rfl,matterBlock_kronecker,Matrix.diagonal_apply_eq,Matrix.smul_mul]
      · intro l _ hl
        simp only [J,matterBlock_kronecker,Matrix.diagonal_apply_ne _ (Ne.symm hl),
          zero_smul,Matrix.zero_mul]
      · simp
    rw [hL] at he
    rw [he]
    ext p q
    change (ε • (ctx.T * Matrix.diagonal (fun x : Whole (Label B) =>
        physicalSign x.2.1))) (p,k) (q,i) =
      ((ε * physicalSign i.1) • matterBlock ctx.T k i) p q
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, matterBlock,
      Matrix.submatrix_apply]
    ring
  have hStar (k : Label B) : star (f k) = f k := by
    rcases hf k with h | h <;> simp [h]
  rw [isDiagonalB1_iff_effects_diag]
  intro k i j hij
  by_cases hfij : f i = f j
  · have ho : j.1 ≠ i.1 := fun e => hij (hInj i j e.symm hfij)
    have hAdj := congrArg Matrix.conjTranspose (hBlock k i)
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hK.eq,
      star_mul', hStar, hεStar, physicalSign_star] at hAdj
    let A := matterBlock ctx.T k i
    let C := matterBlock ctx.T k j
    have he : (ε * physicalSign i.1) • (Aᴴ * C) =
        (ε * physicalSign j.1) • (Aᴴ * C) := by
      calc
        _ = (f k • (Aᴴ * K)) * C := by
          change f k • (Aᴴ * K) = (ε * physicalSign i.1) • Aᴴ at hAdj
          rw [hAdj, Matrix.smul_mul]
        _ = Aᴴ * (f k • (K * C)) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
        _ = _ := by
          have hc := hBlock k j
          change f k • (K * C) = (ε * physicalSign j.1) • C at hc
          rw [hc, Matrix.mul_smul]
    have hGram : Aᴴ * C = 0 := by
      rw [← sub_eq_zero, ← sub_smul] at he
      refine (smul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr fun h => ?_)
      exact ho (physicalSign_injective (mul_left_cancel₀ hε h)).symm
    rw [← trace_mul_unit (compressedEffect ctx.ω.matrix ctx.T k) j i,
      ← unitPopulation_zero_power_eq_effect ctx]
    change (C * clockedMatter ctx j.1 i.1 0 * Aᴴ).trace = 0
    rw [Matrix.trace_mul_cycle, hGram, Matrix.zero_mul, Matrix.trace_zero]
  · rw [← trace_mul_unit (compressedEffect ctx.ω.matrix ctx.T k) j i,
      ← unitPopulation_zero_power_eq_effect ctx]
    exact terminal_population_zero_of_sign_ne ctx K hK hComm hSq f hf hCompare j i k (Ne.symm hfij)

end TerminalSquare

section Coverage

/-- A product source cannot enter the full-rectangle hypothesis of the
coupled-rank-fifteen return. -/
theorem ctx_product_clock_rectangle_ne_top
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (A S : QMat) (hA : A ≠ 0)
    (hω : ctx.ω.matrix = A ⊗ₖ S) (a b : Qubit) :
    matterClockSliceSubspace ctx a b ≠ ⊤ := by
  intro h
  have hr := matterClockSliceSubspace_product_finrank_le_three ctx A S hA hω a b
  have hdim : Module.finrank ℂ (⊤ : Submodule ℂ QMat) = 4 := by
    simp [QMat, Module.finrank_matrix]
  rw [h,hdim] at hr
  exact (by decide : ¬ (4 : ℕ) ≤ 3) hr

/-- Exact support of the literal four-label strict phase is a nonempty
submatching of the two opposite-bus pairs. All preparation and clock
types share this alternative. -/
theorem quantum_model_two_bus_strict_phase_submatching
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Label (Fin 2)) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext (Fin 2)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : CMatrix (Label (Fin 2)) (Label (Fin 2))) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    (∃ t : Fin 2, H (0,t) (1,1-t) ≠ 0) ∧ ∀ i j,
      H i j ≠ 0 ↔ ∃ t : Fin 2, H (0,t) (1,1-t) ≠ 0 ∧
        ((i = (0,t) ∧ j = (1,1-t)) ∨ (j = (0,t) ∧ i = (1,1-t))) := by
  obtain ⟨K,f,hf,hOpp,hK,hComm,hSq,hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hB hG hBg e hOrder ctx hω hT
  have hCross := quantum_model_strict_two_bus_only_cross_order_edges
    kappa m hB hG hBg e hOrder ctx hω hT H hDiag hNe hKer
  have hFlip {i j : Label (Fin 2)} (he : H i j ≠ 0) : H j i ≠ 0 := by
    intro hz
    have hh := congrFun (congrFun hH.eq i) j
    exact he (by simpa [Matrix.conjTranspose_apply,hz] using hh.symm)
  have hCover (i j : Label (Fin 2)) (he : H i j ≠ 0) :
      ∃ t : Fin 2, H (0,t) (1,1-t) ≠ 0 ∧
        ((i = (0,t) ∧ j = (1,1-t)) ∨ (j = (0,t) ∧ i = (1,1-t))) := by
    have hBus := ctx_cross_phase_edge_changes_bus_of_reached_comparison ctx K hK hComm hSq
      f hf hOpp hCompare H hH hKer i j (hCross i j he) he
    obtain ⟨t,h | h⟩ := opposite_bus_pair i j (hCross i j he) hBus
    · exact ⟨t, h.1 ▸ h.2 ▸ he, Or.inl h⟩
    · exact ⟨t, h.1 ▸ h.2 ▸ hFlip he, Or.inr h⟩
  have hex : ∃ i j, H i j ≠ 0 := by
    by_contra! h
    exact hNe (Matrix.ext h)
  obtain ⟨i,j,he⟩ := hex
  obtain ⟨t,ht,_⟩ := hCover i j he
  refine ⟨⟨t,ht⟩,fun i j => ⟨hCover i j, ?_⟩⟩
  rintro ⟨u,hu,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact hu
  · exact hFlip hu

/-- The literal reached comparison closes the faithful square-transport
case for every four-label strict phase, including a split (3/1) comparison. -/
theorem quantum_model_two_bus_faithful_order_square_no_strict_phase
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Label (Fin 2)) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext (Fin 2)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (hInv : IsUnit ctx.ω.matrix) (hSquare : TransportsWholeOrders (ctx.T * ctx.T))
    (H : CMatrix (Label (Fin 2)) (Label (Fin 2)))
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    False := by
  obtain ⟨K,f,hf,hOpp,hK,hComm,hSq,hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hB hG hBg e hOrder ctx hω hT
  have hStrict := strict_phase_not_diagonal ctx H hDiag hNe hKer
  have hA : (K * ctx.ω.matrix).IsHermitian := by
    show (K * ctx.ω.matrix)ᴴ = _
    rw [Matrix.conjTranspose_mul,hK.eq,ctx.ω.positive.isHermitian.eq,hComm.eq]
  have hInj := two_bus_sign_injective_within_order f
    (ctx_strict_terminal_comparison_sign_nonconstant ctx hStrict _ hA f hf hOpp hCompare)
  exact hStrict (ctx_faithful_comparison_square_isDiagonalB1 ctx hInv K hK hComm hSq f hf
    hInj hCompare hSquare)

end Coverage

section SingleEdgeControl

private abbrev FourLabel := Qubit × Fin 2
private abbrev FourWhole := Whole FourLabel
private abbrev RatGate := Matrix FourWhole FourWhole ℚ

private def labelIndex (i : FourLabel) : Fin 4 :=
  ⟨2 * i.1.val + i.2.val, by omega⟩

private def firstArm : Matrix (Fin 4) (Fin 4) ℚ :=
  !![3/5,0,0,-4/5; 4/5,0,0,3/5; 0,0,1,0; 0,1,0,0]

private def secondArm : Matrix (Fin 4) (Fin 4) ℚ :=
  !![3/5,0,0,-4/5; -4/5,0,0,-3/5; 0,0,1,0; 0,1,0,0]

private def testTerminal : RatGate := fun p q =>
  if p.1 = (1,0) ∧ q.1 = (0,0) then firstArm (labelIndex p.2) (labelIndex q.2)
  else if p.1 = (0,0) ∧ q.1 = (1,0) then firstArm (labelIndex q.2) (labelIndex p.2)
  else if p.1 = (0,1) ∧ q.1 = (1,1) then secondArm (labelIndex p.2) (labelIndex q.2)
  else if p.1 = (1,1) ∧ q.1 = (0,1) then secondArm (labelIndex q.2) (labelIndex p.2)
  else 0

private def testClock : RatGate := fun p q =>
  if p.2 ≠ q.2 then 0 else
  if q.2.1 = 0 then
    if p.1.1 ≠ q.1.1 ∧ p.1.2 = q.1.2 then
      if q.1.2 = 0 then 1 else -1
    else 0
  else
    if p.1.1 = q.1.1 ∧ p.1.2 ≠ q.1.2 then
      if q.1.1 = 0 then 1 else -1
    else 0

private def corner (W : RatGate) (p q : FourWhole) (i j : FourLabel) : ℚ :=
  (W p ((0,0),j) * W q ((0,0),i) + W p ((1,1),j) * W q ((1,1),i)) / 2

private def population (W : RatGate) (k i j : FourLabel) : ℚ :=
  ∑ p : Path, corner W (p,k) (p,k) i j

private def matter (W : RatGate) (p q : Path) (i j : FourLabel) : ℚ :=
  ∑ k : FourLabel, corner W (p,k) (q,k) i j

private def edge (i j : FourLabel) : Prop :=
  (i = (0,0) ∧ j = (1,1)) ∨ (i = (1,1) ∧ j = (0,0))

private theorem testTerminal_transpose : testTerminalᵀ = testTerminal := by
  have h : ∀ p q : FourWhole, testTerminal q p = testTerminal p q := by decide +kernel
  exact Matrix.ext h

private theorem testTerminal_square : testTerminal * testTerminal = 1 := by
  have h : ∀ p q : FourWhole, (testTerminal * testTerminal) p q = (1 : RatGate) p q := by
    decide +kernel
  exact Matrix.ext h

private theorem testClock_transpose : testClockᵀ = testClock := by
  have h : ∀ p q : FourWhole, testClock q p = testClock p q := by decide +kernel
  exact Matrix.ext h

private theorem testClock_square : testClock * testClock = 1 := by
  have h : ∀ p q : FourWhole, (testClock * testClock) p q = (1 : RatGate) p q := by
    decide +kernel
  exact Matrix.ext h

private def testTerminalPopulations (k : FourLabel) : Matrix FourLabel FourLabel ℚ :=
  let u : FourLabel := (0,0)
  let v : FourLabel := (1,1)
  if k = (0,0) then
    (9/25 : ℚ) • Matrix.single u u 1 + (16/25 : ℚ) • Matrix.single v v 1 -
      (12/25 : ℚ) • (Matrix.single u v 1 + Matrix.single v u 1)
  else if k = (0,1) then
    (16/25 : ℚ) • Matrix.single u u 1 + (9/25 : ℚ) • Matrix.single v v 1 +
      (12/25 : ℚ) • (Matrix.single u v 1 + Matrix.single v u 1)
  else if k = (1,0) then Matrix.single (1,0) (1,0) 1
  else Matrix.single (0,1) (0,1) 1

private theorem testTerminal_population_table :
    ∀ k i j : FourLabel, population testTerminal k i j = testTerminalPopulations k i j := by
  decide +kernel

private instance (i j : FourLabel) : Decidable (edge i j) := by
  unfold edge
  infer_instance

private def checks (W : RatGate) : Prop :=
  (∀ k i j : FourLabel, i ≠ j →
    (if edge i j then population W k (0,0) (1,1) else 0) = population W k i j) ∧
  (∀ p q : Path, ∀ i j : FourLabel, i ≠ j →
    (if edge i j then matter W p q (0,0) (1,1) else 0) = matter W p q i j)

private theorem testTerminal_checks : checks testTerminal := by
  unfold checks
  decide +kernel

private theorem testTerminalClock_checks : checks (testTerminal * testClock) := by
  unfold checks
  decide +kernel

private theorem testClockTerminalClock_entry :
    matter (testClock * testTerminal * testClock) (0,1) (0,1) (0,0) (0,1) = -12/25 := by
  decide +kernel

/-- Basis-diagonal equal mixture of the two product preparations
`|00⟩` and `|11⟩`. -/
def singleEdgeControlSource : Matter :=
  Matrix.diagonal (fun p => if p = (0,0) ∨ p = (1,1) then (1/2 : ℂ) else 0)

/-- An involutive terminal with a rank-five single-edge shadow. -/
def singleEdgeControlTerminal : Gate (Fin 2) := testTerminal.map (Rat.castHom ℂ)

/-- The two physical branches use `X ⊗ Z` and `Z ⊗ X`. -/
def singleEdgeControlClock : Gate (Fin 2) := testClock.map (Rat.castHom ℂ)

private theorem rational_map_adjoint (W : RatGate) :
    (W.map (Rat.castHom ℂ))ᴴ = Wᵀ.map (Rat.castHom ℂ) := by
  ext p q
  simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]

/-- The terminal and clock matrices in the control are self-adjoint
unitaries. -/
theorem singleEdgeControl_involutions :
    singleEdgeControlTerminalᴴ = singleEdgeControlTerminal ∧
    singleEdgeControlTerminal * singleEdgeControlTerminal = 1 ∧
    singleEdgeControlClockᴴ = singleEdgeControlClock ∧
    singleEdgeControlClock * singleEdgeControlClock = 1 := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [singleEdgeControlTerminal, rational_map_adjoint, testTerminal_transpose]
  · rw [singleEdgeControlTerminal, ← Matrix.map_mul,
      testTerminal_square, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [singleEdgeControlClock, rational_map_adjoint, testClock_transpose]
  · rw [singleEdgeControlClock, ← Matrix.map_mul,
      testClock_square, Matrix.map_one _ (map_zero _) (map_one _)]

/-- The terminal sends an occupied column of the phase pair to an
isolated mediator vertex. -/
theorem singleEdgeControl_leaves_edge :
    singleEdgeControlTerminal ((1,0),(0,1)) ((0,0),(0,0)) = 4/5 := by
  norm_num [singleEdgeControlTerminal,testTerminal,firstArm,labelIndex]

private theorem testTerminal_weighted_route :
    ∀ p q : FourWhole, q.1 = (0,0) ∨ q.1 = (1,1) →
      (if p.2.1 = 0 then (1 : ℚ) else -1) * testTerminal p q =
        testTerminal p q * (if q.2.1 = q.2.2 then 1 else -1) := by decide +kernel

/-- The scalar weighted comparison itself holds for the short-word
control. The terminal comparison is tested on the occupied support. -/
theorem singleEdgeControl_weighted_comparison :
    let T := singleEdgeControlTerminal
    let f : FourLabel → ℂ := fun i => if i.1 = i.2 then 1 else -1
    Tᴴ * outputOrderSign Prod.fst * T *
      (singleEdgeControlSource ⊗ₖ (1 : CMatrix FourLabel FourLabel)) =
      singleEdgeControlSource ⊗ₖ Matrix.diagonal f := by
  intro T f
  let Z : Gate (Fin 2) := outputOrderSign Prod.fst
  let d (p : Path) : ℂ := if p = (0,0) ∨ p = (1,1) then 1/2 else 0
  let P : Gate (Fin 2) := singleEdgeControlSource ⊗ₖ (1 : CMatrix FourLabel FourLabel)
  let Q : Gate (Fin 2) := singleEdgeControlSource ⊗ₖ Matrix.diagonal f
  have hP : P = Matrix.diagonal (fun p : FourWhole => d p.1) := by
    ext ⟨p,i⟩ ⟨q,j⟩
    change (Matrix.diagonal d ⊗ₖ (1 : CMatrix FourLabel FourLabel)) (p,i) (q,j) = _
    by_cases hp : p = q <;> by_cases hi : i = j <;>
      simp [Matrix.kroneckerMap_apply,hp,hi]
  have hQ : Q = Matrix.diagonal (fun p : FourWhole => d p.1 * f p.2) := by
    ext ⟨p,i⟩ ⟨q,j⟩
    change (Matrix.diagonal d ⊗ₖ Matrix.diagonal f) (p,i) (q,j) = _
    by_cases hp : p = q <;> by_cases hi : i = j <;>
      simp [Matrix.kroneckerMap_apply,hp,hi]
  have hIntertwine : Z * T * P = T * Q := by
    rw [hP,hQ]
    ext p q
    change (Matrix.diagonal (fun i : FourWhole => physicalSign i.2.1) * T *
        Matrix.diagonal (fun i : FourWhole => d i.1)) p q =
      (T * Matrix.diagonal (fun i : FourWhole => d i.1 * f i.2)) p q
    simp only [Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases h : q.1 = (0,0) ∨ q.1 = (1,1)
    · have he := congrArg (fun x : ℚ => (x : ℂ)) (testTerminal_weighted_route p q h)
      have heC : physicalSign p.2.1 * T p q = T p q * f q.2 := by
        by_cases hp : p.2.1 = 0 <;> by_cases hq : q.2.1 = q.2.2 <;>
          simp [physicalSign,T,singleEdgeControlTerminal,f,hp,hq] at he ⊢
        all_goals exact he
      rw [heC]
      ring
    · simp [d,h]
  have hUnit : Tᴴ * T = 1 := by
    obtain ⟨h,hSq,_,_⟩ := singleEdgeControl_involutions
    change singleEdgeControlTerminalᴴ * singleEdgeControlTerminal = 1
    rw [h,hSq]
  change Tᴴ * Z * T * P = Q
  calc
    _ = Tᴴ * (Z * T * P) := by simp only [Matrix.mul_assoc]
    _ = Q := by rw [hIntertwine,← Matrix.mul_assoc,hUnit,Matrix.one_mul]

private theorem probe_entry_eq_corner (W : RatGate) (p q : FourWhole) (i j : FourLabel) :
    let V := W.map (Rat.castHom ℂ)
    (V * (singleEdgeControlSource ⊗ₖ matUnit j i) * Vᴴ) p q =
      (corner W p q i j : ℂ) := by
  intro V
  classical
  let weight (r : Path) : ℂ := if r = (0,0) ∨ r = (1,1) then 1/2 else 0
  have hLeft (r : Path) (k : FourLabel) :
      (V * (singleEdgeControlSource ⊗ₖ matUnit j i)) p (r,k) =
        if k = i then V p (r,j) * weight r else 0 := by
    rw [Matrix.mul_apply]
    by_cases hk : k = i
    · subst k
      rw [if_pos rfl, Finset.sum_eq_single (r,j)]
      · simp [singleEdgeControlSource, matUnit, weight, Matrix.kroneckerMap_apply]
      · rintro ⟨s,l⟩ _ hsl
        by_cases hs : s = r
        · have hl : l ≠ j := fun h => hsl (Prod.ext hs h)
          simp [matUnit,hl,Matrix.kroneckerMap_apply]
        · simp [singleEdgeControlSource,Matrix.kroneckerMap_apply,Matrix.diagonal_apply_ne _ hs]
      · simp
    · rw [if_neg hk]
      exact Finset.sum_eq_zero fun x _ => by simp [matUnit,hk,Matrix.kroneckerMap_apply]
  rw [Matrix.mul_apply, Fintype.sum_prod_type (f := fun x : Path × FourLabel => _)]
  simp only [hLeft, Matrix.conjTranspose_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Fintype.sum_prod_type]
  simp [V, weight, corner, Fin.sum_univ_two, Rat.cast_add, Rat.cast_mul, Rat.cast_div]
  ring

private theorem compressedEffect_control (W : RatGate) (k i j : FourLabel) :
    compressedEffect singleEdgeControlSource (W.map (Rat.castHom ℂ)) k i j =
      (population W k i j : ℂ) := by
  rw [← trace_mul_matUnit (compressedEffect singleEdgeControlSource _ k) j i,
    compressedEffect_trace_eq_diag_sum]
  simp only [population, Rat.cast_sum, probe_entry_eq_corner]

private theorem matter_control (W : RatGate) (p q : Path) (i j : FourLabel) :
    let V := W.map (Rat.castHom ℂ)
    partialTraceRight (V * (singleEdgeControlSource ⊗ₖ matUnit j i) * Vᴴ) p q =
      (matter W p q i j : ℂ) := by
  intro V
  simp only [V, partialTraceRight, matter, Rat.cast_sum, probe_entry_eq_corner]

private theorem control_population_equations (X : CMatrix FourLabel FourLabel) :
    let E := compressedEffect singleEdgeControlSource singleEdgeControlTerminal
    (E (0,0) * X).trace =
      (9/25) * X (0,0) (0,0) + (16/25) * X (1,1) (1,1) -
        (12/25) * (X (0,0) (1,1) + X (1,1) (0,0)) ∧
    (E (0,1) * X).trace =
      (16/25) * X (0,0) (0,0) + (9/25) * X (1,1) (1,1) +
        (12/25) * (X (0,0) (1,1) + X (1,1) (0,0)) ∧
    (E (1,0) * X).trace = X (1,0) (1,0) ∧
    (E (1,1) * X).trace = X (0,1) (0,1) := by
  intro E
  have h (k : FourLabel) : E k = (testTerminalPopulations k).map (Rat.castHom ℂ) := by
    ext i j
    dsimp only [E, singleEdgeControlTerminal]
    rw [compressedEffect_control, testTerminal_population_table]
    rfl
  have hSingle (i j : FourLabel) :
      (Matrix.single i j (1 : ℂ) * X).trace = X j i := by
    rw [show Matrix.single i j (1 : ℂ) = matUnit i j from by
      ext p q
      simp [matUnit, Matrix.single_apply, eq_comm]]
    rw [Matrix.trace_mul_comm]
    exact trace_mul_matUnit X i j
  have hMapped (i j : FourLabel) (r : ℚ) :
      ((Matrix.single i j r).map (fun x : ℚ => (x : ℂ)) * X).trace =
        (r : ℂ) * X j i := by
    change ((Matrix.single i j r).map (Rat.castHom ℂ) * X).trace = _
    have he : (Matrix.single i j r).map (Rat.castHom ℂ) =
        (r : ℂ) • Matrix.single i j (1 : ℂ) := by
      ext p q
      by_cases hp : i = p <;> by_cases hq : j = q <;>
        simp [hp,hq,smul_eq_mul]
    rw [he, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hSingle]
  refine ⟨?_,?_,?_,?_⟩
  · rw [h]
    simp [testTerminalPopulations, Matrix.map_add, Matrix.map_sub,
      Matrix.add_mul, Matrix.sub_mul, Matrix.trace_add, Matrix.trace_sub, smul_eq_mul, hMapped]
    ring
  · rw [h]
    simp [testTerminalPopulations, Matrix.map_add, Matrix.add_mul, Matrix.trace_add,
      smul_eq_mul, hMapped]
    ring
  · rw [h]
    simp [testTerminalPopulations, hMapped]
  · rw [h]
    simp [testTerminalPopulations, hMapped]

/-- The terminal populations and the input order test distinguish
the four diagonal entries and exactly one real off-diagonal direction.
The kernel equivalence is over all complex probes. -/
theorem singleEdgeControl_exact_kernel (X : CMatrix FourLabel FourLabel) :
    InQuantumShadowKernel singleEdgeControlSource singleEdgeControlTerminal X ↔
      (∀ i, X i i = 0) ∧ X (0,0) (1,1) + X (1,1) (0,0) = 0 := by
  obtain ⟨h0,h1,h2,h3⟩ := control_population_equations X
  constructor
  · intro h
    have h01 := h3.symm.trans (h.1 (1,1))
    have h10 := h2.symm.trans (h.1 (1,0))
    have hOrder₀ := h.2 0
    have hOrder₁ := h.2 1
    rw [trace_orderProj_mul, Fin.sum_univ_two, h01, add_zero] at hOrder₀
    rw [trace_orderProj_mul, Fin.sum_univ_two, h10, zero_add] at hOrder₁
    refine ⟨?_,?_⟩
    · rintro ⟨a,b⟩
      fin_cases a <;> fin_cases b <;> assumption
    · have hp := h0.symm.trans (h.1 (0,0))
      rw [hOrder₀,hOrder₁] at hp
      linear_combination (-25/12 : ℂ) * hp
  · rintro ⟨hd,hPh⟩
    refine ⟨?_,fun a => by simp [trace_orderProj_mul,hd]⟩
    rintro ⟨a,b⟩
    fin_cases a <;> fin_cases b
    · exact h0.trans (by simp [hd,hPh])
    · exact h1.trans (by simp [hd,hPh])
    · exact h2.trans (hd _)
    · exact h3.trans (hd _)

private theorem fourLabel_linear_vanish
    (L : CMatrix FourLabel FourLabel →ₗ[ℂ] ℂ)
    (z : ℂ) (hL : ∀ i j : FourLabel, i ≠ j →
      L (matUnit j i) = if edge i j then z else 0)
    (X : CMatrix FourLabel FourLabel)
    (hd : ∀ i, X i i = 0) (hPh : X (0,0) (1,1) + X (1,1) (0,0) = 0) :
    L X = 0 := by
  have hX : X = ∑ i, ∑ j, X i j • matUnit i j := by
    ext i j
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,matUnit]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hl
        simp [Ne.symm hl]
      · simp
    · intro l _ hl
      simp [Ne.symm hl]
    · simp
  rw [hX, map_sum]
  simp only [map_sum, map_smul, smul_eq_mul]
  calc
    _ = ∑ i : FourLabel, ∑ j : FourLabel, X i j * (if edge j i then z else 0) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i = j
      · subst j
        simp [hd]
      · rw [hL j i (Ne.symm h)]
    _ = (X (0,0) (1,1) + X (1,1) (0,0)) * z := by
      simp [Fintype.sum_prod_type, Fin.sum_univ_two, edge, add_mul]
    _ = 0 := by rw [hPh,zero_mul]

private theorem readout_tests_of_checks (W : RatGate) (hW : checks W)
    (X : CMatrix FourLabel FourLabel)
    (hX : InQuantumShadowKernel singleEdgeControlSource singleEdgeControlTerminal X) :
    let V := W.map (Rat.castHom ℂ)
    partialTraceRight (V * (singleEdgeControlSource ⊗ₖ X) * Vᴴ) = 0 ∧
      (∀ k, (compressedEffect singleEdgeControlSource V k * X).trace = 0) := by
  intro V
  obtain ⟨hd,hPh⟩ := (singleEdgeControl_exact_kernel X).mp hX
  have hExtend (L : CMatrix FourLabel FourLabel →ₗ[ℂ] ℂ)
      (d : FourLabel → FourLabel → ℚ)
      (hEval : ∀ i j, L (matUnit j i) = (d i j : ℂ))
      (hCheck : ∀ i j, i ≠ j → (if edge i j then d (0,0) (1,1) else 0) = d i j) :
      L X = 0 := by
    apply fourLabel_linear_vanish L (d (0,0) (1,1) : ℂ) _ X hd hPh
    intro i j hij
    rw [hEval, ← hCheck i j hij]
    split <;> simp_all
  constructor
  · ext p q
    let L : CMatrix FourLabel FourLabel →ₗ[ℂ] ℂ :=
      { toFun := fun Y => partialTraceRight (V * (singleEdgeControlSource ⊗ₖ Y) * Vᴴ) p q
        map_add' := by
          intros
          simp [partialTraceRight, Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul,
            Matrix.add_apply,Finset.sum_add_distrib]
        map_smul' := by
          intros
          simp [partialTraceRight, Matrix.kronecker_smul,
            Matrix.smul_apply,smul_eq_mul,Finset.mul_sum] }
    exact hExtend L (matter W p q) (matter_control W p q) (hW.2 p q)
  · intro k
    let E := compressedEffect singleEdgeControlSource V k
    let L : CMatrix FourLabel FourLabel →ₗ[ℂ] ℂ :=
      { toFun := fun Y => (E * Y).trace
        map_add' := by intros; simp [Matrix.mul_add, Matrix.trace_add]
        map_smul' := by intros; simp [Matrix.trace_smul] }
    apply hExtend L (population W k) _ (hW.1 k)
    intro i j
    change (E * matUnit j i).trace = _
    rw [trace_mul_matUnit]
    exact compressedEffect_control W k i j

/-- The terminal, its adjoint, its square and the clock-dressed inverse
all satisfy both readout tests on the exact kernel of this control. -/
theorem singleEdgeControl_short_words_pass
    (X : CMatrix FourLabel FourLabel)
    (hX : InQuantumShadowKernel singleEdgeControlSource singleEdgeControlTerminal X) :
    ∀ W ∈ ({singleEdgeControlTerminal, singleEdgeControlTerminalᴴ,
        singleEdgeControlTerminal * singleEdgeControlTerminal,
        singleEdgeControlTerminalᴴ * singleEdgeControlClock} : Set (Gate (Fin 2))),
      partialTraceRight (W * (singleEdgeControlSource ⊗ₖ X) * Wᴴ) = 0 ∧
        (∀ k, (compressedEffect singleEdgeControlSource W k * X).trace = 0) := by
  intro W hW
  have hInv := singleEdgeControl_involutions
  simp only [hInv.1,hInv.2.1,Set.mem_insert_iff,Set.mem_singleton_iff] at hW
  rcases hW with rfl | rfl | rfl | rfl
  · exact readout_tests_of_checks _ testTerminal_checks X hX
  · exact readout_tests_of_checks _ testTerminal_checks X hX
  · obtain ⟨hd,_⟩ := (singleEdgeControl_exact_kernel X).mp hX
    simp only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
    constructor
    · ext p q
      simp [partialTraceRight,Matrix.kroneckerMap_apply,hd]
    · intro k
      rw [compressedEffect_trace_eq_diag_sum]
      simp [Matrix.kroneckerMap_apply,hd]
  · rw [singleEdgeControlTerminal,singleEdgeControlClock,← Matrix.map_mul]
    exact readout_tests_of_checks _ testTerminalClock_checks X hX

/-- The extra terminal word test (D T D) detects a forbidden matrix
unit of the rank-five control. -/
theorem singleEdgeControl_clock_terminal_clock_detects_forbidden_unit :
    let W := singleEdgeControlClock * singleEdgeControlTerminal * singleEdgeControlClock
    partialTraceRight (W * (singleEdgeControlSource ⊗ₖ matUnit (0,1) (0,0)) * Wᴴ)
      (0,1) (0,1) = -12/25 := by
  dsimp only [singleEdgeControlClock, singleEdgeControlTerminal]
  rw [← Matrix.map_mul, ← Matrix.map_mul,
    matter_control, testClockTerminalClock_entry]
  norm_num

/-- The short-word control cannot be installed in an admitted
context. Closure under multiplication requires the detecting word. -/
theorem singleEdgeControl_not_in_context (ctx : QuantumContext (Fin 2))
    (hω : ctx.ω.matrix = singleEdgeControlSource)
    (hT : ctx.T = singleEdgeControlTerminal)
    (hD : sharedTemporalOp (B := Fin 2) ctx.LA ctx.LB = singleEdgeControlClock) :
    False := by
  let W := singleEdgeControlClock * singleEdgeControlTerminal * singleEdgeControlClock
  let X := matUnit ((0,1) : FourLabel) (0,0)
  have hd := ctx.hD_mem
  have ht := ctx.hT_mem
  rw [hD] at hd
  rw [hT] at ht
  have hw : W ∈ ctx.G := ctx.hG_mul _ (ctx.hG_mul _ hd _ ht) _ hd
  have hx : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
    rw [hω,hT,singleEdgeControl_exact_kernel]
    constructor
    · intro i
      simp [X,matUnit,show ¬ (i = (0,1) ∧ i = (0,0)) from fun ⟨h₁,h₂⟩ =>
        (by decide : ((0,1) : FourLabel) ≠ (0,0)) (h₁.symm.trans h₂)]
    · norm_num [X,matUnit]
  have h := (ctx.hAnn W hw X hx).1
  rw [hω] at h
  have he := congrFun (congrFun h ((0,1) : Path)) (0,1)
  change partialTraceRight (W * (singleEdgeControlSource ⊗ₖ X) * Wᴴ) (0,1) (0,1) = 0 at he
  rw [show partialTraceRight (W * (singleEdgeControlSource ⊗ₖ X) * Wᴴ) (0,1) (0,1) =
    -12/25 from singleEdgeControl_clock_terminal_clock_detects_forbidden_unit] at he
  norm_num at he

end SingleEdgeControl

section RectanglePairs

open HeadlineShadowGQuantumB2NativeR12Close
open HeadlineShadowGQuantumB2NativeR12SingleOrderClose

open private observablePullback qubit_unital_star_closed_hyperplane localLiftB_mem_swap
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12ActiveClose
open private coupled_heisenberg_entry clockHeisenbergSlice_matUnit siteBSlice
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Master
open private siteBSlice_spectator siteBSlice_active inQuantumShadowKernel_swap_iff
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close
open private two_qubit_kronecker_pow local_power_adjoint_mul activeUnitary_of_admitted_lift
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose
open private MatchingData MatchingData.mk HasActive ctx_active_single_order_matching_impossible
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12SingleOrderClose

private abbrev SiteGate (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)
private abbrev ClockTuple := (Qubit × Qubit) → QMat

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- The projection of the coupled test onto the two cross-order rectangles. -/
def crossRectangleImage (ctx : QuantumContext B) : Submodule ℂ (QMat × QMat) :=
  (coupledClockSliceSubspace ctx).map (clockRectanglePair (0,1) (1,0))

private theorem clock_projection_eq_rectangle (ctx : QuantumContext B) (a b : Qubit) :
    (coupledClockSliceSubspace ctx).map (LinearMap.proj (a,b)) =
      matterClockSliceSubspace ctx a b := by
  apply le_antisymm
  · rintro S ⟨X,hX,rfl⟩
    exact coupledClockSlice_mem_matterClockSliceSubspace ctx X hX a b
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨n,i,j⟩,rfl⟩
    let A := ctx.LA a ^ n
    let C := ctx.LA b ^ n
    let U := ctx.LB a ^ n
    let V := ctx.LB b ^ n
    have hA : Aᴴ * A = 1 := local_power_adjoint_mul _ (ctx.hLA_unit a).1 n
    have hC : Cᴴ * C = 1 := local_power_adjoint_mul _ (ctx.hLA_unit b).1 n
    let E := clockedMatter ctx a b n
    have hUndo :
        (Aᴴ ⊗ₖ (1 : QMat)) * E * (C ⊗ₖ (1 : QMat)) =
          ((1 : QMat) ⊗ₖ U) * ctx.ω.matrix * ((1 : QMat) ⊗ₖ Vᴴ) := by
      dsimp only [E,clockedMatter]
      rw [two_qubit_kronecker_pow, two_qubit_kronecker_pow, Matrix.conjTranspose_kronecker]
      change (Aᴴ ⊗ₖ (1 : QMat)) * (A ⊗ₖ U * ctx.ω.matrix * (Cᴴ ⊗ₖ Vᴴ)) *
        (C ⊗ₖ (1 : QMat)) = _
      rw [← Matrix.mul_assoc (Aᴴ ⊗ₖ (1 : QMat)), ← Matrix.mul_assoc (Aᴴ ⊗ₖ (1 : QMat)),
        ← Matrix.mul_kronecker_mul, hA, Matrix.one_mul]
      rw [Matrix.mul_assoc (_ * ctx.ω.matrix), ← Matrix.mul_kronecker_mul, hC, Matrix.mul_one]
    have hSlices := congrArg (fun W => siteBSlice W i j) hUndo
    change siteBSlice ((Aᴴ ⊗ₖ (1 : QMat)) * E * (C ⊗ₖ (1 : QMat))) i j =
      siteBSlice (((1 : QMat) ⊗ₖ U) * ctx.ω.matrix * ((1 : QMat) ⊗ₖ Vᴴ)) i j at hSlices
    rw [siteBSlice_spectator,siteBSlice_active] at hSlices
    change U * siteBSlice ctx.ω.matrix i j * Vᴴ ∈ _
    rw [← hSlices]
    refine Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun s _ => ?_
    apply Submodule.smul_mem
    exact ⟨fun p => siteBSlice (clockedMatter ctx p.1 p.2 n) r s,
      Submodule.subset_span ⟨(n,r,s),rfl⟩,rfl⟩

private theorem clock_rectangle_entry (ctx : QuantumContext B) (H : CMatrix (Label B) (Label B))
    (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G)
    (a b : Qubit) (hFull : matterClockSliceSubspace ctx a b = ⊤)
    (O : QMat) (u v : Qubit) :
    ∃ c : ℂ, ∀ i j : Label B, i ≠ j → i.1 = b → j.1 = a →
      activeHeisenbergBlock g O u v i j = c * H i j := by
  obtain ⟨d,c,he⟩ := ctx_clock_siteB_rectangle_entrywise_in_L ctx H hd hk g hg a b hFull O u v
  exact ⟨c,fun i j hij hi hj => by
    simpa [sourceOrderBlock,hi,hj,hij] using congrFun (congrFun he i) j⟩

/-- A full independent rectangle kills its forbidden entries at Site B.
The statement includes same-order rectangles. -/
theorem ctx_forbidden_entry_zero_of_full_rectangle (ctx : QuantumContext B)
    (H : CMatrix (Label B) (Label B)) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G)
    (i j : Label B) (hij : i ≠ j) (he : H i j = 0)
    (hFull : matterClockSliceSubspace ctx j.1 i.1 = ⊤) (O : QMat) (u v : Qubit) :
    activeHeisenbergBlock g O u v i j = 0 := by
  obtain ⟨c,hc⟩ := clock_rectangle_entry ctx H hd hk g hg j.1 i.1 hFull O u v
  rw [hc i j hij rfl rfl,he,mul_zero]

private theorem functionals_proportional_of_codim_le_one
    {E : Type*} [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E]
    (S : Submodule ℂ E) (hd : Module.finrank ℂ (E ⧸ S) ≤ 1)
    (f g : E →ₗ[ℂ] ℂ) (hf : S ≤ LinearMap.ker f) (hg : S ≤ LinearMap.ker g)
    (hn : f ≠ 0) : ∃ c : ℂ, g = c • f := by
  obtain ⟨x,hx⟩ := (finrank_le_one_iff (K := ℂ) (V := E ⧸ S)).mp hd
  obtain ⟨X,hX⟩ := S.mkQ_surjective x
  have eval (L : E →ₗ[ℂ] ℂ) (hL : S ≤ LinearMap.ker L)
      (Y : E) (c : ℂ) (h : c • S.mkQ X = S.mkQ Y) : c * L X = L Y := by
    simpa [Submodule.mkQ_apply] using congrArg (S.liftQ L hL) h
  have hfx : f X ≠ 0 := by
    intro hz
    apply hn
    ext Y
    obtain ⟨c,hc⟩ := hx (S.mkQ Y)
    simpa [hz] using (eval f hf Y c ((congrArg (c • ·) hX).trans hc)).symm
  refine ⟨g X / f X,?_⟩
  ext Y
  obtain ⟨c,hc⟩ := hx (S.mkQ Y)
  have he : c • S.mkQ X = S.mkQ Y := (congrArg (c • ·) hX).trans hc
  change g Y = (g X / f X) * f Y
  rw [← eval g hg Y c he, ← eval f hf Y c he]
  field_simp [hfx]

private theorem clock_coefficient (ctx : QuantumContext B) (H : CMatrix (Label B) (Label B))
    (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G)
    (S : ClockTuple) (hS : S ∈ coupledClockSliceSubspace ctx) (O : QMat) :
    ∃ c : ℂ, ∀ i j : Label B, i ≠ j →
      clockHeisenbergSlice g (S (j.1,i.1)) O i j = c * H i j := by
  obtain ⟨d,c,h⟩ := ctx_clock_siteB_coupled_heisenberg_in_L ctx H hd hk g hg S hS O
  refine ⟨c,fun i j hij => ?_⟩
  have he := congrFun (congrFun h i) j
  rw [coupled_heisenberg_entry] at he
  simpa [Matrix.diagonal_apply_ne _ hij] using he

omit [Nonempty B] in
private theorem clockEntryFunctional_matUnit (g : SiteGate B) (O : QMat) (i j : Label B)
    (u v : Qubit) :
    clockEntryFunctional g O i j (matUnit v u) = activeHeisenbergBlock g O u v i j :=
  congrFun (congrFun (clockHeisenbergSlice_matUnit g (u := u) (v := v) O) i) j

omit [Nonempty B] in
private def crossDifference (g : SiteGate B) (H : CMatrix (Label B) (Label B))
    (i j : Label B) (O : QMat) : (QMat × QMat) →ₗ[ℂ] ℂ :=
  H j i • (clockEntryFunctional g O i j).comp (LinearMap.fst ℂ QMat QMat) -
  H i j • (clockEntryFunctional g O j i).comp (LinearMap.snd ℂ QMat QMat)

omit [Nonempty B] in
private def contractedObservable (g : SiteGate B) (i j : Label B) (S : QMat) : QMat →ₗ[ℂ] ℂ :=
  ∑ u : Qubit, ∑ v : Qubit,
    S v u • ((LinearMap.proj (v,j)).comp ((LinearMap.proj (u,i)).comp (observablePullback g)))

omit [Nonempty B] in
private theorem contractedObservable_apply (g : SiteGate B) (i j : Label B) (S O : QMat) :
    contractedObservable g i j S O = clockHeisenbergSlice g S O i j := by
  simp only [contractedObservable, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, smul_eq_mul]
  rfl

omit [Nonempty B] in
private theorem cross_kernel_algebra (g : SiteGate B) (hg : gᴴ * g = 1) (hg' : g * gᴴ = 1)
    (f : QMat →ₗ[ℂ] ℂ)
    (hK : ∀ O, f O = 0 ↔ ∀ u v (i j : Label B), i.1 ≠ j.1 →
      activeHeisenbergBlock g O u v i j = 0) :
    ∀ O, f O = 0 := by
  apply qubit_unital_star_closed_hyperplane f
  · apply (hK 1).mpr
    intro u v i j hi
    have h : (u,i) ≠ (v,j) :=
      fun e => hi (congrArg (fun x : Qubit × Label B => x.2.1) e)
    simp [activeHeisenbergBlock,hg,Matrix.one_apply_ne h]
  · intro A C hA hC
    apply (hK _).mpr
    intro u v i j hij
    have hMul : observablePullback g (A * C) =
        observablePullback g A * observablePullback g C := by
      change gᴴ * ((A * C) ⊗ₖ (1 : CMatrix (Label B) (Label B))) * g =
        (gᴴ * (A ⊗ₖ (1 : CMatrix (Label B) (Label B))) * g) *
        (gᴴ * (C ⊗ₖ (1 : CMatrix (Label B) (Label B))) * g)
      rw [show ((A * C) ⊗ₖ (1 : CMatrix (Label B) (Label B))) =
        (A ⊗ₖ (1 : CMatrix (Label B) (Label B))) *
        (C ⊗ₖ (1 : CMatrix (Label B) (Label B))) by
        rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]]
      symm
      calc
        _ = (gᴴ * (A ⊗ₖ (1 : CMatrix (Label B) (Label B)))) * (g * gᴴ) *
             (C ⊗ₖ (1 : CMatrix (Label B) (Label B))) * g := by simp only [Matrix.mul_assoc]
        _ = _ := by simp only [hg',Matrix.mul_one,Matrix.mul_assoc]
    change observablePullback g (A * C) (u,i) (v,j) = 0
    rw [hMul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun ⟨w,k⟩ _ => ?_
    by_cases he : i.1 = k.1
    · exact mul_eq_zero.mpr (Or.inr ((hK C).mp hC w v k j (he ▸ hij)))
    · exact mul_eq_zero.mpr (Or.inl ((hK A).mp hA u w i k he))
  · intro A hA
    apply (hK _).mpr
    intro u v i j hij
    have hAdj : observablePullback g Aᴴ = (observablePullback g A)ᴴ := by
      change gᴴ * (Aᴴ ⊗ₖ (1 : CMatrix (Label B) (Label B))) * g =
        (gᴴ * (A ⊗ₖ (1 : CMatrix (Label B) (Label B))) * g)ᴴ
      simp [Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,Matrix.mul_assoc]
    change observablePullback g Aᴴ (u,i) (v,j) = 0
    rw [hAdj,Matrix.conjTranspose_apply]
    exact star_eq_zero.mpr ((hK A).mp hA v u j i (Ne.symm hij))

/-- Cross-order leakage vanishes when the cross projection has rank at
least seven. The multiplication and adjoint tests take place in the
algebra of observables preserving the two whole orders. -/
theorem ctx_cross_entries_zero_of_paired_rank_seven (ctx : QuantumContext B)
    (H : CMatrix (Label B) (Label B)) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (h01 : matterClockSliceSubspace ctx 0 1 = ⊤)
    (h10 : matterClockSliceSubspace ctx 1 0 = ⊤)
    (hr : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx))
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G) :
    ∀ (O : QMat) (u v : Qubit) (i j : Label B), i.1 ≠ j.1 →
      activeHeisenbergBlock g O u v i j = 0 := by
  have hRank : Module.finrank ℂ ((QMat × QMat) ⧸ crossRectangleImage ctx) ≤ 1 := by
    have h := (crossRectangleImage ctx).finrank_quotient_add_finrank
    have h8 : Module.finrank ℂ (QMat × QMat) = 8 := by
      simp [QMat,Module.finrank_prod,Module.finrank_matrix,Qubit]
    rw [h8] at h
    omega
  have hCrossFull (i j : Label B) (h : i.1 ≠ j.1) :
      matterClockSliceSubspace ctx j.1 i.1 = ⊤ := by
    rcases i with ⟨a,x⟩
    rcases j with ⟨b,y⟩
    fin_cases a <;> fin_cases b <;> first | exact (h rfl).elim | exact h01 | exact h10
  have hReverse (i j : Label B) (he : H i j ≠ 0) : H j i ≠ 0 := by
    intro hz
    have h := congrFun (congrFun hH.eq i) j
    exact he (by simpa [Matrix.conjTranspose_apply,hz] using h.symm)
  by_cases hEdge : ∃ i j : Label B, i.1 = 1 ∧ j.1 = 0 ∧ H i j ≠ 0
  · obtain ⟨x,y,hx,hy,hxy⟩ := hEdge
    have hyx := hReverse x y hxy
    have hxy' : x ≠ y := fun e => (by decide : (1 : Qubit) ≠ 0)
      (hx.symm.trans ((congrArg Prod.fst e).trans hy))
    let F := crossDifference g H x y
    have hF (O : QMat) : crossRectangleImage ctx ≤ LinearMap.ker (F O) := by
      rintro P ⟨S,hS,rfl⟩
      obtain ⟨c,hc⟩ := clock_coefficient ctx H hd hk g hg S hS O
      apply LinearMap.mem_ker.mpr
      change H y x * clockHeisenbergSlice g (S (0,1)) O x y -
        H x y * clockHeisenbergSlice g (S (1,0)) O y x = 0
      have h₁ := hc x y hxy'
      have h₂ := hc y x hxy'.symm
      rw [hx,hy] at h₁ h₂
      rw [h₁,h₂]
      ring
    have hKer (O : QMat) : F O = 0 ↔
        ∀ u v (i j : Label B), i.1 ≠ j.1 → activeHeisenbergBlock g O u v i j = 0 := by
      constructor
      · intro h u v i j hij
        have hX := LinearMap.congr_fun h (matUnit v u,0)
        have hY := LinearMap.congr_fun h (0,matUnit v u)
        change H y x * clockEntryFunctional g O x y (matUnit v u) -
          H x y * clockEntryFunctional g O y x 0 = 0 at hX
        change H y x * clockEntryFunctional g O x y 0 -
          H x y * clockEntryFunctional g O y x (matUnit v u) = 0 at hY
        rw [map_zero,mul_zero,sub_zero,clockEntryFunctional_matUnit] at hX
        rw [map_zero,mul_zero,zero_sub,neg_eq_zero,clockEntryFunctional_matUnit] at hY
        have hzX := (mul_eq_zero.mp hX).resolve_left hyx
        have hzY := (mul_eq_zero.mp hY).resolve_left hxy
        obtain ⟨c,hc⟩ := clock_rectangle_entry ctx H hd hk g hg j.1 i.1 (hCrossFull i j hij) O u v
        have hne : i ≠ j := fun e => hij (congrArg Prod.fst e)
        have hc0 : c = 0 := by
          have hCases : (i.1 = 1 ∧ j.1 = 0) ∨ (i.1 = 0 ∧ j.1 = 1) := by
            rcases i with ⟨a,z⟩
            rcases j with ⟨b,w⟩
            fin_cases a <;> fin_cases b <;>
              first | exact (hij rfl).elim | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
          rcases hCases with ⟨hi,hj⟩ | ⟨hi,hj⟩
          · exact (mul_eq_zero.mp ((hc x y hxy' (hx.trans hi.symm) (hy.trans hj.symm)).symm.trans hzX)).resolve_right hxy
          · exact (mul_eq_zero.mp ((hc y x hxy'.symm (hy.trans hi.symm) (hx.trans hj.symm)).symm.trans hzY)).resolve_right hyx
        rw [hc i j hne rfl rfl,hc0,zero_mul]
      · intro h
        have hn : x.1 ≠ y.1 := by rw [hx,hy]; decide
        apply LinearMap.ext
        rintro ⟨P,Q⟩
        change H y x * (∑ u : Qubit, ∑ v : Qubit,
          P v u * activeHeisenbergBlock g O u v x y) -
          H x y * (∑ u : Qubit, ∑ v : Qubit,
            Q v u * activeHeisenbergBlock g O u v y x) = 0
        simp [h _ _ x y hn, h _ _ y x (Ne.symm hn)]
    by_contra! h
    obtain ⟨O₀,u,v,i,j,hij,hn⟩ := h
    have hF₀ : F O₀ ≠ 0 := fun h => hn ((hKer O₀).mp h u v i j hij)
    obtain ⟨P,hP⟩ : ∃ P, F O₀ P ≠ 0 := by
      by_contra! h
      exact hF₀ (LinearMap.ext h)
    let φ : QMat →ₗ[ℂ] ℂ :=
      H y x • contractedObservable g x y P.1 - H x y • contractedObservable g y x P.2
    have hφ (O : QMat) : φ O = F O P := by
      simp only [φ,F,crossDifference,LinearMap.sub_apply,LinearMap.smul_apply,
        LinearMap.comp_apply, LinearMap.fst_apply,LinearMap.snd_apply,
        contractedObservable_apply,clockEntryFunctional,LinearMap.coe_mk,AddHom.coe_mk]
    have hφKer (O : QMat) : φ O = 0 ↔
        ∀ u v (i j : Label B), i.1 ≠ j.1 → activeHeisenbergBlock g O u v i j = 0 := by
      rw [← hKer O,hφ]
      constructor
      · intro h
        obtain ⟨z,hz⟩ := functionals_proportional_of_codim_le_one _ hRank _ _
          (hF O₀) (hF O) hF₀
        rw [hz] at h ⊢
        have hz0 := (mul_eq_zero.mp h).resolve_right hP
        rw [hz0,zero_smul]
      · intro h
        rw [h]
        rfl
    have hU := activeUnitary_of_admitted_lift ctx g (Or.inr hg)
    exact hn ((hφKer O₀).mp (cross_kernel_algebra g hU (mul_eq_one_comm.mp hU) φ hφKer O₀) u v i j hij)
  · intro O u v i j hij
    apply ctx_forbidden_entry_zero_of_full_rectangle ctx H hd hk g hg i j
      (fun e => hij (congrArg Prod.fst e)) _ (hCrossFull i j hij) O u v
    by_contra he
    have hr : (i.1 = 1 ∧ j.1 = 0) ∨ (j.1 = 1 ∧ i.1 = 0) := by
      rcases i with ⟨a,x⟩
      rcases j with ⟨b,y⟩
      fin_cases a <;> fin_cases b <;>
        first | exact (hij rfl).elim | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
    rcases hr with h | h
    · exact hEdge ⟨i,j,h.1,h.2,he⟩
    · exact hEdge ⟨j,i,h.1,h.2,hReverse i j he⟩

/-- A nonzero phase entry with identically vanishing uncontracted
readouts forces every other off-diagonal contraction to vanish. The
individual slice space is exactly the projection of the coupled space. -/
theorem ctx_clock_entries_annihilate_of_zero_phase_edge (ctx : QuantumContext B)
    (H : CMatrix (Label B) (Label B)) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G) (x y : Label B)
    (hEdge : H x y ≠ 0)
    (hZero : ∀ (O : QMat) (u v : Qubit), activeHeisenbergBlock g O u v x y = 0)
    (i j : Label B) (hij : i ≠ j) (O : QMat) :
    clockEntryFunctional g O i j ∈ (matterClockSliceSubspace ctx j.1 i.1).dualAnnihilator := by
  apply (Submodule.mem_dualAnnihilator _).mpr
  rw [← clock_projection_eq_rectangle ctx j.1 i.1]
  rintro S ⟨U,hU,rfl⟩
  obtain ⟨c,hc⟩ := clock_coefficient ctx H hd hk g hg U hU O
  have hxy : x ≠ y := fun e => hEdge (e ▸ hd y)
  have hz : clockHeisenbergSlice g (U (y.1,x.1)) O x y = 0 := by
    change (∑ r : Qubit, ∑ s : Qubit, U (y.1,x.1) s r *
      activeHeisenbergBlock g O r s x y) = 0
    simp [hZero]
  have hc0 : c = 0 := (mul_eq_zero.mp ((hc x y hxy).symm.trans hz)).resolve_right hEdge
  change clockHeisenbergSlice g (U (j.1,i.1)) O i j = 0
  rw [hc i j hij,hc0,zero_mul]

/-- The paired-rank certificate and a cross-order phase entry yield
complete off-diagonal annihilation on the independently accessible
source slices. Same-order slices may have deficient rank. -/
theorem ctx_clock_entries_annihilate_of_paired_rank_seven (ctx : QuantumContext B)
    (H : CMatrix (Label B) (Label B)) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (h01 : matterClockSliceSubspace ctx 0 1 = ⊤)
    (h10 : matterClockSliceSubspace ctx 1 0 = ⊤)
    (hr : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx))
    (x y : Label B) (hxy : x.1 ≠ y.1) (hEdge : H x y ≠ 0)
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G)
    (i j : Label B) (hij : i ≠ j) (O : QMat) :
    clockEntryFunctional g O i j ∈ (matterClockSliceSubspace ctx j.1 i.1).dualAnnihilator :=
  ctx_clock_entries_annihilate_of_zero_phase_edge ctx H hd hk g hg x y hEdge
    (fun O u v => ctx_cross_entries_zero_of_paired_rank_seven ctx H hH hd hk
      h01 h10 hr g hg O u v x y hxy) i j hij O

/-- A rank-three full-order source span leaves one and the same line
of active source functionals on every same-order off-diagonal entry.
The paired-rank test permits the phase entries themselves in this assertion. -/
theorem ctx_same_order_line_of_paired_rank_seven (ctx : QuantumContext B)
    (H : CMatrix (Label B) (Label B)) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (h01 : matterClockSliceSubspace ctx 0 1 = ⊤)
    (h10 : matterClockSliceSubspace ctx 1 0 = ⊤)
    (hr : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx))
    (x y : Label B) (hxy : x.1 ≠ y.1) (hEdge : H x y ≠ 0)
    (a : Qubit) (ha : Module.finrank ℂ (matterClockSliceSubspace ctx a a) = 3) :
    ∃ N : Module.Dual ℂ QMat, N ≠ 0 ∧
      ∀ g : SiteGate B, localLiftB g ∈ ctx.G → ∀ (i j : Label B) (O : QMat),
        i ≠ j → i.1 = a → j.1 = a → ∃ c : ℂ, clockEntryFunctional g O i j = c • N := by
  let W := (matterClockSliceSubspace ctx a a).dualAnnihilator
  have hrW : Module.finrank ℂ W = 1 := (ctx_same_order_rank_three_residual ctx a ha H hd hk).1
  obtain ⟨N,hN⟩ := (finrank_le_one_iff (K := ℂ) (V := W)).mp (by omega)
  have hN0 : (N : Module.Dual ℂ QMat) ≠ 0 := by
    intro hz
    have hz' : N = 0 := Subtype.ext hz
    haveI : Subsingleton W := ⟨fun f g => by
      obtain ⟨c,hc⟩ := hN f
      obtain ⟨d,hd⟩ := hN g
      rw [hz',smul_zero] at hc hd
      exact hc.symm.trans hd⟩
    have h0 : Module.finrank ℂ W = 0 := Module.finrank_zero_of_subsingleton
    omega
  refine ⟨N,hN0,fun g hg i j O hij hi hj => ?_⟩
  have hM := ctx_clock_entries_annihilate_of_paired_rank_seven ctx H hH hd hk
    h01 h10 hr x y hxy hEdge g hg i j hij O
  rw [hi,hj] at hM
  obtain ⟨c,hc⟩ := hN ⟨_,hM⟩
  exact ⟨c,(congrArg Subtype.val hc).symm⟩

private theorem ctx_siteB_diagonal_of_cross_edge_and_paired_rank_seven (ctx : QuantumContext B)
    (H : CMatrix (Label B) (Label B)) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (hr : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx))
    (x y : Label B) (hxy : x.1 ≠ y.1) (hEdge : H x y ≠ 0)
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G)
    (O : QMat) (u v : Qubit) (i j : Label B) (hij : i ≠ j) :
    activeHeisenbergBlock g O u v i j = 0 := by
  have he := ctx_clock_entries_annihilate_of_paired_rank_seven ctx H hH hd hk
    (hFull 0 1) (hFull 1 0) hr x y hxy hEdge g hg i j hij O
  rw [← clockEntryFunctional_matUnit]
  apply (Submodule.mem_dualAnnihilator _).mp he
  rw [hFull]
  trivial

/-- An actual strict terminal with a cross-order phase edge and full
rectangles is separable at paired rank seven on each site. The total
coupled rank can be lower than fifteen. -/
theorem quantum_strict_b2_full_rectangles_cross_edge_sep
    (ctx : QuantumContext B) (H : CMatrix (Label B) (Label B)) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFullA : ∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤)
    (hFullB : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (hrA : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx.swap))
    (hrB : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx))
    (x y : Label B) (hxy : x.1 ≠ y.1) (hEdge : H x y ≠ 0)
    (word : List (LocalLetter B)) (hw : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) (ρ : Density (Label B)) :
    IsPSDProductSum (terminalMatter ctx ρ.matrix) := by
  have hn : H ≠ 0 := fun h => hEdge (by rw [h]; rfl)
  rw [terminalMatter,← hT]
  apply ctx_clock_diagonal_onesite_sep ctx hFullB hFullA H hH hd hn hk _ _ word hw ρ
  · intro g hg
    exact ctx_siteB_diagonal_of_cross_edge_and_paired_rank_seven ctx.swap H hH hd
      (fun X => (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)) hFullA hrA
      x y hxy hEdge g (localLiftB_mem_swap ctx g hg)
  · exact ctx_siteB_diagonal_of_cross_edge_and_paired_rank_seven ctx H hH hd hk hFullB hrB
      x y hxy hEdge

/-- The frozen single-order argument uses only the four independent
spans and the marginal positivity tests. -/
theorem quantum_strict_b2_full_rectangles_single_order_sep
    (ctx : QuantumContext B) (H : CMatrix (Label B) (Label B)) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (a : Qubit) (ha : ∀ i j, H i j ≠ 0 → i.1 = a ∧ j.1 = a)
    (hFullA : ∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤)
    (hFullB : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (hρA : (matterMarginalA ctx.ω.matrix).PosDef)
    (hρB : (partialTraceLeftQ ctx.ω.matrix).PosDef)
    (word : List (LocalLetter B)) (hw : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) (ρ : Density (Label B)) :
    IsPSDProductSum (terminalMatter ctx ρ.matrix) := by
  by_cases hAct : HasActive ctx
  · obtain ⟨g,hg,hMem⟩ := hAct
    have hSmall := ctx_clock_single_order_active_component_card_le_two ctx H hH hd hk
      a ha hFullA hFullB hρA hρB g hMem hg
    exact (ctx_active_single_order_matching_impossible ctx H hH a
      (MatchingData.mk hd hk ha hFullA hFullB hSmall) hn ⟨g,hg,hMem⟩ word hw hT).elim
  · have hD (g : SiteGate B) (hg : localLiftA g ∈ ctx.G ∨ localLiftB g ∈ ctx.G)
        (O : QMat) (u v : Qubit) (i j : Label B) (hij : i ≠ j) :
        activeHeisenbergBlock g O u v i j = 0 :=
      by_contra fun h => hAct ⟨g,⟨O,u,v,i,j,hij,h⟩,hg⟩
    rw [terminalMatter,← hT]
    exact ctx_clock_diagonal_onesite_sep ctx hFullB hFullA H hH hd hn hk
      (fun g hg => hD g (Or.inl hg)) (fun g hg => hD g (Or.inr hg)) word hw ρ

end RectanglePairs

section PhaseTransfer

open private nativeMatterReadout_single from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close
open private nativeMatterReadoutLinear sum_over_embedding_of_support from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private partialTraceRight_matter_conj from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12ActiveClose

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- On the two specified mediator labels, the column sends its matter
index to the mediator and its mediator index to matter. The complex
coefficient may depend on both incoming indices. -/
def PhaseTransferOn (e : Qubit ↪ Label B) (z : Qubit → Qubit → ℂ)
    (g : SiteGate B) : Prop :=
  ∀ (p q b : Qubit) (k : Label B),
    g (p,k) (q,e b) = if p = b ∧ k = e q then z q b else 0

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Independent input and output matter frames on a phase transfer.
The matrix on the complement of the pair is unrestricted. -/
def FramedPhaseTransferOn [DecidableEq B] (e : Qubit ↪ Label B) (g : SiteGate B)
    [Fintype B] : Prop :=
  ∃ (V U : QMat) (s : SiteGate B) (z : Qubit → Qubit → ℂ),
    Vᴴ * V = 1 ∧ Uᴴ * U = 1 ∧ (∀ a b, z a b * star (z a b) = 1) ∧
    PhaseTransferOn e z s ∧
    g = (U ⊗ₖ (1 : CMatrix (Label B) (Label B))) * s *
      (Vᴴ ⊗ₖ (1 : CMatrix (Label B) (Label B)))

omit [Nonempty B] in
private theorem mixed_phase_transfer_column (e : Qubit ↪ Label B)
    (z w : Qubit → Qubit → ℂ) (g h : SiteGate B)
    (hg : PhaseTransferOn e z g) (hh : PhaseTransferOn e w h)
    (p : Path) (a c b : Qubit) (k : Label B) :
    (localLiftB h * localLiftA g) (p,k) ((a,c),e b) =
      if p = (b,a) ∧ k = e c then z a b * w c a else 0 := by
  rcases p with ⟨r,s⟩
  unfold PhaseTransferOn at hg hh
  rw [Matrix.mul_apply,Finset.sum_eq_single ((b,c),e a)]
  · rw [HeadlineShadowGQFTExclusion.localLiftB_apply,HeadlineShadowGQFTExclusion.localLiftA_apply,
      hg,hh]
    by_cases hr : r = b <;> by_cases hs : s = a <;> by_cases hk : k = e c <;>
      simp [hr,hs,hk,Prod.mk.injEq,mul_comm]
  · rintro ⟨⟨r',s'⟩,k'⟩ _ hn
    have h' : ¬ (r' = b ∧ k' = e a) ∨ s' ≠ c := by
      by_cases h' : r' = b ∧ k' = e a
      · exact Or.inr fun hc => hn (Prod.ext (Prod.ext h'.1 hc) h'.2)
      · exact Or.inl h'
    rw [HeadlineShadowGQFTExclusion.localLiftA_apply,hg]
    rcases h' with h' | h' <;> simp [h']
  · simp

omit [Nonempty B] in
private theorem mixed_phase_transfer_entry (e : Qubit ↪ Label B)
    (z w : Qubit → Qubit → ℂ) (g h : SiteGate B)
    (hg : PhaseTransferOn e z g) (hh : PhaseTransferOn e w h)
    (hw : ∀ a b, w a b * star (w a b) = 1) (Ω : Matter)
    (s t b d a : Qubit) :
    nativeMatterReadout (localLiftB h * localLiftA g) Ω (Matrix.single (e s) (e t) 1)
      (b,a) (d,a) =
        if b = s ∧ d = t then
          (z a s * star (z a t)) * ∑ c : Qubit, Ω (a,c) (a,c)
        else 0 := by
  let W := localLiftB h * localLiftA g
  let M := fun (k : Label B) (j : Qubit) => matterBlock W k (e j)
  have hEntry (k : Label B) (j x y : Qubit) (q : Path) :
      M k j (x,y) q =
        if x = j ∧ y = q.1 ∧ k = e q.2 then z q.1 j * w q.2 q.1 else 0 := by
    rcases q with ⟨r,c⟩
    change (localLiftB h * localLiftA g) ((x,y),k) ((r,c),e j) = _
    rw [mixed_phase_transfer_column e z w g h hg hh]
    simp [Prod.mk.injEq,and_assoc]
  have hRow (c j x y : Qubit) (q : Path) :
      M (e c) j (x,y) q = if x = j ∧ q = (y,c) then z y j * w c y else 0 := by
    rw [hEntry]
    rcases q with ⟨r,k⟩
    by_cases hp : (r,k) = (y,c)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
      simp
    · have hn : ¬ (x = j ∧ y = r ∧ e c = e k) := fun h =>
        hp (Prod.ext h.2.1.symm (e.injective h.2.2).symm)
      exact (if_neg hn).trans (if_neg (fun h => hp h.2)).symm
  rw [nativeMatterReadout_single,Matrix.sum_apply]
  change (∑ k : Label B, (M k s * Ω * (M k t)ᴴ) (b,a) (d,a)) = _
  rw [sum_over_embedding_of_support e]
  · have hFirst (c : Qubit) (q : Path) :
        (M (e c) s * Ω) (b,a) q =
          if b = s then (z a s * w c a) * Ω (a,c) q else 0 := by
      rw [Matrix.mul_apply,Finset.sum_eq_single (a,c)]
      · by_cases hb : b = s <;> simp [hRow,hb]
      · intro p _ hp
        simp [hRow,hp]
      · simp
    have hBoth (c : Qubit) :
        (M (e c) s * Ω * (M (e c) t)ᴴ) (b,a) (d,a) =
          if b = s ∧ d = t then
            (z a s * star (z a t)) * Ω (a,c) (a,c)
          else 0 := by
      rw [Matrix.mul_apply,Finset.sum_eq_single (a,c)]
      · rw [hFirst,Matrix.conjTranspose_apply,hRow]
        by_cases hb : b = s <;> by_cases hd : d = t <;> simp [hb,hd]
        change z a s * w c a * Ω (a,c) (a,c) * (star (z a t) * star (w c a)) =
          z a s * star (z a t) * Ω (a,c) (a,c)
        rw [show z a s * w c a * Ω (a,c) (a,c) *
            (star (z a t) * star (w c a)) =
            (w c a * star (w c a)) *
              ((z a s * star (z a t)) * Ω (a,c) (a,c)) by ring, hw,one_mul]
      · intro q _ hq
        simp [Matrix.conjTranspose_apply,hRow,hq]
      · simp
    simp only [hBoth]
    by_cases hb : b = s ∧ d = t
    · simp only [if_pos hb, Finset.mul_sum]
    · simp [hb]
  · intro k hk
    have hM : M k s = 0 := by
      ext ⟨x,y⟩ ⟨r,c⟩
      rw [hEntry]
      exact if_neg (fun h => hk ⟨c,h.2.2.symm⟩)
    rw [hM,Matrix.zero_mul,Matrix.zero_mul,Matrix.zero_apply]

omit [Nonempty B] in
private theorem phase_transfer_detects_both_orientations (e : Qubit ↪ Label B)
    (z w : Qubit → Qubit → ℂ) (g h : SiteGate B)
    (hg : PhaseTransferOn e z g) (hh : PhaseTransferOn e w h)
    (hz : ∀ a b, z a b * star (z a b) = 1)
    (hw : ∀ a b, w a b * star (w a b) = 1)
    (Ω : Matter) (hΩ : Ω.trace = 1) (c d : ℂ) :
    nativeMatterReadout (localLiftB h * localLiftA g) Ω
      (c • Matrix.single (e 0) (e 1) 1 + d • Matrix.single (e 1) (e 0) 1) = 0 →
      c = 0 ∧ d = 0 := by
  let R := nativeMatterReadoutLinear (localLiftB h * localLiftA g) Ω
  intro h0
  have hRead : R (c • Matrix.single (e 0) (e 1) 1 +
      d • Matrix.single (e 1) (e 0) 1) = 0 := h0
  rw [map_add,map_smul,map_smul] at hRead
  obtain ⟨a,ha⟩ : ∃ a : Qubit, (∑ b : Qubit, Ω (a,b) (a,b)) ≠ 0 := by
    by_contra! h
    have hz0 : Ω.trace = 0 := by
      rw [Matrix.trace,Fintype.sum_prod_type]
      exact Finset.sum_eq_zero fun a _ => h a
    exact zero_ne_one (hz0.symm.trans hΩ)
  have hZ (x y : Qubit) : (z a x * star (z a y)) * (∑ b : Qubit, Ω (a,b) (a,b)) ≠ 0 := by
    have hn (x : Qubit) : z a x ≠ 0 := by
      intro he
      simpa [he] using hz a x
    exact mul_ne_zero (mul_ne_zero (hn x) (star_ne_zero.mpr (hn y))) ha
  constructor
  · have he := congrFun (congrFun hRead ((0,a) : Path)) ((1,a) : Path)
    change c * nativeMatterReadout (localLiftB h * localLiftA g) Ω
        (Matrix.single (e 0) (e 1) 1) (0,a) (1,a) +
      d * nativeMatterReadout (localLiftB h * localLiftA g) Ω
        (Matrix.single (e 1) (e 0) 1) (0,a) (1,a) = 0 at he
    have hfwd := mixed_phase_transfer_entry e z w g h hg hh hw Ω 0 1 0 1 a
    have hrev := mixed_phase_transfer_entry e z w g h hg hh hw Ω 1 0 0 1 a
    rw [if_pos ⟨rfl,rfl⟩] at hfwd
    rw [if_neg (fun h => (by decide : (0 : Qubit) ≠ 1) h.1)] at hrev
    rw [hfwd,hrev,mul_zero,add_zero] at he
    exact (mul_eq_zero.mp he).resolve_right (hZ 0 1)
  · have he := congrFun (congrFun hRead ((1,a) : Path)) ((0,a) : Path)
    change c * nativeMatterReadout (localLiftB h * localLiftA g) Ω
        (Matrix.single (e 0) (e 1) 1) (1,a) (0,a) +
      d * nativeMatterReadout (localLiftB h * localLiftA g) Ω
        (Matrix.single (e 1) (e 0) 1) (1,a) (0,a) = 0 at he
    have hfwd := mixed_phase_transfer_entry e z w g h hg hh hw Ω 0 1 1 0 a
    have hrev := mixed_phase_transfer_entry e z w g h hg hh hw Ω 1 0 1 0 a
    rw [if_neg (fun h => (by decide : (1 : Qubit) ≠ 0) h.1)] at hfwd
    rw [if_pos ⟨rfl,rfl⟩] at hrev
    rw [hfwd,hrev,mul_zero,zero_add] at he
    exact (mul_eq_zero.mp he).resolve_right (hZ 1 0)

omit [Nonempty B] in
private theorem framed_mixed_word (g h : SiteGate B) (A C U V : QMat) :
    let J := (1 : CMatrix (Label B) (Label B))
    localLiftB ((V ⊗ₖ J) * h * (Cᴴ ⊗ₖ J)) *
      localLiftA ((U ⊗ₖ J) * g * (Aᴴ ⊗ₖ J)) =
      ((U ⊗ₖ V) ⊗ₖ J) * (localLiftB h * localLiftA g) * ((A ⊗ₖ C) ⊗ₖ J)ᴴ := by
  intro J
  simp only [← HeadlineShadowGQFTExclusion.localLiftA_mul,← HeadlineShadowGQFTExclusion.localLiftB_mul,
    localLiftA_kronecker,localLiftB_kronecker]
  have hOut : ((1 : QMat) ⊗ₖ V) ⊗ₖ J * ((U ⊗ₖ (1 : QMat)) ⊗ₖ J) =
      (U ⊗ₖ V) ⊗ₖ J := by
    dsimp only [J]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul,Matrix.one_mul,Matrix.mul_one]
  have hIn : (((1 : QMat) ⊗ₖ Cᴴ) ⊗ₖ J) * ((Aᴴ ⊗ₖ (1 : QMat)) ⊗ₖ J) =
      ((A ⊗ₖ C) ⊗ₖ J)ᴴ := by
    dsimp only [J]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_kronecker,Matrix.conjTranspose_kronecker,
      Matrix.one_mul,Matrix.one_mul,Matrix.mul_one,Matrix.conjTranspose_one]
  calc
    _ = (((((1 : QMat) ⊗ₖ V) ⊗ₖ J) * localLiftB h) *
        (((1 : QMat) ⊗ₖ Cᴴ) ⊗ₖ J)) *
        ((U ⊗ₖ (1 : QMat)) ⊗ₖ J) * localLiftA g *
        ((Aᴴ ⊗ₖ (1 : QMat)) ⊗ₖ J) := by simp only [Matrix.mul_assoc]
    _ = (((1 : QMat) ⊗ₖ V) ⊗ₖ J) *
        (((U ⊗ₖ (1 : QMat)) ⊗ₖ J) * localLiftB h) * localLiftA g *
        (((1 : QMat) ⊗ₖ Cᴴ) ⊗ₖ J) * ((Aᴴ ⊗ₖ (1 : QMat)) ⊗ₖ J) := by
          have hAC : (((1 : QMat) ⊗ₖ Cᴴ) ⊗ₖ J) * ((U ⊗ₖ (1 : QMat)) ⊗ₖ J) =
              ((U ⊗ₖ (1 : QMat)) ⊗ₖ J) * (((1 : QMat) ⊗ₖ Cᴴ) ⊗ₖ J) := by
            dsimp only [J]
            rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
              ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,
              Matrix.mul_one,Matrix.mul_one,Matrix.one_mul,Matrix.mul_one]
          calc
            _ = (((((1 : QMat) ⊗ₖ V) ⊗ₖ J) * localLiftB h) *
                ((((1 : QMat) ⊗ₖ Cᴴ) ⊗ₖ J) * ((U ⊗ₖ (1 : QMat)) ⊗ₖ J))) *
                localLiftA g * ((Aᴴ ⊗ₖ (1 : QMat)) ⊗ₖ J) := by simp only [Matrix.mul_assoc]
            _ = _ := by
              rw [hAC]
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (((1 : QMat) ⊗ₖ Cᴴ) ⊗ₖ J),
                ← localLiftA_comm_siteB g Cᴴ, Matrix.mul_assoc,
                ← Matrix.mul_assoc (localLiftB h), ← localLiftB_comm_siteA h U,
                Matrix.mul_assoc]
    _ = _ := by
      rw [← Matrix.mul_assoc (((1 : QMat) ⊗ₖ V) ⊗ₖ J), hOut,
        Matrix.mul_assoc ((U ⊗ₖ V) ⊗ₖ J),
        Matrix.mul_assoc (((U ⊗ₖ V) ⊗ₖ J) * (localLiftB h * localLiftA g)),
        hIn]

omit [Nonempty B] in
private theorem framed_readout (W : Gate B) (A U : Matter)
    (Ω : Matter) (X : CMatrix (Label B) (Label B)) :
    let J := (1 : CMatrix (Label B) (Label B))
    nativeMatterReadout ((U ⊗ₖ J) * W * (A ⊗ₖ J)ᴴ) Ω X =
      U * nativeMatterReadout W (Aᴴ * Ω * A) X * Uᴴ := by
  intro J
  let P := U ⊗ₖ J
  let Q := A ⊗ₖ J
  have hQ : Qᴴ * (Ω ⊗ₖ X) * Q = (Aᴴ * Ω * A) ⊗ₖ X := by
    dsimp only [Q,J]
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  change partialTraceRight (P * W * Qᴴ * (Ω ⊗ₖ X) * (P * W * Qᴴ)ᴴ) = _
  rw [show P * W * Qᴴ * (Ω ⊗ₖ X) * (P * W * Qᴴ)ᴴ =
      P * (W * (Qᴴ * (Ω ⊗ₖ X) * Q) * Wᴴ) * Pᴴ by
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc],
    hQ, partialTraceRight_matter_conj]
  rfl

omit [Nonempty B] in
private theorem framed_readout_reduce (W : Gate B) (A U : Matter) (hU : Uᴴ * U = 1)
    (Ω : Matter) (X : CMatrix (Label B) (Label B)) :
    let J := (1 : CMatrix (Label B) (Label B))
    nativeMatterReadout ((U ⊗ₖ J) * W * (A ⊗ₖ J)ᴴ) Ω X = 0 →
      nativeMatterReadout W (Aᴴ * Ω * A) X = 0 := by
  intro J h
  rw [framed_readout] at h
  have he := congrArg (fun Y : Matter => Uᴴ * Y * U) h
  simpa only [Matrix.mul_zero,Matrix.zero_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᴴ U, ← Matrix.mul_assoc _ Uᴴ U, hU,Matrix.one_mul,Matrix.mul_one] using he

/-- Opposite-site phase transfers on the very same two mediator labels
cannot both occur in an admitted strict context. The mixed word separates
both orientations of their edge, including when the edge is visible. -/
theorem ctx_no_overlapping_framed_phase_transfers (ctx : QuantumContext B)
    (H : CMatrix (Label B) (Label B))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (e : Qubit ↪ Label B) (g h : SiteGate B)
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (hA : FramedPhaseTransferOn e g) (hB : FramedPhaseTransferOn e h) :
    False := by
  have hW := ctx.hG_mul _ hh _ hg
  obtain ⟨A,U,g₀,z,hA,hU,hz,hg₀,rfl⟩ := hA
  obtain ⟨C,V,h₀,w,hC,hV,hw,hh₀,rfl⟩ := hB
  let P : Matter := A ⊗ₖ C
  let Q : Matter := U ⊗ₖ V
  have hUnitP : Pᴴ * P = 1 := by
    simp only [P,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,hA,hC,Matrix.one_kronecker_one]
  have hUnitQ : Qᴴ * Q = 1 := by
    simp only [Q,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,hU,hV,Matrix.one_kronecker_one]
  let Ω := Pᴴ * ctx.ω.matrix * P
  have hΩ : Ω.trace = 1 := by
    dsimp only [Ω]
    rw [Matrix.trace_mul_comm (Pᴴ * ctx.ω.matrix) P, ← Matrix.mul_assoc,
      mul_eq_one_comm.mp hUnitP, Matrix.one_mul, ctx.ω.trace_one]
  have hAnn (X : CMatrix (Label B) (Label B))
      (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
      nativeMatterReadout (localLiftB h₀ * localLiftA g₀) Ω X = 0 := by
    have he := (ctx.hAnn _ hW X hX).1
    change nativeMatterReadout _ ctx.ω.matrix X = 0 at he
    rw [framed_mixed_word] at he
    exact framed_readout_reduce _ P Q hUnitQ ctx.ω.matrix X he
  have hSep (c d : ℂ) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T
      (c • Matrix.single (e 0) (e 1) 1 + d • Matrix.single (e 1) (e 0) 1)) :
      c = 0 ∧ d = 0 :=
    phase_transfer_detects_both_orientations e z w g₀ h₀ hg₀ hh₀ hz hw Ω hΩ c d (hAnn _ hX)
  have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
  by_cases he : H (e 1) (e 0) = 0
  · have h := hSep 1 0 (by simpa using offdiag_unit_kernel ctx H hk _ _ hne he)
    exact one_ne_zero h.1
  · have h := ctx_phaseProbe_mem_kernel ctx H hk (e 0) (e 1) hne
    change InQuantumShadowKernel ctx.ω.matrix ctx.T
      (H (e 0) (e 1) • Matrix.single (e 0) (e 1) 1 -
       H (e 1) (e 0) • Matrix.single (e 1) (e 0) 1) at h
    have he' := (hSep (H (e 0) (e 1)) (-H (e 1) (e 0))
      (by simpa only [sub_eq_add_neg,neg_smul] using h)).2
    exact he (neg_eq_zero.mp he')

end PhaseTransfer

section BlockTransferAlphabet

variable {B S : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private def restrictSiteGate (block : Label B → S) (c : S) (g : SiteGate B) :
    CMatrix (Qubit × {i : Label B // block i = c}) (Qubit × {i : Label B // block i = c}) :=
  g.submatrix (fun p => (p.1,p.2.val)) (fun p => (p.1,p.2.val))

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- The restriction of a one-site letter to a mediator block factors
between that matter qubit and the mediator. -/
def BlockSiteProduct (block : Label B → S) (c : S) (g : SiteGate B) : Prop :=
  ∃ U V, restrictSiteGate block c g = U ⊗ₖ V

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem restrict_liftA (block : Label B → S) (c : S) (g : SiteGate B) :
    componentRestriction (blockEmbedding block c) (blockEmbedding block c) (localLiftA g) =
      siteCutTensor .b 1 (restrictSiteGate block c g) := by
  ext ⟨⟨a,b⟩,i⟩ ⟨⟨d,e⟩,j⟩
  rfl

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem restrict_liftB (block : Label B → S) (c : S) (g : SiteGate B) :
    componentRestriction (blockEmbedding block c) (blockEmbedding block c) (localLiftB g) =
      siteCutTensor .a 1 (restrictSiteGate block c g) := by
  ext ⟨⟨a,b⟩,i⟩ ⟨⟨d,e⟩,j⟩
  rfl

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem restrict_product_lift (block : Label B → S) (c : S) (g : SiteGate B)
    (U : QMat) (V : CMatrix {i : Label B // block i = c} {i : Label B // block i = c})
    (h : restrictSiteGate block c g = U ⊗ₖ V) :
    componentRestriction (blockEmbedding block c) (blockEmbedding block c) (localLiftA g) =
      siteCutTensor .a U ((1 : QMat) ⊗ₖ V) ∧
    componentRestriction (blockEmbedding block c) (blockEmbedding block c) (localLiftB g) =
      siteCutTensor .b U ((1 : QMat) ⊗ₖ V) := by
  rw [restrict_liftA,restrict_liftB,h]
  constructor <;> ext ⟨⟨p,q⟩,i⟩ ⟨⟨r,s⟩,j⟩ <;>
    simp only [siteCutTensor,siteCutLayout,agLayout,bgLayout,Matrix.submatrix_apply,
      Equiv.coe_fn_mk,Matrix.kroneckerMap_apply] <;> ring

/-- If a block has nonproduct letters at both sites, a common framed
transfer pair would contradict the admitted mixed-word test. Thus the
given block classification supplies a spectator cut in every block. -/
theorem quantum_strict_b2_block_transfer_alphabet_sep
    [Fintype S] [DecidableEq S] (ctx : QuantumContext B)
    (H : CMatrix (Label B) (Label B))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (block : Label B → S) (word : List (LocalLetter B))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G) (hT : localCircuit word = ctx.T)
    (hPres : ∀ l ∈ word, ∀ p q : Whole (Label B),
      block p.2 ≠ block q.2 → l.toMatrix p q = 0)
    (hClass : ∀ c,
      (∀ g, LocalLetter.siteA g ∈ word → BlockSiteProduct block c g) ∨
      (∀ g, LocalLetter.siteB g ∈ word → BlockSiteProduct block c g) ∨
      ∃ e : Qubit ↪ Label B, (∀ b, block (e b) = c) ∧
        (∀ g, LocalLetter.siteA g ∈ word → ¬ BlockSiteProduct block c g →
          FramedPhaseTransferOn e g) ∧
        (∀ g, LocalLetter.siteB g ∈ word → ¬ BlockSiteProduct block c g →
          FramedPhaseTransferOn e g))
    (ρ : Density (Label B)) :
    IsPSDProductSum (terminalMatter ctx ρ.matrix) := by
  have cuts (c : S) :
      ∃ site : ProcessEmbedding.Lab, ∀ l ∈ word, ∃ U V,
        componentRestriction (blockEmbedding block c) (blockEmbedding block c) l.toMatrix =
          siteCutTensor site U V := by
    have hc : (∀ g, LocalLetter.siteA g ∈ word → BlockSiteProduct block c g) ∨
        (∀ g, LocalLetter.siteB g ∈ word → BlockSiteProduct block c g) := by
      rcases hClass c with hA | hB | ⟨e,_,hA,hB⟩
      · exact Or.inl hA
      · exact Or.inr hB
      · by_cases hA' : ∀ g, LocalLetter.siteA g ∈ word → BlockSiteProduct block c g
        · exact Or.inl hA'
        · right
          intro h hh
          by_contra hn
          push_neg at hA'
          obtain ⟨g,hg,hng⟩ := hA'
          exact ctx_no_overlapping_framed_phase_transfers ctx H hk e g h
            (hMem _ hg) (hMem _ hh) (hA g hg hng) (hB h hh hn)
    rcases hc with hA | hB
    · refine ⟨.a,fun l hl => ?_⟩
      cases l with
      | siteA g =>
        obtain ⟨U,V,hg⟩ := hA g hl
        exact ⟨U,(1 : QMat) ⊗ₖ V,(restrict_product_lift block c g U V hg).1⟩
      | siteB g => exact ⟨1,restrictSiteGate block c g,restrict_liftB block c g⟩
    · refine ⟨.b,fun l hl => ?_⟩
      cases l with
      | siteA g => exact ⟨1,restrictSiteGate block c g,restrict_liftA block c g⟩
      | siteB g =>
        obtain ⟨U,V,hg⟩ := hB g hl
        exact ⟨U,(1 : QMat) ⊗ₖ V,(restrict_product_lift block c g U V hg).2⟩
  choose site hs using cuts
  rw [terminalMatter,← hT]
  exact localCircuit_blockwise_siteCut_sep block site word hPres hs ctx.ω.matrix ctx.hSep
    ρ.matrix ρ.positive

end BlockTransferAlphabet

section ProductRays

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- The Site-A input ray `a` is sent to the Site-A output ray `b`
on all mediator and Site-B inputs. -/
def RoutesSiteARay (W : Gate B) (a b : Qubit) : Prop :=
  ∀ (p : Path) (q : Qubit) (i j : Label B), p.1 ≠ b → W (p,i) ((a,q),j) = 0

/-- A ray may pass through different Site-A labels at intermediate
positions of a circuit word. -/
inductive SiteARayWord : List (LocalLetter B) → Qubit → Qubit → Prop
  | nil (a : Qubit) : SiteARayWord [] a a
  | cons {l : LocalLetter B} {w : List (LocalLetter B)} {a b c : Qubit} :
      RoutesSiteARay l.toMatrix a b → SiteARayWord w b c → SiteARayWord (l :: w) a c

omit [DecidableEq B] [Nonempty B] in
private theorem routesSiteARay_mul (V W : Gate B) (a b c : Qubit)
    (hV : RoutesSiteARay V b c) (hW : RoutesSiteARay W a b) :
    RoutesSiteARay (V * W) a c := by
  intro p q i j hpc
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun ⟨⟨r,s⟩,k⟩ _ => ?_
  by_cases he : r = b
  · subst r
    rw [hV p s i k hpc,zero_mul]
  · rw [hW (r,s) q k j he,mul_zero]

omit [Nonempty B] in
/-- Checking only the followed Site-A columns of the individual
letters proves the whole-word column condition. -/
theorem localCircuit_routesSiteARay {word : List (LocalLetter B)} {a b : Qubit}
    (h : SiteARayWord word a b) : RoutesSiteARay (localCircuit word) a b := by
  induction h with
  | nil a =>
    intro p q i j h
    exact Matrix.one_apply_ne (fun e => h (congrArg (fun x : Whole (Label B) => x.1.1) e))
  | @cons l w a b c hl ht ih =>
    exact routesSiteARay_mul _ _ a b c ih hl

omit [Nonempty B] in
private theorem routesSiteARay_single_slice (W : Gate B) (a b : Qubit)
    (hW : RoutesSiteARay W a b) (S : QMat) (hS : S.PosSemidef)
    (ρ : CMatrix (Label B) (Label B)) (hρ : ρ.PosSemidef) :
    IsPSDProductSum (nativeMatterReadout W ((Matrix.single a a 1 : QMat) ⊗ₖ S) ρ) := by
  let J : CMatrix (Qubit × Label B) (Qubit × Label B) := 1
  let P := siteCutTensor .a (Matrix.single a a (1 : ℂ)) J
  let V : CMatrix (Qubit × Label B) (Qubit × Label B) :=
    fun i j => W ((b,i.1),i.2) ((a,j.1),j.2)
  let R := siteCutTensor .a (Matrix.single b a (1 : ℂ)) V
  let X := siteCutTensor .a (Matrix.single a a (1 : ℂ)) (S ⊗ₖ ρ)
  have hX : (((Matrix.single a a 1 : QMat) ⊗ₖ S) ⊗ₖ ρ) = X := by
    ext ⟨⟨u,v⟩,i⟩ ⟨⟨r,s⟩,j⟩
    change ((Matrix.single a a 1 : QMat) u r * S v s) * ρ i j =
      (Matrix.single a a 1 : QMat) u r * (S v s * ρ i j)
    exact mul_assoc _ _ _
  have hP : P = Matrix.diagonal (fun x : Whole (Label B) =>
      if x.1.1 = a then 1 else 0) := by
    ext ⟨⟨u,v⟩,i⟩ ⟨⟨r,s⟩,j⟩
    change (Matrix.single a a 1 : QMat) u r *
        (1 : CMatrix (Qubit × Label B) (Qubit × Label B)) (v,i) (s,j) = _
    simp only [Matrix.single_apply,Matrix.one_apply,Matrix.diagonal_apply,Prod.mk.injEq]
    by_cases hur : u = r
    · subst r
      by_cases hu : a = u <;> by_cases hv : v = s <;>
        by_cases hi : i = j <;> simp [hu,hv,hi,Ne.symm]
    · have hne : ¬ (a = u ∧ a = r) := fun he => hur (he.1.symm.trans he.2)
      simp [hur,hne]
  have hR : W * P = R := by
    rw [hP]
    ext ⟨⟨u,v⟩,i⟩ ⟨⟨r,s⟩,j⟩
    rw [Matrix.mul_diagonal]
    by_cases hu : u = b <;> by_cases hr : r = a
    · subst u
      subst r
      simp [R,V,siteCutTensor,siteCutLayout,bgLayout,Matrix.kroneckerMap_apply]
    · simp [R,siteCutTensor,siteCutLayout,bgLayout,Matrix.kroneckerMap_apply,
        hr,Ne.symm hr]
    · subst r
      simp [R,siteCutTensor,siteCutLayout,bgLayout,Matrix.kroneckerMap_apply,
        Ne.symm hu,hW (u,v) s i j hu]
    · simp [R,siteCutTensor,siteCutLayout,bgLayout,Matrix.kroneckerMap_apply,
        hr,Ne.symm hr]
  have hPXP : P * X * Pᴴ = X := by
    rw [siteCutTensor_adj,siteCutTensor_mul,siteCutTensor_mul]
    simp [J,Matrix.conjTranspose_single,Matrix.single_mul_single_same,X]
  have hSand : W * X * Wᴴ = R * X * Rᴴ := by
    rw [← hR,Matrix.conjTranspose_mul]
    calc
      _ = W * (P * X * Pᴴ) * Wᴴ := by rw [hPXP]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hLift :
      R * X * Rᴴ =
        siteCutTensor .a (Matrix.single b b (1 : ℂ)) (V * (S ⊗ₖ ρ) * Vᴴ) := by
    rw [siteCutTensor_adj,siteCutTensor_mul,siteCutTensor_mul]
    simp [Matrix.conjTranspose_single,Matrix.single_mul_single_same]
  have hRead (Z : CMatrix (Qubit × Label B) (Qubit × Label B)) :
      partialTraceRight (siteCutTensor .a (Matrix.single b b (1 : ℂ)) Z) =
        Matrix.single b b (1 : ℂ) ⊗ₖ partialTraceRight Z := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [partialTraceRight,siteCutTensor,siteCutLayout,bgLayout,Matrix.submatrix_apply,
      Equiv.coe_fn_mk, Matrix.kroneckerMap_apply,Finset.mul_sum]
  unfold nativeMatterReadout
  rw [hX,hSand,hLift,hRead]
  have hProj : (Matrix.single b b (1 : ℂ) : QMat).PosSemidef := by
    have he : (Matrix.single b b (1 : ℂ) : QMat) =
        Matrix.diagonal (fun i : Qubit => if i = b then (1 : ℂ) else 0) := by
      ext i j
      by_cases h : i = j
      · subst j
        rw [Matrix.diagonal_apply_eq, Matrix.single_apply]
        by_cases hi : i = b <;> simp [hi,Ne.symm]
      · rw [Matrix.diagonal_apply_ne _ h,Matrix.single_apply_of_ne _ _ _ _ _]
        exact fun he => h (he.1.symm.trans he.2)
    rw [he]
    apply Matrix.PosSemidef.diagonal
    intro i
    change (0 : ℂ) ≤ if i = b then 1 else 0
    split <;> simp
  exact isPSDProductSum_single hProj
    (partialTraceRight_positive _ ((hS.kronecker hρ).mul_mul_conjTranspose_same V))

omit [Nonempty B] in
/-- Site A need only route the occupied rays of its product
preparation. Site B can couple arbitrarily to the same mediator
labels. A pure Site-A preparation therefore has a single ray to follow. -/
theorem product_siteA_routed_word_sep (d : Qubit → ℝ) (hd : ∀ a, 0 ≤ d a)
    (S : QMat) (hS : S.PosSemidef) (word : List (LocalLetter B))
    (hRoute : ∀ a, d a ≠ 0 → ∃ b, SiteARayWord word a b)
    (ρ : CMatrix (Label B) (Label B)) (hρ : ρ.PosSemidef) :
    IsPSDProductSum (nativeMatterReadout (localCircuit word)
      (Matrix.diagonal (fun a => (d a : ℂ)) ⊗ₖ S) ρ) := by
  let W := localCircuit word
  let C : Matter →ₗ[ℂ] Gate B :=
    { toFun := fun Y => W * (Y ⊗ₖ ρ) * Wᴴ
      map_add' := by intros; simp only [Matrix.add_kronecker,Matrix.mul_add,Matrix.add_mul]
      map_smul' := by
        intros
        simp only [Matrix.smul_kronecker,Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply] }
  let F : Matter →ₗ[ℂ] Matter := (partialTraceRightLinear (Label B)).comp C
  have hΩ : Matrix.diagonal (fun a : Qubit => (d a : ℂ)) ⊗ₖ S =
      ∑ a : Qubit, (d a : ℂ) • ((Matrix.single a a 1 : QMat) ⊗ₖ S) := by
    ext ⟨p,q⟩ ⟨r,s⟩
    simp only [Matrix.kroneckerMap_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    rw [Finset.sum_eq_single p]
    · by_cases he : p = r <;> simp [he]
    · intro a _ ha
      simp [ha]
    · simp
  change IsPSDProductSum (F (Matrix.diagonal (fun a => (d a : ℂ)) ⊗ₖ S))
  rw [hΩ,map_sum]
  refine Finset.sum_induction _ IsPSDProductSum (fun _ _ => isPSDProductSum_add)
    isPSDProductSum_zero fun a _ => ?_
  by_cases h : d a = 0
  · simp [h,isPSDProductSum_zero]
  · obtain ⟨b,hb⟩ := hRoute a h
    rw [map_smul]
    exact isPSDProductSum_smul (hd a) (routesSiteARay_single_slice W a b
      (localCircuit_routesSiteARay hb) S hS ρ hρ)

omit [Fintype B] [Nonempty B] in
private def siteAFrame (U : QMat) : Gate B :=
  (U ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Label B) (Label B))

omit [Nonempty B] in
private theorem siteAFrame_unitary (U : QMat) (hU : Uᴴ * U = 1) :
    (siteAFrame (B := B) U)ᴴ * siteAFrame U = 1 := by
  simp only [siteAFrame,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,hU,Matrix.one_mul,Matrix.one_kronecker_one]

/-- Each prefix may have its own matter frame. Site-B letters can act
arbitrarily on the mediator, including on labels touched by Site A. -/
inductive FramedSiteARayWord : List (LocalLetter B) → QMat → Qubit → QMat → Qubit → Prop
  | nil (U : QMat) (hU : Uᴴ * U = 1) (a : Qubit) : FramedSiteARayWord [] U a U a
  | cons {l : LocalLetter B} {w : List (LocalLetter B)} {U V Z : QMat} {a b c : Qubit} :
      Vᴴ * V = 1 → RoutesSiteARay ((siteAFrame V)ᴴ * l.toMatrix * siteAFrame U) a b →
      FramedSiteARayWord w V b Z c → FramedSiteARayWord (l :: w) U a Z c

omit [Nonempty B] in
private theorem framedSiteARayWord_route {word : List (LocalLetter B)}
    {U V : QMat} {a b : Qubit} (h : FramedSiteARayWord word U a V b) :
    RoutesSiteARay ((siteAFrame V)ᴴ * localCircuit word * siteAFrame U) a b := by
  induction h with
  | nil U hU a =>
    simp only [localCircuit,Matrix.mul_one,siteAFrame_unitary U hU]
    exact localCircuit_routesSiteARay (SiteARayWord.nil a)
  | @cons l w U V Z a b c hV hl hw ih =>
    change RoutesSiteARay ((siteAFrame Z)ᴴ * (localCircuit w * l.toMatrix) * siteAFrame U) a c
    have hV' := mul_eq_one_comm.mp (siteAFrame_unitary (B := B) V hV)
    have he : ((siteAFrame Z)ᴴ * localCircuit w * siteAFrame V) *
        ((siteAFrame V)ᴴ * l.toMatrix * siteAFrame U) =
        (siteAFrame Z)ᴴ * (localCircuit w * l.toMatrix) * siteAFrame U := by
      calc
        _ = (siteAFrame Z)ᴴ * localCircuit w * (siteAFrame V * (siteAFrame V)ᴴ) *
            l.toMatrix * siteAFrame U := by simp only [Matrix.mul_assoc]
        _ = _ := by simp only [hV',Matrix.mul_one,Matrix.mul_assoc]
    rw [← he]
    exact routesSiteARay_mul _ _ a b c ih hl

omit [Nonempty B] in
/-- A pure Site-A product source can be proved separable by checking
the ray followed at each letter in its own frame. The mixed factor
on Site B and the positive mediator input are arbitrary. -/
theorem product_siteA_pure_framed_word_sep (word : List (LocalLetter B))
    (U V : QMat) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (a b : Qubit) (hRoute : FramedSiteARayWord word U a V b)
    (S : QMat) (hS : S.PosSemidef)
    (ρ : CMatrix (Label B) (Label B)) (hρ : ρ.PosSemidef) :
    IsPSDProductSum (nativeMatterReadout (localCircuit word)
      ((U * Matrix.single a a 1 * Uᴴ) ⊗ₖ S) ρ) := by
  let W := (siteAFrame (B := B) V)ᴴ * localCircuit word * siteAFrame U
  let A : Matter := U ⊗ₖ (1 : QMat)
  let C : Matter := V ⊗ₖ (1 : QMat)
  let Ω : Matter := (U * Matrix.single a a 1 * Uᴴ) ⊗ₖ S
  let J := (1 : CMatrix (Label B) (Label B))
  have hIn : Aᴴ * Ω * A = (Matrix.single a a 1 : QMat) ⊗ₖ S := by
    dsimp only [A,Ω]
    simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
    congr 1
    calc
      _ = (Uᴴ * U) * Matrix.single a a 1 * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU,Matrix.one_mul,Matrix.mul_one]
  have hOut : (C ⊗ₖ J) * W * (A ⊗ₖ J)ᴴ = localCircuit word := by
    change siteAFrame V * ((siteAFrame V)ᴴ * localCircuit word * siteAFrame U) *
      (siteAFrame U)ᴴ = _
    calc
      _ = (siteAFrame V * (siteAFrame V)ᴴ) * localCircuit word *
          (siteAFrame U * (siteAFrame U)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [mul_eq_one_comm.mp (siteAFrame_unitary (B := B) V hV),
          mul_eq_one_comm.mp (siteAFrame_unitary (B := B) U hU),Matrix.one_mul,Matrix.mul_one]
  change IsPSDProductSum (nativeMatterReadout (localCircuit word) Ω ρ)
  rw [← hOut,framed_readout,hIn]
  change IsPSDProductSum ((V ⊗ₖ (1 : QMat)) *
    nativeMatterReadout W ((Matrix.single a a 1 : QMat) ⊗ₖ S) ρ * (V ⊗ₖ (1 : QMat))ᴴ)
  exact isPSDProductSum_conj_local V (1 : QMat)
    (routesSiteARay_single_slice W a b (framedSiteARayWord_route hRoute) S hS ρ hρ)

omit [Nonempty B] in
/-- When both Site-A eigenrays are occupied, each can use a separate
sequence of intermediate frames. Positivity of the source weights
allows the two separable returns to be added. -/
theorem product_siteA_framed_word_sep (word : List (LocalLetter B))
    (U : QMat) (hU : Uᴴ * U = 1) (d : Qubit → ℝ) (hd : ∀ a, 0 ≤ d a)
    (S : QMat) (hS : S.PosSemidef)
    (hRoute : ∀ a, d a ≠ 0 → ∃ (V : QMat) (b : Qubit),
      Vᴴ * V = 1 ∧ FramedSiteARayWord word U a V b)
    (ρ : CMatrix (Label B) (Label B)) (hρ : ρ.PosSemidef) :
    IsPSDProductSum (nativeMatterReadout (localCircuit word)
      ((U * Matrix.diagonal (fun a => (d a : ℂ)) * Uᴴ) ⊗ₖ S) ρ) := by
  let W := localCircuit word
  let C : Matter →ₗ[ℂ] Gate B :=
    { toFun := fun Y => W * (Y ⊗ₖ ρ) * Wᴴ
      map_add' := by intros; simp only [Matrix.add_kronecker,Matrix.mul_add,Matrix.add_mul]
      map_smul' := by
        intros
        simp only [Matrix.smul_kronecker,Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply] }
  let F : Matter →ₗ[ℂ] Matter := (partialTraceRightLinear (Label B)).comp C
  have hdEq : Matrix.diagonal (fun a : Qubit => (d a : ℂ)) =
      ∑ a : Qubit, (d a : ℂ) • Matrix.single a a 1 := by
    ext p q
    simp only [Matrix.sum_apply, Matrix.smul_apply,smul_eq_mul]
    rw [Finset.sum_eq_single p]
    · by_cases h : p = q <;> simp [h]
    · intro a _ ha
      simp [ha]
    · simp
  change IsPSDProductSum (F ((U * Matrix.diagonal (fun a => (d a : ℂ)) * Uᴴ) ⊗ₖ S))
  rw [hdEq]
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  have hSum (M : Qubit → QMat) : (∑ a, M a) ⊗ₖ S = ∑ a, M a ⊗ₖ S := by
    ext ⟨p,q⟩ ⟨r,s⟩
    simp only [Matrix.kroneckerMap_apply,Matrix.sum_apply,Finset.sum_mul]
  rw [hSum]
  simp only [Matrix.smul_kronecker,map_sum]
  refine Finset.sum_induction _ IsPSDProductSum (fun _ _ => isPSDProductSum_add)
    isPSDProductSum_zero fun a _ => ?_
  by_cases he : d a = 0
  · simp [he,isPSDProductSum_zero]
  · obtain ⟨V,b,hV,hRoute⟩ := hRoute a he
    rw [map_smul]
    exact isPSDProductSum_smul (hd a)
      (product_siteA_pure_framed_word_sep word U V hU hV a b hRoute S hS ρ hρ)

/-- Terminal return for an actual local circuit and a product source
with a framed path for each occupied Site-A eigenray. -/
theorem ctx_product_siteA_framed_word_sep (ctx : QuantumContext B)
    (word : List (LocalLetter B)) (hT : ctx.T = localCircuit word)
    (U : QMat) (hU : Uᴴ * U = 1) (d : Qubit → ℝ) (hd : ∀ a, 0 ≤ d a)
    (S : QMat) (hS : S.PosSemidef)
    (hΩ : ctx.ω.matrix = (U * Matrix.diagonal (fun a => (d a : ℂ)) * Uᴴ) ⊗ₖ S)
    (hRoute : ∀ a, d a ≠ 0 → ∃ (V : QMat) (b : Qubit),
      Vᴴ * V = 1 ∧ FramedSiteARayWord word U a V b)
    (ρ : Density (Label B)) :
    IsPSDProductSum (terminalMatter ctx ρ.matrix) := by
  change IsPSDProductSum (nativeMatterReadout ctx.T ctx.ω.matrix ρ.matrix)
  rw [hT,hΩ]
  exact product_siteA_framed_word_sep word U hU d hd S hS hRoute ρ.matrix ρ.positive

end ProductRays

section FinitePairedRanks

open private siteBSlice from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Master

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private def vecPair : (QMat × QMat) ≃ₗ[ℂ] ((Qubit × (Qubit × Qubit)) → ℂ) where
  toFun z i := if i.1 = 0 then z.1 i.2.1 i.2.2 else z.2 i.2.1 i.2.2
  invFun z := (fun i j => z (0,i,j),fun i j => z (1,i,j))
  left_inv z := by simp
  right_inv z := by
    funext ⟨c,i,j⟩
    fin_cases c <;> simp
  map_add' z w := by
    funext ⟨c,i,j⟩
    by_cases hc : c = 0 <;> simp [hc]
  map_smul' s z := by
    funext ⟨c,i,j⟩
    by_cases hc : c = 0 <;> simp [hc]

/-- The 36 clock columns, vectorized on the two requested rectangles. -/
def pairedClockColumns (ctx : QuantumContext B) (p q : Qubit × Qubit) :
    CMatrix (Qubit × (Qubit × Qubit)) (Fin 9 × (Qubit × Qubit)) :=
  fun r t => vecPair
    (siteBSlice (clockedMatter ctx p.1 p.2 t.1.val) t.2.1 t.2.2,
     siteBSlice (clockedMatter ctx q.1 q.2 t.1.val) t.2.1 t.2.2) r

/-- The finite pair test is exact, even when joint clock frequencies
coincide. The same nine powers used for the whole tuple suffice. -/
theorem pairedClockColumns_rank (ctx : QuantumContext B) (p q : Qubit × Qubit) :
    (pairedClockColumns ctx p q).rank =
      Module.finrank ℂ ((coupledClockSliceSubspace ctx).map (clockRectanglePair p q)) := by
  let C := pairedClockColumns ctx p q
  let J := (coupledClockSliceSubspace ctx).map (clockRectanglePair p q)
  have he : J.map vecPair.toLinearMap = LinearMap.range (Matrix.toLin' C) := by
    dsimp only [J]
    rw [coupledClockSliceSubspace_eq_span_first_nine,Submodule.map_span,Submodule.map_span,
      Matrix.range_toLin']
    congr 1
    ext v
    simp only [Set.mem_image,Set.mem_range]
    constructor
    · rintro ⟨_,⟨_,⟨t,rfl⟩,rfl⟩,rfl⟩
      exact ⟨t,rfl⟩
    · rintro ⟨t,rfl⟩
      exact ⟨_,⟨_,⟨t,rfl⟩,rfl⟩,rfl⟩
  change C.rank = _
  rw [Matrix.rank, show C.mulVecLin = Matrix.toLin' C from rfl,← he,
    LinearEquiv.finrank_map_eq]

/-- On four labels the literal comparison forces a cross-order phase
entry, so the paired clock test applies without a phase-support
hypothesis. -/
theorem quantum_model_two_bus_full_rectangles_paired_rank_sep
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Label (Fin 2)) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext (Fin 2)) (hω : ctx.ω = m.point.matter)
    (hTerminal : ctx.T = reindexedCircuit m e m.core.word)
    (H : CMatrix (Label (Fin 2)) (Label (Fin 2))) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFullA : ∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤)
    (hFullB : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (hRankA : 7 ≤ (pairedClockColumns ctx.swap (0,1) (1,0)).rank)
    (hRankB : 7 ≤ (pairedClockColumns ctx (0,1) (1,0)).rank)
    (word : List (LocalLetter (Fin 2))) (hw : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) (ρ : Density (Label (Fin 2))) :
    IsPSDProductSum (terminalMatter ctx ρ.matrix) := by
  obtain ⟨⟨t,ht⟩,_⟩ := quantum_model_two_bus_strict_phase_submatching
    kappa m hB hG hBg e hOrder ctx hω hTerminal H hH hd hn hk
  rw [pairedClockColumns_rank] at hRankA hRankB
  exact quantum_strict_b2_full_rectangles_cross_edge_sep ctx H hH hd hk hFullA hFullB
    hRankA hRankB (0,t) (1,1-t) (by exact Fin.zero_ne_one) ht word hw hT ρ

end FinitePairedRanks

section PullbackProducts

variable {B : Type} [Fintype B] [DecidableEq B]

private theorem activePullback_mul (g : SiteGate B) (hg : g * gᴴ = 1) (O P : QMat) :
    gᴴ * ((O * P) ⊗ₖ (1 : CMatrix (Label B) (Label B))) * g =
      (gᴴ * (O ⊗ₖ (1 : CMatrix (Label B) (Label B))) * g) *
      (gᴴ * (P ⊗ₖ (1 : CMatrix (Label B) (Label B))) * g) := by
  rw [show (O * P) ⊗ₖ (1 : CMatrix (Label B) (Label B)) =
    (O ⊗ₖ (1 : CMatrix (Label B) (Label B))) *
    (P ⊗ₖ (1 : CMatrix (Label B) (Label B))) by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]]
  symm
  calc
    _ = (gᴴ * (O ⊗ₖ (1 : CMatrix (Label B) (Label B)))) * (g * gᴴ) *
        (P ⊗ₖ (1 : CMatrix (Label B) (Label B))) * g := by simp only [Matrix.mul_assoc]
    _ = _ := by simp only [hg,Matrix.mul_one,Matrix.mul_assoc]

/-- In a basis where off-label active blocks are diagonal, multiplicativity
of the unitary pullback relates the two diagonal-label flip responses.
The identity uses every intermediate label of an arbitrary finite bus. -/
theorem activeHeisenberg_flip_product_relation
    (g : SiteGate B) (hg : g * gᴴ = 1)
    (hFlip : ∀ (O : QMat) (i j : Label B), i ≠ j → activeHeisenbergBlock g O 0 1 i j = 0)
    (i j : Label B) (hij : i ≠ j) (O P : QMat) :
    activeHeisenbergBlock g O 0 0 i j * activeHeisenbergBlock g P 0 1 j j +
    activeHeisenbergBlock g O 0 1 i i * activeHeisenbergBlock g P 1 1 i j = 0 := by
  have h := hFlip (O * P) i j hij
  change (gᴴ * ((O * P) ⊗ₖ (1 : CMatrix (Label B) (Label B))) * g) (0,i) (1,j) = 0 at h
  rw [activePullback_mul g hg, Matrix.mul_apply,
    Fintype.sum_prod_type (f := fun p : Qubit × Label B => _), Fin.sum_univ_two] at h
  change ((∑ k : Label B, activeHeisenbergBlock g O 0 0 i k *
      activeHeisenbergBlock g P 0 1 k j) +
    ∑ k : Label B, activeHeisenbergBlock g O 0 1 i k *
      activeHeisenbergBlock g P 1 1 k j) = 0 at h
  have hP : (∑ k : Label B, activeHeisenbergBlock g O 0 0 i k *
      activeHeisenbergBlock g P 0 1 k j) =
        activeHeisenbergBlock g O 0 0 i j * activeHeisenbergBlock g P 0 1 j j := by
    apply Finset.sum_eq_single j
    · intro k _ hk
      rw [hFlip P k j hk,mul_zero]
    · simp
  have hO : (∑ k : Label B, activeHeisenbergBlock g O 0 1 i k *
      activeHeisenbergBlock g P 1 1 k j) =
        activeHeisenbergBlock g O 0 1 i i * activeHeisenbergBlock g P 1 1 i j := by
    apply Finset.sum_eq_single i
    · intro k _ hk
      rw [hFlip O i k hk.symm,zero_mul]
    · simp
  rwa [hP,hO] at h

/-- A nonzero off-label response along a diagonal missing direction with
two nonzero diagonal entries determines the functional directions of
both same-label flip responses. -/
theorem activeHeisenberg_flip_proportional_of_diagonal_residual
    (g : SiteGate B) (hg : g * gᴴ = 1)
    (hFlip : ∀ (O : QMat) (i j : Label B), i ≠ j → activeHeisenbergBlock g O 0 1 i j = 0)
    (i j : Label B) (hij : i ≠ j) (n₀ n₁ : ℂ) (hn₀ : n₀ ≠ 0) (hn₁ : n₁ ≠ 0)
    (f : QMat → ℂ) (O₀ : QMat) (hf : f O₀ ≠ 0)
    (h₀ : ∀ O, activeHeisenbergBlock g O 0 0 i j = n₀ * f O)
    (h₁ : ∀ O, activeHeisenbergBlock g O 1 1 i j = n₁ * f O) :
    ∃ α β : ℂ, ∀ O,
      activeHeisenbergBlock g O 0 1 i i = α * f O ∧
      activeHeisenbergBlock g O 0 1 j j = β * f O := by
  refine ⟨-(n₀ * activeHeisenbergBlock g O₀ 0 1 j j) / (n₁ * f O₀),
    -(n₁ * activeHeisenbergBlock g O₀ 0 1 i i) / (n₀ * f O₀),fun O => ⟨?_,?_⟩⟩
  · have h := activeHeisenberg_flip_product_relation g hg hFlip i j hij O O₀
    rw [h₀,h₁] at h
    field_simp [hn₁,hf]
    linear_combination h
  · have h := activeHeisenberg_flip_product_relation g hg hFlip i j hij O₀ O
    rw [h₀,h₁] at h
    field_simp [hn₀,hf]
    linear_combination h

private theorem activePullback_entry_mul (g : SiteGate B) (hg : g * gᴴ = 1)
    (O P : QMat) (a b : Qubit) (i j : Label B) :
    activeHeisenbergBlock g (O * P) a b i j =
      ∑ t : Qubit, ∑ k : Label B,
        activeHeisenbergBlock g O a t i k * activeHeisenbergBlock g P t b k j := by
  change (gᴴ * ((O * P) ⊗ₖ (1 : CMatrix (Label B) (Label B))) * g) (a,i) (b,j) = _
  rw [activePullback_mul g hg, Matrix.mul_apply, Fintype.sum_prod_type]
  rfl

private theorem activePullback_entry_sub (g : SiteGate B) (O P : QMat)
    (a b : Qubit) (i j : Label B) :
    activeHeisenbergBlock g (O - P) a b i j =
      activeHeisenbergBlock g O a b i j - activeHeisenbergBlock g P a b i j := by
  let J := (1 : CMatrix (Label B) (Label B))
  have h : (O - P) ⊗ₖ J = O ⊗ₖ J - P ⊗ₖ J := by
    ext ⟨u,k⟩ ⟨v,l⟩
    simp only [Matrix.kroneckerMap_apply,Matrix.sub_apply,sub_mul]
  change (gᴴ * ((O - P) ⊗ₖ J) * g) (a,i) (b,j) = _
  rw [h,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_apply]
  rfl

private theorem activePullback_entry_adj (g : SiteGate B) (O : QMat)
    (a b : Qubit) (i j : Label B) :
    activeHeisenbergBlock g Oᴴ a b i j = star (activeHeisenbergBlock g O b a j i) := by
  simp only [activeHeisenbergBlock,← Matrix.conjTranspose_apply,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    Matrix.mul_assoc]

private theorem activePullback_entry_one (g : SiteGate B) (hg : gᴴ * g = 1)
    (a : Qubit) (i : Label B) :
    activeHeisenbergBlock g 1 a a i i = 1 := by
  simp only [activeHeisenbergBlock,Matrix.one_kronecker_one,Matrix.mul_one,hg,Matrix.one_apply_eq]

/-- At a label with an unbalanced real diagonal residual, every
off-label observable response vanishes. The proof compares the two
active diagonals on a qubit commutator and on its square. -/
theorem activeHeisenberg_offlabel_zero_of_unbalanced_residual
    (g : SiteGate B) (hg : gᴴ * g = 1) (c : ℝ) (hc : c ^ 2 ≠ 1)
    (hFlip : ∀ (O : QMat) (i j : Label B), i ≠ j → activeHeisenbergBlock g O 0 1 i j = 0)
    (i : Label B)
    (hDiag : ∀ (O : QMat) (j : Label B), i ≠ j →
      activeHeisenbergBlock g O 1 1 i j = (c : ℂ) * activeHeisenbergBlock g O 0 0 i j) :
    ∀ (O : QMat) (u v : Qubit) (j : Label B), i ≠ j →
      activeHeisenbergBlock g O u v i j = 0 := by
  have hg' : g * gᴴ = 1 := mul_eq_one_comm.mp hg
  have hFlip' (O : QMat) (x y : Label B) (hxy : x ≠ y) :
      activeHeisenbergBlock g O 1 0 x y = 0 := by
    have he := activePullback_entry_adj g Oᴴ 1 0 x y
    simpa only [Matrix.conjTranspose_conjTranspose,hFlip Oᴴ y x hxy.symm,star_zero] using he
  have hDiag' (O : QMat) (j : Label B) (hij : i ≠ j) :
      activeHeisenbergBlock g O 1 1 j i = (c : ℂ) * activeHeisenbergBlock g O 0 0 j i := by
    have he := hDiag Oᴴ j hij
    rw [activePullback_entry_adj,activePullback_entry_adj] at he
    have h := congrArg star he
    have hcReal : star (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
    simpa only [star_mul',star_star,hcReal] using h
  have hcC : (c : ℂ) ^ 2 ≠ 1 := by exact_mod_cast hc
  have h00 : ∀ (O : QMat) (j : Label B), i ≠ j →
      activeHeisenbergBlock g O 0 0 i j = 0 := by
    intro O j hij
    by_contra hO
    have hO' : activeHeisenbergBlock g Oᴴ 0 0 j i ≠ 0 := by
      rw [activePullback_entry_adj]
      exact star_ne_zero.mpr hO
    have hSame (P : QMat) : activeHeisenbergBlock g P 0 1 i i = 0 := by
      -- Use the same off-label observable in both terms of each
      -- relation, then vary the diagonal flip through the second factor.
      have eliminate (X Y : QMat) (x y : Label B) (hxy : x ≠ y)
          (hD : ∀ R : QMat, activeHeisenbergBlock g R 1 1 x y =
            (c : ℂ) * activeHeisenbergBlock g R 0 0 x y)
          (hX : activeHeisenbergBlock g X 0 0 x y ≠ 0) :
          activeHeisenbergBlock g Y 0 1 y y =
            -(c : ℂ) * activeHeisenbergBlock g Y 0 1 x x := by
        have hx := activeHeisenberg_flip_product_relation g hg' hFlip x y hxy X X
        rw [hD] at hx
        have hXeq : activeHeisenbergBlock g X 0 1 y y =
            -(c : ℂ) * activeHeisenbergBlock g X 0 1 x x := by
          apply (mul_left_cancel₀ hX)
          linear_combination hx
        have hXY := activeHeisenberg_flip_product_relation g hg' hFlip x y hxy X Y
        have hYX := activeHeisenberg_flip_product_relation g hg' hFlip x y hxy Y X
        rw [hD] at hXY hYX
        apply (mul_left_cancel₀ hX)
        rw [hXeq] at hYX
        linear_combination hXY + hYX
      have he := eliminate O P i j hij (fun R => hDiag R j hij) hO
      have he' := eliminate Oᴴ P j i hij.symm (fun R => hDiag' R j hij) hO'
      rw [he] at he'
      have h := mul_eq_zero.mp (show ((c : ℂ) ^ 2 - 1) *
          activeHeisenbergBlock g P 0 1 i i = 0 by linear_combination -he')
      exact h.resolve_left (sub_ne_zero.mpr hcC)
    have hSame' (P : QMat) : activeHeisenbergBlock g P 1 0 i i = 0 := by
      have he := activePullback_entry_adj g Pᴴ 1 0 i i
      simpa only [Matrix.conjTranspose_conjTranspose,hSame Pᴴ,star_zero] using he
    let A (O : QMat) := activeHeisenbergBlock g O 0 0 i i
    let C (O : QMat) := activeHeisenbergBlock g O 1 1 i i
    let S (O P : QMat) := ∑ k ∈ Finset.univ.erase i,
      activeHeisenbergBlock g O 0 0 i k * activeHeisenbergBlock g P 0 0 k i
    have hAprod (P Q : QMat) : A (P * Q) = A P * A Q + S P Q := by
      rw [show A (P * Q) = _ from activePullback_entry_mul g hg' P Q 0 0 i i,
        Fin.sum_univ_two]
      have hz : (∑ k : Label B, activeHeisenbergBlock g P 0 1 i k *
          activeHeisenbergBlock g Q 1 0 k i) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        by_cases hk : i = k
        · subst k
          rw [hSame,zero_mul]
        · rw [hFlip P i k hk,zero_mul]
      rw [hz,add_zero]
      simpa only [S,A,add_comm] using
        (Finset.sum_erase_add _ _ (Finset.mem_univ i) :
          S P Q + A P * A Q = ∑ k : Label B, activeHeisenbergBlock g P 0 0 i k *
            activeHeisenbergBlock g Q 0 0 k i).symm
    have hCprod (P Q : QMat) : C (P * Q) = C P * C Q + (c : ℂ) ^ 2 * S P Q := by
      rw [show C (P * Q) = _ from activePullback_entry_mul g hg' P Q 1 1 i i,
        Fin.sum_univ_two]
      have hz : (∑ k : Label B, activeHeisenbergBlock g P 1 0 i k *
          activeHeisenbergBlock g Q 0 1 k i) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        by_cases hk : i = k
        · subst k
          rw [hSame',zero_mul]
        · rw [hFlip' P i k hk,zero_mul]
      rw [hz,zero_add,← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      rw [add_comm]
      congr 1
      rw [show (c : ℂ) ^ 2 * S P Q = ∑ k ∈ Finset.univ.erase i,
          (c : ℂ) ^ 2 * (activeHeisenbergBlock g P 0 0 i k *
            activeHeisenbergBlock g Q 0 0 k i) from Finset.mul_sum _ _ _]
      apply Finset.sum_congr rfl
      intro k hk
      have hki := (Finset.mem_erase.mp hk).1
      rw [hDiag P k hki.symm,hDiag' Q k hki.symm]
      ring
    let E : QMat := Matrix.single 0 1 1
    let F : QMat := Matrix.single 1 0 1
    let Z := E * F - F * E
    have hZdiag : Z = Matrix.diagonal (fun t : Qubit => if t = 0 then (1 : ℂ) else -1) := by
      ext u v
      fin_cases u <;> fin_cases v <;> norm_num [Z,E,F,Matrix.mul_apply,Fin.sum_univ_two,
        Matrix.single_apply,Matrix.diagonal_apply]
    have hZadj : Zᴴ = Z := by
      rw [hZdiag,Matrix.diagonal_conjTranspose]
      ext u v
      fin_cases u <;> fin_cases v <;> norm_num [Matrix.diagonal_apply]
    have hZsq : Z * Z = 1 := by
      rw [hZdiag,Matrix.diagonal_mul_diagonal]
      ext u v
      fin_cases u <;> fin_cases v <;> norm_num [Matrix.diagonal_apply, Matrix.one_apply]
    have hZrel : C Z = (c : ℂ) ^ 2 * A Z := by
      change activeHeisenbergBlock g (E * F - F * E) 1 1 i i =
        (c : ℂ) ^ 2 * activeHeisenbergBlock g (E * F - F * E) 0 0 i i
      rw [activePullback_entry_sub,activePullback_entry_sub]
      change C (E * F) - C (F * E) = (c : ℂ) ^ 2 * (A (E * F) - A (F * E))
      rw [hCprod,hCprod,hAprod,hAprod]
      ring
    have hA1 : A 1 = 1 := activePullback_entry_one g hg 0 i
    have hC1 : C 1 = 1 := activePullback_entry_one g hg 1 i
    have hA2 := hAprod Z Z
    have hC2 := hCprod Z Z
    rw [hZsq,hA1] at hA2
    rw [hZsq,hC1,hZrel] at hC2
    have hAZ : star (A Z) = A Z := by
      change star (activeHeisenbergBlock g Z 0 0 i i) = _
      rw [← activePullback_entry_adj,hZadj]
    have hReal : (A Z).im = 0 := by
      have h := congrArg Complex.im hAZ
      change (star (A Z)).im = (A Z).im at h
      simp only [Complex.star_def,Complex.conj_im] at h
      linarith
    have hFactor : ((c : ℂ) ^ 2 - 1) *
        ((c : ℂ) ^ 2 * (A Z) ^ 2 + 1) = 0 := by
      linear_combination -hC2 + (c : ℂ) ^ 2 * hA2
    have he := congrArg Complex.re ((mul_eq_zero.mp hFactor).resolve_left (sub_ne_zero.mpr hcC))
    simp only [pow_two, Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,hReal,zero_mul,mul_zero,sub_zero,add_zero,Complex.one_re,Complex.zero_re] at he
    nlinarith [mul_nonneg (mul_self_nonneg c) (mul_self_nonneg (A Z).re)]
  intro O u v j hij
  fin_cases u <;> fin_cases v
  · exact h00 O j hij
  · exact hFlip O i j hij
  · exact hFlip' O i j hij
  · change activeHeisenbergBlock g O 1 1 i j = 0
    rw [hDiag O j hij,h00 O j hij,mul_zero]

open private activeUnitary_of_admitted_lift from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose
open private localLiftB_mem_swap from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12ActiveClose
open private inQuantumShadowKernel_swap_iff from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close

variable [Nonempty B]

/-- The same-order slice annihilators are unbalanced diagonal lines
in the stated active basis. A full slice also satisfies this test,
since its annihilator is zero. -/
def UnbalancedClockResidual (ctx : QuantumContext B) : Prop :=
  ∃ c : Qubit → ℝ, (∀ a, c a ^ 2 ≠ 1) ∧
    ∀ a (f : Module.Dual ℂ QMat), f ∈ (matterClockSliceSubspace ctx a a).dualAnnihilator →
      f (matUnit 1 0) = 0 ∧ f (matUnit 1 1) = (c a : ℂ) * f (matUnit 0 0)

/-- The paired cross-order condition and an unbalanced residual give
literal off-label zero entries throughout the local observable orbit. -/
theorem ctx_clock_siteB_diagonal_of_unbalanced_residual (ctx : QuantumContext B)
    (H : CMatrix (Label B) (Label B)) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (h01 : matterClockSliceSubspace ctx 0 1 = ⊤)
    (h10 : matterClockSliceSubspace ctx 1 0 = ⊤)
    (hr : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx))
    (x y : Label B) (hxy : x.1 ≠ y.1) (he : H x y ≠ 0)
    (hRes : UnbalancedClockResidual ctx)
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G) :
    ∀ (O : QMat) (u v : Qubit) (i j : Label B), i ≠ j → activeHeisenbergBlock g O u v i j = 0 := by
  obtain ⟨c,hc,hD⟩ := hRes
  have hCross := ctx_cross_entries_zero_of_paired_rank_seven ctx H hH hd hk h01 h10 hr g hg
  have hLine (O : QMat) (i j : Label B) (hij : i ≠ j) (hs : i.1 = j.1) :
      activeHeisenbergBlock g O 0 1 i j = 0 ∧
      activeHeisenbergBlock g O 1 1 i j = (c i.1 : ℂ) * activeHeisenbergBlock g O 0 0 i j := by
    have hm := ctx_clock_entries_annihilate_of_paired_rank_seven ctx H hH hd hk h01 h10
      hr x y hxy he g hg i j hij O
    rw [← hs] at hm
    simpa only [clockEntryFunctional_matUnit] using hD i.1 _ hm
  intro O u v i j hij
  apply activeHeisenberg_offlabel_zero_of_unbalanced_residual g
    (activeUnitary_of_admitted_lift ctx g (Or.inr hg)) (c i.1) (hc i.1) _ i _ O u v j hij
  · intro P k l hkl
    by_cases hs : k.1 = l.1
    · exact (hLine P k l hkl hs).1
    · exact hCross P 0 1 k l hs
  · intro P k hik
    by_cases hs : i.1 = k.1
    · exact (hLine P i k hik hs).2
    · rw [hCross P 0 0 i k hs,hCross P 1 1 i k hs,mul_zero]

/-- On both sites, the unbalanced criterion returns separability
through the scalar-commutant theorem. Full source rectangles are
only needed on the two cross-order pairs. -/
theorem quantum_strict_b2_unbalanced_residual_sep (ctx : QuantumContext B)
    (H : CMatrix (Label B) (Label B)) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (h01A : matterClockSliceSubspace ctx.swap 0 1 = ⊤)
    (h10A : matterClockSliceSubspace ctx.swap 1 0 = ⊤)
    (h01B : matterClockSliceSubspace ctx 0 1 = ⊤)
    (h10B : matterClockSliceSubspace ctx 1 0 = ⊤)
    (hrA : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx.swap))
    (hrB : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx))
    (hResA : UnbalancedClockResidual ctx.swap)
    (hResB : UnbalancedClockResidual ctx)
    (hSlicesA : ∀ a b, ClockSlicesScalarCommutant (matterClockSliceSubspace ctx.swap a b))
    (hSlicesB : ∀ a b, ClockSlicesScalarCommutant (matterClockSliceSubspace ctx a b))
    (x y : Label B) (hxy : x.1 ≠ y.1) (he : H x y ≠ 0)
    (word : List (LocalLetter B)) (hw : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) (ρ : Density (Label B)) :
    IsPSDProductSum (terminalMatter ctx ρ.matrix) := by
  have hn : H ≠ 0 := fun h => he (by rw [h]; rfl)
  rw [terminalMatter,← hT]
  apply ctx_clock_diagonal_onesite_sep_of_scalar_commutant ctx hSlicesB hSlicesA H hH hd hn
    hk _ _ word hw ρ
  · intro g hg
    exact ctx_clock_siteB_diagonal_of_unbalanced_residual ctx.swap H hH hd
      (fun X => (inQuantumShadowKernel_swap_iff ctx X).trans (hk X))
      h01A h10A hrA x y hxy he hResA g (localLiftB_mem_swap ctx g hg)
  · exact ctx_clock_siteB_diagonal_of_unbalanced_residual ctx H hH hd hk
      h01B h10B hrB x y hxy he hResB

end PullbackProducts

section OrderRouting

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- A partition of the terminal output labels by their input order
puts the first input-order projector in the population span, so the
terminal shadow is diagonal. This includes transport by a permutation
of the two physical orders. -/
theorem ctx_isDiagonalB1_of_terminal_order_routing (ctx : QuantumContext B)
    (f : Label B → Qubit)
    (hRoute : ∀ (p q : Whole (Label B)), f p.2 ≠ q.2.1 → ctx.T p q = 0) :
    IsDiagonalB1 ctx := by
  rcases quantum_shadow_dichotomy ctx with h | ⟨_,_,_,_,_,_,hInd⟩
  · exact h
  let S : Finset (Label B) := Finset.univ.filter (fun k => f k = 0)
  let P := orderProj (B := B) 0
  let E := compressedEffect ctx.ω.matrix ctx.T
  let L := (1 : Matter) ⊗ₖ diagProj S
  let Q := (1 : Matter) ⊗ₖ P
  have lift (m : Label B → ℂ) :
      (1 : Matter) ⊗ₖ Matrix.diagonal m =
        Matrix.diagonal (fun p : Whole (Label B) => m p.2) := by
    rw [← Matrix.diagonal_one,Matrix.diagonal_kronecker_diagonal]
    congr 1
    funext p
    exact one_mul _
  have hL : L = Matrix.diagonal (fun p : Whole (Label B) => if f p.2 = 0 then 1 else 0) := by
    simpa only [L,diagProj,S,Finset.mem_filter,Finset.mem_univ,true_and] using
      (lift (fun k => if k ∈ S then 1 else 0))
  have hQ : Q = Matrix.diagonal (fun p : Whole (Label B) => if p.2.1 = 0 then 1 else 0) :=
    lift _
  have hIntertwine : L * ctx.T = ctx.T * Q := by
    rw [hL,hQ]
    ext p q
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases he : f p.2 = q.2.1
    · rw [he]
      exact mul_comm _ _
    · rw [hRoute p q he,mul_zero,zero_mul]
  have hPull : ctx.Tᴴ * L * ctx.T = Q := by
    rw [Matrix.mul_assoc,hIntertwine,← Matrix.mul_assoc,
      (ctx.hG_unit _ ctx.hT_mem).1,Matrix.one_mul]
  have hSum : ∑ k ∈ S, E k = P :=
    sum_compressedEffect_subset_eq_proj ctx.ω.matrix ctx.ω.trace_one ctx.T S P hPull
  let c : Option (Label B) → ℝ := Option.elim' (-1) (fun k => if k ∈ S then 1 else 0)
  have hDep : ∑ i, c i • Option.elim' P E i = 0 := by
    rw [Fintype.sum_option]
    change (-1 : ℝ) • P + ∑ k : Label B, (if k ∈ S then (1 : ℝ) else 0) • E k = 0
    simp only [neg_smul,one_smul,ite_smul,zero_smul,← Finset.sum_filter]
    rw [show Finset.univ.filter (fun k => k ∈ S) = S by simp,hSum,neg_add_cancel]
  have h := (Fintype.linearIndependent_iff.mp hInd) c hDep none
  change (-1 : ℝ) = 0 at h
  exact (neg_ne_zero.mpr one_ne_zero h).elim

end OrderRouting

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedFinish
