import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3CloseAll
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchFinish

/-! Mixed-word admission equations for the rank-three split-or-local alphabet. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Finish3B3

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3Full
open HeadlineShadowGQuantumB2R3Uncond HeadlineShadowGQuantumB2R3CloseAll
open HeadlineShadowGQuantumB2R3Le2FinishAll
open HeadlineShadowGQuantumB2R3EqMatchCloseAll HeadlineShadowGQuantumB2R3EqMatchFinish
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private clock_block_mul clock_block_adj clockSplit_packet_block
  clockSplit_packet_block_zero clockSplit_selector from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3CloseAll
open private split_or_local_disjoint phase_nonzero from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Uncond
open private phase_component_not_matching SplitPacket.partner SplitPacket.different
  SplitPacket.color SplitPacket.target SplitPacket.distinct SplitPacket.leftPhase
  SplitPacket.rightPhase SplitPacket.leftUnit SplitPacket.rightUnit SplitPacket.opposite
  SplitPacket.leftColumn SplitPacket.rightColumn split_packet from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3FinishAll
open private diagonalA from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close
open private trace_mul_partialTraceRight from SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open private component_incident from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Master
open private liftA_mem_swap_iff from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2

private abbrev Bus (B : Type) := Qubit × B
private abbrev Gate (B : Type) := CMatrix (Whole (Bus B)) (Whole (Bus B))
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)

variable {B : Type} [Fintype B] [DecidableEq B]

private def orderSign (f : Bus B → Qubit) : (Bus B → ℂ) :=
  fun i => if f i = 0 then 1 else -1

omit [Fintype B] [DecidableEq B] in
private theorem orderSign_injective {a b : Qubit}
    (h : (if a = 0 then (1 : ℂ) else -1) = if b = 0 then 1 else -1) : a = b := by
  fin_cases a <;> fin_cases b <;> norm_num at h <;> rfl

/-- A unitary sends the physical input reflection to a scalar sign on each
output label block exactly when its adjoint has order-deterministic columns. -/
theorem clock_order_adjoint_iff_block_scalar (T : Gate B)
    (hLeft : Tᴴ * T = 1) (hRight : T * Tᴴ = 1) :
    ClockOrderDeterministic Tᴴ ↔
      ∃ f : Bus B → Qubit, T * outputOrderSign Prod.fst * Tᴴ =
        Matrix.diagonal (fun i : Whole (Bus B) => if f i.2 = 0 then 1 else -1) := by
  let Z : Gate B := outputOrderSign Prod.fst
  let F (f : Bus B → Qubit) : Gate B :=
    Matrix.diagonal fun i : Whole (Bus B) => orderSign f i.2
  change ClockOrderDeterministic Tᴴ ↔ ∃ f, T * Z * Tᴴ = F f
  constructor
  · intro h
    choose f hf using h
    refine ⟨f, ?_⟩
    have hIntertwine : Z * Tᴴ = Tᴴ * F f := by
      ext ⟨p,k⟩ ⟨q,i⟩
      rw [show Z = Matrix.diagonal (fun j : Whole (Bus B) => orderSign Prod.fst j.2) from rfl,
        show F f = Matrix.diagonal (fun j : Whole (Bus B) => orderSign f j.2) from rfl,
        Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hpq : Tᴴ (p,k) (q,i) = 0
      · rw [hpq, mul_zero, zero_mul]
      · have hk : columnBlock Tᴴ k i ≠ 0 := fun hz => hpq (congrFun (congrFun hz p) q)
        simp [orderSign, hf i k hk, mul_comm]
    rw [Matrix.mul_assoc, hIntertwine, ← Matrix.mul_assoc, hRight, Matrix.one_mul]
  · rintro ⟨f,hF⟩ i
    refine ⟨f i, fun k hk => ?_⟩
    have hIntertwine : Z * Tᴴ = Tᴴ * F f := by
      rw [← hF, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hLeft, Matrix.one_mul]
    by_contra hn
    apply hk
    ext p q
    have h := congrFun (congrFun hIntertwine (p,k)) (q,i)
    change (Matrix.diagonal (fun j : Whole (Bus B) => orderSign Prod.fst j.2) * Tᴴ) (p,k) (q,i) =
      (Tᴴ * Matrix.diagonal (fun j : Whole (Bus B) => orderSign f j.2)) (p,k) (q,i) at h
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (Tᴴ (p,k) (q,i)),
      ← sub_eq_zero, ← sub_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr fun he => hn (orderSign_injective he))

/-- The compressed observable paired with a mediator input on the left. -/
def compressedObservable (ω : CMatrix Path Path) (V : Gate B) : CMatrix (Bus B) (Bus B) :=
  fun i j => (ω * columnBlock V i j).trace

/-- Compression of a native seed pulled back by a whole gate. -/
def wordObservable (ω : CMatrix Path Path) (W O : Gate B) : CMatrix (Bus B) (Bus B) :=
  compressedObservable ω (Wᴴ * O * W)

omit [DecidableEq B] in
private theorem compressedObservable_trace (ω : CMatrix Path Path) (V : Gate B)
    (X : CMatrix (Bus B) (Bus B)) :
    (compressedObservable ω V * X).trace = (V * (ω ⊗ₖ X)).trace := by
  change (∑ i, ∑ j, (ω * columnBlock V i j).trace * X j i) =
    ∑ a : Whole (Bus B), (V * (ω ⊗ₖ X)) a a
  conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = (columnBlock (V * (ω ⊗ₖ X)) i i).trace
  rw [clock_block_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hBlock : columnBlock (ω ⊗ₖ X) j i = X j i • ω := by
    ext p q
    exact mul_comm _ _
  rw [hBlock, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm, mul_comm]

omit [DecidableEq B] in
private theorem wordObservable_trace (ω : CMatrix Path Path) (W O : Gate B)
    (X : CMatrix (Bus B) (Bus B)) :
    (wordObservable ω W O * X).trace = (O * (W * (ω ⊗ₖ X) * Wᴴ)).trace := by
  rw [wordObservable, compressedObservable_trace]
  rw [Matrix.mul_assoc Wᴴ O W, Matrix.mul_assoc Wᴴ (O * W), Matrix.trace_mul_comm Wᴴ]
  simp only [Matrix.mul_assoc]

omit [DecidableEq B] in
/-- Bilinear block pullback, with interference between all intermediate labels. -/
theorem wordObservable_mul (ω : CMatrix Path Path) (S L O : Gate B) (i j : Bus B) :
    wordObservable ω (S * L) O i j =
      ∑ m, ∑ n, (ω * ((columnBlock L m i)ᴴ *
        (columnBlock (Sᴴ * O * S) m n * columnBlock L n j))).trace := by
  have h : (S * L)ᴴ * O * (S * L) = Lᴴ * ((Sᴴ * O * S) * L) := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  change (ω * columnBlock ((S * L)ᴴ * O * (S * L)) i j).trace = _
  rw [h, clock_block_mul, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [clock_block_adj, clock_block_mul, Matrix.mul_sum, Matrix.mul_sum, Matrix.trace_sum]

omit [DecidableEq B] in
/-- Left insertion changes the native seed by conjugation. -/
theorem wordObservable_left_insert (ω : CMatrix Path Path) (S L O : Gate B) :
    wordObservable ω (L * S) O = wordObservable ω S (Lᴴ * O * L) := by
  simp only [wordObservable, Matrix.conjTranspose_mul, Matrix.mul_assoc]

omit [DecidableEq B] in
/-- An inserted label-diagonal gate acts on the two ends of every block.
This includes the shared clock. -/
theorem word_pullback_diagonal_insert (S D O : Gate B)
    (hD : ∀ i j, i ≠ j → columnBlock D i j = 0) (i j : Bus B) :
    columnBlock ((S * D)ᴴ * O * (S * D)) i j =
      (columnBlock D i i)ᴴ * columnBlock (Sᴴ * O * S) i j * columnBlock D j j := by
  have h : (S * D)ᴴ * O * (S * D) = Dᴴ * ((Sᴴ * O * S) * D) := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [h, clock_block_mul, Finset.sum_eq_single i]
  · rw [clock_block_adj, clock_block_mul, Finset.sum_eq_single j]
    · exact (Matrix.mul_assoc _ _ _).symm
    · intro n _ hn
      rw [hD n j hn, Matrix.mul_zero]
    · simp
  · intro m _ hm
    rw [clock_block_adj, hD m i hm, Matrix.conjTranspose_zero, Matrix.zero_mul]
  · simp

/-- Native population seeds use the kernel's original compressed effects. -/
theorem wordObservable_population (ω : CMatrix Path Path) (W : Gate B) (k : Bus B) :
    wordObservable ω W ((1 : CMatrix Path Path) ⊗ₖ Matrix.single k k (1 : ℂ)) =
      compressedEffect ω W k := rfl

/-- The strict-kernel pivot defect is the trace against an explicit probe. -/
theorem trace_strict_probe (A H : CMatrix (Bus B) (Bus B)) (r s i j : Bus B) :
    (A * (H r s • matUnit j i - H i j • matUnit s r)).trace =
      H r s * A i j - H i j * A r s := by
  simp [Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_smul, trace_mul_matUnit]

/-- Vanishing at one nonzero pivot characterizes the full complex strict
kernel. The probe and pivot use the same phase matrix. -/
theorem strict_defects_iff_ann (A H : CMatrix (Bus B) (Bus B)) (r s : Bus B)
    (hrs : r ≠ s) (hPivot : H r s ≠ 0) :
    (∀ i j, i ≠ j → H r s * A i j - H i j * A r s = 0) ↔
      ∀ X : CMatrix (Bus B) (Bus B), (∀ k, X k k = 0) → (H * X).trace = 0 →
        (A * X).trace = 0 := by
  constructor
  · intro h X hDiag hTrace
    let z := A r s / H r s
    have hA : A = Matrix.diagonal (fun i => A i i - z * H i i) + z • H := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [Matrix.smul_apply]
      · simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, zero_add,
          Matrix.smul_apply, smul_eq_mul, z]
        rw [div_mul_eq_mul_div]
        apply (eq_div_iff hPivot).mpr
        linear_combination h i j hij
    rw [hA, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, hTrace, smul_zero,
      add_zero]
    simp [Matrix.trace, Matrix.diagonal_mul, hDiag]
  · intro h i j hij
    let X : CMatrix (Bus B) (Bus B) := H r s • matUnit j i - H i j • matUnit s r
    have hDiag (k : Bus B) : X k k = 0 := by
      have h₁ : ¬(k = j ∧ k = i) := fun he => hij (he.2.symm.trans he.1)
      have h₂ : ¬(k = s ∧ k = r) := fun he => hrs (he.2.symm.trans he.1)
      simp [X, matUnit, h₁, h₂]
    have hTrace : (H * X).trace = 0 := by rw [trace_strict_probe]; ring
    simpa only [X, trace_strict_probe] using h X hDiag hTrace

private theorem weighted_populations (f : Bus B → ℂ) :
    (1 : CMatrix Path Path) ⊗ₖ Matrix.diagonal f =
      ∑ k, f k • ((1 : CMatrix Path Path) ⊗ₖ Matrix.single k k (1 : ℂ)) := by
  ext ⟨p,i⟩ ⟨q,j⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.diagonal_apply, Matrix.single_apply]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl, Finset.sum_eq_single i]
    · simp [mul_comm]
    · intro k _ hk
      simp [hk]
    · simp
  · rw [if_neg h, mul_zero]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    have hn : ¬ (k = i ∧ k = j) := fun he => h (he.1.symm.trans he.2)
    rw [if_neg hn, mul_zero, mul_zero]

omit [Fintype B] in
private theorem order_reflection_eq (f : Bus B → Qubit) :
    outputOrderSign f = (1 : CMatrix Path Path) ⊗ₖ Matrix.diagonal (orderSign f) := by
  ext ⟨p,i⟩ ⟨q,j⟩
  by_cases h : i = j <;> by_cases hp : p = q <;>
    simp [outputOrderSign, orderSign, Matrix.kroneckerMap_apply, h, hp]

omit [Fintype B] in
/-- The physical sign is the difference of the two original order projectors. -/
theorem physical_order_reflection :
    outputOrderSign (Prod.fst : Bus B → Qubit) =
      (1 : CMatrix Path Path) ⊗ₖ (orderProj (B := B) 0 - orderProj 1) := by
  rw [order_reflection_eq]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst j
    rcases i with ⟨c,b⟩
    fin_cases c <;> norm_num [orderSign, orderProj]
  · simp [orderProj, Matrix.diagonal_apply_ne _ hij]

variable [Nonempty B]

/-- Any linear combination of native matter and population probes annihilates
the strict kernel after pullback by any admitted signed word. -/
theorem wordObservable_ann (ctx : QuantumContext B) (W : Gate B) (hW : W ∈ ctx.G)
    (A : CMatrix Path Path) (f : Bus B → ℂ) (X : CMatrix (Bus B) (Bus B))
    (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    (wordObservable ctx.ω.matrix W
      (A ⊗ₖ (1 : CMatrix (Bus B) (Bus B)) + (1 : CMatrix Path Path) ⊗ₖ Matrix.diagonal f) * X).trace = 0 := by
  have hRead := ctx.hAnn W hW X hX
  rw [wordObservable_trace, Matrix.add_mul, Matrix.trace_add, ← trace_mul_partialTraceRight,
    hRead.1, Matrix.mul_zero, Matrix.trace_zero, zero_add, weighted_populations]
  simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
    ← compressedEffect_trace_duality, hRead.2, smul_zero, Finset.sum_const_zero]

/-- Native seed admission on a mixed word, in the diagonal-plus-phase space. -/
theorem mixed_word_observable_in_strict (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (S L : Gate B) (hS : S ∈ ctx.G) (hL : L ∈ ctx.G)
    (A : CMatrix Path Path) (f : Bus B → ℂ) :
    InStrictB2L H (wordObservable ctx.ω.matrix (S * L)
      (A ⊗ₖ (1 : CMatrix (Bus B) (Bus B)) + (1 : CMatrix Path Path) ⊗ₖ Matrix.diagonal f)) := by
  apply mem_L_complex_of_ann_kern H hDiag hNe
  intro X hXd hXt
  exact wordObservable_ann ctx _ (ctx.hG_mul _ hS _ hL) A f X ((hKern X).mpr ⟨hXd,hXt⟩)

/-- A signed mixed word gives zero pivot defects for every native probe. -/
theorem mixed_word_strict_defect (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (S L : Gate B) (hS : S ∈ ctx.G) (hL : L ∈ ctx.G)
    (A : CMatrix Path Path) (f : Bus B → ℂ)
    (r s : Bus B) (hPivot : H r s ≠ 0) (i j : Bus B) (hij : i ≠ j) :
    let C := wordObservable ctx.ω.matrix (S * L)
      (A ⊗ₖ (1 : CMatrix (Bus B) (Bus B)) + (1 : CMatrix Path Path) ⊗ₖ Matrix.diagonal f)
    H r s * C i j - H i j * C r s = 0 := by
  intro C
  have hrs : r ≠ s := fun he => hPivot (he ▸ hDiag r)
  exact (strict_defects_iff_ann C H r s hrs hPivot).mpr
    (fun X hXd hXt => wordObservable_ann ctx _ (ctx.hG_mul _ hS _ hL) A f X
      ((hKern X).mpr ⟨hXd,hXt⟩)) i j hij

omit [DecidableEq B] [Nonempty B] in
private theorem compressedObservable_diagonal_pullback (ω : CMatrix Path Path) (L V : Gate B)
    (hV : ∀ m n, m ≠ n → columnBlock V m n = 0) (i j : Bus B) :
    compressedObservable ω (Lᴴ * V * L) i j =
      ∑ k, (ω * ((columnBlock L k i)ᴴ *
        (columnBlock V k k * columnBlock L k j))).trace := by
  have hProd (k : Bus B) : columnBlock (V * L) k j = columnBlock V k k * columnBlock L k j := by
    rw [clock_block_mul, Finset.sum_eq_single k]
    · intro n _ hn
      rw [hV k n hn.symm, Matrix.zero_mul]
    · simp
  rw [compressedObservable, Matrix.mul_assoc, clock_block_mul, Matrix.mul_sum, Matrix.trace_sum]
  simp only [clock_block_adj, hProd]

omit [Nonempty B] in
private theorem sparse_pullback_offdiag_zero
    (ω : CMatrix Path Path) (L V : Gate B)
    (hV : ∀ m n, m ≠ n → columnBlock V m n = 0)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hL : ∀ i : Bus B, ∃ v : Bus B, ∀ j, j ≠ i → j ≠ v → ∀ k,
      columnBlock L k j = 0 ∨ columnBlock L k i = 0)
    (hStrict : InStrictB2L H (compressedObservable ω (Lᴴ * V * L)))
    (i j : Bus B) (hij : i ≠ j) : compressedObservable ω (Lᴴ * V * L) i j = 0 := by
  obtain ⟨d,z,hZ⟩ := hStrict
  have hOff (u v : Bus B) (huv : u ≠ v) :
      compressedObservable ω (Lᴴ * V * L) u v = z * H u v := by
    rw [hZ]
    simp [Matrix.diagonal_apply_ne _ huv, Matrix.smul_apply]
  have hz : z = 0 := by
    by_contra hne
    apply phase_component_not_matching H hH hDiag c₀ hCard
    intro v _
    obtain ⟨w,hw⟩ := hL v
    refine ⟨w, fun u huv huw => ?_⟩
    have hZero : compressedObservable ω (Lᴴ * V * L) u v = 0 := by
      rw [compressedObservable_diagonal_pullback ω L V hV]
      refine Finset.sum_eq_zero fun k _ => ?_
      rcases hw u huv huw k with h | h <;> simp [h]
    exact (mul_eq_zero.mp ((hOff u v huv).symm.trans hZero)).resolve_left hne
  rw [hOff i j hij, hz, zero_mul]

omit [Nonempty B] in
/-- Label-diagonal observables pulled back by a split-or-local Alice gate
have zero off-diagonal compression whenever admission forces phase proportionality. -/
theorem siteA_label_diagonal_pullback_offdiag_zero
    (ω : CMatrix Path Path) (V : Gate B) (hV : ∀ m n, m ≠ n → columnBlock V m n = 0)
    (g : SiteGate B) (hgr : g * gᴴ = 1) (S : Set (Bus B)) (hS : IsR3SplitOrLocal g S)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hStrict : InStrictB2L H (compressedObservable ω ((localLiftA g)ᴴ * V * localLiftA g)))
    (i j : Bus B) (hij : i ≠ j) :
    compressedObservable ω ((localLiftA g)ᴴ * V * localLiftA g) i j = 0 := by
  refine sparse_pullback_offdiag_zero ω _ V hV H hH hDiag c₀ hCard ?_ hStrict i j hij
  intro v
  obtain ⟨u,hu⟩ := split_or_local_disjoint g hgr S hS v
  refine ⟨u, fun w hwv hwu k => ?_⟩
  have hLift (l : Bus B) (hz : ∀ a b, g (a,k) (b,l) = 0) :
      columnBlock (localLiftA g) k l = 0 := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp [columnBlock, hz]
  exact (hu w hwv hwu k).symm.imp (hLift w) (hLift v)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem compressedObservable_swap (ω : CMatrix Path Path) (V : Gate B) :
    compressedObservable (swapPathMatrix ω) (swapWholeMatrix V) = compressedObservable ω V := by
  ext i j
  let e := Equiv.prodComm Qubit Qubit
  let A := columnBlock V i j
  change ((ω.submatrix e e) * (A.submatrix e e)).trace = (ω * A).trace
  rw [Matrix.submatrix_mul_equiv]
  exact Equiv.sum_comp e (fun p => (ω * A) p p)

omit [Nonempty B] in
/-- The label-diagonal sparsity law for Bob, by exchange of the matter sites. -/
theorem siteB_label_diagonal_pullback_offdiag_zero
    (ω : CMatrix Path Path) (V : Gate B) (hV : ∀ m n, m ≠ n → columnBlock V m n = 0)
    (g : SiteGate B) (hgr : g * gᴴ = 1) (S : Set (Bus B)) (hS : IsR3SplitOrLocal g S)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hStrict : InStrictB2L H (compressedObservable ω ((localLiftB g)ᴴ * V * localLiftB g)))
    (i j : Bus B) (hij : i ≠ j) :
    compressedObservable ω ((localLiftB g)ᴴ * V * localLiftB g) i j = 0 := by
  have hSwap : swapWholeMatrix ((localLiftB g)ᴴ * V * localLiftB g) =
      (localLiftA g)ᴴ * swapWholeMatrix V * localLiftA g := by
    simp only [swapWholeMatrix_mul, swapWholeMatrix_conjTranspose, localLiftB_swap]
  have hCompress := compressedObservable_swap ω ((localLiftB g)ᴴ * V * localLiftB g)
  rw [hSwap] at hCompress
  have hV' (m n : Bus B) (hmn : m ≠ n) : columnBlock (swapWholeMatrix V) m n = 0 := by
    change swapPathMatrix (columnBlock V m n) = 0
    rw [hV m n hmn]
    rfl
  rw [← hCompress]
  exact siteA_label_diagonal_pullback_offdiag_zero _ _ hV' g hgr S hS H hH hDiag c₀ hCard
    (hCompress ▸ hStrict) i j hij

/-- The spectator matrix obtained by fixing Alice's row and column colors. -/
def activeSliceA (V : CMatrix Path Path) (c d : Qubit) : CMatrix Qubit Qubit :=
  fun b e => V (c,b) (d,e)

private theorem trace_activeSliceA (V : CMatrix Path Path) (R : CMatrix Qubit Qubit)
    (c d : Qubit) :
    (((Matrix.single d c (1 : ℂ)) ⊗ₖ R) * V).trace = (R * activeSliceA V c d).trace := by
  fin_cases c <;> fin_cases d <;>
    simp [Matrix.trace, Matrix.mul_apply, Matrix.kroneckerMap_apply, activeSliceA,
      Fintype.sum_prod_type, Fin.sum_univ_two]

omit [Nonempty B] in
private theorem siteA_split_partner_formula
    (ω : CMatrix Path Path) (V : Gate B) (hV : ∀ m n, m ≠ n → columnBlock V m n = 0)
    (hEq : activeSliceA ω 0 0 = activeSliceA ω 1 1)
    (g : SiteGate B) (u v : Bus B) (c : Qubit) (target : Qubit → Bus B)
    (hTarget : Function.Injective target) (φ ψ : Qubit → ℂ)
    (hLeft : ∀ a k t, g (a,k) (t,u) = if a = c ∧ k = target t then φ t else 0)
    (hRight : ∀ a k t, g (a,k) (t,v) = if a = 1-c ∧ k = target t then ψ t else 0)
    (hPhase : star (ψ 1) * φ 1 = -(star (ψ 0) * φ 0)) :
    compressedObservable ω ((localLiftA g)ᴴ * V * localLiftA g) u v =
      (star (φ 0) * ψ 0) * (activeSliceA ω 0 0 *
        (activeSliceA (columnBlock V (target 0) (target 0)) c (1-c) -
          activeSliceA (columnBlock V (target 1) (target 1)) c (1-c))).trace := by
  have hSlice (t : Qubit) : diagonalA ω t = activeSliceA ω 0 0 := by
    fin_cases t
    · rfl
    · exact hEq.symm
  let E (a t : Qubit) := Matrix.single a t (1 : ℂ) ⊗ₖ (1 : CMatrix Qubit Qubit)
  have hLeg (t : Qubit) :
      (ω * ((columnBlock (localLiftA g) (target t) u)ᴴ *
        (columnBlock V (target t) (target t) * columnBlock (localLiftA g) (target t) v))).trace =
      (star (φ t) * ψ t) * (activeSliceA ω 0 0 *
        activeSliceA (columnBlock V (target t) (target t)) c (1-c)).trace := by
    have hOther : target (1-t) ≠ target t :=
      hTarget.ne ((by decide : ∀ d : Qubit, 1-d ≠ d) t)
    rw [clockSplit_packet_block g u _ c t target φ hLeft rfl hOther,
      clockSplit_packet_block g v _ (1-c) t target ψ hRight rfl hOther]
    simp only [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul]
    change ψ t * (star (φ t) * (ω * ((E c t)ᴴ *
      (columnBlock V (target t) (target t) * E (1-c) t))).trace) = _
    rw [← Matrix.mul_assoc (E c t)ᴴ, Matrix.trace_mul_cycle' ω _ (E (1-c) t),
      ← Matrix.mul_assoc (E (1-c) t) ω, ← Matrix.mul_assoc _ (E c t)ᴴ]
    rw [show E (1-c) t * ω * (E c t)ᴴ =
      (Matrix.single (1-c) c (1 : ℂ)) ⊗ₖ diagonalA ω t from clockSplit_selector ω _ _ _,
      hSlice, trace_activeSliceA]
    ring
  have hOpp : star (φ 1) * ψ 1 = -(star (φ 0) * ψ 0) := by
    have h := congrArg (star : ℂ → ℂ) hPhase
    simpa only [star_mul', star_star, star_neg, mul_comm (ψ 1), mul_comm (ψ 0)] using h
  rw [compressedObservable_diagonal_pullback ω _ V hV]
  rw [← Finset.sum_subset (Finset.subset_univ ({target 0,target 1} : Finset (Bus B)))
    (fun k _ hk => by
      have ho (t : Qubit) : k ≠ target t := by fin_cases t <;> exact fun he => hk (by simp [he])
      simp [clockSplit_packet_block_zero g u k c target φ hLeft ho]),
    Finset.sum_pair (hTarget.ne zero_ne_one), hLeg, hLeg, hOpp, Matrix.mul_sub, Matrix.trace_sub]
  ring

omit [Nonempty B] in
/-- Every split partner's two spectator contractions agree for a label-diagonal
observable whose compression annihilates the strict kernel. -/
theorem siteA_label_diagonal_split_partner_trace
    (ω : CMatrix Path Path) (V : Gate B) (hV : ∀ m n, m ≠ n → columnBlock V m n = 0)
    (hEq : activeSliceA ω 0 0 = activeSliceA ω 1 1)
    (g : SiteGate B) (hgr : g * gᴴ = 1) (S : Set (Bus B)) (hS : IsR3SplitOrLocal g S)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hStrict : InStrictB2L H (compressedObservable ω ((localLiftA g)ᴴ * V * localLiftA g)))
    (u v : Bus B) (huv : u ≠ v) (c : Qubit) (target : Qubit → Bus B)
    (hTarget : Function.Injective target) (φ ψ : Qubit → ℂ)
    (hLeft : ∀ a k t, g (a,k) (t,u) = if a = c ∧ k = target t then φ t else 0)
    (hRight : ∀ a k t, g (a,k) (t,v) = if a = 1-c ∧ k = target t then ψ t else 0)
    (hPhase : star (ψ 1) * φ 1 = -(star (ψ 0) * φ 0))
    (hφ : φ 0 * star (φ 0) = 1) (hψ : ψ 0 * star (ψ 0) = 1) :
    (activeSliceA ω 0 0 * (activeSliceA (columnBlock V (target 0) (target 0)) c (1-c) -
      activeSliceA (columnBlock V (target 1) (target 1)) c (1-c))).trace = 0 := by
  have hz := siteA_label_diagonal_pullback_offdiag_zero ω V hV g hgr S hS H hH hDiag c₀ hCard hStrict u v huv
  rw [siteA_split_partner_formula ω V hV hEq g u v c target hTarget φ ψ hLeft hRight hPhase] at hz
  exact (mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (star_ne_zero.mpr (phase_nonzero hφ)) (phase_nonzero hψ))

/-- The spectator matrix obtained by fixing Bob's row and column colors. -/
def activeSliceB (V : CMatrix Path Path) (c d : Qubit) : CMatrix Qubit Qubit :=
  activeSliceA (swapPathMatrix V) c d

omit [Nonempty B] in
/-- Every split partner's two spectator contractions agree at Bob's site. -/
theorem siteB_label_diagonal_split_partner_trace
    (ω : CMatrix Path Path) (V : Gate B) (hV : ∀ m n, m ≠ n → columnBlock V m n = 0)
    (hEq : activeSliceB ω 0 0 = activeSliceB ω 1 1)
    (g : SiteGate B) (hgr : g * gᴴ = 1) (S : Set (Bus B)) (hS : IsR3SplitOrLocal g S)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hStrict : InStrictB2L H (compressedObservable ω ((localLiftB g)ᴴ * V * localLiftB g)))
    (u v : Bus B) (huv : u ≠ v) (c : Qubit) (target : Qubit → Bus B)
    (hTarget : Function.Injective target) (φ ψ : Qubit → ℂ)
    (hLeft : ∀ a k t, g (a,k) (t,u) = if a = c ∧ k = target t then φ t else 0)
    (hRight : ∀ a k t, g (a,k) (t,v) = if a = 1-c ∧ k = target t then ψ t else 0)
    (hPhase : star (ψ 1) * φ 1 = -(star (ψ 0) * φ 0))
    (hφ : φ 0 * star (φ 0) = 1) (hψ : ψ 0 * star (ψ 0) = 1) :
    (activeSliceB ω 0 0 * (activeSliceB (columnBlock V (target 0) (target 0)) c (1-c) -
      activeSliceB (columnBlock V (target 1) (target 1)) c (1-c))).trace = 0 := by
  have hCompress := compressedObservable_swap ω ((localLiftB g)ᴴ * V * localLiftB g)
  simp only [swapWholeMatrix_mul, swapWholeMatrix_conjTranspose, localLiftB_swap] at hCompress
  have hV' (m n : Bus B) (hmn : m ≠ n) : columnBlock (swapWholeMatrix V) m n = 0 := by
    change swapPathMatrix (columnBlock V m n) = 0
    rw [hV m n hmn]
    rfl
  exact siteA_label_diagonal_split_partner_trace _ _ hV' hEq g hgr S hS H hH hDiag c₀ hCard
    (hCompress ▸ hStrict) u v huv c target hTarget φ ψ hLeft hRight hPhase hφ hψ

/-- Faithful preparation gives the unweighted reached factorization. -/
theorem faithful_reached_reflection (ctx : QuantumContext B)
    (hFaithful : IsUnit ctx.ω.matrix.det) (K : CMatrix Path Path) (f : Bus B → ℂ)
    (hWeighted : reachedOrderReflection ctx *
        (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) :
    reachedOrderReflection ctx = K ⊗ₖ Matrix.diagonal f := by
  let P := ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))
  let Q := ctx.ω.matrix⁻¹ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))
  have hPQ : P * Q = 1 := by
    dsimp only [P,Q]
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv _ hFaithful,
      Matrix.mul_one, Matrix.one_kronecker_one]
  calc
    reachedOrderReflection ctx = reachedOrderReflection ctx * P * Q := by
      rw [Matrix.mul_assoc, hPQ, Matrix.mul_one]
    _ = ((K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) * Q := by rw [show _ * P = _ from hWeighted]
    _ = _ := by
      dsimp only [Q]
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_assoc K, Matrix.mul_nonsing_inv _ hFaithful,
        Matrix.mul_one, Matrix.mul_one]

private theorem reached_pullback_in_strict (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (L : Gate B) (hL : L ∈ ctx.G) :
    InStrictB2L H (compressedObservable ctx.ω.matrix (Lᴴ * reachedOrderReflection ctx * L)) := by
  have h := mixed_word_observable_in_strict ctx H hDiag hNe hKern ctx.T L ctx.hT_mem hL
    0 (orderSign Prod.fst)
  rw [Matrix.zero_kronecker, zero_add, ← order_reflection_eq] at h
  simpa only [wordObservable, reachedOrderReflection, Matrix.conjTranspose_mul,
    Matrix.mul_assoc] using h

omit [Fintype B] [Nonempty B] in
private theorem factor_block (K : CMatrix Path Path) (f : Bus B → ℂ) (m n : Bus B) :
    columnBlock (K ⊗ₖ Matrix.diagonal f) m n = (Matrix.diagonal f) m n • K := by
  ext p q
  exact mul_comm _ _

omit [Fintype B] [Nonempty B] in
private theorem slice_signed_difference (slice : CMatrix Path Path → Qubit → Qubit → CMatrix Qubit Qubit)
    (hSlice : ∀ (a : ℂ) K c d, slice (a • K) c d = a • slice K c d)
    (R : CMatrix Qubit Qubit) (K : CMatrix Path Path) (f : Bus B → ℂ)
    (c : Qubit) (k₀ k₁ : Bus B) :
    (R * (slice (columnBlock (K ⊗ₖ Matrix.diagonal f) k₀ k₀) c (1-c) -
      slice (columnBlock (K ⊗ₖ Matrix.diagonal f) k₁ k₁) c (1-c))).trace =
        (f k₀ - f k₁) * (R * slice K c (1-c)).trace := by
  rw [factor_block, factor_block, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
    hSlice, hSlice, ← sub_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- Exact reached sign difference at any split packet of either site.
The factorization applies, in particular, to the faithful weighted comparison. -/
theorem reached_split_partner_signed_trace
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (K : CMatrix Path Path) (f : Bus B → ℂ) (hFactor : reachedOrderReflection ctx = K ⊗ₖ Matrix.diagonal f)
    (bob : Bool) (g : SiteGate B) (hg : (if bob then localLiftB g else localLiftA g) ∈ ctx.G)
    (hgr : g * gᴴ = 1) (S : Set (Bus B)) (hS : IsR3SplitOrLocal g S)
    (hEq : let slice := if bob then activeSliceB else activeSliceA
           slice ctx.ω.matrix 0 0 = slice ctx.ω.matrix 1 1)
    (u v : Bus B) (huv : u ≠ v) (c : Qubit) (target : Qubit → Bus B)
    (hTarget : Function.Injective target) (φ ψ : Qubit → ℂ)
    (hLeft : ∀ a k t, g (a,k) (t,u) = if a = c ∧ k = target t then φ t else 0)
    (hRight : ∀ a k t, g (a,k) (t,v) = if a = 1-c ∧ k = target t then ψ t else 0)
    (hPhase : star (ψ 1) * φ 1 = -(star (ψ 0) * φ 0))
    (hφ : φ 0 * star (φ 0) = 1) (hψ : ψ 0 * star (ψ 0) = 1) :
    let slice := if bob then activeSliceB else activeSliceA
    (f (target 0) - f (target 1)) * (slice ctx.ω.matrix 0 0 * slice K c (1-c)).trace = 0 := by
  have hV (m n : Bus B) (hmn : m ≠ n) : columnBlock (K ⊗ₖ Matrix.diagonal f) m n = 0 := by
    rw [factor_block, Matrix.diagonal_apply_ne _ hmn, zero_smul]
  have hStrict := reached_pullback_in_strict ctx H hDiag hNe hKern _ hg
  rw [hFactor] at hStrict
  cases bob
  · have hz := siteA_label_diagonal_split_partner_trace ctx.ω.matrix _ hV hEq g hgr S hS H hH hDiag
      c₀ hCard hStrict u v huv c target hTarget φ ψ hLeft hRight hPhase hφ hψ
    rw [slice_signed_difference activeSliceA (by intros; rfl)] at hz
    exact hz
  · have hz := siteB_label_diagonal_split_partner_trace ctx.ω.matrix _ hV hEq g hgr S hS H hH hDiag
      c₀ hCard hStrict u v huv c target hTarget φ ψ hLeft hRight hPhase hφ hψ
    rw [slice_signed_difference activeSliceB (by intros; rfl)] at hz
    exact hz

/-- A single supported matter sign is impossible when the two reached signs
occur on two nonsingleton phase components. Either component may be large. -/
theorem reached_not_single_matter_sign_of_opposite_components (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : CMatrix Path Path) (f : Bus B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hWeighted : reachedOrderReflection ctx *
        (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (cPlus cMinus : GraphComp H hH)
    (hPlus : 2 ≤ (compSet H hH cPlus).card) (hMinus : 2 ≤ (compSet H hH cMinus).card)
    (u v : Bus B) (hu : u ∈ compSet H hH cPlus) (hv : v ∈ compSet H hH cMinus)
    (hfu : f u = 1) (hfv : f v = -1) (ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
    K * ctx.ω.matrix ≠ ε • ctx.ω.matrix := by
  have hConj := reachedOrderReflection_conjugates_preparation ctx K f hf hK hComm hSq hWeighted
  have hEdge := strict_phase_reached_sign_constant_on_edges ctx H hKern f hf hConj
  have hWitness (c₀ : GraphComp H hH) (hCard : 2 ≤ (compSet H hH c₀).card)
      (i : Bus B) (hi : i ∈ compSet H hH c₀) (σ : ℂ) (hfi : f i = σ) :
      ∃ r s, H r s ≠ 0 ∧ f r = σ ∧ f s = σ := by
    obtain ⟨j,hji⟩ := component_incident H hH c₀ (by omega) i hi
    exact ⟨j,i,hji,(hEdge j i hji).trans hfi,hfi⟩
  exact strict_phase_not_single_matter_sign ctx H hH hDiag hNe hKern K f hWeighted
    (hWitness cPlus hPlus u hu 1 hfu) (hWitness cMinus hMinus v hv (-1) hfv) ε hε

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem same_bus_reached_sign_ne (f : Bus B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hOpp : ∀ b, f (0,b) = -f (1,b)) (i j : Bus B) (hij : i ≠ j) (hBus : i.2 = j.2) :
    f i ≠ f j := by
  obtain ⟨a,b⟩ := i
  obtain ⟨c,d⟩ := j
  change b = d at hBus
  subst d
  have hNe : f (0,b) ≠ f (1,b) := by
    intro h
    have hz : f (0,b) = 0 := by linear_combination (hOpp b + h) / 2
    rcases hf (0,b) with h₁ | h₁ <;> rw [h₁] at hz <;> norm_num at hz
  fin_cases a <;> fin_cases c
  · exact (hij rfl).elim
  · exact hNe
  · exact hNe.symm
  · exact (hij rfl).elim

private theorem oriented_site_trace_ne (ω K : CMatrix Path Path) (hω : ω.IsHermitian) (hK : K.IsHermitian)
    (bob : Bool) (c : Qubit)
    (hTrace : let slice := if bob then activeSliceB else activeSliceA
      (slice ω 0 0 * slice K 0 1).trace ≠ 0) :
    let slice := if bob then activeSliceB else activeSliceA
    (slice ω 0 0 * slice K c (1-c)).trace ≠ 0 := by
  let slice := if bob then activeSliceB else activeSliceA
  change (slice ω 0 0 * slice K c (1-c)).trace ≠ 0
  have hAdj (X : CMatrix Path Path) (a b : Qubit) : (slice X a b)ᴴ = slice Xᴴ b a := by
    cases bob <;> rfl
  have hStar : star (slice ω 0 0 * slice K 0 1).trace = (slice ω 0 0 * slice K 1 0).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hAdj, hAdj, hω.eq, hK.eq,
      Matrix.trace_mul_comm]
  fin_cases c
  · exact hTrace
  · exact hStar ▸ star_ne_zero.mpr hTrace

/-- If one genuine split has both leg targets over the same bus coordinate,
the reached comparison forces its site's spectator contraction to vanish.
A nonzero contraction therefore excludes this strict terminal at any depth. -/
theorem r3_3B3_no_terminal_of_same_bus_split (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (K : CMatrix Path Path) (hK : K.IsHermitian) (f : Bus B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b, f (0,b) = -f (1,b))
    (hFactor : reachedOrderReflection ctx = K ⊗ₖ Matrix.diagonal f)
    (bob : Bool) (g : SiteGate B) (hg : (if bob then localLiftB g else localLiftA g) ∈ ctx.G)
    (S : Set (Bus B)) (hS : IsR3SplitOrLocal g S) (u : Bus B) (hu : u ∈ S)
    (hEq : let slice := if bob then activeSliceB else activeSliceA
      slice ctx.ω.matrix 0 0 = slice ctx.ω.matrix 1 1)
    (hTrace : let slice := if bob then activeSliceB else activeSliceA
      (slice ctx.ω.matrix 0 0 * slice K 0 1).trace ≠ 0)
    (hTargets : ∃ b : B, ∀ a k t, g (a,k) (t,u) ≠ 0 → k.2 = b) : False := by
  have hgr : g * gᴴ = 1 := by
    cases bob
    · exact mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
    · exact mul_eq_one_comm.mp (localLiftA_unitary_left g
        (ctx.swap.hG_unit _ ((liftA_mem_swap_iff ctx g).mpr hg)).1)
  obtain ⟨P⟩ := split_packet g hgr S hS u hu
  let k := SplitPacket.target P
  let c := SplitPacket.color P
  obtain ⟨b,hb⟩ := hTargets
  have hBus (t : Qubit) : (k t).2 = b := by
    apply hb c (k t) t
    rw [SplitPacket.leftColumn P, if_pos (show c = SplitPacket.color P ∧
      k t = SplitPacket.target P t from ⟨rfl,rfl⟩)]
    exact phase_nonzero (SplitPacket.leftUnit P t)
  have hSign := same_bus_reached_sign_ne f hf hOpp (k 0) (k 1)
    ((SplitPacket.distinct P).ne zero_ne_one) ((hBus 0).trans (hBus 1).symm)
  have hz := reached_split_partner_signed_trace ctx H hH hDiag hNe hKern c₀ hCard K f hFactor
    bob g hg hgr S hS hEq u (SplitPacket.partner P) (SplitPacket.different P).symm c k
    (SplitPacket.distinct P) (SplitPacket.leftPhase P) (SplitPacket.rightPhase P)
    (SplitPacket.leftColumn P) (SplitPacket.rightColumn P) (SplitPacket.opposite P)
    (SplitPacket.leftUnit P 0) (SplitPacket.rightUnit P 0)
  exact oriented_site_trace_ne _ K ctx.ω.positive.isHermitian hK bob c hTrace
    ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hSign))

/-- A scalar returned reflection already excludes a strict terminal, by the
original diagonal-B1 and terminal population criteria. -/
theorem r3_3B3_no_terminal_of_block_scalar (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Bus B → Qubit)
    (hScalar : ctx.T * outputOrderSign Prod.fst * ctx.Tᴴ =
      Matrix.diagonal (fun i : Whole (Bus B) => if f i.2 = 0 then 1 else -1)) : False := by
  have hUnit := ctx.hG_unit _ ctx.hT_mem
  have hOrder := (clock_order_adjoint_iff_block_scalar ctx.T hUnit.1 hUnit.2).mpr ⟨f,hScalar⟩
  obtain ⟨m,i,j,hij,hPop⟩ := r3_terminal_has_nondiagonal_population ctx H hDiag hNe hKern
  exact hPop ((isDiagonalB1_iff_effects_diag ctx).mp
    (r3_3B3_clock_order_adjoint_implies_diagonalB1 ctx hOrder) m i j hij)

/-- A punctured native-population minor excludes a terminal of any word
length. This includes the mixed reflected-triangle control. -/
theorem r3_3B3_no_terminal_of_mixed_population_minor (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (word : List (LocalLetter B)) (hLegal : Is3B3LegalWord ctx word) (hTerminal : ctx.T = localCircuit word)
    (l : LocalLetter B) (hl : l ∈ word) (k r s i j : Bus B) (hPivot : H r s ≠ 0) (hij : i ≠ j)
    (hZero : compressedEffect ctx.ω.matrix (localCircuit word * l.toMatrix) k r s = 0)
    (hEscape : compressedEffect ctx.ω.matrix (localCircuit word * l.toMatrix) k i j ≠ 0) : False := by
  have hW := ctx.hG_mul _ ctx.hT_mem _ (hLegal.1 l hl)
  rw [hTerminal] at hW
  let A := compressedEffect ctx.ω.matrix (localCircuit word * l.toMatrix) k
  have hrs : r ≠ s := fun he => hPivot (he ▸ hDiag r)
  have hEq := (strict_defects_iff_ann A H r s hrs hPivot).mpr
    (fun X hd ht => (ctx.hAnn _ hW X ((hKern X).mpr ⟨hd,ht⟩)).2 k) i j hij
  change H r s * A i j - H i j * A r s = 0 at hEq
  rw [show A r s = 0 from hZero, mul_zero, sub_zero] at hEq
  exact hEscape ((mul_eq_zero.mp hEq).resolve_left hPivot)

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Finish3B3
