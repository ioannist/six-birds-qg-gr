import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedTwoBusClose

/-! Simultaneous signed readouts of a strict B2 context must use the same
phase functional. A terminal population coordinate gives an exact pivot. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedTwoBusFinish

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2NativeComponents
open HeadlineShadowGQuantumB2NativeR1MixedComplete

open private strictB2_readout_factor strictB2_readout_rank unit_mem_zeroDiagonal from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedComplete

private abbrev Label (B : Type) := Qubit × B
private abbrev Probe (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev Readout (B : Type) := CMatrix Path Path × (Label B → ℂ)

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- The joint linear readout of an indexed family of continuations. -/
def familyReadout {ι : Type*} (ctx : QuantumContext B) (W : ι → Gate B) :
    Probe B →ₗ[ℂ] (ι → Readout B) :=
  LinearMap.pi fun i => (matterReadout ctx (W i)).prod (populationReadout ctx (W i))

@[simp] private theorem familyReadout_apply {ι : Type*} (ctx : QuantumContext B)
    (W : ι → Gate B) (X : Probe B) (i : ι) :
    familyReadout ctx W X i = (matterReadout ctx (W i) X, populationReadout ctx (W i) X) := rfl

private theorem terminal_population_pivot (ctx : QuantumContext B)
    (H : Probe B) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ∃ P ∈ zeroDiagonal (Label B), ∃ k, populationReadout ctx ctx.T P k ≠ 0 := by
  obtain ⟨i, j, hij⟩ : ∃ i j, H i j ≠ 0 := by
    by_contra! h
    exact hNe (Matrix.ext h)
  have hp := unit_mem_zeroDiagonal (show j ≠ i by
    intro he
    subst j
    exact hij (hDiag i))
  refine ⟨matUnit j i, hp, ?_⟩
  by_contra! hPop
  have hP : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit j i) := by
    refine ⟨hPop, fun c => ?_⟩
    rw [trace_orderProj_mul]
    exact Finset.sum_eq_zero fun b _ => hp (c,b)
  exact hij (by simpa only [trace_mul_matUnit] using ((hKer _).mp hP).2)

/-- With the terminal included, rank at most one for the joint readout of
an entire finite family is equivalent to exact annihilation by every member.
The reverse direction needs no assumption that the gates are admitted. -/
theorem strictB2_family_rank_le_one_iff {ι : Type*} [Fintype ι]
    (ctx : QuantumContext B) (W : ι → Gate B) (t : ι) (ht : W t = ctx.T)
    (H : Probe B) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    Module.finrank ℂ ((zeroDiagonal (Label B)).map (familyReadout ctx W)) ≤ 1 ↔
      ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X → familyReadout ctx W X = 0 := by
  refine ⟨?_, fun hAnn => strictB2_readout_rank ctx _ hAnn H hDiag hNe hKer⟩
  intro hRank X hX
  let F := familyReadout ctx W
  obtain ⟨P, hP, k, hk⟩ := terminal_population_pivot ctx H hDiag hNe hKer
  have hFP : F P ≠ 0 := by
    intro hz
    apply hk
    have he := congrArg (fun v : ι → Readout B => (v t).2 k) hz
    simpa [F, ht] using he
  have hSpan : ℂ ∙ F P ≤ (zeroDiagonal (Label B)).map F :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨P, hP, rfl⟩)
  have hImage : ℂ ∙ F P = (zeroDiagonal (Label B)).map F :=
    Submodule.eq_of_le_of_finrank_le hSpan (by rwa [finrank_span_singleton hFP])
  have hMem : F X ∈ ℂ ∙ F P := hImage ▸ ⟨X, ((hKer X).mp hX).1, rfl⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hMem
  have hz : a * populationReadout ctx ctx.T P k = 0 := by
    have he := congrArg (fun v : ι → Readout B => (v t).2 k) ha
    change a * (populationReadout ctx (W t) P k) = populationReadout ctx (W t) X k at he
    rw [ht] at he
    exact he.trans (hX.1 k)
  rw [← ha, (mul_eq_zero.mp hz).resolve_right hk, zero_smul]

/-- The full family has one common phase vector, even for an infinite
indexing set. This uses all the admitted words simultaneously. -/
theorem strictB2_family_factors_through_phase {ι : Type*}
    (ctx : QuantumContext B) (W : ι → Gate B) (hW : ∀ i, W i ∈ ctx.G)
    (H : Probe B) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ∃ v, ∀ X ∈ zeroDiagonal (Label B), familyReadout ctx W X = (H * X).trace • v := by
  refine strictB2_readout_factor ctx _ (fun X hX => ?_) H hDiag hNe hKer
  funext i
  exact Prod.ext (ctx.hAnn (W i) (hW i) X hX).1 (funext (ctx.hAnn (W i) (hW i) X hX).2)

/-- The specified inverse, clocked inverse, composites, and every letter
of the same literal circuit jointly factor through the terminal phase. -/
theorem strictB2_composites_and_letters_factor (ctx : QuantumContext B)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hCirc : ctx.T = localCircuit word)
    (H : Probe B) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    let T := localCircuit word
    let D := sharedTemporalOp ctx.LA ctx.LB
    let gates := [T, D, Tᴴ, D * Tᴴ, T * T, T * D * T] ++ word.map LocalLetter.toMatrix
    ∃ v, ∀ X ∈ zeroDiagonal (Label B), familyReadout ctx gates.get X = (H * X).trace • v := by
  intro T D gates
  have hT : T ∈ ctx.G := by
    change localCircuit word ∈ ctx.G
    rw [← hCirc]
    exact ctx.hT_mem
  have hAdj := ctx.hG_adj _ hT
  refine strictB2_family_factors_through_phase ctx gates.get (fun i => ?_) H hDiag hNe hKer
  have hMem := List.get_mem gates i
  change gates.get i ∈ [T, D, Tᴴ, D * Tᴴ, T * T, T * D * T] ++
    word.map LocalLetter.toMatrix at hMem
  rcases List.mem_append.mp hMem with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h
    · rw [h]; exact hT
    · rw [h]; exact ctx.hD_mem
    · rw [h]; exact hAdj
    · rw [h]; exact ctx.hG_mul _ ctx.hD_mem _ hAdj
    · rw [h]; exact ctx.hG_mul _ hT _ hT
    · rw [h]; exact ctx.hG_mul _ (ctx.hG_mul _ hT _ ctx.hD_mem) _ hT
  · obtain ⟨l, hl, he⟩ := List.mem_map.mp h
    rw [← he]
    exact hWord l hl

/-- A matter row of the clocked inverse and a terminal population row are
proportional on zero-diagonal probes. This compares their phase directions,
including when both individual readouts have rank one. -/
theorem strictB2_clocked_inverse_terminal_minor_zero (ctx : QuantumContext B)
    (H : Probe B) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (P X : Probe B) (hP : P ∈ zeroDiagonal (Label B)) (hX : X ∈ zeroDiagonal (Label B))
    (k : Label B) (a b : Path) :
    let V := sharedTemporalOp ctx.LA ctx.LB * ctx.Tᴴ
    populationReadout ctx ctx.T P k * matterReadout ctx V X a b =
      populationReadout ctx ctx.T X k * matterReadout ctx V P a b := by
  intro V
  have hV : V ∈ ctx.G := ctx.hG_mul _ ctx.hD_mem _ (ctx.hG_adj _ ctx.hT_mem)
  let W (i : Bool) : Gate B := if i then V else ctx.T
  have hW (i : Bool) : W i ∈ ctx.G := by
    cases i
    · exact ctx.hT_mem
    · exact hV
  obtain ⟨v,hv⟩ := strictB2_family_factors_through_phase ctx W hW H hDiag hNe hKer
  have hMatter (Y : Probe B) (hY : Y ∈ zeroDiagonal (Label B)) :
      matterReadout ctx V Y a b = (H * Y).trace * (v true).1 a b := by
    simpa [W, Matrix.smul_apply, smul_eq_mul] using
      congrArg (fun r : Bool → Readout B => (r true).1 a b) (hv Y hY)
  have hPop (Y : Probe B) (hY : Y ∈ zeroDiagonal (Label B)) :
      populationReadout ctx ctx.T Y k = (H * Y).trace * (v false).2 k := by
    simpa [W, smul_eq_mul] using
      congrArg (fun r : Bool → Readout B => (r false).2 k) (hv Y hY)
  rw [hMatter X hX, hMatter P hP, hPop X hX, hPop P hP]
  ring

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedTwoBusFinish
