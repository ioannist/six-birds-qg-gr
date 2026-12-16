import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossMonomial
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedMaster

/-! Nonedge readouts and the component routing return for a no-cross phase. -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Classical Kronecker Matrix

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossBlock

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeR12Master HeadlineShadowGQuantumB2NativeR12Close
open HeadlineShadowGQuantumB2NativeR1MixedFinish

open private forbidden_single_kernel from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedMaster
open private trace_reducedB_one siteB_population_entry from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Master
open private activeUnitary_of_admitted_lift from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose
open private diagFactor_apply diagonal_orbit_factorization from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close
open private strict_phase_not_diagonal from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12ActiveClose

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)
private abbrev QMat := CMatrix Qubit Qubit

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- At each forbidden entry, both orientations of the unit are in the
exact kernel. Matter annihilates the unit and the transposed unit tests
the matching population entry throughout the signed group. -/
theorem ctx_strict_nonedge_unit_ann (ctx : QuantumContext B) (H : BusMat B)
    (hH : H.IsHermitian)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i j : Label B) (hij : i ≠ j) (he : H i j = 0) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single i j 1) ∧
    InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single j i 1) ∧
    ∀ W : Gate B, W ∈ ctx.G →
      partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * Wᴴ) = 0 ∧
      ∀ k, compressedEffect ctx.ω.matrix W k i j = 0 := by
  have he' : H j i = 0 := star_eq_zero.mp ((hH.apply i j).trans he)
  have hK := forbidden_single_kernel ctx H hk i j hij he'
  have hK' := forbidden_single_kernel ctx H hk j i hij.symm he
  refine ⟨hK, hK', fun W hW => ⟨(ctx.hAnn W hW _ hK).1, fun k => ?_⟩⟩
  simpa only [Matrix.trace_mul_single, MulOpposite.op_one, one_smul] using
    (ctx.hAnn W hW _ hK').2 k

/-- An adjoint factorization makes all incoming blocks at any fixed row
scalar multiples of the same unitary. Population annihilation therefore
forbids a common arrival at every nonedge, with no clock-rank hypothesis. -/
theorem ctx_factored_siteB_adjoint_nonedge_column (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (V : BusMat B) (U : Label B → QMat) (hU : ∀ k, (U k)ᴴ * U k = 1)
    (hg : localLiftB ((((1 : QMat) ⊗ₖ V) * diagControlledA U)ᴴ) ∈ ctx.G)
    (k i j : Label B) (hij : i ≠ j) (he : H i j = 0) :
    V i k = 0 ∨ V j k = 0 := by
  let g := ((1 : QMat) ⊗ₖ V) * diagControlledA U
  have h := (ctx_strict_nonedge_unit_ann ctx H hH hk i j hij he).2.2 _ hg |>.2 k
  change compressedEffect ctx.ω.matrix (localLiftB gᴴ) k i j = 0 at h
  have hBlock (a b : Qubit) (l : Label B) :
      gᴴ (a,k) (b,l) = star (V l k) * (U k)ᴴ a b := by
    simp only [g, Matrix.conjTranspose_apply, diagFactor_apply, star_mul']
  rw [siteB_population_entry] at h
  simp_rw [hBlock, star_mul', star_star] at h
  have hInner (a b : Qubit) :
      (∑ r : Qubit, (V i k * star ((U k)ᴴ r b)) *
        (star (V j k) * (U k)ᴴ r a)) =
          (V i k * star (V j k)) * (1 : QMat) b a := by
    rw [← mul_eq_one_comm.mp (hU k)]
    simp only [Matrix.mul_apply, Finset.mul_sum, Matrix.conjTranspose_apply, star_star]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hInner] at h
  have hTrace : (∑ a : Qubit, ∑ b : Qubit, partialTraceLeftQ ctx.ω.matrix a b *
      ((V i k * star (V j k)) * (1 : QMat) b a)) =
      (V i k * star (V j k)) * (partialTraceLeftQ ctx.ω.matrix).trace := by
    rw [Matrix.trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp [mul_comm]
    · intro b _ hba
      simp [Matrix.one_apply_ne hba]
    · simp
  rw [hTrace, trace_reducedB_one, mul_one] at h
  exact (mul_eq_zero.mp h).imp id star_eq_zero.mp

/-- The diagonal-orbit factorization becomes applicable when the remaining
responses on the actual phase edges vanish. The no-cross condition alone
controls the cross rectangle through the existing nonedge theorem. -/
theorem ctx_full_siteB_factorization_of_phase_edge_silence (ctx : QuantumContext B)
    (H : BusMat B) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G)
    (hEdge : ∀ (O : QMat) (u v : Qubit) (i j : Label B), H i j ≠ 0 →
      activeHeisenbergBlock g O u v i j = 0) :
    ∃ (V : BusMat B) (U : Label B → QMat),
      (Vᴴ * V = 1 ∧ V * Vᴴ = 1) ∧
      (∀ i, (U i)ᴴ * U i = 1 ∧ U i * (U i)ᴴ = 1) ∧
      g = ((1 : QMat) ⊗ₖ V) * diagControlledA U := by
  have hU := activeUnitary_of_admitted_lift ctx g (Or.inr hg)
  apply diagonal_orbit_factorization g ⟨hU, mul_eq_one_comm.mp hU⟩
  intro O u v i j hn
  change activeHeisenbergBlock g O u v i j = 0
  by_cases he : H i j = 0
  · exact ctx_forbidden_entry_zero_of_full_rectangle ctx H hd hk g hg i j hn he
      (hFull _ _) O u v
  · exact hEdge O u v i j he

omit [Nonempty B] in
/-- The literal word composes the stipulated permutations of the same
phase components, with the circuit's multiplication order. -/
private theorem localCircuit_routes_components {C : Type} (block : Label B → C)
    (word : List (LocalLetter B))
    (hRoute : ∀ l ∈ word, ∃ π : Equiv.Perm C, ∀ p q : Whole (Label B),
      block p.2 ≠ π (block q.2) → l.toMatrix p q = 0) :
    ∃ π : Equiv.Perm C, ∀ p q : Whole (Label B),
      block p.2 ≠ π (block q.2) → localCircuit word p q = 0 := by
  induction word with
  | nil =>
      exact ⟨Equiv.refl _, fun p q h => Matrix.one_apply_ne
        (fun e => h (congrArg (fun r : Whole (Label B) => block r.2) e))⟩
  | cons l tail ih =>
      obtain ⟨π,hπ⟩ := hRoute l List.mem_cons_self
      obtain ⟨σ,hσ⟩ := ih (fun k hk => hRoute k (List.mem_cons_of_mem _ hk))
      refine ⟨π.trans σ, fun p q h => ?_⟩
      rw [localCircuit, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases he : block k.2 = π (block q.2)
      · rw [hσ p k (fun e => h (e.trans (congrArg σ he))), zero_mul]
      · rw [hπ k q he, mul_zero]

/-- Genuine phase-component routing of both sites forces the input-order
projector into the terminal population span and rules out the strict kernel. -/
theorem ctx_no_strict_nocross_of_component_block_word (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (word : List (LocalLetter B)) (hT : ctx.T = localCircuit word)
    (hRoute : ∀ l ∈ word, ∃ π : Equiv.Perm (GraphComp H hH), ∀ p q : Whole (Label B),
      compOf H hH p.2 ≠ π (compOf H hH q.2) → l.toMatrix p q = 0) :
    False := by
  have hOrder (i j : Label B) (hc : graphReach H i j) : i.1 = j.1 := by
    induction hc with
    | refl => rfl
    | tail _ hEdge ih =>
      exact ih.trans (by_contra fun hne => hEdge.2 (hCross _ _ hne))
  let ord : GraphComp H hH → Qubit := Quotient.lift Prod.fst hOrder
  obtain ⟨π,hπ⟩ := localCircuit_routes_components (compOf H hH) word hRoute
  apply strict_phase_not_diagonal ctx H hd hn hk
  apply ctx_isDiagonalB1_of_terminal_order_routing ctx (fun i => ord (π.symm (compOf H hH i)))
  intro p q h
  rw [hT]
  apply hπ
  intro he
  apply h
  rw [he, Equiv.symm_apply_apply]
  rfl

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossBlock
