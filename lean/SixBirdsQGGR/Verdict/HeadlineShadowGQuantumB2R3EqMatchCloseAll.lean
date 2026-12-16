import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2FinishAll
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose

/-! Literal-model exclusions for equatorial–tilted rank-three matchings. -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchCloseAll

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full
open HeadlineShadowGQuantumB2R3Le2Close HeadlineShadowGQuantumB2R3Le2Master
open HeadlineShadowGQuantumB2R3Le2FinishAll
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private liftA_mem_swap_iff swap_kernel from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private siteA_monomial_of_two_edges from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close
open private three_edges_have_two MovesMatchingComponents
  tilted_moves_components_of_active_alphabet monomial_moves_components_of_opposite_tilt
  word_moves_whole_supports from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master
open private no_terminal_word_of_two_inactive_sites tilted_same_site_moves_two_edges
  two_moved_edges_force_diagonal_populations from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2FinishAll
open private terminal_population_contrast from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- The strict matching phase and slice identities of the equatorial–tilted branch. -/
structure EquatorialTiltedMatchingContext (ctx : QuantumContext B) where
  H : CMatrix (Qubit × B) (Qubit × B)
  hermitian : H.IsHermitian
  diagonal_zero : ∀ i, H i i = 0
  nonzero : H ≠ 0
  kernel : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
    (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0
  small : ∀ c, (compSet H hermitian c).card ≤ 2
  lamB : ℝ
  hloB : -1 < lamB
  hhiB : lamB < 0
  sliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
    Y 0 0 = Y 1 1
  sliceB : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
    Y 0 0 + (lamB : ℂ) * Y 1 1 = 0

def EquatorialTiltedMatchingContext.edgeCount {ctx : QuantumContext B}
    (h : EquatorialTiltedMatchingContext ctx) : ℕ :=
  ((Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
    (fun c => (compSet h.H h.hermitian c).card = 2)).card

/-- At least two edges force a contradiction if the equatorial alphabet has
diagonal mediator orbits. When the tilted alphabet is active, its projector
transport also forces the opposite monomial letters to move entire components. -/
private theorem no_terminal_of_inactive_equatorial_ge2
    {ctx : QuantumContext B} (h : EquatorialTiltedMatchingContext ctx)
    (hCount : 2 ≤ h.edgeCount)
    (hA : ∀ g, localLiftA g ∈ ctx.G → HasDiagonalMediatorOrbit g)
    (word : List (LocalLetter B)) (hT : localCircuit word = ctx.T)
    (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G) : False := by
  by_cases hActive : ∃ g, localLiftB g ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit g
  · obtain ⟨k,hk,hAct⟩ := hActive
    have hk' := (liftA_mem_swap_iff ctx k).mpr hk
    have hKern' := fun X => (swap_kernel ctx X).trans (h.kernel X)
    have hSwap : ctx.swap.swap = ctx := by cases ctx; rfl
    obtain ⟨i,j,u,v,he,hf,hDifferent⟩ := three_edges_have_two h.H h.hermitian hCount
    have hMove : ∀ l ∈ word, match l with
        | .siteA g => MovesMatchingComponents h.hermitian g
        | .siteB g => MovesMatchingComponents h.hermitian g := by
      intro l hl
      have hMem := hWord l hl
      cases l with
      | siteA g =>
        have hOpp : localLiftB g ∈ ctx.swap.G := by
          apply (liftA_mem_swap_iff ctx.swap g).mp
          simpa only [hSwap] using hMem
        exact monomial_moves_components_of_opposite_tilt ctx.swap h.H h.hermitian
          h.diagonal_zero h.nonzero hKern' h.lamB h.hloB h.hhiB h.sliceB k g hk' hOpp hAct
          (siteA_monomial_of_two_edges ctx h.H h.hermitian h.diagonal_zero h.nonzero
            h.kernel i j u v he hf hDifferent g hMem (hA g hMem))
      | siteB g =>
        have hg := (liftA_mem_swap_iff ctx g).mpr hMem
        by_cases hTwo : h.edgeCount = 2
        · exact tilted_same_site_moves_two_edges ctx.swap h.H h.hermitian h.diagonal_zero
            h.nonzero hKern' h.small hTwo h.lamB h.hloB h.hhiB h.sliceB k hk' hAct g hg
        · have hThree : 3 ≤ h.edgeCount := by omega
          exact tilted_moves_components_of_active_alphabet ctx.swap h.H h.hermitian
            h.diagonal_zero h.nonzero hKern' h.small hThree h.lamB h.hloB h.hhiB
            h.sliceB k g hk' hAct hg
    have hPop := two_moved_edges_force_diagonal_populations ctx h.H h.hermitian
      h.diagonal_zero h.nonzero h.kernel hCount (localCircuit word)
      (localCircuit_mem_G_of_3B3 ctx word hWord) (word_moves_whole_supports h.hermitian word hMove)
    rw [hT] at hPop
    obtain ⟨m,i,j,hij,hRead⟩ :=
      r3_terminal_has_nondiagonal_population ctx h.H h.diagonal_zero h.nonzero h.kernel
    exact hRead (hPop m i j hij)
  · apply no_terminal_word_of_two_inactive_sites ctx h.H h.hermitian h.diagonal_zero
      h.nonzero h.kernel hCount hA _ word hT hWord
    intro g hg
    by_contra hn
    exact hActive ⟨g,hg,hn⟩

/-- The reached comparison and normalization force both terminal population
effects to be diagonal when there is just one bus value. -/
private theorem no_matching_of_single_bus
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin 1) (hOrder : m.core.order = .shared 1 e)
    (ctx : QuantumContext (Fin 1)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (h : EquatorialTiltedMatchingContext ctx) : False := by
  obtain ⟨K,f,_,_,_,_,_,hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hOrder ctx hω hT
  obtain ⟨k,i,j,hij,hRead⟩ :=
    r3_terminal_has_nondiagonal_population ctx h.H h.diagonal_zero h.nonzero h.kernel
  let E := compressedEffect ctx.ω.matrix ctx.T
  have hContrast : E (0,0) i j - E (1,0) i j = 0 := by
    have hC := terminal_population_contrast ctx (K * ctx.ω.matrix) f hCompare (matUnit j i)
    simpa [E, trace_mul_matUnit, Matrix.diagonal_apply_ne _ hij, Fintype.sum_prod_type,
      Fin.sum_univ_two, sub_eq_add_neg] using hC
  have hSum : E (0,0) i j + E (1,0) i j = 0 := by
    have hS := sum_compressedEffect_univ ctx.ω.matrix ctx.ω.trace_one ctx.T
      (ctx.hG_unit _ ctx.hT_mem).1
    have hEntry := congrFun (congrFun hS i) j
    simpa [E, Matrix.sum_apply, Matrix.one_apply_ne hij, Fintype.sum_prod_type,
      Fin.sum_univ_two] using hEntry
  apply hRead
  obtain ⟨k,b⟩ := k
  have hb : b = 0 := Subsingleton.elim _ _
  subst b
  change E (k,0) i j = 0
  fin_cases k
  · exact show E (0,0) i j = 0 by linear_combination (hSum + hContrast) / 2
  · exact show E (1,0) i j = 0 by linear_combination (hSum - hContrast) / 2

/-- Literal GIE exclusion on singleton buses, and on any finite bus when
Site A has diagonal mediator orbits and either the phase has at least two
edges or Site B also has diagonal mediator orbits. -/
theorem quantum_model_r3_equatorial_tilted_le2_inactive_equatorial_not_gie
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hBranch : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (ctx : QuantumContext (Fin rest)),
        ctx.ω = m.point.matter → ctx.T = reindexedCircuit m e m.core.word →
        ∃ h : EquatorialTiltedMatchingContext ctx, rest = 1 ∨
          ((∀ g, localLiftA g ∈ ctx.G → HasDiagonalMediatorOrbit g) ∧
            (2 ≤ h.edgeCount ∨ (∀ g, localLiftB g ∈ ctx.G → HasDiagonalMediatorOrbit g)))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest,hrest,e,ctx,word,hOrder,hω,hWord,hT,hCirc,hOut⟩ :=
    quantum_model_to_context_with_native_layout kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨h,hCase⟩ := hBranch rest hrest e ctx hω hCirc
  rcases hCase with hOne | ⟨hA,hCase⟩
  · subst rest
    exact (no_matching_of_single_bus kappa m hBase hShadow hBg e hOrder ctx hω hCirc h).elim
  · rcases hCase with hTwo | hB
    · exact (no_terminal_of_inactive_equatorial_ge2 h hTwo hA word hT hWord).elim
    · apply not_gie_of_ppt_return m
      rw [← hOut,← hT]
      exact r3_le2_full_word_ppt_of_inactive_sites ctx h.H h.hermitian h.diagonal_zero h.nonzero
        h.kernel h.small ((h.sliceA _).mpr (by simp)) ((h.sliceA _).mpr (by simp))
        ((h.sliceB _).mpr (by simp)) ((h.sliceB _).mpr (by simp)) hA hB word hWord
        _ (m.point.mediator.reindex e).positive

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchCloseAll

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchCloseAll

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full HeadlineShadowGQuantumB2R3PureChoi
open HeadlineShadowGQuantumB2R3Le2Close HeadlineShadowGQuantumB2R3Le2Master
open HeadlineShadowGQuantumB2R3Le2FinishAll HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeComponents
open HeadlineShadowGQuantumB2R3G16AndLe2 ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private abbrev Bus (B : Type) := Qubit × B
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)

open private siteSupport cut_of_component kron_one_left_injective support_intertwiner_entries
  preservesSiteSupport_of_columns inactive_gate_classification UniformEdge.supported
  PreservesSiteSupport PreservesSiteSupport.zero from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master
open private rayOuter rayOuter_adj rayOuter_product onSite two_ray_transport_factor
  tilted_relative_clock_trace_ne temporal_relative_not_scalar siteSupport_trace_card
  conjugation_preserves_product pureChoi_input_singleton_isolated from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2FinishAll
open private small_component_vertices monomial_columns_of_empty_split swap_kernel liftA_mem_swap_iff from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private population_of_matrix_unit from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close
open private terminal_population_contrast from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose

/- The following projector and clock argument uses only the tilted site's
   slice. It is the one-sided form of the spectator argument in Le2Final. -/

private theorem trace_one_projector_eq_ray {M : Type} [Fintype M] [DecidableEq M]
    {P : CMatrix M M} (hP : P.IsHermitian) (hSq : P * P = P) (hTr : P.trace = 1) :
    ∃ q : M → ℂ, (∑ i, star (q i) * q i) = 1 ∧ P = Matrix.vecMulVec q (star q) := by
  let U : CMatrix M M := hP.eigenvectorUnitary
  let d (i : M) : ℝ := hP.eigenvalues i
  let D := Matrix.diagonal fun i => (d i : ℂ)
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hP.eigenvectorUnitary
  have hEq : P = U * D * Uᴴ := hP.spectral_theorem
  have hD : D * D = D := by
    have e : U * (D * D) * Uᴴ = U * D * Uᴴ := by
      rw [← conjugation_preserves_product U D D hU, ← hEq, hSq]
    have e' := congrArg (fun A => Uᴴ * A * U) e
    simpa only [Matrix.mul_assoc, hU, Matrix.mul_one, ← Matrix.mul_assoc Uᴴ U,
      Matrix.one_mul] using e'
  have h01 (i : M) : d i = 0 ∨ d i = 1 := by
    have e := congrFun (congrFun hD i) i
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at e
    have hr : d i * d i = d i := by exact_mod_cast e
    exact (mul_eq_zero.mp (show d i * (d i - 1) = 0 by linear_combination hr)).imp id
      sub_eq_zero.mp
  let s := (Finset.univ : Finset M).filter (fun i => d i = 1)
  have hd (i : M) : d i = if i ∈ s then 1 else 0 := by
    rcases h01 i with hi | hi <;> simp [s, hi]
  have hs : s.card = 1 := by
    rw [hP.trace_eq_sum_eigenvalues] at hTr
    change (∑ i, (d i : ℂ)) = 1 at hTr
    have hcast (i : M) : (d i : ℂ) = if i ∈ s then 1 else 0 := by
      rw [hd i]
      split <;> norm_num
    simp_rw [hcast] at hTr
    have e : (s.card : ℂ) = 1 := by simpa [← Finset.sum_filter] using hTr
    exact_mod_cast e
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hs
  have hSingle : D = Matrix.diagonal (fun j => if j = i then 1 else 0) := by
    change Matrix.diagonal (fun j => (d j : ℂ)) = _
    congr 1
    funext j
    rw [hd j,hi]
    by_cases h : j = i <;> simp [h]
  refine ⟨fun j => U j i, ?_, ?_⟩
  · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hU i) i
  · rw [hEq, hSingle]
    ext j k
    rw [Matrix.mul_apply]
    simp [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply]

private theorem tilted_clock_forbids_cross_order_ray_overlap
    (ctx : QuantumContext B) (lam : ℝ) (hlo : -1 < lam)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + (lam : ℂ) * Y 1 1 = 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (v r w s : Bus B → ℂ)
    (hv : ∑ i, star (v i) * v i = 1) (hr : ∑ i, star (r i) * r i = 1)
    (U V : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hForw : g * onSite (rayOuter v v) = U ⊗ₖ rayOuter w v)
    (hBack : g * onSite (rayOuter r r) = V ⊗ₖ rayOuter s r)
    (hInvisible : InQuantumShadowKernel ctx.ω.matrix ctx.T (rayOuter v r))
    (x y : Bus B) (hOrder : x.1 ≠ y.1)
    (hSupp : ∀ k, k ≠ x → k ≠ y → w k * star (s k) = 0) :
    w x * star (s x) = 0 := by
  by_contra hx
  let W := localLiftA g
  let J := (1 : CMatrix Path Path) ⊗ₖ rayOuter v v
  let K := (1 : CMatrix Path Path) ⊗ₖ rayOuter r r
  let U' := U ⊗ₖ (1 : CMatrix Qubit Qubit)
  let V' := V ⊗ₖ (1 : CMatrix Qubit Qubit)
  let X := ctx.ω.matrix ⊗ₖ rayOuter v r
  let Y := U' * ctx.ω.matrix * V'ᴴ
  let γ (k : Bus B) := w k * star (s k)
  let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
  let L (k : Bus B) := ctx.LA k.1 ⊗ₖ ctx.LB k.1
  have hJ : W * J = U' ⊗ₖ rayOuter w v := by
    simpa only [W,J,U',onSite,← HeadlineShadowGQFTExclusion.localLiftA_mul,localLiftA_kronecker,
      Matrix.one_kronecker_one] using congrArg localLiftA hForw
  have hK : W * K = V' ⊗ₖ rayOuter s r := by
    simpa only [W,K,V',onSite,← HeadlineShadowGQFTExclusion.localLiftA_mul,localLiftA_kronecker,
      Matrix.one_kronecker_one] using congrArg localLiftA hBack
  have hKH : Kᴴ = K := by simp only [K,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,rayOuter_adj]
  have hX : J * X * K = X := by
    simp only [J,K,X,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,
      rayOuter_product v v v r,rayOuter_product v r r r,hv,hr,one_smul]
  have hEq : W * X * Wᴴ = Y ⊗ₖ rayOuter w s := by
    calc
      _ = (W * J) * X * (W * K)ᴴ := by
        rw [Matrix.conjTranspose_mul,hKH]
        calc
          _ = W * (J * X * K) * Wᴴ := by rw [hX]
          _ = _ := by simp only [Matrix.mul_assoc]
      _ = _ := by
        simp only [hJ,hK,Y,X,Matrix.conjTranspose_kronecker,rayOuter_adj,
          ← Matrix.mul_kronecker_mul,rayOuter_product w v v r,rayOuter_product w r r s,
          hv,hr,one_smul]
  have hYY : Y ≠ 0 := by
    intro he
    have h := congrArg (fun Z => U'ᴴ * Z * V') he
    simp only [Y,U',V', Matrix.mul_assoc, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      hV, Matrix.one_kronecker_one, Matrix.mul_one] at h
    rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hU, Matrix.one_mul,
      Matrix.one_kronecker_one, Matrix.one_mul] at h
    simpa [h] using ctx.ω.trace_one
  have hXY : x ≠ y := fun e => hOrder (congrArg Prod.fst e)
  have hSum {M : Type} [AddCommMonoid M] (F : Bus B → M)
      (hF : ∀ k, k ≠ x → k ≠ y → F k = 0) :
      ∑ k, F k = F x + F y := by
    rw [← Finset.sum_subset (Finset.subset_univ ({x,y} : Finset (Bus B)))
      (fun k _ hk => by
        have hk' : k ≠ x ∧ k ≠ y := by simpa using hk
        exact hF k hk'.1 hk'.2), Finset.sum_pair hXY]
  have hBase := (ctx.hAnn W hg _ hInvisible).1
  change partialTraceRight (W * X * Wᴴ) = 0 at hBase
  rw [hEq] at hBase
  have hBase' : (γ x + γ y) • Y = 0 := by
    ext a b
    have e := congrFun (congrFun hBase a) b
    change (∑ k, Y a b * γ k) = 0 at e
    rw [← Finset.mul_sum, hSum γ hSupp, mul_comm] at e
    exact e
  have hγ : γ y = -γ x := by
    have e := (smul_eq_zero.mp hBase').resolve_right hYY
    linear_combination e
  have hPop := (ctx.hAnn W hg _ hInvisible).2 x
  rw [compressedEffect_trace_eq_diag_sum] at hPop
  change ∑ a : Path, (W * X * Wᴴ) (a,x) (a,x) = 0 at hPop
  rw [hEq] at hPop
  simp only [Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    ← Finset.sum_mul] at hPop
  have hZero : Y.trace = 0 := (mul_eq_zero.mp hPop).resolve_right hx
  have hDEntry (a b : Path) (i j : Bus B) :
      D (a,i) (b,j) = if i = j then L i a b else 0 := by
    by_cases hij : i = j
    · subst j
      rcases i with ⟨c,i⟩
      fin_cases c <;> simp [D,L,sharedTemporalOp,orderProj,Matrix.kroneckerMap_apply]
    · simp [D,L,sharedTemporalOp,orderProj,Matrix.kroneckerMap_apply,hij]
  have hDE (a b : Path) (i j : Bus B) :
      Dᴴ (a,i) (b,j) = if i = j then star (L i b a) else 0 := by
    rw [Matrix.conjTranspose_apply,hDEntry]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij,Ne.symm hij]
  have hLeft (a b : Path) (k l : Bus B) :
      (D * (Y ⊗ₖ rayOuter w s)) (a,k) (b,l) =
        (L k * Y) a b * (w k * star (s l)) := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    simp only [hDEntry,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,
      Matrix.kroneckerMap_apply,Matrix.vecMulVec_apply,Pi.star_apply,← mul_assoc,← Finset.sum_mul]
    rfl
  have hBlock (a b : Path) (k : Bus B) :
      (D * (Y ⊗ₖ rayOuter w s) * Dᴴ) (a,k) (b,k) =
        (γ k • (L k * Y * (L k)ᴴ)) a b := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    simp only [hLeft,hDE,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,
      Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hClock := (ctx.hAnn (D * W) (ctx.hG_mul _ ctx.hD_mem _ hg) _ hInvisible).1
  change partialTraceRight ((D * W) * X * (D * W)ᴴ) = 0 at hClock
  have hDW : (D * W) * X * (D * W)ᴴ = D * (W * X * Wᴴ) * Dᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hDW,hEq] at hClock
  have hSum' : (∑ k, γ k • (L k * Y * (L k)ᴴ)) = 0 := by
    ext a b
    simpa only [Matrix.sum_apply, partialTraceRight, hBlock] using congrFun (congrFun hClock a) b
  rw [hSum _ (fun k hk hl => by rw [show γ k = 0 from hSupp k hk hl, zero_smul]),
    hγ, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hSum'
  have hCov := sub_eq_zero.mp ((smul_eq_zero.mp hSum').resolve_left hx)
  have hLUnit (k : Bus B) : (L k)ᴴ * L k = 1 := by
    simp only [L, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      (ctx.hLA_unit k.1).1, (ctx.hLB_unit k.1).1, Matrix.one_kronecker_one]
  let A := (ctx.LA y.1)ᴴ * ctx.LA x.1
  let C := (ctx.LB y.1)ᴴ * ctx.LB x.1
  have hA : Aᴴ * A = 1 := by
    simp only [A, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ctx.LA y.1), (ctx.hLA_unit y.1).2, Matrix.one_mul, (ctx.hLA_unit x.1).1]
  have hC : Cᴴ * C = 1 := by
    simp only [C, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ctx.LB y.1), (ctx.hLB_unit y.1).2, Matrix.one_mul, (ctx.hLB_unit x.1).1]
  have hProd : A ⊗ₖ C = (L y)ᴴ * L x := by
    simp only [L,A,C, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  have hCom : Commute (A ⊗ₖ C) Y := by
    change (A ⊗ₖ C) * Y = Y * (A ⊗ₖ C)
    rw [hProd]
    calc
      _ = (L y)ᴴ * (L x * Y * (L x)ᴴ) * L x := by
        simp only [Matrix.mul_assoc, hLUnit x, Matrix.mul_one]
      _ = (L y)ᴴ * (L y * Y * (L y)ᴴ) * L x := by rw [hCov]
      _ = _ := by
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (L y)ᴴ (L y),
          hLUnit y, Matrix.one_mul]
  exact tilted_relative_clock_trace_ne ctx.ω lam hlo hSlice A C U V
    (temporal_relative_not_scalar ctx x.1 y.1 hOrder) hA hC hU hV hCom hZero

omit [Fintype B] [Nonempty B] in
private theorem rayOuter_coordinate (i : Bus B) :
    rayOuter (Pi.single i 1) (Pi.single i 1) = mediatorSupportProj {i} := by
  ext j k
  by_cases hj : j = i <;> by_cases hk : k = i
  · subst j; subst k
    simp [rayOuter,Matrix.vecMulVec_apply,mediatorSupportProj]
  · subst j
    simp [rayOuter,Matrix.vecMulVec_apply,mediatorSupportProj,hk,Ne.symm hk]
  · subst k
    simp [rayOuter,Matrix.vecMulVec_apply,mediatorSupportProj,hj]
  · simp [rayOuter,Matrix.vecMulVec_apply,mediatorSupportProj,hj,hk,Matrix.diagonal_apply]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem onSite_sub (P Q : CMatrix (Bus B) (Bus B)) :
    onSite (P - Q) = onSite P - onSite Q := by
  ext i j
  simp [onSite, Matrix.kroneckerMap_apply, mul_sub]

private theorem tiltedB_spectator_moves_to_singleton
    {ctx : QuantumContext B} (h : EquatorialTiltedMatchingContext ctx)
    (c : GraphComp h.H h.hermitian) (u v : Bus B)
    (hC : compSet h.H h.hermitian c = {u,v})
    (hOnly : ∀ i j, h.H i j ≠ 0 → (i = u ∧ j = v) ∨ (i = v ∧ j = u))
    (hOrder : u.1 ≠ v.1) (g : SiteGate B) (hg : localLiftA g ∈ ctx.swap.G)
    (i : Bus B) (hi : compSet h.H h.hermitian (compOf h.H h.hermitian i) = {i}) :
    ∃ m, g * siteSupport {i} * gᴴ = siteSupport {m} := by
  let Pᵢ := mediatorSupportProj ({i} : Finset (Bus B))
  let E := mediatorSupportProj ({u,v} : Finset (Bus B))
  have huv : u ≠ v := fun e => hOrder (congrArg Prod.fst e)
  have hL := localLiftA_unitary_left g (ctx.swap.hG_unit _ hg).1
  have hR := mul_eq_one_comm.mp hL
  have hAdj : localLiftA gᴴ ∈ ctx.swap.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact ctx.swap.hG_adj _ hg
  have hPC (f : SiteGate B) (hf : localLiftA f ∈ ctx.swap.G) :=
    r3_tilted_isPureChoiA ctx.swap h.H h.hermitian h.diagonal_zero h.nonzero (fun X => (swap_kernel ctx X).trans (h.kernel X))
      h.lamB h.hloB.le h.hhiB h.hloB.ne' h.sliceB f hf
  obtain ⟨P,hP,hPH,hPSq,hPTr,hPL⟩ := r3_pure_choi_component_projector ctx.swap h.H h.hermitian
    h.diagonal_zero h.nonzero (fun X => (swap_kernel ctx X).trans (h.kernel X)) g hg (hPC g hg) {i}
    (by rw [← hi]; exact cut_of_component h.hermitian _)
  change g * onSite Pᵢ * gᴴ = onSite P at hP
  simp only [Finset.card_singleton, Nat.cast_one] at hPTr
  obtain ⟨α,hαN,hα⟩ := trace_one_projector_eq_ray hPH hPSq hPTr
  obtain ⟨d,t,hStrict⟩ := hPL
  have hOff (x y : Bus B) (hxy : x ≠ y) (hx : α x ≠ 0) (hy : α y ≠ 0) :
      (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
    have he := congrFun (congrFun (hα.symm.trans hStrict) x) y
    simp only [Matrix.vecMulVec_apply,Pi.star_apply,Matrix.add_apply,
      Matrix.diagonal_apply_ne _ hxy,zero_add,Matrix.smul_apply,smul_eq_mul] at he
    apply hOnly
    intro hz
    rw [hz,mul_zero] at he
    exact mul_ne_zero hx (star_ne_zero.mpr hy) he
  by_cases hMono : ∀ x y, α x ≠ 0 → α y ≠ 0 → x = y
  · obtain ⟨m,hm⟩ : ∃ m, α m ≠ 0 := by
      by_contra! hz
      simp [hz] at hαN
    have hz (k : Bus B) (hk : k ≠ m) : α k = 0 := by
      by_contra hne
      exact hk (hMono k m hne hm)
    have hmN := hαN
    rw [Finset.sum_eq_single m] at hmN
    · refine ⟨m,hP.trans ?_⟩
      change onSite P = onSite (mediatorSupportProj {m})
      congr 1
      rw [hα]
      ext x y
      by_cases hx : x = m <;> by_cases hy : y = m
      · subst x; subst y
        simpa [Matrix.vecMulVec_apply, mediatorSupportProj,mul_comm (α m)] using hmN
      · subst x
        simp [Matrix.vecMulVec_apply,mediatorSupportProj,hy,Ne.symm hy,hz]
      · subst y
        simp [Matrix.vecMulVec_apply,mediatorSupportProj,hx,hz]
      · simp [Matrix.vecMulVec_apply,mediatorSupportProj,Matrix.diagonal_apply,hx,hy,hz]
    · intro k _ hk
      simp [hz k hk]
    · simp
  push_neg at hMono
  obtain ⟨x,y,hx,hy,hxy⟩ := hMono
  have hBoth : α u ≠ 0 ∧ α v ≠ 0 := by
    rcases hOff x y hxy hx hy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hx,hy⟩
    · exact ⟨hy,hx⟩
  have hSupp (k : Bus B) (hu : k ≠ u) (hv : k ≠ v) : α k = 0 := by
    by_contra hn
    rcases hOff k u hu hn hBoth.1 with hh | hh
    · exact hu hh.1
    · exact hv hh.1
  have hEP : E * P = P := by
    rw [hα]
    ext x y
    by_cases hx : x = u ∨ x = v
    · simp [E,mediatorSupportProj,Matrix.diagonal_mul,hx]
    · have hz := hSupp x (fun he => hx (Or.inl he)) (fun he => hx (Or.inr he))
      simp [E,mediatorSupportProj,Matrix.diagonal_mul,hx,Matrix.vecMulVec_apply,hz]
  have hEH : Eᴴ = E := by
    ext x y
    by_cases he : x = y
    · subst y
      by_cases hx : x = u ∨ x = v <;>
        simp [E,mediatorSupportProj,Matrix.conjTranspose_apply,hx]
    · simp [E,mediatorSupportProj,Matrix.conjTranspose_apply,he,Ne.symm he]
  have hPE : P * E = P := by
    simpa only [Matrix.conjTranspose_mul,hPH.eq,hEH] using congrArg Matrix.conjTranspose hEP
  have hESq : E * E = E := by
    dsimp only [E,mediatorSupportProj]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext k
    split <;> simp
  have hETr : E.trace = 2 := by
    have he := siteSupport_trace_card ({u,v} : Finset (Bus B))
    change (onSite E).trace = _ at he
    rw [onSite,trace_kronecker_eq, Finset.card_pair huv] at he
    have hTwo : (1 : CMatrix Qubit Qubit).trace = 2 := by simp
    rw [hTwo, Nat.cast_ofNat] at he
    apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
    simpa only [show (2 : ℂ) * 2 = 2 * 2 from rfl] using he
  let Q := E - P
  have hQH : Q.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub,hEH,hPH.eq]
  have hQSq : Q * Q = Q := by
    simp only [Q,Matrix.sub_mul,Matrix.mul_sub,hESq,hEP,hPE,hPSq,sub_self,sub_zero]
  have hQTr : Q.trace = 1 := by
    rw [Matrix.trace_sub,hETr,hPTr]
    norm_num
  obtain ⟨γ,hγN,hγ⟩ := trace_one_projector_eq_ray hQH hQSq hQTr
  have hγu : γ u ≠ 0 := by
    have he := congrFun (congrFun hγ u) v
    simp only [Q,E,Matrix.sub_apply,mediatorSupportProj,Matrix.diagonal_apply_ne _ huv,
      zero_sub,hα,Matrix.vecMulVec_apply,Pi.star_apply] at he
    intro hz
    rw [hz,zero_mul,neg_eq_zero] at he
    exact mul_ne_zero hBoth.1 (star_ne_zero.mpr hBoth.2) he
  obtain ⟨R,hRproj,hRH,hRSq,hRTr,_⟩ := r3_pure_choi_component_projector ctx.swap h.H h.hermitian
    h.diagonal_zero h.nonzero (fun X => (swap_kernel ctx X).trans (h.kernel X)) gᴴ hAdj (hPC _ hAdj) {u,v}
    (by rw [← hC]; exact cut_of_component h.hermitian c)
  simp only [Finset.card_pair huv, Nat.cast_ofNat, Matrix.conjTranspose_conjTranspose] at hRproj hRTr
  change gᴴ * onSite E * g = onSite R at hRproj
  have hPullP : gᴴ * onSite P * g = onSite Pᵢ := by
    rw [← hP]
    simp only [Matrix.mul_assoc,hL,Matrix.mul_one]
    rw [← Matrix.mul_assoc gᴴ g,hL,Matrix.one_mul]
  let F := R - Pᵢ
  have hF : gᴴ * onSite Q * g = onSite F := by
    change gᴴ * onSite (E - P) * g = onSite (R - Pᵢ)
    rw [onSite_sub,onSite_sub,Matrix.mul_sub,Matrix.sub_mul,hRproj,hPullP]
  have hQF : g * onSite F * gᴴ = onSite Q := by
    rw [← hF]
    simp only [Matrix.mul_assoc,hR,Matrix.mul_one]
    rw [← Matrix.mul_assoc g gᴴ,hR,Matrix.one_mul]
  have hFH : F.IsHermitian := by
    apply kron_one_left_injective
    have he := congrArg Matrix.conjTranspose hF
    have hOn : (onSite Q)ᴴ = onSite Q := by
      simp only [onSite, Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,hQH.eq]
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,hOn,← Matrix.mul_assoc,hF] at he
    simpa only [onSite,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one] using he.symm
  have hFSq : F * F = F := by
    apply kron_one_left_injective
    have he := conjugation_preserves_product gᴴ (onSite Q) (onSite Q)
      (by simpa only [Matrix.conjTranspose_conjTranspose] using hR)
    have hOn : onSite Q * onSite Q = onSite Q := by
      simp only [onSite,← Matrix.mul_kronecker_mul,Matrix.one_mul,hQSq]
    rw [hOn,Matrix.conjTranspose_conjTranspose,hF] at he
    simpa only [onSite,← Matrix.mul_kronecker_mul,Matrix.one_mul] using he
  have hiTr : Pᵢ.trace = 1 := by
    simp [Pᵢ,Matrix.trace,mediatorSupportProj]
  have hFTr : F.trace = 1 := by
    rw [Matrix.trace_sub,hRTr,hiTr]
    norm_num
  obtain ⟨β,hβN,hβ⟩ := trace_one_projector_eq_ray hFH hFSq hFTr
  let δ : Bus B → ℂ := Pi.single i 1
  have hδN : ∑ k, star (δ k) * δ k = 1 := by
    simp [δ,Pi.single_apply]
  have hδP : rayOuter δ δ = Pᵢ := rayOuter_coordinate i
  have hQP : Q * P = 0 := by
    change (E - P) * P = 0
    rw [Matrix.sub_mul,hEP,hPSq,sub_self]
  have hF₀ : onSite F * onSite Pᵢ = 0 := by
    have he := conjugation_preserves_product gᴴ (onSite Q) (onSite P)
      (by simpa only [Matrix.conjTranspose_conjTranspose] using hR)
    have hProd : onSite Q * onSite P = 0 := by
      simp only [onSite,← Matrix.mul_kronecker_mul,Matrix.one_mul,hQP,Matrix.kronecker_zero]
    rw [hProd,Matrix.conjTranspose_conjTranspose,Matrix.mul_zero,Matrix.zero_mul,
      hF,hPullP] at he
    exact he
  have hβi : β i = 0 := by
    have he := hF₀
    simp only [onSite,← Matrix.mul_kronecker_mul,Matrix.one_mul] at he
    have he := congrFun (congrFun he (0,i)) (0,i)
    simp only [Matrix.kroneckerMap_apply,Matrix.one_apply_eq,one_mul,Matrix.zero_apply] at he
    have hz : β i * star (β i) = 0 := by
      simpa [Pᵢ,mediatorSupportProj,Matrix.mul_diagonal,hβ,Matrix.vecMulVec_apply] using he
    by_contra hn
    exact mul_ne_zero hn (star_ne_zero.mpr hn) hz
  have hHi (k : Bus B) : h.H k i = 0 := by
    by_cases hk : k = i
    · subst k
      exact h.diagonal_zero i
    · exact (cut_of_component h.hermitian (compOf h.H h.hermitian i) k i).resolve_left
        (by simp [hi,hk])
  have hInvisible : InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T (rayOuter δ β) := by
    apply ((fun X => (swap_kernel ctx X).trans (h.kernel X)) _).mpr
    constructor
    · intro k
      by_cases hk : k = i
      · subst k; simp [rayOuter,Matrix.vecMulVec_apply,hβi]
      · simp [rayOuter,Matrix.vecMulVec_apply,δ,Pi.single_eq_of_ne hk]
    · simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,rayOuter,
        Matrix.vecMulVec_apply,Pi.star_apply]
      apply Finset.sum_eq_zero
      intro k _
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j = i
      · subst j; simp [hHi]
      · simp [δ,Pi.single_eq_of_ne hj]
  rw [← hδP,hα] at hP
  rw [hβ,hγ] at hQF
  obtain ⟨U,hU,hUForm⟩ := two_ray_transport_factor g hL δ α hδN hαN hP
  obtain ⟨V,hV,hVForm⟩ := two_ray_transport_factor g hL β γ hβN hγN hQF
  exact (mul_ne_zero hBoth.1 (star_ne_zero.mpr hγu)
    (tilted_clock_forbids_cross_order_ray_overlap ctx.swap h.lamB h.hloB h.sliceB
      g hg δ β α γ hδN hβN U V hU hV hUForm hVForm hInvisible u v hOrder
      (fun k hx hy => by simp [hSupp k hx hy]))).elim

private theorem tiltedB_spectator_preservation
    {ctx : QuantumContext B} (h : EquatorialTiltedMatchingContext ctx)
    (c : GraphComp h.H h.hermitian) (u v : Bus B)
    (hC : compSet h.H h.hermitian c = {u,v})
    (hOnly : ∀ i j, h.H i j ≠ 0 → (i = u ∧ j = v) ∨ (i = v ∧ j = u))
    (hOrder : u.1 ≠ v.1)
    (k : SiteGate B) (hk : localLiftA k ∈ ctx.swap.G) (hAct : ¬ HasDiagonalMediatorOrbit k)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.swap.G)
    (i : Bus B) (hi : compSet h.H h.hermitian (compOf h.H h.hermitian i) = {i}) :
    ∃ m, compSet h.H h.hermitian (compOf h.H h.hermitian m) = {m} ∧
      g * siteSupport {i} * gᴴ = siteSupport {m} := by
  obtain ⟨m,hm⟩ := tiltedB_spectator_moves_to_singleton h c u v hC hOnly hOrder g hg i hi
  have hkg : localLiftA (k * g) ∈ ctx.swap.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]
    exact ctx.swap.hG_mul _ hk _ hg
  obtain ⟨n,hn⟩ := tiltedB_spectator_moves_to_singleton h c u v hC hOnly hOrder
    (k * g) hkg i hi
  have hkn : k * siteSupport {m} * kᴴ = siteSupport {n} := by
    rw [← hm, ← hn, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hPC := r3_tilted_isPureChoiA ctx.swap h.H h.hermitian h.diagonal_zero h.nonzero (fun X => (swap_kernel ctx X).trans (h.kernel X))
    h.lamB h.hloB.le h.hhiB h.hloB.ne' h.sliceB k hk
  exact ⟨m,pureChoi_input_singleton_isolated h.hermitian h.small k
    (localLiftA_unitary_left k (ctx.swap.hG_unit _ hk).1) hPC hAct m n hkn,hm⟩

private theorem unique_edge_data {ctx : QuantumContext B} (h : EquatorialTiltedMatchingContext ctx)
    (hOne : h.edgeCount = 1) :
    ∃ (c : GraphComp h.H h.hermitian) (u v : Bus B), h.H u v ≠ 0 ∧
      compSet h.H h.hermitian c = {u,v} ∧
      ∀ i j, h.H i j ≠ 0 → (i = u ∧ j = v) ∨ (i = v ∧ j = u) := by
  let E := (Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
    (fun c => (compSet h.H h.hermitian c).card = 2)
  obtain ⟨c,hc⟩ := Finset.card_eq_one.mp hOne
  change E = {c} at hc
  have hTwo : (compSet h.H h.hermitian c).card = 2 :=
    (Finset.mem_filter.mp (show c ∈ E by rw [hc]; simp)).2
  rcases small_component_vertices h.H h.hermitian c (h.small c) with ⟨u,hu⟩ | ⟨u,v,huv,he,hC⟩
  · rw [hu,Finset.card_singleton] at hTwo
    omega
  refine ⟨c,u,v,he,hC,?_⟩
  intro i j hij
  have hne : i ≠ j := fun e => hij (e ▸ h.diagonal_zero i)
  have hEq : compOf h.H h.hermitian i = compOf h.H h.hermitian j :=
    (compOf_eq_iff h.H h.hermitian i j).mpr (Relation.ReflTransGen.single ⟨hne,hij⟩)
  let d := compOf h.H h.hermitian i
  have hi : i ∈ compSet h.H h.hermitian d := by simp [d,compSet]
  have hj : j ∈ compSet h.H h.hermitian d := by simp [d,compSet,← hEq]
  have hSub : ({i,j} : Finset (Bus B)) ⊆ compSet h.H h.hermitian d :=
    Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
  have hd : d ∈ E := by
    have hLow := Finset.card_le_card hSub
    rw [Finset.card_pair hne] at hLow
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_antisymm (h.small d) hLow⟩
  have hdc : d = c := by simpa [hc] using hd
  rw [hdc,hC] at hi hj
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
  rcases hi with h | h <;> rcases hj with hh | hh
  · exact (hne (h.trans hh.symm)).elim
  · exact Or.inl ⟨h,hh⟩
  · exact Or.inr ⟨h,hh⟩
  · exact (hne (h.trans hh.symm)).elim


private theorem edgeCount_pos {ctx : QuantumContext B} (h : EquatorialTiltedMatchingContext ctx) :
    0 < h.edgeCount := by
  obtain ⟨u,v,he⟩ : ∃ u v, h.H u v ≠ 0 := by
    by_contra! hz
    exact h.nonzero (Matrix.ext hz)
  have huv : u ≠ v := fun e => he (e ▸ h.diagonal_zero u)
  let c := compOf h.H h.hermitian u
  have hv : compOf h.H h.hermitian v = c :=
    ((compOf_eq_iff h.H h.hermitian u v).mpr (Relation.ReflTransGen.single ⟨huv,he⟩)).symm
  have hcu : u ∈ compSet h.H h.hermitian c := by simp [compSet,c]
  have hcv : v ∈ compSet h.H h.hermitian c := by simp [compSet,hv]
  have hPair : ({u,v} : Finset (Bus B)) = compSet h.H h.hermitian c := by
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hcu (Finset.singleton_subset_iff.mpr hcv))
    simpa only [Finset.card_pair huv] using h.small c
  exact Finset.card_pos.mpr ⟨c,by simp [← hPair,Finset.card_pair huv]⟩

private theorem outside_unique_edge_is_singleton
    {ctx : QuantumContext B} (h : EquatorialTiltedMatchingContext ctx)
    (c : GraphComp h.H h.hermitian) (u v i : Bus B) (hC : compSet h.H h.hermitian c = {u,v})
    (hOnly : ∀ k j, h.H k j ≠ 0 → (k = u ∧ j = v) ∨ (k = v ∧ j = u))
    (hi : i ∉ ({u,v} : Finset (Bus B))) :
    compSet h.H h.hermitian (compOf h.H h.hermitian i) = {i} := by
  let d := compOf h.H h.hermitian i
  have hm : i ∈ compSet h.H h.hermitian d := by simp [d,compSet]
  rcases small_component_vertices h.H h.hermitian d (h.small d) with ⟨j,hj⟩ |
    ⟨x,y,_,hxy,hD⟩
  · have he := Finset.mem_singleton.mp (hj ▸ hm)
    exact hj.trans (congrArg (fun k => ({k} : Finset (Bus B))) he.symm)
  · exfalso
    have hx : x ∈ compSet h.H h.hermitian c := by
      rcases hOnly x y hxy with ⟨hx,_⟩ | ⟨hx,_⟩ <;> simp [hC,hx]
    have hx' : x ∈ compSet h.H h.hermitian d := by simp [hD]
    exact hi (hC ▸ (((Finset.mem_filter.mp hx').2).symm.trans
      (Finset.mem_filter.mp hx).2) ▸ hm)

private theorem tiltedB_preserves_cross_order_edge
    {ctx : QuantumContext B} (h : EquatorialTiltedMatchingContext ctx)
    (c : GraphComp h.H h.hermitian) (u v : Bus B)
    (hC : compSet h.H h.hermitian c = {u,v})
    (hOnly : ∀ i j, h.H i j ≠ 0 → (i = u ∧ j = v) ∨ (i = v ∧ j = u))
    (hOrder : u.1 ≠ v.1)
    (k : SiteGate B) (hk : localLiftB k ∈ ctx.G) (hAct : ¬ HasDiagonalMediatorOrbit k)
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G) :
    PreservesSiteSupport g {u,v} := by
  have hAdj : localLiftA gᴴ ∈ ctx.swap.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact ctx.swap.hG_adj _ ((liftA_mem_swap_iff ctx _).mpr hg)
  apply preservesSiteSupport_of_columns
  intro i hi m hm a b
  obtain ⟨n,hn,hMove⟩ := tiltedB_spectator_preservation h c u v hC hOnly hOrder
    k ((liftA_mem_swap_iff ctx _).mpr hk) hAct gᴴ hAdj m
    (outside_unique_edge_is_singleton h c u v m hC hOnly hm)
  have huv : u ≠ v := fun e => hOrder (congrArg Prod.fst e)
  have hin : i ∉ ({n} : Finset (Bus B)) := by
    by_contra hIn
    have e := Finset.mem_singleton.mp hIn
    subst i
    have hnC : n ∈ compSet h.H h.hermitian c := hC.symm ▸ hi
    have hEq : compOf h.H h.hermitian n = c := (Finset.mem_filter.mp hnC).2
    have hCard : (compSet h.H h.hermitian c).card = 1 := by rw [← hEq,hn,Finset.card_singleton]
    rw [hC,Finset.card_pair huv] at hCard
    omega
  have hU := localLiftA_unitary_left gᴴ (ctx.swap.hG_unit _ hAdj).1
  have hInter : siteSupport {n} * gᴴ = gᴴ * siteSupport {m} := by
    rw [← hMove,Matrix.mul_assoc,hU,Matrix.mul_one]
  apply star_eq_zero.mp
  simpa only [Matrix.conjTranspose_apply] using support_intertwiner_entries
    gᴴ {m} {n} hInter b a i m (by simp [hin])

private theorem inactiveA_preserves_edge_of_active_tiltedB
    {ctx : QuantumContext B} (h : EquatorialTiltedMatchingContext ctx)
    {u v : Bus B} (huv : u ≠ v) (he : h.H u v ≠ 0)
    (hOnly : ∀ i j, h.H i j ≠ 0 → (i = u ∧ j = v) ∨ (i = v ∧ j = u))
    (k : SiteGate B) (hk : localLiftB k ∈ ctx.G) (hAct : ¬ HasDiagonalMediatorOrbit k)
    (hOff : ∀ g, localLiftA g ∈ ctx.G → HasDiagonalMediatorOrbit g)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) :
    PreservesSiteSupport g {u,v} := by
  rcases inactive_gate_classification ctx h.H h.hermitian h.diagonal_zero h.nonzero
    h.kernel u v huv hOnly hOff g hg with hMono | ⟨⟨F⟩⟩
  · obtain ⟨π,U,hU,hForm⟩ := monomial_columns_of_empty_split g
      (localLiftA_unitary_left g (ctx.hG_unit _ hg).1) hMono
    have hSwap : ctx.swap.swap = ctx := by cases ctx; rfl
    have hg' : localLiftB g ∈ ctx.swap.G :=
      (liftA_mem_swap_iff ctx.swap g).mp (by simpa only [hSwap] using hg)
    have hit := r3_opposite_monomial_preserves_active_edges ctx.swap h.H h.hermitian
      h.diagonal_zero h.nonzero (fun X => (swap_kernel ctx X).trans (h.kernel X))
      h.lamB h.hloB h.hhiB h.sliceB k g ((liftA_mem_swap_iff ctx k).mpr hk) hg' hAct
      π U hU hForm (π.symm u) (π.symm v) (by simpa only [Equiv.apply_symm_apply])
    have hPair : ∀ i ∈ ({u,v} : Finset (Bus B)), π i ∈ ({u,v} : Finset (Bus B)) := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi ⊢
      have move (a b : Bus B) (h : π.symm a = b) : π b = a :=
        (congrArg π h).symm.trans (π.apply_symm_apply a)
      rcases hOnly _ _ hit with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
      · rcases hi with hi | hi
        · exact Or.inl (hi.symm ▸ move u u h₀)
        · exact Or.inr (hi.symm ▸ move v v h₁)
      · rcases hi with hi | hi
        · exact Or.inr (hi.symm ▸ move v u h₁)
        · exact Or.inl (hi.symm ▸ move u v h₀)
    apply preservesSiteSupport_of_columns
    intro i hi m hm a b
    rw [hForm,if_neg (fun e : m = π i => hm (e.symm ▸ hPair i hi))]
  · obtain ⟨F, _⟩ := F
    exact UniformEdge.supported F

private theorem cross_order_terminal_contradiction
    {ctx : QuantumContext B} (h : EquatorialTiltedMatchingContext ctx)
    (u v : Bus B) (he : h.H u v ≠ 0) (hOrder : u.1 ≠ v.1)
    (A : CMatrix Path Path) (f : Bus B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      A ⊗ₖ Matrix.diagonal f)
    (hFix : ∀ i j : Bus B, i ∉ ({u,v} : Finset (Bus B)) → j ∈ ({u,v} : Finset (Bus B)) →
      ∀ p q : Path, ctx.T (p,i) (q,j) = 0) : False := by
  have huv : u ≠ v := fun e => hOrder (congrArg Prod.fst e)
  let X : CMatrix (Bus B) (Bus B) := Matrix.single v u 1
  let F (i : Bus B) := (compressedEffect ctx.ω.matrix ctx.T i * X).trace
  let s (i : Bus B) : ℂ := if i.1 = 0 then 1 else -1
  have hZero (i : Bus B) (hi : i ∉ ({u,v} : Finset (Bus B))) : F i = 0 := by
    have hz : mediatorEntry ctx.T i v = 0 := by
      ext p q
      exact hFix i v hi (by simp) p q
    simp only [F,X,population_of_matrix_unit,hz,Matrix.zero_mul,Matrix.trace_zero]
  have hSum : ∑ i, F i = 0 := by
    simp only [F,← Matrix.trace_sum,← Matrix.sum_mul]
    rw [sum_compressedEffect_univ ctx.ω.matrix ctx.ω.trace_one ctx.T
      (ctx.hG_unit _ ctx.hT_mem).1,Matrix.one_mul]
    exact Matrix.trace_single_eq_of_ne v u 1 huv.symm
  have hSgn : ∑ i, s i * F i = 0 := by
    rw [show (∑ i, s i * F i) = _ from terminal_population_contrast ctx A f hCompare X]
    simp [X,Matrix.trace_mul_single,Matrix.diagonal_apply_ne _ huv]
  have hPair (G : Bus B → ℂ) (hG : ∀ i ∉ ({u,v} : Finset (Bus B)), G i = 0) :
      ∑ i, G i = G u + G v := by
    rw [← Finset.sum_subset (Finset.subset_univ ({u,v} : Finset (Bus B)))
      (fun i _ hi => hG i hi),Finset.sum_pair huv]
  rw [hPair F hZero] at hSum
  rw [hPair _ (fun i hi => by rw [hZero i hi,mul_zero])] at hSgn
  have hDiff : s u - s v ≠ 0 := by
    have hBit (i : Qubit) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hBit u.1 with hu | hu <;> rcases hBit v.1 with hv | hv
    · exact (hOrder (hu.trans hv.symm)).elim
    · norm_num [s,hu,hv]
    · norm_num [s,hu,hv]
    · exact (hOrder (hu.trans hv.symm)).elim
  have hU : F u = 0 := (mul_eq_zero.mp (show (s u - s v) * F u = 0 by
    linear_combination hSgn - s v * hSum)).resolve_left hDiff
  have hV : F v = 0 := by simpa only [hU,zero_add] using hSum
  have hK : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
    refine ⟨fun i => ?_,fun c => ?_⟩
    · by_cases hi : i ∈ ({u,v} : Finset (Bus B))
      · rcases (by simpa using hi : i = u ∨ i = v) with rfl | rfl
        · exact hU
        · exact hV
      · exact hZero i hi
    · simp [X,Matrix.trace_mul_single,orderProj,Matrix.diagonal_apply_ne _ huv]
  exact he (by simpa [X,Matrix.trace_mul_single] using ((h.kernel X).mp hK).2)

private theorem cross_order_one_edge_impossible
    {ctx : QuantumContext B} (h : EquatorialTiltedMatchingContext ctx)
    (c : GraphComp h.H h.hermitian) (u v : Bus B)
    (he : h.H u v ≠ 0) (hC : compSet h.H h.hermitian c = {u,v})
    (hOnly : ∀ i j, h.H i j ≠ 0 → (i = u ∧ j = v) ∨ (i = v ∧ j = u))
    (hOrder : u.1 ≠ v.1)
    (hA : ∀ g, localLiftA g ∈ ctx.G → HasDiagonalMediatorOrbit g)
    (k : SiteGate B) (hk : localLiftB k ∈ ctx.G) (hAct : ¬ HasDiagonalMediatorOrbit k)
    (word : List (LocalLetter B)) (hT : localCircuit word = ctx.T)
    (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (A : CMatrix Path Path) (f : Bus B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      A ⊗ₖ Matrix.diagonal f) : False := by
  apply cross_order_terminal_contradiction h u v he hOrder A f hCompare
  rw [← hT]
  let S := ({u,v} : Finset (Bus B))
  have hLetter : ∀ l ∈ word, ∀ i j : Bus B, i ∉ S → j ∈ S →
      ∀ p q : Path, l.toMatrix (p,i) (q,j) = 0 := by
    intro l hl i j hi hj p q
    have hm := hWord l hl
    cases l with
    | siteA g =>
      have hG := inactiveA_preserves_edge_of_active_tiltedB h
        (fun e => hOrder (congrArg Prod.fst e)) he hOnly k hk hAct hA g hm
      rw [LocalLetter.toMatrix,HeadlineShadowGQFTExclusion.localLiftA_apply,
        PreservesSiteSupport.zero hG j i hj hi]
      exact mul_zero _
    | siteB g =>
      have hG := tiltedB_preserves_cross_order_edge h c u v hC hOnly hOrder k hk hAct g hm
      rw [LocalLetter.toMatrix,HeadlineShadowGQFTExclusion.localLiftB_apply,
        PreservesSiteSupport.zero hG j i hj hi]
      exact mul_zero _
  clear hT hWord hCompare
  induction word with
  | nil =>
    intro i j hi hj p q
    exact Matrix.one_apply_ne (fun e => by
      have hij : i = j := congrArg Prod.snd e
      exact hi (hij.symm ▸ hj))
  | cons l w ih =>
    intro i j hi hj p q
    rw [localCircuit,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : x.2 ∈ S
    · rw [ih (fun a ha => hLetter a (List.mem_cons_of_mem _ ha)) i x.2 hi hx p x.1,zero_mul]
    · rw [hLetter l (by simp) x.2 j hx hj x.1 q,mul_zero]

/-- The inactive-equatorial alphabet excludes literal positive GIE on every
finite bus when every matching edge crosses the two physical orders. -/
theorem quantum_model_r3_equatorial_tilted_le2_inactive_equatorial_cross_order_not_gie
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hBranch : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (ctx : QuantumContext (Fin rest)),
        ctx.ω = m.point.matter → ctx.T = reindexedCircuit m e m.core.word →
        ∃ h : EquatorialTiltedMatchingContext ctx,
          (∀ g, localLiftA g ∈ ctx.G → HasDiagonalMediatorOrbit g) ∧
          (∀ i j, h.H i j ≠ 0 → i.1 ≠ j.1)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest,hrest,e,ctx,word,hOrder,hω,hWord,hT,hCirc,hOut⟩ :=
    quantum_model_to_context_with_native_layout kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨h,hA,hCross⟩ := hBranch rest hrest e ctx hω hCirc
  by_cases hCount : 2 ≤ h.edgeCount
  · exact (no_terminal_of_inactive_equatorial_ge2 h hCount hA word hT hWord).elim
  by_cases hActive : ∃ g, localLiftB g ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit g
  · obtain ⟨k,hk,hAct⟩ := hActive
    have hPos := edgeCount_pos h
    obtain ⟨c,u,v,he,hC,hOnly⟩ := unique_edge_data h (by omega)
    obtain ⟨K,f,_,_,_,_,_,hCompare⟩ :=
      ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hOrder ctx hω hCirc
    exact (cross_order_one_edge_impossible h c u v he hC hOnly (hCross u v he)
      hA k hk hAct word hT hWord (K * ctx.ω.matrix) f hCompare).elim
  · apply not_gie_of_ppt_return m
    rw [← hOut,← hT]
    exact r3_le2_full_word_ppt_of_inactive_sites ctx h.H h.hermitian h.diagonal_zero h.nonzero
      h.kernel h.small ((h.sliceA _).mpr (by simp)) ((h.sliceA _).mpr (by simp))
      ((h.sliceB _).mpr (by simp)) ((h.sliceB _).mpr (by simp)) hA
      (fun g hg => by by_contra hn; exact hActive ⟨g,hg,hn⟩) word hWord
      _ (m.point.mediator.reindex e).positive

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchCloseAll

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchCloseAll

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full HeadlineShadowGQuantumB2R3PureChoi
open HeadlineShadowGQuantumB2R3Le2Close HeadlineShadowGQuantumB2R3Le2Master
open HeadlineShadowGQuantumB2R3Le2FinishAll HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2R3G16AndLe2
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private rayOuter rayOuter_adj rayOuter_product onSite two_ray_transport_factor from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2FinishAll
open private trace_tensor_slice siteSupport cut_of_component support_intertwiner_entries
  kron_one_left_injective from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master
open private trace_mul_partialTraceRight from SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open private swap_kernel liftA_mem_swap_iff small_component_vertices from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private mul_qubit_right_apply siteA_ray_columns_of_diagonal_orbit from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close
open private commute_pauli_tensor_one_eq_r3 from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3PureChoi

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

set_option maxHeartbeats 1500000

private abbrev QMat := CMatrix Qubit Qubit
private abbrev Ray (B : Type) := Bus B → ℂ
private abbrev Gate (B : Type) := CMatrix (Whole (Bus B)) (Whole (Bus B))

/-- Ray transport uses pure Choi matter orbits and the two nonzero slice
normals. Tilt is one way to obtain the pure Choi property. -/
private structure MatchingRayData (ctx : QuantumContext B) where
  H : CMatrix (Bus B) (Bus B)
  hermitian : H.IsHermitian
  diagonal_zero : ∀ i, H i i = 0
  nonzero : H ≠ 0
  small : ∀ c, (compSet H hermitian c).card ≤ 2
  kernel : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
    (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0
  lamA : ℝ
  lamB : ℝ
  hneA : lamA ≠ 0
  hneB : lamB ≠ 0
  sliceA : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
    Y 0 0 + (lamA : ℂ) * Y 1 1 = 0
  sliceB : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
    Y 0 0 + (lamB : ℂ) * Y 1 1 = 0
  pureA : ∀ g, localLiftA g ∈ ctx.G → IsPureChoiA H g
  pureB : ∀ g, localLiftA g ∈ ctx.swap.G → IsPureChoiA H g

private def MatchingRayData.swap {ctx : QuantumContext B} (h : MatchingRayData ctx) :
    MatchingRayData ctx.swap where
  H := h.H
  hermitian := h.hermitian
  diagonal_zero := h.diagonal_zero
  nonzero := h.nonzero
  small := h.small
  kernel X := (swap_kernel ctx X).trans (h.kernel X)
  lamA := h.lamB
  lamB := h.lamA
  hneA := h.hneB
  hneB := h.hneA
  sliceA := h.sliceB
  sliceB := h.sliceA
  pureA := h.pureB
  pureB := h.pureA

omit [Nonempty B] in
private theorem pureChoi_of_diagonal_orbit (H : CMatrix (Bus B) (Bus B))
    (g : SiteGate B) (hg : HasDiagonalMediatorOrbit g) : IsPureChoiA H g := by
  intro O a b
  let A := gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g
  refine ⟨fun i => A (a,i) (b,i),0,?_⟩
  ext i j
  by_cases hij : i = j
  · subst j
    simp [A]
  · simp [A,hg O a b i j hij,Matrix.diagonal_apply_ne _ hij]

private def matchingRayDataOfInactiveA {ctx : QuantumContext B}
    (h : EquatorialTiltedMatchingContext ctx)
    (hA : ∀ g, localLiftA g ∈ ctx.G → HasDiagonalMediatorOrbit g) : MatchingRayData ctx where
  H := h.H
  hermitian := h.hermitian
  diagonal_zero := h.diagonal_zero
  nonzero := h.nonzero
  small := h.small
  kernel := h.kernel
  lamA := -1
  lamB := h.lamB
  hneA := by norm_num
  hneB := h.hhiB.ne
  sliceA Y := by rw [h.sliceA]; simp [← sub_eq_add_neg,sub_eq_zero]
  sliceB := h.sliceB
  pureA g hg := pureChoi_of_diagonal_orbit h.H g (hA g hg)
  pureB g hg := r3_tilted_isPureChoiA ctx.swap h.H h.hermitian h.diagonal_zero h.nonzero
    (fun X => (swap_kernel ctx X).trans (h.kernel X))
    h.lamB h.hloB.le h.hhiB h.hloB.ne' h.sliceB g hg

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private def rayIn (P : Type*) [DecidableEq P] (x : Ray B) :
    CMatrix (P × Bus B) P := fun a b => if a.1 = b then x a.2 else 0

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem rayIn_sandwich {P : Type*} [Fintype P] [DecidableEq P]
    (x y : Ray B) (τ : CMatrix P P) :
    rayIn P x * τ * (rayIn P y)ᴴ = τ ⊗ₖ rayOuter x y := by
  have h (p q : P) (i : Bus B) : (rayIn P x * τ) (p,i) q = x i * τ p q := by
    simp [rayIn,Matrix.mul_apply,ite_mul]
  ext ⟨p,i⟩ ⟨q,j⟩
  simp only [Matrix.mul_apply,h,Matrix.conjTranspose_apply,rayIn,
    apply_ite (star : ℂ → ℂ),star_zero,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true,
    Matrix.kroneckerMap_apply,Matrix.vecMulVec_apply,Pi.star_apply,rayOuter]
  ring

set_option maxHeartbeats 1600000 in
omit [Nonempty B] in
private theorem siteA_ray_contraction (g : SiteGate B) (u v : Ray B) (O E : QMat) :
    (rayIn Path v)ᴴ *
        ((localLiftA g)ᴴ * ((O ⊗ₖ E) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA g) *
        rayIn Path u =
      ((rayIn Qubit v)ᴴ * (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) *
           rayIn Qubit u) ⊗ₖ E := by
  let e : Whole (Bus B) ≃ Qubit × (Qubit × Bus B) := agLayout
  let f : Path ≃ Qubit × Qubit := Equiv.prodComm _ _
  have hE : ((O ⊗ₖ E) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      (E ⊗ₖ (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))).submatrix e e := by
    ext ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
    change O a c * E b d * (1 : CMatrix (Bus B) (Bus B)) i j =
      E b d * (O a c * (1 : CMatrix (Bus B) (Bus B)) i j)
    ring
  have hMid : (localLiftA g)ᴴ * ((O ⊗ₖ E) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA g =
      (E ⊗ₖ (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g)).submatrix e e := by
    rw [HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,hE]
    change (Matrix.submatrix ((1 : QMat) ⊗ₖ gᴴ) e e) *
      ((E ⊗ₖ (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))).submatrix e e) *
      ((1 : QMat) ⊗ₖ g).submatrix e e = _
    rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  have hR (w : Ray B) : rayIn Path w =
      ((1 : QMat) ⊗ₖ rayIn Qubit w).submatrix e f := by
    ext ⟨⟨a,b⟩,i⟩ ⟨c,d⟩
    by_cases h : b = d <;> simp [e,f,agLayout,rayIn,Matrix.kroneckerMap_apply,
      Matrix.submatrix_apply,Prod.mk.injEq,h]
  rw [hMid,hR v,hR u,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [f,Equiv.prodComm_apply,Prod.swap_prod_mk,Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply,mul_comm]

private theorem transported_ray_annihilation
    (ctx : QuantumContext B)
    (W : Gate B) (hW : W ∈ ctx.G) (x y u v : Ray B)
    (hInvisible : InQuantumShadowKernel ctx.ω.matrix ctx.T (rayOuter x y))
    (A C P Q : QMat)
    (hP : Pᴴ * P = 1) (hQ : Qᴴ * Q = 1)
    (hu : W * rayIn Path x = rayIn Path u * (A ⊗ₖ P))
    (hv : W * rayIn Path y = rayIn Path v * (C ⊗ₖ Q))
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (O : QMat)
    (Y : QMat) (hY : Y ∈ sliceSubspaceA_r3 ctx.ω.matrix) :
    (Cᴴ * ((rayIn Qubit v)ᴴ *
      (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) * rayIn Qubit u) * A * Y).trace = 0 := by
  let K := (rayIn Qubit v)ᴴ * (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) * rayIn Qubit u
  let G := localLiftA g
  let U := G * rayIn Path u * (A ⊗ₖ P)
  let V := G * rayIn Path v * (C ⊗ₖ Q)
  have ha := (ctx.hAnn (G * W) (ctx.hG_mul _ hg _ hW) _ hInvisible).1
  have hRep : (G * W) * (ctx.ω.matrix ⊗ₖ rayOuter x y) * (G * W)ᴴ =
      U * ctx.ω.matrix * Vᴴ := by
    rw [← rayIn_sandwich]
    dsimp only [U,V]
    calc
      _ = ((G * W) * rayIn Path x) * ctx.ω.matrix * ((G * W) * rayIn Path y)ᴴ := by
        simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
      _ = _ := by rw [Matrix.mul_assoc G W,Matrix.mul_assoc G W,hu,hv,
        ← Matrix.mul_assoc,← Matrix.mul_assoc]
  rw [hRep] at ha
  obtain ⟨L,rfl⟩ := hY
  let S := Q * L * Pᴴ
  have hs : Qᴴ * S * P = L := by
    calc _ = (Qᴴ * Q) * L * (Pᴴ * P) := by simp only [S,Matrix.mul_assoc]
         _ = _ := by rw [hQ,hP,Matrix.one_mul,Matrix.mul_one]
  let Z := (O ⊗ₖ S) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))
  have ht : (Z * (U * ctx.ω.matrix * Vᴴ)).trace = 0 := by
    change (((O ⊗ₖ S) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (U * ctx.ω.matrix * Vᴴ)).trace = 0
    rw [← trace_mul_partialTraceRight,ha,Matrix.mul_zero,Matrix.trace_zero]
  have he : Vᴴ * Z * U = (Cᴴ * K * A) ⊗ₖ L := by
    calc
      _ = (C ⊗ₖ Q)ᴴ *
          ((rayIn Path v)ᴴ * (Gᴴ * Z * G) * rayIn Path u) * (A ⊗ₖ P) := by
        simp only [U,V,Matrix.conjTranspose_mul,Matrix.mul_assoc]
      _ = _ := by
        rw [siteA_ray_contraction,Matrix.conjTranspose_kronecker,
          ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,hs]
  have ht' : (ctx.ω.matrix * (Vᴴ * Z * U)).trace = 0 := by
    calc
      _ = (ctx.ω.matrix * Vᴴ * (Z * U)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Z * U) * (ctx.ω.matrix * Vᴴ)).trace := Matrix.trace_mul_comm _ _
      _ = 0 := by simpa only [Matrix.mul_assoc] using ht
  rw [he,trace_tensor_slice] at ht'
  exact ht'

private abbrev siteHeisenberg (g : SiteGate B) (O : QMat) :=
  gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g

set_option maxHeartbeats 1600000 in
private theorem edge_heisenberg_controls
    (ctx : QuantumContext B) (h : MatchingRayData ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (c : GraphComp h.H h.hermitian) (i j : Bus B)
    (hij : i ≠ j) (he : h.H i j ≠ 0) (hc : compSet h.H h.hermitian c = {i,j}) :
    let C := {k : Bus B // compOf h.H h.hermitian k = c}
    ∃ (P : CMatrix C C) (U V : QMat), Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧
      ∀ (O : QMat) (a b : Qubit) (x y : C),
        siteHeisenberg g O (a,x.val) (b,y.val) =
          (Uᴴ * O * U) a b * P x y + (Vᴴ * O * V) a b * (1 - P) x y := by
  let M := Bus B
  let C := {k : M // compOf h.H h.hermitian k = c}
  have hi : compOf h.H h.hermitian i = c :=
    (Finset.mem_filter.mp (show i ∈ compSet h.H h.hermitian c by simp [hc])).2
  have hj : compOf h.H h.hermitian j = c :=
    (Finset.mem_filter.mp (show j ∈ compSet h.H h.hermitian c by simp [hc])).2
  have hCases (x : C) : x.val = i ∨ x.val = j := by
    have hx : x.val ∈ compSet h.H h.hermitian c :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.property⟩
    simpa [hc] using hx
  have hPC := h.pureA g hg
  have hU := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  by_cases hAct : HasDiagonalMediatorOrbit g
  · choose r A hr _ hAl _ hEntry using
      siteA_ray_columns_of_diagonal_orbit ctx h.H h.hermitian h.diagonal_zero h.nonzero h.kernel g hg hAct
    let R : CMatrix C C := Matrix.single ⟨i,hi⟩ ⟨i,hi⟩ 1
    have hDiag (O : QMat) (a b : Qubit) (x : M) :
        siteHeisenberg g O (a,x) (b,x) = ((A x)ᴴ * O * A x) a b := by
      have hOG (a' : Qubit) (m : M) :
          ((O ⊗ₖ (1 : CMatrix M M)) * g) (a',m) (b,x) =
            (O * A x) a' b * r x m := by
        rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.mul_apply]
        simp only [Matrix.kroneckerMap_apply,Matrix.one_apply,hEntry,Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [mul_ite,mul_zero,mul_one]
        rw [Finset.sum_eq_single m]
        · simp [mul_assoc]
        · intro k _ hk
          simp [Ne.symm hk]
        · simp
      unfold siteHeisenberg
      rw [Matrix.mul_assoc,Matrix.mul_apply,Fintype.sum_prod_type]
      have hRight : ((A x)ᴴ * O * A x) a b =
          ∑ t : Qubit, star (A x t a) * (O * A x) t b := by
        rw [Matrix.mul_assoc,Matrix.mul_apply]
        rfl
      rw [hRight]
      simp only [Matrix.conjTranspose_apply,hOG,hEntry,star_mul']
      refine Finset.sum_congr rfl fun t _ => ?_
      calc
        _ = (star (A x t a) * ∑ m, star (r x m) * r x m) *
            (O * A x) t b := by
          simp only [Finset.mul_sum,Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          ring
        _ = _ := by rw [hr x,mul_one]
    refine ⟨R,A i,A j,hAl i,hAl j,?_⟩
    intro O a b x y
    by_cases hxy : x = y
    · subst y
      rw [hDiag,Matrix.sub_apply,Matrix.one_apply_eq]
      rcases hCases x with hx | hx
      · have hx' : x = ⟨i,hi⟩ := Subtype.ext hx
        subst x
        simp [R]
      · have hne : x ≠ ⟨i,hi⟩ := fun e => hij ((congrArg Subtype.val e).symm.trans hx)
        have hR : R x x = 0 := by
          change Matrix.single (⟨i,hi⟩ : C) ⟨i,hi⟩ (1 : ℂ) x x = 0
          rw [Matrix.single_apply_of_row_ne (Ne.symm hne)]
        rw [hx,hR]
        simp
    · have hz : siteHeisenberg g O (a,x.val) (b,y.val) = 0 :=
        hAct O a b x.val y.val (fun e => hxy (Subtype.ext e))
      rw [hz,Matrix.sub_apply,Matrix.one_apply_ne hxy]
      have hR : R x y = 0 := by
        simp only [R,Matrix.single_apply]
        split
        · rename_i hh
          exact (hxy (hh.1.symm.trans hh.2)).elim
        · rfl
      simp [hR]
  · obtain ⟨U,hUL,hUR,hComp⟩ := r3_isPureChoiA_to_compPureChoi h.H h.hermitian
      h.diagonal_zero h.nonzero g hU (mul_eq_one_comm.mp hU) hPC
      (by
        by_contra! hn
        exact hAct hn)
    let gR := g * (U ⊗ₖ (1 : CMatrix M M))
    have hgRL : gRᴴ * gR = 1 := by
      simp only [gR,Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one,Matrix.mul_assoc]
      rw [← Matrix.mul_assoc gᴴ g,hU,Matrix.one_mul,← Matrix.mul_kronecker_mul,
        hUL,Matrix.one_mul,Matrix.one_kronecker_one]
    let F := r3BlockFamily_of_isPureChoiA h.H h.hermitian h.diagonal_zero h.nonzero gR hgRL
      (mul_eq_one_comm.mp hgRL) (isPureChoiA_right_mul_qubit h.H g hPC U)
    change IsR3CompPureChoiFamily F.1 at hComp
    obtain ⟨f,δ,_,_,Ap,Am,hAp,_,hAm,_,_,hRep⟩ :=
      r3_compPureChoi_two_projector_data F.1 gR hgRL (mul_eq_one_comm.mp hgRL)
        F.2.1 F.2.2.1 F.2.2.2 hComp c i j hi hj he
    let G : CMatrix C C := ((δ : ℂ)⁻¹) • (restrictH h.H h.hermitian c +
      Matrix.diagonal (fun k => (f k : ℂ)))
    let P := (1 / 2 : ℂ) • (1 + G)
    let Q := (1 / 2 : ℂ) • (1 - G)
    have hQ : Q = 1 - P := by
      ext x y
      simp only [Q,P,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul]
      ring
    let A := Ap * Uᴴ
    let D := Am * Uᴴ
    have hProd (K : QMat) (hK : Kᴴ * K = 1) : (K * Uᴴ)ᴴ * (K * Uᴴ) = 1 := by
      rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
        ← Matrix.mul_assoc Kᴴ K,hK,Matrix.one_mul,hUR]
    refine ⟨P,A,D,hProd _ hAp,hProd _ hAm,?_⟩
    intro O a b x y
    have hBack : gR * (Uᴴ ⊗ₖ (1 : CMatrix M M)) = g := by
      simp only [gR,Matrix.mul_assoc,← Matrix.mul_kronecker_mul,hUR,
        Matrix.one_kronecker_one,Matrix.mul_one]
    have hRestore : siteHeisenberg g O =
        (U ⊗ₖ (1 : CMatrix M M)) * siteHeisenberg gR O * (Uᴴ ⊗ₖ (1 : CMatrix M M)) := by
      unfold siteHeisenberg
      conv_lhs => rw [← hBack]
      simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_one,Matrix.mul_assoc]
    have hSand (K : SiteGate B) :
        ((U ⊗ₖ (1 : CMatrix M M)) * K * (Uᴴ ⊗ₖ (1 : CMatrix M M))) (a,x.val) (b,y.val) =
          ∑ r : Qubit, ∑ t : Qubit, U a r * K (r,x.val) (t,y.val) * Uᴴ t b := by
      rw [Matrix.mul_assoc,Matrix.mul_apply,Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Matrix.kroneckerMap_apply,Matrix.one_apply,mul_ite,mul_one,mul_zero,
        ite_mul,zero_mul]
      rw [Finset.sum_eq_single x.val]
      · simp only [if_true]
        rw [mul_qubit_right_apply K Uᴴ r b x.val y.val, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
      · intro k _ hk
        simp [Ne.symm hk]
      · simp
    rw [hRestore,hSand]
    have he' (r t : Qubit) : siteHeisenberg gR O (r,x.val) (t,y.val) =
        (Apᴴ * O * Ap) r t * P x y + (Amᴴ * O * Am) r t * Q x y :=
      hRep O r t x y
    simp only [he', ← hQ, A,D,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    ring

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private abbrev rayCoord {M : Type*} [DecidableEq M] (i : M) : M → ℂ := Pi.single i 1

omit [DecidableEq B] [Nonempty B] in
private abbrev rayPairing (v u : Ray B) : ℂ := ∑ k, star (v k) * u k

omit [DecidableEq B] [Nonempty B] in
private theorem rayIn_inner {P : Type*} [Fintype P] [DecidableEq P] (v u : Ray B) :
    (rayIn P v)ᴴ * rayIn P u = rayPairing v u • (1 : CMatrix P P) := by
  ext p q
  rw [Matrix.mul_apply,Fintype.sum_prod_type (f := fun k : P × Bus B =>
    ((rayIn P v)ᴴ) p k * rayIn P u k q),Finset.sum_eq_single p]
  · by_cases he : p = q
    · subst q
      simp [rayIn]
      rfl
    · simp [rayIn,he,Matrix.one_apply_ne he]
  · intro k _ hk
    exact Finset.sum_eq_zero fun i _ => by simp [rayIn,hk]
  · simp

omit [DecidableEq B] [Nonempty B] in
private theorem rayIn_heisenberg_entry (K : SiteGate B) (u v : Ray B) (a b : Qubit) :
    ((rayIn Qubit v)ᴴ * K * rayIn Qubit u) a b =
      ∑ j, ∑ i, star (v i) * K (a,i) (b,j) * u j := by
  have hL (t : Qubit) (j : Bus B) :
      ((rayIn Qubit v)ᴴ * K) a (t,j) = ∑ i, star (v i) * K (a,i) (t,j) := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type (f := fun k : Qubit × Bus B =>
      (rayIn Qubit v)ᴴ a k * K k (t,j)),Finset.sum_eq_single a]
    · simp [rayIn]
    · intro t' _ ht
      exact Finset.sum_eq_zero fun i _ => by simp [rayIn,ht]
    · simp
  rw [Matrix.mul_apply,Fintype.sum_prod_type (f := fun k : Qubit × Bus B =>
    ((rayIn Qubit v)ᴴ * K) a k * rayIn Qubit u k b),Finset.sum_eq_single b]
  · simp only [hL,rayIn,if_true,Finset.sum_mul]
  · intro t _ ht
    exact Finset.sum_eq_zero fun i _ => by simp [rayIn,ht]
  · simp

set_option maxHeartbeats 1300000 in
private theorem edge_cross_probe_conjugations (ctx : QuantumContext B) (h : MatchingRayData ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (c : GraphComp h.H h.hermitian) (i j : Bus B) (hij : i ≠ j) (he : h.H i j ≠ 0)
    (hc : compSet h.H h.hermitian c = {i,j})
    (u v : Ray B) (hu : ∀ k, u k ≠ 0 → compOf h.H h.hermitian k = c)
    (hv : ∀ k, v k ≠ 0 → compOf h.H h.hermitian k = c) (hOrth : rayPairing v u = 0) :
    ∃ (z : ℂ) (U V : QMat), Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧
      ∀ O : QMat, (rayIn Qubit v)ᴴ * siteHeisenberg g O * rayIn Qubit u =
        z • (Uᴴ * O * U - Vᴴ * O * V) := by
  let C := {k : Bus B // compOf h.H h.hermitian k = c}
  obtain ⟨P,U,V,hU,hV,hRep⟩ := edge_heisenberg_controls ctx h g hg c i j hij he hc
  let u' (k : C) := u k.val
  let v' (k : C) := v k.val
  let r (K : CMatrix C C) := ∑ x : C, ∑ y : C, star (v' x) * K x y * u' y
  have hLift (f : Bus B → ℂ) (hf : ∀ k, f k ≠ 0 → compOf h.H h.hermitian k = c) :
      ∑ k, f k = ∑ k : C, f k.val := by
    conv_lhs => rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun k => compOf h.H h.hermitian k = c) (f := f)]
    rw [show (∑ k ∈ Finset.univ.filter (fun k => ¬ compOf h.H h.hermitian k = c), f k) = 0 by
      exact Finset.sum_eq_zero fun k hk => by
        by_contra hn
        exact (Finset.mem_filter.mp hk).2 (hf k hn), add_zero]
    let S := (Finset.univ : Finset (Bus B)).filter (fun k => compOf h.H h.hermitian k = c)
    classical
    simpa only [S] using (Finset.sum_subtype S (p := fun k : Bus B => compOf h.H h.hermitian k = c)
      (by simp [S]) f)
  have hr : r 1 = 0 := by
    calc
      _ = ∑ k : C, star (v k.val) * u k.val := by
        apply Finset.sum_congr rfl
        intro k _
        dsimp only [u',v']
        rw [Finset.sum_eq_single k]
        · simp
        · intro l _ hl
          rw [Matrix.one_apply_ne hl.symm,mul_zero,zero_mul]
        · simp
      _ = 0 := by
        rw [← hOrth]
        exact (hLift (fun k => star (v k) * u k) (fun k hk => hu k (right_ne_zero_of_mul hk))).symm
  refine ⟨r P,U,V,hU,hV,?_⟩
  intro O
  let A := Uᴴ * O * U
  let D := Vᴴ * O * V
  have hSum (a b : Qubit) :
      ((rayIn Qubit v)ᴴ * siteHeisenberg g O * rayIn Qubit u) a b =
        A a b * r P + D a b * (r 1 - r P) := by
    rw [rayIn_heisenberg_entry, Finset.sum_comm, hLift _ (fun k hk => hv k (by
      by_contra hn
      simp [hn] at hk))]
    simp_rw [hLift _ (fun k hk => hu k (right_ne_zero_of_mul hk)),hRep]
    dsimp only [r,A,D,u',v']
    simp only [Matrix.sub_apply]
    rw [mul_sub]
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hEq : (rayIn Qubit v)ᴴ * siteHeisenberg g O * rayIn Qubit u = r P • (A - D) := by
    ext a b
    rw [hSum,hr]
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  exact hEq


private def sliceNormal (lam : ℝ) : QMat :=
  Matrix.diagonal (fun i : Qubit => if i = 0 then 1 else (lam : ℂ))

private theorem slice_annihilator_is_normal
    (ω : CMatrix Path Path) (lam : ℝ)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ω ↔
      Y 0 0 + (lam : ℂ) * Y 1 1 = 0) (K : QMat)
    (hAnn : ∀ Y ∈ sliceSubspaceA_r3 ω, (K * Y).trace = 0) :
    K = K 0 0 • sliceNormal lam := by
  have h01 := hAnn (Matrix.single 1 0 1) ((hSlice _).mpr (by simp))
  have h10 := hAnn (Matrix.single 0 1 1) ((hSlice _).mpr (by simp))
  have hz := hAnn (Matrix.diagonal (fun i : Qubit => if i = 0 then -(lam : ℂ) else 1))
    ((hSlice _).mpr (by simp))
  have h01' : K 0 1 = 0 := by simpa [Matrix.trace_mul_single] using h01
  have h10' : K 1 0 = 0 := by simpa [Matrix.trace_mul_single] using h10
  have hz0 : -(K 0 0 * (lam : ℂ)) + K 1 1 = 0 := by
    simpa [Matrix.trace,Fin.sum_univ_two,Matrix.mul_diagonal] using hz
  have hz' : K 1 1 = K 0 0 * (lam : ℂ) := by
    linear_combination hz0
  ext a b
  fin_cases a <;> fin_cases b <;> simp [sliceNormal,h01',h10',hz']

/-- A difference of qubit conjugations cannot take values in a line of
invertible matrices even after fixed unitary changes on the two sides.
Multiplying by the relative unitary preserves its image. -/
private theorem two_conjugation_cross_probe_zero
    (lam : ℝ) (hlam : lam ≠ 0) (z : ℂ)
    (U V A C : QMat) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hA : Aᴴ * A = 1) (hC : Cᴴ * C = 1)
    (hLine : ∀ O : QMat, ∃ a : ℂ,
      Cᴴ * (z • (Uᴴ * O * U - Vᴴ * O * V)) * A = a • sliceNormal lam) :
    ∀ O : QMat, z • (Uᴴ * O * U - Vᴴ * O * V) = 0 := by
  let Δ (O : QMat) := z • (Uᴴ * O * U - Vᴴ * O * V)
  intro O
  change Δ O = 0
  by_contra hNZ
  let L := U * Vᴴ
  let R := Vᴴ * U
  let Z := Cᴴ * Δ O * A
  have hMove : Δ (L * O) = R * Δ O := by
    simp only [Δ,L,R,Matrix.mul_smul,Matrix.mul_sub,← Matrix.mul_assoc,hU,
      Matrix.one_mul]
    rw [Matrix.mul_assoc Vᴴ U Uᴴ,mul_eq_one_comm.mp hU,Matrix.mul_one]
  obtain ⟨a,ha⟩ := hLine O
  change Z = a • sliceNormal lam at ha
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0,zero_smul] at ha
    have e := congrArg (fun M => C * M * Aᴴ) ha
    simp only [Z,Matrix.mul_zero,Matrix.zero_mul,← Matrix.mul_assoc,
      mul_eq_one_comm.mp hC,Matrix.one_mul] at e
    rw [Matrix.mul_assoc (Δ O),mul_eq_one_comm.mp hA,Matrix.mul_one] at e
    exact hNZ e
  have hZ : IsUnit Z.det := by
    rw [ha,Matrix.det_smul,sliceNormal,Matrix.det_diagonal,isUnit_iff_ne_zero]
    refine mul_ne_zero (pow_ne_zero _ ha0) ?_
    simpa [Fin.prod_univ_two] using (show (lam : ℂ) ≠ 0 from by exact_mod_cast hlam)
  obtain ⟨b,hb⟩ := hLine (L * O)
  change Cᴴ * Δ (L * O) * A = b • sliceNormal lam at hb
  have hCZ : (Cᴴ * R * C) * Z = (b / a) • Z := by
    calc
      _ = Cᴴ * Δ (L * O) * A := by
        rw [hMove]
        simp only [Z,Matrix.mul_assoc,← Matrix.mul_assoc C Cᴴ,mul_eq_one_comm.mp hC,Matrix.one_mul]
      _ = _ := by rw [hb,ha,smul_smul,div_mul_cancel₀ _ ha0]
  have hR : R = (b / a) • 1 := by
    have hE : Cᴴ * R * C = (b / a) • 1 := by
      have e := congrArg (fun M : QMat => M * Z⁻¹) hCZ
      change (Cᴴ * R * C * Z) * Z⁻¹ = ((b / a) • Z) * Z⁻¹ at e
      rw [Matrix.mul_assoc (Cᴴ * R * C),Matrix.smul_mul,Matrix.mul_nonsing_inv _ hZ,
        Matrix.mul_one] at e
      exact e
    have hCC := mul_eq_one_comm.mp hC
    calc
      R = C * (Cᴴ * R * C) * Cᴴ := by
        rw [← Matrix.mul_assoc C (Cᴴ * R) C,← Matrix.mul_assoc C Cᴴ R,hCC,Matrix.one_mul,
          Matrix.mul_assoc R C Cᴴ,hCC,Matrix.mul_one]
      _ = _ := by rw [hE,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hCC]
  let t : ℂ := b / a
  have hUV : U = t • V := by
    calc
      U = V * R := by simp [R,← Matrix.mul_assoc,mul_eq_one_comm.mp hV]
      _ = _ := by rw [hR,Matrix.mul_smul,Matrix.mul_one]
  have ht : star t * t = 1 := by
    rw [hUV,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,hV,smul_smul] at hU
    simpa using congrFun (congrFun hU (0 : Qubit)) (0 : Qubit)
  apply hNZ
  simp only [Δ,hUV,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,mul_comm t (star t),ht,one_smul,sub_self,smul_zero]

omit [Nonempty B] in
private def Readable (ctx : QuantumContext B) (P : Gate B) : Prop :=
  ∀ W ∈ ctx.G, ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X →
    (W * P * Wᴴ * (ctx.ω.matrix ⊗ₖ X)).trace = 0

private theorem Readable.transport {ctx : QuantumContext B} {P W : Gate B}
    (hP : Readable ctx P) (hW : W ∈ ctx.G) : Readable ctx (W * P * Wᴴ) := by
  intro V hV X hX
  simpa only [Matrix.conjTranspose_mul,Matrix.mul_assoc] using
    hP (V * W) (ctx.hG_mul _ hV _ hW) X hX

private theorem Readable.sub {ctx : QuantumContext B} {P Q : Gate B}
    (hP : Readable ctx P) (hQ : Readable ctx Q) : Readable ctx (P - Q) := by
  intro W hW X hX
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,Matrix.trace_sub,hP W hW X hX,
    hQ W hW X hX,sub_self]

private abbrev busObs (P : CMatrix (Bus B) (Bus B)) : Gate B :=
  (1 : CMatrix Path Path) ⊗ₖ P

omit [Fintype B] [Nonempty B] in
private theorem mediatorSupport_busObs (S : Finset (Bus B)) :
    busObs (mediatorSupportProj S) =
      Matrix.diagonal (fun p : Whole (Bus B) => if p.2 ∈ S then (1 : ℂ) else 0) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases h : i = j <;> by_cases h' : a = b <;>
    simp [busObs,mediatorSupportProj,Matrix.kroneckerMap_apply,h,h']

private theorem readable_support (ctx : QuantumContext B) (S : Finset (Bus B)) :
    Readable ctx (busObs (mediatorSupportProj S)) := by
  intro W hW X hX
  calc
    _ = (busObs (mediatorSupportProj S) * (Wᴴ * (ctx.ω.matrix ⊗ₖ X) * W)).trace := by
      rw [Matrix.mul_assoc W,Matrix.mul_assoc W,Matrix.trace_mul_comm W]
      simp only [Matrix.mul_assoc]
    _ = 0 := by
      let R := Wᴴ * (ctx.ω.matrix ⊗ₖ X) * W
      have hPop (i : Bus B) : ∑ p : Path, R (p,i) (p,i) = 0 := by
        simpa only [compressedEffect_trace_eq_diag_sum,Matrix.conjTranspose_conjTranspose] using
          (ctx.hAnn Wᴴ (ctx.hG_adj _ hW) X hX).2 i
      change (busObs (mediatorSupportProj S) * R).trace = 0
      rw [mediatorSupport_busObs]
      simp only [Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul]
      rw [Fintype.sum_prod_type (f := fun k : Path × Bus B =>
        (if k.2 ∈ S then (1 : ℂ) else 0) * R k k), Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k ∈ S
      · simpa only [if_pos hk,one_mul] using hPop k
      · simp [hk]

private theorem ray_visible_localized (ctx : QuantumContext B) (h : MatchingRayData ctx)
    (x : Ray B) (hx : Readable ctx (busObs (rayOuter x x)))
    (i j : Bus B) (hi : x i ≠ 0) (hj : x j ≠ 0) :
    compOf h.H h.hermitian i = compOf h.H h.hermitian j := by
  by_contra hc
  have hij : i ≠ j := fun eq => hc (congrArg (compOf h.H h.hermitian) eq)
  let X : CMatrix (Bus B) (Bus B) := Matrix.single j i 1
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
    apply (h.kernel _).mpr
    constructor
    · intro k
      simp [X,show ¬ (j = k ∧ i = k) from fun e => hij (e.2.trans e.1.symm)]
    · simp [X,Matrix.trace_mul_single,H_eq_zero_across_comp h.H h.hermitian hc]
  have he := hx 1 ctx.hG_one X hX
  change (1 * ((1 : CMatrix Path Path) ⊗ₖ rayOuter x x) * 1ᴴ *
    (ctx.ω.matrix ⊗ₖ X)).trace = 0 at he
  simp only [Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one, ← Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker,ctx.ω.trace_one,Matrix.trace_mul_single, X, MulOpposite.op_one,one_smul,
    rayOuter,Matrix.vecMulVec_apply,Pi.star_apply] at he
  simp only [one_mul] at he
  exact mul_ne_zero hi (star_ne_zero.mpr hj) he

omit [DecidableEq B] [Nonempty B] in
private abbrev UnitRay (x : Ray B) : Prop := rayPairing x x = 1

omit [DecidableEq B] [Nonempty B] in
private theorem tensor_mul_rayIn {P : Type*} [Fintype P] [DecidableEq P]
    (A : CMatrix P P) (D : CMatrix (Bus B) (Bus B)) (x : Ray B) :
    (A ⊗ₖ D) * rayIn P x = rayIn P (D.mulVec x) * A := by
  ext ⟨p,i⟩ q
  simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,
    rayIn,Matrix.mulVec,dotProduct,ite_mul,mul_ite,eq_comm]
  rw [add_mul,Finset.sum_mul,Finset.sum_mul]
  congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq B] [Nonempty B] in
private theorem rayOuter_mulVec (x y z : Ray B) :
    (rayOuter x y).mulVec z = fun k => x k * rayPairing y z := by
  funext k
  simp only [Matrix.mulVec,dotProduct,rayOuter,Matrix.vecMulVec_apply,Pi.star_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private def ProductRay (W : Gate B) (x y : Ray B) : Prop :=
  ∃ A D : QMat, Aᴴ * A = 1 ∧ Dᴴ * D = 1 ∧
    W * rayIn Path x = rayIn Path y * (A ⊗ₖ D)

omit [DecidableEq B] [Nonempty B] in
private theorem ProductRay.mul {W V : Gate B} {x y z : Ray B}
    (hW : ProductRay W x y) (hV : ProductRay V y z) : ProductRay (V * W) x z := by
  obtain ⟨A,B₀,hA,hB,hW⟩ := hW
  obtain ⟨C,D,hC,hD,hV⟩ := hV
  have hu (E F : QMat) (hE : Eᴴ * E = 1) (hF : Fᴴ * F = 1) :
      (E * F)ᴴ * (E * F) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ E,
      hE,Matrix.one_mul,hF]
  refine ⟨C * A,D * B₀,hu _ _ hC hA,hu _ _ hD hB,?_⟩
  rw [Matrix.mul_assoc,hW,← Matrix.mul_assoc V,hV,Matrix.mul_assoc,← Matrix.mul_kronecker_mul]

omit [Nonempty B] in
private theorem ProductRay.adj {W : Gate B} {x y : Ray B}
    (hW : Wᴴ * W = 1) (h : ProductRay W x y) : ProductRay Wᴴ y x := by
  obtain ⟨A,D,hA,hD,h⟩ := h
  refine ⟨Aᴴ,Dᴴ,by rw [Matrix.conjTranspose_conjTranspose,mul_eq_one_comm.mp hA],
    by rw [Matrix.conjTranspose_conjTranspose,mul_eq_one_comm.mp hD],?_⟩
  have he := congrArg (fun R => Wᴴ * R * (Aᴴ ⊗ₖ Dᴴ)) h
  dsimp only at he
  rw [← Matrix.mul_assoc Wᴴ W,hW, Matrix.one_mul, Matrix.mul_assoc Wᴴ,
    Matrix.mul_assoc (rayIn Path y),← Matrix.mul_kronecker_mul,
    mul_eq_one_comm.mp hA,mul_eq_one_comm.mp hD,Matrix.one_kronecker_one,
    Matrix.mul_one] at he
  exact he.symm

omit [DecidableEq B] [Nonempty B] in
private theorem ProductRay.projector {W : Gate B} {x y : Ray B}
    (h : ProductRay W x y) : W * busObs (rayOuter x x) * Wᴴ = busObs (rayOuter y y) := by
  obtain ⟨A,D,hA,hD,h⟩ := h
  have e (w : Ray B) : rayIn Path w * (rayIn Path w)ᴴ = busObs (rayOuter w w) := by
    simpa only [Matrix.mul_one] using rayIn_sandwich w w (1 : CMatrix Path Path)
  rw [← e x,← e y]
  calc
    _ = (W * rayIn Path x) * (W * rayIn Path x)ᴴ := by
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by
      rw [h,Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,Matrix.mul_assoc,
        ← Matrix.mul_assoc (A ⊗ₖ D),← Matrix.mul_kronecker_mul,
        mul_eq_one_comm.mp hA,mul_eq_one_comm.mp hD,Matrix.one_kronecker_one,Matrix.one_mul]

omit [Nonempty B] in
private theorem ProductRay.orthogonal {W : Gate B} {x y u v : Ray B}
    (hW : Wᴴ * W = 1) (hu : ProductRay W x u) (hv : ProductRay W y v)
    (h : rayPairing y x = 0) : rayPairing v u = 0 := by
  obtain ⟨A,D,hA,hD,hu⟩ := hu
  obtain ⟨C,Q,hC,hQ,hv⟩ := hv
  have hcz : (C ⊗ₖ Q)ᴴ * (C ⊗ₖ Q) = 1 := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,hC,hQ,Matrix.one_kronecker_one]
  have haz : (A ⊗ₖ D)ᴴ * (A ⊗ₖ D) = 1 := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,hA,hD,Matrix.one_kronecker_one]
  have hh : (W * rayIn Path y)ᴴ * (W * rayIn Path x) = 0 := by
    rw [Matrix.conjTranspose_mul]
    calc
      _ = (rayIn Path y)ᴴ * ((Wᴴ * W) * rayIn Path x) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hW,Matrix.one_mul,rayIn_inner,h,zero_smul]
  have he : (rayIn Path v)ᴴ * rayIn Path u = 0 := by
    calc
      _ = (C ⊗ₖ Q) * ((W * rayIn Path y)ᴴ * (W * rayIn Path x)) * (A ⊗ₖ D)ᴴ := by
        rw [hu,hv,Matrix.conjTranspose_mul]
        calc
          _ = ((C ⊗ₖ Q) * (C ⊗ₖ Q)ᴴ) * ((rayIn Path v)ᴴ * rayIn Path u) *
              ((A ⊗ₖ D) * (A ⊗ₖ D)ᴴ) := by
                simp only [mul_eq_one_comm.mp hcz,
                  mul_eq_one_comm.mp haz,Matrix.one_mul,Matrix.mul_one]
          _ = _ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hh,Matrix.mul_zero,Matrix.zero_mul]
  rw [rayIn_inner] at he
  simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one,Matrix.zero_apply] using
    congrFun (congrFun he ((0,0) : Path)) (0,0)

omit [Nonempty B] in
private theorem site_ray_route
    (g : SiteGate B) (hU : gᴴ * g = 1) (x y : Ray B) (hx : UnitRay x) (hy : UnitRay y)
    (h : g * onSite (rayOuter x x) * gᴴ = onSite (rayOuter y y)) :
    ProductRay (localLiftA g) x y := by
  obtain ⟨A,hA,hAform⟩ := two_ray_transport_factor g hU x y hx hy h
  have h1 : g * rayIn Qubit x = rayIn Qubit y * A := by
    have he := congrArg (fun K => K * rayIn Qubit x) hAform
    dsimp only at he
    rw [Matrix.mul_assoc,tensor_mul_rayIn,rayOuter_mulVec,hx] at he
    simp only [mul_one,Matrix.mul_one] at he
    rw [tensor_mul_rayIn,rayOuter_mulVec,hx] at he
    simpa only [mul_one] using he
  refine ⟨A,1,hA,by simp,?_⟩
  let e : Whole (Bus B) ≃ Qubit × (Qubit × Bus B) := agLayout
  let f : Path ≃ Qubit × Qubit := Equiv.prodComm _ _
  have hR (w : Ray B) : rayIn Path w =
      ((1 : QMat) ⊗ₖ rayIn Qubit w).submatrix e f := by
    ext ⟨⟨a,b⟩,i⟩ ⟨c,d⟩
    by_cases h : b = d <;> simp [e,f,agLayout,rayIn,Matrix.kroneckerMap_apply,
      Matrix.submatrix_apply,Prod.mk.injEq,h]
  have hK : A ⊗ₖ (1 : QMat) = ((1 : QMat) ⊗ₖ A).submatrix f f := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp only [f,Equiv.prodComm_apply,Prod.swap_prod_mk,Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply,mul_comm]
  change (((1 : QMat) ⊗ₖ g).submatrix e e) * rayIn Path x =
    rayIn Path y * (A ⊗ₖ (1 : QMat))
  rw [hR x,hR y,hK,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,h1]

omit [Nonempty B] in
private theorem site_ray_from_commuting
    (g : SiteGate B) (hU : gᴴ * g = 1) (x : Ray B) (hx : UnitRay x)
    (hComm : ∀ O : QMat, O.IsHermitian →
      Commute (onSite (rayOuter x x)) (siteHeisenberg g O)) :
    ∃ y, UnitRay y ∧ ProductRay (localLiftA g) x y := by
  let E := onSite (rayOuter x x)
  let R := g * E * gᴴ
  have hR := mul_eq_one_comm.mp hU
  have hComm' (O : QMat) (hO : O.IsHermitian) : Commute R (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by
    have hp := (hComm O hO).eq
    let L := O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))
    change E * (gᴴ * L * g) = (gᴴ * L * g) * E at hp
    show R * L = L * R
    calc
      _ = g * (E * (gᴴ * L * g)) * gᴴ := by
        simp only [R,Matrix.mul_assoc,hR,Matrix.mul_one]
      _ = g * ((gᴴ * L * g) * E) * gᴴ := by rw [hp]
      _ = _ := by simp only [R,Matrix.mul_assoc, ← Matrix.mul_assoc g gᴴ,hR,Matrix.one_mul]
  have hX : pauliX.IsHermitian := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pauliX,Matrix.conjTranspose_apply]
  have hZ : pauliZ.IsHermitian := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pauliZ,Matrix.conjTranspose_apply]
  have hForm := commute_pauli_tensor_one_eq_r3 R (hComm' pauliX hX).eq (hComm' pauliZ hZ).eq
  let P : CMatrix (Bus B) (Bus B) := fun i j => R (0,i) (0,j)
  change R = onSite P at hForm
  have hEH : Eᴴ = E := by simp only [E,onSite,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,rayOuter_adj]
  have hEq : E * E = E := by
    simp only [E,onSite,← Matrix.mul_kronecker_mul,Matrix.one_mul,rayOuter_product,hx,one_smul]
  have hPH : P.IsHermitian := by
    apply kron_one_left_injective
    have he : (onSite P)ᴴ = onSite P := by
      rw [← hForm]
      simp only [R,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hEH,Matrix.mul_assoc]
    simpa only [onSite,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one] using he
  have hPq : P * P = P := by
    apply kron_one_left_injective
    rw [← Matrix.one_mul (1 : QMat),Matrix.mul_kronecker_mul,show (1 : QMat) * 1 = 1 by simp]
    change onSite P * onSite P = onSite P
    rw [← hForm]
    calc
      _ = g * (E * (gᴴ * g) * E) * gᴴ := by simp only [R,Matrix.mul_assoc]
      _ = _ := by rw [hU,Matrix.mul_one,hEq]
  have hPTr : P.trace = 1 := by
    have ht := congrArg Matrix.trace hForm
    change R.trace = (onSite P).trace at ht
    rw [Matrix.trace_kronecker] at ht
    change (g * E * gᴴ).trace = _ at ht
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc gᴴ g,hU,Matrix.one_mul] at ht
    have hTr : (rayOuter x x).trace = 1 := by
      rw [Matrix.trace]
      change (∑ k, x k * star (x k)) = 1
      change (∑ k, star (x k) * x k) = 1 at hx
      simpa only [mul_comm] using hx
    change (onSite (rayOuter x x)).trace = _ at ht
    rw [Matrix.trace_kronecker,hTr,mul_one] at ht
    have hTwo : (1 : QMat).trace ≠ 0 := by norm_num [Matrix.trace,Fin.sum_univ_two]
    exact mul_left_cancel₀ hTwo (by simpa only [mul_one] using ht.symm)
  obtain ⟨y,hy,hPy⟩ := trace_one_projector_eq_ray hPH hPq hPTr
  exact ⟨y,hy,site_ray_route g hU x y hx hy (hForm.trans (by rw [hPy]))⟩

open private cut_of_component pureChoi_commutes_support from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master

private abbrev proj (x : Ray B) := rayOuter x x
private abbrev supportedOn (S : Finset (Bus B)) (x : Ray B) := ∀ k, x k ≠ 0 → k ∈ S

omit [DecidableEq B] [Nonempty B] in
private theorem ray_inner_zero_swap (x y : Ray B) (h : rayPairing x y = 0) :
    rayPairing y x = 0 := by
  change (∑ k, star (x k) * y k) = 0 at h
  change (∑ k, star (y k) * x k) = 0
  have he := congrArg (star : ℂ → ℂ) h
  simpa only [star_sum,star_mul',star_star,star_zero,mul_comm] using he

omit [Nonempty B] in
private theorem ray_pair_complement (i j : Bus B) (hij : i ≠ j)
    (x : Ray B) (hx : UnitRay x) (hs : supportedOn {i,j} x) :
    ∃ y : Ray B, UnitRay y ∧ supportedOn {i,j} y ∧ rayPairing y x = 0 ∧
      proj x + proj y = mediatorSupportProj {i,j} := by
  let y : Ray B := fun k => if k = i then -star (x j) else if k = j then star (x i) else 0
  have hys : supportedOn {i,j} y := by
    intro k hk
    by_contra hn
    have h := show k ≠ i ∧ k ≠ j by simpa using hn
    simp [y,h.1,h.2] at hk
  have hX (k : Bus B) (hk : k ∉ ({i,j} : Finset (Bus B))) : x k = 0 :=
    by_contra fun hn => hk (hs k hn)
  have hY (k : Bus B) (hk : k ∉ ({i,j} : Finset (Bus B))) : y k = 0 :=
    by_contra fun hn => hk (hys k hn)
  have hSum (a b : Ray B) (hb : supportedOn {i,j} b) :
      rayPairing a b = star (a i) * b i + star (a j) * b j := by
    change (∑ k, star (a k) * b k) = _
    rw [← Finset.sum_subset (Finset.subset_univ ({i,j} : Finset (Bus B)))
      (fun k _ hk => by rw [show b k = 0 from by by_contra hn; exact hk (hb k hn),mul_zero]),
      Finset.sum_pair hij]
  have hxi := (hSum x x hs).symm.trans hx
  refine ⟨y,?_,hys,?_,?_⟩
  · change rayPairing y y = 1
    rw [hSum y y hys]
    simp only [y,if_true,if_neg hij.symm,star_neg,star_star,neg_mul_neg]
    linear_combination hxi
  · rw [hSum y x hs]
    simp only [y,if_true,if_neg hij.symm,star_neg,star_star]
    ring
  · ext k l
    simp only [proj,rayOuter,Matrix.vecMulVec_apply,Pi.star_apply,Matrix.add_apply]
    by_cases hk : k ∈ ({i,j} : Finset (Bus B)) <;> by_cases hl : l ∈ ({i,j} : Finset (Bus B))
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hk hl
      rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;>
        simp only [y,if_true,if_neg hij,if_neg hij.symm,star_neg,star_star,mediatorSupportProj,
          Matrix.diagonal_apply,Finset.mem_insert,Finset.mem_singleton,or_true,true_or,neg_mul,
          mul_neg,neg_neg]
      · linear_combination hxi
      · ring
      · ring
      · linear_combination hxi
    · rw [hX _ hl,hY _ hl]
      simp [mediatorSupportProj, show k ≠ l from fun h => hl (h ▸ hk)]
    · rw [hX _ hk,hY _ hk]
      simp [mediatorSupportProj, show k ≠ l from fun h => hk (h.symm ▸ hl)]
    · rw [hX _ hk,hY _ hk]
      by_cases he : k = l
      · subst l; rw [mediatorSupportProj,Matrix.diagonal_apply_eq,if_neg hk]; simp
      · simp [mediatorSupportProj,he]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem busObs_sub (P Q : CMatrix (Bus B) (Bus B)) :
    busObs (P - Q) = busObs P - busObs Q := by
  ext ⟨p,i⟩ ⟨q,j⟩
  simp only [busObs,Matrix.kroneckerMap_apply,Matrix.sub_apply,mul_sub]

private theorem shadow_cross_rays (ctx : QuantumContext B) (h : MatchingRayData ctx)
    (x y : Ray B) (hSep : ∀ i j, x i ≠ 0 → y j ≠ 0 →
      compOf h.H h.hermitian i ≠ compOf h.H h.hermitian j) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (rayOuter x y) := by
  apply (h.kernel _).mpr
  constructor
  · intro k
    by_contra hn
    exact (hSep k k (left_ne_zero_of_mul hn) (star_ne_zero.mp (right_ne_zero_of_mul hn))) rfl
  · simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_contra hn
    have hxy := right_ne_zero_of_mul hn
    exact (left_ne_zero_of_mul hn) (H_eq_zero_across_comp h.H h.hermitian
      (hSep j i (left_ne_zero_of_mul hxy) (star_ne_zero.mp (right_ne_zero_of_mul hxy))).symm)

set_option maxHeartbeats 1000000 in
private theorem edge_pair_commutes
    (ctx : QuantumContext B) (h : MatchingRayData ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (c : GraphComp h.H h.hermitian)
    (x y : Ray B) (hx : UnitRay x) (hOrth : rayPairing x y = 0)
    (hSum : proj x + proj y = mediatorSupportProj (compSet h.H h.hermitian c))
    (hCross : ∀ O : QMat, O.IsHermitian →
      (rayIn Qubit y)ᴴ * siteHeisenberg g O * rayIn Qubit x = 0) :
    ∀ O : QMat, O.IsHermitian → Commute (onSite (proj x)) (siteHeisenberg g O) := by
  have hHerm (O : QMat) (hO : O.IsHermitian) : (siteHeisenberg g O).IsHermitian := by
    simp only [Matrix.IsHermitian,siteHeisenberg,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_kronecker,Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_one,hO.eq,Matrix.mul_assoc]
  intro O hO
  let K := siteHeisenberg g O
  let E := rayIn Qubit x
  let F := rayIn Qubit y
  have hE : E * Eᴴ = onSite (proj x) := by
    simpa only [Matrix.mul_one] using rayIn_sandwich x x (1 : QMat)
  have hF : F * Fᴴ = onSite (proj y) := by
    simpa only [Matrix.mul_one] using rayIn_sandwich y y (1 : QMat)
  have hP : E * Eᴴ + F * Fᴴ = onSite (mediatorSupportProj (compSet h.H h.hermitian c)) := by
    rw [hE,hF,← hSum]
    ext ⟨a,i⟩ ⟨b,j⟩
    simp only [onSite,Matrix.add_apply,Matrix.kroneckerMap_apply,mul_add]
  have hp := pureChoi_commutes_support (h.pureA g hg)
    (compSet h.H h.hermitian c) (cut_of_component h.hermitian c) O
  change onSite (mediatorSupportProj _) * K = K * onSite (mediatorSupportProj _) at hp
  rw [← hP] at hp
  have hk' : (F * Fᴴ) * K * (E * Eᴴ) = 0 := by
    calc
      _ = F * (Fᴴ * K * E) * Eᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [show Fᴴ * K * E = 0 from hCross O hO,Matrix.mul_zero,Matrix.zero_mul]
  have hk : (E * Eᴴ) * K * (F * Fᴴ) = 0 := by
    have hh := congrArg Matrix.conjTranspose hk'
    have hHermK : Kᴴ = K := (hHerm O hO).eq
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      hHermK,Matrix.conjTranspose_zero,Matrix.mul_assoc] using hh
  have hEE : Eᴴ * E = 1 := by simpa only [hx,one_smul] using rayIn_inner x x
  have hEi : (E * Eᴴ) * (E * Eᴴ) = E * Eᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ E,hEE,Matrix.one_mul]
  have hEF : (E * Eᴴ) * (F * Fᴴ) = 0 := by
    have he : Eᴴ * F = 0 := by simpa only [hOrth,zero_smul] using rayIn_inner x y
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Eᴴ F,he,Matrix.zero_mul,Matrix.mul_zero]
  have hFE : (F * Fᴴ) * (E * Eᴴ) = 0 := by
    have he : Fᴴ * E = 0 := by
      simpa only [ray_inner_zero_swap x y hOrth,zero_smul] using rayIn_inner y x
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Fᴴ E,he,Matrix.zero_mul,Matrix.mul_zero]
  let P := E * Eᴴ
  let Q := F * Fᴴ
  have h1 : P * (P + Q) = P := by
    change (E * Eᴴ) * (E * Eᴴ + F * Fᴴ) = _
    rw [Matrix.mul_add,hEi,hEF,add_zero]
  have h2 : (P + Q) * P = P := by
    change (E * Eᴴ + F * Fᴴ) * (E * Eᴴ) = _
    rw [Matrix.add_mul,hEi,hFE,add_zero]
  change onSite (proj x) * K = K * onSite (proj x)
  rw [← hE]
  change P * K = K * P
  calc
    P * K = (P * (P + Q)) * K := by rw [h1]
    _ = P * ((P + Q) * K) := Matrix.mul_assoc _ _ _
    _ = P * (K * (P + Q)) := congrArg (fun R => P * R) hp
    _ = (P * K) * (P + Q) := (Matrix.mul_assoc _ _ _).symm
    _ = (P * K) * P := by rw [Matrix.mul_add,show P * K * Q = 0 from hk,add_zero]
    _ = ((P + Q) * K) * P := by
      rw [Matrix.add_mul,Matrix.add_mul,show Q * K * P = 0 from hk',add_zero]
    _ = (K * (P + Q)) * P := congrArg (fun R => R * P) hp
    _ = K * P := by rw [Matrix.mul_assoc K,h2]


open private swap_kernel liftA_mem_swap_iff small_component_vertices from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2

omit [DecidableEq B] [Nonempty B] in
private theorem ProductRay.swap {W : Gate B} {x y : Ray B} (h : ProductRay W x y) :
    ProductRay (swapWholeMatrix W) x y := by
  obtain ⟨A,D,hA,hD,h⟩ := h
  let e := swapWholeEquiv (Bus B)
  let f := Equiv.prodComm Qubit Qubit
  have hR (v : Ray B) : (rayIn Path v).submatrix e f = rayIn Path v := by
    ext ⟨⟨a,b⟩,i⟩ ⟨c,d⟩
    change (if (b,a) = (d,c) then v i else 0) = if (a,b) = (c,d) then v i else 0
    simp only [Prod.mk.injEq,and_comm]
  have hK : (A ⊗ₖ D).submatrix f f = D ⊗ₖ A := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp only [f,Matrix.submatrix_apply,Equiv.prodComm_apply,Prod.swap_prod_mk,
      Matrix.kroneckerMap_apply,mul_comm]
  have he := congrArg (fun K => K.submatrix e f) h
  change (W * rayIn Path x).submatrix e f =
    (rayIn Path y * (A ⊗ₖ D)).submatrix e f at he
  rw [← Matrix.submatrix_mul_equiv W _ e e f,
    ← Matrix.submatrix_mul_equiv (rayIn Path y) _ e f f,hR,hR,hK] at he
  exact ⟨D,A,hD,hA,he⟩

private def RayArrival (ctx : QuantumContext B) (x y : Ray B) : Prop :=
  ∃ W ∈ ctx.G, ∃ u v : Ray B,
    InQuantumShadowKernel ctx.ω.matrix ctx.T (rayOuter u v) ∧
    InQuantumShadowKernel ctx.ω.matrix ctx.T (rayOuter v u) ∧
    ProductRay W u x ∧ ProductRay W v y

private theorem RayArrival.reverse {ctx : QuantumContext B} {x y : Ray B}
    (h : RayArrival ctx x y) : RayArrival ctx y x := by
  obtain ⟨W,hW,u,v,hu,hv,hx,hy⟩ := h
  exact ⟨W,hW,v,u,hv,hu,hy,hx⟩

private theorem RayArrival.swap {ctx : QuantumContext B} {x y : Ray B}
    (h : RayArrival ctx x y) : RayArrival ctx.swap x y := by
  obtain ⟨W,hW,u,v,hu,hv,hx,hy⟩ := h
  refine ⟨swapWholeMatrix W,?_,u,v,(swap_kernel ctx _).mpr hu,(swap_kernel ctx _).mpr hv,
    hx.swap,hy.swap⟩
  change swapWholeMatrix (swapWholeMatrix W) ∈ ctx.G
  rwa [swapWholeMatrix_involutive]

private theorem RayArrival.transport {ctx : QuantumContext B} {x y u v : Ray B}
    (h : RayArrival ctx x y) (W : Gate B) (hW : W ∈ ctx.G)
    (hu : ProductRay W x u) (hv : ProductRay W y v) : RayArrival ctx u v := by
  obtain ⟨V,hV,a,b,ha,hb,hx,hy⟩ := h
  exact ⟨W * V,ctx.hG_mul _ hW _ hV,a,b,ha,hb,hx.mul hu,hy.mul hv⟩

private theorem siteA_marked_ray
    (ctx : QuantumContext B) (h : MatchingRayData ctx)
    (c : GraphComp h.H h.hermitian) (i j : Bus B) (hij : i ≠ j) (he : h.H i j ≠ 0)
    (hc : compSet h.H h.hermitian c = {i,j})
    (x y : Ray B) (hx : UnitRay x)
    (hxs : supportedOn (compSet h.H h.hermitian c) x)
    (hys : supportedOn (compSet h.H h.hermitian c) y)
    (hOrth : rayPairing y x = 0)
    (hSum : proj x + proj y = mediatorSupportProj (compSet h.H h.hermitian c))
    (hArrive : RayArrival ctx x y) (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) :
    ∃ u, UnitRay u ∧ ProductRay (localLiftA g) x u := by
  apply site_ray_from_commuting g (localLiftA_unitary_left g (ctx.hG_unit _ hg).1) x hx
  apply edge_pair_commutes ctx h g hg c x y hx (ray_inner_zero_swap y x hOrth) hSum
  intro O _
  obtain ⟨W,hW,u,v,hu,_,⟨A,D,hA,hD,hx⟩,⟨C,Q,hC,hQ,hy⟩⟩ := hArrive
  have hu' : ∀ k, x k ≠ 0 → compOf h.H h.hermitian k = c :=
    fun k hk => (Finset.mem_filter.mp (hxs k hk)).2
  have hv' : ∀ k, y k ≠ 0 → compOf h.H h.hermitian k = c :=
    fun k hk => (Finset.mem_filter.mp (hys k hk)).2
  obtain ⟨z,U,V,hU,hV,hCross⟩ :=
    edge_cross_probe_conjugations ctx h g hg c i j hij he hc x y hu' hv' hOrth
  rw [hCross]
  apply two_conjugation_cross_probe_zero h.lamA h.hneA z U V A C hU hV hA hC _ O
  intro M
  let J := Cᴴ * (z • (Uᴴ * M * U - Vᴴ * M * V)) * A
  refine ⟨J 0 0,slice_annihilator_is_normal ctx.ω.matrix h.lamA h.sliceA J ?_⟩
  intro Y hY
  have hProbe := transported_ray_annihilation ctx W hW u v x y hu
    A C D Q hD hQ hx hy g hg M Y hY
  change (Cᴴ * ((rayIn Qubit y)ᴴ * siteHeisenberg g M * rayIn Qubit x) * A * Y).trace = 0
    at hProbe
  rwa [hCross] at hProbe

private theorem siteA_isolated_ray
    (ctx : QuantumContext B) (h : MatchingRayData ctx)
    (i : Bus B) (hi : compSet h.H h.hermitian (compOf h.H h.hermitian i) = {i})
    (x : Ray B) (hx : UnitRay x) (hs : supportedOn {i} x)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) :
    ∃ u, UnitRay u ∧ ProductRay (localLiftA g) x u := by
  have hz (k : Bus B) (hk : k ≠ i) : x k = 0 := by
    by_contra hn
    exact hk (by simpa using hs k hn)
  have hn : star (x i) * x i = 1 := by
    have he := hx
    change ∑ k, star (x k) * x k = 1 at he
    rwa [Finset.sum_eq_single i (fun k _ hk => by simp [hz k hk]) (by simp)] at he
  have hP : proj x = mediatorSupportProj {i} := by
    ext k l
    by_cases hk : k = i <;> by_cases hl : l = i
    · subst k; subst l
      simpa [proj,rayOuter,Matrix.vecMulVec_apply,mediatorSupportProj,mul_comm] using hn
    · subst k
      simp [proj,rayOuter,Matrix.vecMulVec_apply,mediatorSupportProj,hz l hl,Ne.symm hl]
    · subst l
      simp [proj,rayOuter,Matrix.vecMulVec_apply,mediatorSupportProj,hz k hk,hk]
    · simp [proj,rayOuter,Matrix.vecMulVec_apply,mediatorSupportProj,hz k hk,hk,
        Matrix.diagonal_apply]
  apply site_ray_from_commuting g (localLiftA_unitary_left g (ctx.hG_unit _ hg).1) x hx
  intro O _
  change Commute (onSite (proj x)) (siteHeisenberg g O)
  rw [hP,← hi]
  exact pureChoi_commutes_support (h.pureA g hg) _
    (cut_of_component h.hermitian _) O

private structure EdgeData (ctx : QuantumContext B) (h : MatchingRayData ctx) where
  c : GraphComp h.H h.hermitian
  i : Bus B
  j : Bus B
  ne : i ≠ j
  edge : h.H i j ≠ 0
  vertices : compSet h.H h.hermitian c = {i,j}
  only : ∀ k l, h.H k l ≠ 0 → (k = i ∧ l = j) ∨ (k = j ∧ l = i)

private theorem EdgeData.isolated {ctx : QuantumContext B} {h : MatchingRayData ctx}
    (e : EdgeData ctx h) (i : Bus B) (hi : compOf h.H h.hermitian i ≠ e.c) :
    compSet h.H h.hermitian (compOf h.H h.hermitian i) = {i} := by
  let d := compOf h.H h.hermitian i
  have hm : i ∈ compSet h.H h.hermitian d := by simp [d,compSet]
  rcases small_component_vertices h.H h.hermitian d (h.small d) with ⟨j,hj⟩ |
    ⟨x,y,_,hxy,hD⟩
  · have he := Finset.mem_singleton.mp (hj ▸ hm)
    exact hj.trans (congrArg (fun k => ({k} : Finset (Bus B))) he.symm)
  · exfalso
    have hx : x ∈ compSet h.H h.hermitian e.c := by
      rcases e.only x y hxy with ⟨hx,_⟩ | ⟨hx,_⟩ <;>
        simp [e.vertices,hx]
    have hx' : x ∈ compSet h.H h.hermitian d := by simp [hD]
    exact hi (((Finset.mem_filter.mp hx').2).symm.trans (Finset.mem_filter.mp hx).2)

private def adjLocal (l : LocalLetter B) : LocalLetter B :=
  match l with
  | .siteA g => .siteA gᴴ
  | .siteB g => .siteB gᴴ

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem adjLocal_matrix (l : LocalLetter B) : (adjLocal l).toMatrix = l.toMatrixᴴ := by
  cases l <;> simp [adjLocal,LocalLetter.toMatrix,
    HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
    HeadlineShadowGQFTExclusion.localLiftB_conjTranspose]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem swap_liftA_ray (g : SiteGate B) : swapWholeMatrix (localLiftA g) = localLiftB g := by
  ext ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
  simp [swapWholeMatrix,swapWholeEquiv,HeadlineShadowGQFTExclusion.localLiftA_apply,
    HeadlineShadowGQFTExclusion.localLiftB_apply]

private theorem letter_component_image (ctx : QuantumContext B) (h : MatchingRayData ctx)
    (l : LocalLetter B) (hl : l.toMatrix ∈ ctx.G) (c : GraphComp h.H h.hermitian) :
    ∃ P, l.toMatrix * busObs (mediatorSupportProj (compSet h.H h.hermitian c)) * l.toMatrixᴴ =
      busObs P ∧ P.IsHermitian ∧ P * P = P ∧ P.trace = ((compSet h.H h.hermitian c).card : ℂ) ∧
      InStrictB2LReal h.H P := by
  have ha (cx : QuantumContext B) (hh : MatchingRayData cx)
      (g : SiteGate B) (hg : localLiftA g ∈ cx.G) (d : GraphComp hh.H hh.hermitian) :=
    r3_pure_choi_component_projector cx hh.H hh.hermitian hh.diagonal_zero hh.nonzero hh.kernel
      g hg (hh.pureA g hg) (compSet hh.H hh.hermitian d) (cut_of_component hh.hermitian d)
  cases l with
  | siteA g =>
    obtain ⟨P,hP,hs⟩ := ha ctx h g hl c
    refine ⟨P,?_,hs⟩
    simpa only [LocalLetter.toMatrix,← HeadlineShadowGQFTExclusion.localLiftA_mul,
      HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
      localLiftA_kronecker,Matrix.one_kronecker_one] using congrArg localLiftA hP
  | siteB g =>
    obtain ⟨P,hP,hs⟩ := ha ctx.swap h.swap g ((liftA_mem_swap_iff ctx g).mpr hl) c
    refine ⟨P,?_,hs⟩
    simpa only [LocalLetter.toMatrix,← HeadlineShadowGQFTExclusion.localLiftB_mul,
      HeadlineShadowGQFTExclusion.localLiftB_conjTranspose,
      localLiftB_kronecker,Matrix.one_kronecker_one] using congrArg localLiftB hP

private theorem letter_ray_from_projector (ctx : QuantumContext B)
    (l : LocalLetter B) (hl : l.toMatrix ∈ ctx.G)
    (x y : Ray B) (hx : UnitRay x) (hy : UnitRay y)
    (hP : l.toMatrix * busObs (proj x) * l.toMatrixᴴ = busObs (proj y)) :
    ProductRay l.toMatrix x y := by
  have hA (cx : QuantumContext B) (g : SiteGate B) (hg : localLiftA g ∈ cx.G)
      (hp : localLiftA g * busObs (proj x) * (localLiftA g)ᴴ = busObs (proj y)) :
      ProductRay (localLiftA g) x y := by
    apply site_ray_route g (localLiftA_unitary_left g (cx.hG_unit _ hg).1) x y hx hy
    have e : localLiftA (g * onSite (proj x) * gᴴ) = localLiftA (onSite (proj y)) := by
      have hB (P : CMatrix (Bus B) (Bus B)) : localLiftA (onSite P) = busObs P := by
        simp only [onSite,localLiftA_kronecker,Matrix.one_kronecker_one,busObs]
      rw [← hB,← hB,HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
        HeadlineShadowGQFTExclusion.localLiftA_mul,HeadlineShadowGQFTExclusion.localLiftA_mul] at hp
      exact hp
    ext ⟨a,i⟩ ⟨b,j⟩
    simpa [HeadlineShadowGQFTExclusion.localLiftA_apply] using
      congrFun (congrFun e ((a,0),i)) ((b,0),j)
  cases l with
  | siteA g => exact hA ctx g hl hP
  | siteB g =>
    have hS (P : CMatrix (Bus B) (Bus B)) : swapWholeMatrix (busObs P) = busObs P := by
      ext ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
      simp [swapWholeMatrix,swapWholeEquiv,busObs,Matrix.kroneckerMap_apply,Matrix.one_apply,
        and_comm]
    have he := congrArg swapWholeMatrix hP
    have hB : swapWholeMatrix (localLiftB g) = localLiftA g := by
      rw [← swap_liftA_ray,swapWholeMatrix_involutive]
    change swapWholeMatrix (localLiftB g * busObs (proj x) * (localLiftB g)ᴴ) = _ at he
    rw [swapWholeMatrix_mul,swapWholeMatrix_mul,swapWholeMatrix_conjTranspose,hB,hS,hS] at he
    simpa only [LocalLetter.toMatrix,swap_liftA_ray] using
      (hA ctx.swap g ((liftA_mem_swap_iff ctx g).mpr hl) he).swap

omit [Nonempty B] in
private theorem bare_rank_one_of_conjugated_ray {P : CMatrix (Bus B) (Bus B)}
    {W : Gate B} (hW : Wᴴ * W = 1) (x : Ray B) (hx : UnitRay x)
    (hP : W * busObs (proj x) * Wᴴ = busObs P) :
    ∃ y : Ray B, UnitRay y ∧ P = proj y := by
  have hInj {A D : CMatrix (Bus B) (Bus B)} (e : busObs A = busObs D) : A = D := by
    ext i j
    simpa [busObs,Matrix.kroneckerMap_apply] using congrFun (congrFun e ((0,0),i)) ((0,0),j)
  have hHerm : P.IsHermitian := by
    apply hInj
    have he := congrArg Matrix.conjTranspose hP
    simp only [busObs,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,rayOuter_adj,
      Matrix.mul_assoc] at he
    change W * ((busObs (proj x)) * Wᴴ) = busObs Pᴴ at he
    rw [← Matrix.mul_assoc W] at he
    exact he.symm.trans hP
  have hIdem : P * P = P := by
    apply hInj
    rw [show busObs (P * P) = busObs P * busObs P by
      simp only [busObs,← Matrix.mul_kronecker_mul,Matrix.one_mul],← hP]
    have e : busObs (proj x) * busObs (proj x) = busObs (proj x) := by
      simp only [busObs,← Matrix.mul_kronecker_mul,Matrix.one_mul,rayOuter_product,hx,one_smul]
    calc
      _ = W * (busObs (proj x) * (Wᴴ * W) * busObs (proj x)) * Wᴴ := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hW,Matrix.mul_one,e]
  have hTrace : P.trace = 1 := by
    have he := congrArg Matrix.trace hP
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc Wᴴ W,hW,Matrix.one_mul] at he
    change (((1 : CMatrix Path Path) ⊗ₖ proj x).trace) = (((1 : CMatrix Path Path) ⊗ₖ P).trace) at he
    rw [Matrix.trace_kronecker,Matrix.trace_kronecker] at he
    have ht : (proj x).trace = 1 := by
      change (∑ k, x k * star (x k)) = 1
      change (∑ k, star (x k) * x k) = 1 at hx
      simpa only [mul_comm] using hx
    rw [ht] at he
    exact (mul_left_cancel₀ (by norm_num : (1 : CMatrix Path Path).trace ≠ 0) he).symm
  exact trace_one_projector_eq_ray hHerm hIdem hTrace

private theorem pull_complement_ray (ctx : QuantumContext B) (h : MatchingRayData ctx)
    (l : LocalLetter B) (hl : l.toMatrix ∈ ctx.G) (c : GraphComp h.H h.hermitian)
    (x y z : Ray B) (hz : UnitRay z) (hMove : ProductRay l.toMatrix x y)
    (hDecomp : proj y + proj z = mediatorSupportProj (compSet h.H h.hermitian c)) :
    ∃ w, UnitRay w ∧ ProductRay l.toMatrix w z := by
  let W := l.toMatrix
  have hAd : (adjLocal l).toMatrix ∈ ctx.G := by
    rw [adjLocal_matrix]
    exact ctx.hG_adj _ hl
  have hU := (ctx.hG_unit _ hl).1
  have hUR := mul_eq_one_comm.mp hU
  obtain ⟨R,hR,_,_,_,_⟩ := letter_component_image ctx h (adjLocal l) hAd c
  rw [adjLocal_matrix,Matrix.conjTranspose_conjTranspose] at hR
  have hBack := ((ProductRay.adj hU hMove).projector)
  rw [Matrix.conjTranspose_conjTranspose] at hBack
  have hZ : Wᴴ * busObs (proj z) * W = busObs (R - proj x) := by
    have e : proj z = mediatorSupportProj (compSet h.H h.hermitian c) - proj y := by
      rw [← hDecomp,add_sub_cancel_left]
    rw [e,busObs_sub,Matrix.mul_sub,Matrix.sub_mul,hR,hBack,busObs_sub]
  obtain ⟨w,hw,he⟩ := bare_rank_one_of_conjugated_ray
    (W := Wᴴ) (by simpa only [Matrix.conjTranspose_conjTranspose] using hUR) z hz
    (by simpa only [Matrix.conjTranspose_conjTranspose] using hZ)
  have hd : ProductRay (adjLocal l).toMatrix z w := by
    apply letter_ray_from_projector ctx (adjLocal l) hAd z w hz hw
    rw [adjLocal_matrix,Matrix.conjTranspose_conjTranspose,hZ,he]
  rw [adjLocal_matrix] at hd
  have he := ProductRay.adj (W := Wᴴ) (by simpa only [Matrix.conjTranspose_conjTranspose] using hUR) hd
  exact ⟨w,hw,by simpa only [Matrix.conjTranspose_conjTranspose] using he⟩

omit [DecidableEq B] [Nonempty B] in
private theorem UnitRay.exists_nonzero {x : Ray B} (hx : UnitRay x) : ∃ i, x i ≠ 0 := by
  by_contra! hn
  change (∑ k, star (x k) * x k) = 1 at hx
  simp [hn] at hx

private theorem localized_of_readable (ctx : QuantumContext B) (h : MatchingRayData ctx)
    (x : Ray B) (hx : UnitRay x) (hr : Readable ctx (busObs (proj x))) :
    ∃ d : GraphComp h.H h.hermitian, supportedOn (compSet h.H h.hermitian d) x := by
  obtain ⟨i,hi⟩ := hx.exists_nonzero
  exact ⟨compOf h.H h.hermitian i,fun k hk => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,ray_visible_localized ctx h x hr k i hk hi⟩⟩

omit [DecidableEq B] [Nonempty B] in
private theorem rayOrth_of_disjoint_support (x y : Ray B)
    (h : ∀ k, y k ≠ 0 → x k = 0) : rayPairing x y = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : y k = 0 <;> simp [hk,h]

private theorem pair_readable_reverse {ctx : QuantumContext B}
    (S : Finset (Bus B)) (x y : Ray B)
    (h : proj x + proj y = mediatorSupportProj S)
    (hx : Readable ctx (busObs (proj x))) : Readable ctx (busObs (proj y)) := by
  have he : proj y = mediatorSupportProj S - proj x := by rw [← h,add_sub_cancel_left]
  rw [he,busObs_sub]
  exact (readable_support ctx S).sub hx

private theorem readable_ray_transport {ctx : QuantumContext B}
    {W : Gate B} {x y : Ray B} (hW : W ∈ ctx.G) (h : ProductRay W x y)
    (hx : Readable ctx (busObs (proj x))) : Readable ctx (busObs (proj y)) :=
  h.projector ▸ hx.transport hW

omit [Nonempty B] in
private theorem pair_covers (S : Finset (Bus B)) (x y z : Ray B)
    (h : proj x + proj y = mediatorSupportProj S)
    (hx : rayPairing x z = 0) (hy : rayPairing y z = 0) :
    ∀ i ∈ S, z i = 0 := by
  have he := congrArg (fun P => P.mulVec z) h
  change (proj x + proj y).mulVec z = _ at he
  rw [Matrix.add_mulVec,rayOuter_mulVec,rayOuter_mulVec,hx,hy] at he
  intro i hi
  have he' := congrFun he i
  simpa [mediatorSupportProj,Matrix.mulVec_diagonal,hi] using he'.symm

private theorem localized_cross_arrival {ctx : QuantumContext B} {h : MatchingRayData ctx}
    {d e : GraphComp h.H h.hermitian} (hd : d ≠ e)
    (x y u v : Ray B) (hx : supportedOn (compSet h.H h.hermitian d) x)
    (hy : supportedOn (compSet h.H h.hermitian e) y)
    (W : Gate B) (hW : W ∈ ctx.G) (hu : ProductRay W x u) (hv : ProductRay W y v) :
    RayArrival ctx u v := by
  have hSep (a b : Bus B) (ha : x a ≠ 0) (hb : y b ≠ 0) :
      compOf h.H h.hermitian a ≠ compOf h.H h.hermitian b := fun he =>
    hd (((Finset.mem_filter.mp (hx a ha)).2).symm.trans
      (he.trans (Finset.mem_filter.mp (hy b hb)).2))
  exact ⟨W,hW,x,y,shadow_cross_rays ctx h x y hSep,
    shadow_cross_rays ctx h y x (fun a b ha hb => (hSep b a hb ha).symm),hu,hv⟩

private structure MarkedRay (ctx : QuantumContext B) (S : Finset (Bus B)) (x : Ray B) where
  other : Ray B
  unit : UnitRay other
  support : supportedOn S other
  orth : rayPairing other x = 0
  frame : proj x + proj other = mediatorSupportProj S
  arrival : RayArrival ctx x other

private def MarkedRay.reverse {ctx : QuantumContext B} {S : Finset (Bus B)}
    {x : Ray B} (m : MarkedRay ctx S x) (hx : UnitRay x) (hs : supportedOn S x) :
    MarkedRay ctx S m.other :=
  ⟨x,hx,hs,ray_inner_zero_swap _ _ m.orth,(add_comm _ _).trans m.frame,m.arrival.reverse⟩

private theorem letter_marked_route {ctx : QuantumContext B} {h : MatchingRayData ctx}
    (e : EdgeData ctx h) (x : Ray B) (hx : UnitRay x)
    (hs : supportedOn (compSet h.H h.hermitian e.c) x)
    (m : MarkedRay ctx (compSet h.H h.hermitian e.c) x)
    (l : LocalLetter B) (hl : l.toMatrix ∈ ctx.G) :
    ∃ y, UnitRay y ∧ ProductRay l.toMatrix x y := by
  cases l with
  | siteA g =>
    exact siteA_marked_ray ctx h e.c e.i e.j e.ne e.edge e.vertices x m.other hx hs m.support
      m.orth m.frame m.arrival g hl
  | siteB g =>
    obtain ⟨y,hy,hRoute⟩ := siteA_marked_ray ctx.swap h.swap e.c e.i e.j
      e.ne e.edge e.vertices x m.other hx hs m.support m.orth m.frame m.arrival.swap
      g ((liftA_mem_swap_iff ctx g).mpr hl)
    exact ⟨y,hy,by simpa only [LocalLetter.toMatrix,swap_liftA_ray] using hRoute.swap⟩

private theorem letter_isolated_route {ctx : QuantumContext B} {h : MatchingRayData ctx}
    (e : EdgeData ctx h) (d : GraphComp h.H h.hermitian) (hd : d ≠ e.c)
    (x : Ray B) (hx : UnitRay x) (hs : supportedOn (compSet h.H h.hermitian d) x)
    (l : LocalLetter B) (hl : l.toMatrix ∈ ctx.G) :
    ∃ y, UnitRay y ∧ ProductRay l.toMatrix x y := by
  obtain ⟨i,hi⟩ := hx.exists_nonzero
  have hId := (Finset.mem_filter.mp (hs i hi)).2
  have hIso := e.isolated i (fun he => hd (hId.symm.trans he))
  have hs' : supportedOn {i} x := (hId ▸ hIso) ▸ hs
  cases l with
  | siteA g => exact siteA_isolated_ray ctx h i hIso x hx hs' g hl
  | siteB g =>
    obtain ⟨y,hy,hRoute⟩ := siteA_isolated_ray ctx.swap h.swap i hIso
      x hx hs' g ((liftA_mem_swap_iff ctx g).mpr hl)
    exact ⟨y,hy,by simpa only [LocalLetter.toMatrix,swap_liftA_ray] using hRoute.swap⟩

omit [Nonempty B] in
private theorem orthogonal_pair_projection (i j : Bus B) (hij : i ≠ j) (x y : Ray B)
    (hx : UnitRay x) (hy : UnitRay y) (hxs : supportedOn {i,j} x)
    (hys : supportedOn {i,j} y) (hxy : rayPairing y x = 0) :
    proj x + proj y = mediatorSupportProj {i,j} := by
  obtain ⟨z,hz,hzs,hOrth,hzP⟩ := ray_pair_complement i j hij x hx hxs
  let a := rayPairing z y
  have hx0 := ray_inner_zero_swap y x hxy
  have e := congrArg (fun P => P.mulVec y) hzP
  change (proj x + proj z).mulVec y = _ at e
  rw [Matrix.add_mulVec,rayOuter_mulVec,rayOuter_mulVec,hx0] at e
  have hY (k : Bus B) : y k = z k * a := by
    have he := congrFun e k
    by_cases hk : k ∈ ({i,j} : Finset (Bus B))
    · have hk' : k = i ∨ k = j := by simpa using hk
      simpa [mediatorSupportProj,Matrix.mulVec_diagonal,hk',a] using he.symm
    · rw [show y k = 0 from by by_contra hn; exact hk (hys k hn),
        show z k = 0 from by by_contra hn; exact hk (hzs k hn),zero_mul]
  have hA : star a * a = 1 := by
    calc
      _ = rayPairing y y := by
        change star a * a = ∑ k, star (y k) * y k
        simp only [hY,star_mul']
        have hz' : ∑ k, star (z k) * z k = 1 := hz
        rw [← mul_one (star a * a),← hz',Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      _ = 1 := hy
  have hPY : proj y = proj z := by
    ext k l
    simp only [proj,rayOuter,Matrix.vecMulVec_apply,Pi.star_apply,hY,star_mul']
    rw [show z k * a * (star (z l) * star a) = (star a * a) * (z k * star (z l)) by ring,
      hA,one_mul]
  simpa only [hPY] using hzP

private def CarriesRay {ctx : QuantumContext B} {h : MatchingRayData ctx}
    (e : EdgeData ctx h) (d : GraphComp h.H h.hermitian) (x : Ray B) : Prop :=
  UnitRay x ∧ supportedOn (compSet h.H h.hermitian d) x ∧ Readable ctx (busObs (proj x)) ∧
    (d = e.c → Nonempty (MarkedRay ctx (compSet h.H h.hermitian e.c) x))

private theorem carry_arrival_into_edge {ctx : QuantumContext B} {h : MatchingRayData ctx}
    (e : EdgeData ctx h) (l : LocalLetter B) (hl : l.toMatrix ∈ ctx.G)
    (d : GraphComp h.H h.hermitian) (x y : Ray B)
    (hxs : supportedOn (compSet h.H h.hermitian d) x)
    (hy : UnitRay y) (hys : supportedOn (compSet h.H h.hermitian e.c) y)
    (hry : Readable ctx (busObs (proj y))) (hMove : ProductRay l.toMatrix x y)
    (hOther : ∀ z w : Ray B, supportedOn (compSet h.H h.hermitian e.c) z →
      rayPairing y z = 0 → ProductRay l.toMatrix w z → supportedOn (compSet h.H h.hermitian d) w → w = 0) :
    CarriesRay e e.c y := by
  obtain ⟨z,hz,hzs,hzy,hFrame⟩ := ray_pair_complement e.i e.j e.ne y hy
    (by simpa only [e.vertices] using hys)
  rw [← e.vertices] at hzs hFrame
  have hRead := pair_readable_reverse _ y z hFrame hry
  obtain ⟨w,hw,hRoute⟩ := pull_complement_ray ctx h l hl e.c x y z hz hMove hFrame
  have hU := (ctx.hG_unit _ hl).1
  have hRead' := readable_ray_transport (ctx.hG_adj _ hl) (ProductRay.adj hU hRoute) hRead
  obtain ⟨f,hfs⟩ := localized_of_readable ctx h w hw hRead'
  have hne : d ≠ f := by
    intro he
    obtain ⟨k,hk⟩ := hw.exists_nonzero
    exact hk (congrFun (hOther z w hzs (ray_inner_zero_swap z y hzy) hRoute (he.symm ▸ hfs)) k)
  exact ⟨hy,hys,hry,fun _ => ⟨⟨z,hz,hzs,hzy,hFrame,
    localized_cross_arrival hne x w y z hxs hfs l.toMatrix hl hMove hRoute⟩⟩⟩

private theorem letter_carries_ray {ctx : QuantumContext B} {h : MatchingRayData ctx}
    (e : EdgeData ctx h) (l : LocalLetter B) (hl : l.toMatrix ∈ ctx.G)
    (d : GraphComp h.H h.hermitian) (x : Ray B) (hx : CarriesRay e d x) :
    ∃ f y, ProductRay l.toMatrix x y ∧ CarriesRay e f y := by
  obtain ⟨hxu,hxs,hxr,hM⟩ := hx
  have hU := (ctx.hG_unit _ hl).1
  have hUR := mul_eq_one_comm.mp hU
  have hInv {a b u v : Ray B} (ha : ProductRay l.toMatrix a u) (hb : ProductRay l.toMatrix b v)
      (h : rayPairing u v = 0) : rayPairing a b = 0 :=
    (ProductRay.adj hU hb).orthogonal (by simpa only [Matrix.conjTranspose_conjTranspose] using hUR)
      (ProductRay.adj hU ha) h
  have hImage : ∃ y, UnitRay y ∧ ProductRay l.toMatrix x y := by
    by_cases hd : d = e.c
    · exact letter_marked_route e x hxu (hd ▸ hxs) (hM hd).some l hl
    · exact letter_isolated_route e d hd x hxu hxs l hl
  obtain ⟨y,hy,hRoute⟩ := hImage
  have hry := readable_ray_transport hl hRoute hxr
  obtain ⟨f,hys⟩ := localized_of_readable ctx h y hy hry
  by_cases hf : f = e.c
  · subst f
    refine ⟨e.c,y,hRoute,?_⟩
    by_cases hd : d = e.c
    · subst d
      let m := (hM rfl).some
      have hr := pair_readable_reverse _ x m.other m.frame hxr
      obtain ⟨v,hv,hMv⟩ := letter_marked_route e m.other m.unit m.support
        (m.reverse hxu hxs) l hl
      obtain ⟨b,hvs⟩ := localized_of_readable ctx h v hv (readable_ray_transport hl hMv hr)
      by_cases hb : b = e.c
      · subst b
        have ho := hRoute.orthogonal hU hMv m.orth
        have hF := orthogonal_pair_projection e.i e.j e.ne y v hy hv
          (by simpa only [e.vertices] using hys) (by simpa only [e.vertices] using hvs) ho
        rw [← e.vertices] at hF
        exact ⟨hy,hys,hry,fun _ => ⟨⟨v,hv,hvs,ho,hF,m.arrival.transport l.toMatrix hl hRoute hMv⟩⟩⟩
      · apply carry_arrival_into_edge e l hl e.c x y hxs hy hys hry hRoute
        intro z w hzs hz hw hws
        have hOv := rayOrth_of_disjoint_support v z (fun k hk => by
          by_contra hn
          exact hb (((Finset.mem_filter.mp (hvs k hn)).2).symm.trans (Finset.mem_filter.mp (hzs k hk)).2))
        funext k
        by_contra! hn
        exact hn (pair_covers _ x m.other w m.frame (hInv hRoute hw hz) (hInv hMv hw hOv) k (hws k hn))
    · apply carry_arrival_into_edge e l hl d x y hxs hy hys hry hRoute
      intro z w _ hz hw hws
      obtain ⟨i,hi⟩ := hxu.exists_nonzero
      have hId := (Finset.mem_filter.mp (hxs i hi)).2
      have hs := e.isolated i (fun he => hd (hId.symm.trans he))
      rw [hId] at hs
      have hp := hInv hRoute hw hz
      have h0 : w i = 0 := by
        have hEq : (∑ k, star (x k) * w k) = star (x i) * w i :=
          Finset.sum_eq_single i (fun k _ hk => by
            have hz : w k = 0 := by by_contra hn; exact hk (by simpa [hs] using hws k hn)
            simp [hz]) (by simp)
        exact (mul_eq_zero.mp (hEq.symm.trans hp)).resolve_left (star_ne_zero.mpr hi)
      funext k
      by_contra! hn
      have hki : k = i := by simpa [hs] using hws k hn
      exact hn (hki.symm ▸ h0)
  · exact ⟨f,y,hRoute,hy,hys,hry,fun he => (hf he).elim⟩

private theorem word_carries_ray {ctx : QuantumContext B} {h : MatchingRayData ctx}
    (e : EdgeData ctx h) (word : List (LocalLetter B))
    (hw : ∀ l ∈ word, l.toMatrix ∈ ctx.G) :
    ∀ d x, CarriesRay e d x → ∃ f y, ProductRay (localCircuit word) x y ∧ CarriesRay e f y := by
  induction word with
  | nil =>
    intro d x hx
    exact ⟨d,x,⟨1,1,by simp,by simp,by simp [localCircuit]⟩,hx⟩
  | cons l word ih =>
    intro d x hx
    obtain ⟨f,y,hy,hy'⟩ := letter_carries_ray e l (hw l (by simp)) d x hx
    obtain ⟨a,z,hz,hz'⟩ := ih (fun k hk => hw k (List.mem_cons_of_mem l hk)) f y hy'
    exact ⟨a,z,hy.mul hz,hz'⟩

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem busObs_injective {P Q : CMatrix (Bus B) (Bus B)} (h : busObs P = busObs Q) :
    P = Q := by
  ext i j
  simpa [busObs,Matrix.kroneckerMap_apply] using congrFun (congrFun h ((0,0),i)) ((0,0),j)

private theorem edge_projection_external {ctx : QuantumContext B} {h : MatchingRayData ctx}
    (e : EdgeData ctx h) (R : CMatrix (Bus B) (Bus B))
    (hRH : R.IsHermitian) (hSq : R * R = R) (hT : R.trace = 2)
    (hL : InStrictB2LReal h.H R) (hn : R ≠ mediatorSupportProj {e.i,e.j}) :
    ∃ t ∉ ({e.i,e.j} : Finset (Bus B)), R * proj (rayCoord t) = proj (rayCoord t) := by
  let S := ({e.i,e.j} : Finset (Bus B))
  obtain ⟨d, a, hForm⟩ := hL
  have hOff (t k : Bus B) (ht : t ∉ S) (hne : t ≠ k) : R t k = 0 := by
    have hZ : h.H t k = 0 := by
      by_contra hNZ
      rcases e.only t k hNZ with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp [S] at ht
    simp [hForm,Matrix.diagonal_apply_ne _ hne,hZ]
  have hOff' (k t : Bus B) (ht : t ∉ S) (hne : t ≠ k) : R k t = 0 := by
    have hh := congrFun (congrFun hRH.eq k) t
    simpa only [Matrix.conjTranspose_apply,hOff t k ht hne,star_zero] using hh.symm
  by_cases ht : ∃ t ∉ S, R t t ≠ 0
  · obtain ⟨t,ht,hNZ⟩ := ht
    have h1 : R t t = 1 := by
      have hq := congrFun (congrFun hSq t) t
      rw [Matrix.mul_apply,Finset.sum_eq_single t
        (fun k _ hk => by rw [hOff t k ht hk.symm,zero_mul]) (by simp)] at hq
      apply mul_left_cancel₀ hNZ
      simpa only [mul_one] using hq
    refine ⟨t,ht,?_⟩
    change R * rayOuter (rayCoord t) (rayCoord t) = rayOuter (rayCoord t) (rayCoord t)
    simp only [rayCoord,rayOuter_coordinate]
    ext k j
    rw [mediatorSupportProj,Matrix.mul_diagonal]
    by_cases hk : k = t <;> by_cases hj : j = t
    · subst k; subst j
      rw [Matrix.diagonal_apply_eq,h1,one_mul]
    · subst k
      have he : t ≠ j := Ne.symm hj
      rw [Matrix.diagonal_apply_ne _ he]
      simp [hj]
    · subst j
      rw [Matrix.diagonal_apply_ne _ hk,hOff' k t ht (Ne.symm hk),zero_mul]
    · by_cases hkj : k = j
      · subst j; simp [hk]
      · simp [hj,Matrix.diagonal_apply_ne _ hkj]
  · push_neg at ht
    exfalso
    apply hn
    have ht2 := hT
    change (∑ k, R k k) = 2 at ht2
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun k _ hk => ht k hk),
      show S = {e.i,e.j} from rfl,Finset.sum_pair e.ne] at ht2
    let Q := (1 : CMatrix (Bus B) (Bus B)) - R
    have hQ : Q.PosSemidef := by
      have hh : Qᴴ * Q = Q := by
        simp only [Q,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hRH.eq,
          Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,hSq,sub_self,sub_zero]
      simpa only [hh] using Matrix.posSemidef_conjTranspose_mul_self Q
    have hSum : Q e.i e.i + Q e.j e.j = 0 := by
      simp only [Q,Matrix.sub_apply,Matrix.one_apply_eq]
      linear_combination -ht2
    have h0 (k : Bus B) (hk : k ∈ S) : Q k k = 0 := by
      have hi := Complex.nonneg_iff.mp (hQ.diag_nonneg (i := e.i))
      have hj := Complex.nonneg_iff.mp (hQ.diag_nonneg (i := e.j))
      have hs := congrArg Complex.re hSum
      simp only [Complex.add_re,Complex.zero_re] at hs
      have hParts : (Q e.i e.i).re = 0 ∧ (Q e.j e.j).re = 0 := by
        constructor <;> linarith [hi.1,hj.1]
      rcases (by simpa [S] using hk : k = e.i ∨ k = e.j) with hki | hkj
      · rw [hki]
        exact Complex.ext (by simpa using hParts.1) (by simpa using hi.2.symm)
      · rw [hkj]
        exact Complex.ext (by simpa using hParts.2) (by simpa using hj.2.symm)
    ext k j
    by_cases hk : k ∈ S
    · have he := (posSemidef_row_zero_of_diag_zero Q hQ k (h0 k hk) j).1
      change (1 : CMatrix (Bus B) (Bus B)) k j - R k j = 0 at he
      have hr : R k j = (1 : CMatrix (Bus B) (Bus B)) k j := (sub_eq_zero.mp he).symm
      by_cases hkj : k = j
      · subst j
        rw [hr,Matrix.one_apply_eq,mediatorSupportProj,Matrix.diagonal_apply_eq,if_pos hk]
      · rw [hr,Matrix.one_apply_ne hkj,mediatorSupportProj,Matrix.diagonal_apply_ne _ hkj]
    · by_cases hj : k = j
      · subst j; rw [ht k hk,mediatorSupportProj,Matrix.diagonal_apply_eq,if_neg hk]
      · rw [hOff k j hk hj,mediatorSupportProj,Matrix.diagonal_apply_ne _ hj]

private theorem first_mark_of_component_motion {ctx : QuantumContext B} {h : MatchingRayData ctx}
    (e : EdgeData ctx h) (l : LocalLetter B) (hl : l.toMatrix ∈ ctx.G)
    (hn : ¬ Commute (busObs (mediatorSupportProj (compSet h.H h.hermitian e.c))) l.toMatrix) :
    ∃ x, CarriesRay e e.c x := by
  let W := l.toMatrix
  let S := compSet h.H h.hermitian e.c
  let E := busObs (mediatorSupportProj S)
  have hU := (ctx.hG_unit _ hl).1
  have hUR := mul_eq_one_comm.mp hU
  have hl' : (adjLocal l).toMatrix ∈ ctx.G := by
    rw [adjLocal_matrix]
    exact ctx.hG_adj _ hl
  obtain ⟨R,hEq,hRH,hRq,hRT,hRL⟩ := letter_component_image ctx h (adjLocal l) hl' e.c
  rw [adjLocal_matrix,Matrix.conjTranspose_conjTranspose] at hEq
  change Wᴴ * E * W = busObs R at hEq
  have hRN : R ≠ mediatorSupportProj {e.i,e.j} := by
    intro hr
    apply hn
    rw [hr,← e.vertices] at hEq
    change Wᴴ * E * W = E at hEq
    change E * W = W * E
    calc
      E * W = (W * Wᴴ) * E * W := by rw [show W * Wᴴ = 1 from hUR,Matrix.one_mul]
      _ = W * (Wᴴ * E * W) := by simp only [Matrix.mul_assoc]
      _ = W * E := congrArg (fun K => W * K) hEq
  have hRT' : R.trace = 2 := by simpa only [e.vertices,Finset.card_pair e.ne,Nat.cast_ofNat] using hRT
  obtain ⟨t,ht,hR⟩ := edge_projection_external e R hRH hRq hRT' hRL hRN
  let x : Ray B := rayCoord t
  have hxs : supportedOn (compSet h.H h.hermitian (compOf h.H h.hermitian t)) x := by
    intro k hk
    have he : k = t := by
      by_contra he
      exact hk (show (rayCoord t : Ray B) k = 0 from by simp [rayCoord,he])
    subst k
    simp [compSet]
  have hx : UnitRay x := by
    change (∑ k, star ((rayCoord t : Ray B) k) * (rayCoord t : Ray B) k) = 1
    simp [rayCoord,Pi.single_apply]
  have htc : compOf h.H h.hermitian t ≠ e.c := fun he =>
    ht (e.vertices ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
  obtain ⟨y,hy,hyW⟩ := letter_isolated_route e (compOf h.H h.hermitian t) htc x hx hxs l hl
  have hrx : Readable ctx (busObs (proj x)) := by
    rw [show proj x = mediatorSupportProj {t} from rayOuter_coordinate t]
    exact readable_support ctx _
  have hry := readable_ray_transport hl hyW hrx
  have hRR : busObs R * busObs (proj x) = busObs (proj x) := by
    rw [busObs,busObs,← Matrix.mul_kronecker_mul,Matrix.one_mul,hR]
  have he : E * busObs (proj y) = busObs (proj y) := by
    have hWW : E * W = W * busObs R := by
      have he := congrArg (fun P => W * P) hEq
      change W * (Wᴴ * E * W) = W * busObs R at he
      rwa [← Matrix.mul_assoc W,← Matrix.mul_assoc W,
        show W * Wᴴ = 1 from hUR,Matrix.one_mul] at he
    have hP : W * busObs (proj x) * Wᴴ = busObs (proj y) := hyW.projector
    rw [← hP,← Matrix.mul_assoc E,← Matrix.mul_assoc E,hWW,Matrix.mul_assoc W _ _,hRR]
  have hys : supportedOn S y := by
    intro k hk
    by_contra hn
    have he' := busObs_injective (by
      simpa only [E,busObs,← Matrix.mul_kronecker_mul,Matrix.one_mul] using he)
    have hd := congrFun (congrFun he' k) k
    simp [mediatorSupportProj,Matrix.diagonal_mul,hn,proj,rayOuter,
      Matrix.vecMulVec_apply,hk] at hd
  refine ⟨y,carry_arrival_into_edge e l hl _ x y hxs hy hys hry hyW ?_⟩
  intro z w _ hz hw hws
  have hInv := (ProductRay.adj hU hw).orthogonal
    (by simpa only [Matrix.conjTranspose_conjTranspose] using hUR) (ProductRay.adj hU hyW) hz
  have hwt : w t = 0 := by
    change (∑ k, star ((rayCoord t : Ray B) k) * w k) = 0 at hInv
    simpa [rayCoord,Pi.single_apply] using hInv
  have hi := e.isolated t htc
  funext k
  by_contra! hne
  have e : k = t := by simpa [hi] using hws k hne
  exact hne (e.symm ▸ hwt)

omit [Nonempty B] in
private theorem marked_ray_terminal_support (T : Gate B) (S D : Finset (Bus B))
    (x y u v : Ray B) (hFrame : proj x + proj y = mediatorSupportProj S)
    (hu : supportedOn D u) (hv : supportedOn D v)
    (hX : ProductRay T x u) (hY : ProductRay T y v) :
    ∀ k j, k ∉ D → j ∈ S → ∀ p q : Path, T (p,k) (q,j) = 0 := by
  have hP (w : Ray B) : busObs (proj w) = rayIn Path w * (rayIn Path w)ᴴ := by
    simpa only [Matrix.mul_one] using (rayIn_sandwich w w (1 : CMatrix Path Path)).symm
  have hFrame' : busObs (mediatorSupportProj S) =
      rayIn Path x * (rayIn Path x)ᴴ + rayIn Path y * (rayIn Path y)ᴴ := by
    rw [← hP,← hP,← hFrame]
    ext ⟨p,i⟩ ⟨q,j⟩
    simp only [busObs,Matrix.kroneckerMap_apply,Matrix.add_apply,mul_add]
  obtain ⟨A,F,_,_,ha⟩ := hX
  obtain ⟨C,Q,_,_,hb⟩ := hY
  intro k j hk hj p q
  have hu' : u k = 0 := by by_contra hn; exact hk (hu k hn)
  have hv' : v k = 0 := by by_contra hn; exact hk (hv k hn)
  have he : (T * busObs (mediatorSupportProj S)) (p,k) (q,j) = 0 := by
    rw [hFrame',Matrix.mul_add,← Matrix.mul_assoc T,← Matrix.mul_assoc T,ha,hb,Matrix.add_apply]
    simp [Matrix.mul_apply,rayIn,hu',hv']
  simpa only [mediatorSupport_busObs,Matrix.mul_diagonal,if_pos hj,mul_one] using he

private theorem terminal_no_small_destination {ctx : QuantumContext B} {h : MatchingRayData ctx}
    (e : EdgeData ctx h) (ho : e.i.1 = e.j.1) (D : Finset (Bus B)) (hD : D.card ≤ 2)
    (hSupp : ∀ k j, k ∉ D → j ∈ compSet h.H h.hermitian e.c → ∀ p q : Path,
      ctx.T (p,k) (q,j) = 0) : False := by
  have hrev : h.H e.j e.i ≠ 0 := by
    have he := congrFun (congrFun h.hermitian.eq e.j) e.i
    simpa only [Matrix.conjTranspose_apply, ← he] using star_ne_zero.mpr e.edge
  have hCover : ∃ a b : Bus B, a ≠ b ∧ D ⊆ {a,b} := by
    by_cases hTwo : D.card = 2
    · obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp hTwo
      exact ⟨a,b,hab,he ▸ Finset.Subset.refl _⟩
    · have hOne : D.card ≤ 1 := by omega
      by_cases hEmpty : D = ∅
      · exact ⟨e.i,e.j,e.ne,by simp [hEmpty]⟩
      · obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (by
          have hPos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEmpty)
          omega : D.card = 1)
        obtain ⟨b,hab⟩ : ∃ b : Bus B, a ≠ b := by
          by_cases he : a = e.i
          · exact ⟨e.j,he ▸ e.ne⟩
          · exact ⟨e.i,he⟩
        exact ⟨a,b,hab,by simp [ha]⟩
  obtain ⟨a,b,hab,hSub⟩ := hCover
  obtain ⟨k,hka,hkb,p,q,hNZ⟩ := r3_terminal_same_order_edge_requires_third_arrival_label
    ctx h.H h.diagonal_zero h.kernel e.i e.j a b hrev ho hab
  have hk : k ∉ D := fun hk => by simpa [hka,hkb] using hSub hk
  rcases hNZ with hi | hj
  · exact hi (hSupp k e.i hk (by simp [e.vertices]) p q)
  · exact hj (hSupp k e.j hk (by simp [e.vertices]) p q)

private theorem terminal_no_disjoint_ray_destination {ctx : QuantumContext B} {h : MatchingRayData ctx}
    (e : EdgeData ctx h) (hOrd : e.i.1 = e.j.1)
    (x y u v : Ray B) (hx : UnitRay x) (hy : UnitRay y)
    (hxs : supportedOn {e.i,e.j} x) (hys : supportedOn {e.i,e.j} y) (hxy : rayPairing y x = 0)
    (hX : ProductRay ctx.T x u) (hY : ProductRay ctx.T y v)
    (hSep : ∀ k, u k = 0 ∨ v k = 0) : False := by
  let X := rayOuter x y
  have hZeroTrace : X.trace = 0 := by
    change (∑ k, x k * star (y k)) = 0
    change (∑ k, star (y k) * x k) = 0 at hxy
    simpa only [mul_comm] using hxy
  have hK : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
    constructor
    · intro k
      obtain ⟨A,D,_,_,ha⟩ := hX
      obtain ⟨C,Q,_,_,hb⟩ := hY
      rw [compressedEffect_trace_eq_diag_sum]
      change ∑ p : Path, (ctx.T * (ctx.ω.matrix ⊗ₖ rayOuter x y) * ctx.Tᴴ) (p,k) (p,k) = 0
      have he : ctx.T * (ctx.ω.matrix ⊗ₖ rayOuter x y) * ctx.Tᴴ =
          ((A ⊗ₖ D) * ctx.ω.matrix * (C ⊗ₖ Q)ᴴ) ⊗ₖ rayOuter u v := by
        calc
          _ = (ctx.T * rayIn Path x) * ctx.ω.matrix * (ctx.T * rayIn Path y)ᴴ := by
            rw [← rayIn_sandwich]
            simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
          _ = _ := by
            rw [ha,hb,← rayIn_sandwich]
            simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
      rw [he]
      rcases hSep k with hz | hz <;>
        simp [Matrix.kroneckerMap_apply,rayOuter,Matrix.vecMulVec_apply,hz]
    · intro a
      rw [trace_orderProj_mul]
      have hh (k : Bus B) (hk : X k k ≠ 0) : k.1 = e.i.1 := by
        have hs := hxs k (left_ne_zero_of_mul hk)
        rcases (by simpa using hs : k = e.i ∨ k = e.j) with rfl | rfl
        · rfl
        · exact hOrd.symm
      by_cases he : a = e.i.1
      · have hr : X.trace = ∑ b : B, X (a,b) (a,b) := by
          change (∑ k : Qubit × B, X k k) = _
          rw [Fintype.sum_prod_type (f := fun k : Qubit × B => X k k),
            Finset.sum_eq_single a]
          · intro c _ hc
            exact Finset.sum_eq_zero fun b _ => by
              by_contra hn
              exact hc ((hh (c,b) hn).trans he.symm)
          · simp
        exact hr.symm.trans hZeroTrace
      · exact Finset.sum_eq_zero fun b _ => by
          by_contra hn
          exact he (hh (a,b) hn)
  obtain ⟨hDiag,hPhase⟩ := (h.kernel X).mp hK
  obtain ⟨r,hr⟩ := hx.exists_nonzero
  obtain ⟨s,hs⟩ := hy.exists_nonzero
  have hrs : r ≠ s := fun he => mul_ne_zero hr (star_ne_zero.mpr (he.symm ▸ hs)) (hDiag r)
  have hxr (k : Bus B) (hk : k ≠ r) : x k = 0 := by
    by_contra hn
    have hTwo (l : Bus B) (hl : l ∈ ({e.i,e.j} : Finset (Bus B))) : l = r ∨ l = s := by
      have hSet : ({r,s} : Finset (Bus B)) = {e.i,e.j} := by
        apply Finset.eq_of_subset_of_card_le
          (Finset.insert_subset (hxs r hr) (Finset.singleton_subset_iff.mpr (hys s hs)))
        simp [Finset.card_pair e.ne,Finset.card_pair hrs]
      rw [← hSet] at hl
      simpa using hl
    have hks := (hTwo k (hxs k hn)).resolve_left hk
    subst k
    exact mul_ne_zero hn (star_ne_zero.mpr hs) (hDiag s)
  have hys' (k : Bus B) (hk : k ≠ s) : y k = 0 := by
    by_contra hn
    have hSet : ({r,s} : Finset (Bus B)) = {e.i,e.j} := by
      apply Finset.eq_of_subset_of_card_le
        (Finset.insert_subset (hxs r hr) (Finset.singleton_subset_iff.mpr (hys s hs)))
      simp [Finset.card_pair e.ne,Finset.card_pair hrs]
    have hk' := hys k hn
    rw [← hSet] at hk'
    have hkr := (by simpa using hk' : k = r ∨ k = s).resolve_right hk
    subst k
    exact mul_ne_zero hr (star_ne_zero.mpr hn) (hDiag r)
  have hMat : X = Matrix.single r s (x r * star (y s)) := by
    ext k l
    change x k * star (y l) = Matrix.single r s (x r * star (y s)) k l
    by_cases hk : k = r
    · subst k
      by_cases hl : l = s
      · subst l
        simp
      · rw [Matrix.single_apply_of_col_ne _ _ (Ne.symm hl),hys' l hl,star_zero,mul_zero]
    · rw [Matrix.single_apply_of_row_ne (Ne.symm hk),hxr k hk,zero_mul]
  rw [hMat,Matrix.trace_mul_single] at hPhase
  have he : h.H s r ≠ 0 := by
    rcases (by simpa using hxs r hr : r = e.i ∨ r = e.j) with er | er <;>
      rcases (by simpa using hys s hs : s = e.i ∨ s = e.j) with es | es
    · exact (hrs (er.trans es.symm)).elim
    · rw [er,es]
      have ee := congrFun (congrFun h.hermitian.eq e.j) e.i
      simpa only [Matrix.conjTranspose_apply,← ee] using star_ne_zero.mpr e.edge
    · simpa only [er,es] using e.edge
    · exact (hrs (er.trans es.symm)).elim
  change h.H s r * (x r * star (y s)) = 0 at hPhase
  exact mul_ne_zero he (mul_ne_zero hr (star_ne_zero.mpr hs)) hPhase

private theorem same_order_one_edge_impossible (ctx : QuantumContext B) (h : MatchingRayData ctx)
    (e : EdgeData ctx h) (hOrd : e.i.1 = e.j.1)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) : False := by
  let S := compSet h.H h.hermitian e.c
  let P := busObs (mediatorSupportProj S)
  by_cases hFixed : ∀ l ∈ word, Commute P l.toMatrix
  · have hAll : Commute P (localCircuit word) := by
      clear hT hWord
      induction word with
      | nil => exact Commute.one_right P
      | cons l word ih =>
        exact (ih (fun k hk => hFixed k (List.mem_cons_of_mem l hk))).mul_right (hFixed l (by simp))
    rw [hT] at hAll
    apply terminal_no_small_destination e hOrd S (h.small _)
    intro k j hk hj p q
    have he := congrFun (congrFun hAll.eq (p,k)) (q,j)
    change k ∉ S at hk
    change j ∈ S at hj
    simpa only [P,mediatorSupport_busObs,Matrix.diagonal_mul,Matrix.mul_diagonal,
      if_neg hk,if_pos hj,zero_mul,mul_one] using he.symm
  · push_neg at hFixed
    obtain ⟨l,hl,hn⟩ := hFixed
    obtain ⟨x,hx⟩ := first_mark_of_component_motion e l (hWord l hl) hn
    let m := (hx.2.2.2 rfl).some
    have hy : CarriesRay e e.c m.other := ⟨m.unit,m.support,
      pair_readable_reverse _ x m.other m.frame hx.2.2.1,fun _ => ⟨m.reverse hx.1 hx.2.1⟩⟩
    obtain ⟨d,u,hU,hu⟩ := word_carries_ray e word hWord e.c x hx
    obtain ⟨f,v,hV,hv⟩ := word_carries_ray e word hWord e.c m.other hy
    rw [hT] at hU hV
    by_cases hd : d = f
    · subst f
      exact terminal_no_small_destination e hOrd _ (h.small _)
        (marked_ray_terminal_support ctx.T S _ x m.other u v m.frame hu.2.1 hv.2.1 hU hV)
    · apply terminal_no_disjoint_ray_destination e hOrd x m.other u v hx.1 m.unit
        (by simpa only [e.vertices] using hx.2.1) (by simpa only [e.vertices] using m.support)
        m.orth hU hV
      intro k
      by_cases ho : u k = 0
      · exact Or.inl ho
      · refine Or.inr (by_contra fun hn => hd
          (((Finset.mem_filter.mp (hu.2.1 k ho)).2).symm.trans (Finset.mem_filter.mp (hv.2.1 k hn)).2))


/-- Literal positive GIE is excluded on the entire inactive-equatorial
branch, including the unique same-order edge with an active tilted site. -/
theorem quantum_model_r3_equatorial_tilted_le2_all_inactive_equatorial_not_gie
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hBranch : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (ctx : QuantumContext (Fin rest)),
        ctx.ω = m.point.matter → ctx.T = reindexedCircuit m e m.core.word →
        ∃ _h : EquatorialTiltedMatchingContext ctx,
          rest = 1 ∨ ∀ g, localLiftA g ∈ ctx.G → HasDiagonalMediatorOrbit g) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest,hrest,e,ctx,word,hOrder,hω,hWord,hT,hCirc,hOut⟩ :=
    quantum_model_to_context_with_native_layout kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨h,hOne | hA⟩ := hBranch rest hrest e ctx hω hCirc
  · subst rest
    exact (no_matching_of_single_bus kappa m hBase hShadow hBg e hOrder ctx hω hCirc h).elim
  by_cases hCount : 2 ≤ h.edgeCount
  · exact (no_terminal_of_inactive_equatorial_ge2 h hCount hA word hT hWord).elim
  by_cases hActive : ∃ g, localLiftB g ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit g
  · obtain ⟨k,hk,hAct⟩ := hActive
    have hPos := edgeCount_pos h
    obtain ⟨c,u,v,he,hC,hOnly⟩ := unique_edge_data h (by omega)
    by_cases hSame : u.1 = v.1
    · let rayData := matchingRayDataOfInactiveA h hA
      exact (same_order_one_edge_impossible ctx rayData
        ⟨c,u,v,fun eq => he (eq ▸ h.diagonal_zero u),he,hC,hOnly⟩ hSame word hWord hT).elim
    · obtain ⟨K,f,_,_,_,_,_,hCompare⟩ :=
        ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hOrder ctx hω hCirc
      exact (cross_order_one_edge_impossible h c u v he hC hOnly hSame
        hA k hk hAct word hT hWord (K * ctx.ω.matrix) f hCompare).elim
  · apply not_gie_of_ppt_return m
    rw [← hOut,← hT]
    exact r3_le2_full_word_ppt_of_inactive_sites ctx h.H h.hermitian h.diagonal_zero h.nonzero
      h.kernel h.small ((h.sliceA _).mpr (by simp)) ((h.sliceA _).mpr (by simp))
      ((h.sliceB _).mpr (by simp)) ((h.sliceB _).mpr (by simp)) hA
      (fun g hg => by by_contra hn; exact hActive ⟨g,hg,hn⟩) word hWord
      _ (m.point.mediator.reindex e).positive

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchCloseAll

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchCloseAll

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2R3Le2FinishAll HeadlineShadowGQuantumB2NativeComponents
open HeadlineShadowGQuantumB2NativeComponentsClose
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private comparisonReflection comparisonReflection_hermitian
  compressedEffect_commutes_of_reflection diagonal_commute_entry
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private terminal_population_contrast from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- The weighted reached comparison conjugates the whole prepared mediator
family by the same diagonal sign, including for singular preparations. -/
theorem reachedOrderReflection_conjugates_preparation (ctx : QuantumContext B)
    (K : CMatrix Path Path) (f : Qubit × B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hK : K.IsHermitian)
    (hComm : Commute K ctx.ω.matrix) (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hWeighted : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (X : CMatrix (Qubit × B) (Qubit × B)) :
    reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ X) * reachedOrderReflection ctx =
      ctx.ω.matrix ⊗ₖ (Matrix.diagonal f * X * Matrix.diagonal f) := by
  let J := reachedOrderReflection ctx
  let S := ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))
  let F := Matrix.diagonal f
  have hJ : Jᴴ = J := (comparisonReflection_hermitian ctx).eq
  have hS : Sᴴ = S := by
    simp [S, Matrix.conjTranspose_kronecker, ctx.ω.positive.isHermitian.eq]
  have hF : Fᴴ = F := by
    rw [show F = Matrix.diagonal f from rfl, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    rcases hf i with he | he <;> simp [he]
  have hA : (K * ctx.ω.matrix)ᴴ = K * ctx.ω.matrix := by
    rw [Matrix.conjTranspose_mul, hK.eq, ctx.ω.positive.isHermitian.eq, ← hComm.eq]
  have hRight : S * J = (K * ctx.ω.matrix) ⊗ₖ F := by
    have he := congrArg Matrix.conjTranspose hWeighted
    change (J * S)ᴴ = ((K * ctx.ω.matrix) ⊗ₖ F)ᴴ at he
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, hJ, hS, hA, hF]
      using he
  have hLeft : J * (ctx.ω.matrix ⊗ₖ X) = (K ⊗ₖ (F * X)) * S := by
    calc
      _ = J * (S * ((1 : CMatrix Path Path) ⊗ₖ X)) := by
        simp only [S, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      _ = _ := by
        rw [← Matrix.mul_assoc, show J * S = (K * ctx.ω.matrix) ⊗ₖ F from hWeighted]
        simp only [S, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  change J * (ctx.ω.matrix ⊗ₖ X) * J = ctx.ω.matrix ⊗ₖ (F * X * F)
  rw [hLeft, Matrix.mul_assoc, hRight, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_assoc K K, hSq]

/-- Strict phase edges lie within reached sign classes. No hypothesis on the
size of a phase component or the local circuit alphabet is needed. -/
theorem strict_phase_reached_sign_constant_on_edges (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B))
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Qubit × B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hConj : ∀ X : CMatrix (Qubit × B) (Qubit × B),
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ X) * reachedOrderReflection ctx =
        ctx.ω.matrix ⊗ₖ (Matrix.diagonal f * X * Matrix.diagonal f))
    (i j : Qubit × B) (he : H i j ≠ 0) : f i = f j := by
  by_contra hne
  have hij : i ≠ j := fun h => hne (congrArg f h)
  have hPop := compressedEffect_commutes_of_reflection ctx f hf hConj
  have hUnit : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit j i) := by
    constructor
    · intro k
      rw [trace_mul_matUnit]
      exact by_contra fun hn => hne (diagonal_commute_entry (hPop k) hn)
    · intro c
      rw [trace_mul_matUnit]
      simp [orderProj, Matrix.diagonal_apply_ne _ hij]
  exact he (by simpa only [trace_mul_matUnit] using ((hKer _).mp hUnit).2)

private theorem strict_phase_reached_sign_nonconstant (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (A : CMatrix Path Path) (hA : A.IsHermitian) (f : Qubit × B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b, f (0,b) = -f (1,b))
    (hWeighted : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) = A ⊗ₖ Matrix.diagonal f) :
    ∃ b c : B, f (0,b) ≠ f (0,c) := by
  have hStrict : ¬ IsDiagonalB1 ctx := by
    intro hB1
    obtain ⟨k,i,j,hij,he⟩ := r3_terminal_has_nondiagonal_population ctx H hDiag hNe hKer
    exact he ((isDiagonalB1_iff_effects_diag ctx).mp hB1 k i j hij)
  rcases quantum_shadow_dichotomy ctx with h | ⟨_,_,_,_,_,_,hInd⟩
  · exact (hStrict h).elim
  by_contra! hConst
  let b₀ : B := Classical.choice inferInstance
  let s (i : Qubit × B) : ℝ := if i.1 = 0 then 1 else -1
  let r : ℂ := A.trace * f (0,b₀)
  let E := compressedEffect ctx.ω.matrix ctx.T
  let P := orderProj (B := B) 0
  have hSign (i : Qubit × B) : f i = (s i : ℂ) * f (0,b₀) := by
    obtain ⟨c,b⟩ := i
    fin_cases c
    · simpa [s] using hConst b b₀
    · have he := congrArg Neg.neg ((hOpp b).symm.trans (hConst b b₀))
      simpa [s] using he
  have hSigned : ∑ i, s i • E i = r • ((2 : ℝ) • P - 1) := by
    ext i j
    have he := terminal_population_contrast ctx A f hWeighted (matUnit j i)
    simp only [trace_mul_matUnit] at he
    have hCast (k : Qubit × B) :
        (if k.1 = 0 then (1 : ℂ) else -1) = (s k : ℂ) := by
      by_cases hk : k.1 = 0 <;> simp [s,hk]
    simp_rw [hCast] at he
    have hP (k : Qubit × B) : (s k : ℂ) = ((2 : ℝ) • P - 1) k k := by
      by_cases hk : k.1 = 0 <;>
        norm_num [s,P,orderProj,hk,Matrix.sub_apply,Matrix.smul_apply]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [he]
    by_cases hij : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq, hSign, ← hP]
      dsimp only [r]
      ring
    · simp [P,orderProj,Matrix.sub_apply,Matrix.smul_apply,hij]
  have hSum : ∑ i, E i = 1 :=
    sum_compressedEffect_univ ctx.ω.matrix ctx.ω.trace_one ctx.T (ctx.hG_unit _ ctx.hT_mem).1
  have hReal : (r.re : ℂ) = r := by
    have ht : star A.trace = A.trace := by rw [← Matrix.trace_conjTranspose, hA.eq]
    have ht' : A.trace.im = 0 := by
      have hi := congrArg Complex.im ht
      rw [Complex.star_def, Complex.conj_im] at hi
      linarith
    have hf' : (f (0,b₀)).im = 0 := by rcases hf (0,b₀) with he | he <;> simp [he]
    exact Complex.ext (by simp) (by simp [r, Complex.mul_im, ht', hf'])
  let coeff : Option (Qubit × B) → ℝ := Option.elim' (-(r.re * 2)) (fun i => s i + r.re)
  have hc : ∑ i, coeff i • Option.elim' P E i = 0 := by
    rw [Fintype.sum_option]
    change (-(r.re * 2)) • P + ∑ i, (s i + r.re) • E i = 0
    have hSignedReal : ∑ i, s i • E i = r.re • ((2 : ℝ) • P - 1) := by
      rw [hSigned]
      ext i j
      simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, hReal]
    simp_rw [add_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hSignedReal, hSum]
    rw [smul_sub, smul_smul, neg_smul, sub_add_cancel, neg_add_cancel]
  have h0 := (Fintype.linearIndependent_iff.mp hInd) coeff hc none
  change -(r.re * 2) = 0 at h0
  have hr : r.re = 0 := by linarith
  have hk := (Fintype.linearIndependent_iff.mp hInd) coeff hc (some (0,b₀))
  change s (0,b₀) + r.re = 0 at hk
  norm_num [s,hr] at hk

/-- For the literal reached comparison, the same sign is constant on
every strict phase edge and nonconstant on each physical order. -/
theorem ctx_reached_comparison_strict_phase_all_bus
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ∃ f : Qubit × Fin rest → ℂ,
      (∀ i, f i = 1 ∨ f i = -1) ∧ (∀ b, f (0,b) = -f (1,b)) ∧
      (∀ i j, H i j ≠ 0 → f i = f j) ∧ (∀ a, ∃ b c, f (a,b) ≠ f (a,c)) := by
  obtain ⟨K,f,hf,hOpp,hK,hComm,hSq,hWeighted⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hOrder ctx hω hT
  have hConj := reachedOrderReflection_conjugates_preparation ctx K f hf hK hComm hSq hWeighted
  have hA : (K * ctx.ω.matrix).IsHermitian := by
    show (K * ctx.ω.matrix)ᴴ = K * ctx.ω.matrix
    rw [Matrix.conjTranspose_mul, hK.eq, ctx.ω.positive.isHermitian.eq, ← hComm.eq]
  obtain ⟨b,c,hbc⟩ :=
    strict_phase_reached_sign_nonconstant ctx H hDiag hNe hKer _ hA f hf hOpp hWeighted
  refine ⟨f,hf,hOpp,strict_phase_reached_sign_constant_on_edges ctx H hKer f hf hConj,?_⟩
  intro a
  refine ⟨b,c,?_⟩
  fin_cases a
  · exact hbc
  · intro he
    change f (1,b) = f (1,c) at he
    apply hbc
    rw [hOpp b, hOpp c, he]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Strict phase edges never join the two orders at one bus value. -/
theorem strict_phase_no_same_bus_edges
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0)
    (f : Qubit × B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hOpp : ∀ b, f (0,b) = -f (1,b)) (hEdge : ∀ i j, H i j ≠ 0 → f i = f j)
    (i j : Qubit × B) (he : H i j ≠ 0) : i.2 ≠ j.2 := by
  rintro hb
  obtain ⟨a,b⟩ := i
  obtain ⟨c,d⟩ := j
  change b = d at hb
  subst d
  have hDiff : f (0,b) ≠ f (1,b) := by
    rcases hf (1,b) with h | h <;> norm_num [hOpp b,h]
  have hs := hEdge _ _ he
  fin_cases a <;> fin_cases c
  · exact he (hDiag _)
  · exact hDiff hs
  · exact hDiff hs.symm
  · exact he (hDiag _)

/-- On two bus values the reached classes are the two cross-order pairs,
so every strict phase edge changes both order and bus value. -/
theorem strict_phase_two_bus_cross_order_edges
    (H : CMatrix (Qubit × Fin 2) (Qubit × Fin 2)) (hDiag : ∀ i, H i i = 0)
    (f : Qubit × Fin 2 → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hOpp : ∀ b, f (0,b) = -f (1,b)) (hEdge : ∀ i j, H i j ≠ 0 → f i = f j)
    (hVar : ∀ a, ∃ b c, f (a,b) ≠ f (a,c))
    (i j : Qubit × Fin 2) (he : H i j ≠ 0) : i.1 ≠ j.1 ∧ i.2 ≠ j.2 := by
  have hb := strict_phase_no_same_bus_edges H hDiag f hf hOpp hEdge i j he
  refine ⟨?_,hb⟩
  obtain ⟨a,b⟩ := i
  obtain ⟨c,d⟩ := j
  change a ≠ c
  rintro rfl
  obtain ⟨u,v,hne⟩ := hVar a
  have hs := hEdge _ _ he
  change b ≠ d at hb
  change f (a,b) = f (a,d) at hs
  fin_cases b <;> fin_cases d <;> fin_cases u <;> fin_cases v <;> simp_all

/-- Literal strict phase edges change bus value on every finite bus. With
two bus values they also change physical order. -/
theorem ctx_reached_comparison_strict_phase_edge_exclusions
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i j : Qubit × Fin rest) (he : H i j ≠ 0) :
    i.2 ≠ j.2 ∧ (rest = 2 → i.1 ≠ j.1) := by
  obtain ⟨f,hf,hOpp,hEdge,hVar⟩ :=
    ctx_reached_comparison_strict_phase_all_bus kappa m hBase hShadow hBg e hOrder
      ctx hω hT H hDiag hNe hKer
  refine ⟨strict_phase_no_same_bus_edges H hDiag f hf hOpp hEdge i j he,?_⟩
  intro hTwo
  subst rest
  exact (strict_phase_two_bus_cross_order_edges H hDiag f hf hOpp hEdge hVar i j he).1

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchCloseAll
