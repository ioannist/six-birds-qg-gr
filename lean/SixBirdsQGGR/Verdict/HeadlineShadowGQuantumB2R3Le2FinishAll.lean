import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master

/-! Terminal and transport constraints for rank-three tilted matchings. -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2FinishAll

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3PureChoi
open HeadlineShadowGQuantumB2R3Full HeadlineShadowGQuantumB2R3G16AndLe2
open HeadlineShadowGQuantumB2R3Le2Close HeadlineShadowGQuantumB2R3Le2Master
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private abbrev Bus (B : Type) := Qubit × B
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)

open private siteA_monomial_of_two_edges from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close
open private liftA_mem_swap_iff monomial_columns_of_empty_split small_component_vertices swap_kernel
  localLiftA_support from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private three_edges_have_two from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master

/-- The defining terminal populations must read at least one off-diagonal
entry of a nonzero matching phase. -/
theorem r3_terminal_has_nondiagonal_population
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B))
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0) :
    ∃ m i j, i ≠ j ∧ compressedEffect ctx.ω.matrix ctx.T m i j ≠ 0 := by
  by_contra! hPop
  obtain ⟨i,j,he⟩ : ∃ i j, H i j ≠ 0 := by
    by_contra! hZero
    exact hNe (Matrix.ext hZero)
  have hij : i ≠ j := fun e => he (e ▸ hDiag i)
  let X : CMatrix (Bus B) (Bus B) := Matrix.single j i 1
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
    constructor
    · intro m
      simpa [X, Matrix.trace_mul_single] using hPop m i j hij
    · intro c
      simp [X, Matrix.trace_mul_single, orderProj, Matrix.diagonal_apply_ne _ hij]
  exact he (by simpa [X, Matrix.trace_mul_single] using ((hKern X).mp hX).2)

/-- A realized terminal rules out an active tilted alphabet on either site
of a matching with at least three phase edges. -/
theorem r3_le2_tilted_tilted_ge3_edges_inactive_of_terminal_word
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hLe2 : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (hCount : 3 ≤ ((Finset.univ : Finset (GraphComp H hH)).filter
      (fun c => (compSet H hH c).card = 2)).card)
    (lamA lamB : ℝ) (hloA : -1 < lamA) (hhiA : lamA < 0)
    (hloB : -1 < lamB) (hhiB : lamB < 0)
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + (lamA : ℂ) * Y 1 1 = 0)
    (hSliceB : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + (lamB : ℂ) * Y 1 1 = 0)
    (terminal : List (LocalLetter B)) (hTerminal : localCircuit terminal = ctx.T)
    (hLetters : ∀ l ∈ terminal, l.toMatrix ∈ ctx.G) :
    (∀ g, localLiftA g ∈ ctx.G → HasDiagonalMediatorOrbit g) ∧
      (∀ g, localLiftB g ∈ ctx.G → HasDiagonalMediatorOrbit g) := by
  have hNone : ¬ ((∃ g, localLiftA g ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit g) ∨
      (∃ g, localLiftB g ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit g)) := by
    intro hSome
    have hPop := (r3_tilted_tilted_ge3_edges_word_transport_and_population ctx H hH
      hDiag hNe hKern hLe2 hCount lamA lamB hloA hhiA hloB hhiB hSliceA hSliceB
      hSome terminal hLetters).2
    rw [hTerminal] at hPop
    obtain ⟨m,i,j,hij,he⟩ := r3_terminal_has_nondiagonal_population ctx H hDiag hNe hKern
    exact he (hPop m i j hij)
  constructor
  · intro g hg
    by_contra hn
    exact hNone (Or.inl ⟨g,hg,hn⟩)
  · intro g hg
    by_contra hn
    exact hNone (Or.inr ⟨g,hg,hn⟩)

private theorem no_terminal_word_of_two_inactive_sites
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hCount : 2 ≤ ((Finset.univ : Finset (GraphComp H hH)).filter
      (fun c => (compSet H hH c).card = 2)).card)
    (hA : ∀ g, localLiftA g ∈ ctx.G → HasDiagonalMediatorOrbit g)
    (hB : ∀ g, localLiftB g ∈ ctx.G → HasDiagonalMediatorOrbit g)
    (terminal : List (LocalLetter B)) (hTerminal : localCircuit terminal = ctx.T)
    (hLetters : ∀ l ∈ terminal, l.toMatrix ∈ ctx.G) : False := by
  obtain ⟨u,v,x,y,he,hf,hcd⟩ := three_edges_have_two H hH hCount
  have hMono : ∀ l ∈ terminal, match l with
      | .siteA g => IsR3SplitOrLocal g ∅
      | .siteB g => IsR3SplitOrLocal g ∅ := by
    intro l hl
    have hMem := hLetters l hl
    cases l with
    | siteA g =>
        exact siteA_monomial_of_two_edges ctx H hH hDiag hNe hKern u v x y he hf hcd g hMem
          (hA g hMem)
    | siteB g =>
        have hg := (liftA_mem_swap_iff ctx g).mpr hMem
        exact siteA_monomial_of_two_edges ctx.swap H hH hDiag hNe
          (fun X => (swap_kernel ctx X).trans (hKern X)) u v x y he hf hcd g hg (hB g hMem)
  obtain ⟨m,p,r,s,hr,hs⟩ := r3_terminal_edge_arrival_witness ctx H hKern v u
    (fun e => he (e ▸ hDiag u)) he
  have hColumns : ∀ l ∈ terminal, match l with
      | .siteA g => ∃ (π : Bus B ≃ Bus B) (U : Bus B → CMatrix Qubit Qubit),
          (∀ i, (U i)ᴴ * U i = 1 ∧ U i * (U i)ᴴ = 1) ∧
          ∀ a m b i, g (a,m) (b,i) = if m = π i then U i a b else 0
      | .siteB g => ∃ (π : Bus B ≃ Bus B) (U : Bus B → CMatrix Qubit Qubit),
          (∀ i, (U i)ᴴ * U i = 1 ∧ U i * (U i)ᴴ = 1) ∧
          ∀ a m b i, g (a,m) (b,i) = if m = π i then U i a b else 0 := by
    have getColumns (g : SiteGate B) (hU : gᴴ * g = 1) (hM : IsR3SplitOrLocal g ∅) :
        ∃ (π : Bus B ≃ Bus B) (U : Bus B → CMatrix Qubit Qubit),
          (∀ i, (U i)ᴴ * U i = 1 ∧ U i * (U i)ᴴ = 1) ∧
          ∀ a m b i, g (a,m) (b,i) = if m = π i then U i a b else 0 := by
      obtain ⟨π,U,hU,hForm⟩ := monomial_columns_of_empty_split g hU hM
      exact ⟨π,U,fun i => ⟨hU i, mul_eq_one_comm.mp (hU i)⟩,hForm⟩
    intro l hl
    have hL := hMono l hl
    have hMem := hLetters l hl
    cases l with
    | siteA g => exact getColumns g (localLiftA_unitary_left g (ctx.hG_unit _ hMem).1) hL
    | siteB g =>
        exact getColumns g (localLiftA_unitary_left g
          (ctx.swap.hG_unit _ ((liftA_mem_swap_iff ctx g).mpr hMem)).1) hL
  obtain ⟨π,U,V,_,_,hForm⟩ := localCircuit_monomial_local_controlled terminal hColumns
  have hr' : m = π v := by
    by_contra hn
    apply hr
    rw [← hTerminal, hForm, if_neg hn]
  have hs' : m = π u := by
    by_contra hn
    apply hs
    rw [← hTerminal, hForm, if_neg hn]
  exact he (((π.injective (hr'.symm.trans hs')).symm) ▸ hDiag u)

/-- A matching with at least three edges is impossible when its defining
terminal is a legal local word. The inactive alphabets also give diagonal
terminal populations, since two phase edges force inactive letters to
be monomial. -/
theorem r3_le2_tilted_tilted_ge3_edges_no_terminal_word
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hLe2 : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (hCount : 3 ≤ ((Finset.univ : Finset (GraphComp H hH)).filter
      (fun c => (compSet H hH c).card = 2)).card)
    (lamA lamB : ℝ) (hloA : -1 < lamA) (hhiA : lamA < 0)
    (hloB : -1 < lamB) (hhiB : lamB < 0)
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + (lamA : ℂ) * Y 1 1 = 0)
    (hSliceB : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + (lamB : ℂ) * Y 1 1 = 0)
    (terminal : List (LocalLetter B)) (hTerminal : localCircuit terminal = ctx.T)
    (hLetters : ∀ l ∈ terminal, l.toMatrix ∈ ctx.G) :
    False := by
  obtain ⟨hA,hB⟩ := r3_le2_tilted_tilted_ge3_edges_inactive_of_terminal_word ctx H hH
    hDiag hNe hKern hLe2 hCount lamA lamB hloA hhiA hloB hhiB hSliceA hSliceB
    terminal hTerminal hLetters
  exact no_terminal_word_of_two_inactive_sites ctx H hH hDiag hNe hKern (by omega)
    hA hB terminal hTerminal hLetters

/-- Full-word PPT in the literal ≥3-edge setting supplied by
`quantum_model_to_context`, which realizes the defining terminal. -/
theorem r3_le2_tilted_tilted_ge3_edges_full_word_ppt_of_terminal_word
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hLe2 : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (hCount : 3 ≤ ((Finset.univ : Finset (GraphComp H hH)).filter
      (fun c => (compSet H hH c).card = 2)).card)
    (lamA lamB : ℝ) (hloA : -1 < lamA) (hhiA : lamA < 0)
    (hloB : -1 < lamB) (hhiB : lamB < 0)
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + (lamA : ℂ) * Y 1 1 = 0)
    (hSliceB : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + (lamB : ℂ) * Y 1 1 = 0)
    (terminal : List (LocalLetter B)) (hTerminal : localCircuit terminal = ctx.T)
    (hLetters : ∀ l ∈ terminal, l.toMatrix ∈ ctx.G)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef := by
  obtain ⟨hA,hB⟩ := r3_le2_tilted_tilted_ge3_edges_inactive_of_terminal_word ctx H hH
    hDiag hNe hKern hLe2 hCount lamA lamB hloA hhiA hloB hhiB hSliceA hSliceB
    terminal hTerminal hLetters
  exact r3_le2_full_word_ppt_of_inactive_sites ctx H hH hDiag hNe hKern hLe2
    ((hSliceA _).mpr (by simp)) ((hSliceA _).mpr (by simp))
    ((hSliceB _).mpr (by simp)) ((hSliceB _).mpr (by simp)) hA hB word hWord ρ hρ

/-- The literal headline context comes with a legal realization of its
terminal, so the three-edge tilted matching cannot occur in that
representation of a native model. -/
theorem quantum_model_r3_tilted_tilted_ge3_edges_exclusion
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum) :
    ∃ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∃ ctx : QuantumContext (Fin rest),
        ctx.ω = m.point.matter ∧ ctx.T = reindexedCircuit m e m.core.word ∧
        (∀ (H : CMatrix (Bus (Fin rest)) (Bus (Fin rest))) (hH : H.IsHermitian),
          (∀ i, H i i = 0) → H ≠ 0 →
          (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
            (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0) →
          (∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2) →
          3 ≤ ((Finset.univ : Finset (GraphComp H hH)).filter
            (fun c => (compSet H hH c).card = 2)).card →
          ∀ lamA lamB : ℝ, -1 < lamA → lamA < 0 → -1 < lamB → lamB < 0 →
          (∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
            Y 0 0 + (lamA : ℂ) * Y 1 1 = 0) →
          (∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
            Y 0 0 + (lamB : ℂ) * Y 1 1 = 0) → False) := by
  obtain ⟨rest,hrest,e,ctx,word,hw,hWord,hT,hCirc,_⟩ :=
    quantum_model_to_context kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  refine ⟨rest,hrest,e,ctx,hw,hCirc,?_⟩
  intro H hH hDiag hNe hKern hLe2 hCount lamA lamB hloA hhiA hloB hhiB hA hB
  exact r3_le2_tilted_tilted_ge3_edges_no_terminal_word ctx H hH hDiag hNe hKern hLe2
    hCount lamA lamB hloA hhiA hloB hhiB hA hB word hT hWord

section IsolatedVertices

open private siteSupport support_intertwiner_entries siteSupport_diagonal cut_of_component
  pureChoi_has_active_edge support_injective eq_of_equal_site_conjugates
  moveSupport_of_monomial diagonalOrbit_of_moves_singletons
  monomial_moves_components_of_opposite_tilt from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master

private abbrev IsolatedLabel {H : CMatrix (Bus B) (Bus B)}
    (hH : H.IsHermitian) (i : Bus B) : Prop :=
  compSet H hH (compOf H hH i) = {i}

omit [Nonempty B] in
private theorem inverse_singleton_transport (g : SiteGate B) (hL : gᴴ * g = 1) (i m : Bus B)
    (h : g * siteSupport {i} * gᴴ = siteSupport {m}) :
    gᴴ * siteSupport {m} * g = siteSupport {i} := by
  rw [← h]
  simp only [Matrix.mul_assoc, hL, Matrix.mul_one]
  rw [← Matrix.mul_assoc gᴴ g, hL, Matrix.one_mul]

omit [Nonempty B] in
private theorem pureChoi_input_singleton_isolated
    {H : CMatrix (Bus B) (Bus B)} (hH : H.IsHermitian)
    (hLe2 : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (g : SiteGate B) (hL : gᴴ * g = 1) (hPC : IsPureChoiA H g)
    (hAct : ¬ HasDiagonalMediatorOrbit g) (i m : Bus B)
    (hMove : g * siteSupport {i} * gᴴ = siteSupport {m}) :
    IsolatedLabel hH i := by
  have hBack := inverse_singleton_transport g hL i m hMove
  have hOff (O : CMatrix Qubit Qubit) (a b : Qubit) (j : Bus B) (hij : i ≠ j) :
      (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a,i) (b,j) = 0 := by
    let K := O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))
    have hComm : siteSupport {m} * K = K * siteSupport {m} := by
      simp only [siteSupport, K, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    have hR := mul_eq_one_comm.mp hL
    have hPull : siteSupport {i} * (gᴴ * K * g) = (gᴴ * K * g) * siteSupport {i} := by
      calc
        _ = gᴴ * (siteSupport {m} * K) * g := by
          rw [← hBack]
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc g gᴴ, hR, Matrix.one_mul]
        _ = gᴴ * (K * siteSupport {m}) * g := by rw [hComm]
        _ = _ := by
          rw [← hBack]
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc g gᴴ, hR, Matrix.one_mul]
    simp only [siteSupport, mediatorSupportProj, siteSupport_diagonal] at hPull
    have he := congrFun (congrFun hPull (a,i)) (b,j)
    simpa [Matrix.diagonal_mul, Matrix.mul_diagonal, Ne.symm hij, K] using he
  have hAt (j : Bus B) (hij : i ≠ j) : H i j = 0 := by
    by_contra he
    obtain ⟨O,a,b,hNZ⟩ := pureChoi_has_active_edge hPC hAct i j hij he
    exact hNZ (hOff O a b j hij)
  have hi : i ∈ compSet H hH (compOf H hH i) := by simp [compSet]
  rcases small_component_vertices H hH (compOf H hH i) (hLe2 _) with ⟨j,hj⟩ | ⟨u,v,huv,he,hs⟩
  · have hi' : i = j := by simpa [hj] using hi
    simpa [IsolatedLabel, hi'] using hj
  · rw [hs] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact (he (hAt v huv)).elim
    · have hSym := congrFun (congrFun hH.eq u) i
      rw [Matrix.conjTranspose_apply, hAt u huv.symm, star_zero] at hSym
      exact (he hSym.symm).elim

private theorem tilted_active_isolated_support
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hLe2 : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (hCount : 2 ≤ ((Finset.univ : Finset (GraphComp H hH)).filter
      (fun c => (compSet H hH c).card = 2)).card)
    (lam : ℝ) (hlo : -1 < lam) (hhi : lam < 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + (lam : ℂ) * Y 1 1 = 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hAct : ¬ HasDiagonalMediatorOrbit g) :
    ∀ i, IsolatedLabel hH i → ∃ m, IsolatedLabel hH m ∧
      g * siteSupport {i} * gᴴ = siteSupport {m} := by
  have hL := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hR := mul_eq_one_comm.mp hL
  have hAdj : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  have hPC := r3_tilted_isPureChoiA ctx H hH hDiag hNe hKern lam hlo.le hhi hlo.ne' hSlice g hg
  have hPCAdj := r3_tilted_isPureChoiA ctx H hH hDiag hNe hKern lam hlo.le hhi hlo.ne' hSlice gᴴ hAdj
  let Isolated := {i : Bus B // IsolatedLabel hH i}
  have hPre (m : Isolated) :
      ∃ i : Isolated, gᴴ * siteSupport {m.1} * g = siteSupport {i.1} := by
    have hCut : ∀ a b, (a ∈ ({m.1} : Finset (Bus B)) ↔ b ∈ ({m.1} : Finset (Bus B))) ∨
        H a b = 0 := by
      rw [← m.2]
      exact cut_of_component hH (compOf H hH m.1)
    obtain ⟨S,hS,hEq⟩ := r3_pure_choi_coordinate_destination ctx H hH hDiag hNe hKern hLe2
      gᴴ hAdj hPCAdj {m.1} hCut (by rw [Finset.card_singleton]; omega)
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (hS.trans (Finset.card_singleton m.1))
    change gᴴ * siteSupport {m.1} * gᴴᴴ = siteSupport {i} at hEq
    have hBack := inverse_singleton_transport gᴴ (by rwa [Matrix.conjTranspose_conjTranspose]) _ _ hEq
    rw [Matrix.conjTranspose_conjTranspose] at hBack
    exact ⟨⟨i,pureChoi_input_singleton_isolated hH hLe2 g hL hPC hAct i m.1 hBack⟩,
      by simpa only [Matrix.conjTranspose_conjTranspose] using hEq⟩
  choose f hf using hPre
  have hInj : Function.Injective f := by
    intro u v huv
    apply Subtype.ext
    have he : gᴴ * siteSupport {u.1} * gᴴᴴ = gᴴ * siteSupport {v.1} * gᴴᴴ := by
      rw [Matrix.conjTranspose_conjTranspose, hf u, hf v, huv]
    have hS := support_injective gᴴ (by rwa [Matrix.conjTranspose_conjTranspose]) he
    exact Finset.singleton_inj.mp hS
  intro i hi
  obtain ⟨m,hm⟩ := (Finite.injective_iff_bijective.mp hInj).2 ⟨i,hi⟩
  have he := hf m
  rw [hm] at he
  have hBack := inverse_singleton_transport gᴴ (by rwa [Matrix.conjTranspose_conjTranspose])
    m.1 i (by simpa only [Matrix.conjTranspose_conjTranspose] using he)
  exact ⟨m.1,m.2,by simpa only [Matrix.conjTranspose_conjTranspose] using hBack⟩

private theorem tilted_alphabet_isolated_support
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hLe2 : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (hCount : 2 ≤ ((Finset.univ : Finset (GraphComp H hH)).filter
      (fun c => (compSet H hH c).card = 2)).card)
    (lam : ℝ) (hlo : -1 < lam) (hhi : lam < 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + (lam : ℂ) * Y 1 1 = 0)
    (k : SiteGate B) (hk : localLiftA k ∈ ctx.G) (hAct : ¬ HasDiagonalMediatorOrbit k)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) :
    ∀ i, IsolatedLabel hH i → ∃ m, IsolatedLabel hH m ∧
      g * siteSupport {i} * gᴴ = siteSupport {m} := by
  by_cases hgAct : HasDiagonalMediatorOrbit g
  · obtain ⟨u,v,x,y,he,hf,hcd⟩ := three_edges_have_two H hH hCount
    have hMono (a : SiteGate B) (ha : localLiftA a ∈ ctx.G) (hOff : HasDiagonalMediatorOrbit a) :=
      siteA_monomial_of_two_edges ctx H hH hDiag hNe hKern u v x y he hf hcd a ha hOff
    have hProd : localLiftA (k * g) ∈ ctx.G := by
      rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]
      exact ctx.hG_mul _ hk _ hg
    have hKU := localLiftA_unitary_left k (ctx.hG_unit _ hk).1
    have hGU := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
    obtain ⟨π,U,hU,hForm⟩ := monomial_columns_of_empty_split g hGU (hMono g hg hgAct)
    have hProdAct : ¬ HasDiagonalMediatorOrbit (k * g) := by
      intro hOff
      obtain ⟨σ,V,hV,hVForm⟩ := monomial_columns_of_empty_split (k * g)
        (localLiftA_unitary_left (k * g) (ctx.hG_unit _ hProd).1) (hMono _ hProd hOff)
      apply hAct (diagonalOrbit_of_moves_singletons k (mul_eq_one_comm.mp hKU) ?_)
      intro j
      let i := π.symm j
      refine ⟨σ i,?_⟩
      have he : π i = j := π.apply_symm_apply j
      rw [← he, ← moveSupport_of_monomial g π U (fun i => mul_eq_one_comm.mp (hU i)) hForm i]
      have hMove := moveSupport_of_monomial (k * g) σ V
        (fun i => mul_eq_one_comm.mp (hV i)) hVForm i
      simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using hMove
    have hKG := tilted_active_isolated_support ctx H hH hDiag hNe hKern hLe2 hCount
      lam hlo hhi hSlice (k * g) hProd hProdAct
    have hKgAdj : localLiftA kᴴ ∈ ctx.G := by
      rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
      exact ctx.hG_adj _ hk
    have hPCAdj := r3_tilted_isPureChoiA ctx H hH hDiag hNe hKern
      lam hlo.le hhi hlo.ne' hSlice kᴴ hKgAdj
    intro i hi
    obtain ⟨m,hm,hMove⟩ := hKG i hi
    have hCut : ∀ a b, (a ∈ ({m} : Finset (Bus B)) ↔ b ∈ ({m} : Finset (Bus B))) ∨
        H a b = 0 := by
      rw [← hm]
      exact cut_of_component hH (compOf H hH m)
    obtain ⟨S,hS,hEq⟩ := r3_pure_choi_coordinate_destination ctx H hH hDiag hNe hKern hLe2
      kᴴ hKgAdj hPCAdj {m} hCut (by rw [Finset.card_singleton]; omega)
    obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp (hS.trans (Finset.card_singleton m))
    change kᴴ * siteSupport {m} * kᴴᴴ = siteSupport {j} at hEq
    have hBack := inverse_singleton_transport kᴴ (by rw [Matrix.conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp hKU) _ _ hEq
    rw [Matrix.conjTranspose_conjTranspose] at hBack
    refine ⟨j,pureChoi_input_singleton_isolated hH hLe2 k hKU
      (r3_tilted_isPureChoiA ctx H hH hDiag hNe hKern lam hlo.le hhi hlo.ne' hSlice k hk)
      hAct j m hBack,?_⟩
    apply eq_of_equal_site_conjugates k hKU
    rw [hBack]
    simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using hMove
  · exact tilted_active_isolated_support ctx H hH hDiag hNe hKern hLe2 hCount lam hlo hhi hSlice g hg hgAct

/-- With at least two edges, the isolated labels are closed under all local
letters whenever either tilted site has an active letter. In particular no
phase-edge input can be routed into an isolated output by such a word. -/
theorem r3_le2_tilted_tilted_two_edges_isolated_columns
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hLe2 : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (hCount : 2 ≤ ((Finset.univ : Finset (GraphComp H hH)).filter
      (fun c => (compSet H hH c).card = 2)).card)
    (lamA lamB : ℝ) (hloA : -1 < lamA) (hhiA : lamA < 0)
    (hloB : -1 < lamB) (hhiB : lamB < 0)
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + (lamA : ℂ) * Y 1 1 = 0)
    (hSliceB : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + (lamB : ℂ) * Y 1 1 = 0)
    (hSome : (∃ g, localLiftA g ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit g) ∨
      (∃ g, localLiftB g ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit g)) :
    ∀ l : LocalLetter B, l.toMatrix ∈ ctx.G →
      ∀ i, compSet H hH (compOf H hH i) = {i} →
      ∃ m, compSet H hH (compOf H hH m) = {m} ∧
        l.toMatrix * ((1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj {i}) * l.toMatrixᴴ =
          (1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj {m} := by
  have hKsw := fun X => (swap_kernel ctx X).trans (hKern X)
  have hSwap : ctx.swap.swap = ctx := by cases ctx; rfl
  have hBoth (c : QuantumContext B)
      (hK : ∀ X, InQuantumShadowKernel c.ω.matrix c.T X ↔
        (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
      (mu nu : ℝ) (hlc : -1 < mu) (hhc : mu < 0) (hls : -1 < nu) (hhs : nu < 0)
      (hSc : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 c.ω.matrix ↔
        Y 0 0 + (mu : ℂ) * Y 1 1 = 0)
      (hSs : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 c.swap.ω.matrix ↔
        Y 0 0 + (nu : ℂ) * Y 1 1 = 0)
      (hOne : (∃ k, localLiftA k ∈ c.G ∧ ¬ HasDiagonalMediatorOrbit k) ∨
        (∃ k, localLiftB k ∈ c.G ∧ ¬ HasDiagonalMediatorOrbit k))
      (g : SiteGate B) (hg : localLiftA g ∈ c.G) (i : Bus B) (hi : IsolatedLabel hH i) :
      ∃ m, IsolatedLabel hH m ∧ g * siteSupport {i} * gᴴ = siteSupport {m} := by
    by_cases hLocal : ∃ k, localLiftA k ∈ c.G ∧ ¬ HasDiagonalMediatorOrbit k
    · obtain ⟨k,hk,hAct⟩ := hLocal
      exact tilted_alphabet_isolated_support c H hH hDiag hNe hK hLe2 hCount
        mu hlc hhc hSc k hk hAct g hg i hi
    · obtain ⟨k,hk,hAct⟩ := hOne.resolve_left hLocal
      have hcSwap : c.swap.swap = c := by cases c; rfl
      have hB : localLiftB g ∈ c.swap.G := by
        apply (liftA_mem_swap_iff c.swap g).mp
        simpa only [hcSwap] using hg
      obtain ⟨u,v,x,y,he,hf,hcd⟩ := three_edges_have_two H hH hCount
      have hOff : HasDiagonalMediatorOrbit g := by
        by_contra hn
        exact hLocal ⟨g,hg,hn⟩
      have hM := siteA_monomial_of_two_edges c H hH hDiag hNe hK u v x y he hf hcd g hg hOff
      have hMove := monomial_moves_components_of_opposite_tilt c.swap H hH hDiag hNe
        (fun X => (swap_kernel c X).trans (hK X)) nu hls hhs hSs k g
        ((liftA_mem_swap_iff c k).mpr hk) hB hAct hM
      obtain ⟨d,hd,hEq⟩ := hMove (compOf H hH i)
      rw [hi] at hd hEq
      obtain ⟨m,hm⟩ := Finset.card_eq_one.mp (hd.trans (Finset.card_singleton i))
      have hmd : compOf H hH m = d :=
        (Finset.mem_filter.mp (show m ∈ compSet H hH d by rw [hm]; simp)).2
      refine ⟨m,by change compSet H hH (compOf H hH m) = {m}; rwa [hmd],?_⟩
      simpa only [hm] using hEq
  intro l hl i hi
  cases l with
  | siteA g =>
    obtain ⟨m,hm,hEq⟩ := hBoth ctx hKern lamA lamB hloA hhiA hloB hhiB
      hSliceA hSliceB hSome g hl i hi
    exact ⟨m,hm,by
      simpa only [LocalLetter.toMatrix, ← HeadlineShadowGQFTExclusion.localLiftA_mul,
        HeadlineShadowGQFTExclusion.localLiftA_conjTranspose, ← localLiftA_support]
        using congrArg localLiftA hEq⟩
  | siteB g =>
    have hSome' : (∃ g, localLiftA g ∈ ctx.swap.G ∧ ¬ HasDiagonalMediatorOrbit g) ∨
        (∃ g, localLiftB g ∈ ctx.swap.G ∧ ¬ HasDiagonalMediatorOrbit g) := by
      rcases hSome with ⟨k,hk,hAct⟩ | ⟨k,hk,hAct⟩
      · refine Or.inr ⟨k, (liftA_mem_swap_iff ctx.swap k).mp ?_, hAct⟩
        simpa only [hSwap] using hk
      · exact Or.inl ⟨k,(liftA_mem_swap_iff ctx k).mpr hk,hAct⟩
    obtain ⟨m,hm,hEq⟩ := hBoth ctx.swap hKsw lamB lamA hloB hhiB hloA hhiA
      hSliceB (by simpa only [hSwap] using hSliceA) hSome'
      g ((liftA_mem_swap_iff ctx g).mpr hl) i hi
    exact ⟨m,hm,by
      simpa only [LocalLetter.toMatrix, ← HeadlineShadowGQFTExclusion.localLiftB_mul,
        HeadlineShadowGQFTExclusion.localLiftB_conjTranspose, siteSupport, localLiftB_kronecker,
        Matrix.one_kronecker_one] using congrArg localLiftB hEq⟩

open private wholeSupportProj wholeSupportProj_diag from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private siteB_route_singletons from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master

private theorem isolated_vertex_factor_route
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hMove : ∀ l ∈ word, ∀ i, IsolatedLabel hH i →
      ∃ m, IsolatedLabel hH m ∧
        l.toMatrix * wholeSupportProj {i} * l.toMatrixᴴ = wholeSupportProj {m})
    (i : Bus B) (hi : IsolatedLabel hH i) : SiteBFactorRoute word {i} := by
  have hZero (l : LocalLetter B) (hl : l ∈ word) (j : Bus B) (hj : IsolatedLabel hH j) :
      ∃ m, IsolatedLabel hH m ∧
        ∀ p q n, n ≠ m → l.toMatrix (p,n) (q,j) = 0 := by
    obtain ⟨m,hm,hTrans⟩ := hMove l hl j hj
    refine ⟨m,hm,fun p q n hn => ?_⟩
    have hInter : wholeSupportProj {m} * l.toMatrix = l.toMatrix * wholeSupportProj {j} := by
      rw [← hTrans, Matrix.mul_assoc (l.toMatrix * _), (ctx.hG_unit _ (hWord l hl)).1, Matrix.mul_one]
    rw [wholeSupportProj_diag, wholeSupportProj_diag] at hInter
    have he := congrFun (congrFun hInter (p,n)) (q,j)
    simpa [Matrix.diagonal_mul, Matrix.mul_diagonal, hn] using he.symm
  apply siteB_route_singletons word (IsolatedLabel hH) _ _ i hi
  · intro g hg j hj
    obtain ⟨m,hm,he⟩ := hZero (.siteA g) hg j hj
    refine ⟨m,hm,fun a b => g (a,m) (b,j),fun a n b => ?_⟩
    by_cases hn : n = m
    · subst n
      simp
    · simpa [hn, LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftA_apply]
        using he (a,0) (b,0) n hn
  · intro g hg j hj
    obtain ⟨m,hm,he⟩ := hZero (.siteB g) hg j hj
    refine ⟨m,hm,fun a b => g (a,m) (b,j),fun a n b => ?_⟩
    by_cases hn : n = m
    · subst n
      simp
    · simpa [hn, LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftB_apply]
        using he (0,a) (0,b) n hn

/-- With at least two phase edges, only the real edge probes remain.
The isolated probes are PPT for all admissible words, even when both
tilted sites have active letters. -/
theorem r3_le2_tilted_tilted_of_two_edges_full_word_ppt_of_real_edge_probes
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hLe2 : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (hCount : 2 ≤ ((Finset.univ : Finset (GraphComp H hH)).filter
      (fun c => (compSet H hH c).card = 2)).card)
    (lamA lamB : ℝ) (hloA : -1 < lamA) (hhiA : lamA < 0)
    (hloB : -1 < lamB) (hhiB : lamB < 0)
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + (lamA : ℂ) * Y 1 1 = 0)
    (hSliceB : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + (lamB : ℂ) * Y 1 1 = 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hEdge : ∀ i j : Bus B, i ≠ j → H i j ≠ 0 → ∀ a b : ℝ,
      let u : Bus B → ℂ := fun k => if k = i then (a : ℂ) else if k = j then H j i * (b : ℂ) else 0
      (Classification.partialTranspose (partialTraceRight
        (localCircuit word * (ctx.ω.matrix ⊗ₖ Matrix.vecMulVec u (star u)) *
          (localCircuit word)ᴴ))).PosSemidef)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef := by
  by_cases hSome : (∃ g, localLiftA g ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit g) ∨
      (∃ g, localLiftB g ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit g)
  · have hMove := r3_le2_tilted_tilted_two_edges_isolated_columns ctx H hH
      hDiag hNe hKern hLe2 hCount lamA lamB hloA hhiA hloB hhiB hSliceA hSliceB hSome
    apply r3_le2_full_word_ppt_of_real_edge_probes ctx H hH hDiag hNe hKern hLe2 word hWord _ hEdge ρ hρ
    intro i hi
    have hRoute := isolated_vertex_factor_route ctx H hH word hWord (fun l hl => hMove l (hWord l hl)) i hi
    apply r3_support_ppt_of_siteB_factor_route ctx word {i} hRoute
    · rw [Matrix.single_eq_single_vecMulVec_single]
      let v : Bus B → ℂ := Pi.single i 1
      have hStar : star v = v := by
        ext j
        by_cases hj : j = i <;> simp [v,hj]
      change (Matrix.vecMulVec v v).PosSemidef
      simpa only [hStar] using Matrix.posSemidef_vecMulVec_self_star v
    · intro j k hk
      have hn : ¬(i = j ∧ i = k) := fun h => hk.elim
        (fun e => e (Finset.mem_singleton.mpr h.1.symm)) (fun e => e (Finset.mem_singleton.mpr h.2.symm))
      simp [hn]
  · apply r3_le2_full_word_ppt_of_inactive_sites ctx H hH hDiag hNe hKern hLe2
      ((hSliceA _).mpr (by simp)) ((hSliceA _).mpr (by simp))
      ((hSliceB _).mpr (by simp)) ((hSliceB _).mpr (by simp)) _ _ word hWord ρ hρ
    · intro g hg
      by_contra h
      exact hSome (Or.inl ⟨g,hg,h⟩)
    · intro g hg
      by_contra h
      exact hSome (Or.inr ⟨g,hg,h⟩)

end IsolatedVertices

section ClockObstruction

open private trace_mul_partialTraceRight from SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion

private theorem unitary_intertwining_commutes_with_positive
    (P A C : CMatrix Qubit Qubit) (hP : P.PosSemidef)
    (hA : Aᴴ * A = 1) (hC : Cᴴ * C = 1) (h : A * P = P * C) :
    Commute A P ∧ Commute C P := by
  have hAR := mul_eq_one_comm.mp hA
  have hCR := mul_eq_one_comm.mp hC
  have hStar : P * Aᴴ = Cᴴ * P := by
    simpa only [Matrix.conjTranspose_mul, hP.isHermitian.eq] using congrArg Matrix.conjTranspose h
  have hPr (U : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1)
      (he : U * (P ^ 2) * Uᴴ = P ^ 2) :
      Commute U P := by
    have hSq : (U * P * Uᴴ) ^ 2 = P ^ 2 := by
      simp only [pow_two, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
      simpa only [pow_two, Matrix.mul_assoc] using he
    have hCov := (CFC.sq_eq_sq_iff (U * P * Uᴴ) P
      (hP.mul_mul_conjTranspose_same U).nonneg hP.nonneg).mp hSq
    change U * P = P * U
    simpa only [Matrix.mul_assoc, hU, Matrix.mul_one] using congrArg (· * U) hCov
  have hLeft : Commute A P := by
    apply hPr A hA
    calc
      _ = (A * P) * (P * Aᴴ) := by simp only [pow_two, Matrix.mul_assoc]
      _ = P ^ 2 := by rw [h, hStar, Matrix.mul_assoc, ← Matrix.mul_assoc C Cᴴ,
        hCR, Matrix.one_mul, ← pow_two]
  have hRight : Commute Cᴴ P := by
    apply hPr Cᴴ (by rwa [Matrix.conjTranspose_conjTranspose])
    rw [Matrix.conjTranspose_conjTranspose]
    calc
      _ = (Cᴴ * P) * (P * C) := by simp only [pow_two, Matrix.mul_assoc]
      _ = P ^ 2 := by rw [← hStar, ← h, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A,
        hA, Matrix.one_mul, ← pow_two]
  refine ⟨hLeft,?_⟩
  simpa only [Commute, SemiconjBy, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hP.isHermitian.eq] using
    (congrArg Matrix.conjTranspose hRight.eq).symm

private theorem qubit_diagonal_of_commutes_distinct_diagonal
    (d : Qubit → ℂ) (hD : d 0 ≠ d 1) (X : CMatrix Qubit Qubit)
    (h : Commute X (Matrix.diagonal d)) :
    X = Matrix.diagonal (fun a => X a a) := by
  have hOff (a b : Qubit) (hab : a ≠ b) : X a b = 0 := by
    have hd : d a ≠ d b := by
      fin_cases a <;> fin_cases b
      · exact (hab rfl).elim
      · exact hD
      · exact hD.symm
      · exact (hab rfl).elim
    have he := congrFun (congrFun h.eq a) b
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
    exact (mul_eq_zero.mp (show (d b - d a) * X a b = 0 by linear_combination he)).resolve_left
      (sub_ne_zero.mpr hd.symm)
  ext a b
  by_cases hab : a = b
  · subst b
    simp
  · rw [Matrix.diagonal_apply_ne _ hab, hOff a b hab]

private theorem qubit_trace_ne_of_distinct_weights
    (d : Qubit → ℝ) (hd : ∀ i, 0 ≤ d i) (hNe : d 0 ≠ d 1)
    (z : Qubit → ℂ) (hz : ∀ i, star (z i) * z i = 1) :
    ∑ i : Qubit, (d i : ℂ) * z i ≠ 0 := by
  intro he
  rw [Fin.sum_univ_two, add_eq_zero_iff_eq_neg] at he
  have hzN (i : Qubit) : ‖z i‖ = 1 := by
    have h := congrArg norm (hz i)
    simp only [norm_mul, norm_star, norm_one] at h
    nlinarith [norm_nonneg (z i)]
  have h := congrArg norm he
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hd _),
    norm_neg, hzN, mul_one] at h
  exact hNe h

private theorem reducedA_order_clock_trace_ne
    (P A U V : CMatrix Qubit Qubit) (hP : P.PosSemidef) (hTr : P.trace = 1)
    (hPNS : ∀ z : ℂ, P ≠ z • 1) (hANS : ∀ z : ℂ, A ≠ z • 1)
    (hA : Aᴴ * A = 1) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hEq : (Uᴴ * A * U) * P = P * (Vᴴ * A * V)) :
    Matrix.trace (P * (Vᴴ * U)) ≠ 0 := by
  let K := Uᴴ * A * U
  let L := Vᴴ * A * V
  let S := Vᴴ * U
  have hUR := mul_eq_one_comm.mp hU
  have hVR := mul_eq_one_comm.mp hV
  have unit (J : CMatrix Qubit Qubit) (hJ : Jᴴ * J = 1) (hJR : J * Jᴴ = 1) :
      (Jᴴ * A * J)ᴴ * (Jᴴ * A * J) = 1 := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc J Jᴴ, hJR, Matrix.one_mul, ← Matrix.mul_assoc Aᴴ A,
      hA, Matrix.one_mul, hJ]
  have hK := unit U hU hUR
  have hL := unit V hV hVR
  have hS : Sᴴ * S = 1 := by
    simp only [S, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V Vᴴ, hVR, Matrix.one_mul, hU]
  have ⟨hKP,hLP⟩ := unitary_intertwining_commutes_with_positive P K L hP hK hL hEq
  let Q : CMatrix Qubit Qubit := hP.isHermitian.eigenvectorUnitary
  let d : Qubit → ℝ := hP.isHermitian.eigenvalues
  let D : CMatrix Qubit Qubit := Matrix.diagonal (fun i => (d i : ℂ))
  have hQ : Qᴴ * Q = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hP.isHermitian.eigenvectorUnitary
  have hQR := mul_eq_one_comm.mp hQ
  have hPD : P = Q * D * Qᴴ := by
    simpa only [Q, D, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
      using hP.isHermitian.spectral_theorem
  let F (X : CMatrix Qubit Qubit) := Qᴴ * X * Q
  have hFP : F P = D := by
    simp only [F, hPD, Matrix.mul_assoc, hQ, Matrix.mul_one]
    rw [← Matrix.mul_assoc Qᴴ Q, hQ, Matrix.one_mul]
  have hFmul (X Y : CMatrix Qubit Qubit) : F (X * Y) = F X * F Y := by
    simp only [F, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q Qᴴ, hQR, Matrix.one_mul]
  have hFtrace (X : CMatrix Qubit Qubit) : (F X).trace = X.trace := by
    rw [show F X = Qᴴ * (X * Q) from Matrix.mul_assoc _ _ _, Matrix.trace_mul_comm,
      Matrix.mul_assoc, hQR, Matrix.mul_one]
  have hFback (X : CMatrix Qubit Qubit) : Q * F X * Qᴴ = X := by
    simp only [F, Matrix.mul_assoc, hQR, Matrix.mul_one]
    rw [← Matrix.mul_assoc Q Qᴴ, hQR, Matrix.one_mul]
  have hFunit (X : CMatrix Qubit Qubit) (hX : Xᴴ * X = 1) : (F X)ᴴ * F X = 1 := by
    simp only [F, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q Qᴴ, hQR, Matrix.one_mul, ← Matrix.mul_assoc Xᴴ X,
      hX, Matrix.one_mul, hQ]
  have hDNe : d 0 ≠ d 1 := by
    intro he
    apply hPNS (d 0 : ℂ)
    have hD : D = (d 0 : ℂ) • (1 : CMatrix Qubit Qubit) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [D, ← he]
    rw [hPD, hD, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQR]
  have hDK : F K = Matrix.diagonal (fun i => F K i i) := by
    apply qubit_diagonal_of_commutes_distinct_diagonal (fun i => (d i : ℂ))
      (fun h => hDNe (Complex.ofReal_injective h))
    show Commute (F K) D
    rw [← hFP]
    simpa only [Commute, SemiconjBy, hFmul] using congrArg F hKP.eq
  have hDL : F L = Matrix.diagonal (fun i => F L i i) := by
    apply qubit_diagonal_of_commutes_distinct_diagonal (fun i => (d i : ℂ))
      (fun h => hDNe (Complex.ofReal_injective h))
    show Commute (F L) D
    rw [← hFP]
    simpa only [Commute, SemiconjBy, hFmul] using congrArg F hLP.eq
  have hTrace : (F K).trace = (F L).trace := by
    rw [hFtrace, hFtrace]
    have hOne (J : CMatrix Qubit Qubit) (hJ : J * Jᴴ = 1) : (Jᴴ * A * J).trace = A.trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hJ, Matrix.mul_one]
    rw [show K.trace = A.trace from hOne U hUR, show L.trace = A.trace from hOne V hVR]
  have hWeighted := congrArg F hEq
  change F (K * P) = F (P * L) at hWeighted
  rw [hFmul K P, hFmul P L, hFP, hDK, hDL, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal] at hWeighted
  have hEach (i : Qubit) : (d i : ℂ) * (F K i i - F L i i) = 0 := by
    have h := congrFun (congrFun hWeighted i) i
    simp only [Matrix.diagonal_apply_eq] at h
    linear_combination h
  have hTrD : (d 0 : ℂ) + (d 1 : ℂ) = 1 := by
    have h := hFtrace P
    rw [hFP, hTr] at h
    simpa [D, Matrix.trace, Fin.sum_univ_two] using h
  have hDiagSub : F K 0 0 - F L 0 0 + (F K 1 1 - F L 1 1) = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at hTrace
    linear_combination hTrace
  have hEq0 : F K 0 0 = F L 0 0 := by
    apply sub_eq_zero.mp
    linear_combination hEach 0 - hEach 1 + (d 1 : ℂ) * hDiagSub -
      (F K 0 0 - F L 0 0) * hTrD
  have hEq1 : F K 1 1 = F L 1 1 := by linear_combination hDiagSub - hEq0
  have hKF : F K = F L := by
    conv_lhs => rw [hDK]
    conv_rhs => rw [hDL]
    congr 1
    funext i
    fin_cases i
    · exact hEq0
    · exact hEq1
  have hKL : K = L := by rw [← hFback K, ← hFback L, hKF]
  have hKS : Commute K S := by
    have hLS : L * S = S * K := by
      simp only [K, L, S, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V Vᴴ, hVR, Matrix.one_mul,
        ← Matrix.mul_assoc U Uᴴ, hUR, Matrix.one_mul]
    simpa only [← hKL] using hLS
  have hDist : F K 0 0 ≠ F K 1 1 := by
    intro he
    apply hANS (F K 0 0)
    have hFK : F K = F K 0 0 • (1 : CMatrix Qubit Qubit) := by
      conv_lhs => rw [hDK]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [← he]
    have hks : K = F K 0 0 • (1 : CMatrix Qubit Qubit) := by
      calc
        _ = Q * F K * Qᴴ := (hFback K).symm
        _ = _ := by
          rw [hFK, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQR]
          simp
    have hAK : U * K * Uᴴ = A := by
      simp only [K, Matrix.mul_assoc, hUR, Matrix.mul_one]
      rw [← Matrix.mul_assoc U Uᴴ, hUR, Matrix.one_mul]
    calc
      _ = U * K * Uᴴ := hAK.symm
      _ = U * (F K 0 0 • (1 : CMatrix Qubit Qubit)) * Uᴴ :=
        congrArg (fun Z => U * Z * Uᴴ) hks
      _ = _ := by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUR]
  have hFS : F S = Matrix.diagonal (fun i => F S i i) := by
    apply qubit_diagonal_of_commutes_distinct_diagonal (fun i => F K i i) hDist
    have h := congrArg F hKS.symm.eq
    simp only [hFmul] at h
    exact (congrArg (fun T => Commute (F S) T) hDK) ▸ h
  have hPhase (i : Qubit) : star (F S i i) * F S i i = 1 := by
    have hu := hFunit S hS
    rw [hFS, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal] at hu
    simpa using congrFun (congrFun hu i) i
  intro hz
  have he := hFtrace (P * S)
  rw [show Matrix.trace (P * S) = 0 from hz, hFmul P S, hFP, hFS, Matrix.diagonal_mul_diagonal] at he
  exact qubit_trace_ne_of_distinct_weights d (fun i => hP.eigenvalues_nonneg i) hDNe
    (fun i => F S i i) hPhase (by simpa [D, Matrix.trace] using he)

private theorem reduceA_left_mul (A : CMatrix Qubit Qubit) (X : CMatrix Path Path) :
    reducedA_r3 ((A ⊗ₖ (1 : CMatrix Qubit Qubit)) * X) = A * reducedA_r3 X := by
  ext a b
  simp only [reducedA_r3, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
  exact Finset.sum_comm

private theorem reduceA_right_mul (A : CMatrix Qubit Qubit) (X : CMatrix Path Path) :
    reducedA_r3 (X * (A ⊗ₖ (1 : CMatrix Qubit Qubit))) = reducedA_r3 X * A := by
  ext a b
  simp only [reducedA_r3, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
  exact Finset.sum_comm

private theorem reduceA_conj_on_B (C : CMatrix Qubit Qubit) (hC : Cᴴ * C = 1)
    (X : CMatrix Path Path) :
    reducedA_r3 (((1 : CMatrix Qubit Qubit) ⊗ₖ C) * X *
      ((1 : CMatrix Qubit Qubit) ⊗ₖ C)ᴴ) = reducedA_r3 X := by
  let J := (1 : CMatrix Qubit Qubit) ⊗ₖ C
  ext a b
  let O := Matrix.single b a (1 : ℂ)
  let E := O ⊗ₖ (1 : CMatrix Qubit Qubit)
  have hJ : Jᴴ * (E * J) = E := by
    simp only [J,E, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hC]
  have he : (O * partialTraceRight (J * X * Jᴴ)).trace =
      (O * partialTraceRight X).trace := by
    rw [trace_mul_partialTraceRight, trace_mul_partialTraceRight]
    change (E * (J * X * Jᴴ)).trace = (E * X).trace
    calc
      _ = ((E * J * X) * Jᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = ((Jᴴ * (E * J)) * X).trace := by
        rw [Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hJ]
  simpa only [O, Matrix.trace_single_mul, one_smul] using he

private theorem tilted_relative_clock_trace_ne
    (ω : Density Path) (lam : ℝ) (hlo : -1 < lam)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ω.matrix ↔
      Y 0 0 + (lam : ℂ) * Y 1 1 = 0)
    (A C U V : CMatrix Qubit Qubit) (hANS : ∀ z : ℂ, A ≠ z • 1)
    (hA : Aᴴ * A = 1) (hC : Cᴴ * C = 1)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hComm : Commute (A ⊗ₖ C)
      ((U ⊗ₖ (1 : CMatrix Qubit Qubit)) * ω.matrix * (V ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ)) :
    Matrix.trace ((U ⊗ₖ (1 : CMatrix Qubit Qubit)) * ω.matrix *
      (V ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) ≠ 0 := by
  let P := reducedA_r3 ω.matrix
  let K := Uᴴ * A * U
  let L := Vᴴ * A * V
  let U' := U ⊗ₖ (1 : CMatrix Qubit Qubit)
  let V' := V ⊗ₖ (1 : CMatrix Qubit Qubit)
  let J := (1 : CMatrix Qubit Qubit) ⊗ₖ C
  let Y := U' * ω.matrix * V'ᴴ
  have hU' : U'ᴴ * U' = 1 := by
    simp only [U', Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hU, Matrix.mul_one, Matrix.one_kronecker_one]
  have hV' : V'ᴴ * V' = 1 := by
    simp only [V', Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hV, Matrix.mul_one, Matrix.one_kronecker_one]
  have hProd (T : CMatrix Qubit Qubit) :
      (T ⊗ₖ C) = (T ⊗ₖ (1 : CMatrix Qubit Qubit)) * J := by
    simp only [J, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hK : U'ᴴ * (A ⊗ₖ C) * U' = K ⊗ₖ C := by
    simp only [U', K, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hL : V'ᴴ * (A ⊗ₖ C) * V' = L ⊗ₖ C := by
    simp only [V', L, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hInter : (K ⊗ₖ C) * ω.matrix = ω.matrix * (L ⊗ₖ C) := by
    have he := congrArg (fun Z => U'ᴴ * Z * V') hComm.eq
    change U'ᴴ * ((A ⊗ₖ C) * Y) * V' = U'ᴴ * (Y * (A ⊗ₖ C)) * V' at he
    calc
      _ = U'ᴴ * ((A ⊗ₖ C) * Y) * V' := by
        simp only [Y, ← hK, Matrix.mul_assoc, hV', Matrix.mul_one]
      _ = U'ᴴ * (Y * (A ⊗ₖ C)) * V' := he
      _ = _ := by
        simp only [Y, ← hL, Matrix.mul_assoc, ← Matrix.mul_assoc U'ᴴ U', hU', Matrix.one_mul]
  have hJ : J * Jᴴ = 1 := by
    simp only [J, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, mul_eq_one_comm.mp hC, Matrix.mul_one, Matrix.one_kronecker_one]
  have hReduced : K * P = P * L := by
    have he := congrArg (fun Z => reducedA_r3 (Z * Jᴴ)) hInter
    change reducedA_r3 ((K ⊗ₖ C) * ω.matrix * Jᴴ) =
      reducedA_r3 (ω.matrix * (L ⊗ₖ C) * Jᴴ) at he
    rw [hProd K, hProd L] at he
    simp only [Matrix.mul_assoc, hJ, Matrix.mul_one] at he
    rw [reduceA_left_mul, reduceA_right_mul] at he
    rw [← Matrix.mul_assoc J] at he
    change K * partialTraceRight (J * ω.matrix * Jᴴ) = P * L at he
    change K * reducedA_r3 (((1 : CMatrix Qubit Qubit) ⊗ₖ C) * ω.matrix *
      ((1 : CMatrix Qubit Qubit) ⊗ₖ C)ᴴ) = P * L at he
    rwa [reduceA_conj_on_B C hC] at he
  have hPSD : P.PosSemidef := partialTraceRight_posSemidef ω.positive
  have hTrace : P.trace = 1 := by
    change Matrix.trace (partialTraceRight ω.matrix) = 1
    rw [← Matrix.one_mul (partialTraceRight ω.matrix), trace_mul_partialTraceRight,
      Matrix.one_kronecker_one, Matrix.one_mul, ω.trace_one]
  have hNonScalar (z : ℂ) : P ≠ z • 1 := by
    intro hz
    have hp : P ∈ sliceSubspaceA_r3 ω.matrix := ⟨1, (reducedA_r3_eq_sliceA_one _).symm⟩
    have he := (hSlice P).mp hp
    rw [hz] at he
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at he
    have hne : (1 : ℂ) + (lam : ℂ) ≠ 0 := by
      intro hn
      have hr := congrArg Complex.re hn
      simp at hr
      linarith
    have hz0 : z = 0 := (mul_eq_zero.mp
      (show ((1 : ℂ) + (lam : ℂ)) * z = 0 by linear_combination he)).resolve_left hne
    simp [hz,hz0] at hTrace
  have hTR : Matrix.trace Y = Matrix.trace (P * (Vᴴ * U)) := by
    calc
      _ = Matrix.trace (((Vᴴ * U) ⊗ₖ (1 : CMatrix Qubit Qubit)) * ω.matrix) := by
        dsimp only [Y,U',V']
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.conjTranspose_kronecker,
          Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      _ = _ := by
        rw [← trace_mul_partialTraceRight, Matrix.trace_mul_comm]
        rfl
  rw [show Matrix.trace (U' * ω.matrix * V'ᴴ) = Matrix.trace Y from rfl, hTR]
  exact reducedA_order_clock_trace_ne P A U V hPSD hTrace hNonScalar hANS hA hU hV hReduced

open private mediatorEntry_mul population_of_matrix_unit from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close
open private trace_single_input_blocks from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2

private theorem temporal_mediatorEntry_mul (ctx : QuantumContext B)
    (W : CMatrix (Whole (Bus B)) (Whole (Bus B))) (m i : Bus B) :
    mediatorEntry (sharedTemporalOp ctx.LA ctx.LB * W) m i =
      (ctx.LA m.1 ⊗ₖ ctx.LB m.1) * mediatorEntry W m i := by
  have hEntry (k : Bus B) :
      mediatorEntry (sharedTemporalOp ctx.LA ctx.LB) m k =
        if m = k then ctx.LA m.1 ⊗ₖ ctx.LB m.1 else 0 := by
    ext p q
    by_cases hm : m = k
    · subst k
      rcases m with ⟨c,m⟩
      fin_cases c <;> simp [mediatorEntry, sharedTemporalOp, orderProj, Matrix.kroneckerMap_apply]
    · simp [mediatorEntry, sharedTemporalOp, orderProj, Matrix.kroneckerMap_apply, hm]
  rw [mediatorEntry_mul]
  simp_rw [hEntry]
  rw [Finset.sum_eq_single m]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

private theorem temporal_relative_not_scalar (ctx : QuantumContext B)
    (x y : Qubit) (hxy : x ≠ y) :
    ∀ z : ℂ, (ctx.LA y)ᴴ * ctx.LA x ≠ z • 1 := by
  intro z he
  have h : ctx.LA x = z • ctx.LA y := by
    have hp := congrArg (fun Q => ctx.LA y * Q) he
    simpa only [← Matrix.mul_assoc, (ctx.hLA_unit y).2, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one] using hp
  fin_cases x <;> fin_cases y
  · exact hxy rfl
  · exact ctx.hTO_not_prop.1 z h
  · change ctx.LA 1 = z • ctx.LA 0 at h
    have hz : z ≠ 0 := by
      intro hz
      have hu := (ctx.hLA_unit 1).1
      simp only [hz, zero_smul] at h
      have he' : ctx.LA 1 = 0 := h
      simp [he'] at hu
    apply ctx.hTO_not_prop.1 z⁻¹
    rw [h, smul_smul, inv_mul_cancel₀ hz, one_smul]
  · exact hxy rfl

/-- A pair of shadow-invisible columns with product matter blocks cannot
overlap solely at two labels of different orders. The terminal kernel
tests the original word, and the shared clock tests the same prepared
matter blocks after the two distinct branch unitaries. -/
theorem r3_tilted_clock_excludes_invisible_pair_split_across_orders
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (lam : ℝ) (hlo : -1 < lam)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + (lam : ℂ) * Y 1 1 = 0)
    (W : CMatrix (Whole (Bus B)) (Whole (Bus B))) (hW : W ∈ ctx.G)
    (i j x y : Bus B) (hij : i ≠ j) (hHidden : H j i = 0) (hOrder : x.1 ≠ y.1)
    (U V : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (α β : Bus B → ℂ)
    (hα : ∀ k, mediatorEntry W k i = α k • (U ⊗ₖ (1 : CMatrix Qubit Qubit)))
    (hβ : ∀ k, mediatorEntry W k j = β k • (V ⊗ₖ (1 : CMatrix Qubit Qubit)))
    (hSupp : ∀ k, k ≠ x → k ≠ y → α k * star (β k) = 0) :
    α x * star (β x) = 0 := by
  by_contra hOverlap
  let X : CMatrix (Bus B) (Bus B) := Matrix.single i j 1
  let Y := (U ⊗ₖ (1 : CMatrix Qubit Qubit)) * ctx.ω.matrix *
    (V ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ
  let γ (k : Bus B) := α k * star (β k)
  let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
  let L (m : Bus B) := ctx.LA m.1 ⊗ₖ ctx.LB m.1
  have hxy : x ≠ y := fun he => hOrder (congrArg Prod.fst he)
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
    apply (hKern X).mpr
    refine ⟨fun k => ?_, by simp [X, Matrix.trace_mul_single, hHidden]⟩
    have hn : ¬ (i = k ∧ j = k) := fun h => hij (h.1.trans h.2.symm)
    simp [X,hn]
  have hYY : Y ≠ 0 := by
    intro he
    have hBack := congrArg (fun Z =>
      (U ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ * Z * (V ⊗ₖ (1 : CMatrix Qubit Qubit))) he
    simp only [Y, Matrix.mul_assoc, Matrix.mul_zero, Matrix.zero_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, hV,
      Matrix.one_kronecker_one, Matrix.mul_one] at hBack
    rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hU, Matrix.mul_one,
      Matrix.one_kronecker_one, Matrix.one_mul] at hBack
    have ho : ctx.ω.matrix = 0 := hBack
    simpa [ho] using ctx.ω.trace_one
  have hCross (k : Bus B) :
      mediatorEntry W k i * ctx.ω.matrix * (mediatorEntry W k j)ᴴ = γ k • Y := by
    rw [hα, hβ, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]
  have hBase := (ctx.hAnn W hW X hX).1
  dsimp only [X] at hBase
  rw [trace_single_input_blocks] at hBase
  change (∑ k, mediatorEntry W k i * ctx.ω.matrix * (mediatorEntry W k j)ᴴ) = 0 at hBase
  simp_rw [hCross] at hBase
  rw [← Finset.sum_subset (Finset.subset_univ ({x,y} : Finset (Bus B)))
    (fun k _ hk => by
      have hk' : k ≠ x ∧ k ≠ y := by simpa using hk
      rw [show γ k = 0 from hSupp k hk'.1 hk'.2, zero_smul]), Finset.sum_pair hxy, ← add_smul] at hBase
  have hγ : γ y = -γ x := by
    have he := (smul_eq_zero.mp hBase).resolve_right hYY
    linear_combination he
  have hPop := (ctx.hAnn W hW X hX).2 x
  dsimp only [X] at hPop
  rw [population_of_matrix_unit, hCross, Matrix.trace_smul] at hPop
  have hZero : Y.trace = 0 := (mul_eq_zero.mp hPop).resolve_left hOverlap
  have hClockCross (k : Bus B) :
      mediatorEntry (D * W) k i * ctx.ω.matrix * (mediatorEntry (D * W) k j)ᴴ =
        γ k • (L k * Y * (L k)ᴴ) := by
    rw [temporal_mediatorEntry_mul, temporal_mediatorEntry_mul, Matrix.conjTranspose_mul]
    change (L k * mediatorEntry W k i) * ctx.ω.matrix * ((mediatorEntry W k j)ᴴ * (L k)ᴴ) = _
    calc
      _ = L k * (mediatorEntry W k i * ctx.ω.matrix * (mediatorEntry W k j)ᴴ) * (L k)ᴴ := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hCross, Matrix.mul_smul, Matrix.smul_mul]
  have hClock := (ctx.hAnn (D * W) (ctx.hG_mul _ ctx.hD_mem _ hW) X hX).1
  dsimp only [X] at hClock
  rw [trace_single_input_blocks] at hClock
  change (∑ k, mediatorEntry (D * W) k i * ctx.ω.matrix * (mediatorEntry (D * W) k j)ᴴ) = 0 at hClock
  simp_rw [hClockCross] at hClock
  rw [← Finset.sum_subset (Finset.subset_univ ({x,y} : Finset (Bus B)))
      (fun k _ hk => by
        have hk' : k ≠ x ∧ k ≠ y := by simpa using hk
        rw [show γ k = 0 from hSupp k hk'.1 hk'.2, zero_smul]), Finset.sum_pair hxy, hγ,
    neg_smul, ← sub_eq_add_neg, ← smul_sub] at hClock
  have hCov := sub_eq_zero.mp ((smul_eq_zero.mp hClock).resolve_left hOverlap)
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

open private siteBlock liftA_mediatorEntry siteSupport siteSupport_diagonal
  cut_of_component support_intertwiner_entries pureChoi_has_active_edge from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master

private theorem tilted_isolated_column_factorization
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hPC : IsPureChoiA H g)
    (i : Bus B) (hi : IsolatedLabel hH i) :
    ∃ (U : CMatrix Qubit Qubit) (α : Bus B → ℂ), Uᴴ * U = 1 ∧
      ∀ k, siteBlock g k i = α k • U := by
  have hCut : ∀ x y, (x ∈ ({i} : Finset (Bus B)) ↔ y ∈ ({i} : Finset (Bus B))) ∨
      H x y = 0 := by
    rw [← hi]
    exact cut_of_component hH (compOf H hH i)
  obtain ⟨P,hForm,hHerm,hSq,hTrace,_⟩ :=
    r3_pure_choi_component_projector ctx H hH hDiag hNe hKern g hg hPC {i} hCut
  have hPsd : P.PosSemidef := by
    simpa only [hHerm.eq, hSq] using Matrix.posSemidef_conjTranspose_mul_self P
  let G (m : Bus B) := siteBlock g m i
  have hBlocks (m n : Bus B) :
      G m * (G n)ᴴ = P m n • (1 : CMatrix Qubit Qubit) := by
    change g * siteSupport {i} * gᴴ = (1 : CMatrix Qubit Qubit) ⊗ₖ P at hForm
    simp only [siteSupport, mediatorSupportProj, siteSupport_diagonal] at hForm
    ext a b
    have he := congrFun (congrFun hForm (a,m)) (b,n)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at he
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Finset.mem_singleton,
      Matrix.kroneckerMap_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at he
    simpa only [G, siteBlock, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      smul_eq_mul, mul_comm] using he
  obtain ⟨m,hm⟩ : ∃ m, P m m ≠ 0 := by
    by_contra! hz
    have he : P.trace = 0 := Finset.sum_eq_zero fun k _ => hz k
    simp [he] at hTrace
  have hReal : P m m = ((P m m).re : ℂ) := by
    have he := hPsd.diag_nonneg (i := m)
    exact Complex.ext rfl (by simpa only [Complex.zero_im, Complex.ofReal_im] using he.2.symm)
  have hNonneg : 0 ≤ (P m m).re := by
    simpa only [Complex.zero_re] using (hPsd.diag_nonneg (i := m)).1
  let c : ℂ := (Real.sqrt (P m m).re : ℝ)
  have hcStar : star c = c := by simp [c]
  have hcSq : c * c = P m m := by
    rw [hReal]
    dsimp only [c]
    norm_cast
    exact Real.mul_self_sqrt hNonneg
  have hc : c ≠ 0 := fun h => hm (by simpa only [h, zero_mul] using hcSq.symm)
  let U : CMatrix Qubit Qubit := c⁻¹ • G m
  have hUR : U * Uᴴ = 1 := by
    simp only [U, Matrix.conjTranspose_smul, star_inv₀, hcStar,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hBlocks]
    rw [← mul_assoc, ← hcSq]
    rw [show c⁻¹ * c⁻¹ * (c * c) = 1 by field_simp, one_smul]
  have hUL := mul_eq_one_comm.mp hUR
  refine ⟨U,fun k => P k m * c⁻¹,hUL,?_⟩
  intro k
  calc
    G k = (G k * Uᴴ) * U := by rw [Matrix.mul_assoc, hUL, Matrix.mul_one]
    _ = _ := by
      have he : G k * Uᴴ = (P k m * c⁻¹) • (1 : CMatrix Qubit Qubit) := by
        simp only [U, Matrix.conjTranspose_smul, star_inv₀, hcStar, Matrix.mul_smul,
          hBlocks, smul_smul, mul_comm]
      rw [he, Matrix.smul_mul, Matrix.one_mul]

omit [Nonempty B] in
private theorem heisenberg_entry_zero_of_disjoint_site_columns
    (g : SiteGate B) (x y : Bus B)
    (h : ∀ m, (∀ a b, g (a,m) (b,x) = 0) ∨ (∀ a b, g (a,m) (b,y) = 0))
    (O : CMatrix Qubit Qubit) (a b : Qubit) :
    (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a,x) (b,y) = 0 := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun m _ => ?_
  rcases h m with hx | hy
  · simp [Matrix.conjTranspose_apply, hx]
  · have he : ((O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (c,m) (b,y) = 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun n _ => ?_
      by_cases hm : m = n
      · subst n
        simp [hy]
      · simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hm]
    rw [he, mul_zero]

/-- An active tilted site gate cannot send a cross-order phase edge onto
a pair of isolated labels. Its inverse has two product columns on the
original edge. Testing their invisible coherence before and after the
clock forces disjoint columns, contradicting activity on that edge. -/
theorem r3_tilted_no_active_cross_order_edge_to_two_isolates
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (lam : ℝ) (hlo : -1 < lam) (hhi : lam < 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + (lam : ℂ) * Y 1 1 = 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hAct : ¬ HasDiagonalMediatorOrbit g)
    (x y i j : Bus B) (hEdge : H x y ≠ 0) (hOrder : x.1 ≠ y.1) (hij : i ≠ j)
    (hi : compSet H hH (compOf H hH i) = {i})
    (hj : compSet H hH (compOf H hH j) = {j}) :
    g * ((1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj {x,y}) * gᴴ ≠
      (1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj {i,j} := by
  intro hMove
  change g * siteSupport {x,y} * gᴴ = siteSupport {i,j} at hMove
  have hL := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hGPC := r3_tilted_isPureChoiA ctx H hH hDiag hNe hKern
    lam hlo.le hhi hlo.ne' hSlice g hg
  have hgAdj : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  have hPC := r3_tilted_isPureChoiA ctx H hH hDiag hNe hKern
    lam hlo.le hhi hlo.ne' hSlice gᴴ hgAdj
  obtain ⟨U,α,hU,hα⟩ := tilted_isolated_column_factorization ctx H hH hDiag hNe hKern gᴴ hgAdj hPC i hi
  obtain ⟨V,β,hV,hβ⟩ := tilted_isolated_column_factorization ctx H hH hDiag hNe hKern gᴴ hgAdj hPC j hj
  have hBack : siteSupport {x,y} * gᴴ = gᴴ * siteSupport {i,j} := by
    rw [← hMove, ← Matrix.mul_assoc, ← Matrix.mul_assoc gᴴ g, hL, Matrix.one_mul]
  have hForw : siteSupport {i,j} * g = g * siteSupport {x,y} := by
    rw [← hMove, Matrix.mul_assoc (g * _), hL, Matrix.mul_one]
  have hRowZero (m : Bus B) (hmx : m ≠ x) (hmy : m ≠ y) : α m = 0 := by
    have hZ : siteBlock gᴴ m i = 0 := by
      ext a b
      exact support_intertwiner_entries gᴴ {i,j} {x,y} hBack a b m i (by simp [hmx,hmy])
    have hUN : U ≠ 0 := fun he => by simp [he] at hU
    exact (smul_eq_zero.mp ((hα m).symm.trans hZ)).resolve_right hUN
  have hHidden : H j i = 0 := by
    by_contra he
    have hji := (compOf_eq_iff H hH j i).mpr (Relation.ReflTransGen.single ⟨hij.symm,he⟩)
    have hMem : j ∈ compSet H hH (compOf H hH i) := by simp [compSet,hji]
    exact hij.symm (by simpa [hi] using hMem)
  have hLift (k : Bus B) :
      mediatorEntry (localLiftA gᴴ) k i = α k • (U ⊗ₖ (1 : CMatrix Qubit Qubit)) := by
    rw [liftA_mediatorEntry, hα]
    ext p q
    simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  have hLift' (k : Bus B) :
      mediatorEntry (localLiftA gᴴ) k j = β k • (V ⊗ₖ (1 : CMatrix Qubit Qubit)) := by
    rw [liftA_mediatorEntry, hβ]
    ext p q
    simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  have hSupp (k : Bus B) (hx : k ≠ x) (hy : k ≠ y) : α k * star (β k) = 0 := by
    rw [hRowZero k hx hy, zero_mul]
  have hDisX := r3_tilted_clock_excludes_invisible_pair_split_across_orders ctx H hKern
    lam hlo hSlice _ hgAdj i j x y hij hHidden hOrder U V hU hV α β hLift hLift' hSupp
  have hDisY := r3_tilted_clock_excludes_invisible_pair_split_across_orders ctx H hKern
    lam hlo hSlice _ hgAdj i j y x hij hHidden hOrder.symm U V hU hV α β hLift hLift'
    (fun k hy hx => hSupp k hx hy)
  have hOrth : star (α x) * α y + star (β x) * β y = 0 := by
    have hu := congrFun (congrFun hL (0,x)) (0,y)
    have hxy : x ≠ y := fun e => hOrder (congrArg Prod.fst e)
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm] at hu
    rw [← Finset.sum_subset (Finset.subset_univ ({i,j} : Finset (Bus B)))
      (fun m _ hm => Finset.sum_eq_zero fun a _ => by
        rw [support_intertwiner_entries g {x,y} {i,j} hForw a 0 m y (by simp [hm]), mul_zero]),
      Finset.sum_pair hij, Matrix.one_apply_ne (fun e => hxy (congrArg Prod.snd e))] at hu
    have hAt (m : Bus B) (W : CMatrix Qubit Qubit) (f : Bus B → ℂ)
        (hW : Wᴴ * W = 1) (he : ∀ k, siteBlock gᴴ k m = f k • W) :
        ∑ a : Qubit, (gᴴ) (0,x) (a,m) * g (a,m) (0,y) = f x * star (f y) := by
      have hg' (a : Qubit) : g (a,m) (0,y) = star ((gᴴ) (0,y) (a,m)) := by
        simp [Matrix.conjTranspose_apply]
      simp_rw [hg']
      change (siteBlock gᴴ x m * (siteBlock gᴴ y m)ᴴ) 0 0 = _
      rw [he, he, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, mul_eq_one_comm.mp hW]
      simp
    rw [hAt i U α hU hα, hAt j V β hV hβ] at hu
    simpa only [star_add, star_mul', star_star, star_zero, mul_comm] using congrArg star hu
  have hSeparate : α x * α y = 0 ∧ β x * β y = 0 := by
    have hx := mul_eq_zero.mp hDisX
    have hy := mul_eq_zero.mp hDisY
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · have hn : star (β x) * β y = 0 := by simpa [hx,hy] using hOrth
      refine ⟨by simp [hx],?_⟩
      rcases mul_eq_zero.mp hn with h | h <;> simp_all
    · simp [hx, star_eq_zero.mp hy]
    · simp [hy, star_eq_zero.mp hx]
    · have hn : star (α x) * α y = 0 := by
        simpa [star_eq_zero.mp hx,star_eq_zero.mp hy] using hOrth
      refine ⟨?_,by simp [star_eq_zero.mp hx]⟩
      rcases mul_eq_zero.mp hn with h | h <;> simp_all
  obtain ⟨O,a,b,hNZ⟩ := pureChoi_has_active_edge hGPC hAct x y
    (fun e => hOrder (congrArg Prod.fst e)) hEdge
  apply hNZ
  apply heisenberg_entry_zero_of_disjoint_site_columns
  have hCol (m k : Bus B) (f : Bus B → ℂ) (W : CMatrix Qubit Qubit)
      (he : siteBlock gᴴ k m = f k • W) (hz : f k = 0) (a b : Qubit) :
      g (a,m) (b,k) = 0 := by
    have hp := congrFun (congrFun he b) a
    apply star_eq_zero.mp
    simpa [siteBlock, Matrix.conjTranspose_apply, hz] using hp
  intro m
  by_cases hmi : m = i
  · subst m
    rcases mul_eq_zero.mp hSeparate.1 with h | h
    · exact Or.inl (hCol i x α U (hα x) h)
    · exact Or.inr (hCol i y α U (hα y) h)
  by_cases hmj : m = j
  · subst m
    rcases mul_eq_zero.mp hSeparate.2 with h | h
    · exact Or.inl (hCol j x β V (hβ x) h)
    · exact Or.inr (hCol j y β V (hβ y) h)
  exact Or.inl fun a b => support_intertwiner_entries g {x,y} {i,j} hForw a b m x (by simp [hmi,hmj])

end ClockObstruction

section TerminalArrival

open private population_of_matrix_unit from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close

/-- The terminal cannot send both columns of a same-order phase edge
into two output labels. After fixing the total mass, its populations
would then give one scalar for two independent directions. -/
theorem r3_terminal_same_order_edge_requires_third_arrival_label
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B))
    (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (i j u v : Bus B) (hEdge : H j i ≠ 0) (hOrder : i.1 = j.1) (huv : u ≠ v) :
    ∃ k, k ≠ u ∧ k ≠ v ∧ ∃ p q : Path,
      ctx.T (p,k) (q,i) ≠ 0 ∨ ctx.T (p,k) (q,j) ≠ 0 := by
  by_contra! hSupp
  have hij : i ≠ j := fun he => hEdge (he ▸ hDiag i)
  let E (a b : Bus B) : CMatrix (Bus B) (Bus B) := Matrix.single a b 1
  let Δ := E i i - E j j
  let K := E i j
  let F (k : Bus B) (X : CMatrix (Bus B) (Bus B)) : ℂ :=
    (compressedEffect ctx.ω.matrix ctx.T k * X).trace
  have hSub (k : Bus B) (X Y : CMatrix (Bus B) (Bus B)) : F k (X - Y) = F k X - F k Y := by
    simp only [F, Matrix.mul_sub, Matrix.trace_sub]
  have hSmul (k : Bus B) (z : ℂ) (X : CMatrix (Bus B) (Bus B)) : F k (z • X) = z * F k X := by
    simp only [F, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hSum (X : CMatrix (Bus B) (Bus B)) : ∑ k, F k X = X.trace := by
    dsimp only [F]
    rw [← Matrix.trace_sum, ← Matrix.sum_mul, sum_compressedEffect_univ ctx.ω.matrix
      ctx.ω.trace_one ctx.T (ctx.hG_unit _ ctx.hT_mem).1, Matrix.one_mul]
  have hPopZero (a b k : Bus B) (hk : k ≠ u) (hk' : k ≠ v)
      (ha : a = i ∨ a = j) : F k (E a b) = 0 := by
    have hZ : mediatorEntry ctx.T k a = 0 := by
      ext p q
      rcases ha with rfl | rfl
      · exact (hSupp k hk hk' p q).1
      · exact (hSupp k hk hk' p q).2
    change (compressedEffect ctx.ω.matrix ctx.T k * Matrix.single a b 1).trace = 0
    rw [population_of_matrix_unit, hZ, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero]
  have hTwo (X : CMatrix (Bus B) (Bus B)) (h : X.trace = 0)
      (hZ : ∀ k, k ≠ u → k ≠ v → F k X = 0) : F u X + F v X = 0 := by
    have hS := hSum X
    rw [h, ← Finset.sum_subset (Finset.subset_univ ({u,v} : Finset (Bus B)))
      (fun k _ hk => by
        have hp : k ≠ u ∧ k ≠ v := by simpa using hk
        exact hZ k hp.1 hp.2), Finset.sum_pair huv] at hS
    exact hS
  have hTrΔ : Δ.trace = 0 := by
    simp [Δ,E,Matrix.trace_sub,Matrix.trace_single_eq_same]
  have hTrK : K.trace = 0 := by
    exact Matrix.trace_single_eq_of_ne i j 1 hij
  have hNoΔ (k : Bus B) (hk : k ≠ u) (hk' : k ≠ v) : F k Δ = 0 := by
    rw [show Δ = E i i - E j j from rfl, hSub, hPopZero i i k hk hk' (Or.inl rfl),
      hPopZero j j k hk hk' (Or.inr rfl), sub_zero]
  have hNoK (k : Bus B) (hk : k ≠ u) (hk' : k ≠ v) : F k K = 0 :=
    hPopZero i j k hk hk' (Or.inl rfl)
  have hOrderΔ (c : Qubit) : (orderProj c * Δ).trace = 0 := by
    simp [Δ,E,Matrix.mul_sub,Matrix.trace_sub,Matrix.trace_mul_single,orderProj,hOrder]
  have hOrderK (c : Qubit) : (orderProj c * K).trace = 0 := by
    simp [K,E,Matrix.trace_mul_single,orderProj,Matrix.diagonal_apply_ne _ hij.symm]
  have hAll (X : CMatrix (Bus B) (Bus B)) (hTr : X.trace = 0)
      (hZ : ∀ k, k ≠ u → k ≠ v → F k X = 0)
      (hU : F u X = 0)
      (hO : ∀ c, (orderProj c * X).trace = 0) : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
    refine ⟨fun k => ?_,hO⟩
    by_cases hu : k = u
    · simpa [hu] using hU
    by_cases hv : k = v
    · have he := hTwo X hTr hZ
      rw [hU, zero_add] at he
      simpa [hv] using he
    · exact hZ k hu hv
  have hNΔ : F u Δ ≠ 0 := by
    intro hz
    have he := ((hKern Δ).mp (hAll Δ hTrΔ hNoΔ hz hOrderΔ)).1 i
    simp [Δ,E,Matrix.sub_apply,Ne.symm hij] at he
  let z := F u K / F u Δ
  let X := K - z • Δ
  have hT : X.trace = 0 := by
    simp [X,Matrix.trace_sub,Matrix.trace_smul,hTrK,hTrΔ]
  have hN (k : Bus B) (hk : k ≠ u) (hk' : k ≠ v) : F k X = 0 := by
    rw [show X = K - z • Δ from rfl, hSub, hSmul, hNoK k hk hk', hNoΔ k hk hk']
    simp
  have hU : F u X = 0 := by
    rw [show X = K - z • Δ from rfl, hSub, hSmul]
    simp [z,div_mul_cancel₀ _ hNΔ]
  have hO (c : Qubit) : (orderProj c * X).trace = 0 := by
    simp [X, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_smul,
      hOrderK,hOrderΔ]
  have hPhase := ((hKern X).mp (hAll X hT hN hU hO)).2
  exact hEdge (by
    simpa [X,K,Δ,E,Matrix.mul_sub,Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_smul,
      Matrix.trace_mul_single,hDiag] using hPhase)

end TerminalArrival

section ControlledSwap

open private normalized_tilted_annihilators liftA_mediatorEntry liftB_monomial_mediatorEntry
  siteBlock from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master
open private mediatorEntry_mul from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close
open private trace_single_input_blocks from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2

private theorem qubit_centralizer_representation (V : CMatrix Qubit Qubit)
    (hV : ∀ z : ℂ, V ≠ z • 1) (A : CMatrix Qubit Qubit) (hComm : Commute A V) :
    ∃ a b : ℂ, A = a • 1 + b • V := by
  have he (i j : Qubit) := congrFun (congrFun hComm.eq i) j
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at he
  have hRep (b : ℂ) (h01 : A 0 1 = b * V 0 1) (h10 : A 1 0 = b * V 1 0)
      (hD : A 0 0 - A 1 1 = b * (V 0 0 - V 1 1)) :
      ∃ a b : ℂ, A = a • 1 + b • V := by
    let a := A 0 0 - b * V 0 0
    refine ⟨a,b,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · dsimp [a]
      ring
    · exact h01
    · exact h10
    · dsimp [a]
      linear_combination -hD
  by_cases h01 : V 0 1 = 0
  · by_cases h10 : V 1 0 = 0
    · have hD : V 0 0 - V 1 1 ≠ 0 := by
        intro he
        apply hV (V 0 0)
        have hEq := sub_eq_zero.mp he
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h01,h10,hEq]
      have hA01 : A 0 1 = 0 := by
        apply (mul_eq_zero.mp (show A 0 1 * (V 0 0 - V 1 1) = 0 by
          have h := he 0 1
          rw [h01] at h
          linear_combination -h)).resolve_right hD
      have hA10 : A 1 0 = 0 := by
        apply (mul_eq_zero.mp (show A 1 0 * (V 0 0 - V 1 1) = 0 by
          have h := he 1 0
          rw [h10] at h
          linear_combination h)).resolve_right hD
      exact hRep ((A 0 0 - A 1 1) / (V 0 0 - V 1 1))
        (by simp [h01,hA01]) (by simp [h10,hA10]) (div_mul_cancel₀ _ hD).symm
    · let b := A 1 0 / V 1 0
      have hb : b * V 1 0 = A 1 0 := div_mul_cancel₀ _ h10
      have hA01 : A 0 1 = 0 := by
        apply (mul_eq_zero.mp (show A 0 1 * V 1 0 = 0 by
          have h := he 0 0
          rw [h01] at h
          linear_combination h)).resolve_right h10
      refine hRep b (by simp [h01,hA01]) hb.symm (mul_right_cancel₀ h10 ?_)
      calc
        _ = A 1 0 * (V 0 0 - V 1 1) := by linear_combination -(he 1 0)
        _ = _ := by rw [mul_right_comm, hb]
  · let b := A 0 1 / V 0 1
    have hb : b * V 0 1 = A 0 1 := div_mul_cancel₀ _ h01
    refine hRep b hb.symm (mul_right_cancel₀ h01 ?_) (mul_right_cancel₀ h01 ?_)
    · calc
        _ = A 0 1 * V 1 0 := by linear_combination -(he 0 0)
        _ = _ := by rw [mul_right_comm, hb]
    · calc
        _ = A 0 1 * (V 0 0 - V 1 1) := by linear_combination he 0 1
        _ = _ := by rw [mul_right_comm, hb]

private abbrev matterBBlock (ω : CMatrix Path Path) (a b : Qubit) : CMatrix Qubit Qubit :=
  fun p q => ω (a,p) (b,q)

private theorem matterBBlock_mem_slice (ω : CMatrix Path Path) (a b : Qubit) :
    matterBBlock ω a b ∈ sliceSubspaceA_r3 (swapPathMatrix ω) := by
  refine ⟨Matrix.single b a 1, ?_⟩
  ext p q
  fin_cases a <;> fin_cases b <;>
    simp [sliceALinear_r3, sliceA_r3, swapPathMatrix, matterBBlock]

private theorem matterBBlock_tilted_independence
    (ω : CMatrix Path Path) (lam : ℝ) (hlo : -1 < lam)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ω ↔
      Y 0 0 + (lam : ℂ) * Y 1 1 = 0)
    (z w : ℂ) (h : z • matterBBlock ω 0 1 + w • matterBBlock ω 1 0 = 0) : z = 0 ∧ w = 0 := by
  let D : CMatrix Qubit Qubit := Matrix.single 1 0 z + Matrix.single 0 1 w
  have hD (T : CMatrix Qubit Qubit) :
      Matrix.trace (D * T) = z * T 0 1 + w * T 1 0 := by
    simp [D, Matrix.add_mul, Matrix.trace_add, Matrix.trace_single_mul]
  have hTr : Matrix.trace D = 0 := by simp [D, Matrix.trace_add]
  have hAnn (T : CMatrix Qubit Qubit) (hT : T ∈ sliceSubspaceA_r3 ω) : Matrix.trace (D * T) = 0 := by
    obtain ⟨J,rfl⟩ := hT
    change Matrix.trace (D * sliceA_r3 ω J) = 0
    rw [hD]
    simp only [sliceA_r3, Finset.mul_sum, ← Finset.sum_add_distrib, ← mul_assoc, ← add_mul]
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    have he := congrFun (congrFun h a) b
    change z * ω (0,a) (1,b) + w * ω (1,a) (0,b) = 0 at he
    rw [he, zero_mul]
  have he := (normalized_tilted_annihilators ω lam hlo hSlice).1 D hAnn hTr
  exact ⟨by simpa [D] using congrFun (congrFun he 1) 0,
    by simpa [D] using congrFun (congrFun he 0) 1⟩

private theorem tilted_two_offdiagonal_blocks_scalar_centralizer
    (ω : CMatrix Path Path) (lamA lamB : ℝ) (hloA : -1 < lamA) (hloB : -1 < lamB)
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ω ↔
      Y 0 0 + (lamA : ℂ) * Y 1 1 = 0)
    (hSliceB : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 (swapPathMatrix ω) ↔
      Y 0 0 + (lamB : ℂ) * Y 1 1 = 0)
    (V : CMatrix Qubit Qubit)
    (h01 : Commute (matterBBlock ω 0 1) V) (h10 : Commute (matterBBlock ω 1 0) V) :
    ∃ z : ℂ, V = z • 1 := by
  by_contra! hNS
  let P := matterBBlock ω 0 1
  let Q := matterBBlock ω 1 0
  obtain ⟨a,b,hP⟩ := qubit_centralizer_representation V hNS P h01
  obtain ⟨c,d,hQ⟩ := qubit_centralizer_representation V hNS Q h10
  have hS (J : CMatrix Qubit Qubit) (hJ : J ∈ sliceSubspaceA_r3 (swapPathMatrix ω))
      (u v : ℂ) (he : J = u • 1 + v • V) :
      ((1 : ℂ) + (lamB : ℂ)) * u + (V 0 0 + (lamB : ℂ) * V 1 1) * v = 0 := by
    have ht := (hSliceB J).mp hJ
    rw [he] at ht
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at ht
    linear_combination ht
  have h0 := hS P (matterBBlock_mem_slice ω 0 1) a b hP
  have h1 := hS Q (matterBBlock_mem_slice ω 1 0) c d hQ
  have hNonzero : (1 : ℂ) + (lamB : ℂ) ≠ 0 := by
    intro hn
    have h := congrArg Complex.re hn
    simp at h
    linarith
  have hEq : d * a + (-b) * c = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hNonzero
    linear_combination d * h0 - b * h1
  have hCon : d • P + (-b) • Q = 0 := by
    rw [hP,hQ,smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul]
    rw [add_add_add_comm, ← add_smul, ← add_smul, hEq, zero_smul, zero_add]
    rw [show d * b + -b * d = 0 by ring, zero_smul]
  have hb := (matterBBlock_tilted_independence ω lamA hloA hSliceA d (-b) hCon).2
  have hb' : b = 0 := neg_eq_zero.mp hb
  have ha : a = 0 := (mul_eq_zero.mp (by simpa [hb'] using h0)).resolve_left hNonzero
  have hPz : P = 0 := by simp [hP,ha,hb']
  have hNull : (1 : ℂ) • matterBBlock ω 0 1 + (0 : ℂ) • matterBBlock ω 1 0 = 0 := by
    change (1 : ℂ) • P + (0 : ℂ) • Q = 0
    simpa using hPz
  have h := (matterBBlock_tilted_independence ω lamA hloA hSliceA 1 0 hNull).1
  exact one_ne_zero h

private abbrev qubitCoordinateProj (a : Qubit) : CMatrix Qubit Qubit :=
  Matrix.single a a 1

private theorem matter_controlled_block_entry
    (ω : CMatrix Path Path) (U : CMatrix Qubit Qubit)
    (i j p q a b : Qubit) :
    ((qubitCoordinateProj i ⊗ₖ U) * ω * (qubitCoordinateProj j ⊗ₖ U)ᴴ) (p,a) (q,b) =
      if p = i ∧ q = j then (U * matterBBlock ω i j * Uᴴ) a b else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases p <;> fin_cases q <;>
    simp [qubitCoordinateProj, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- For a phase-aligned controlled swap, the two off-diagonal matter
blocks force an opposite monomial letter to carry the same qubit
unitary on both output labels, up to phase. The output labels of the
swap and the subsequent monomial permutation may both move the edge. -/
theorem r3_tilted_controlled_swap_forces_opposite_monomial_proportional
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (lamA lamB : ℝ) (hloA : -1 < lamA) (hloB : -1 < lamB)
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + (lamA : ℂ) * Y 1 1 = 0)
    (hSliceB : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + (lamB : ℂ) * Y 1 1 = 0)
    (g h : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (x y u v : Bus B) (hxy : x ≠ y) (huv : u ≠ v) (hPhase : H x y = H y x)
    (hx : ∀ m, siteBlock g m x =
      if m = u then qubitCoordinateProj 0 else if m = v then qubitCoordinateProj 1 else 0)
    (hy : ∀ m, siteBlock g m y =
      if m = u then qubitCoordinateProj 1 else if m = v then qubitCoordinateProj 0 else 0)
    (π : Bus B ≃ Bus B) (U : Bus B → CMatrix Qubit Qubit)
    (hU : ∀ i, (U i)ᴴ * U i = 1)
    (hForm : ∀ a m b i, h (a,m) (b,i) = if m = π i then U i a b else 0) :
    ∃ z : ℂ, z ≠ 0 ∧ U v = z • U u := by
  let W := localLiftB h * localLiftA g
  have hW : W ∈ ctx.G := ctx.hG_mul _ hh _ hg
  have hEntry (m k : Bus B) :
      mediatorEntry W (π m) k = siteBlock g m k ⊗ₖ U m := by
    change mediatorEntry (localLiftB h * localLiftA g) (π m) k = _
    rw [mediatorEntry_mul, Finset.sum_eq_single m]
    · rw [liftB_monomial_mediatorEntry h π U hForm, if_pos rfl, liftA_mediatorEntry]
      simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    · intro l _ hl
      rw [liftB_monomial_mediatorEntry h π U hForm, if_neg (π.injective.ne hl.symm), Matrix.zero_mul]
    · simp
  let K (i j : Bus B) : CMatrix (Bus B) (Bus B) := Matrix.single i j 1
  let X := K x y - K y x
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
    apply (hKern X).mpr
    refine ⟨fun k => ?_, by simp [X,K,Matrix.mul_sub,Matrix.trace_sub,Matrix.trace_mul_single,hPhase]⟩
    have hn : ¬ (x = k ∧ y = k) := fun he => hxy (he.1.trans he.2.symm)
    have hn' : ¬ (y = k ∧ x = k) := fun he => hxy (he.2.trans he.1.symm)
    simp [X,K,Matrix.sub_apply,hn,hn']
  let Z (k : Bus B) (a b : Qubit) : CMatrix Path Path :=
    (qubitCoordinateProj a ⊗ₖ U k) * ctx.ω.matrix * (qubitCoordinateProj b ⊗ₖ U k)ᴴ
  have hRead (i j : Bus B) (a b : Qubit)
      (hI : ∀ m, siteBlock g m i =
        if m = u then qubitCoordinateProj a else if m = v then qubitCoordinateProj b else 0)
      (hJ : ∀ m, siteBlock g m j =
        if m = u then qubitCoordinateProj b else if m = v then qubitCoordinateProj a else 0) :
      partialTraceRight (W * (ctx.ω.matrix ⊗ₖ K i j) * Wᴴ) = Z u a b + Z v b a := by
    change partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * Wᴴ) = _
    rw [trace_single_input_blocks]
    change (∑ m, mediatorEntry W m i * ctx.ω.matrix * (mediatorEntry W m j)ᴴ) = _
    rw [← Equiv.sum_comp π]
    simp_rw [hEntry, hI, hJ]
    rw [← Finset.sum_subset (Finset.subset_univ ({u,v} : Finset (Bus B)))
      (fun m _ hm => by
        have he : m ≠ u ∧ m ≠ v := by simpa using hm
        simp [he.1,he.2]), Finset.sum_pair huv]
    simp [Z,huv.symm]
  have hTensor : ctx.ω.matrix ⊗ₖ X =
      ctx.ω.matrix ⊗ₖ K x y - ctx.ω.matrix ⊗ₖ K y x := by
    ext p q
    simp only [X, Matrix.kroneckerMap_apply, Matrix.sub_apply, mul_sub]
  have hEq := (ctx.hAnn W hW X hX).1
  rw [hTensor, Matrix.mul_sub, Matrix.sub_mul, HeadlineShadowGDecision.partialTraceRight_sub,
    hRead x y 0 1 hx hy, hRead y x 1 0 hy hx] at hEq
  have hC01 : U u * matterBBlock ctx.ω.matrix 0 1 * (U u)ᴴ =
      U v * matterBBlock ctx.ω.matrix 0 1 * (U v)ᴴ := by
    ext a b
    have he := congrFun (congrFun hEq (0,a)) (1,b)
    simp only [Matrix.sub_apply, Matrix.add_apply, Z, matter_controlled_block_entry,
      zero_ne_one, one_ne_zero, and_self, if_false, if_true,
      add_zero, zero_add, Matrix.zero_apply] at he
    exact sub_eq_zero.mp he
  have hC10 : U u * matterBBlock ctx.ω.matrix 1 0 * (U u)ᴴ =
      U v * matterBBlock ctx.ω.matrix 1 0 * (U v)ᴴ := by
    ext a b
    have he := congrFun (congrFun hEq (1,a)) (0,b)
    simp only [Matrix.sub_apply, Matrix.add_apply, Z, matter_controlled_block_entry,
      zero_ne_one, one_ne_zero, and_self, if_false, if_true,
      add_zero, zero_add, Matrix.zero_apply] at he
    exact (sub_eq_zero.mp he).symm
  let V := (U u)ᴴ * U v
  have hComm (P : CMatrix Qubit Qubit)
      (h : U u * P * (U u)ᴴ = U v * P * (U v)ᴴ) : Commute P V := by
    have he := congrArg (fun A => (U u)ᴴ * A * U v) h
    simp only [Matrix.mul_assoc, hU, Matrix.mul_one] at he
    rw [← Matrix.mul_assoc (U u)ᴴ (U u), hU, Matrix.one_mul] at he
    simpa only [Commute, SemiconjBy, V, Matrix.mul_assoc] using he
  obtain ⟨z,hz⟩ := tilted_two_offdiagonal_blocks_scalar_centralizer ctx.ω.matrix lamA lamB
    hloA hloB hSliceA hSliceB V (hComm _ hC01) (hComm _ hC10)
  have hOut : U v = z • U u := by
    have he := congrArg (U u * ·) hz
    simpa only [V, ← Matrix.mul_assoc, mul_eq_one_comm.mp (hU u), Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one] using he
  refine ⟨z,?_ ,hOut⟩
  intro he
  have hn := hU v
  simp [hOut,he] at hn

open private monomial_B_orbit_entries from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master

/-- The one-inactive-site return for an active tilted gate whose moved
phase edges are covered by phase-aligned controlled swaps. -/
theorem r3_le2_tilted_ge3_edges_ppt_of_inactive_B_and_controlled_swaps
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hLe2 : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (hCount : 3 ≤ ((Finset.univ : Finset (GraphComp H hH)).filter
      (fun c => (compSet H hH c).card = 2)).card)
    (lamA lamB : ℝ) (hloA : -1 < lamA) (hhiA : lamA < 0) (hloB : -1 < lamB)
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + (lamA : ℂ) * Y 1 1 = 0)
    (hSliceB : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + (lamB : ℂ) * Y 1 1 = 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hAct : ¬ HasDiagonalMediatorOrbit g)
    (hSwap : ∀ u v, u ≠ v → H u v ≠ 0 →
      ∃ x y, x ≠ y ∧ H x y = H y x ∧
        (∀ m, siteBlock g m x =
          if m = u then qubitCoordinateProj 0 else if m = v then qubitCoordinateProj 1 else 0) ∧
        (∀ m, siteBlock g m y =
          if m = u then qubitCoordinateProj 1 else if m = v then qubitCoordinateProj 0 else 0))
    (hOffB : ∀ h, localLiftB h ∈ ctx.G → HasDiagonalMediatorOrbit h)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef := by
  apply r3_le2_tilted_ge3_edges_ppt_of_inactive_B_commuting_orbits ctx H hH hDiag hNe hKern
    hLe2 hCount lamA hloA hhiA hSliceA g hg hAct hOffB _ word hWord ρ hρ
  intro h hh P Q
  obtain ⟨a,b,c,d,he,hf,hcd⟩ := three_edges_have_two H hH (by omega)
  have hh' := (liftA_mem_swap_iff ctx h).mpr hh
  obtain ⟨π,U,hU,hForm⟩ := monomial_columns_of_empty_split h
    (localLiftA_unitary_left h (ctx.swap.hG_unit _ hh').1)
    (siteA_monomial_of_two_edges ctx.swap H hH hDiag hNe (fun X => (swap_kernel ctx X).trans (hKern X))
      a b c d he hf hcd h hh' (hOffB h hh))
  let K := gᴴ * (P ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g
  let A := localLiftA K
  let L := (localLiftB h)ᴴ * (((1 : CMatrix Qubit Qubit) ⊗ₖ Q) ⊗ₖ
    (1 : CMatrix (Bus B) (Bus B))) * localLiftB h
  let D (i : Bus B) := (U i)ᴴ * Q * U i
  have hPC := r3_tilted_isPureChoiA ctx H hH hDiag hNe hKern
    lamA hloA.le hhiA hloA.ne' hSliceA g hg
  have hD (i j : Bus B) (hne : i ≠ j) (he : H i j ≠ 0) : D i = D j := by
    obtain ⟨x,y,hxy,hPhase,hx,hy⟩ := hSwap i j hne he
    obtain ⟨z,_,hz⟩ := r3_tilted_controlled_swap_forces_opposite_monomial_proportional
      ctx H hKern lamA lamB hloA hloB hSliceA hSliceB g h hg hh
      x y i j hxy hne hPhase hx hy π U hU hForm
    have hNorm : star z * z = 1 := by
      have hw := hU j
      rw [hz, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, hU] at hw
      simpa using congrFun (congrFun hw 0) 0
    change (U i)ᴴ * Q * U i = (U j)ᴴ * Q * U j
    rw [hz, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hNorm, one_smul]
  have hL (i j : Bus B) : mediatorEntry L i j =
      if i = j then (1 : CMatrix Qubit Qubit) ⊗ₖ D i else 0 :=
    monomial_B_orbit_entries h π U hForm Q i j
  have hLeft (i j : Bus B) : mediatorEntry (A * L) i j = siteBlock K i j ⊗ₖ D j := by
    rw [mediatorEntry_mul, Finset.sum_eq_single j]
    · rw [hL, if_pos rfl]
      change mediatorEntry (localLiftA K) i j * ((1 : CMatrix Qubit Qubit) ⊗ₖ D j) = _
      rw [liftA_mediatorEntry, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    · intro k _ hk
      rw [hL, if_neg hk, Matrix.mul_zero]
    · simp
  have hRight (i j : Bus B) : mediatorEntry (L * A) i j = siteBlock K i j ⊗ₖ D i := by
    rw [mediatorEntry_mul, Finset.sum_eq_single i]
    · rw [hL, if_pos rfl]
      change ((1 : CMatrix Qubit Qubit) ⊗ₖ D i) * mediatorEntry (localLiftA K) i j = _
      rw [liftA_mediatorEntry, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    · intro k _ hk
      rw [hL, if_neg hk.symm, Matrix.zero_mul]
    · simp
  change A * L = L * A
  ext ⟨p,i⟩ ⟨q,j⟩
  change mediatorEntry (A * L) i j p q = mediatorEntry (L * A) i j p q
  rw [hLeft,hRight]
  by_cases hij : i = j
  · subst j
    rfl
  by_cases he : H i j = 0
  · have hZero : siteBlock K i j = 0 := by
      ext r s
      obtain ⟨f,z,hf⟩ := hPC P r s
      have hu := congrFun (congrFun hf i) j
      simpa [K,siteBlock,Matrix.diagonal_apply_ne _ hij,he] using hu
    rw [hZero, Matrix.zero_kronecker, Matrix.zero_kronecker]
  · rw [hD i j hij he]

end ControlledSwap

section TwoEdgeTransport

open private siteSupport siteSupport_diagonal siteSupport_inter support_intertwiner_entries
  pureChoi_has_active_edge cut_of_component diagonal_projector_is_support kron_one_left_injective
  siteBlock liftA_mediatorEntry from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master
open private trace_mul_partialTraceRight from SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion

private abbrev EdgeComponents (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) :=
  (Finset.univ : Finset (GraphComp H hH)).filter (fun c => (compSet H hH c).card = 2)

private structure PhasePair (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) where
  comp : GraphComp H hH
  u : Bus B
  v : Bus B
  distinct : u ≠ v
  edge : H u v ≠ 0
  vertices : compSet H hH comp = {u,v}

omit [Nonempty B] in
private theorem phasePair_of_card_two (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (c : GraphComp H hH) (hc : (compSet H hH c).card = 2) :
    ∃ e : PhasePair H hH, e.comp = c := by
  rcases small_component_vertices H hH c hc.le with ⟨i,hi⟩ | ⟨u,v,huv,he,hs⟩
  · rw [hi, Finset.card_singleton] at hc
    omega
  · exact ⟨⟨c,u,v,huv,he,hs⟩,rfl⟩

private theorem conjugation_preserves_product {n : Type*} [Fintype n] [DecidableEq n]
    (g P Q : CMatrix n n) (hU : gᴴ * g = 1) :
    (g * P * gᴴ) * (g * Q * gᴴ) = g * (P * Q) * gᴴ := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc gᴴ g, hU, Matrix.one_mul]

omit [Nonempty B] in
private theorem support_complement_pair (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hLe2 : ∀ c, (compSet H hH c).card ≤ 2)
    (hDiag : ∀ i, H i i = 0) (g : SiteGate B) (hU : gᴴ * g = 1)
    (hPC : IsPureChoiA H gᴴ) (hAct : ¬ HasDiagonalMediatorOrbit gᴴ)
    (c : PhasePair H hH) (S : Finset (Bus B)) (hS : S.card = 2)
    (hMove : g * siteSupport (compSet H hH c.comp) * gᴴ = siteSupport S)
    (hIso : ∀ i, IsolatedLabel hH i → ∃ j, IsolatedLabel hH j ∧ gᴴ * siteSupport {i} * g = siteSupport {j}) :
    ∃ d, (compSet H hH d).card = 2 ∧ S = compSet H hH d := by
  have hClosed (i j : Bus B) (hi : i ∈ S) (he : H i j ≠ 0) : j ∈ S := by
    by_contra hj
    have hij : i ≠ j := fun e => he (e ▸ hDiag i)
    obtain ⟨O,a,b,hNZ⟩ := pureChoi_has_active_edge hPC hAct i j hij he
    let K := O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))
    let C := siteSupport (compSet H hH c.comp)
    have hCK : C * K = K * C := by
      simp only [C,K,siteSupport,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
    have hCom : siteSupport S * (g * K * gᴴ) = (g * K * gᴴ) * siteSupport S := by
      rw [← hMove]
      change (g * C * gᴴ) * (g * K * gᴴ) = (g * K * gᴴ) * (g * C * gᴴ)
      rw [conjugation_preserves_product g C K hU, conjugation_preserves_product g K C hU, hCK]
    simp only [siteSupport, mediatorSupportProj, siteSupport_diagonal] at hCom
    have eq := congrFun (congrFun hCom (a,i)) (b,j)
    exact hNZ (by simpa [K, Matrix.conjTranspose_conjTranspose, Matrix.diagonal_mul,
      Matrix.mul_diagonal, hi,hj] using eq)
  have hNoIsol (i : Bus B) (hi : i ∈ S) : ¬ IsolatedLabel hH i := by
    intro hI
    obtain ⟨j,hJ,he⟩ := hIso i hI
    let C := compSet H hH c.comp
    have hj : j ∉ C := by
      intro hMem
      have hEq : compOf H hH j = c.comp := (Finset.mem_filter.mp hMem).2
      have hCard : (compSet H hH c.comp).card = 2 := by rw [c.vertices,Finset.card_pair c.distinct]
      rw [← hEq, hJ, Finset.card_singleton] at hCard
      omega
    have hUG := mul_eq_one_comm.mp hU
    have hBack : gᴴ * siteSupport S * g = siteSupport C := by
      rw [← hMove]
      simp only [Matrix.mul_assoc, hU, Matrix.mul_one]
      rw [← Matrix.mul_assoc gᴴ g, hU, Matrix.one_mul]
    have hInter : {i} ∩ S = ({i} : Finset (Bus B)) := Finset.inter_eq_left.mpr (by simpa using hi)
    have hInter' : ({j} : Finset (Bus B)) ∩ C = ∅ := by simp [hj]
    have eq : siteSupport {j} * siteSupport C = siteSupport {j} := by
      rw [← he, ← hBack]
      have h := conjugation_preserves_product gᴴ (siteSupport {i}) (siteSupport S)
        (by simpa only [Matrix.conjTranspose_conjTranspose] using hUG)
      rw [siteSupport_inter, hInter, Matrix.conjTranspose_conjTranspose] at h
      exact h
    rw [siteSupport_inter, hInter'] at eq
    have eq' := congrFun (congrFun eq (0,j)) (0,j)
    simp [siteSupport,mediatorSupportProj,Matrix.kroneckerMap_apply] at eq'
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let d := compOf H hH i
  have hMem : i ∈ compSet H hH d := by simp [compSet,d]
  rcases small_component_vertices H hH d (hLe2 d) with ⟨j,hj⟩ | ⟨u,v,huv,he,hs⟩
  · have hEq : i = j := Finset.mem_singleton.mp (hj ▸ hMem)
    exact (hNoIsol i hi (by simpa [IsolatedLabel,d,hEq] using hj)).elim
  · have hCard : (compSet H hH d).card = 2 := by rw [hs,Finset.card_pair huv]
    refine ⟨d,hCard,(Finset.eq_of_subset_of_card_le ?_ (hS.symm ▸ hCard.symm.le)).symm⟩
    have hvu : H v u ≠ 0 := by
      have h := congrFun (congrFun hH.eq v) u
      simpa only [Matrix.conjTranspose_apply, ← h] using star_ne_zero.mpr he
    rw [hs] at hMem ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hMem
    rcases hMem with h | h
    · have hu : u ∈ S := h ▸ hi
      exact Finset.insert_subset hu (Finset.singleton_subset_iff.mpr (hClosed u v hu he))
    · have hv : v ∈ S := h ▸ hi
      exact Finset.insert_subset (hClosed v u hv hvu) (Finset.singleton_subset_iff.mpr hv)

omit [Nonempty B] in
private theorem split_projector_pair_ray
    {H : CMatrix (Bus B) (Bus B)} {hH : H.IsHermitian} (e : PhasePair H hH)
    (P : CMatrix (Bus B) (Bus B)) (hP : P.IsHermitian) (hSq : P * P = P)
    (d : Bus B → ℝ) (t : ℝ) (ht : t ≠ 0)
    (hForm : P = Matrix.diagonal (fun i => (d i : ℂ)) + (t : ℂ) • H) :
    ∃ w : Bus B → ℂ, (∑ i, star (w i) * w i) = 1 ∧ w e.u ≠ 0 ∧ w e.v ≠ 0 ∧
      (∀ i, i ∉ compSet H hH e.comp → w i = 0) ∧
      mediatorSupportProj (compSet H hH e.comp) * P = Matrix.vecMulVec w (star w) := by
  let u := e.u
  let v := e.v
  let S := compSet H hH e.comp
  have hS : S = {u,v} := e.vertices
  have huv : u ≠ v := e.distinct
  have huv' : u ∈ S := by rw [hS]; simp
  have hvu' : v ∈ S := by rw [hS]; simp
  have hOff (i j : Bus B) (hi : i ∈ S) (hj : j ∉ S) : P i j = 0 := by
    have hne : i ≠ j := fun e => hj (e ▸ hi)
    have he' := (cut_of_component hH e.comp i j).resolve_left (fun h => hj (h.mp hi))
    rw [hForm, Matrix.add_apply, Matrix.diagonal_apply_ne _ hne, Matrix.smul_apply,
      he', smul_zero, zero_add]
  have hEntry (i j : Bus B) (hi : i ≠ j) : P i j = (t : ℂ) * H i j := by
    rw [hForm, Matrix.add_apply, Matrix.diagonal_apply_ne _ hi, zero_add, Matrix.smul_apply, smul_eq_mul]
  have hPuv : P u v ≠ 0 := by
    rw [hEntry u v huv]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) e.edge
  have hSym (i j : Bus B) : star (P i j) = P j i := by
    exact congrFun (congrFun hP.eq j) i
  have hSum (i j : Bus B) (hi : i ∈ S) : P i u * P u j + P i v * P v j = P i j := by
    have he := congrFun (congrFun hSq i) j
    rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ S)
      (fun m _ hm => by rw [hOff i m hi hm,zero_mul]), hS, Finset.sum_pair huv] at he
    exact he
  have hTr : P u u + P v v = 1 := by
    apply mul_right_cancel₀ hPuv
    linear_combination hSum u v huv'
  have hProd : P u u * P v v = P v u * P u v := by
    have h := hSum u u huv'
    linear_combination -h + P u u * hTr
  have hPuu : P u u ≠ 0 := by
    intro hz
    rw [hz,zero_mul, ← hSym u v] at hProd
    exact mul_ne_zero (star_ne_zero.mpr hPuv) hPuv hProd.symm
  have hPSD : P.PosSemidef := by
    simpa only [hP.eq,hSq] using Matrix.posSemidef_conjTranspose_mul_self P
  have hReal : P u u = ((P u u).re : ℂ) := by
    exact Complex.ext rfl (by simpa only [Complex.zero_im,Complex.ofReal_im] using
      (hPSD.diag_nonneg (i := u)).2.symm)
  let c : ℂ := (Real.sqrt (P u u).re : ℝ)
  have hcStar : star c = c := by simp [c]
  have hcSq : c * c = P u u := by
    rw [hReal]
    dsimp only [c]
    norm_cast
    exact Real.mul_self_sqrt (by simpa only [Complex.zero_re] using (hPSD.diag_nonneg (i := u)).1)
  have hc : c ≠ 0 := fun h => hPuu (by simpa only [h,zero_mul] using hcSq.symm)
  let w : Bus B → ℂ := fun i => if i ∈ S then P i u / c else 0
  have hwu : w u = c := by
    simp only [w, huv', if_true, ← hcSq]
    exact mul_div_cancel_right₀ c hc
  have hwv : w v = P v u / c := by simp [w,hvu']
  have hwv' : w v ≠ 0 := by
    rw [hwv, ← hSym]
    exact div_ne_zero (star_ne_zero.mpr hPuv) hc
  have hOuter : mediatorSupportProj S * P = Matrix.vecMulVec w (star w) := by
    rw [mediatorSupportProj]
    ext i j
    rw [Matrix.diagonal_mul]
    simp only [Matrix.vecMulVec_apply, Pi.star_apply]
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · simp only [hi,if_true,one_mul]
        rw [hS] at hi hj
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · rw [hwu,hcStar,hcSq]
        · rw [hwu,hwv,star_div₀,hcStar,hSym]
          field_simp
        · rw [hwu,hwv,hcStar]
          field_simp
        · rw [hwv,star_div₀,hcStar,hSym]
          field_simp
          linear_combination hProd + P v v * hcSq
      · simp [w,hi,hj,hOff i j hi hj]
    · simp [w,hi]
  have hwNorm : (∑ i, star (w i) * w i) = 1 := by
    have hTrace := congrArg Matrix.trace hOuter
    simp only [Matrix.trace] at hTrace
    have hL : (∑ i, (mediatorSupportProj S * P).diag i) = 1 := by
      rw [← Finset.sum_subset (Finset.subset_univ S)
        (fun i _ hi => by simp [mediatorSupportProj, Matrix.diagonal_mul,hi]),
        hS, Finset.sum_pair huv]
      simpa [mediatorSupportProj,Matrix.diagonal_mul,huv',hvu'] using hTr
    have hR : (∑ i, (Matrix.vecMulVec w (star w)).diag i) = 1 := hTrace.symm.trans hL
    simpa only [Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply, mul_comm] using hR
  exact ⟨w,hwNorm,hwu ▸ hc,hwv',fun i hi => by
    change i ∉ S at hi
    exact if_neg hi,hOuter⟩

open private eq_of_equal_site_conjugates from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master

omit [Nonempty B] in
private theorem component_scalar_commutes (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (c : GraphComp H hH) (P : CMatrix (Bus B) (Bus B)) (hP : InStrictB2LReal H P) :
    Commute (mediatorSupportProj (compSet H hH c)) P := by
  obtain ⟨d,t,h⟩ := hP
  change mediatorSupportProj (compSet H hH c) * P = P * mediatorSupportProj (compSet H hH c)
  unfold mediatorSupportProj
  ext i j
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  rcases cut_of_component hH c i j with he | he
  · by_cases hi : i ∈ compSet H hH c
    · simp [hi, he.mp hi]
    · have hj : j ∉ compSet H hH c := fun hj => hi (he.mpr hj)
      simp [hi,hj]
  · by_cases hij : i = j
    · subst j
      exact mul_comm _ _
    · rw [h, Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply,he,smul_zero,zero_add]
      simp

omit [Nonempty B] in
private theorem siteSupport_trace_card (S : Finset (Bus B)) :
    (siteSupport S).trace = (2 : ℂ) * (S.card : ℂ) := by
  change (((1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj S)).trace = _
  rw [trace_kronecker_eq]
  have h : (mediatorSupportProj S).trace = (S.card : ℂ) := by
    simp [mediatorSupportProj, Matrix.trace, Finset.sum_ite_mem]
  rw [h]
  simp

/-- An active tilted letter cannot transport a matching edge to a
coordinate pair containing one endpoint of a phase edge and omitting
the other. Testing the square of the letter makes the preimage of
that singleton a coordinate singleton in the source edge. -/
theorem r3_tilted_active_edge_no_crossing_coordinate_destination
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hLe2 : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (lam : ℝ) (hlo : -1 < lam) (hhi : lam < 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + (lam : ℂ) * Y 1 1 = 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hAct : ¬ HasDiagonalMediatorOrbit g)
    (c : GraphComp H hH) (hc : (compSet H hH c).card = 2) (S : Finset (Bus B))
    (hMove : g * ((1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj (compSet H hH c)) * gᴴ =
      (1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj S)
    (u v : Bus B) (hu : u ∈ S) (hv : v ∉ S) (he : H u v ≠ 0) : False := by
  let d := compOf H hH u
  let C := compSet H hH c
  let D := compSet H hH d
  have huv : u ≠ v := fun h => he (h ▸ hDiag u)
  have hvd : compOf H hH v = d :=
    ((compOf_eq_iff H hH u v).mpr (Relation.ReflTransGen.single ⟨huv,he⟩)).symm
  have hD : D = {u,v} := by
    apply (Finset.eq_of_subset_of_card_le _ _).symm
    · intro k hk
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · simp [D,d,compSet]
      · simp [D,hvd,compSet]
    · rw [Finset.card_pair huv]
      exact hLe2 d
  have hDS : D ∩ S = {u} := by rw [hD]; ext k; simp [hu,hv]
  have hU := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hUR := mul_eq_one_comm.mp hU
  have hAdj : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  have hSquare : localLiftA (g * g) ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]
    exact ctx.hG_mul _ hg _ hg
  have hPC (k : SiteGate B) (hk : localLiftA k ∈ ctx.G) :=
    r3_tilted_isPureChoiA ctx H hH hDiag hNe hKern lam hlo.le hhi hlo.ne' hSlice k hk
  obtain ⟨P,hP,hPH,hPI,hPT,hPL⟩ := r3_pure_choi_component_projector ctx H hH hDiag hNe hKern
    gᴴ hAdj (hPC _ hAdj) D (cut_of_component hH d)
  obtain ⟨Q,hQ,_,_,_,hQL⟩ := r3_pure_choi_component_projector ctx H hH hDiag hNe hKern
    (g * g) hSquare (hPC _ hSquare) C (cut_of_component hH c)
  change g * siteSupport C * gᴴ = siteSupport S at hMove
  simp only [Matrix.conjTranspose_conjTranspose] at hP
  change gᴴ * siteSupport D * g = (1 : CMatrix Qubit Qubit) ⊗ₖ P at hP
  have hPBack : g * ((1 : CMatrix Qubit Qubit) ⊗ₖ P) * gᴴ = siteSupport D := by
    rw [← hP]
    simp only [Matrix.mul_assoc,hUR,Matrix.mul_one]
    rw [← Matrix.mul_assoc g gᴴ,hUR,Matrix.one_mul]
  have hSForw : g * siteSupport S * gᴴ = (1 : CMatrix Qubit Qubit) ⊗ₖ Q := by
    rw [← hMove]
    simpa only [Matrix.conjTranspose_mul,Matrix.mul_assoc] using hQ
  have hComm : ((1 : CMatrix Qubit Qubit) ⊗ₖ P) * siteSupport S =
      siteSupport S * ((1 : CMatrix Qubit Qubit) ⊗ₖ P) := by
    apply eq_of_equal_site_conjugates g hU
    rw [← conjugation_preserves_product g _ _ hU, ← conjugation_preserves_product g _ _ hU,
      hPBack,hSForw]
    have hb := (component_scalar_commutes H hH d Q hQL).eq
    simpa only [siteSupport, ← Matrix.mul_kronecker_mul, Matrix.one_mul] using
      congrArg (fun Z => (1 : CMatrix Qubit Qubit) ⊗ₖ Z) hb
  have hComm' : P * mediatorSupportProj S = mediatorSupportProj S * P := by
    apply kron_one_left_injective
    simpa only [siteSupport, ← Matrix.mul_kronecker_mul, Matrix.one_mul] using hComm
  have hz := congrFun (congrFun hComm' u) v
  have hz' : P u v = 0 := by
    simpa [mediatorSupportProj,Matrix.mul_diagonal,Matrix.diagonal_mul,hu,hv] using hz.symm
  obtain ⟨a,t,ht⟩ := hPL
  have ht0 : t = 0 := by
    have hh := congrFun (congrFun ht u) v
    rw [hz',Matrix.add_apply,Matrix.diagonal_apply_ne _ huv,zero_add,Matrix.smul_apply,
      smul_eq_mul] at hh
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_right he)
  have hPa : P = Matrix.diagonal (fun i => (a i : ℂ)) := by simpa [ht0] using ht
  obtain ⟨R,hR,_⟩ := diagonal_projector_is_support a hPa hPI
  have hSBack : gᴴ * siteSupport S * g = siteSupport C := by
    rw [← hMove]
    simp only [Matrix.mul_assoc,hU,Matrix.mul_one]
    rw [← Matrix.mul_assoc gᴴ g,hU,Matrix.one_mul]
  have hSingleton : gᴴ * siteSupport {u} * g = siteSupport (R ∩ C) := by
    have eq := conjugation_preserves_product gᴴ (siteSupport D) (siteSupport S)
      (by simpa only [Matrix.conjTranspose_conjTranspose] using hUR)
    rw [siteSupport_inter,hDS,Matrix.conjTranspose_conjTranspose,hP,hR,hSBack,
      siteSupport_inter] at eq
    exact eq.symm
  have hTr := congrArg Matrix.trace hSingleton
  rw [Matrix.trace_mul_comm (gᴴ * _), ← Matrix.mul_assoc g gᴴ,hUR,Matrix.one_mul,
    siteSupport_trace_card, siteSupport_trace_card] at hTr
  have hCard : (R ∩ C).card = 1 := by
    exact_mod_cast (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hTr).symm
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hCard
  rw [hi] at hSingleton
  have hForw := inverse_singleton_transport gᴴ
    (by simpa only [Matrix.conjTranspose_conjTranspose] using hUR) u i
    (by simpa only [Matrix.conjTranspose_conjTranspose] using hSingleton)
  rw [Matrix.conjTranspose_conjTranspose] at hForw
  have hiIso := pureChoi_input_singleton_isolated hH hLe2 g hU (hPC _ hg) hAct i u hForw
  have hiC : i ∈ C := (Finset.mem_inter.mp (hi ▸ Finset.mem_singleton_self i)).2
  have hci : compOf H hH i = c := (Finset.mem_filter.mp hiC).2
  have hi' : C = {i} := by simpa [IsolatedLabel,hci] using hiIso
  change C.card = 2 at hc
  rw [hi',Finset.card_singleton] at hc
  omega

private abbrev rayOuter (x y : Bus B → ℂ) : CMatrix (Bus B) (Bus B) :=
  Matrix.vecMulVec x (star y)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem rayOuter_adj (x y : Bus B → ℂ) : (rayOuter x y)ᴴ = rayOuter y x := by
  ext i j
  simp [rayOuter,Matrix.conjTranspose_apply,Matrix.vecMulVec_apply, mul_comm]

omit [DecidableEq B] [Nonempty B] in
private theorem rayOuter_product (a b c d : Bus B → ℂ) :
    rayOuter a b * rayOuter c d = (∑ k, star (b k) * c k) • rayOuter a d := by
  ext i j
  simp only [rayOuter,Matrix.mul_apply,Matrix.vecMulVec_apply,Pi.star_apply,
    Matrix.smul_apply,smul_eq_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

omit [DecidableEq B] [Nonempty B] in
private theorem sandwich_ray_outer (g : SiteGate B) (v w : Bus B → ℂ) :
    ∃ U : CMatrix Qubit Qubit,
      ((1 : CMatrix Qubit Qubit) ⊗ₖ rayOuter w w) * g *
        ((1 : CMatrix Qubit Qubit) ⊗ₖ rayOuter v v) = U ⊗ₖ rayOuter w v := by
  let U : CMatrix Qubit Qubit := fun a b =>
    ∑ m, ∑ i, star (w m) * g (a,m) (b,i) * v i
  refine ⟨U,?_⟩
  have hL (a b : Qubit) (m i : Bus B) :
      (((1 : CMatrix Qubit Qubit) ⊗ₖ rayOuter w w) * g) (a,m) (b,i) =
        ∑ j, (w m * star (w j)) * g (a,j) (b,i) := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single a]
    · simp [Matrix.kroneckerMap_apply,Matrix.vecMulVec_apply]
    · intro c _ hc
      exact Finset.sum_eq_zero fun j _ => by
        simp [Matrix.kroneckerMap_apply,Matrix.one_apply_ne hc.symm]
    · simp
  ext ⟨a,m⟩ ⟨b,i⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single b]
  · simp_rw [hL]
    simp only [U,Matrix.kroneckerMap_apply,Matrix.one_apply_eq,one_mul,Matrix.vecMulVec_apply,
      Pi.star_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  · intro c _ hc
    exact Finset.sum_eq_zero fun j _ => by simp [Matrix.kroneckerMap_apply,Matrix.one_apply_ne hc]
  · simp

omit [Nonempty B] in
private theorem two_ray_transport_factor (g : SiteGate B) (hU : gᴴ * g = 1)
    (v w : Bus B → ℂ) (hv : ∑ k, star (v k) * v k = 1)
    (hw : ∑ k, star (w k) * w k = 1)
    (hMove : g * ((1 : CMatrix Qubit Qubit) ⊗ₖ rayOuter v v) * gᴴ =
      (1 : CMatrix Qubit Qubit) ⊗ₖ rayOuter w w) :
    ∃ U : CMatrix Qubit Qubit, Uᴴ * U = 1 ∧
      g * ((1 : CMatrix Qubit Qubit) ⊗ₖ rayOuter v v) = U ⊗ₖ rayOuter w v := by
  let F := (1 : CMatrix Qubit Qubit) ⊗ₖ rayOuter v v
  let G := (1 : CMatrix Qubit Qubit) ⊗ₖ rayOuter w w
  have hFS : F * F = F := by
    simp only [F, ← Matrix.mul_kronecker_mul,Matrix.one_mul,rayOuter_product v v v v,hv,one_smul]
  have hFH : Fᴴ = F := by simp only [F,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,rayOuter_adj]
  have hInter : G * g = g * F := by
    change g * F * gᴴ = G at hMove
    rw [← hMove,Matrix.mul_assoc (g * _),hU,Matrix.mul_one]
  obtain ⟨U,hForm⟩ := sandwich_ray_outer g v w
  change G * g * F = _ at hForm
  rw [hInter,Matrix.mul_assoc,hFS] at hForm
  refine ⟨U,?_,hForm⟩
  have hProd : (g * F)ᴴ * (g * F) = F := by
    simp only [Matrix.conjTranspose_mul,hFH,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc gᴴ g,hU,Matrix.one_mul,hFS]
  rw [hForm,Matrix.conjTranspose_kronecker,rayOuter_adj, ← Matrix.mul_kronecker_mul,
    rayOuter_product v w w v,hw,one_smul] at hProd
  obtain ⟨m,hm⟩ : ∃ m, v m ≠ 0 := by
    by_contra! hn
    simp [hn] at hv
  ext a b
  have eq := congrFun (congrFun hProd (a,m)) (b,m)
  simp only [F,Matrix.kroneckerMap_apply,Matrix.vecMulVec_apply,Pi.star_apply] at eq
  exact mul_right_cancel₀ (mul_ne_zero hm (star_ne_zero.mpr hm)) eq

private abbrev busProj (S : Finset (Bus B)) := mediatorSupportProj S
private abbrev pairProj {H : CMatrix (Bus B) (Bus B)} {hH : H.IsHermitian}
    (e : PhasePair H hH) := busProj (compSet H hH e.comp)
private abbrev onSite (P : CMatrix (Bus B) (Bus B)) :=
  (1 : CMatrix Qubit Qubit) ⊗ₖ P

omit [Nonempty B] in
private theorem pair_support_disjoint {H : CMatrix (Bus B) (Bus B)} {hH : H.IsHermitian}
    (e f : PhasePair H hH) (hn : e.comp ≠ f.comp) :
    Disjoint (compSet H hH e.comp) (compSet H hH f.comp) := by
  exact Finset.disjoint_left.mpr fun k he hf => hn
    ((Finset.mem_filter.mp he).2.symm.trans (Finset.mem_filter.mp hf).2)

omit [Nonempty B] in
private theorem rank_two_projector_on_two_pairs
    {H : CMatrix (Bus B) (Bus B)} {hH : H.IsHermitian}
    (e f : PhasePair H hH) (hEF : e.comp ≠ f.comp)
    (P : CMatrix (Bus B) (Bus B)) (hPH : P.IsHermitian) (hPI : P * P = P)
    (hPT : P.trace = 2) (hL : InStrictB2LReal H P)
    (d : Bus B → ℝ) (t : ℝ) (ht : t ≠ 0)
    (hForm : P = Matrix.diagonal (fun i => (d i : ℂ)) + (t : ℂ) • H) :
    (1 - pairProj e) * P = pairProj f * P := by
  obtain ⟨v,hv,_,_,_,hVE⟩ := split_projector_pair_ray e P hPH hPI d t ht hForm
  obtain ⟨w,hw,_,_,_,hWF⟩ := split_projector_pair_ray f P hPH hPI d t ht hForm
  let S := compSet H hH e.comp ∪ compSet H hH f.comp
  have hS : busProj S = pairProj e + pairProj f := by
    have hn := pair_support_disjoint e f hEF
    ext i j
    change (mediatorSupportProj S) i j = _
    simp only [mediatorSupportProj, Matrix.add_apply]
    by_cases hij : i = j
    · subst j
      by_cases he : i ∈ compSet H hH e.comp
      · have hf : i ∉ compSet H hH f.comp := fun hf => Finset.disjoint_left.mp hn he hf
        simp [S,he,hf]
      · by_cases hf : i ∈ compSet H hH f.comp <;> simp [S,he,hf]
    · simp [Matrix.diagonal_apply_ne _ hij]
  let R := 1 - busProj S
  have hR : R = Matrix.diagonal (fun i => if i ∈ S then (0 : ℂ) else 1) := by
    ext i j
    by_cases he : i = j
    · subst j
      by_cases hi : i ∈ S <;> simp [R,mediatorSupportProj,hi]
    · simp [R,mediatorSupportProj,Matrix.one_apply_ne he,Matrix.diagonal_apply_ne _ he]
  have hRS : R * R = R := by
    rw [hR,Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : i ∈ S <;> simp [hi]
  have hRH : Rᴴ = R := by
    rw [hR,Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    by_cases hi : i ∈ S <;> simp [hi]
  have hComm : Commute R P := by
    dsimp only [R]
    rw [hS]
    exact (Commute.one_left P).sub_left
      ((component_scalar_commutes H hH e.comp P hL).add_left
        (component_scalar_commutes H hH f.comp P hL))
  have hHerm : (R * P)ᴴ = R * P := by
    rw [Matrix.conjTranspose_mul,hRH,hPH.eq,hComm.eq]
  have hIdem : (R * P) * (R * P) = R * P := by
    calc
      _ = R * (P * R) * P := by simp only [Matrix.mul_assoc]
      _ = (R * R) * (P * P) := by rw [← hComm.eq]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hRS,hPI]
  have hPSD : (R * P).PosSemidef := by
    simpa only [hHerm,hIdem] using Matrix.posSemidef_conjTranspose_mul_self (R * P)
  have hTraceE : (pairProj e * P).trace = 1 := by
    rw [hVE,Matrix.trace_vecMulVec]
    simpa only [dotProduct,Pi.star_apply,mul_comm] using hv
  have hTraceF : (pairProj f * P).trace = 1 := by
    rw [hWF,Matrix.trace_vecMulVec]
    simpa only [dotProduct,Pi.star_apply,mul_comm] using hw
  have hZero : R * P = 0 := hPSD.trace_eq_zero_iff.mp (by
    simp only [R,hS,Matrix.sub_mul,Matrix.add_mul,Matrix.one_mul,Matrix.trace_sub,
      Matrix.trace_add,hPT,hTraceE,hTraceF]
    norm_num)
  dsimp only [R] at hZero
  rw [hS,Matrix.sub_mul,Matrix.one_mul,Matrix.add_mul,sub_eq_zero] at hZero
  rw [Matrix.sub_mul,Matrix.one_mul]
  exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using hZero)

private structure PairRayTransport (g : SiteGate B)
    {H : CMatrix (Bus B) (Bus B)} {hH : H.IsHermitian}
    (source out0 out1 : PhasePair H hH) (P : CMatrix (Bus B) (Bus B)) where
  v0 : Bus B → ℂ
  v1 : Bus B → ℂ
  w0 : Bus B → ℂ
  w1 : Bus B → ℂ
  U0 : CMatrix Qubit Qubit
  U1 : CMatrix Qubit Qubit
  u0 : U0ᴴ * U0 = 1
  u1 : U1ᴴ * U1 = 1
  nv0 : (∑ k, star (v0 k) * v0 k) = 1
  nv1 : (∑ k, star (v1 k) * v1 k) = 1
  nw0 : (∑ k, star (w0 k) * w0 k) = 1
  nw1 : (∑ k, star (w1 k) * w1 k) = 1
  v0supp : ∀ k ∉ compSet H hH source.comp, v0 k = 0
  w0supp : ∀ k ∉ compSet H hH out0.comp, w0 k = 0
  w1supp : ∀ k ∉ compSet H hH out1.comp, w1 k = 0
  w0ne : w0 out0.u ≠ 0
  in0 : rayOuter v0 v0 = pairProj source * P
  in1 : rayOuter v1 v1 = pairProj source * (1 - P)
  gate0 : g * onSite (rayOuter v0 v0) = U0 ⊗ₖ rayOuter w0 v0
  gate1 : g * onSite (rayOuter v1 v1) = U1 ⊗ₖ rayOuter w1 v1

omit [Nonempty B] in
private theorem construct_pair_ray_transport
    {H : CMatrix (Bus B) (Bus B)} {hH : H.IsHermitian}
    (source out0 out1 : PhasePair H hH) (hEF : out0.comp ≠ out1.comp)
    (g : SiteGate B) (hU : gᴴ * g = 1) (P Q : CMatrix (Bus B) (Bus B))
    (hP : gᴴ * onSite (pairProj out0) * g = onSite P)
    (hQ : g * onSite (pairProj source) * gᴴ = onSite Q)
    (hPH : P.IsHermitian) (hPI : P * P = P)
    (hQH : Q.IsHermitian) (hQI : Q * Q = Q) (hQT : Q.trace = 2)
    (dP dQ : Bus B → ℝ) (tP tQ : ℝ) (hPt : tP ≠ 0) (hQt : tQ ≠ 0)
    (hPForm : P = Matrix.diagonal (fun i => (dP i : ℂ)) + (tP : ℂ) • H)
    (hQForm : Q = Matrix.diagonal (fun i => (dQ i : ℂ)) + (tQ : ℂ) • H) :
    Nonempty (PairRayTransport g source out0 out1 P) := by
  have hPC : (1 - P).IsHermitian := by
    change (1 - P)ᴴ = 1 - P
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hPH.eq]
  have hPS : (1 - P) * (1 - P) = 1 - P := by
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.one_mul,hPI,sub_self,sub_zero]
  have hhI : (1 : CMatrix (Bus B) (Bus B)) = Matrix.diagonal (fun _ => 1) := Matrix.diagonal_one.symm
  have hPForm' : 1 - P = Matrix.diagonal (fun i => ((1 - dP i : ℝ) : ℂ)) + ((-tP : ℝ) : ℂ) • H := by
    rw [hPForm,sub_add_eq_sub_sub,hhI,Matrix.diagonal_sub,Complex.ofReal_neg,neg_smul,sub_eq_add_neg]
    congr 2
    funext i
    push_cast
    rfl
  obtain ⟨v0,hv0,_,_,hv0S,hv0E⟩ := split_projector_pair_ray source P hPH hPI dP tP hPt hPForm
  obtain ⟨v1,hv1,_,_,_,hv1E⟩ := split_projector_pair_ray source (1-P) hPC hPS
    (fun i => 1 - dP i) (-tP) (neg_ne_zero.mpr hPt) hPForm'
  obtain ⟨w0,hw0,hw0N,_,hw0S,hw0E⟩ := split_projector_pair_ray out0 Q hQH hQI dQ tQ hQt hQForm
  obtain ⟨w1,hw1,_,_,hw1S,hw1E⟩ := split_projector_pair_ray out1 Q hQH hQI dQ tQ hQt hQForm
  have hQcut := rank_two_projector_on_two_pairs out0 out1 hEF Q hQH hQI hQT ⟨dQ,tQ,hQForm⟩ _ _ hQt hQForm
  have hUR := mul_eq_one_comm.mp hU
  have hPout : g * onSite P * gᴴ = onSite (pairProj out0) := by
    rw [← hP]
    simp only [Matrix.mul_assoc,hUR,Matrix.mul_one]
    rw [← Matrix.mul_assoc g gᴴ,hUR,Matrix.one_mul]
  have hOn (A : CMatrix (Bus B) (Bus B)) : onSite (1 - A) = (1 : SiteGate B) - onSite A := by
    ext p q
    simp [onSite,Matrix.kroneckerMap_apply,Matrix.sub_apply,mul_sub,Matrix.one_apply,Prod.ext_iff]
    by_cases h : p.1 = q.1 <;> simp [h]
  have hPout' : g * onSite (1 - P) * gᴴ = onSite (1 - pairProj out0) := by
    rw [hOn,hOn,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hUR,hPout]
  change pairProj source * P = rayOuter v0 v0 at hv0E
  change pairProj source * (1-P) = rayOuter v1 v1 at hv1E
  change pairProj out0 * Q = rayOuter w0 w0 at hw0E
  change pairProj out1 * Q = rayOuter w1 w1 at hw1E
  have eq0 : g * onSite (rayOuter v0 v0) * gᴴ = onSite (rayOuter w0 w0) := by
    rw [← hv0E,← hw0E]
    have he := conjugation_preserves_product g (onSite P) (onSite (pairProj source)) hU
    rw [hPout,hQ] at he
    simp only [onSite,← Matrix.mul_kronecker_mul,Matrix.one_mul] at he
    rw [← (component_scalar_commutes H hH source.comp P ⟨dP,tP,hPForm⟩).eq] at he
    exact he.symm
  have eq1 : g * onSite (rayOuter v1 v1) * gᴴ = onSite (rayOuter w1 w1) := by
    rw [← hv1E,← hw1E,← hQcut]
    have he := conjugation_preserves_product g (onSite (1-P)) (onSite (pairProj source)) hU
    rw [hPout',hQ] at he
    simp only [onSite,← Matrix.mul_kronecker_mul,Matrix.one_mul] at he
    rw [← (component_scalar_commutes H hH source.comp (1-P)
      ⟨(fun i => 1-dP i),(-tP),hPForm'⟩).eq] at he
    exact he.symm
  obtain ⟨U0,hU0,hg0⟩ := two_ray_transport_factor g hU v0 w0 hv0 hw0 eq0
  obtain ⟨U1,hU1,hg1⟩ := two_ray_transport_factor g hU v1 w1 hv1 hw1 eq1
  exact ⟨⟨v0,v1,w0,w1,U0,U1,hU0,hU1,hv0,hv1,hw0,hw1,hv0S,hw0S,hw1S,hw0N,
    hv0E.symm,hv1E.symm,hg0,hg1⟩⟩

private theorem cross_component_rays_in_shadow
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c d : GraphComp H hH) (hcd : c ≠ d) (v w : Bus B → ℂ)
    (hv : ∀ i ∉ compSet H hH c, v i = 0) (hw : ∀ i ∉ compSet H hH d, w i = 0) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (rayOuter v w) := by
  apply (hKern _).mpr
  constructor
  · intro i
    change v i * star (w i) = 0
    by_cases hi : i ∈ compSet H hH c
    · have hni : i ∉ compSet H hH d := fun hj => hcd
        ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
      simp [hw i hni]
    · simp [hv i hi]
  · simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,rayOuter,Matrix.vecMulVec_apply,Pi.star_apply]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    by_cases hi : i ∈ compSet H hH d
    · by_cases hj : j ∈ compSet H hH c
      · have hn : compOf H hH i ≠ compOf H hH j := by
          rw [(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hj).2]
          exact hcd.symm
        rw [H_eq_zero_across_comp H hH hn,zero_mul]
      · simp [hv j hj]
    · simp [hw i hi]

private theorem crossed_rays_force_population_trace_zero
    (ctx : QuantumContext B) (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (v r w s : Bus B → ℂ)
    (hv : ∑ i, star (v i) * v i = 1) (hr : ∑ i, star (r i) * r i = 1)
    (U V : CMatrix Qubit Qubit)
    (hU : g * onSite (rayOuter v v) = U ⊗ₖ rayOuter w v)
    (hV : g * onSite (rayOuter r r) = V ⊗ₖ rayOuter s r)
    (hInvisible : InQuantumShadowKernel ctx.ω.matrix ctx.T (rayOuter v r))
    (m : Bus B) (hw : w m ≠ 0) (hs : s m ≠ 0) :
    Matrix.trace (reducedA_r3 ctx.ω.matrix * (Vᴴ * U)) = 0 := by
  let W := localLiftA g
  let J := (1 : CMatrix Path Path) ⊗ₖ rayOuter v v
  let K := (1 : CMatrix Path Path) ⊗ₖ rayOuter r r
  let U' := U ⊗ₖ (1 : CMatrix Qubit Qubit)
  let V' := V ⊗ₖ (1 : CMatrix Qubit Qubit)
  let X := ctx.ω.matrix ⊗ₖ rayOuter v r
  let Y := U' * ctx.ω.matrix * V'ᴴ
  have hJ : W * J = U' ⊗ₖ rayOuter w v := by
    simpa only [W,J,U',onSite,← HeadlineShadowGQFTExclusion.localLiftA_mul,localLiftA_kronecker,
      Matrix.one_kronecker_one] using congrArg localLiftA hU
  have hK : W * K = V' ⊗ₖ rayOuter s r := by
    simpa only [W,K,V',onSite,← HeadlineShadowGQFTExclusion.localLiftA_mul,localLiftA_kronecker,
      Matrix.one_kronecker_one] using congrArg localLiftA hV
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
  have hp := (ctx.hAnn W hg _ hInvisible).2 m
  rw [compressedEffect_trace_eq_diag_sum] at hp
  change ∑ p : Path, (W * X * Wᴴ) (p,m) (p,m) = 0 at hp
  rw [hEq] at hp
  simp only [Matrix.kroneckerMap_apply,Matrix.vecMulVec_apply,Pi.star_apply, ← Finset.sum_mul] at hp
  have hp' : Y.trace = 0 := (mul_eq_zero.mp hp).resolve_right (mul_ne_zero hw (star_ne_zero.mpr hs))
  have hTr : Y.trace = (reducedA_r3 ctx.ω.matrix * (Vᴴ * U)).trace := by
    calc
      _ = (((Vᴴ * U) ⊗ₖ (1 : CMatrix Qubit Qubit)) * ctx.ω.matrix).trace := by
        dsimp only [Y,U',V']
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.conjTranspose_kronecker,
          Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      _ = _ := by rw [← trace_mul_partialTraceRight, Matrix.trace_mul_comm]; rfl
  exact hTr.symm.trans hp'

private theorem unitary_qubit_trace_zero_of_weighted_trace_zero
    (P U : CMatrix Qubit Qubit) (hPH : P.IsHermitian) (hPT : P.trace = 1)
    (hU : Uᴴ * U = 1) (h : (P * U).trace = 0) : U.trace = 0 := by
  have hAdj : (P * Uᴴ).trace = 0 := by
    have he := congrArg star h
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hPH.eq,
      Matrix.trace_mul_comm, star_zero] at he
    exact he
  have hC : U * (U.trace • (1 : CMatrix Qubit Qubit) - U) = U.det • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Matrix.trace_fin_two,Matrix.det_fin_two,Fin.sum_univ_two] <;> ring
  have hD := congrArg (Uᴴ * ·) hC
  simp only [← Matrix.mul_assoc Uᴴ U,hU,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one] at hD
  have hTr := congrArg (fun Z => (P * Z).trace) hD
  simp only [Matrix.mul_sub,Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_smul,
    h,hAdj,hPT,smul_eq_mul,mul_one,sub_zero,mul_zero] at hTr
  exact hTr

private abbrev choiVector (U : CMatrix Qubit Qubit) : Path → ℂ :=
  fun k => star (U k.1 k.2)

private theorem choi_entry (U : CMatrix Qubit Qubit) (a r b s : Qubit) :
    (Uᴴ * Matrix.single a b (1 : ℂ) * U) r s =
      Matrix.vecMulVec (choiVector U) (star (choiVector U)) (a,r) (b,s) := by
  rw [Matrix.mul_assoc,Matrix.mul_apply,Finset.sum_eq_single a]
  · have hE : (Matrix.single a b (1 : ℂ) * U) a s = U b s := by
      rw [Matrix.mul_apply,Finset.sum_eq_single b]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    rw [hE]
    simp [choiVector,Matrix.conjTranspose_apply,Matrix.vecMulVec_apply]
  · intro i _ hi
    have hE : (Matrix.single a b (1 : ℂ) * U) i s = 0 := by
      simp [Matrix.mul_apply,Ne.symm hi]
    simp [hE]
  · simp

private theorem choi_quadratic (U V : CMatrix Qubit Qubit) :
    star (choiVector U) ⬝ᵥ
      (Matrix.vecMulVec (choiVector V) (star (choiVector V)) *ᵥ choiVector U) =
      (Complex.normSq (Matrix.trace (Uᴴ * V)) : ℂ) := by
  rw [Matrix.vecMulVec_mulVec,dotProduct_smul]
  have hTr : star (choiVector V) ⬝ᵥ choiVector U = Matrix.trace (Uᴴ * V) := by
    simp only [dotProduct,choiVector,Pi.star_apply,star_star,Matrix.trace,Matrix.diag_apply,
      Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => mul_comm _ _
  have hStar : star (choiVector U) ⬝ᵥ choiVector V = star (Matrix.trace (Uᴴ * V)) := by
    rw [← hTr]
    simp only [dotProduct,star_sum,star_mul',Pi.star_apply,star_star,choiVector,mul_comm]
  rw [hTr,hStar]
  change star (Uᴴ * V).trace * (Uᴴ * V).trace = _
  rw [mul_comm,Complex.star_def,Complex.mul_conj]

private theorem unitary_qubit_trace_norm_le_two (U : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1) :
    ‖U.trace‖ ≤ 2 := by
  have hDiag (i : Qubit) : ‖U i i‖ ≤ 1 := by
    have he := congrFun (congrFun hU i) i
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply_eq,Fin.sum_univ_two] at he
    have hs (a : Qubit) : star (U a i) * U a i = (Complex.normSq (U a i) : ℂ) := by
      rw [mul_comm,Complex.star_def,Complex.mul_conj]
    rw [hs,hs] at he
    have hr := congrArg Complex.re he
    simp only [Complex.add_re,Complex.ofReal_re,Complex.one_re] at hr
    have h0 := Complex.normSq_nonneg (U 0 i)
    have h1 := Complex.normSq_nonneg (U 1 i)
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1), ← Complex.normSq_eq_norm_sq]
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl <;> nlinarith
  rw [Matrix.trace_fin_two]
  exact (norm_add_le ..).trans (by linarith [hDiag 0,hDiag 1])

private theorem choi_difference_no_orthogonal_positive_terms
    (U V S T : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hOrth : (Uᴴ * S).trace = 0)
    (hEq : ∀ O : CMatrix Qubit Qubit, Uᴴ * O * U - Vᴴ * O * V = Sᴴ * O * S - Tᴴ * O * T) :
    ∃ z : ℂ, star z * z = 1 ∧ V = z • U := by
  let C (A : CMatrix Qubit Qubit) := Matrix.vecMulVec (choiVector A) (star (choiVector A))
  have hc : C U - C V = C S - C T := by
    ext ⟨a,r⟩ ⟨b,s⟩
    have he := congrFun (congrFun (hEq (Matrix.single a b 1)) r) s
    simpa only [C,Matrix.sub_apply,← choi_entry] using he
  have he := congrArg (fun Z => star (choiVector U) ⬝ᵥ (Z *ᵥ choiVector U)) hc
  have hI : Complex.normSq ((1 : CMatrix Qubit Qubit).trace) = 4 := by
    norm_num [Matrix.trace_fin_two,Complex.normSq_apply]
  simp only [Matrix.sub_mulVec,dotProduct_sub,C,choi_quadratic,hU,hOrth,Complex.normSq_zero,hI] at he
  have he' : 4 ≤ Complex.normSq ((Uᴴ * V).trace) := by
    have h := congrArg Complex.re he
    simp only [Complex.sub_re,Complex.ofReal_re] at h
    linarith [Complex.normSq_nonneg ((Uᴴ * T).trace)]
  let Q := Uᴴ * V
  have hUR := mul_eq_one_comm.mp hU
  have hQ : Qᴴ * Q = 1 := by
    simp only [Q,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ,hUR,Matrix.one_mul,hV]
  have hMax : Complex.normSq Q.trace = 4 := by
    apply le_antisymm _ he'
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [unitary_qubit_trace_norm_le_two Q hQ,norm_nonneg Q.trace]
  let P : CMatrix Qubit Qubit := ((1/2 : ℝ) : ℂ) • 1
  have hHalf : (0 : ℂ) ≤ ((1/2 : ℝ) : ℂ) := by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1/2)
  have hPS : P.PosSemidef := Matrix.PosSemidef.one.smul hHalf
  have hPT : P.trace = 1 := by simp [P,Matrix.trace_smul]
  have hPD : P 0 0 * P 1 1 - P 0 1 * P 1 0 ≠ 0 := by norm_num [P]
  have hNorm : Complex.normSq (P * Q).trace = 1 := by
    simp only [P,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul,smul_eq_mul,Complex.normSq_mul,
      Complex.normSq_ofReal,hMax]
    norm_num
  obtain ⟨z,hz,hzQ⟩ := unitary_trace_rho_norm_eq_one_imp_scalar P Q hPS hPT hPD hQ
    (mul_eq_one_comm.mp hQ) hNorm
  have hv := congrArg (U * ·) hzQ
  refine ⟨z,by rwa [mul_comm],?_⟩
  simpa only [Q,← Matrix.mul_assoc U Uᴴ,hUR,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one] using hv

omit [Nonempty B] in
private theorem pair_ray_matter_block
    {H : CMatrix (Bus B) (Bus B)} {hH : H.IsHermitian} (e a b : PhasePair H hH)
    (hab : a.comp ≠ b.comp)
    (g : SiteGate B) (P : CMatrix (Bus B) (Bus B)) (r : PairRayTransport g e a b P)
    (O : CMatrix Qubit Qubit) :
    siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) e.u e.v =
      P e.u e.v • (r.U0ᴴ * O * r.U0 - r.U1ᴴ * O * r.U1) := by
  let E := onSite (pairProj e)
  let K := O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))
  let G0 := r.U0 ⊗ₖ rayOuter r.w0 r.v0
  let G1 := r.U1 ⊗ₖ rayOuter r.w1 r.v1
  have hDec : g * E = G0 + G1 := by
    have he : pairProj e * P + pairProj e * (1 - P) = pairProj e := by
      rw [← Matrix.mul_add, add_sub_cancel,Matrix.mul_one]
    have hOn : onSite (rayOuter r.v0 r.v0) + onSite (rayOuter r.v1 r.v1) = E := by
      rw [r.in0,r.in1]
      change ((1 : CMatrix Qubit Qubit) ⊗ₖ (pairProj e * P)) +
        ((1 : CMatrix Qubit Qubit) ⊗ₖ (pairProj e * (1-P))) = _
      rw [← Matrix.kronecker_add,he]
    rw [← hOn,Matrix.mul_add,r.gate0,r.gate1]
  have hDot (x y : Bus B → ℂ) (hx : ∀ k ∉ compSet H hH a.comp, x k = 0)
      (hy : ∀ k ∉ compSet H hH b.comp, y k = 0) :
      (∑ k, star (x k) * y k) = 0 ∧ (∑ k, star (y k) * x k) = 0 := by
    have hDis := pair_support_disjoint a b hab
    constructor <;> apply Finset.sum_eq_zero <;> intro k _
    · by_cases h : k ∈ compSet H hH a.comp
      · exact mul_eq_zero.mpr (Or.inr (hy k fun he => Finset.disjoint_left.mp hDis h he))
      · simp [hx k h]
    · by_cases h : k ∈ compSet H hH a.comp
      · simp [hy k (fun he => Finset.disjoint_left.mp hDis h he)]
      · simp [hx k h]
  have h01 := (hDot r.w0 r.w1 r.w0supp r.w1supp).1
  have h10 := (hDot r.w0 r.w1 r.w0supp r.w1supp).2
  have hEH : Eᴴ = E := by
    simp only [E,onSite,pairProj,busProj,mediatorSupportProj,Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one,Matrix.diagonal_conjTranspose]
    congr 2
    funext i
    by_cases hi : i ∈ compSet H hH e.comp <;> simp [hi]
  have hBig : E * (gᴴ * K * g) * E =
      (r.U0ᴴ * O * r.U0) ⊗ₖ rayOuter r.v0 r.v0 +
      (r.U1ᴴ * O * r.U1) ⊗ₖ rayOuter r.v1 r.v1 := by
    calc
      _ = (g * E)ᴴ * K * (g * E) := by simp only [Matrix.conjTranspose_mul,hEH,Matrix.mul_assoc]
      _ = _ := by
        rw [hDec]
        simp only [G0,G1,K,Matrix.conjTranspose_add,Matrix.conjTranspose_kronecker,
          rayOuter_adj,Matrix.add_mul,Matrix.mul_add, ← Matrix.mul_kronecker_mul,
          Matrix.mul_one,rayOuter_product,r.nw0,r.nw1,h01,h10,
          one_smul,zero_smul,Matrix.kronecker_zero,zero_add,add_zero]
  have hU : e.u ∈ compSet H hH e.comp := by rw [e.vertices]; simp
  have hV : e.v ∈ compSet H hH e.comp := by rw [e.vertices]; simp
  ext i j
  change (gᴴ * K * g) (i,e.u) (j,e.v) = _
  rw [r.in0,r.in1] at hBig
  have he := congrFun (congrFun hBig (i,e.u)) (j,e.v)
  simp only [E,onSite,pairProj,busProj,mediatorSupportProj,siteSupport_diagonal,Matrix.diagonal_mul,
    Matrix.mul_diagonal,hU,hV,if_true,one_mul,mul_one,Matrix.kroneckerMap_apply,Matrix.add_apply,
    Matrix.sub_apply,Matrix.one_apply_ne e.distinct,zero_sub] at he
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply]
  linear_combination he

private theorem two_edge_split_transport_impossible
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hPC : IsPureChoiA H g)
    (hAct : ¬ HasDiagonalMediatorOrbit g)
    (e f : PhasePair H hH) (hef : e.comp ≠ f.comp)
    (P : CMatrix (Bus B) (Bus B)) (d : Bus B → ℝ) (t : ℝ) (ht : t ≠ 0)
    (hP : P = Matrix.diagonal (fun i => (d i : ℂ)) + (t : ℂ) • H)
    (r : PairRayTransport g e e f P) (s : PairRayTransport g f e f P) : False := by
  have hX := cross_component_rays_in_shadow ctx H hH hKern f.comp e.comp hef.symm
    s.v0 r.v0 s.v0supp r.v0supp
  have hTrace := crossed_rays_force_population_trace_zero ctx g hg s.v0 r.v0 s.w0 r.w0
    s.nv0 r.nv0 s.U0 r.U0 s.gate0 r.gate0 hX e.u s.w0ne r.w0ne
  let ρ := reducedA_r3 ctx.ω.matrix
  have hρ : ρ.PosSemidef := partialTraceRight_posSemidef ctx.ω.positive
  have hρT : ρ.trace = 1 := by
    change Matrix.trace (partialTraceRight ctx.ω.matrix) = 1
    rw [← Matrix.one_mul (partialTraceRight ctx.ω.matrix),trace_mul_partialTraceRight,
      Matrix.one_kronecker_one,Matrix.one_mul,ctx.ω.trace_one]
  have hUV : (r.U0ᴴ * s.U0)ᴴ * (r.U0ᴴ * s.U0) = 1 := by
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc r.U0 r.U0ᴴ,mul_eq_one_comm.mp r.u0,Matrix.one_mul,s.u0]
  have hOrth := unitary_qubit_trace_zero_of_weighted_trace_zero ρ (r.U0ᴴ * s.U0)
    hρ.isHermitian hρT hUV hTrace
  have hDiff (O : CMatrix Qubit Qubit) :
      r.U0ᴴ * O * r.U0 - r.U1ᴴ * O * r.U1 = s.U0ᴴ * O * s.U0 - s.U1ᴴ * O * s.U1 := by
    ext i j
    obtain ⟨q,z,hz⟩ := hPC O i j
    have he := congrFun (congrFun hz e.u) e.v
    have hf := congrFun (congrFun hz f.u) f.v
    have hr := congrFun (congrFun (pair_ray_matter_block e e f hef g P r O) i) j
    have hs := congrFun (congrFun (pair_ray_matter_block f e f hef g P s O) i) j
    simp only [Matrix.diagonal_apply_ne _ e.distinct,Matrix.diagonal_apply_ne _ f.distinct,
      Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,zero_add] at he hf
    have hPo (a : PhasePair H hH) : P a.u a.v = (t : ℂ) * H a.u a.v := by
      rw [hP,Matrix.add_apply,Matrix.diagonal_apply_ne _ a.distinct,zero_add,
        Matrix.smul_apply,smul_eq_mul]
    simp only [Matrix.smul_apply,smul_eq_mul,hPo] at hr hs
    change _ = z * H e.u e.v at he
    change _ = z * H f.u f.v at hf
    change (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (i,e.u) (j,e.v) = _ at hr
    change (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (i,f.u) (j,f.v) = _ at hs
    have h0 : z = (t : ℂ) * (r.U0ᴴ * O * r.U0 - r.U1ᴴ * O * r.U1) i j := by
      apply mul_right_cancel₀ e.edge
      linear_combination hr - he
    have h1 : z = (t : ℂ) * (s.U0ᴴ * O * s.U0 - s.U1ᴴ * O * s.U1) i j := by
      apply mul_right_cancel₀ f.edge
      linear_combination hs - hf
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ht) (h0.symm.trans h1)
  obtain ⟨z,hz,hV⟩ := choi_difference_no_orthogonal_positive_terms
    r.U0 r.U1 s.U0 s.U1 r.u0 r.u1 hOrth hDiff
  obtain ⟨O,i,j,hNZ⟩ := pureChoi_has_active_edge hPC hAct e.u e.v e.distinct e.edge
  have hBlock := pair_ray_matter_block e e f hef g P r O
  rw [hV,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,hz,one_smul,sub_self,smul_zero] at hBlock
  exact hNZ (congrFun (congrFun hBlock i) j)

open private diagonalOrbit_of_moves_singletons moveSupport_of_monomial
  monomial_moves_components_of_opposite_tilt word_moves_whole_supports MovesMatchingComponents
  support_injective from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master

omit [Nonempty B] in
private theorem pairProj_mul_of_distinct
    {H : CMatrix (Bus B) (Bus B)} {hH : H.IsHermitian}
    (e f : PhasePair H hH) (hn : e.comp ≠ f.comp) :
    onSite (pairProj e) * onSite (pairProj f) = 0 := by
  change siteSupport (compSet H hH e.comp) * siteSupport (compSet H hH f.comp) = 0
  rw [siteSupport_inter,Finset.disjoint_iff_inter_eq_empty.mp (pair_support_disjoint e f hn)]
  simp [siteSupport,mediatorSupportProj]

private theorem active_tilted_two_edge_coordinate
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hLe2 : ∀ c, (compSet H hH c).card ≤ 2)
    (e f : PhasePair H hH) (hef : e.comp ≠ f.comp)
    (hEdges : EdgeComponents H hH = {e.comp,f.comp})
    (lam : ℝ) (hlo : -1 < lam) (hhi : lam < 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + (lam : ℂ) * Y 1 1 = 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hAct : ¬ HasDiagonalMediatorOrbit g) :
    ∃ d, (compSet H hH d).card = 2 ∧
      g * onSite (pairProj e) * gᴴ = siteSupport (compSet H hH d) := by
  have hCount : 2 ≤ (EdgeComponents H hH).card := by rw [hEdges,Finset.card_pair hef]
  have hc (a : PhasePair H hH) : (compSet H hH a.comp).card = 2 := by
    rw [a.vertices,Finset.card_pair a.distinct]
  have hTwo (d : GraphComp H hH) (hd : (compSet H hH d).card = 2) : d = e.comp ∨ d = f.comp := by
    have h : d ∈ EdgeComponents H hH := by simp [EdgeComponents,hd]
    simpa [hEdges] using h
  have hU := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hUR := mul_eq_one_comm.mp hU
  have hAdj : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  have hUA : gᴴᴴ * gᴴ = 1 := by simpa only [Matrix.conjTranspose_conjTranspose] using hUR
  have hAdjAct : ¬ HasDiagonalMediatorOrbit gᴴ := by
    intro hOff
    have hEf : compOf H hH e.u ≠ compOf H hH f.u := by
      have hmem (a : PhasePair H hH) : compOf H hH a.u = a.comp :=
        (Finset.mem_filter.mp (show a.u ∈ compSet H hH a.comp by rw [a.vertices]; simp)).2
      rwa [hmem,hmem]
    obtain ⟨π,U,hUnits,hForm⟩ := monomial_columns_of_empty_split gᴴ hUA
      (siteA_monomial_of_two_edges ctx H hH hDiag hNe hKern _ _ _ _ e.edge f.edge hEf gᴴ hAdj hOff)
    apply hAct (diagonalOrbit_of_moves_singletons g hUR ?_)
    intro j
    let i := π.symm j
    have h := moveSupport_of_monomial gᴴ π U (fun k => mul_eq_one_comm.mp (hUnits k)) hForm i
    have hb := inverse_singleton_transport gᴴ hUA i (π i) h
    rw [Matrix.conjTranspose_conjTranspose,show π i = j from π.apply_symm_apply j] at hb
    exact ⟨i,hb⟩
  have hPC (k : SiteGate B) (hk : localLiftA k ∈ ctx.G) :=
    r3_tilted_isPureChoiA ctx H hH hDiag hNe hKern lam hlo.le hhi hlo.ne' hSlice k hk
  have hIso (k : SiteGate B) (hk : localLiftA k ∈ ctx.G) :=
    tilted_alphabet_isolated_support ctx H hH hDiag hNe hKern hLe2 hCount lam hlo hhi hSlice g hg hAct k hk
  have hCoord (k : SiteGate B) (hk : localLiftA k ∈ ctx.G) (hK : kᴴ * k = 1)
      (hkAct : ¬ HasDiagonalMediatorOrbit kᴴ) (a : PhasePair H hH)
      (P : CMatrix (Bus B) (Bus B)) (hP : P * P = P) (hT : P.trace = 2)
      (d : Bus B → ℝ) (hD : P = Matrix.diagonal (fun i => (d i : ℂ)))
      (hMove : k * onSite (pairProj a) * kᴴ = onSite P) :
      ∃ b, (compSet H hH b).card = 2 ∧ k * onSite (pairProj a) * kᴴ = siteSupport (compSet H hH b) := by
    have hk' : localLiftA kᴴ ∈ ctx.G := by
      rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
      exact ctx.hG_adj _ hk
    obtain ⟨S,hS,hCard⟩ := diagonal_projector_is_support d hD hP
    have hST : S.card = 2 := by exact_mod_cast hCard.symm.trans hT
    have hMove' : k * siteSupport (compSet H hH a.comp) * kᴴ = siteSupport S := by
      simpa only [hS] using hMove
    obtain ⟨b,hb,hB⟩ := support_complement_pair H hH hLe2 hDiag k hK (hPC _ hk') hkAct a S
      hST hMove' (fun j hj => by
        obtain ⟨m,hm,he⟩ := hIso kᴴ hk' j hj
        exact ⟨m,hm,by simpa only [Matrix.conjTranspose_conjTranspose] using he⟩)
    exact ⟨b,hb,hB ▸ hMove'⟩
  obtain ⟨Q,hQ,hQH,hQI,hQT,dQ,tQ,hQForm⟩ := r3_pure_choi_component_projector ctx H hH hDiag hNe
    hKern g hg (hPC _ hg) _ (cut_of_component hH e.comp)
  obtain ⟨R,hR,hRH,hRI,hRT,dR,tR,hRForm⟩ := r3_pure_choi_component_projector ctx H hH hDiag hNe
    hKern g hg (hPC _ hg) _ (cut_of_component hH f.comp)
  obtain ⟨P,hP,hPH,hPI,hPT,dP,tP,hPForm⟩ := r3_pure_choi_component_projector ctx H hH hDiag hNe
    hKern gᴴ hAdj (hPC _ hAdj) _ (cut_of_component hH e.comp)
  change g * onSite (pairProj e) * gᴴ = onSite Q at hQ
  change g * onSite (pairProj f) * gᴴ = onSite R at hR
  change gᴴ * onSite (pairProj e) * gᴴᴴ = onSite P at hP
  have hQT' : Q.trace = 2 := by simpa [hc e] using hQT
  have hRT' : R.trace = 2 := by simpa [hc f] using hRT
  have hPT' : P.trace = 2 := by simpa [hc e] using hPT
  by_cases htQ : tQ = 0
  · exact hCoord g hg hU hAdjAct e Q hQI hQT' dQ (by simpa [htQ] using hQForm) hQ
  have hEntry (a : PhasePair H hH) : Q a.u a.v ≠ 0 := by
    rw [hQForm,Matrix.add_apply,Matrix.diagonal_apply_ne _ a.distinct,zero_add,Matrix.smul_apply,
      smul_eq_mul]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr htQ) a.edge
  have hProd (a b : PhasePair H hH) (hab : a.comp ≠ b.comp) :
      (g * onSite (pairProj a) * gᴴ) * (g * onSite (pairProj b) * gᴴ) = 0 := by
    rw [conjugation_preserves_product g _ _ hU,pairProj_mul_of_distinct a b hab,Matrix.mul_zero,Matrix.zero_mul]
  have hNot (a : PhasePair H hH) : onSite Q * onSite (pairProj a) ≠ 0 := by
    intro hz
    have he := congrFun (congrFun hz (0,a.u)) (0,a.v)
    have hm : a.v ∈ compSet H hH a.comp := by rw [a.vertices]; simp
    apply hEntry a
    simpa [onSite,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.kroneckerMap_apply,
      mediatorSupportProj,Matrix.mul_diagonal,hm] using he
  have hNR : tR ≠ 0 := by
    intro htR
    obtain ⟨b,hb,hRB⟩ := hCoord g hg hU hAdjAct f R hRI hRT' dR (by simpa [htR] using hRForm) hR
    have he := hProd e f hef
    rw [hQ,hRB] at he
    rcases hTwo b hb with hb' | hb'
    · exact hNot e (by simpa only [hb'] using he)
    · exact hNot f (by simpa only [hb'] using he)
  have hNP : tP ≠ 0 := by
    intro htP
    have hAct' : ¬ HasDiagonalMediatorOrbit gᴴᴴ := by
      simpa only [Matrix.conjTranspose_conjTranspose] using hAct
    obtain ⟨d,hd,hBack⟩ := hCoord gᴴ hAdj hUA hAct' e P hPI hPT' dP
      (by simpa [htP] using hPForm) hP
    rw [Matrix.conjTranspose_conjTranspose] at hBack
    have hF : g * siteSupport (compSet H hH d) * gᴴ = onSite (pairProj e) := by
      rw [← hBack]
      simp only [Matrix.mul_assoc,hUR,Matrix.mul_one]
      rw [← Matrix.mul_assoc g gᴴ,hUR,Matrix.one_mul]
    rcases hTwo d hd with hd' | hd'
    · rw [hd'] at hF
      have he := congrFun (congrFun (kron_one_left_injective (hQ.symm.trans hF)) e.u) e.v
      exact hEntry e (by simpa [mediatorSupportProj,Matrix.diagonal_apply_ne _ e.distinct] using he)
    · rw [hd'] at hF
      have he := hProd e f hef
      change g * onSite (pairProj f) * gᴴ = _ at hF
      rw [hQ,hF] at he
      exact hNot e he
  rw [Matrix.conjTranspose_conjTranspose] at hP
  obtain ⟨r⟩ := construct_pair_ray_transport e e f hef g hU P Q hP hQ hPH hPI hQH hQI hQT'
    dP dQ tP tQ hNP htQ hPForm hQForm
  obtain ⟨s⟩ := construct_pair_ray_transport f e f hef g hU P R hP hR hPH hPI hRH hRI hRT'
    dP dR tP tR hNP hNR hPForm hRForm
  exact (two_edge_split_transport_impossible ctx H hH hKern g hg (hPC _ hg) hAct
    e f hef P dP tP hNP hPForm r s).elim

private theorem tilted_same_site_moves_two_edges
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hLe2 : ∀ c, (compSet H hH c).card ≤ 2)
    (hCount : (EdgeComponents H hH).card = 2)
    (lam : ℝ) (hlo : -1 < lam) (hhi : lam < 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + (lam : ℂ) * Y 1 1 = 0)
    (k : SiteGate B) (hk : localLiftA k ∈ ctx.G) (hAct : ¬ HasDiagonalMediatorOrbit k)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) : MovesMatchingComponents hH g := by
  let V := {c : GraphComp H hH // (compSet H hH c).card = 2}
  have hEdge (p : SiteGate B) (hp : localLiftA p ∈ ctx.G) (ha : ¬ HasDiagonalMediatorOrbit p)
      (c : V) : ∃ d : V, p * siteSupport (compSet H hH c.1) * pᴴ =
        siteSupport (compSet H hH d.1) := by
    have hc : c.1 ∈ EdgeComponents H hH := by simp [EdgeComponents,c.2]
    have hOther : ∃ d ∈ EdgeComponents H hH, d ≠ c.1 := by
      by_contra! hn
      have hS : EdgeComponents H hH ⊆ {c.1} := fun d hd => Finset.mem_singleton.mpr (hn d hd)
      have hle := Finset.card_le_card hS
      rw [hCount,Finset.card_singleton] at hle
      omega
    obtain ⟨d,hd,hn⟩ := hOther
    obtain ⟨e,he⟩ := phasePair_of_card_two H hH c.1 c.2
    obtain ⟨f,hf⟩ := phasePair_of_card_two H hH d (Finset.mem_filter.mp hd).2
    have hSet : EdgeComponents H hH = {e.comp,f.comp} := by
      rw [he,hf]
      apply (Finset.eq_of_subset_of_card_le (Finset.insert_subset hc (Finset.singleton_subset_iff.mpr hd)) _).symm
      rw [hCount,Finset.card_pair hn.symm]
    obtain ⟨b,hb,hMove⟩ := active_tilted_two_edge_coordinate ctx H hH hDiag hNe hKern hLe2
      e f (by rw [he,hf]; exact hn.symm) hSet lam hlo hhi hSlice p hp ha
    exact ⟨⟨b,hb⟩,by simpa only [pairProj,busProj,onSite,siteSupport,he] using hMove⟩
  have hMono (p : SiteGate B) (hp : localLiftA p ∈ ctx.G) (ho : HasDiagonalMediatorOrbit p) :
      IsR3SplitOrLocal p ∅ := by
    obtain ⟨a,b,c,d,he,hf,hcd⟩ := three_edges_have_two H hH hCount.ge
    exact siteA_monomial_of_two_edges ctx H hH hDiag hNe hKern a b c d he hf hcd p hp ho
  have hAll (c : V) : ∃ d : V, g * siteSupport (compSet H hH c.1) * gᴴ =
      siteSupport (compSet H hH d.1) := by
    by_cases ho : HasDiagonalMediatorOrbit g
    · have hkU := localLiftA_unitary_left k (ctx.hG_unit _ hk).1
      have hgU := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
      have hkg : localLiftA (k * g) ∈ ctx.G := by
        rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]
        exact ctx.hG_mul _ hk _ hg
      obtain ⟨π,U,hU,hF⟩ := monomial_columns_of_empty_split g hgU (hMono _ hg ho)
      have hkgA : ¬ HasDiagonalMediatorOrbit (k * g) := by
        intro hs
        obtain ⟨τ,D,hD,hDF⟩ := monomial_columns_of_empty_split (k*g)
          (localLiftA_unitary_left _ (ctx.hG_unit _ hkg).1) (hMono _ hkg hs)
        apply hAct (diagonalOrbit_of_moves_singletons k (mul_eq_one_comm.mp hkU) ?_)
        intro j
        let i := π.symm j
        refine ⟨τ i,?_⟩
        rw [← show π i = j from π.apply_symm_apply j,
          ← moveSupport_of_monomial g π U (fun i => mul_eq_one_comm.mp (hU i)) hF i]
        simpa only [Matrix.conjTranspose_mul,Matrix.mul_assoc] using
          moveSupport_of_monomial (k*g) τ D (fun i => mul_eq_one_comm.mp (hD i)) hDF i
      choose p hp using hEdge k hk hAct
      have hi : Function.Injective p := by
        intro a b hab
        have he := support_injective k hkU ((hp a).trans (by rw [hab,hp b]))
        apply Subtype.ext
        obtain ⟨i,hi⟩ := compSet_nonempty H hH a.1
        have hi' : i ∈ compSet H hH b.1 := he ▸ hi
        exact (Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hi').2
      obtain ⟨d,hd⟩ := hEdge _ hkg hkgA c
      obtain ⟨i,hi⟩ := (Finite.injective_iff_bijective.mp hi).2 d
      refine ⟨i,?_⟩
      apply eq_of_equal_site_conjugates k hkU
      change k * (g * _ * gᴴ) * kᴴ = k * siteSupport (compSet H hH i.1) * kᴴ
      rw [hp i,hi]
      simpa only [Matrix.conjTranspose_mul,Matrix.mul_assoc] using hd
    · exact hEdge g hg ho c
  intro c
  rcases small_component_vertices H hH c (hLe2 c) with ⟨i,hi⟩ | ⟨u,v,huv,_,hUV⟩
  · have hc : compOf H hH i = c :=
      (Finset.mem_filter.mp (show i ∈ compSet H hH c by rw [hi]; simp)).2
    obtain ⟨m,hm,hMove⟩ := tilted_alphabet_isolated_support ctx H hH hDiag hNe hKern hLe2
      hCount.ge lam hlo hhi hSlice k hk hAct g hg i (by show compSet H hH (compOf H hH i) = {i}; rwa [hc])
    exact ⟨compOf H hH m,by rw [hm,hi]; simp,by rw [hi,hm]; exact hMove⟩
  · have hc : (compSet H hH c).card = 2 := by rw [hUV,Finset.card_pair huv]
    obtain ⟨d,he⟩ := hAll ⟨c,hc⟩
    exact ⟨d.1,d.2.trans hc.symm,he⟩

open private wholeSupportProj wholeSupportProj_diag from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private population_of_matrix_unit from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close

private theorem two_moved_edges_force_diagonal_populations
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hCount : 2 ≤ (EdgeComponents H hH).card)
    (W : CMatrix (Whole (Bus B)) (Whole (Bus B))) (hW : W ∈ ctx.G)
    (hMove : ∀ c : GraphComp H hH, ∃ d : GraphComp H hH,
      (compSet H hH d).card = (compSet H hH c).card ∧
      W * wholeSupportProj (compSet H hH c) * Wᴴ = wholeSupportProj (compSet H hH d)) :
    ∀ m i j, i ≠ j → compressedEffect ctx.ω.matrix W m i j = 0 := by
  obtain ⟨u,v,x,y,he,hf,hcd⟩ := three_edges_have_two H hH hCount
  let c := compOf H hH u
  let d := compOf H hH x
  obtain ⟨c',_,hc⟩ := hMove c
  obtain ⟨d',_,hd⟩ := hMove d
  have hU := (ctx.hG_unit _ hW).1
  have hc'd' : c' ≠ d' := by
    intro heq
    have he := hc.trans ((congrArg (fun b => wholeSupportProj (compSet H hH b)) heq).trans hd.symm)
    have hh := congrArg (fun K => Wᴴ * K * W) he
    simp only [Matrix.mul_assoc,hU,Matrix.mul_one] at hh
    rw [← Matrix.mul_assoc Wᴴ W, ← Matrix.mul_assoc Wᴴ W, hU, Matrix.one_mul, Matrix.one_mul,
      wholeSupportProj_diag,wholeSupportProj_diag] at hh
    have eq := congrFun (congrFun hh ((0,0),u)) ((0,0),u)
    simp [compSet,c,d,hcd] at eq
  have hZero (m i : Bus B) (a b : GraphComp H hH)
      (hi : compOf H hH i = a) (hm : compOf H hH m ≠ b)
      (hT : W * wholeSupportProj (compSet H hH a) * Wᴴ = wholeSupportProj (compSet H hH b)) :
      mediatorEntry W m i = 0 := by
    have hRel : wholeSupportProj (compSet H hH b) * W = W * wholeSupportProj (compSet H hH a) := by
      rw [← hT,Matrix.mul_assoc (W * _),hU,Matrix.mul_one]
    rw [wholeSupportProj_diag,wholeSupportProj_diag] at hRel
    ext p q
    have h := congrFun (congrFun hRel (p,m)) (q,i)
    simpa [Matrix.diagonal_mul,Matrix.mul_diagonal,compSet,hm,hi,mediatorEntry] using h.symm
  intro m i j hij
  obtain ⟨D,t,hD⟩ := compressedEffect_in_L_real ctx H hH hDiag hNe hKern W hW m
  have hRead (a b : Bus B) (hab : a ≠ b) (he : H a b ≠ 0) (hZ : mediatorEntry W m a = 0) : (t : ℂ) = 0 := by
    have h := population_of_matrix_unit ctx.ω.matrix W m b a
    rw [hZ,Matrix.conjTranspose_zero,Matrix.mul_zero,Matrix.trace_zero] at h
    have hz : compressedEffect ctx.ω.matrix W m a b = 0 := by
      simpa only [Matrix.trace_mul_single,MulOpposite.op_one,one_smul] using h
    have hEq := congrFun (congrFun hD a) b
    rw [hz,Matrix.add_apply,Matrix.diagonal_apply_ne _ hab,zero_add,Matrix.smul_apply,smul_eq_mul] at hEq
    exact (mul_eq_zero.mp hEq.symm).resolve_right he
  have ht : (t : ℂ) = 0 := by
    by_cases hm : compOf H hH m = c'
    · exact hRead x y (fun eq => hf (eq ▸ hDiag x)) hf
        (hZero m x d d' rfl (hm ▸ hc'd') hd)
    · exact hRead u v (fun eq => he (eq ▸ hDiag u)) he (hZero m u c c' rfl hm hc)
  simpa [Matrix.diagonal_apply_ne _ hij,ht] using congrFun (congrFun hD i) j

/-- Exactly two phase edges also rule out a legal local terminal in the
tilted–tilted matching case. The two-edge projector argument uses both
the population readout and the site matter pullback. -/
theorem r3_le2_tilted_tilted_two_edges_no_terminal_word
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hLe2 : ∀ c, (compSet H hH c).card ≤ 2)
    (hCount : (EdgeComponents H hH).card = 2)
    (lamA lamB : ℝ) (hloA : -1 < lamA) (hhiA : lamA < 0)
    (hloB : -1 < lamB) (hhiB : lamB < 0)
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + (lamA : ℂ) * Y 1 1 = 0)
    (hSliceB : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + (lamB : ℂ) * Y 1 1 = 0)
    (terminal : List (LocalLetter B)) (hTerminal : localCircuit terminal = ctx.T)
    (hLetters : ∀ l ∈ terminal, l.toMatrix ∈ ctx.G) : False := by
  by_cases hSome : (∃ k, localLiftA k ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit k) ∨
      (∃ k, localLiftB k ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit k)
  · have hSite (q : QuantumContext B)
        (hK : ∀ X, InQuantumShadowKernel q.ω.matrix q.T X ↔
          (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
        (a b : ℝ) (ha : -1 < a) (ha' : a < 0) (hb : -1 < b) (hb' : b < 0)
        (hsA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 q.ω.matrix ↔
          Y 0 0 + (a : ℂ) * Y 1 1 = 0)
        (hsB : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 q.swap.ω.matrix ↔
          Y 0 0 + (b : ℂ) * Y 1 1 = 0)
        (hSome : (∃ k, localLiftA k ∈ q.G ∧ ¬ HasDiagonalMediatorOrbit k) ∨
          (∃ k, localLiftB k ∈ q.G ∧ ¬ HasDiagonalMediatorOrbit k))
        (g : SiteGate B) (hg : localLiftA g ∈ q.G) : MovesMatchingComponents hH g := by
      by_cases hLocal : ∃ k, localLiftA k ∈ q.G ∧ ¬ HasDiagonalMediatorOrbit k
      · obtain ⟨k,hk,hAct⟩ := hLocal
        exact tilted_same_site_moves_two_edges q H hH hDiag hNe hK hLe2 hCount
          a ha ha' hsA k hk hAct g hg
      · obtain ⟨k,hk,hAct⟩ := hSome.resolve_left hLocal
        have hSwap : q.swap.swap = q := by cases q; rfl
        have hB : localLiftB g ∈ q.swap.G := by
          apply (liftA_mem_swap_iff q.swap g).mp
          simpa only [hSwap] using hg
        obtain ⟨u,v,x,y,he,hf,hcd⟩ := three_edges_have_two H hH hCount.ge
        have hOff : HasDiagonalMediatorOrbit g := by
          by_contra hn
          exact hLocal ⟨g,hg,hn⟩
        exact monomial_moves_components_of_opposite_tilt q.swap H hH hDiag hNe
          (fun X => (swap_kernel q X).trans (hK X)) b hb hb' hsB k g
          ((liftA_mem_swap_iff q k).mpr hk) hB hAct
          (siteA_monomial_of_two_edges q H hH hDiag hNe hK u v x y he hf hcd g hg hOff)
    have hSwap : ctx.swap.swap = ctx := by cases ctx; rfl
    have hSome' : (∃ k, localLiftA k ∈ ctx.swap.G ∧ ¬ HasDiagonalMediatorOrbit k) ∨
        (∃ k, localLiftB k ∈ ctx.swap.G ∧ ¬ HasDiagonalMediatorOrbit k) := by
      rcases hSome with ⟨k,hk,hAct⟩ | ⟨k,hk,hAct⟩
      · refine Or.inr ⟨k,(liftA_mem_swap_iff ctx.swap k).mp ?_,hAct⟩
        simpa only [hSwap] using hk
      · exact Or.inl ⟨k,(liftA_mem_swap_iff ctx k).mpr hk,hAct⟩
    have hAll : ∀ l ∈ terminal, match l with
        | .siteA g => MovesMatchingComponents hH g
        | .siteB g => MovesMatchingComponents hH g := by
      intro l hl
      have hMem := hLetters l hl
      cases l with
      | siteA g =>
        exact hSite ctx hKern lamA lamB hloA hhiA hloB hhiB hSliceA hSliceB hSome g hMem
      | siteB g =>
        exact hSite ctx.swap (fun X => (swap_kernel ctx X).trans (hKern X))
          lamB lamA hloB hhiB hloA hhiA hSliceB (by simpa only [hSwap] using hSliceA)
          hSome' g ((liftA_mem_swap_iff ctx g).mpr hMem)
    have hPop := two_moved_edges_force_diagonal_populations ctx H hH hDiag hNe hKern hCount.ge
      (localCircuit terminal) (localCircuit_mem_G_of_3B3 ctx terminal hLetters)
      (word_moves_whole_supports hH terminal hAll)
    rw [hTerminal] at hPop
    obtain ⟨m,i,j,hij,hNZ⟩ := r3_terminal_has_nondiagonal_population ctx H hDiag hNe hKern
    exact hNZ (hPop m i j hij)
  · apply no_terminal_word_of_two_inactive_sites ctx H hH hDiag hNe hKern hCount.ge _ _
      terminal hTerminal hLetters
    · intro g hg
      by_contra hn
      exact hSome (Or.inl ⟨g,hg,hn⟩)
    · intro g hg
      by_contra hn
      exact hSome (Or.inr ⟨g,hg,hn⟩)

end TwoEdgeTransport

/-- The data specifying the strict rank-three tilted–tilted matching
branch of an extracted native context. -/
structure TiltedMatchingContext (ctx : QuantumContext B) where
  H : CMatrix (Qubit × B) (Qubit × B)
  hermitian : H.IsHermitian
  diagonal_zero : ∀ i, H i i = 0
  nonzero : H ≠ 0
  kernel : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
    (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0
  small : ∀ c, (compSet H hermitian c).card ≤ 2
  lamA : ℝ
  lamB : ℝ
  hloA : -1 < lamA
  hhiA : lamA < 0
  hloB : -1 < lamB
  hhiB : lamB < 0
  sliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
    Y 0 0 + (lamA : ℂ) * Y 1 1 = 0
  sliceB : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
    Y 0 0 + (lamB : ℂ) * Y 1 1 = 0

def TiltedMatchingContext.edgeCount {ctx : QuantumContext B} (h : TiltedMatchingContext ctx) : ℕ :=
  ((Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
    (fun c => (compSet h.H h.hermitian c).card = 2)).card

/-- A single terminal contradiction covers all strict tilted–tilted
matchings with at least two phase edges. -/
theorem TiltedMatchingContext.no_terminal_of_ge2
    {ctx : QuantumContext B} (h : TiltedMatchingContext ctx) (hc : 2 ≤ h.edgeCount)
    (terminal : List (LocalLetter B)) (hT : localCircuit terminal = ctx.T)
    (hWord : ∀ l ∈ terminal, l.toMatrix ∈ ctx.G) : False := by
  change 2 ≤ (EdgeComponents h.H h.hermitian).card at hc
  by_cases h2 : (EdgeComponents h.H h.hermitian).card = 2
  · exact r3_le2_tilted_tilted_two_edges_no_terminal_word ctx h.H h.hermitian
      h.diagonal_zero h.nonzero h.kernel h.small h2 h.lamA h.lamB h.hloA h.hhiA
      h.hloB h.hhiB h.sliceA h.sliceB terminal hT hWord
  · have h3 : 3 ≤ (EdgeComponents h.H h.hermitian).card := by omega
    exact r3_le2_tilted_tilted_ge3_edges_no_terminal_word ctx h.H h.hermitian
      h.diagonal_zero h.nonzero h.kernel h.small h3 h.lamA h.lamB h.hloA h.hhiA
      h.hloB h.hhiB h.sliceA h.sliceB terminal hT hWord

/-- The canonical native context excludes exactly two phase edges under
the strict tilted–tilted matching hypotheses. -/
theorem quantum_model_r3_tilted_tilted_two_edges_exclusion
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum) :
    ∃ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∃ ctx : QuantumContext (Fin rest),
        ctx.ω = m.point.matter ∧ ctx.T = reindexedCircuit m e m.core.word ∧
        (∀ h : TiltedMatchingContext ctx, h.edgeCount = 2 → False) := by
  obtain ⟨rest,hrest,e,ctx,word,hw,hWord,hT,hCirc,_⟩ :=
    quantum_model_to_context kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  exact ⟨rest,hrest,e,ctx,hw,hCirc,fun h he => h.no_terminal_of_ge2 he.ge word hT hWord⟩

/-- Native exclusion for at least two phase edges, with the checked
zero-slack PPT return for an inactive one-edge alphabet. -/
theorem quantum_model_r3_tilted_tilted_ge2_or_inactive_not_gie
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hBranch : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (ctx : QuantumContext (Fin rest)),
        ctx.ω = m.point.matter → ctx.T = reindexedCircuit m e m.core.word →
        ∃ h : TiltedMatchingContext ctx, 2 ≤ h.edgeCount ∨
          ((∀ g, localLiftA g ∈ ctx.G → HasDiagonalMediatorOrbit g) ∧
           (∀ g, localLiftB g ∈ ctx.G → HasDiagonalMediatorOrbit g))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest,hrest,e,ctx,word,hw,hWord,hT,hCirc,hOut⟩ :=
    quantum_model_to_context kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨h,hCase⟩ := hBranch rest hrest e ctx hw hCirc
  rcases hCase with h2 | ⟨hA,hB⟩
  · exact (h.no_terminal_of_ge2 h2 word hT hWord).elim
  · apply not_gie_of_ppt_return m
    rw [← hOut,← hT]
    exact r3_le2_full_word_ppt_of_inactive_sites ctx h.H h.hermitian h.diagonal_zero h.nonzero
      h.kernel h.small ((h.sliceA _).mpr (by simp)) ((h.sliceA _).mpr (by simp))
      ((h.sliceB _).mpr (by simp)) ((h.sliceB _).mpr (by simp)) hA hB word hWord
      _ (m.point.mediator.reindex e).positive

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2FinishAll
