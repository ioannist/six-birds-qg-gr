import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Uncond

/-! Support transport, sign parity, and repeated common-control returns in the rank-three G16 branch. -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Master

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3PureChoi
open HeadlineShadowGQuantumB2R3Full HeadlineShadowGQuantumB2R3G16AndLe2
open HeadlineShadowGQuantumB2R3G16Close HeadlineShadowGQuantumB2R3G16Uncond

open private swap_kernel liftA_mem_swap_iff monomial_columns_of_empty_split
  pure_supported_block_ppt diag_pauliZ_tensor_one weightedBusEffect r3_ge3_tilted_split_or_local_empty
  weightedBusEffect_mul_left weightedBusEffect_mul_right wholeSupportProj_diag from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2

open private r3_gate_obs_in_L_complex from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Full

open private liftA_smul_eq liftA_add_eq coordinate_projection_selfadjoint
  coordinate_projection_union_disjoint hermitian_square_support
  local_columns_transport_support support_proj_commutes_closed_H
  qubit_conjugate_involution qubit_conjugate_not_scalar from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Uncond

open private compSet_map_edge_permutation kronecker_support_diagonal
  reducedB_isUnit projective_across_every_edge g16_forward_sign
  exists_two_neighbors_in_large_component monomial_liftB_effect_at_pair from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Close

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "M" => Qubit × B
local notation "QMat" => CMatrix Qubit Qubit
local notation "Gate" => CMatrix (Qubit × M) (Qubit × M)
local notation "WholeGate" => CMatrix (Whole M) (Whole M)
local notation "Qproj" => fun (S : Finset M) => (1 : QMat) ⊗ₖ mediatorSupportProj S
local notation "Wproj" => fun (S : Finset M) => (1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj S

local notation "ZA" => pauliZ ⊗ₖ (1 : CMatrix M M)

section Orbit

variable (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
variable (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X : CMatrix (Qubit × B) (Qubit × B), InQuantumShadowKernel (B := B) ctx.ω.matrix ctx.T X ↔
  (∀ i, X i i = 0) ∧ Matrix.trace (H * X : CMatrix (Qubit × B) (Qubit × B)) = 0)
variable (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
variable (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
variable (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)

include hDiag hNe hKern hSlice g hg hG in
private theorem transport_siteB_component
    (h : Gate) (hh : localLiftB h ∈ ctx.G) (hMono : IsR3SplitOrLocal h ∅)
    (c : GraphComp H hH) :
    ∃ (d : GraphComp H hH) (π : M ≃ M) (U : M → QMat),
      (∀ b' j b i, h (b', j) (b, i) = if j = π i then U i b' b else 0) ∧
      (compSet H hH c).map π.toEmbedding = compSet H hH d := by
  have hUnit := localLiftA_unitary_left h (ctx.swap.hG_unit _ ((liftA_mem_swap_iff ctx h).mpr hh)).1
  obtain ⟨π, U, hU, hCols⟩ := monomial_columns_of_empty_split h hUnit hMono
  have hGraph := (r3_g16_monomial_siteB_edge_law ctx H hH hDiag hNe hKern hSlice
    g h hg hh hG π U hU hCols).1
  obtain ⟨i, hi⟩ := compSet_nonempty H hH c
  have hSet := compSet_map_edge_permutation H hH π hGraph i
  rw [(Finset.mem_filter.mp hi).2] at hSet
  exact ⟨compOf H hH (π i), π, U, hCols, hSet⟩

omit [Nonempty B] in
private theorem whole_siteA_transport (a : Gate) (S T : Finset M)
    (h : a * (Qproj S) * aᴴ = Qproj T) :
    localLiftA a * (Wproj S) * (localLiftA a)ᴴ = Wproj T := by
  simpa only [← HeadlineShadowGQFTExclusion.localLiftA_mul,
    ← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose, localLiftA_kronecker,
    Matrix.one_kronecker_one] using congrArg localLiftA h

omit [Nonempty B] in
private theorem whole_siteB_transport (b : Gate) (S T : Finset M)
    (h : b * (Qproj S) * bᴴ = Qproj T) :
    localLiftB b * (Wproj S) * (localLiftB b)ᴴ = Wproj T := by
  simpa only [← HeadlineShadowGQFTExclusion.localLiftB_mul,
    ← HeadlineShadowGQFTExclusion.localLiftB_conjTranspose, localLiftB_kronecker,
    Matrix.one_kronecker_one] using congrArg localLiftB h

omit [Nonempty B] in
private theorem monomial_support_transport (b : Gate) (hb : b * bᴴ = 1)
    (π : M ≃ M) (U : M → QMat)
    (hCols : ∀ b' j a i, b (b', j) (a, i) = if j = π i then U i b' a else 0)
    (S : Finset M) :
    b * (Qproj S) * bᴴ = Qproj (S.map π.toEmbedding) := by
  have hComm : (Qproj (S.map π.toEmbedding)) * b = b * (Qproj S) := by
    change ((1 : QMat) ⊗ₖ mediatorSupportProj (S.map π.toEmbedding)) * b =
      b * ((1 : QMat) ⊗ₖ mediatorSupportProj S)
    rw [kronecker_support_diagonal, kronecker_support_diagonal]
    ext ⟨p, j⟩ ⟨q, i⟩
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, hCols]
    by_cases hj : j = π i
    · subst j
      by_cases hi : i ∈ S <;> simp [hi, Finset.mem_map_equiv]
    · simp [hj]
  rw [← hComm, Matrix.mul_assoc, hb, Matrix.mul_one]

include hDiag hNe hKern hSlice hr g hg hG in
/-- On a graph with only large components, a word with monomial B letters transports
each whole component projector to a whole component projector. -/
theorem r3_ge3_g16A_word_transports_saturated_support_of_all_large
    (hLarge : ∀ c : GraphComp H hH, 3 ≤ (compSet H hH c).card)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hMonoB : ∀ b, LocalLetter.siteB b ∈ word → IsR3SplitOrLocal b ∅)
    (c : GraphComp H hH) :
    ∃ d : GraphComp H hH,
      localCircuit word * (Wproj (compSet H hH c)) * (localCircuit word)ᴴ =
        Wproj (compSet H hH d) := by
  induction word generalizing c with
  | nil => exact ⟨c, by simp [localCircuit]⟩
  | cons l word ih =>
    have hTail := ih (fun k hk => hWord k (List.mem_cons_of_mem _ hk))
      (fun b hb => hMonoB b (List.mem_cons_of_mem _ hb))
    have hl := hWord l (List.mem_cons_self ..)
    have hStep : ∃ d : GraphComp H hH,
        l.toMatrix * (Wproj (compSet H hH c)) * (l.toMatrix)ᴴ =
          Wproj (compSet H hH d) := by
      cases l with
      | siteA a =>
        obtain ⟨d, ha⟩ := r3_ge3_g16A_component_transport_of_all_large ctx H hH hDiag hNe
          hKern hSlice hr hLarge g hg hG a hl c
        exact ⟨d, whole_siteA_transport a _ _ ha⟩
      | siteB b =>
        obtain ⟨d, π, U, hCols, hSet⟩ := transport_siteB_component ctx H hH hDiag hNe
          hKern hSlice g hg hG b hl (hMonoB b (List.mem_cons_self ..)) c
        have hUnit := localLiftA_unitary_right b
          (ctx.swap.hG_unit _ ((liftA_mem_swap_iff ctx b).mpr hl)).2
        refine ⟨d, whole_siteB_transport b _ _ ?_⟩
        rw [← hSet]
        exact monomial_support_transport b hUnit π U hCols _
    obtain ⟨d, hd⟩ := hStep
    obtain ⟨e, he⟩ := hTail d
    refine ⟨e, ?_⟩
    change (localCircuit word * l.toMatrix) * _ * (localCircuit word * l.toMatrix)ᴴ = _
    rw [Matrix.conjTranspose_mul]
    calc
      _ = localCircuit word *
          (l.toMatrix * (Wproj (compSet H hH c)) * (l.toMatrix)ᴴ) *
          (localCircuit word)ᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hd, he]


include hDiag hNe hKern hSlice g hg hG in
/-- A projectively scalar edge fixes the projective B action along every connected
component. The premise concerns one ordered edge for this gate. -/
theorem r3_g16_monomial_siteB_uniform_of_projective_edge
    (hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix))
    (b : Gate) (hb : localLiftB b ∈ ctx.G) (π : M ≃ M) (U : M → QMat)
    (hU : ∀ i, (U i)ᴴ * U i = 1)
    (hCols : ∀ b' j a i, b (b', j) (a, i) = if j = π i then U i b' a else 0)
    (hOneEdge : ∃ (i j : M) (z : ℂ), H i j ≠ 0 ∧ z ≠ 0 ∧ U j = z • U i) :
    ∀ i j, compOf H hH i = compOf H hH j → ∃ z : ℂ, z ≠ 0 ∧ U j = z • U i := by
  obtain ⟨hGraph, R, hLaw⟩ := r3_g16_monomial_siteB_edge_law ctx H hH hDiag hNe hKern
    hSlice g b hg hb hG π U hU hCols
  obtain ⟨i₀, j₀, z₀, h₀, hz₀, hEq₀⟩ := hOneEdge
  intro i j hij
  have hPath := (compOf_eq_iff H hH i j).mp hij
  clear hij
  induction hPath with
  | refl => exact ⟨1, one_ne_zero, (one_smul ℂ _).symm⟩
  | @tail k l _ hkl ih =>
    obtain ⟨s, hs, he₁⟩ := ih
    have hStep := projective_across_every_edge H π U (reducedA_r3 ctx.swap.ω.matrix) R
      (reducedA_r3_posSemidef ctx.swap.ω) (reducedB_isUnit ctx hrB)
      hU (fun x y => (hGraph x y).symm) hLaw i₀ j₀ h₀ z₀ hz₀ hEq₀ k l hkl.2
    obtain ⟨t, ht, he₂⟩ := hStep
    exact ⟨t * s, mul_ne_zero ht hs, by rw [he₂, he₁, smul_smul]⟩

include hDiag hNe hKern hSlice hr g hg hG in
/-- A projectively scalar edge per B letter gives the factor route on every large
component whenever the A letters transport large components to large components. -/
theorem r3_ge3_g16A_component_factor_route_of_projective_edges
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hMoveA : ∀ a, LocalLetter.siteA a ∈ word → ∀ c : GraphComp H hH,
      3 ≤ (compSet H hH c).card →
      ∃ d : GraphComp H hH, 3 ≤ (compSet H hH d).card ∧
        a * (Qproj (compSet H hH c)) * aᴴ = Qproj (compSet H hH d))
    (hProjectiveB : ∀ b, LocalLetter.siteB b ∈ word →
      ∃ (π : M ≃ M) (U : M → QMat), (∀ i, (U i)ᴴ * U i = 1) ∧
        (∀ p j q i, b (p, j) (q, i) = if j = π i then U i p q else 0) ∧
        ∃ (i j : M) (z : ℂ), H i j ≠ 0 ∧ z ≠ 0 ∧ U j = z • U i)
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card) :
    SiteBFactorRoute word (compSet H hH c) := by
  have hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix) := by
    change 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 (swapPathMatrix ctx.ω.matrix))
    rwa [finrank_sliceSubspaceA_r3_swap]
  induction word generalizing c with
  | nil => exact .nil _
  | cons l word ih =>
    have hTail := ih (fun k hk => hWord k (List.mem_cons_of_mem _ hk))
      (fun a ha => hMoveA a (List.mem_cons_of_mem _ ha))
      (fun b hb => hProjectiveB b (List.mem_cons_of_mem _ hb))
    have hl := hWord l (List.mem_cons_self ..)
    cases l with
    | siteA a =>
      obtain ⟨d, hd, hMove⟩ := hMoveA a (List.mem_cons_self ..) c hc
      exact SiteBFactorRoute.siteA_of_projector_transport a
        (localLiftA_unitary_left a (ctx.hG_unit _ hl).1) word _ _ hMove (hTail d hd)
    | siteB b =>
      obtain ⟨π, U, hU, hCols, hEdge⟩ := hProjectiveB b (List.mem_cons_self ..)
      have hGraph := (r3_g16_monomial_siteB_edge_law ctx H hH hDiag hNe hKern
        hSlice g b hg hl hG π U hU hCols).1
      have hProj := r3_g16_monomial_siteB_uniform_of_projective_edge ctx H hH hDiag hNe hKern
        hSlice g hg hG hrB b hl π U hU hCols hEdge
      obtain ⟨i₀, hi₀⟩ := (Finset.card_pos.mp (by omega) : (compSet H hH c).Nonempty)
      let d := compOf H hH (π i₀)
      have hSet := compSet_map_edge_permutation H hH π hGraph i₀
      rw [(Finset.mem_filter.mp hi₀).2] at hSet
      have hd : 3 ≤ (compSet H hH d).card := by rwa [← hSet, Finset.card_map]
      have hPhase (i : M) (hi : i ∈ compSet H hH c) :=
        hProj i₀ i ((Finset.mem_filter.mp hi₀).2.trans (Finset.mem_filter.mp hi).2.symm)
      let phase (i : M) := if hi : i ∈ compSet H hH c then (hPhase i hi).choose else 1
      apply SiteBFactorRoute.siteB_of_uniform_columns b word _ _ π phase (U i₀) _ _ (hTail d hd)
      · intro i hi
        rw [← hSet]
        exact Finset.mem_map.mpr ⟨i, hi, rfl⟩
      · intro i hi j p q
        by_cases hj : j = π i
        · rw [hCols, if_pos hj, if_pos hj, (hPhase i hi).choose_spec.2]
          simp [phase, hi, mul_comm]
        · simp [hCols, hj]

include hDiag hNe hKern hSlice hr g hg hG in
/-- An arbitrary-depth PPT return when every component is large and each
monomial B letter has a projectively scalar edge. -/
theorem r3_ge3_g16A_full_word_ppt_of_all_large_and_projective_edges
    (hLarge : ∀ c : GraphComp H hH, 3 ≤ (compSet H hH c).card)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hProjectiveB : ∀ b, LocalLetter.siteB b ∈ word →
      ∃ (π : M ≃ M) (U : M → QMat), (∀ i, (U i)ᴴ * U i = 1) ∧
        (∀ p j q i, b (p, j) (q, i) = if j = π i then U i p q else 0) ∧
        ∃ (i j : M) (z : ℂ), H i j ≠ 0 ∧ z ≠ 0 ∧ U j = z • U i)
    (ρ : CMatrix M M) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef := by
  apply r3_full_word_ppt_of_component_factor_routes ctx H hH hKern word hWord _ ρ hρ
  intro c
  left
  apply r3_ge3_g16A_component_factor_route_of_projective_edges ctx H hH hDiag hNe hKern
    hSlice hr g hg hG word hWord _ hProjectiveB c (hLarge c)
  intro a ha d _
  obtain ⟨e, he⟩ := r3_ge3_g16A_component_transport_of_all_large ctx H hH hDiag hNe
    hKern hSlice hr hLarge g hg hG a (hWord _ ha) d
  exact ⟨e, hLarge e, he⟩


variable (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)

local notation "Zwhole" => (pauliZ ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix M M)

omit [Nonempty B] in
private theorem whole_siteA_sign (a : Gate) (T : Finset M) (ε : ℝ)
    (hSign : ZA * (a * (Qproj T)) = (ε : ℂ) • (a * (ZA * (Qproj T)))) :
    Zwhole * (localLiftA a * (Wproj T)) =
      (ε : ℂ) • (localLiftA a * (Zwhole * (Wproj T))) := by
  simpa only [← HeadlineShadowGQFTExclusion.localLiftA_mul, localLiftA_kronecker,
    Matrix.one_kronecker_one, liftA_smul_eq] using congrArg localLiftA hSign

omit [Nonempty B] in
private theorem component_projection_eq (c : GraphComp H hH) :
    Matrix.diagonal (fun i => if compOf H hH i = c then (1 : ℂ) else 0) =
      mediatorSupportProj (compSet H hH c) := by
  simp [mediatorSupportProj, compSet]

omit [Nonempty B] in
private theorem restricted_graph_weight (T : Finset M) (θ : ℝ) :
    (Matrix.of fun i j => if i ∈ T ∧ j ∈ T then ((θ / 2 : ℝ) : ℂ) * H i j else 0) =
      ((θ / 2 : ℝ) : ℂ) • (mediatorSupportProj T * H * mediatorSupportProj T) := by
  ext i j
  by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;>
    simp [mediatorSupportProj, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj, smul_eq_mul]

include hDiag hNe hKern hSlice hr g hg hG hc in
/-- Two admitted G16 A gates preserve or reverse the matter sign on a large
input component, including when the intervening support is a matching. -/
theorem r3_ge3_g16A_pair_normalizes_Z
    (a : Gate) (ha : localLiftA a ∈ ctx.G)
    (hA : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice a ha).1) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      (Qproj (compSet H hH c)) * ((a * g)ᴴ * ZA * (a * g)) =
        s • ((Qproj (compSet H hH c)) * ZA) := by
  obtain ⟨_, _, κ, θ, _, e, T, _, _, _, hAbs, _, he, _, hNoniso, hClosed,
    hSrc, hDst, hMove, _, _, hZ, _⟩ := r3_g16_comp_structure ctx hr H hH hDiag hNe hKern
      hSlice c hc g hg hG
  let P : Gate := Qproj (compSet H hH c)
  let Q : Gate := Qproj T
  let K : CMatrix M M := ((θ / 2 : ℝ) : ℂ) •
    (mediatorSupportProj T * H * mediatorSupportProj T)
  let K₀ (z : ℝ) : CMatrix M M := ((z / 2 : ℝ) : ℂ) •
    (mediatorSupportProj (compSet H hH c) * H * mediatorSupportProj (compSet H hH c))
  have hSrc₀ : K₀ κ * K₀ κ = mediatorSupportProj (compSet H hH c) := by
    rw [component_projection_eq H hH c] at hSrc
    unfold K₀
    rw [← restricted_graph_weight H (compSet H hH c) κ]
    simpa only [compSet, Finset.mem_filter, Finset.mem_univ, true_and] using hSrc
  have hSrc' : K₀ θ * K₀ θ = mediatorSupportProj (compSet H hH c) := by
    rcases abs_eq_abs.mp hAbs.symm with h | h
    · simpa only [h] using hSrc₀
    · simpa [h, K₀, neg_div, neg_smul, Matrix.neg_mul, Matrix.mul_neg] using hSrc₀
  have hDst' : K * K = mediatorSupportProj T := by
    dsimp only [K]
    rwa [restricted_graph_weight H T θ] at hDst
  obtain ⟨s, hs, hPull⟩ := r3_ge3_g16Z_on_saturated_support ctx H hH hDiag hNe hKern hSlice hr
    c hc a ha hA T θ hNoniso hClosed hSrc' hDst'
  have hMove' : g * P * gᴴ = Q := by
    rw [component_projection_eq H hH c] at hMove
    exact hMove
  have hLeft := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hInter : gᴴ * Q = P * gᴴ := by
    rw [← hMove', ← Matrix.mul_assoc gᴴ, ← Matrix.mul_assoc gᴴ, hLeft, Matrix.one_mul]
  have hBack : P * ZA = (e : ℂ) • (gᴴ * ((1 : QMat) ⊗ₖ K) * g) := by
    have hZ' : Q * (g * ZA * gᴴ) = (e : ℂ) • ((1 : QMat) ⊗ₖ K) := by
      rwa [restricted_graph_weight H T θ] at hZ
    calc
      _ = gᴴ * (Q * (g * ZA * gᴴ)) * g := by
        rw [← Matrix.mul_assoc gᴴ Q, hInter]
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc gᴴ g, hLeft, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by rw [hZ', Matrix.mul_smul, Matrix.smul_mul]
  have hEE : (e : ℂ) * (e : ℂ) = 1 := by rcases he with rfl | rfl <;> norm_num
  have hReturn : gᴴ * ((1 : QMat) ⊗ₖ K) * g = (e : ℂ) • (P * ZA) := by
    rw [hBack, smul_smul, hEE, one_smul]
  refine ⟨s * (e : ℂ), ?_, ?_⟩
  · rcases hs with rfl | rfl <;> rcases he with rfl | rfl <;> norm_num
  · change P * ((a * g)ᴴ * ZA * (a * g)) = _
    calc
      _ = gᴴ * (Q * (aᴴ * ZA * a)) * g := by
        rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc gᴴ Q, hInter]
        simp only [Matrix.mul_assoc]
      _ = s • (gᴴ * ((1 : QMat) ⊗ₖ K) * g) := by
        change gᴴ * ((Qproj T) * (aᴴ * ZA * a)) * g = _
        rw [hPull, Matrix.mul_smul, Matrix.smul_mul]
      _ = _ := by rw [hReturn, smul_smul]

include hDiag hNe hKern hSlice hr g hg hG hc in
/-- Two G16 A letters compose to a split-or-local A gate. This classification
uses the original large component, with either graph type at the intermediate image. -/
theorem r3_ge3_g16A_pair_is_splitOrLocal
    (a : Gate) (ha : localLiftA a ∈ ctx.G)
    (hA : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice a ha).1) :
    ∃ S : Set M, IsR3SplitOrLocal (a * g) S := by
  have hK : localLiftA (a * g) ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]
    exact ctx.hG_mul _ ha _ hg
  rcases r3_ge3_oneSite_dichotomy ctx hr H hH hDiag hNe hKern hSlice c hc (a * g) hK with hD | hG'
  · exact ⟨_, (r3_classD_to_splitOrLocal ctx H hH hDiag hNe hKern hSlice c hc (a * g) hK
      (fun v => (hD v).1) (fun v => (hD v).2)).1⟩
  · exfalso
    obtain ⟨i, hi, j, _, hij, _, _, hEdge, _⟩ := exists_two_neighbors_in_large_component H hH c hc
    have hj : j ∈ compSet H hH c := by
      have hp := (compOf_eq_iff H hH i j).mpr (Relation.ReflTransGen.single ⟨hij, hEdge⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.symm.trans (Finset.mem_filter.mp hi).2⟩
    obtain ⟨s, _, hSign⟩ := r3_ge3_g16A_pair_normalizes_Z ctx H hH hDiag hNe hKern
      hSlice hr g hg hG c hc a ha hA
    obtain ⟨κ, hκ, hForward⟩ := g16_forward_sign ctx H hH hDiag hNe hKern
      hSlice hr c hc (a * g) hK hG'
    let U := a * g
    let P : Gate := Qproj (compSet H hH c)
    let R := mediatorSupportProj (compSet H hH c)
    have hU := localLiftA_unitary_left U (ctx.hG_unit _ hK).1
    have hSignRight : (Uᴴ * ZA * U) * P = star s • (ZA * P) := by
      have he := congrArg Matrix.conjTranspose hSign
      have hP : Pᴴ = P := by
        dsimp only [P]
        change (((1 : QMat) ⊗ₖ R) : Gate)ᴴ = _
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          (coordinate_projection_selfadjoint (compSet H hH c)).eq]
      have hZ : (ZA : Gate)ᴴ = ZA := by
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, pauliZ_herm.eq]
      simpa only [P, U, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_conjTranspose, hZ, hP, Matrix.mul_assoc] using he
    have hEdgeEq : (Uᴴ * ZA * U) * P =
        κ • ((1 : QMat) ⊗ₖ (R * H * R)) := by
      change ZA * U * P = κ • (U * ((1 : QMat) ⊗ₖ (R * H * R))) at hForward
      calc
        _ = Uᴴ * (ZA * U * P) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hForward, Matrix.mul_smul, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul]
    have hX := congrFun (congrFun (hSignRight.symm.trans hEdgeEq) (0, i)) (0, j)
    change (star s • (ZA * ((1 : QMat) ⊗ₖ R))) (0, i) (0, j) =
      (κ • ((1 : QMat) ⊗ₖ (R * H * R))) (0, i) (0, j) at hX
    simp [R, diag_pauliZ_tensor_one, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.kroneckerMap_apply, hi, hj, hij, mediatorSupportProj, smul_eq_mul, hκ, hEdge] at hX

include hDiag hNe hKern hSlice hr hc in
private theorem g16_of_splitOrLocal_mul_siteA
    (q a : Gate) (hq : localLiftA q ∈ ctx.G) (ha : localLiftA a ∈ ctx.G)
    (hQ : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice q hq).1)
    (S : Set M) (haS : IsR3SplitOrLocal a S) :
    ∃ h : localLiftA (a * q) ∈ ctx.G,
      IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice (a * q) h).1 := by
  have h : localLiftA (a * q) ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]
    exact ctx.hG_mul _ ha _ hq
  refine ⟨h, ?_⟩
  rcases r3_ge3_oneSite_dichotomy ctx hr H hH hDiag hNe hKern hSlice c hc (a * q) h with hD | hG'
  · have haAdj : localLiftA aᴴ ∈ ctx.G := by
      rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
      exact ctx.hG_adj _ ha
    have hA := ctx.hG_unit _ ha
    have he : aᴴ * (a * q) = q := by
      rw [← Matrix.mul_assoc, localLiftA_unitary_left a hA.1, Matrix.one_mul]
    have hK : localLiftA (aᴴ * (a * q)) ∈ ctx.G := by rw [he]; exact hq
    have hTransfer (k : Gate) (hk : localLiftA k ∈ ctx.G) (heq : k = q) :
        IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice k hk).1 := by
      subst k
      exact hQ
    exact (r3_ge3_splitOrLocal_product_excludes_g16 ctx H hH hDiag hNe hKern hSlice hr c hc
      aᴴ (a * q) haAdj h (isR3SplitOrLocal_conjTranspose a S haS (localLiftA_unitary_right a hA.2))
      ⟨_, (r3_classD_to_splitOrLocal ctx H hH hDiag hNe hKern hSlice c hc (a * q) h
        (fun v => (hD v).1) (fun v => (hD v).2)).1⟩ hK (hTransfer _ hK he)).elim
  · exact hG'

omit [DecidableEq B] [Nonempty B] in
private theorem pinched_sign_comp (V L Z P Q : WholeGate) (ε δ : ℝ)
    (hL : Q * L = L * P)
    (hLeft : Z * (V * Q) = (ε : ℂ) • (V * (Z * Q)))
    (hRight : Z * (L * P) = (δ : ℂ) • (L * (Z * P))) :
    Z * ((V * L) * P) = ((ε * δ : ℝ) : ℂ) • ((V * L) * (Z * P)) := by
  calc
    _ = (Z * (V * Q)) * L := by simp only [Matrix.mul_assoc, hL]
    _ = (ε : ℂ) • (V * (Z * (L * P))) := by
      rw [hLeft, Matrix.smul_mul]
      simp only [Matrix.mul_assoc, hL]
    _ = _ := by
      rw [hRight, Matrix.mul_smul, smul_smul, Complex.ofReal_mul, Matrix.mul_assoc]

include hDiag hNe hKern hSlice hr in
/-- A suffix with split-or-local A letters normalizes the A sign when each B
letter carries a reached coordinate projector to another G16 image in the
specified family of large components. -/
theorem r3_ge3_g16A_suffix_sign_of_image_transport
    (allowed : GraphComp H hH → Prop)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hSplitA : ∀ a, LocalLetter.siteA a ∈ word → ∃ S, IsR3SplitOrLocal a S)
    (hImageB : ∀ b, LocalLetter.siteB b ∈ word →
      ∀ d : GraphComp H hH, allowed d → 3 ≤ (compSet H hH d).card →
      ∀ (q : Gate) (hq : localLiftA q ∈ ctx.G),
      IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice q hq).1 →
      ∀ T : Finset M, q * (Qproj (compSet H hH d)) * qᴴ = Qproj T →
      ∃ (d' : GraphComp H hH) (T' : Finset M) (q' : Gate) (hq' : localLiftA q' ∈ ctx.G),
        allowed d' ∧ 3 ≤ (compSet H hH d').card ∧
        IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice q' hq').1 ∧
        q' * (Qproj (compSet H hH d')) * q'ᴴ = Qproj T' ∧
        b * (Qproj T) * bᴴ = Qproj T')
    (d : GraphComp H hH) (hAllowed : allowed d) (hd : 3 ≤ (compSet H hH d).card)
    (q : Gate) (hq : localLiftA q ∈ ctx.G)
    (hQ : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice q hq).1)
    (T : Finset M) (hT : q * (Qproj (compSet H hH d)) * qᴴ = Qproj T) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      Zwhole * (localCircuit word * (Wproj T)) =
        (ε : ℂ) • (localCircuit word * (Zwhole * (Wproj T))) := by
  induction word generalizing d q T with
  | nil =>
    exact ⟨1, Or.inl rfl, by simp [localCircuit]⟩
  | cons l word ih =>
    have hNext := ih (fun k hk => hWord k (List.mem_cons_of_mem _ hk))
      (fun a ha => hSplitA a (List.mem_cons_of_mem _ ha))
      (fun b hb => hImageB b (List.mem_cons_of_mem _ hb))
    have hl := hWord l (List.mem_cons_self ..)
    have hStep :
        ∃ (d' : GraphComp H hH) (T' : Finset M) (q' : Gate)
          (hq' : localLiftA q' ∈ ctx.G) (δ : ℝ),
          allowed d' ∧ 3 ≤ (compSet H hH d').card ∧
          IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice q' hq').1 ∧
          q' * (Qproj (compSet H hH d')) * q'ᴴ = Qproj T' ∧
          l.toMatrix * (Wproj T) * (l.toMatrix)ᴴ = Wproj T' ∧
          (δ = 1 ∨ δ = -1) ∧
          Zwhole * (l.toMatrix * (Wproj T)) = (δ : ℂ) • (l.toMatrix * (Zwhole * (Wproj T))) := by
      cases l with
      | siteA a =>
        obtain ⟨S, haS⟩ := hSplitA a (List.mem_cons_self ..)
        obtain ⟨haq, hAQ⟩ := g16_of_splitOrLocal_mul_siteA ctx H hH hDiag hNe hKern
          hSlice hr d hd q a hq hl hQ S haS
        obtain ⟨T', _, hAQmove⟩ := r3_ge3_g16A_coordinate_siteA_orbit ctx H hH hDiag hNe
          hKern hSlice hr d hd q (a * q) hq haq hQ
        obtain ⟨δ, hδ, hSign⟩ := r3_ge3_splitOrLocal_siteA_Z_normalizes_g16_image
          ctx H hH hDiag hNe hKern hSlice hr d hd q a hq hl hQ S haS T hT
        have haMove : a * (Qproj T) * aᴴ = Qproj T' := by
          rw [← hT, ← hAQmove, Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
        exact ⟨d, T', a * q, haq, δ, hAllowed, hd, hAQ, hAQmove,
          whole_siteA_transport a _ _ haMove, hδ, whole_siteA_sign a T δ hSign⟩
      | siteB b =>
        obtain ⟨d', T', q', hq', hAllow', hd', hQ', hT', hMove⟩ :=
          hImageB b (List.mem_cons_self ..) d hAllowed hd q hq hQ T hT
        refine ⟨d', T', q', hq', 1, hAllow', hd', hQ', hT',
          whole_siteB_transport b _ _ hMove, Or.inl rfl, ?_⟩
        change Zwhole * (localLiftB b * (Wproj T)) =
          ((1 : ℝ) : ℂ) • (localLiftB b * (Zwhole * (Wproj T)))
        rw [Complex.ofReal_one, one_smul, ← Matrix.mul_assoc,
          localLiftB_comm_siteA b pauliZ, Matrix.mul_assoc]
    obtain ⟨d', T', q', hq', δ, hAllow', hd', hQ', hT', hMove, hδ, hSign⟩ := hStep
    obtain ⟨ε, hε, hTailSign⟩ := hNext d' hAllow' hd' q' hq' hQ' T' hT'
    have hInter : (Wproj T') * l.toMatrix = l.toMatrix * (Wproj T) := by
      rw [← hMove, Matrix.mul_assoc (l.toMatrix * (Wproj T)), (ctx.hG_unit _ hl).1, Matrix.mul_one]
    exact ⟨ε * δ, by rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> norm_num,
      pinched_sign_comp (localCircuit word) l.toMatrix Zwhole (Wproj T) (Wproj T')
        ε δ hInter hTailSign hSign⟩

include hDiag hNe hKern hSlice hr hc in
/-- For a suffix with split-or-local A letters, B gates may act nonuniformly
within a G16 image. Stabilizing each reached image support suffices for PPT
at every suffix depth. -/
theorem r3_ge3_g16A_component_ppt_of_image_stabilizing_suffix
    (q : Gate) (hq : localLiftA q ∈ ctx.G)
    (hQ : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice q hq).1)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hSplitA : ∀ a, LocalLetter.siteA a ∈ word → ∃ S, IsR3SplitOrLocal a S)
    (hFixedB : ∀ b, LocalLetter.siteB b ∈ word →
      ∀ (u : Gate) (hu : localLiftA u ∈ ctx.G),
      IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice u hu).1 →
      ∀ T : Finset M, u * (Qproj (compSet H hH c)) * uᴴ = Qproj T →
        b * (Qproj T) * bᴴ = Qproj T)
    (ρ : CMatrix M M) (hρ : ρ.PosSemidef)
    (hρS : ∀ i j, i ∉ compSet H hH c ∨ j ∉ compSet H hH c → ρ i j = 0) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit (LocalLetter.siteA q :: word) * (ctx.ω.matrix ⊗ₖ ρ) *
        (localCircuit (LocalLetter.siteA q :: word))ᴴ))).PosSemidef := by
  obtain ⟨T, _, hT⟩ := r3_ge3_g16A_coordinate_siteA_orbit ctx H hH hDiag hNe hKern hSlice
    hr c hc q q hq hq hQ
  obtain ⟨ε, hε, hSign⟩ := r3_ge3_g16A_suffix_sign_of_image_transport ctx H hH hDiag hNe hKern
    hSlice hr (· = c) word hWord hSplitA (by
      intro b hb d hd hLarge u hu hU T hT
      subst d
      exact ⟨c, T, u, hu, rfl, hLarge, hU, hT, hFixedB b hb u hu hU T hT⟩)
    c rfl hc q hq hQ T hT
  exact r3_ge3_g16A_component_ppt_of_restricted_Z_suffix ctx H hH hDiag hNe hKern hSlice hr
    c hc q hq hQ T hT (localCircuit word) (localCircuit_mem_G_of_3B3 ctx word hWord) ε hε hSign ρ hρ hρS

omit [Fintype B] [Nonempty B] in
private theorem coordinate_support_injective {S T : Finset M} (h : (Qproj S) = Qproj T) :
    S = T := by
  ext i
  have hEntry := congrFun (congrFun h (0, i)) (0, i)
  change (((1 : QMat) ⊗ₖ mediatorSupportProj S) (0, i) (0, i)) =
    (((1 : QMat) ⊗ₖ mediatorSupportProj T) (0, i) (0, i)) at hEntry
  rw [kronecker_support_diagonal, kronecker_support_diagonal] at hEntry
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
    simp_all only [Matrix.diagonal_apply_eq, if_true, if_false, iff_self, one_ne_zero, zero_ne_one]


include hDiag hNe hKern hSlice hr hc in
private theorem g16_image_graph_sign
    (q : Gate) (hq : localLiftA q ∈ ctx.G)
    (hQ : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice q hq).1)
    (T : Finset M) (hT : q * (Qproj (compSet H hH c)) * qᴴ = Qproj T) :
    (∀ i ∈ T, ∃ j ∈ T, H i j ≠ 0) ∧
    ∃ k : ℂ, k ≠ 0 ∧
      q * (ZA * (Qproj (compSet H hH c))) * qᴴ =
        k • ((1 : QMat) ⊗ₖ (mediatorSupportProj T * H * mediatorSupportProj T)) := by
  obtain ⟨_, _, _, θ, _, e, T', _, _, hθ, _, _, he, _, hNon, _, _, _, hm, _, _, _, hz, _⟩ :=
    r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c hc q hq hQ
  rw [component_projection_eq H hH c] at hm
  have hEq : T' = T := coordinate_support_injective (hm.symm.trans hT)
  subst T'
  rw [restricted_graph_weight H T θ] at hz
  refine ⟨hNon, (e : ℂ) * ((θ / 2 : ℝ) : ℂ), mul_ne_zero ?_ ?_, ?_⟩
  · rcases he with rfl | rfl <;> norm_num
  · exact Complex.ofReal_ne_zero.mpr (div_ne_zero hθ two_ne_zero)
  change (q * ZA * qᴴ) * ((1 : QMat) ⊗ₖ mediatorSupportProj T) = _ at hz
  change q * (ZA * ((1 : QMat) ⊗ₖ mediatorSupportProj (compSet H hH c))) * qᴴ = _
  change q * ((1 : QMat) ⊗ₖ mediatorSupportProj (compSet H hH c)) * qᴴ =
    (1 : QMat) ⊗ₖ mediatorSupportProj T at hT
  rw [← hT] at hz
  have hUnit := localLiftA_unitary_left q (ctx.hG_unit _ hq).1
  calc
    _ = (q * ZA * qᴴ) * (q * ((1 : QMat) ⊗ₖ mediatorSupportProj (compSet H hH c)) * qᴴ) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc qᴴ q, hUnit, Matrix.one_mul]
    _ = _ := by
      rw [hz, Matrix.kronecker_smul, smul_smul]

omit [Fintype B] [Nonempty B] in
private theorem matching_bin_from_commutation
    (S T₀ T₁ : Finset M) (hS : S.card = 2)
    (h₀ : T₀.card = 2) (h₁ : T₁.card = 2) (hSub : S ⊆ T₀ ∪ T₁)
    (hClosed₀ : ∀ i ∈ T₀, ∀ j ∉ T₀, H i j = 0)
    (hClosed₁ : ∀ i ∈ T₁, ∀ j ∉ T₁, H i j = 0)
    (hNon : ∀ i ∈ T₀ ∪ T₁, ∃ j ∈ T₀ ∪ T₁, H i j ≠ 0)
    (hComm : ∀ i ∈ S, ∀ j ∈ T₀ ∪ T₁, j ∉ S → H i j = 0)
    (hDiag : ∀ i, H i i = 0) : S = T₀ ∨ S = T₁ := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨j, hj, he⟩ := hNon i (hSub hi)
  have hij : i ≠ j := fun h => he (h ▸ hDiag i)
  have hjS : j ∈ S := by
    by_contra hn
    exact he (hComm i hi j hj hn)
  have eqPair (A : Finset M) (hCard : A.card = 2) (hiA : i ∈ A) (hjA : j ∈ A) :
      ({i, j} : Finset M) = A := by
    apply Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset, hiA, hjA])
    rw [Finset.card_pair hij, hCard]
  rcases Finset.mem_union.mp (hSub hi) with h | h
  · left
    have h' : j ∈ T₀ := by by_contra ht; exact he (hClosed₀ i h j ht)
    exact (eqPair S hS hi hjS).symm.trans (eqPair T₀ h₀ h h')
  · right
    have h' : j ∈ T₁ := by by_contra ht; exact he (hClosed₁ i h j ht)
    exact (eqPair S hS hi hjS).symm.trans (eqPair T₁ h₁ h h')

omit [Nonempty B] in
private theorem site_conj_mul (a V W : Gate) (ha : aᴴ * a = 1) :
    (a * V * aᴴ) * (a * W * aᴴ) = a * (V * W) * aᴴ := by
  calc
    _ = a * (V * (aᴴ * a) * W) * aᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [ha, Matrix.mul_one]

include hDiag hNe hKern hSlice hr g hg hG hc in
/-- Any two G16 transports of the same large component to matching images
pull the edge projectors back to the same unordered pair. -/
theorem r3_ge3_g16A_matching_pullback_independent
    (q : Gate) (hq : localLiftA q ∈ ctx.G)
    (hQ : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice q hq).1)
    (T₀ T₁ U₀ U₁ : Finset M)
    (hT₀ : T₀.card = 2)
    (hU₀ : U₀.card = 2) (hU₁ : U₁.card = 2)
    (hClosedT₀ : ∀ i ∈ T₀, ∀ j ∉ T₀, H i j = 0)
    (hClosedU₀ : ∀ i ∈ U₀, ∀ j ∉ U₀, H i j = 0)
    (hClosedU₁ : ∀ i ∈ U₁, ∀ j ∉ U₁, H i j = 0)
    (hT : g * (Qproj (compSet H hH c)) * gᴴ = Qproj (T₀ ∪ T₁))
    (hU : q * (Qproj (compSet H hH c)) * qᴴ = Qproj (U₀ ∪ U₁)) :
    gᴴ * (Qproj T₀) * g = qᴴ * (Qproj U₀) * q ∨
      gᴴ * (Qproj T₀) * g = qᴴ * (Qproj U₁) * q := by
  let a := q * gᴴ
  have hga : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  have hgaG := r3_g16_adj ctx hr H hH hDiag hNe hKern hSlice c hc g hg hG
  have ha : localLiftA a ∈ ctx.G := by
    rw [show a = q * gᴴ from rfl, ← HeadlineShadowGQFTExclusion.localLiftA_mul]
    exact ctx.hG_mul _ hq _ hga
  obtain ⟨S, haS⟩ := r3_ge3_g16A_pair_is_splitOrLocal ctx H hH hDiag hNe hKern
    hSlice hr gᴴ hga hgaG c hc q hq hQ
  obtain ⟨hLocal, _⟩ := r3_ge3_splitOrLocal_siteA_transports_g16_image ctx H hH hDiag hNe
    hKern hSlice hr c hc g a hg ha hG S haS (T₀ ∪ T₁) hT
  have haU := localLiftA_unitary_right a (ctx.hG_unit _ ha).2
  obtain ⟨D, hDCard, hD⟩ := local_columns_transport_support a haU S haS T₀
    (fun i hi => hLocal i (Finset.mem_union_left T₁ hi))
  let T := T₀ ∪ T₁
  let U := U₀ ∪ U₁
  let P := Qproj (compSet H hH c)
  have hgl := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hql := localLiftA_unitary_left q (ctx.hG_unit _ hq).1
  have haL := localLiftA_unitary_left a (ctx.hG_unit _ ha).1
  have hBack : a * g = q := by simp [a, Matrix.mul_assoc, hgl]
  have hBackAdj : gᴴ * aᴴ = qᴴ := by simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hBack
  have hConj (V : Gate) : a * (g * V * gᴴ) * aᴴ = q * V * qᴴ := by
    calc
      _ = (a * g) * V * (gᴴ * aᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hBack, hBackAdj]
  have hMove : a * (Qproj T) * aᴴ = Qproj U := by
    change a * (Qproj (T₀ ∪ T₁)) * aᴴ = _
    rw [← hT, hConj, hU]
  have hProjMul : (Qproj T) * (Qproj T₀) = Qproj T₀ := by
    change ((1 : QMat) ⊗ₖ mediatorSupportProj T) * ((1 : QMat) ⊗ₖ mediatorSupportProj T₀) = _
    rw [kronecker_support_diagonal, kronecker_support_diagonal]
    change _ = ((1 : QMat) ⊗ₖ mediatorSupportProj T₀)
    rw [kronecker_support_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext p
    by_cases hp : p.2 ∈ T₀ <;> simp [T, hp]
  have hRange : (Qproj U) * (Qproj D) = Qproj D := by
    calc
      _ = (a * (Qproj T) * aᴴ) * (a * (Qproj T₀) * aᴴ) := by rw [hMove, hD]
      _ = a * (Qproj T₀) * aᴴ := by rw [site_conj_mul a _ _ haL, hProjMul]
      _ = _ := hD
  have hSub : D ⊆ U := by
    intro i hi
    by_contra hu
    have he := congrFun (congrFun hRange (0, i)) (0, i)
    change (((1 : QMat) ⊗ₖ mediatorSupportProj U) * ((1 : QMat) ⊗ₖ mediatorSupportProj D)) (0,i) (0,i) =
      (((1 : QMat) ⊗ₖ mediatorSupportProj D)) (0,i) (0,i) at he
    rw [kronecker_support_diagonal, Matrix.diagonal_mul, if_neg hu, zero_mul] at he
    simp [mediatorSupportProj, hi] at he
  obtain ⟨_, k, hk, hK⟩ := g16_image_graph_sign ctx H hH hDiag hNe hKern hSlice hr
    c hc g hg hG T hT
  obtain ⟨hNon, l, hl, hL⟩ := g16_image_graph_sign ctx H hH hDiag hNe hKern hSlice hr
    c hc q hq hQ U hU
  let K : Gate := (1 : QMat) ⊗ₖ (mediatorSupportProj T * H * mediatorSupportProj T)
  let L : Gate := (1 : QMat) ⊗ₖ (mediatorSupportProj U * H * mediatorSupportProj U)
  have hInter : k • (a * K * aᴴ) = l • L := by
    calc
      _ = a * (k • K) * aᴴ := by rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = a * (g * (ZA * P) * gᴴ) * aᴴ := by rw [hK]
      _ = _ := (hConj _).trans hL
  have hKComm : (Qproj T₀) * K = K * (Qproj T₀) := by
    have hC := support_proj_commutes_closed_H H hH T₀ hClosedT₀
    have hTComm : mediatorSupportProj T₀ * mediatorSupportProj T =
        mediatorSupportProj T * mediatorSupportProj T₀ := by
      rw [mediatorSupportProj, mediatorSupportProj, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      exact mul_comm _ _
    change ((1 : QMat) ⊗ₖ mediatorSupportProj T₀) * K = K * ((1 : QMat) ⊗ₖ mediatorSupportProj T₀)
    dsimp only [K]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    congr 1
    let A := mediatorSupportProj T₀
    let R := mediatorSupportProj T
    change A * (R * H * R) = (R * H * R) * A
    change A * H = H * A at hC
    change A * R = R * A at hTComm
    calc
      _ = (A * R) * H * R := by simp only [Matrix.mul_assoc]
      _ = R * (A * H) * R := by rw [hTComm, Matrix.mul_assoc R A H]
      _ = R * H * (A * R) := by rw [hC]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hTComm]; simp only [Matrix.mul_assoc]
  have hLComm : (Qproj D) * L = L * (Qproj D) := by
    have he : (Qproj D) * (a * K * aᴴ) = (a * K * aᴴ) * (Qproj D) := by
      rw [← hD, site_conj_mul a _ _ haL, site_conj_mul a _ _ haL, hKComm]
    have he' : l • ((Qproj D) * L) = l • (L * (Qproj D)) := by
      calc
        _ = (Qproj D) * (l • L) := (Matrix.mul_smul ..).symm
        _ = (Qproj D) * (k • (a * K * aᴴ)) := by rw [hInter]
        _ = (k • (a * K * aᴴ)) * (Qproj D) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, he]
        _ = _ := by rw [hInter, Matrix.smul_mul]
    exact smul_right_injective _ hl he'
  have hClosed : ∀ i ∈ D, ∀ j ∈ U, j ∉ D → H i j = 0 := by
    intro i hi j hj hdj
    have he := congrFun (congrFun hLComm (0,i)) (0,j)
    change (((1 : QMat) ⊗ₖ mediatorSupportProj D) * L) (0,i) (0,j) =
      (L * ((1 : QMat) ⊗ₖ mediatorSupportProj D)) (0,i) (0,j) at he
    rw [kronecker_support_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal] at he
    simpa [L, mediatorSupportProj, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.kroneckerMap_apply, hSub hi, hi, hj, hdj] using he
  have hBins := matching_bin_from_commutation H D U₀ U₁ (hDCard.trans hT₀)
    hU₀ hU₁ hSub hClosedU₀ hClosedU₁ hNon hClosed hDiag
  have hPull : gᴴ * (Qproj T₀) * g = qᴴ * (Qproj D) * q := by
    rw [← hD]
    have h1 : qᴴ * a = gᴴ := by
      simp only [a, ← Matrix.mul_assoc, hql, Matrix.one_mul]
    have h2 : aᴴ * q = g := by simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose h1
    rw [← Matrix.mul_assoc qᴴ, ← Matrix.mul_assoc qᴴ, h1, Matrix.mul_assoc _ aᴴ q, h2]
  rcases hBins with h | h
  · exact Or.inl (h ▸ hPull)
  · exact Or.inr (h ▸ hPull)

include hKern in
private theorem ppt_of_supported_components (W : WholeGate) (hW : W ∈ ctx.G)
    (hReturn : ∀ d : GraphComp H hH, ∀ ρ : CMatrix M M, ρ.PosSemidef →
      (∀ i j, i ∉ compSet H hH d ∨ j ∉ compSet H hH d → ρ i j = 0) →
      (Classification.partialTranspose (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ))).PosSemidef)
    (ρ : CMatrix M M) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  rw [partialTraceRight_eq_sum_componentPinch ctx H hKern (compOf H hH)
    (fun _ _ h => H_eq_zero_across_comp H hH h) W hW ρ]
  let f (d : GraphComp H hH) := partialTraceRight
    (W * (ctx.ω.matrix ⊗ₖ componentBlock (compOf H hH) d ρ) * Wᴴ)
  have hSum : Classification.partialTranspose (∑ d, f d) =
      ∑ d, Classification.partialTranspose (f d) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Classification.partialTranspose, Matrix.sum_apply]
  change (Classification.partialTranspose (∑ d, f d)).PosSemidef
  rw [hSum]
  apply Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero
  intro d _
  exact hReturn d _ (componentBlock_posSemidef _ _ _ hρ) (by
    intro i j h
    rw [componentBlock_apply]
    apply if_neg
    rintro ⟨hi, hj⟩
    exact h.elim (fun hn => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
      (fun hn => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)))

include hDiag hNe hKern hSlice hr g hg hG in
/-- After an initial G16 A letter, arbitrarily many monomial B and split-or-local
A letters give PPT on an all-large graph. The B actions on each reached
component may be nonuniform. -/
theorem r3_ge3_g16A_ppt_of_all_large_and_splitOrLocal_suffix
    (hLarge : ∀ d : GraphComp H hH, 3 ≤ (compSet H hH d).card)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hSplitA : ∀ a, LocalLetter.siteA a ∈ word → ∃ S, IsR3SplitOrLocal a S)
    (hMonoB : ∀ b, LocalLetter.siteB b ∈ word → IsR3SplitOrLocal b ∅)
    (ρ : CMatrix M M) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit (LocalLetter.siteA g :: word) * (ctx.ω.matrix ⊗ₖ ρ) *
        (localCircuit (LocalLetter.siteA g :: word))ᴴ))).PosSemidef := by
  let W := localCircuit (LocalLetter.siteA g :: word)
  have hTail := localCircuit_mem_G_of_3B3 ctx word hWord
  have hW : W ∈ ctx.G := ctx.hG_mul _ hTail _ hg
  apply ppt_of_supported_components ctx H hH hKern W hW _ ρ hρ
  intro d ρd hρd hSupport
  obtain ⟨e, hMove⟩ := r3_ge3_g16A_component_transport_of_all_large ctx H hH hDiag hNe hKern
    hSlice hr hLarge g hg hG g hg d
  obtain ⟨ε, hε, hSign⟩ := r3_ge3_g16A_suffix_sign_of_image_transport ctx H hH hDiag hNe hKern
    hSlice hr (fun _ => True) word hWord hSplitA (by
      intro b hb x _ _ q hq hQ T hT
      obtain ⟨y, hy⟩ := r3_ge3_g16A_component_transport_of_all_large ctx H hH hDiag hNe hKern
        hSlice hr hLarge g hg hG q hq x
      have he : T = compSet H hH y := coordinate_support_injective (hT.symm.trans hy)
      subst T
      have hb' : localLiftB b ∈ ctx.G := hWord _ hb
      obtain ⟨z, π, U, hCols, hSet⟩ := transport_siteB_component ctx H hH hDiag hNe
        hKern hSlice g hg hG b hb' (hMonoB b hb) y
      have hMoveB : b * (Qproj (compSet H hH y)) * bᴴ = Qproj (compSet H hH z) := by
        rw [← hSet]
        exact monomial_support_transport b
          (localLiftA_unitary_right b (ctx.swap.hG_unit _ ((liftA_mem_swap_iff ctx b).mpr hb')).2)
          π U hCols _
      have hGa : localLiftA gᴴ ∈ ctx.G := by
        rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
        exact ctx.hG_adj _ hg
      obtain ⟨x', hPre⟩ := r3_ge3_g16A_component_transport_of_all_large ctx H hH hDiag hNe hKern
        hSlice hr hLarge g hg hG gᴴ hGa z
      have hImage : g * (Qproj (compSet H hH x')) * gᴴ = Qproj (compSet H hH z) := by
        change g * ((1 : QMat) ⊗ₖ mediatorSupportProj (compSet H hH x')) * gᴴ =
          (1 : QMat) ⊗ₖ mediatorSupportProj (compSet H hH z)
        rw [← hPre, Matrix.conjTranspose_conjTranspose]
        have hRight := localLiftA_unitary_right g (ctx.hG_unit _ hg).2
        rw [← Matrix.mul_assoc g (gᴴ * _) g, ← Matrix.mul_assoc g gᴴ,
          hRight, Matrix.one_mul, Matrix.mul_assoc, hRight, Matrix.mul_one]
      exact ⟨x', _, g, hg, trivial, hLarge x', hG, hImage, hMoveB⟩)
    d trivial (hLarge d) g hg hG _ hMove
  exact r3_ge3_g16A_component_ppt_of_restricted_Z_suffix ctx H hH hDiag hNe hKern hSlice hr
    d (hLarge d) g hg hG _ hMove (localCircuit word) hTail ε hε hSign ρd hρd hSupport

include hDiag hNe hKern hSlice hr g hg hG in
/-- The image-stabilizing suffix return extends to arbitrary graphs by supplying
the same full-word PPT separately on rank-one inputs on small components. -/
theorem r3_ge3_g16A_ppt_of_small_returns_and_image_stabilizing_suffix
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hSplitA : ∀ a, LocalLetter.siteA a ∈ word → ∃ S, IsR3SplitOrLocal a S)
    (hFixedB : ∀ b, LocalLetter.siteB b ∈ word →
      ∀ d : GraphComp H hH, 3 ≤ (compSet H hH d).card →
      ∀ (u : Gate) (hu : localLiftA u ∈ ctx.G),
      IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice u hu).1 →
      ∀ T : Finset M, u * (Qproj (compSet H hH d)) * uᴴ = Qproj T →
        b * (Qproj T) * bᴴ = Qproj T)
    (hSmall : ∀ d : GraphComp H hH, (compSet H hH d).card ≤ 2 →
      ∀ v : M → ℂ, (∀ i, i ∉ compSet H hH d → v i = 0) →
      (Classification.partialTranspose (partialTraceRight
        (localCircuit (LocalLetter.siteA g :: word) *
          (ctx.ω.matrix ⊗ₖ Matrix.vecMulVec v (star v)) *
          (localCircuit (LocalLetter.siteA g :: word))ᴴ))).PosSemidef)
    (ρ : CMatrix M M) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit (LocalLetter.siteA g :: word) * (ctx.ω.matrix ⊗ₖ ρ) *
        (localCircuit (LocalLetter.siteA g :: word))ᴴ))).PosSemidef := by
  let W := localCircuit (LocalLetter.siteA g :: word)
  have hW : W ∈ ctx.G := ctx.hG_mul _ (localCircuit_mem_G_of_3B3 ctx word hWord) _ hg
  apply ppt_of_supported_components ctx H hH hKern W hW _ ρ hρ
  intro d ρd hρd hSupport
  by_cases hd : 3 ≤ (compSet H hH d).card
  · exact r3_ge3_g16A_component_ppt_of_image_stabilizing_suffix ctx H hH hDiag hNe hKern hSlice hr
      d hd g hg hG word hWord hSplitA (fun b hb => hFixedB b hb d hd) ρd hρd hSupport
  · exact pure_supported_block_ppt ctx.ω.matrix W _ ρd hρd hSupport (hSmall d (by omega))

include hDiag hNe hKern hSlice hr hc in
private theorem g16_component_pauli_transport
    (q : Gate) (hq : localLiftA q ∈ ctx.G)
    (hQ : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice q hq).1)
    (T : Finset M) (hMove : q * (Qproj (compSet H hH c)) * qᴴ = Qproj T) :
    let S := compSet H hH c
    let HS := mediatorSupportProj S * H * mediatorSupportProj S
    let HT := mediatorSupportProj T * H * mediatorSupportProj T
    ∃ (k : ℂ) (K J : CMatrix M M), k ≠ 0 ∧ K = k • HS ∧ K * K = mediatorSupportProj S ∧
      qᴴ * (pauliZ ⊗ₖ mediatorSupportProj T) * q = (1 : QMat) ⊗ₖ K ∧
      J.IsHermitian ∧ J * J = mediatorSupportProj T ∧ (∀ i, J i i = 0) ∧ J * HT + HT * J = 0 ∧
      q * (pauliX ⊗ₖ mediatorSupportProj S) * qᴴ = pauliZ ⊗ₖ J ∧
        q * (pauliX ⊗ₖ K) * qᴴ = (1 : QMat) ⊗ₖ J := by
  dsimp only
  obtain ⟨_, _, z, w, e, _, T', J, hz, hw, _, he, _, _, _, _, hSq, _, hT, _, hZ,
    _, _, hJh, hJSq, hJdiag, hJAnti, hX, hXK⟩ :=
    r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c hc q hq hQ
  rw [component_projection_eq H hH c] at hSq hT hZ hX
  have hEqT : T' = T := coordinate_support_injective (hT.symm.trans hMove)
  subst T'
  change J * J = mediatorSupportProj T at hJSq
  let S := compSet H hH c
  let Hs := mediatorSupportProj S * H * mediatorSupportProj S
  let Ht := mediatorSupportProj T * H * mediatorSupportProj T
  let K₀ := ((z / 2 : ℝ) : ℂ) • Hs
  let K := (e : ℂ) • K₀
  have hEqK : (fun i j => if compOf H hH i = c ∧ compOf H hH j = c then
        ((z / 2 : ℝ) : ℂ) * H i j else 0) = K₀ := by
    dsimp only [K₀, Hs]
    rw [← restricted_graph_weight H S z]
    ext i j
    simp only [Matrix.of_apply, S, compSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hEqK] at hSq hZ hXK
  rw [restricted_graph_weight H T w] at hJAnti
  have hEE : (e : ℂ) * (e : ℂ) = 1 := by rcases he with rfl | rfl <;> norm_num
  have he0 : (e : ℂ) ≠ 0 := fun h => by rw [h, zero_mul] at hEE; exact zero_ne_one hEE
  have hθ : ((w / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero hw two_ne_zero)
  refine ⟨(e : ℂ) * ((z / 2 : ℝ) : ℂ), K, J,
    mul_ne_zero he0 (Complex.ofReal_ne_zero.mpr (div_ne_zero hz two_ne_zero)),
    smul_smul .., ?_, ?_, hJh, hJSq, hJdiag, ?_, hX, ?_⟩
  · simp only [K, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hEE, one_smul, hSq]
  · have hqU := localLiftA_unitary_left q (ctx.hG_unit _ hq).1
    have hInter : (Qproj T) * q = q * (Qproj S) := by
      rw [← hMove, Matrix.mul_assoc (q * (Qproj S)), hqU, Matrix.mul_one]
    have heq : pauliZ ⊗ₖ mediatorSupportProj T = ZA * (Qproj T) := by
      change _ = ZA * ((1 : QMat) ⊗ₖ mediatorSupportProj T)
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [heq]
    calc
      _ = (qᴴ * ZA * q) * (Qproj S) := by simp only [Matrix.mul_assoc, hInter]
      _ = _ := by simpa only [K, Matrix.kronecker_smul] using hZ
  · change J * (((w / 2 : ℝ) : ℂ) • Ht) + (((w / 2 : ℝ) : ℂ) • Ht) * J = 0 at hJAnti
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add] at hJAnti
    exact (smul_eq_zero.mp hJAnti).resolve_left hθ
  · dsimp only [K]
    rw [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, hXK, smul_smul, hEE, one_smul]

end Orbit

section MixedObservable

private def pauliXBusBlock (A : Gate) : CMatrix M M :=
  Matrix.of fun i j => A (0, i) (1, j) + A (1, i) (0, j)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem pauliXBusBlock_tensor (F : QMat) (D : CMatrix M M) :
    pauliXBusBlock (F ⊗ₖ D) = (F 0 1 + F 1 0) • D := by
  ext i j
  simp only [pauliXBusBlock, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.smul_apply, smul_eq_mul, add_mul]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem pauliXBusBlock_add (V W : Gate) :
    pauliXBusBlock (V + W) = pauliXBusBlock V + pauliXBusBlock W := by
  ext i j
  simp only [pauliXBusBlock, Matrix.of_apply, Matrix.add_apply]
  abel

omit [Nonempty B] in
private theorem weightedBusEffect_B_probe
    (ω : CMatrix Path Path) (E : QMat) (hE : sliceA_r3 ω E = pauliX) (V : Gate) :
    weightedBusEffect ω
      ((((1 : QMat) ⊗ₖ E) ⊗ₖ (1 : CMatrix M M)) * localLiftA V) =
        pauliXBusBlock V := by
  let A : WholeGate := (((1 : QMat) ⊗ₖ E) ⊗ₖ (1 : CMatrix M M)) * localLiftA V
  have hAt (a b a' b' : Qubit) (i j : M) :
      A ((a,b),i) ((a',b'),j) = E b b' * V (a,i) (a',j) := by
    dsimp only [A]
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
      HeadlineShadowGQFTExclusion.localLiftA_apply]
  ext i j
  change (∑ p : Path, ∑ q : Path, ω p q * A (q,i) (p,j)) = _
  simp only [Fintype.sum_prod_type]
  simp_rw [hAt]
  have hSum (a a' : Qubit) :
      (∑ b' : Qubit, ∑ b : Qubit, ω (a', b') (a, b) * (E b b' * V (a,i) (a',j))) =
        sliceA_r3 ω E a' a * V (a,i) (a',j) := by
    simp only [sliceA_r3, ← mul_assoc, Finset.sum_mul]
  change (∑ a' : Qubit, ∑ b' : Qubit, ∑ a : Qubit, ∑ b : Qubit,
    ω (a', b') (a,b) * (E b b' * V (a,i) (a',j))) = _
  calc
    _ = ∑ a' : Qubit, ∑ a : Qubit, ∑ b' : Qubit, ∑ b : Qubit,
        ω (a', b') (a,b) * (E b b' * V (a,i) (a',j)) := by
      exact Finset.sum_congr rfl (fun a' _ => Finset.sum_comm)
    _ = _ := by
      simp_rw [hSum, hE]
      simp [Fin.sum_univ_two, pauliX, pauliXBusBlock, add_comm]

/-- An admitted mixed word whose restricted effect factors through a B probe
with A slice (X_A) puts the sum of the two off-diagonal A blocks in the
restricted shadow space. -/
theorem r3_g16_mixed_pauliX_probe_shadow
    (ctx : QuantumContext B) (H : CMatrix M M)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X : CMatrix M M, InQuantumShadowKernel (B := B) ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X : CMatrix M M) = 0)
    (W : WholeGate) (hW : W ∈ ctx.G) (O : CMatrix Path Path)
    (S : Finset M) (K : CMatrix M M) (k : ℂ) (hk : k ≠ 0)
    (hK : K = k • (mediatorSupportProj S * H * mediatorSupportProj S))
    (E : QMat) (hE : sliceA_r3 ctx.ω.matrix E = pauliX) (V : Gate)
    (hFactor : (Wproj S) * (Wᴴ * (O ⊗ₖ (1 : CMatrix M M)) * W) * (Wproj S) =
      (((1 : QMat) ⊗ₖ E) ⊗ₖ (1 : CMatrix M M)) * localLiftA V) :
    InStrictB2L K (Matrix.of fun i j => V (0,i) (1,j) + V (1,i) (0,j)) := by
  change InStrictB2L K (pauliXBusBlock V)
  obtain ⟨d, t, h⟩ := r3_gate_obs_in_L_complex ctx H hDiag hNe hKern W hW O
  change weightedBusEffect ctx.ω.matrix (Wᴴ * (O ⊗ₖ (1 : CMatrix M M)) * W) =
    Matrix.diagonal d + t • H at h
  refine ⟨fun i => if i ∈ S then d i else 0, t / k, ?_⟩
  have he := congrArg (weightedBusEffect ctx.ω.matrix) hFactor
  change weightedBusEffect ctx.ω.matrix
      (((1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj S) *
        (Wᴴ * (O ⊗ₖ (1 : CMatrix M M)) * W) *
        ((1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj S)) =
    weightedBusEffect ctx.ω.matrix
      ((((1 : QMat) ⊗ₖ E) ⊗ₖ (1 : CMatrix M M)) * localLiftA V) at he
  rw [weightedBusEffect_B_probe _ E hE V, weightedBusEffect_mul_right,
    weightedBusEffect_mul_left, h, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul] at he
  rw [← he, hK, smul_smul, div_mul_cancel₀ _ hk]
  congr 1
  ext i j
  by_cases h' : i = j
  · subst j
    by_cases hi : i ∈ S <;> simp [mediatorSupportProj, Matrix.mul_diagonal, hi]
  · simp [mediatorSupportProj, Matrix.mul_diagonal, Matrix.diagonal_apply_ne _ h']

omit [Nonempty B] in
/-- Monomial B transport factors the mixed pullback through a single B
observable when that observable's B pullbacks are scalar multiples
of one matrix on the image labels. The permutation can move the image. -/
theorem r3_g16_monomial_mixed_probe_factor
    (q b : Gate) (hq : (localLiftA q)ᴴ * localLiftA q = 1)
    (S T : Finset M) (hMove : q * (Qproj S) * qᴴ = Qproj T)
    (π : M ≃ M) (U : M → QMat)
    (hCols : ∀ b' j b₀ i, b (b', j) (b₀, i) = if j = π i then U i b' b₀ else 0)
    (A O E : QMat) (d : M → ℂ) (hd : ∀ i ∉ T, d i = 0)
    (hSign : ∀ i ∈ T, (U i)ᴴ * O * U i = d i • E) :
    let W := localLiftB b * localLiftA q
    (Wproj S) * (Wᴴ * ((A ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)) * W) * (Wproj S) =
      (((1 : QMat) ⊗ₖ E) ⊗ₖ (1 : CMatrix M M)) *
        localLiftA (qᴴ * (A ⊗ₖ Matrix.diagonal d) * q) := by
  let L := localLiftB b
  let G := localLiftA q
  let A' := localLiftA (A ⊗ₖ (1 : CMatrix M M))
  let B' (V : QMat) : WholeGate := ((1 : QMat) ⊗ₖ V) ⊗ₖ (1 : CMatrix M M)
  let D := Matrix.diagonal d
  let P : WholeGate := Wproj T
  let Q : WholeGate := Wproj S
  have hObs : ((A ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)) = A' * B' O := by
    simp only [A', B', localLiftA_kronecker, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hQP : G * Q = P * G := by
    have hm : G * Q * Gᴴ = P := whole_siteA_transport q _ _ hMove
    rw [← hm, Matrix.mul_assoc (G * Q), hq, Matrix.mul_one]
  have hSelf : Qᴴ = Q := by
    change (((1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj S) : WholeGate)ᴴ =
      (1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj S
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (coordinate_projection_selfadjoint S).eq]
  have hSelf' : Pᴴ = P := by
    change (((1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj T) : WholeGate)ᴴ =
      (1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj T
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (coordinate_projection_selfadjoint T).eq]
  have hQP' : Q * Gᴴ = Gᴴ * P := by
    have he := congrArg Matrix.conjTranspose hQP
    simpa only [Matrix.conjTranspose_mul, hSelf, hSelf'] using he
  have hCommA : Lᴴ * A' = A' * Lᴴ := by
    simpa only [L, A', HeadlineShadowGQFTExclusion.localLiftB_conjTranspose, localLiftA_kronecker]
      using (localLiftB_comm_siteA bᴴ A).symm
  have hAP : P * A' = A' * P := by
    change ((1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj T) *
      localLiftA (A ⊗ₖ (1 : CMatrix M M)) = _
    change _ = localLiftA (A ⊗ₖ (1 : CMatrix M M)) *
      ((1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj T)
    simp only [localLiftA_kronecker, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hPinch : P * (Lᴴ * B' O * L) * P = B' E * localLiftA ((1 : QMat) ⊗ₖ D) := by
    have hDiag : P = Matrix.diagonal (fun p : Whole M => if p.2 ∈ T then (1 : ℂ) else 0) :=
      wholeSupportProj_diag T
    rw [hDiag]
    simp only [B', localLiftA_kronecker, Matrix.one_kronecker_one,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    ext ⟨⟨a, u⟩, i⟩ ⟨⟨a', v⟩, j⟩
    have hAt := monomial_liftB_effect_at_pair b π U (B' O) O (if i = j then 1 else 0) i j
      (fun _ _ _ => hCols ..) (fun _ _ _ => hCols ..) (by
        intro a₀ u₀ a₁ u₁
        simp [B', Matrix.kroneckerMap_apply, Matrix.one_apply, π.apply_eq_iff_eq])
      a u a' v
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, show L = localLiftB b from rfl, hAt]
    by_cases hij : i = j
    · subst j
      by_cases hi : i ∈ T
      · simp [hi, hSign i hi, D, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      · simp [hi, hd _ hi, D, Matrix.kroneckerMap_apply]
    · simp [hij, D, Matrix.kroneckerMap_apply]
  have hComm (V : QMat) : A' * B' V = B' V * A' := by
    simp [A', B', localLiftA_kronecker, ← Matrix.mul_kronecker_mul]
  have hCommG : Gᴴ * B' E = B' E * Gᴴ := by
    change (localLiftA q)ᴴ * (((1 : QMat) ⊗ₖ E) ⊗ₖ (1 : CMatrix M M)) = _
    change _ = (((1 : QMat) ⊗ₖ E) ⊗ₖ (1 : CMatrix M M)) * (localLiftA q)ᴴ
    rw [HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact localLiftA_comm_siteB qᴴ E
  change Q * ((L * G)ᴴ * (((A ⊗ₖ O) ⊗ₖ (1 : CMatrix M M))) * (L * G)) * Q = _
  calc
    _ = (Q * Gᴴ) * (Lᴴ * (((A ⊗ₖ O) ⊗ₖ (1 : CMatrix M M))) * L) * (G * Q) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = Gᴴ * (P * (A' * (Lᴴ * B' O * L)) * P) * G := by
      have hp : Lᴴ * (((A ⊗ₖ O) ⊗ₖ (1 : CMatrix M M))) * L =
          A' * (Lᴴ * B' O * L) := by
        rw [hObs, ← Matrix.mul_assoc Lᴴ A', hCommA]
        simp only [Matrix.mul_assoc]
      rw [hQP', hQP, hp]
      simp only [Matrix.mul_assoc]
    _ = Gᴴ * (A' * (P * (Lᴴ * B' O * L) * P)) * G := by
      rw [← Matrix.mul_assoc P A', hAP]
      simp only [Matrix.mul_assoc]
    _ = B' E * (Gᴴ * A' * localLiftA ((1 : QMat) ⊗ₖ D) * G) := by
      rw [hPinch, ← Matrix.mul_assoc A', hComm E]
      simp only [← Matrix.mul_assoc]
      rw [hCommG]
    _ = _ := by
      have hA' : A' * localLiftA ((1 : QMat) ⊗ₖ D) = localLiftA (A ⊗ₖ D) := by
        dsimp only [A']
        rw [HeadlineShadowGQFTExclusion.localLiftA_mul, ← Matrix.mul_kronecker_mul,
          Matrix.mul_one, Matrix.one_mul]
      rw [Matrix.mul_assoc Gᴴ A', hA']
      simp only [G, B', D, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
        HeadlineShadowGQFTExclusion.localLiftA_mul]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem signed_conjugate_reverses_on_edge (U V D O : QMat) (z : ℂ)
    (hV : Vᴴ * V = 1) (hU : Uᴴ * U = 1)
    (hD : D.IsHermitian) (hDSq : D * D = 1) (hAnti : D * O + O * D = 0)
    (he : z • V = D * U) : Vᴴ * O * V = -(Uᴴ * O * U) := by
  have hStar (A : QMat) : (z • A)ᴴ = star z • Aᴴ := Matrix.conjTranspose_smul _ _
  have hDOD : D * O * D = -O := by
    have ha : D * O = -(O * D) := eq_neg_of_add_eq_zero_left hAnti
    rw [ha, Matrix.neg_mul, Matrix.mul_assoc, hDSq, Matrix.mul_one]
  have hU' : (star z * z) • (1 : QMat) = 1 := by
    calc
      _ = (z • V)ᴴ * (z • V) := by
        rw [hStar, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hV]
      _ = (D * U)ᴴ * (D * U) := by rw [he]
      _ = _ := by
        rw [Matrix.conjTranspose_mul, hD.eq]
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc D D, hDSq, Matrix.one_mul, hU]
  have hz : star z * z = 1 := by
    simpa using congrFun (congrFun hU' 0) 0
  calc
    _ = (z • V)ᴴ * O * (z • V) := by
      rw [hStar, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hz, one_smul]
    _ = (D * U)ᴴ * O * (D * U) := by rw [he]
    _ = _ := by
      rw [Matrix.conjTranspose_mul, hD.eq]
      calc
        _ = Uᴴ * (D * O * D) * U := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hDOD, Matrix.mul_neg, Matrix.neg_mul]

omit [Nonempty B] in
/-- An observable anticommuting with the signed B involution alternates in
sign along every edge, so its pullbacks on a component have one common
qubit matrix. The sign is defined on the entire component and is zero
off it. -/
theorem r3_g16_anti_axis_probe_on_component
    (H : CMatrix M M) (hH : H.IsHermitian) (U : M → QMat) (hU : ∀ i, (U i)ᴴ * U i = 1)
    (D O : QMat) (hD : D.IsHermitian) (hDSq : D * D = 1)
    (hAnti : D * O + O * D = 0)
    (hEdge : ∀ i j, H i j ≠ 0 → ∃ z : ℂ, z • U j = D * U i)
    (x : M) :
    ∃ d : M → ℂ,
      (∀ i ∉ compSet H hH (compOf H hH x), d i = 0) ∧
      (∀ i ∈ compSet H hH (compOf H hH x),
        (d i = 1 ∨ d i = -1) ∧ (U i)ᴴ * O * U i = d i • ((U x)ᴴ * O * U x)) := by
  have hStep (i j : M) (he : H i j ≠ 0) :
      (U j)ᴴ * O * U j = -((U i)ᴴ * O * U i) := by
    obtain ⟨z, hz⟩ := hEdge i j he
    exact signed_conjugate_reverses_on_edge (U i) (U j) D O z (hU j) (hU i) hD hDSq hAnti hz
  have hPath (i : M) (hi : compOf H hH x = compOf H hH i) :
      ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ (U i)ᴴ * O * U i = s • ((U x)ᴴ * O * U x) := by
    have hr := (compOf_eq_iff H hH x i).mp hi
    induction hr with
    | refl => exact ⟨1, Or.inl rfl, (one_smul ℂ _).symm⟩
    | @tail j k hp he ih =>
      obtain ⟨s, hs, h⟩ := ih ((compOf_eq_iff H hH x j).mpr hp)
      refine ⟨-s, ?_, ?_⟩
      · rcases hs with rfl | rfl <;> simp
      · rw [hStep j k he.2, h, neg_smul]
  let S := compSet H hH (compOf H hH x)
  have hSign (i : M) (hi : i ∈ S) := hPath i (Finset.mem_filter.mp hi).2.symm
  let d (i : M) : ℂ := if hi : i ∈ S then (hSign i hi).choose else 0
  refine ⟨d, fun i hi => dif_neg hi, ?_⟩
  intro i hi
  rw [show d i = (hSign i hi).choose from dif_pos hi]
  exact (hSign i hi).choose_spec

omit [Nonempty B] in
private theorem projector_mul_supported (S : Finset M) (A : CMatrix M M)
    (hSupp : ∀ i j, i ∉ S ∨ j ∉ S → A i j = 0) :
    mediatorSupportProj S * A = A ∧ A * mediatorSupportProj S = A := by
  constructor
  · ext i j
    by_cases hi : i ∈ S <;> simp [mediatorSupportProj, Matrix.diagonal_mul, hi, hSupp]
  · ext i j
    by_cases hj : j ∈ S <;> simp [mediatorSupportProj, Matrix.mul_diagonal, hj, hSupp]

omit [Nonempty B] in
/-- The two shadow tests on (A) and (KA) reduce (A) to the span of the
support projector and its graph sign. Each vertex needs an incoming edge. -/
theorem r3_g16_two_shadow_tests_of_saturated_support
    (S : Finset M) (K A : CMatrix M M)
    (hKSq : K * K = mediatorSupportProj S) (hKDiag : ∀ i, K i i = 0)
    (hAS : ∀ i j, i ∉ S ∨ j ∉ S → A i j = 0)
    (hIncoming : ∀ j ∈ S, ∃ i : M, K i j ≠ 0)
    (hA : InStrictB2L K A) (hKA : InStrictB2L K (K * A)) :
    ∃ α β : ℂ, A = α • mediatorSupportProj S + β • K := by
  obtain ⟨d, b, hd⟩ := hA
  obtain ⟨e, c, he⟩ := hKA
  have hForm : K * Matrix.diagonal d + b • mediatorSupportProj S = Matrix.diagonal e + c • K := by
    simpa only [hd, Matrix.mul_add, Matrix.mul_smul, hKSq] using he
  have hD (j : M) : d j = if j ∈ S then c else 0 := by
    by_cases hj : j ∈ S
    · obtain ⟨i, hki⟩ := hIncoming j hj
      have hij : i ≠ j := fun h => hki (h ▸ hKDiag i)
      have hh := congrFun (congrFun hForm i) j
      change (K * Matrix.diagonal d + b • mediatorSupportProj S) i j =
        (Matrix.diagonal e + c • K) i j at hh
      simp only [Matrix.add_apply, Matrix.mul_diagonal, mediatorSupportProj,
        Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_ne _ hij, mul_zero, zero_add, add_zero] at hh
      rw [if_pos hj]
      exact mul_left_cancel₀ hki (hh.trans (mul_comm _ _))
    · have hh := congrFun (congrFun hd j) j
      change A j j = (Matrix.diagonal d + b • K) j j at hh
      simpa [hAS j j (.inl hj), hKDiag j, hj] using hh.symm
  refine ⟨c, b, ?_⟩
  rw [hd]
  congr 1
  ext i j
  by_cases h : i = j
  · subst j
    by_cases hi : i ∈ S <;> simp [mediatorSupportProj, hD, hi]
  · simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ h]

omit [Nonempty B] in
private theorem anti_sign_of_two_shadow_tests_is_zero
    (S : Finset M) (hS : S.Nonempty) (K A : CMatrix M M)
    (hKSq : K * K = mediatorSupportProj S) (hKDiag : ∀ i, K i i = 0)
    (hKS : ∀ i j, i ∉ S ∨ j ∉ S → K i j = 0)
    (hAS : ∀ i j, i ∉ S ∨ j ∉ S → A i j = 0)
    (hIncoming : ∀ j ∈ S, ∃ i : M, K i j ≠ 0)
    (hA : InStrictB2L K A) (hKA : InStrictB2L K (K * A))
    (hAnti : K * A + A * K = 0) : A = 0 := by
  obtain ⟨a, b, hAB⟩ := r3_g16_two_shadow_tests_of_saturated_support S K A
    hKSq hKDiag hAS hIncoming hA hKA
  obtain ⟨hPK, hKP⟩ := projector_mul_supported S K hKS
  rw [hAB, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, hPK, hKP, hKSq] at hAnti
  obtain ⟨j, hj⟩ := hS
  have hb := congrFun (congrFun hAnti j) j
  simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mediatorSupportProj, hKDiag, hj] at hb
  obtain ⟨i, hi⟩ := hIncoming j hj
  have ha := congrFun (congrFun hAnti i) j
  simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hb, hi] at ha
  simp [hAB, ha, hb]

omit [Nonempty B] in
/-- A mixed-word obstruction for a diagonal image contrast. The two
coefficients of the pulled-back contrast are its (X_A) and (Y_A) blocks.
The four shadow tests arise from the four A observables paired with a
single B probe that supplies the (X_A) slice. -/
theorem r3_g16_diagonal_image_contrast_obstruction
    (S : Finset M) (hS : S.Nonempty) (K J R V : CMatrix M M)
    (hKSq : K * K = mediatorSupportProj S) (hKDiag : ∀ i, K i i = 0)
    (hKS : ∀ i j, i ∉ S ∨ j ∉ S → K i j = 0)
    (hR : ∀ i j, i ∉ S ∨ j ∉ S → R i j = 0)
    (hV : ∀ i j, i ∉ S ∨ j ∉ S → V i j = 0)
    (hIncoming : ∀ j ∈ S, ∃ i : M, K i j ≠ 0)
    (hJ : J.IsHermitian) (hJSq : J * J = mediatorSupportProj S)
    (hKJ : K * J + J * K = 0) (hRJ : R * J + J * R = 0)
    (hKV : K * V = V * K)
    (hRL : InStrictB2L K R) (hKRL : InStrictB2L K (K * R))
    (hVL : InStrictB2L K (V * J)) (hKVL : InStrictB2L K (K * (V * J)))
    (q : Gate) (J' : CMatrix M M) (hJ'Diag : ∀ i, J' i i = 0)
    (hXK : q * (pauliX ⊗ₖ K) * qᴴ = (1 : QMat) ⊗ₖ J')
    (d : M → ℂ)
    (hReturn : q * ((pauliX ⊗ₖ R) + (pauliY ⊗ₖ V)) * qᴴ =
      (1 : QMat) ⊗ₖ Matrix.diagonal d) :
    d = 0 := by
  obtain ⟨a, b, hRForm⟩ := r3_g16_two_shadow_tests_of_saturated_support S K R
    hKSq hKDiag hR hIncoming hRL hKRL
  have hJS := hermitian_square_support J S hJ hJSq
  obtain ⟨hPJ, hJP⟩ := projector_mul_supported S J hJS
  have haEval : (a + a) • J = 0 := by
    rw [hRForm, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_smul, hPJ, hJP] at hRJ
    calc
      _ = a • J + b • (K * J + J * K) + a • J := by rw [hKJ, smul_zero, add_zero, add_smul]
      _ = 0 := by rw [smul_add]; abel_nf at hRJ ⊢; exact hRJ
  have hJne : J ≠ 0 := by
    obtain ⟨j, hj⟩ := hS
    intro h
    rw [h, Matrix.zero_mul] at hJSq
    have he := congrFun (congrFun hJSq j) j
    simp [mediatorSupportProj, hj] at he
  have haZero : a = 0 := by
    rcases smul_eq_zero.mp haEval with he | he
    · linear_combination he / 2
    · exact (hJne he).elim
  have hRJForm : R = b • K := by simp [hRForm, haZero]
  have hVJS : ∀ i j, i ∉ S ∨ j ∉ S → (V * J) i j = 0 := by
    intro i j h
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    rcases h with hi | hj
    · rw [hV i k (.inl hi), zero_mul]
    · rw [hJS k j (.inr hj), mul_zero]
  have hAnt : K * (V * J) + (V * J) * K = 0 := by
    rw [← Matrix.mul_assoc K V, hKV, Matrix.mul_assoc V K, Matrix.mul_assoc V J,
      ← Matrix.mul_add, hKJ, Matrix.mul_zero]
  have hVJ := anti_sign_of_two_shadow_tests_is_zero S hS K (V * J) hKSq hKDiag hKS hVJS
    hIncoming hVL hKVL hAnt
  have hVZero : V = 0 := by
    have he := congrArg (· * J) hVJ
    change (V * J) * J = 0 * J at he
    rwa [Matrix.mul_assoc, hJSq, (projector_mul_supported S V hV).2, Matrix.zero_mul] at he
  rw [hRJForm, hVZero, Matrix.kronecker_zero, add_zero, Matrix.kronecker_smul,
    Matrix.mul_smul, Matrix.smul_mul, hXK] at hReturn
  funext i
  have he := congrFun (congrFun hReturn (0, i)) (0, i)
  simp [Matrix.kroneckerMap_apply, hJ'Diag] at he
  exact he.symm

omit [Fintype B] [Nonempty B] in
private theorem shadow_cancel_smul (K C : CMatrix M M) (z : ℂ) (hz : z ≠ 0)
    (h : InStrictB2L K (z • C)) : InStrictB2L K C := by
  obtain ⟨d, t, he⟩ := h
  refine ⟨fun i => z⁻¹ * d i, z⁻¹ * t, ?_⟩
  calc
    C = z⁻¹ • (z • C) := by rw [smul_smul, inv_mul_cancel₀ hz, one_smul]
    _ = _ := by
      rw [he, smul_add, smul_smul]
      congr 1
      ext i j
      by_cases h' : i = j <;> simp [h', Matrix.smul_apply, smul_eq_mul]

/-- For a mixed-word B probe with A slice (X_A), the four A probes
(1,Z_A,X_A,Z_AX_A) force the diagonal image contrast to vanish.
The factorization premise is the pullback through the mixed word on the
specified source, and the two adjoining sign pullbacks are explicit. -/
theorem r3_g16_mixed_word_excludes_diagonal_image_contrast
    (ctx : QuantumContext B) (H : CMatrix M M)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X : CMatrix M M, InQuantumShadowKernel (B := B) ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X : CMatrix M M) = 0)
    (W : WholeGate) (hW : W ∈ ctx.G)
    (S T : Finset M) (hS : S.Nonempty) (K J R V : CMatrix M M) (k : ℂ) (hk : k ≠ 0)
    (hK : K = k • (mediatorSupportProj S * H * mediatorSupportProj S))
    (hKSq : K * K = mediatorSupportProj S) (hKDiag : ∀ i, K i i = 0)
    (hKS : ∀ i j, i ∉ S ∨ j ∉ S → K i j = 0)
    (hR : ∀ i j, i ∉ S ∨ j ∉ S → R i j = 0)
    (hV : ∀ i j, i ∉ S ∨ j ∉ S → V i j = 0)
    (hIncoming : ∀ j ∈ S, ∃ i : M, K i j ≠ 0)
    (hJ : J.IsHermitian) (hJSq : J * J = mediatorSupportProj S)
    (hKJ : K * J + J * K = 0) (hRJ : R * J + J * R = 0)
    (hKV : K * V = V * K)
    (q : Gate) (hqr : q * qᴴ = 1)
    (hZ : qᴴ * (pauliZ ⊗ₖ mediatorSupportProj T) * q = (1 : QMat) ⊗ₖ K)
    (hX : qᴴ * (pauliX ⊗ₖ mediatorSupportProj T) * q = pauliZ ⊗ₖ J)
    (J' : CMatrix M M) (hJ'Diag : ∀ i, J' i i = 0)
    (hXK : q * (pauliX ⊗ₖ K) * qᴴ = (1 : QMat) ⊗ₖ J')
    (d : M → ℂ) (hd : ∀ i ∉ T, d i = 0)
    (hPull : qᴴ * ((1 : QMat) ⊗ₖ Matrix.diagonal d) * q =
      (pauliX ⊗ₖ R) + (pauliY ⊗ₖ V))
    (E O : QMat) (hE : sliceA_r3 ctx.ω.matrix E = pauliX)
    (hFactor : ∀ A : QMat,
      (Wproj S) * (Wᴴ * ((A ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)) * W) * (Wproj S) =
        (((1 : QMat) ⊗ₖ E) ⊗ₖ (1 : CMatrix M M)) *
          localLiftA (qᴴ * (A ⊗ₖ Matrix.diagonal d) * q)) :
    d = 0 := by
  let P := mediatorSupportProj T
  let D := Matrix.diagonal d
  let N : Gate := pauliX ⊗ₖ R + pauliY ⊗ₖ V
  let K' : Gate := (1 : QMat) ⊗ₖ K
  let J₀ : Gate := pauliZ ⊗ₖ J
  let F (A : QMat) : Gate := qᴴ * (A ⊗ₖ D) * q
  have hPD : P * D = D := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : i ∈ T <;> simp [P, D, mediatorSupportProj, hi, hd]
    · simp [P, D, mediatorSupportProj, Matrix.diagonal_apply_ne _ hij]
  have hDP : D * P = D := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : i ∈ T <;> simp [P, D, mediatorSupportProj, hi, hd]
    · simp [P, D, mediatorSupportProj, Matrix.diagonal_apply_ne _ hij]
  have hMom (A : QMat) : InStrictB2L K (pauliXBusBlock (F A)) :=
    r3_g16_mixed_pauliX_probe_shadow ctx H hDiag hNe hKern W hW (A ⊗ₖ O) S K k hk hK
      E hE (F A) (hFactor A)
  have hF1 : F 1 = N := hPull
  have hConj (L₁ L₂ : Gate) : (qᴴ * L₁ * q) * (qᴴ * L₂ * q) = qᴴ * (L₁ * L₂) * q := by
    have hU : qᴴᴴ * qᴴ = 1 := by simpa only [Matrix.conjTranspose_conjTranspose] using hqr
    simpa only [Matrix.conjTranspose_conjTranspose] using site_conj_mul qᴴ L₁ L₂ hU
  have hFZ : ∀ A : QMat, F (pauliZ * A) = K' * F A := by
    intro A
    change qᴴ * ((pauliZ * A) ⊗ₖ D) * q = K' * (qᴴ * (A ⊗ₖ D) * q)
    change qᴴ * (pauliZ ⊗ₖ P) * q = K' at hZ
    rw [← hZ, hConj, ← Matrix.mul_kronecker_mul, hPD]
  have hFX : F pauliX = N * J₀ := by
    change qᴴ * (pauliX ⊗ₖ D) * q = N * J₀
    change qᴴ * ((1 : QMat) ⊗ₖ D) * q = N at hPull
    change qᴴ * (pauliX ⊗ₖ P) * q = J₀ at hX
    rw [← hPull, ← hX, hConj, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hDP]
  have hBlock (A B : QMat) (L₁ L₂ : CMatrix M M) :
      pauliXBusBlock (A ⊗ₖ L₁ + B ⊗ₖ L₂) =
        (A 0 1 + A 1 0) • L₁ + (B 0 1 + B 1 0) • L₂ := by
    rw [pauliXBusBlock_add, pauliXBusBlock_tensor, pauliXBusBlock_tensor]
  have h₁ : pauliXBusBlock N = (2 : ℂ) • R := by
    dsimp only [N]
    norm_num [hBlock, pauliX, pauliY]
  have h₂ : pauliXBusBlock (K' * N) = (2 : ℂ) • (K * R) := by
    dsimp only [K', N]
    rw [Matrix.mul_add, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.one_mul]
    norm_num [hBlock, pauliX, pauliY]
  have hXZ : ((pauliX * pauliZ) 0 1 + (pauliX * pauliZ) 1 0 : ℂ) = 0 := by
    norm_num [pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  have hYZ : ((pauliY * pauliZ) 0 1 + (pauliY * pauliZ) 1 0 : ℂ) = 2 * Complex.I := by
    norm_num [pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two, two_mul]
  have h₃ : pauliXBusBlock (N * J₀) = (2 * Complex.I) • (V * J) := by
    dsimp only [N, J₀]
    rw [Matrix.add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      hBlock, hXZ, hYZ, zero_smul, zero_add]
  have h₄ : pauliXBusBlock (K' * (N * J₀)) = (2 * Complex.I) • (K * (V * J)) := by
    dsimp only [N, J₀, K']
    rw [Matrix.add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_add, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.one_mul, hBlock, hXZ, hYZ, zero_smul, zero_add]
  have hRL := hMom 1
  rw [hF1, h₁] at hRL
  have hKRL := hMom (pauliZ * 1)
  rw [hFZ, hF1, h₂] at hKRL
  have hVL := hMom pauliX
  rw [hFX, h₃] at hVL
  have hKVL := hMom (pauliZ * pauliX)
  rw [hFZ, hFX, h₄] at hKVL
  have hne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hBack : q * N * qᴴ = (1 : QMat) ⊗ₖ D := by
    calc
      _ = q * (qᴴ * ((1 : QMat) ⊗ₖ D) * q) * qᴴ := by rw [← hF1]
      _ = (q * qᴴ) * ((1 : QMat) ⊗ₖ D) * (q * qᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hqr, Matrix.one_mul, Matrix.mul_one]
  exact r3_g16_diagonal_image_contrast_obstruction S hS K J R V hKSq hKDiag hKS hR hV
    hIncoming hJ hJSq hKJ hRJ hKV (shadow_cancel_smul K _ 2 two_ne_zero hRL)
    (shadow_cancel_smul K _ 2 two_ne_zero hKRL) (shadow_cancel_smul K _ _ hne hVL)
    (shadow_cancel_smul K _ _ hne hKVL) q J' hJ'Diag hXK d hBack

private theorem trace_sliceA_r3_eq (ω : CMatrix Path Path) (E : QMat) :
    (sliceA_r3 ω E).trace = (reducedA_r3 (swapPathMatrix ω) * E).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, reducedA_r3,
    sliceA_r3, swapPathMatrix, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    Fin.sum_univ_two]
  ring

/-- In the tilted preparation, every nonscalar signed involution commuting
with the B marginal admits a B probe anticommuting with that involution
and with exact A slice (X_A). -/
theorem r3_tiltedB_antiaxis_pauliX_probe
    (ω : Density Path)
    (hSliceA : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ω.matrix ↔ Y 0 0 = Y 1 1)
    (lam : ℝ) (hlam : lam ≠ -1)
    (hSliceB : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 (swapPathMatrix ω.matrix) ↔
      Y 0 0 + (lam : ℂ) * Y 1 1 = 0)
    (D : QMat) (hDSq : D * D = 1) (hDne : D ≠ 1 ∧ D ≠ -1)
    (hComm : D * reducedA_r3 (swapPathMatrix ω.matrix) =
      reducedA_r3 (swapPathMatrix ω.matrix) * D) :
    ∃ E : QMat, D * E + E * D = 0 ∧ sliceA_r3 ω.matrix E = pauliX := by
  let σ := reducedA_r3 (swapPathMatrix ω.matrix)
  let N : QMat := Matrix.diagonal ![(1 : ℂ), (lam : ℂ)]
  have hNtr : N.trace ≠ 0 := by
    have hz : (1 : ℝ) + lam ≠ 0 := by intro h; apply hlam; linarith
    have he : N.trace = (((1 + lam : ℝ)) : ℂ) := by
      simp [N, Matrix.trace, Fin.sum_univ_two]
    rw [he]
    exact Complex.ofReal_ne_zero.mpr hz
  have hNker : sliceA_r3 ω.matrix N = 0 := by
    ext i j
    let S : QMat := sliceA_r3 (swapPathMatrix ω.matrix) (Matrix.single j i 1)
    have hEntry (a : Qubit) :
        sliceA_r3 (swapPathMatrix ω.matrix) (Matrix.single j i 1) a a =
          ω.matrix (i, a) (j, a) := by
      unfold sliceA_r3
      simp only [swapPathMatrix, Matrix.submatrix_apply, Equiv.prodComm_apply,
        Prod.swap_prod_mk, Matrix.single_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single i]
      · simp
      · intro r _ hr
        exact Finset.sum_eq_zero fun s _ => by simp [Ne.symm hr]
      · simp
    have h' := (hSliceB S).mp ⟨Matrix.single j i 1, rfl⟩
    dsimp only [S] at h'
    rw [hEntry, hEntry] at h'
    simpa [sliceA_r3, N, Fin.sum_univ_two, mul_comm] using h'
  have hX : pauliX ∈ sliceSubspaceA_r3 ω.matrix := (hSliceA pauliX).mpr (by simp [pauliX])
  obtain ⟨E₀, hE₀⟩ := hX
  change sliceA_r3 ω.matrix E₀ = pauliX at hE₀
  let t : ℂ := E₀.trace / N.trace
  let E := E₀ - t • N
  have hE : sliceA_r3 ω.matrix E = pauliX := by
    change sliceALinear_r3 ω.matrix (E₀ - t • N) = _
    rw [map_sub, map_smul]
    change sliceA_r3 ω.matrix E₀ - t • sliceA_r3 ω.matrix N = _
    rw [hE₀, hNker, smul_zero, sub_zero]
  have hTrE : E.trace = 0 := by
    rw [show E = E₀ - t • N from rfl, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hNtr).symm
  have hTrσE : (σ * E).trace = 0 := by
    have h := trace_sliceA_r3_eq ω.matrix E
    rw [hE] at h
    simpa [σ, Matrix.trace, Fin.sum_univ_two, pauliX] using h.symm
  have hσMem : σ ∈ sliceSubspaceA_r3 (swapPathMatrix ω.matrix) :=
    ⟨1, (reducedA_r3_eq_sliceA_one _).symm⟩
  have hσGap : σ 0 0 ≠ σ 1 1 := by
    intro he
    have h := (hSliceB σ).mp hσMem
    rw [he, ← one_add_mul] at h
    have hlam' : (1 : ℂ) + (lam : ℂ) ≠ 0 := by
      exact_mod_cast (show (1 : ℝ) + lam ≠ 0 by intro hz; apply hlam; linarith)
    have h0 := (mul_eq_zero.mp h).resolve_left hlam'
    have ht : σ.trace = 1 := by
      simpa [σ, QuantumContext.swap] using
        (reducedA_r3_trace_one (ω.reindex (Equiv.prodComm Qubit Qubit)))
    simp [Matrix.trace, Fin.sum_univ_two, he, h0] at ht
  have hc01 : (D 0 0 - D 1 1) * σ 0 1 = (σ 0 0 - σ 1 1) * D 0 1 := by
    have h := congrFun (congrFun hComm 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h
    linear_combination h
  have hc10 : (D 0 0 - D 1 1) * σ 1 0 = (σ 0 0 - σ 1 1) * D 1 0 := by
    have h := congrFun (congrFun hComm 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h
    linear_combination -h
  have hDGap : D 0 0 ≠ D 1 1 := by
    intro he
    rw [he, sub_self, zero_mul] at hc01 hc10
    have h01 := (mul_eq_zero.mp hc01.symm).resolve_left (sub_ne_zero.mpr hσGap)
    have h10 := (mul_eq_zero.mp hc10.symm).resolve_left (sub_ne_zero.mpr hσGap)
    have h := congrFun (congrFun hDSq 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10] at h
    rcases sq_eq_one_iff.mp (by simpa [pow_two] using h) with h1 | h1
    · apply hDne.1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [← he, h01, h10, h1]
    · apply hDne.2
      ext i j
      fin_cases i <;> fin_cases j <;> simp [← he, h01, h10, h1]
  let β := (σ 0 0 - σ 1 1) / (D 0 0 - D 1 1)
  let α := σ 0 0 - β * D 0 0
  have hβ : β ≠ 0 := div_ne_zero (sub_ne_zero.mpr hσGap) (sub_ne_zero.mpr hDGap)
  have hm : β * (D 0 0 - D 1 1) = σ 0 0 - σ 1 1 :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hDGap)
  have h01 : σ 0 1 = β * D 0 1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hDGap)
    rw [hc01, ← mul_assoc, mul_comm (D 0 0 - D 1 1) β, hm]
  have h10 : σ 1 0 = β * D 1 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hDGap)
    rw [hc10, ← mul_assoc, mul_comm (D 0 0 - D 1 1) β, hm]
  have hσ : σ = α • (1 : QMat) + β • D := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    · simp [α]
    · simpa using h01
    · simpa using h10
    · change σ 1 1 = α * 1 + β * D 1 1
      simp only [mul_one, α]
      linear_combination hm
  have hTrDE : (D * E).trace = 0 := by
    rw [hσ, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hTrE, smul_zero, zero_add,
      smul_eq_mul] at hTrσE
    exact (mul_eq_zero.mp hTrσE).resolve_left hβ
  have hDtr : D 0 0 + D 1 1 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hDGap)
    have h₀ := congrFun (congrFun hDSq 0) 0
    have h₁ := congrFun (congrFun hDSq 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h₀ h₁
    linear_combination h₀ - h₁
  refine ⟨E, ?_, hE⟩
  have hEd : E 1 1 = -E 0 0 := by
    exact eq_neg_of_add_eq_zero_right (by simpa [Matrix.trace, Fin.sum_univ_two] using hTrE)
  have hDd : D 1 1 = -D 0 0 := eq_neg_of_add_eq_zero_right hDtr
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, hEd, hDd] at hTrDE
  ext i j
  match i, j with
  | 0, 0 =>
    simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination hTrDE
  | 0, 1 =>
    simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply, Fin.sum_univ_two, hEd, hDd]
    ring
  | 1, 0 =>
    simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply, Fin.sum_univ_two, hEd, hDd]
    ring
  | 1, 1 =>
    simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply, Fin.sum_univ_two, hEd, hDd]
    linear_combination hTrDE

omit [Nonempty B] in
private theorem diagonal_contrast_source_blocks (S : Finset M) (K J : CMatrix M M)
    (N : Gate) (hSupp : ∀ a b i j, i ∉ S ∨ j ∉ S → N (a,i) (b,j) = 0)
    (hAnti : ZA * N + N * ZA = 0)
    (hCommK : ((1 : QMat) ⊗ₖ K) * N = N * ((1 : QMat) ⊗ₖ K))
    (hCommJ : (pauliZ ⊗ₖ J) * N = N * (pauliZ ⊗ₖ J)) :
    ∃ R V : CMatrix M M,
      (∀ i j, i ∉ S ∨ j ∉ S → R i j = 0) ∧
      (∀ i j, i ∉ S ∨ j ∉ S → V i j = 0) ∧
      N = pauliX ⊗ₖ R + pauliY ⊗ₖ V ∧ R * J + J * R = 0 ∧ K * V = V * K := by
  let R : CMatrix M M := Matrix.of fun i j => (N (0,i) (1,j) + N (1,i) (0,j)) / 2
  let V : CMatrix M M :=
    Matrix.of fun i j => Complex.I * (N (0,i) (1,j) - N (1,i) (0,j)) / 2
  have hDiag (a : Qubit) (i j : M) : N (a,i) (a,j) = 0 := by
    have he := congrFun (congrFun hAnti (a,i)) (a,j)
    change ((ZA * N) + N * ZA) (a,i) (a,j) = 0 at he
    rw [Matrix.add_apply, diag_pauliZ_tensor_one, Matrix.diagonal_mul, Matrix.mul_diagonal] at he
    have hz : pauliZ a a ≠ 0 := by fin_cases a <;> norm_num [pauliZ]
    have hp : (2 : ℂ) * (pauliZ a a * N (a,i) (a,j)) = 0 := by linear_combination he
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left two_ne_zero)).resolve_left hz
  have hN : N = pauliX ⊗ₖ R + pauliY ⊗ₖ V := by
    ext ⟨a,i⟩ ⟨b,j⟩
    match a,b with
    | 0,0 => simp [pauliX, pauliY, Matrix.kroneckerMap_apply, hDiag]
    | 1,1 => simp [pauliX, pauliY, Matrix.kroneckerMap_apply, hDiag]
    | 0,1 =>
      simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, pauliX, pauliY, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, R, V]
      linear_combination (N (0,i) (1,j) - N (1,i) (0,j)) / 2 * Complex.I_sq
    | 1,0 =>
      simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, pauliX, pauliY, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, R, V]
      linear_combination -(N (0,i) (1,j) - N (1,i) (0,j)) / 2 * Complex.I_sq
  refine ⟨R, V, fun i j h => by simp [R, hSupp 0 1 i j h, hSupp 1 0 i j h],
    fun i j h => by simp [V, hSupp 0 1 i j h, hSupp 1 0 i j h], hN, ?_, ?_⟩
  · rw [hN, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul] at hCommJ
    ext i j
    have h01 := congrFun (congrFun hCommJ (0,i)) (1,j)
    have h10 := congrFun (congrFun hCommJ (1,i)) (0,j)
    simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.mul_apply (n := Qubit),
      Fin.sum_univ_two] at h01 h10
    norm_num [pauliX, pauliY, pauliZ] at h01 h10
    simp only [Matrix.add_apply, Matrix.zero_apply]
    linear_combination (h01 - h10) / 2
  · rw [hN, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_one] at hCommK
    ext i j
    have h01 := congrFun (congrFun hCommK (0,i)) (1,j)
    have h10 := congrFun (congrFun hCommK (1,i)) (0,j)
    norm_num [Matrix.add_apply, Matrix.kroneckerMap_apply, pauliX, pauliY] at h01 h10
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination (h10 - h01) / 2

omit [Nonempty B] in
private theorem source_blocks_of_diagonal_image (q : Gate)
    (hql : qᴴ * q = 1) (hqr : q * qᴴ = 1)
    (S T : Finset M) (hMove : q * (Qproj S) * qᴴ = Qproj T)
    (K J L : CMatrix M M)
    (hZ : qᴴ * (pauliZ ⊗ₖ mediatorSupportProj T) * q = (1 : QMat) ⊗ₖ K)
    (hX : qᴴ * (pauliX ⊗ₖ mediatorSupportProj T) * q = pauliZ ⊗ₖ J)
    (hOut : q * (ZA * (Qproj S)) * qᴴ = (1 : QMat) ⊗ₖ L)
    (d : M → ℂ) (hd : ∀ i ∉ T, d i = 0)
    (hAnti : L * Matrix.diagonal d + Matrix.diagonal d * L = 0) :
    ∃ R V : CMatrix M M,
      (∀ i j, i ∉ S ∨ j ∉ S → R i j = 0) ∧
      (∀ i j, i ∉ S ∨ j ∉ S → V i j = 0) ∧
      qᴴ * ((1 : QMat) ⊗ₖ Matrix.diagonal d) * q = pauliX ⊗ₖ R + pauliY ⊗ₖ V ∧
      R * J + J * R = 0 ∧ K * V = V * K := by
  let F (A : Gate) : Gate := qᴴ * A * q
  let D := Matrix.diagonal d
  let D' : Gate := (1 : QMat) ⊗ₖ D
  let N := F D'
  let P := mediatorSupportProj T
  have hFD (A C : Gate) : F A * F C = F (A * C) := by
    dsimp only [F]
    simpa only [Matrix.conjTranspose_conjTranspose] using
      site_conj_mul qᴴ A C (by simpa only [Matrix.conjTranspose_conjTranspose] using hqr)
  have hBack (A : Gate) : F (q * A * qᴴ) = A := by
    dsimp only [F]
    calc
      _ = (qᴴ * q) * A * (qᴴ * q) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hql, Matrix.one_mul, Matrix.mul_one]
  have hPD : P * D = D := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : i ∈ T <;> simp [P, D, mediatorSupportProj, hi, hd]
    · simp [P, D, mediatorSupportProj, Matrix.diagonal_apply_ne _ hij]
  have hDP : D * P = D := by
    rw [← hPD]
    dsimp only [P, D]
    simp only [mediatorSupportProj, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : i ∈ T <;> simp [hi]
  have hSrc : F (Qproj T) = Qproj S := by rw [← hMove, hBack]
  have hNLeft : (Qproj S) * N = N := by
    rw [← hSrc, show N = F D' from rfl, hFD]
    congr 1
    change ((1 : QMat) ⊗ₖ P) * D' = D'
    simp only [D', ← Matrix.mul_kronecker_mul, Matrix.one_mul, hPD]
  have hNRight : N * (Qproj S) = N := by
    rw [← hSrc, show N = F D' from rfl, hFD]
    congr 1
    change D' * ((1 : QMat) ⊗ₖ P) = D'
    simp only [D', ← Matrix.mul_kronecker_mul, Matrix.one_mul, hDP]
  have hSupp (a b : Qubit) (i j : M) (h : i ∉ S ∨ j ∉ S) : N (a,i) (b,j) = 0 := by
    rcases h with hi | hj
    · have he := congrFun (congrFun hNLeft (a,i)) (b,j)
      change (((1 : QMat) ⊗ₖ mediatorSupportProj S) * N) (a,i) (b,j) = N (a,i) (b,j) at he
      simpa [kronecker_support_diagonal, Matrix.diagonal_mul, hi] using he.symm
    · have he := congrFun (congrFun hNRight (a,i)) (b,j)
      change (N * ((1 : QMat) ⊗ₖ mediatorSupportProj S)) (a,i) (b,j) = N (a,i) (b,j) at he
      simpa [kronecker_support_diagonal, Matrix.mul_diagonal, hj] using he.symm
  have hZComm : ZA * (Qproj S) = (Qproj S) * ZA := by
    change ZA * ((1 : QMat) ⊗ₖ mediatorSupportProj S) =
      ((1 : QMat) ⊗ₖ mediatorSupportProj S) * ZA
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have ha : ((1 : QMat) ⊗ₖ L) * D' + D' * ((1 : QMat) ⊗ₖ L) = 0 := by
    change L * D + D * L = 0 at hAnti
    simp only [D', ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.kronecker_add, hAnti,
      Matrix.kronecker_zero]
  have hZa : F ((1 : QMat) ⊗ₖ L) = ZA * (Qproj S) := by rw [← hOut, hBack]
  have hAnti' : ZA * N + N * ZA = 0 := by
    calc
      _ = (ZA * (Qproj S)) * N + N * (ZA * (Qproj S)) := by
        rw [Matrix.mul_assoc ZA, hNLeft, hZComm, ← Matrix.mul_assoc N, hNRight]
      _ = F (((1 : QMat) ⊗ₖ L) * D') + F (D' * ((1 : QMat) ⊗ₖ L)) := by
        rw [← hZa, show N = F D' from rfl, hFD, hFD]
      _ = _ := by simp only [F, ← Matrix.mul_add, ← Matrix.add_mul, ha, Matrix.mul_zero, Matrix.zero_mul]
  have hComm (A : QMat) :
      F (A ⊗ₖ P) * N = N * F (A ⊗ₖ P) := by
    rw [show N = F D' from rfl, hFD, hFD]
    congr 1
    simp only [D', ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hPD, hDP]
  exact diagonal_contrast_source_blocks S K J N hSupp hAnti'
    (show ((1 : QMat) ⊗ₖ K) * N = N * ((1 : QMat) ⊗ₖ K) from by rw [← hZ]; exact hComm _)
    (show (pauliZ ⊗ₖ J) * N = N * (pauliZ ⊗ₖ J) from by rw [← hX]; exact hComm _)

/-- A monomial B letter has a projectively scalar edge when a G16 A gate
carries a large component to a large component in the tilted B preparation. -/
theorem r3_g16_monomial_siteB_projective_edge_of_tiltedB
    (ctx : QuantumContext B) (H : CMatrix M M) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X : CMatrix M M, InQuantumShadowKernel (B := B) ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X : CMatrix M M) = 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (lam : ℝ) (hLam : lam ≠ -1)
    (hSliceB : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + (lam : ℂ) * Y 1 1 = 0)
    (c c' : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card) (hc' : 3 ≤ (compSet H hH c').card)
    (q b : Gate) (hq : localLiftA q ∈ ctx.G) (hb : localLiftB b ∈ ctx.G)
    (hQ : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice q hq).1)
    (hMove : q * (Qproj (compSet H hH c)) * qᴴ = Qproj (compSet H hH c'))
    (π : M ≃ M) (U : M → QMat) (hU : ∀ i, (U i)ᴴ * U i = 1)
    (hCols : ∀ p j r i, b (p,j) (r,i) = if j = π i then U i p r else 0) :
    ∃ (i j : M) (z : ℂ), i ∈ compSet H hH c' ∧ j ∈ compSet H hH c' ∧
      H i j ≠ 0 ∧ z ≠ 0 ∧ U j = z • U i := by
  let S := compSet H hH c
  let T := compSet H hH c'
  have hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix) := by
    change 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 (swapPathMatrix ctx.ω.matrix))
    rwa [finrank_sliceSubspaceA_r3_swap]
  obtain ⟨hNorm, σ', D, _, hD, hDSq, hDS, hRel⟩ :=
    r3_g16_monomial_siteB_signed_edge_transport ctx H hH hDiag hNe hKern hSlice hrB
      q b hq hb hQ π U hU hCols
  obtain ⟨x, hx, y, _, hxy, _, _, hEdge, _⟩ := exists_two_neighbors_in_large_component H hH c' hc'
  have hy : y ∈ T := by
    have he := (compOf_eq_iff H hH x y).mpr (Relation.ReflTransGen.single ⟨hxy, hEdge⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm.trans (Finset.mem_filter.mp hx).2⟩
  let r := H (π x) (π y) / H x y
  have hr0 : r ≠ 0 := by
    apply div_ne_zero _ hEdge
    exact norm_ne_zero_iff.mp (by rw [hNorm]; exact norm_ne_zero_iff.mpr hEdge)
  have hEdge' : r • U y = D * U x := (hRel _ _ hEdge).2
  by_cases hOne : D = 1
  · refine ⟨x, y, r⁻¹, hx, hy, hEdge, inv_ne_zero hr0, ?_⟩
    have he := congrArg (r⁻¹ • ·) hEdge'
    simpa only [smul_smul, inv_mul_cancel₀ hr0, one_smul, hOne, Matrix.one_mul] using he
  by_cases hNeg : D = -1
  · refine ⟨x, y, -r⁻¹, hx, hy, hEdge, neg_ne_zero.mpr (inv_ne_zero hr0), ?_⟩
    have he := congrArg (r⁻¹ • ·) hEdge'
    simpa only [smul_smul, inv_mul_cancel₀ hr0, one_smul, hNeg, Matrix.neg_mul,
      Matrix.one_mul, smul_neg, neg_smul] using he
  exfalso
  let V := U x
  let D₀ := Vᴴ * D * V
  let σ := reducedA_r3 ctx.swap.ω.matrix
  have hVl : Vᴴ * V = 1 := hU x
  have hVr : V * Vᴴ = 1 := mul_eq_one_comm.mp hVl
  have hV0 : Vᴴᴴ * Vᴴ = 1 := by simpa only [Matrix.conjTranspose_conjTranspose] using hVr
  have hSpec : V * σ * Vᴴ = σ' := (hRel x y hEdge).1
  have hDComm : D₀ * σ = σ * D₀ := by
    calc
      _ = Vᴴ * (D * σ') * V := by
        rw [← hSpec]
        simp only [D₀, Matrix.mul_assoc, hVl, Matrix.mul_one]
      _ = Vᴴ * (σ' * D) * V := by rw [hDS]
      _ = _ := by
        rw [← hSpec]
        simp only [D₀, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Vᴴ V, hVl, Matrix.one_mul]
  have hD₀sq : D₀ * D₀ = 1 := by
    simpa only [D₀, Matrix.conjTranspose_conjTranspose] using
      (qubit_conjugate_involution Vᴴ D hV0 hD hDSq).2
  have hD₀ne : D₀ ≠ 1 ∧ D₀ ≠ -1 := by
    simpa only [D₀, Matrix.conjTranspose_conjTranspose] using
      qubit_conjugate_not_scalar Vᴴ D hV0 ⟨hOne, hNeg⟩
  obtain ⟨E, hDE, hE⟩ := r3_tiltedB_antiaxis_pauliX_probe ctx.ω
    (fun Y => (hSlice Y).trans (by
      simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, ← sub_eq_add_neg, sub_eq_zero]))
    lam hLam hSliceB D₀ hD₀sq hD₀ne hDComm
  let O := V * E * Vᴴ
  have hOE : Vᴴ * O * V = E := by
    simp only [O, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hVl, Matrix.one_mul, Matrix.mul_one]
  have hDO : D * O + O * D = 0 := by
    have hL : V * D₀ = D * V := by
      change V * (Vᴴ * D * V) = _
      rw [← Matrix.mul_assoc V (Vᴴ * D), ← Matrix.mul_assoc V Vᴴ, hVr, Matrix.one_mul]
    have hR : D₀ * Vᴴ = Vᴴ * D := by
      change (Vᴴ * D * V) * Vᴴ = _
      rw [Matrix.mul_assoc (Vᴴ * D), hVr, Matrix.mul_one]
    calc
      _ = (V * D₀) * (E * Vᴴ) + V * (E * (D₀ * Vᴴ)) := by
        rw [hL, hR]
        simp only [O, Matrix.mul_assoc]
      _ = V * (D₀ * E + E * D₀) * Vᴴ := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = _ := by rw [hDE, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨d, hd, hSigns⟩ := r3_g16_anti_axis_probe_on_component H hH U hU D O hD hDSq hDO
    (fun i j h => ⟨_, (hRel i j h).2⟩) x
  have hx' : compOf H hH x = c' := (Finset.mem_filter.mp hx).2
  rw [hx'] at hd hSigns
  change ∀ i ∈ T, (d i = 1 ∨ d i = -1) ∧ (U i)ᴴ * O * U i = d i • (Vᴴ * O * V) at hSigns
  rw [hOE] at hSigns
  have hE0 : E ≠ 0 := by
    intro hz
    have he := congrFun (congrFun hE 0) 1
    simp [hz, sliceA_r3, pauliX] at he
  have hOpp (i j : M) (hi : i ∈ T) (hj : j ∈ T) (he : H i j ≠ 0) : d i + d j = 0 := by
    have hp := signed_conjugate_reverses_on_edge (U i) (U j) D O _ (hU j) (hU i) hD hDSq hDO
      (hRel i j he).2
    rw [(hSigns i hi).2, (hSigns j hj).2] at hp
    have hs : (d i + d j) • E = 0 := by rw [add_smul, hp, add_neg_cancel]
    exact (smul_eq_zero.mp hs).resolve_right hE0
  let Ht := mediatorSupportProj T * H * mediatorSupportProj T
  have hHt : Ht * Matrix.diagonal d + Matrix.diagonal d * Ht = 0 := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.zero_apply, mul_comm (d i),
      ← mul_add, add_comm (d j)]
    by_cases hi : i ∈ T <;> by_cases hj : j ∈ T
    · by_cases he : H i j = 0
      · simp [Ht, mediatorSupportProj, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj, he]
      · rw [hOpp i j hi hj he, mul_zero]
    all_goals simp [Ht, mediatorSupportProj, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj]
  obtain ⟨_, l, _, hOut⟩ := g16_image_graph_sign ctx H hH hDiag hNe hKern hSlice hr c hc q hq hQ T hMove
  let L := l • Ht
  have hLAnti : L * Matrix.diagonal d + Matrix.diagonal d * L = 0 := by
    dsimp only [L]
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hHt, smul_zero]
  have hOut' : q * (ZA * (Qproj S)) * qᴴ = (1 : QMat) ⊗ₖ L := by
    simpa only [L, Matrix.kronecker_smul] using hOut
  have hql := localLiftA_unitary_left q (ctx.hG_unit _ hq).1
  have hqr := localLiftA_unitary_right q (ctx.hG_unit _ hq).2
  have hq' : localLiftA qᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hq
  have hQ' := r3_g16_adj ctx hr H hH hDiag hNe hKern hSlice c hc q hq hQ
  have hBack : qᴴ * (Qproj T) * qᴴᴴ = Qproj S := by
    rw [← hMove, Matrix.conjTranspose_conjTranspose]
    calc
      _ = (qᴴ * q) * (Qproj S) * (qᴴ * q) := by
        change qᴴ * (q * (Qproj S) * qᴴ) * q = _
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hql, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨k, K, J', hk, hK, hKSq, hZ, _, _, hJ'Diag, _, _, hXK⟩ :=
    g16_component_pauli_transport ctx H hH hDiag hNe hKern hSlice hr c hc q hq hQ T hMove
  obtain ⟨_, _, J, _, _, _, _, hJ, hJSq, _, hJAnti, hxN, _⟩ :=
    g16_component_pauli_transport ctx H hH hDiag hNe hKern hSlice hr c' hc' qᴴ hq' hQ' S hBack
  rw [Matrix.conjTranspose_conjTranspose] at hxN
  have hKJ : K * J + J * K = 0 := by
    rw [hK, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, add_comm, hJAnti, smul_zero]
  change K = k • (mediatorSupportProj S * H * mediatorSupportProj S) at hK
  have hKS (i j : M) (h : i ∉ S ∨ j ∉ S) : K i j = 0 := by
    rw [hK]
    rcases h with hi | hj
    · simp [mediatorSupportProj, Matrix.diagonal_mul, Matrix.mul_diagonal, hi]
    · simp [mediatorSupportProj, Matrix.diagonal_mul, Matrix.mul_diagonal, hj]
  have hKDiag (i : M) : K i i = 0 := by
    rw [hK]
    simp [mediatorSupportProj, Matrix.diagonal_mul, Matrix.mul_diagonal, hDiag]
  have hIncoming (j : M) (hj : j ∈ S) : ∃ i : M, K i j ≠ 0 := by
    by_contra! hz
    have he := congrFun (congrFun hKSq j) j
    change (K * K) j j = mediatorSupportProj S j j at he
    simp [Matrix.mul_apply, hz, mediatorSupportProj, hj] at he
  obtain ⟨R, V', hR, hV, hPull, hRJ, hKV⟩ :=
    source_blocks_of_diagonal_image q hql hqr S T hMove K J L hZ hxN hOut' d hd hLAnti
  have hz := r3_g16_mixed_word_excludes_diagonal_image_contrast ctx H hDiag hNe hKern
    (localLiftB b * localLiftA q) (ctx.hG_mul _ hb _ hq) S T (compSet_nonempty H hH c)
    K J R V' k hk hK hKSq hKDiag hKS hR hV hIncoming hJ hJSq hKJ hRJ hKV q hqr hZ hxN
    J' hJ'Diag hXK d hd hPull E O hE
    (fun A => r3_g16_monomial_mixed_probe_factor q b (ctx.hG_unit _ hq).1 S T hMove π U
      hCols A O E d hd (fun i hi => (hSigns i hi).2))
  have hLast := (hSigns x hx).1
  rw [hz] at hLast
  simp at hLast

/-- The equatorial-A and tilted-B all-large return. Both the monomial B
alphabet and the projective edge of each B letter follow from admission. -/
theorem r3_ge3_equatorialA_tiltedB_ppt_of_all_large
    (ctx : QuantumContext B) (H : CMatrix M M) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X : CMatrix M M, InQuantumShadowKernel (B := B) ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X : CMatrix M M) = 0)
    (hSliceA : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (hLarge : ∀ c : GraphComp H hH, 3 ≤ (compSet H hH c).card)
    (c : GraphComp H hH) (lam : ℝ) (hlo : -1 < lam) (hhi : lam < 0)
    (hSliceB : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + (lam : ℂ) * Y 1 1 = 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρ : CMatrix M M) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef := by
  apply r3_ge3_equatorialA_tiltedB_ppt_of_g16 ctx H hH hDiag hNe hKern
    c (hLarge c) hr hSliceA lam hlo hhi hSliceB word hWord ρ hρ
  rintro ⟨g, hg, hG⟩
  apply r3_ge3_g16A_full_word_ppt_of_all_large_and_projective_edges ctx H hH hDiag hNe hKern
    hSliceA hr g hg hG hLarge word hWord _ ρ hρ
  have hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix) := by
    change 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 (swapPathMatrix ctx.ω.matrix))
    rwa [finrank_sliceSubspaceA_r3_swap]
  have hKernB := fun X => (swap_kernel ctx X).trans (hKern X)
  intro b hb
  have hb' : localLiftB b ∈ ctx.G := hWord _ hb
  have hs := (liftA_mem_swap_iff ctx b).mpr hb'
  have hMono := r3_ge3_tilted_split_or_local_empty ctx.swap H hH hDiag hNe hKernB
    c (hLarge c) hrB lam hlo.le hhi hlo.ne' hSliceB b hs
  obtain ⟨π, U, hU, hCols⟩ :=
    monomial_columns_of_empty_split b (localLiftA_unitary_left b (ctx.swap.hG_unit _ hs).1) hMono
  obtain ⟨d, hMove⟩ := r3_ge3_g16A_component_transport_of_all_large ctx H hH hDiag hNe hKern
    hSliceA hr hLarge g hg hG g hg c
  obtain ⟨i, j, z, _, _, hEdge, hz, he⟩ :=
    r3_g16_monomial_siteB_projective_edge_of_tiltedB ctx H hH hDiag hNe hKern
      hSliceA hr lam hlo.ne' hSliceB c d (hLarge c) (hLarge d) g b hg hb' hG hMove π U hU hCols
  exact ⟨π, U, hU, hCols, i, j, z, hEdge, hz, he⟩

end MixedObservable

section CommonControl

private theorem pauliZ_square : pauliZ * pauliZ = (1 : QMat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

omit [Nonempty B] in
private theorem product_preserves_common_control
    (S : Finset M) (J : CMatrix M M) (hJh : J.IsHermitian)
    (hJSq : J * J = mediatorSupportProj S)
    (word : List WholeGate)
    (hShape : ∀ W ∈ word, ∃ U V : QMat, W * (Wproj S) =
      ((1 : QMat) ⊗ₖ U) ⊗ₖ mediatorSupportProj S + (pauliZ ⊗ₖ V) ⊗ₖ J) :
    ∃ U V : QMat, word.prod * (Wproj S) =
      ((1 : QMat) ⊗ₖ U) ⊗ₖ mediatorSupportProj S + (pauliZ ⊗ₖ V) ⊗ₖ J := by
  let P := mediatorSupportProj S
  let P' : WholeGate := (1 : CMatrix Path Path) ⊗ₖ P
  let E (U : QMat) : WholeGate := ((1 : QMat) ⊗ₖ U) ⊗ₖ P
  let F (V : QMat) : WholeGate := (pauliZ ⊗ₖ V) ⊗ₖ J
  have hSupp := hermitian_square_support J S hJh hJSq
  have hPJ : P * J = J := by
    ext i j
    by_cases hi : i ∈ S <;> simp [P, mediatorSupportProj, Matrix.diagonal_mul, hi, hSupp]
  have hJP : J * P = J := by
    ext i j
    by_cases hj : j ∈ S <;> simp [P, mediatorSupportProj, Matrix.mul_diagonal, hj, hSupp]
  have hPP : P * P = P := by
    unfold P mediatorSupportProj
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : i ∈ S <;> simp [hi]
  have hPE (U : QMat) : P' * E U = E U := by
    simp only [P', E, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hPP]
  have hPF (V : QMat) : P' * F V = F V := by
    simp only [P', F, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hPJ]
  have hEE (U V : QMat) : E U * E V = E (U * V) := by
    simp only [E, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hPP]
  have hEF (U V : QMat) : E U * F V = F (U * V) := by
    simp only [E, F, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hPJ]
  have hFE (U V : QMat) : F U * E V = F (U * V) := by
    simp only [E, F, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hJP]
  have hFF (U V : QMat) : F U * F V = E (U * V) := by
    simp only [E, F, ← Matrix.mul_kronecker_mul, pauliZ_square, hJSq, P]
  have hEadd (U V : QMat) : E (U + V) = E U + E V := by
    simp only [E, Matrix.kronecker_add, Matrix.add_kronecker]
  have hFadd (U V : QMat) : F (U + V) = F U + F V := by
    simp only [F, Matrix.kronecker_add, Matrix.add_kronecker]
  change ∃ U V, word.prod * P' = E U + F V
  induction word with
  | nil =>
    exact ⟨1, 0, by simp [P', E, F]⟩
  | cons W word ih =>
    obtain ⟨U, V, hW⟩ := hShape W (List.mem_cons_self ..)
    obtain ⟨U', V', hTail⟩ := ih (fun k hk => hShape k (List.mem_cons_of_mem _ hk))
    change W * P' = E U + F V at hW
    have hStay : P' * (word.prod * P') = word.prod * P' := by
      rw [hTail, Matrix.mul_add, hPE, hPF]
    refine ⟨U * U' + V * V', U * V' + V * U', ?_⟩
    calc
      _ = (W * P') * (word.prod * P') := by
        simp only [List.prod_cons, Matrix.mul_assoc, hStay]
      _ = _ := by
        rw [hW, hTail, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hEE, hEF, hFE, hFF,
          hEadd, hFadd]
        abel

/-- Products of any length retain the invisible-control form when every
factor has the same supported involution and the same A sign. The B matrices
in different factors may fail to commute. -/
theorem r3_g16_component_ppt_of_common_control_product
    (ctx : QuantumContext B) (S : Finset M) (J : CMatrix M M) (hJh : J.IsHermitian)
    (hJSq : J * J = mediatorSupportProj S)
    (word : List WholeGate) (hWord : ∀ W ∈ word, W ∈ ctx.G)
    (hShape : ∀ W ∈ word, ∃ U V : QMat, W * (Wproj S) =
      ((1 : QMat) ⊗ₖ U) ⊗ₖ mediatorSupportProj S + (pauliZ ⊗ₖ V) ⊗ₖ J)
    (X : CMatrix M M) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (hXS : ∀ i j, i ∉ S ∨ j ∉ S → X i j = 0)
    (hXtr : X.trace = 0) (hJX : (J * X).trace ≠ 0)
    (ρ : CMatrix M M) (hρ : ρ.PosSemidef)
    (hρS : ∀ i j, i ∉ S ∨ j ∉ S → ρ i j = 0) :
    (Classification.partialTranspose (partialTraceRight
      (word.prod * (ctx.ω.matrix ⊗ₖ ρ) * word.prodᴴ))).PosSemidef := by
  have hProd : word.prod ∈ ctx.G := by
    clear hShape
    induction word with
    | nil => exact ctx.hG_one
    | cons W word ih =>
      exact ctx.hG_mul _ (hWord W (List.mem_cons_self ..)) _
        (ih (fun K hK => hWord K (List.mem_cons_of_mem _ hK)))
  obtain ⟨U, V, hW⟩ := product_preserves_common_control S J hJh hJSq word hShape
  exact r3_g16_component_ppt_of_invisible_control ctx S word.prod hProd J hJh hJSq
    1 U pauliZ V hW X hX hXS hXtr hJX ρ hρ hρS

omit [Nonempty B] in
private theorem matching_sandwich_control_shape
    (a b : Gate) (hA : (localLiftA a)ᴴ * localLiftA a = 1)
    (S T₀ T₁ : Finset M) (hDisj : Disjoint T₀ T₁)
    (hMove : a * (Qproj S) * aᴴ = Qproj (T₀ ∪ T₁))
    (J : CMatrix M M)
    (hBin : aᴴ * (Qproj T₀) * a =
      (1 / 2 : ℂ) • ((Qproj S) + pauliZ ⊗ₖ J))
    (U₀ U₁ : QMat)
    (hOn : localLiftB b * (Wproj (T₀ ∪ T₁)) =
      ((1 : QMat) ⊗ₖ U₀) ⊗ₖ mediatorSupportProj T₀ +
      ((1 : QMat) ⊗ₖ U₁) ⊗ₖ mediatorSupportProj T₁) :
    let W := (localLiftA a)ᴴ * localLiftB b * localLiftA a
    W * (Wproj S) =
      ((1 : QMat) ⊗ₖ ((1 / 2 : ℂ) • (U₀ + U₁))) ⊗ₖ mediatorSupportProj S +
      (pauliZ ⊗ₖ ((1 / 2 : ℂ) • (U₀ - U₁))) ⊗ₖ J := by
  let G := localLiftA a
  let Pe : WholeGate := Wproj S
  let P₀ : WholeGate := Wproj T₀
  let P₁ : WholeGate := Wproj T₁
  let Q : WholeGate := Wproj (T₀ ∪ T₁)
  let D : WholeGate := (pauliZ ⊗ₖ (1 : QMat)) ⊗ₖ J
  let Bf (U : QMat) : WholeGate := ((1 : QMat) ⊗ₖ U) ⊗ₖ (1 : CMatrix M M)
  let E (U : QMat) : WholeGate := ((1 : QMat) ⊗ₖ U) ⊗ₖ mediatorSupportProj S
  let F (V : QMat) : WholeGate := (pauliZ ⊗ₖ V) ⊗ₖ J
  have hG : Gᴴ * G = 1 := hA
  have hI : Q * G = G * Pe := by
    have hm : G * Pe * Gᴴ = Q := whole_siteA_transport a _ _ hMove
    rw [← hm, Matrix.mul_assoc (G * Pe), hG, Matrix.mul_one]
  have hSum : Q = P₀ + P₁ := by
    change (1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj (T₀ ∪ T₁) =
      ((1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj T₀) +
        ((1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj T₁)
    rw [coordinate_projection_union_disjoint T₀ T₁ hDisj, Matrix.kronecker_add]
  have h₀ : Gᴴ * P₀ * G = (1 / 2 : ℂ) • (Pe + D) := by
    simpa only [G, P₀, Pe, D, ← HeadlineShadowGQFTExclusion.localLiftA_mul,
      ← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose, localLiftA_kronecker,
      Matrix.one_kronecker_one, liftA_add_eq, liftA_smul_eq] using congrArg localLiftA hBin
  have h₁ : Gᴴ * P₁ * G = (1 / 2 : ℂ) • (Pe - D) := by
    have he : Gᴴ * (P₀ + P₁) * G = Pe := by
      rw [← hSum, Matrix.mul_assoc, hI, ← Matrix.mul_assoc, hG, Matrix.one_mul]
    rw [Matrix.mul_add, Matrix.add_mul, h₀] at he
    have he' : Gᴴ * P₁ * G = Pe - (1 / 2 : ℂ) • (Pe + D) :=
      eq_sub_of_add_eq (by rw [add_comm]; exact he)
    rw [he']
    module
  have hBc (U : QMat) : Gᴴ * Bf U = Bf U * Gᴴ := by
    dsimp only [G, Bf]
    rw [HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact localLiftA_comm_siteB aᴴ U
  have hBfE (U : QMat) : Bf U * Pe = E U := by
    change _ * ((1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj S) = _
    simp only [Bf, E, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hBfF (U : QMat) : Bf U * D = F U := by
    simp only [Bf, D, F, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hOn' : localLiftB b * Q = Bf U₀ * P₀ + Bf U₁ * P₁ := by
    change localLiftB b * (Wproj (T₀ ∪ T₁)) = _
    rw [hOn]
    change _ = Bf U₀ * ((1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj T₀) +
      Bf U₁ * ((1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj T₁)
    simp only [Bf, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  change (Gᴴ * localLiftB b * G) * Pe = E _ + F _
  calc
    _ = Gᴴ * (localLiftB b * Q) * G := by simp only [Matrix.mul_assoc, hI]
    _ = Bf U₀ * (Gᴴ * P₀ * G) + Bf U₁ * (Gᴴ * P₁ * G) := by
      rw [hOn', Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc Gᴴ, ← Matrix.mul_assoc Gᴴ,
        hBc, hBc]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [h₀, h₁, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sub,
        hBfE, hBfE, hBfF, hBfF]
      ext ⟨⟨x, y⟩, i⟩ ⟨⟨z, w⟩, j⟩
      simp only [E, F, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.add_apply, Matrix.sub_apply]
      ring

/-- Any number of returns through the same matching image retain PPT.
The two edge factors of each B gate can vary independently subject to
admission and the two stated restrictions. -/
theorem r3_ge3_g16A_matching_image_repeated_sandwich_ppt
    (ctx : QuantumContext B) (H : CMatrix M M) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X : CMatrix M M, InQuantumShadowKernel (B := B) ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X : CMatrix M M) = 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (a : Gate) (ha : localLiftA a ∈ ctx.G)
    (hA : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice a ha).1)
    (T₀ T₁ : Finset M) (hDisj : Disjoint T₀ T₁)
    (hCard₀ : T₀.card = 2) (hCard₁ : T₁.card = 2)
    (hClosed₀ : ∀ i ∈ T₀, ∀ j ∉ T₀, H i j = 0)
    (hClosed₁ : ∀ i ∈ T₁, ∀ j ∉ T₁, H i j = 0)
    (hMove : a * (Qproj (compSet H hH c)) * aᴴ = Qproj (T₀ ∪ T₁))
    (word : List Gate) (hWord : ∀ b ∈ word, localLiftB b ∈ ctx.G)
    (hBins : ∀ b ∈ word, ∃ U₀ U₁ : QMat,
      localLiftB b * (Wproj (T₀ ∪ T₁)) =
        ((1 : QMat) ⊗ₖ U₀) ⊗ₖ mediatorSupportProj T₀ +
        ((1 : QMat) ⊗ₖ U₁) ⊗ₖ mediatorSupportProj T₁)
    (ρ : CMatrix M M) (hρ : ρ.PosSemidef)
    (hρS : ∀ i j, i ∉ compSet H hH c ∨ j ∉ compSet H hH c → ρ i j = 0) :
    let W := (word.map (fun b => (localLiftA a)ᴴ * localLiftB b * localLiftA a)).prod
    (Classification.partialTranspose (partialTraceRight
      (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  obtain ⟨J, hJh, hJ, hJne, hJtr, hJH, hComm, hJS, hBin⟩ :=
    r3_ge3_g16A_matching_image_invisible_control ctx H hH hDiag hNe hKern hSlice hr
      c hc a ha hA T₀ T₁ hDisj hCard₀ hCard₁ hClosed₀ hClosed₁ hMove
  obtain ⟨X, hX, hXS, hXtr, hJX⟩ := r3_g16_control_contrast_on_component
    ctx H hH hDiag hKern c J hJh hJne hJtr hJH hComm hJS
  apply r3_g16_component_ppt_of_common_control_product ctx (compSet H hH c) J hJh hJ
    _ _ _ X hX hXS hXtr hJX ρ hρ hρS
  · intro K hK
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hK
    exact ctx.hG_mul _ (ctx.hG_mul _ (ctx.hG_adj _ ha) _ (hWord b hb)) _ ha
  · intro K hK
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hK
    obtain ⟨U₀, U₁, hOn⟩ := hBins b hb
    exact ⟨_, _, matching_sandwich_control_shape a b (ctx.hG_unit _ ha).1
      _ T₀ T₁ hDisj hMove J hBin U₀ U₁ hOn⟩


/-- Repeated matching excursions may use different G16 A transports and
different matching images. The two edge projectors have the same unordered
pullbacks to the original component, so the product uses one invisible control. -/
theorem r3_ge3_g16A_varying_matching_sandwich_ppt
    (ctx : QuantumContext B) (H : CMatrix M M) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X : CMatrix M M, InQuantumShadowKernel (B := B) ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X : CMatrix M M) = 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (a : Gate) (ha : localLiftA a ∈ ctx.G)
    (hA : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice a ha).1)
    (T₀ T₁ : Finset M) (hDisj : Disjoint T₀ T₁)
    (hCard₀ : T₀.card = 2) (hCard₁ : T₁.card = 2)
    (hClosed₀ : ∀ i ∈ T₀, ∀ j ∉ T₀, H i j = 0)
    (hClosed₁ : ∀ i ∈ T₁, ∀ j ∉ T₁, H i j = 0)
    (hMove : a * (Qproj (compSet H hH c)) * aᴴ = Qproj (T₀ ∪ T₁))
    (word : List (Gate × Gate))
    (hWord : ∀ v ∈ word, localLiftA v.1 ∈ ctx.G ∧ localLiftB v.2 ∈ ctx.G)
    (hBins : ∀ v ∈ word, ∃ hq : localLiftA v.1 ∈ ctx.G,
      IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice v.1 hq).1 ∧
      ∃ (D₀ D₁ : Finset M) (U₀ U₁ : QMat),
        Disjoint D₀ D₁ ∧ D₀.card = 2 ∧ D₁.card = 2 ∧
        (∀ i ∈ D₀, ∀ j ∉ D₀, H i j = 0) ∧ (∀ i ∈ D₁, ∀ j ∉ D₁, H i j = 0) ∧
        v.1 * (Qproj (compSet H hH c)) * (v.1)ᴴ = Qproj (D₀ ∪ D₁) ∧
        localLiftB v.2 * (Wproj (D₀ ∪ D₁)) =
          ((1 : QMat) ⊗ₖ U₀) ⊗ₖ mediatorSupportProj D₀ +
          ((1 : QMat) ⊗ₖ U₁) ⊗ₖ mediatorSupportProj D₁)
    (ρ : CMatrix M M) (hρ : ρ.PosSemidef)
    (hρS : ∀ i j, i ∉ compSet H hH c ∨ j ∉ compSet H hH c → ρ i j = 0) :
    let W := (word.map (fun v => (localLiftA v.1)ᴴ * localLiftB v.2 * localLiftA v.1)).prod
    (Classification.partialTranspose (partialTraceRight
      (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  obtain ⟨J, hJh, hJ, hJne, hJtr, hJH, hComm, hJS, hBin⟩ :=
    r3_ge3_g16A_matching_image_invisible_control ctx H hH hDiag hNe hKern hSlice hr
      c hc a ha hA T₀ T₁ hDisj hCard₀ hCard₁ hClosed₀ hClosed₁ hMove
  obtain ⟨X, hX, hXS, hXtr, hJX⟩ := r3_g16_control_contrast_on_component
    ctx H hH hDiag hKern c J hJh hJne hJtr hJH hComm hJS
  apply r3_g16_component_ppt_of_common_control_product ctx (compSet H hH c) J hJh hJ
    _ _ _ X hX hXS hXtr hJX ρ hρ hρS
  · intro K hK
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hK
    exact ctx.hG_mul _ (ctx.hG_mul _ (ctx.hG_adj _ (hWord v hv).1) _ (hWord v hv).2) _
      (hWord v hv).1
  · intro K hK
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hK
    obtain ⟨hq, hQ, D₀, D₁, U₀, U₁, hD, hD₀, hD₁, hC₀, hC₁, hqMove, hOn⟩ := hBins v hv
    rcases r3_ge3_g16A_matching_pullback_independent ctx H hH hDiag hNe hKern hSlice hr
      a ha hA c hc v.1 hq hQ T₀ T₁ D₀ D₁ hCard₀ hD₀ hD₁ hClosed₀ hC₀ hC₁ hMove hqMove
      with hEdge | hEdge
    · exact ⟨_, _, matching_sandwich_control_shape v.1 v.2 (ctx.hG_unit _ hq).1
        _ D₀ D₁ hD hqMove J (hEdge.symm.trans hBin) U₀ U₁ hOn⟩
    · have hm : v.1 * (Qproj (compSet H hH c)) * (v.1)ᴴ = Qproj (D₁ ∪ D₀) := by
        simpa only [Finset.union_comm D₁ D₀] using hqMove
      have hOn' : localLiftB v.2 * (Wproj (D₁ ∪ D₀)) =
          ((1 : QMat) ⊗ₖ U₁) ⊗ₖ mediatorSupportProj D₁ +
          ((1 : QMat) ⊗ₖ U₀) ⊗ₖ mediatorSupportProj D₀ := by
        rw [Finset.union_comm D₁ D₀, add_comm]
        exact hOn
      exact ⟨_, _, matching_sandwich_control_shape v.1 v.2 (ctx.hG_unit _ hq).1
        _ D₁ D₀ hD.symm hm J (hEdge.symm.trans hBin) U₁ U₀ hOn'⟩

end CommonControl

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Master
