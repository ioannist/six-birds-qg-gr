import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16FullLeafClose

/-! Direct projector transport for the tilted Bob slice. -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16TiltedUncond

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full
open HeadlineShadowGQuantumB2R3G16AndLe2 HeadlineShadowGQuantumB2R3G16Close
open HeadlineShadowGQuantumB2R3G16Uncond HeadlineShadowGQuantumB2R3G16CloseAll

open private liftA_mem_swap_iff swap_kernel monomial_columns_of_empty_split
  r3_ge3_tilted_split_or_local_empty from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private compSet_map_edge_permutation component_inside_closed_set from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Close
open private whole_siteA_transport whole_siteB_transport monomial_support_transport
  coordinate_support_injective from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Master

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "M" => Qubit × B
local notation "QMat" => CMatrix Qubit Qubit
local notation "Gate" => CMatrix (Qubit × M) (Qubit × M)
local notation "WMat" => CMatrix (Whole M) (Whole M)
local notation "Wproj" => fun S : Finset M =>
  (1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj S
local notation "Qproj" => fun S : Finset M =>
  (1 : QMat) ⊗ₖ mediatorSupportProj S

private theorem tiltedBob_columns (ctx : QuantumContext B)
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (lam : ℝ) (hlo : -1 < lam) (hhi : lam < 0)
    (hSliceB : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + (lam : ℂ) * Y 1 1 = 0)
    (b : Gate) (hb : localLiftB b ∈ ctx.G) :
    ∃ (π : M ≃ M) (V : M → QMat), (∀ i, (V i)ᴴ * V i = 1) ∧
      ∀ p j q i, b (p,j) (q,i) = if j = π i then V i p q else 0 := by
  have hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix) := by
    change 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 (swapPathMatrix ctx.ω.matrix))
    rwa [finrank_sliceSubspaceA_r3_swap]
  have hb' := (liftA_mem_swap_iff ctx b).mpr hb
  have hMono := r3_ge3_tilted_split_or_local_empty ctx.swap H hH hDiag hNe
    (fun X => (swap_kernel ctx X).trans (hKern X)) c hc hrB lam hlo.le hhi hlo.ne' hSliceB b hb'
  exact monomial_columns_of_empty_split b
    (localLiftA_unitary_left b (ctx.swap.hG_unit _ hb').1) hMono

private theorem bob_projector_transport (ctx : QuantumContext B) (b : Gate)
    (hb : localLiftB b ∈ ctx.G) (π : M ≃ M) (V : M → QMat)
    (hCols : ∀ p j q i, b (p,j) (q,i) = if j = π i then V i p q else 0) (S : Finset M) :
    localLiftB b * Wproj S * (localLiftB b)ᴴ = Wproj (S.map π.toEmbedding) := by
  have hUnit := (ctx.swap.hG_unit _ ((liftA_mem_swap_iff ctx b).mpr hb)).2
  exact whole_siteB_transport b _ _ (monomial_support_transport b
    (localLiftA_unitary_right b hUnit) π V hCols S)

omit [Nonempty B] in
private theorem compose_projector_transport (L R : WMat) (S U V : Finset M)
    (hR : R * Wproj S * Rᴴ = Wproj U) (hL : L * Wproj U * Lᴴ = Wproj V) :
    (L * R) * Wproj S * (L * R)ᴴ = Wproj V := by
  calc
    _ = L * (R * Wproj S * Rᴴ) * Lᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hR, hL]

section G16

variable (ctx : QuantumContext B)
variable (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
  (∀ i, X i i = 0) ∧ (H * X).trace = 0)
variable (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
variable (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
variable (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
variable (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
variable (lam : ℝ) (hlo : -1 < lam) (hhi : lam < 0)
variable (hSliceB : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
  Y 0 0 + (lam : ℂ) * Y 1 1 = 0)

include hH hDiag hNe hKern hSlice hr c hc g hg hG hlo hhi hSliceB in
/-- An admitted Alice run bracketed by Bob runs cannot realize the strict G16
terminal. The two Bob runs may have arbitrary graph permutations and unrelated
label-dependent matter unitaries. -/
theorem r3_g16_tiltedB_single_Alice_run_false (left a right : Gate)
    (hl : localLiftB left ∈ ctx.G) (ha : localLiftA a ∈ ctx.G) (ht : localLiftB right ∈ ctx.G)
    (hT : ctx.T = localLiftB left * (localLiftA a * localLiftB right)) : False := by
  obtain ⟨π,V,hV,hCols⟩ :=
    tiltedBob_columns ctx H hH hDiag hNe hKern hr c hc lam hlo hhi hSliceB right ht
  have hGraph := (r3_g16_monomial_siteB_edge_law ctx H hH hDiag hNe hKern hSlice
    g right hg ht hG π V hV hCols).1
  obtain ⟨i,hi⟩ := compSet_nonempty H hH c
  let d := compOf H hH (π i)
  have he : (compSet H hH c).map π.toEmbedding = compSet H hH d := by
    simpa only [(Finset.mem_filter.mp hi).2] using compSet_map_edge_permutation H hH π hGraph i
  have hd : 3 ≤ (compSet H hH d).card := by rwa [← he, Finset.card_map]
  have hR := bob_projector_transport ctx right ht π V hCols (compSet H hH c)
  rw [he] at hR
  obtain ⟨S,hS,hA⟩ := r3_ge3_g16A_coordinate_siteA_orbit ctx H hH hDiag hNe hKern
    hSlice hr d hd g a hg ha hG
  obtain ⟨η,U,_,hLeftCols⟩ :=
    tiltedBob_columns ctx H hH hDiag hNe hKern hr c hc lam hlo hhi hSliceB left hl
  have hL := bob_projector_transport ctx left hl η U hLeftCols S
  apply r3_ge3_g16A_terminal_no_four_label_transport ctx H hH hDiag hNe hKern hSlice hr c hc
    g hg hG (S.map η.toEmbedding) (by rw [Finset.card_map,hS])
  rw [hT]
  exact compose_projector_transport _ _ _ _ _
    (compose_projector_transport _ _ _ _ _ hR (whole_siteA_transport a _ _ hA)) hL

include hH hDiag hNe hKern hSlice hr c hc g hg hG hlo hhi hSliceB in
/-- Native threshold exclusion for a single Alice run between two tilted Bob runs. -/
theorem quantum_strict_b2_r3_g16_tiltedB_single_Alice_run_not_gie (m : Model)
    (left a right : Gate)
    (hl : localLiftB left ∈ ctx.G) (ha : localLiftA a ∈ ctx.G) (ht : localLiftB right ∈ ctx.G)
    (hT : ctx.T = localLiftB left * (localLiftA a * localLiftB right)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (r3_g16_tiltedB_single_Alice_run_false ctx H hH hDiag hNe hKern hSlice hr c hc g hg hG
    lam hlo hhi hSliceB left a right hl ha ht hT).elim

/-- Coordinate supports reached by admitted Alice gates from large phase components. -/
def AliceOrbit (S : Finset M) : Prop :=
  ∃ (d : GraphComp H hH), 3 ≤ (compSet H hH d).card ∧
    ∃ a : Gate, localLiftA a ∈ ctx.G ∧ a * Qproj (compSet H hH d) * aᴴ = Qproj S

include hDiag hNe hKern hSlice hr c hc g hg hG in
/-- Arbitrary literal words preserve the four-label return if the actual Bob
conjugations preserve the Alice orbit. This criterion concerns whole support
projectors and allows a different Bob unitary at each label. -/
theorem r3_g16_terminal_false_of_alice_orbit_transport
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T)
    (hBob : ∀ b, LocalLetter.siteB b ∈ word → ∀ S, AliceOrbit ctx H hH S →
      ∃ U, AliceOrbit ctx H hH U ∧ localLiftB b * Wproj S * (localLiftB b)ᴴ = Wproj U) :
    False := by
  have hAlice (a : Gate) (ha : localLiftA a ∈ ctx.G) (S : Finset M)
      (hS : AliceOrbit ctx H hH S) :
      ∃ U, AliceOrbit ctx H hH U ∧ localLiftA a * Wproj S * (localLiftA a)ᴴ = Wproj U := by
    obtain ⟨d,hd,q,hq,hMove⟩ := hS
    have haq : localLiftA (a * q) ∈ ctx.G := by
      rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]
      exact ctx.hG_mul _ ha _ hq
    obtain ⟨U,_,hU⟩ := r3_ge3_g16A_coordinate_siteA_orbit ctx H hH hDiag hNe hKern
      hSlice hr d hd g (a * q) hg haq hG
    refine ⟨U,⟨d,hd,a * q,haq,hU⟩,whole_siteA_transport a _ _ ?_⟩
    rw [← hMove, ← hU, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hInit : AliceOrbit ctx H hH (compSet H hH c) :=
    ⟨c,hc,1,by simpa only [localLiftA_one] using ctx.hG_one,by simp⟩
  have hRoute (S : Finset M) (hS : AliceOrbit ctx H hH S) :
      ∃ U, AliceOrbit ctx H hH U ∧ localCircuit word * Wproj S * (localCircuit word)ᴴ = Wproj U := by
    clear hT
    induction word generalizing S with
    | nil => exact ⟨S,hS,by simp [localCircuit]⟩
    | cons l word ih =>
      have hStep : ∃ U, AliceOrbit ctx H hH U ∧ l.toMatrix * Wproj S * l.toMatrixᴴ = Wproj U := by
        cases l with
        | siteA a => exact hAlice a (hWord _ (List.mem_cons_self ..)) S hS
        | siteB b => exact hBob b (List.mem_cons_self ..) S hS
      obtain ⟨U,hU,hMove⟩ := hStep
      obtain ⟨V,hV,hTail⟩ := ih (fun a ha => hWord a (List.mem_cons_of_mem _ ha))
        (fun b hb => hBob b (List.mem_cons_of_mem _ hb)) U hU
      exact ⟨V,hV,compose_projector_transport _ _ _ _ _ hMove hTail⟩
  obtain ⟨U,⟨d,hd,a,ha,hU⟩,hMove⟩ := hRoute _ hInit
  obtain ⟨S,hS,hA⟩ := r3_ge3_g16A_coordinate_siteA_orbit ctx H hH hDiag hNe hKern
    hSlice hr d hd g a hg ha hG
  have he : U = S := coordinate_support_injective (hU.symm.trans hA)
  exact r3_ge3_g16A_terminal_no_four_label_transport ctx H hH hDiag hNe hKern hSlice hr c hc
    g hg hG U (by rw [he,hS]) (by rwa [hT] at hMove)

include hDiag hNe hKern hSlice hr c hc g hg hG hlo hhi hSliceB in
/-- The remaining tilted-B applicability condition is a statement about
the permutations of Alice-reachable supports. The site unitaries can depend
arbitrarily on the input mediator label. -/
theorem r3_g16_tiltedB_terminal_false_of_alice_orbit_permutations
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T)
    (hOrbit : ∀ b, LocalLetter.siteB b ∈ word → ∀ (π : M ≃ M) (V : M → QMat),
      (∀ i, (V i)ᴴ * V i = 1) →
      (∀ p j q i, b (p,j) (q,i) = if j = π i then V i p q else 0) →
      ∀ S, AliceOrbit ctx H hH S → AliceOrbit ctx H hH (S.map π.toEmbedding)) : False := by
  apply r3_g16_terminal_false_of_alice_orbit_transport ctx H hH hDiag hNe hKern hSlice hr
    c hc g hg hG word hWord hT
  intro b hb S hS
  have hb' : localLiftB b ∈ ctx.G := hWord _ hb
  obtain ⟨π,V,hV,hCols⟩ :=
    tiltedBob_columns ctx H hH hDiag hNe hKern hr c hc lam hlo hhi hSliceB b hb'
  exact ⟨_,hOrbit b hb π V hV hCols S hS,bob_projector_transport ctx b hb' π V hCols S⟩

include hDiag hNe hKern hSlice hr c hc g hg hG in
/-- Label-controlled Bob letters may alternate arbitrarily with Alice letters.
The controls at different labels are independent, and the graph can contain
arbitrarily many two-label components. -/
theorem quantum_strict_b2_r3_g16_label_controlledB_not_gie (m : Model)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T)
    (hBob : ∀ b, LocalLetter.siteB b ∈ word → ∀ (p q : Qubit) (j i : M),
      j ≠ i → b (p,j) (q,i) = 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine (r3_g16_terminal_false_of_alice_orbit_transport ctx H hH hDiag hNe hKern
    hSlice hr c hc g hg hG word hWord hT ?_).elim
  intro b hb S hS
  let V (i : M) : QMat := fun p q => b (p,i) (q,i)
  have hCols (p : Qubit) (j : M) (q : Qubit) (i : M) :
      b (p,j) (q,i) = if j = Equiv.refl M i then V i p q else 0 := by
    by_cases h : j = i
    · subst j
      simp [V]
    · simpa only [Equiv.refl_apply, if_neg h] using hBob b hb p q j i h
  have hb' : localLiftB b ∈ ctx.G := hWord _ hb
  exact ⟨S,hS,by simpa using bob_projector_transport ctx b hb' (Equiv.refl M) V hCols S⟩

include hDiag hNe hKern hSlice hr in
private theorem siteA_G16_moves_large_of_distinct_edge_products
    (hDistinct : ∀ i j x y : M, H i j ≠ 0 → H x y ≠ 0 →
      (compSet H hH (compOf H hH i)).card = 2 →
      (compSet H hH (compOf H hH x)).card = 2 →
      compOf H hH i ≠ compOf H hH x → H i j * H j i ≠ H x y * H y x)
    (a : Gate) (ha : localLiftA a ∈ ctx.G)
    (hA : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice a ha).1)
    (d : GraphComp H hH) (hd : 3 ≤ (compSet H hH d).card) :
    ∃ (e : GraphComp H hH), 3 ≤ (compSet H hH e).card ∧
      a * Qproj (compSet H hH d) * aᴴ = Qproj (compSet H hH e) := by
  obtain ⟨_,_,_,θ,_,_,T,_,_,hθ,_,_,_,hFour,hNeighbors,hClosed,_,hSq,hMove,_⟩ :=
    r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice d hd a ha hA
  have hSub (i : M) (hi : i ∈ T) := component_inside_closed_set H hH T hClosed i hi
  by_cases h : ∃ i ∈ T, 3 ≤ (compSet H hH (compOf H hH i)).card
  · obtain ⟨i,hi,hiLarge⟩ := h
    have hc4 := (r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice
      (compOf H hH i) hiLarge a ha hA).1
    have he := Finset.eq_of_subset_of_card_le (hSub i hi) (by rw [hc4,hFour])
    refine ⟨_,hiLarge,?_⟩
    rw [he]
    simpa only [mediatorSupportProj, compSet, Finset.mem_filter,
      Finset.mem_univ, true_and] using hMove
  exfalso
  have hPair (i : M) (hi : i ∈ T) :
      ∃ j ∈ T, H i j ≠ 0 ∧ compSet H hH (compOf H hH i) = {i,j} := by
    obtain ⟨j,hj,hij⟩ := hNeighbors i hi
    have hn : i ≠ j := fun e => hij (e ▸ hDiag i)
    have hSame := (compOf_eq_iff H hH i j).mpr (Relation.ReflTransGen.single ⟨hn,hij⟩)
    have hTwo : ({i,j} : Finset M) ⊆ compSet H hH (compOf H hH i) := by
      simp [Finset.insert_subset, compSet, hSame.symm]
    have hCard := Finset.card_le_card hTwo
    rw [Finset.card_pair hn] at hCard
    have hNl : ¬ 3 ≤ (compSet H hH (compOf H hH i)).card := fun h' => h ⟨i,hi,h'⟩
    exact ⟨j,hj,hij,(Finset.eq_of_subset_of_card_le hTwo (by rw [Finset.card_pair hn]; omega)).symm⟩
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  obtain ⟨j,hj,hij,hPairI⟩ := hPair i hi
  have hCardI : (compSet H hH (compOf H hH i)).card = 2 := by
    rw [hPairI, Finset.card_pair (show i ≠ j from fun e => hij (e ▸ hDiag i))]
  have hOut : ¬ T ⊆ compSet H hH (compOf H hH i) := fun hs => by
    have hb := Finset.card_le_card hs
    omega
  obtain ⟨x,hx,hxi⟩ := Finset.not_subset.mp hOut
  have hComp : compOf H hH i ≠ compOf H hH x := fun he => hxi (by simp [compSet,he])
  obtain ⟨y,hy,hxy,hPairX⟩ := hPair x hx
  have hCardX : (compSet H hH (compOf H hH x)).card = 2 := by
    rw [hPairX, Finset.card_pair (show x ≠ y from fun e => hxy (e ▸ hDiag x))]
  let t : ℂ := ((θ / 2 : ℝ) : ℂ)
  let K : CMatrix M M := Matrix.of fun u v => if u ∈ T ∧ v ∈ T then t * H u v else 0
  have hProd (u v : M) (hu : u ∈ T) (hv : v ∈ T)
      (hp : compSet H hH (compOf H hH u) = {u,v}) :
      (t * H u v) * (t * H v u) = 1 := by
    change K * K = mediatorSupportProj T at hSq
    have he := congrFun (congrFun hSq u) u
    rw [Matrix.mul_apply, Finset.sum_eq_single v] at he
    · simpa [K,hu,hv,mediatorSupportProj] using he
    · intro w _ hw
      have hz : H u w = 0 := by
        by_cases he : w = u
        · simpa [he] using hDiag u
        · apply H_eq_zero_across_comp H hH
          intro hc
          have hm : w ∈ compSet H hH (compOf H hH u) := by simp [compSet,hc]
          rw [hp] at hm
          simp [he,hw] at hm
      simp [K,hz]
    · simp
  have hn : t ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero hθ two_ne_zero)
  apply hDistinct i j x y hij hxy hCardI hCardX hComp
  apply mul_left_cancel₀ (mul_ne_zero hn hn)
  calc
    _ = (t * H i j) * (t * H j i) := by ring
    _ = 1 := hProd i j hi hj hPairI
    _ = (t * H x y) * (t * H y x) := (hProd x y hx hy hPairX).symm
    _ = _ := by ring

include hDiag hNe hKern hSlice hr c hc g hg hG hlo hhi hSliceB in
/-- Distinct weights on two-label components exclude matching images of a
large component. Every admitted tilted-B word is then excluded, even when
Bob permutes components and has arbitrary label-dependent controls. -/
theorem quantum_strict_b2_r3_g16_tiltedB_not_gie_of_distinct_edge_products (m : Model)
    (hDistinct : ∀ i j x y : M, H i j ≠ 0 → H x y ≠ 0 →
      (compSet H hH (compOf H hH i)).card = 2 →
      (compSet H hH (compOf H hH x)).card = 2 →
      compOf H hH i ≠ compOf H hH x → H i j * H j i ≠ H x y * H y x)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  let Large := {d : GraphComp H hH // 3 ≤ (compSet H hH d).card}
  let P (d : Large) := Qproj (compSet H hH d.1)
  have hGMove (a : Gate) (ha : localLiftA a ∈ ctx.G)
      (hA : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice a ha).1)
      (d : Large) : ∃ e : Large, a * P d * aᴴ = P e := by
    obtain ⟨e,he,hMove⟩ := siteA_G16_moves_large_of_distinct_edge_products ctx H hH
      hDiag hNe hKern hSlice hr hDistinct a ha hA d.1 d.2
    exact ⟨⟨e,he⟩,hMove⟩
  choose f hf using hGMove g hg hG
  have hLeft := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hInj : Function.Injective f := by
    intro d e h
    have hh : g * P d * gᴴ = g * P e * gᴴ := by rw [hf d,hf e,h]
    have he := congrArg (fun Q : Gate => gᴴ * Q * g) hh
    have hp : P d = P e := by
      simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc gᴴ g, hLeft, Matrix.one_mul,
        Matrix.mul_one] using he
    have hSets : compSet H hH d.1 = compSet H hH e.1 := coordinate_support_injective hp
    obtain ⟨u,hu⟩ := compSet_nonempty H hH d.1
    have hu' := hSets ▸ hu
    exact Subtype.ext ((Finset.mem_filter.mp hu).2.symm.trans (Finset.mem_filter.mp hu').2)
  have hA (a : Gate) (ha : localLiftA a ∈ ctx.G) (d : Large) :
      ∃ e : Large, a * P d * aᴴ = P e := by
    rcases r3_ge3_oneSite_dichotomy ctx hr H hH hDiag hNe hKern hSlice c hc a ha with hDa | hGa
    · obtain ⟨e,he⟩ := (Finite.injective_iff_surjective.mp hInj) d
      have hag : localLiftA (a * g) ∈ ctx.G := by
        rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]
        exact ctx.hG_mul _ ha _ hg
      have hagG : IsR3G16Gate
          (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice (a * g) hag).1 := by
        rcases r3_ge3_oneSite_dichotomy ctx hr H hH hDiag hNe hKern hSlice c hc (a * g) hag
          with hDag | hGag
        · have ha' : localLiftA aᴴ ∈ ctx.G := by
            rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
            exact ctx.hG_adj _ ha
          have hCancel : aᴴ * (a * g) = g := by
            rw [← Matrix.mul_assoc,localLiftA_unitary_left a (ctx.hG_unit _ ha).1,Matrix.one_mul]
          have hg' : localLiftA (aᴴ * (a * g)) ∈ ctx.G := by rw [hCancel]; exact hg
          have hTransfer (z : Gate) (hz : localLiftA z ∈ ctx.G) (he : z = g) :
              IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice z hz).1 := by
            subst z
            exact hG
          have hgG' := hTransfer _ hg' hCancel
          have hSp := (r3_classD_to_splitOrLocal ctx H hH hDiag hNe hKern hSlice c hc a ha
            (fun v => (hDa v).1) (fun v => (hDa v).2)).1
          have hSp' := (r3_classD_to_splitOrLocal ctx H hH hDiag hNe hKern hSlice c hc (a * g) hag
            (fun v => (hDag v).1) (fun v => (hDag v).2)).1
          exact (r3_ge3_splitOrLocal_product_excludes_g16 ctx H hH hDiag hNe hKern hSlice hr c hc
            aᴴ (a * g) ha' hag
            (isR3SplitOrLocal_conjTranspose a _ hSp (localLiftA_unitary_right a (ctx.hG_unit _ ha).2))
            ⟨_,hSp'⟩ hg' hgG').elim
        · exact hGag
      obtain ⟨q,hq⟩ := hGMove (a * g) hag hagG e
      refine ⟨q,?_⟩
      have h := hf e
      rw [he] at h
      rw [← h, ← hq, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    · exact hGMove a ha hGa d
  refine (r3_g16_tiltedB_terminal_false_of_alice_orbit_permutations ctx H hH hDiag hNe hKern hSlice
    hr c hc g hg hG lam hlo hhi hSliceB word hWord hT ?_).elim
  intro b hb π V hV hCols S hS
  have hb' : localLiftB b ∈ ctx.G := hWord _ hb
  obtain ⟨d,hd,a,ha,hMove⟩ := hS
  obtain ⟨e,he⟩ := hA a ha ⟨d,hd⟩
  have hSet : S = compSet H hH e.1 := coordinate_support_injective (hMove.symm.trans he)
  subst S
  have hGraph := (r3_g16_monomial_siteB_edge_law ctx H hH hDiag hNe hKern hSlice
    g b hg hb' hG π V hV hCols).1
  obtain ⟨i,hi⟩ := compSet_nonempty H hH e.1
  let k := compOf H hH (π i)
  have hm : (compSet H hH e.1).map π.toEmbedding = compSet H hH k := by
    simpa only [(Finset.mem_filter.mp hi).2] using compSet_map_edge_permutation H hH π hGraph i
  have hk : 3 ≤ (compSet H hH k).card := by rw [← hm,Finset.card_map]; exact e.2
  exact ⟨k,hk,1,by simpa only [localLiftA_one] using ctx.hG_one,by simp [hm]⟩

end G16

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16TiltedUncond
