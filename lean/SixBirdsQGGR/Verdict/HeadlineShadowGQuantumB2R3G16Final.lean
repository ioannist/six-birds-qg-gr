import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Complete

/-! Full-split reduction and local component transport for the Equatorial-B G16 branch. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Final

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full HeadlineShadowGQuantumB2R3G16AndLe2
open HeadlineShadowGQuantumB2R3G16Complete

open private liftA_mem_swap_iff from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private g16_pauli_offdiag_blocks signed_probe_zero_of_opposite_fixed_columns
  SignedProbePacket SignedProbePacket.mk SignedProbePacket.wire SignedProbePacket.outputs
  probe_packet_of_split_or_local probe_packets_disjoint probe_packet_contraction from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Close
open private whole_siteB_transport transport_siteB_component monomial_support_transport from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Master
open private g16_label_has_neighbor from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Complete

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "M" => Qubit × B
local notation "QMat" => CMatrix Qubit Qubit
local notation "Gate" => CMatrix (Qubit × M) (Qubit × M)
local notation "PMat" => CMatrix Path Path
local notation:max "Wproj " S:arg => ((1 : PMat) ⊗ₖ mediatorSupportProj S)

section AllLarge

variable (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
variable (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
  (∀ i, X i i = 0) ∧ (H * X).trace = 0)
variable (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
variable (hLarge : ∀ c : GraphComp H hH, 3 ≤ (compSet H hH c).card)
variable (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
variable (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
variable (hSliceB : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)

include hDiag hNe hKern hSlice hr hLarge hg hG in
/-- If one column is split, every column is split in the all-large G16 context.
A local column would allow either input Bob bit at its output label, so it
can be matched to the bit of a neighboring output label. -/
theorem r3_g16_split_set_full
    (b : Gate) (hb : localLiftB b ∈ ctx.G) (S : Set M) (hSp : IsR3SplitOrLocal b S)
    (hS : S.Nonempty) : S = Set.univ := by
  obtain ⟨i, hi⟩ := hS
  obtain ⟨j, a, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hi₀, hi₁, hj₀, hj₁⟩ := hSp.2 i hi
  have hiCol (r s : Qubit) (k : M) (hs : s ≠ a) : b (s,k) (r,i) = 0 := by
    fin_cases r
    · simp [hi₀, hs]
    · simp [hi₁, hs]
  have hjCol (r s : Qubit) (k : M) (hs : s ≠ 1 - a) : b (s,k) (r,j) = 0 := by
    fin_cases r
    · simp [hj₀, hs]
    · simp [hj₁, hs]
  have hNeighbor := g16_label_has_neighbor H hH hLarge
  obtain ⟨i', hei⟩ := hNeighbor i
  obtain ⟨j', hej⟩ := hNeighbor j
  have hZero := signed_probe_zero_of_opposite_fixed_columns ctx H hDiag hNe hKern
    g b hg hb i i' j j' hei hej a hiCol hjCol
  obtain ⟨P, k, hk, hPauli⟩ := g16_pauli_offdiag_blocks ctx H hH hDiag hNe hKern hSlice g hg hG
  have hUnit := localLiftA_unitary_right b (ctx.swap.hG_unit _
    ((liftA_mem_swap_iff ctx b).mpr hb)).2
  have hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix) := by
    change 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 (swapPathMatrix ctx.ω.matrix))
    rwa [finrank_sliceSubspaceA_r3_swap]
  let σ := reducedA_r3 ctx.swap.ω.matrix
  have hnz (r : Qubit) : σ r r ≠ 0 := by
    let v : Qubit → ℂ := fun x => if x = r then 1 else 0
    have hv : v ≠ 0 := by intro h; have hh := congrFun h r; simp [v] at hh
    have hp := reducedA_r3_posDef_of_finrank_ge2 ctx.swap.ω hrB v hv
    intro hz
    change 0 < (star v ⬝ᵥ σ.mulVec v).re at hp
    simp [v, dotProduct, Matrix.mulVec, mul_ite, ite_mul, hz] at hp
  apply Set.eq_univ_of_forall
  intro t
  by_contra ht
  obtain ⟨x, V, hV, hVr, hCols⟩ := hSp.1 t ht
  obtain ⟨y, hxy⟩ := hNeighbor x
  let C := (probe_packet_of_split_or_local b S hSp hUnit y).some
  let r := SignedProbePacket.wire C
  have hVne : ∃ a, V a r ≠ 0 := by
    by_contra! h
    have he := congrFun (congrFun hV r) r
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, h] at he
  let A : SignedProbePacket b x := by
    refine SignedProbePacket.mk {t} {x} r (fun _ a => star (V a r)) (by simp) (by simp)
      ?_ ?_ ?_ ?_ ?_
    · intro z hz a s k hk
      obtain rfl := Finset.mem_singleton.mp hz
      simp [hCols, (show k ≠ x by simpa using hk)]
    · intro k hk a s z hz
      have he := Finset.mem_singleton.mp hk
      subst k
      exact (r3_3B2_g_row_sat b hUnit S hSp).1 t ht x V hVr hCols a s z (by simpa using hz)
    · intro z hz
      obtain rfl := Finset.mem_singleton.mp hz
      obtain ⟨a,ha⟩ := hVne
      exact ⟨a,by simpa [hCols] using ha⟩
    · intro z hz a k hk
      obtain rfl := Finset.mem_singleton.mp hz
      simp [hCols, hk]
    · intro s k
      rw [Finset.sum_singleton]
      by_cases hk : k = x
      · have he := congrFun (congrFun hV r) s
        simpa [hCols, hk, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
          eq_comm] using he
      · simp [hCols, hk]
  have hxy' : x ≠ y := fun h => hxy (h ▸ hDiag x)
  obtain ⟨hI, hO⟩ := probe_packets_disjoint b hUnit x y A C (.inl ⟨hxy',rfl⟩)
  have hAt (i : M) (hi : i ∈ SignedProbePacket.outputs A) (j : M) (hj : j ∈ SignedProbePacket.outputs C) :
      ∀ a b, (gᴴ * (P ⊗ₖ (1 : CMatrix M M)) * g) (a,i) (b,j) =
        (1 : QMat) a b * (k * H i j) :=
    hPauli i j (hNeighbor i) (fun h => Finset.disjoint_left.mp hO hi (h ▸ hj))
  have h := probe_packet_contraction ctx g b H P k x y A C hI hAt (hZero P)
  change (k * H x y) * σ r r = 0 at h
  exact mul_ne_zero (mul_ne_zero hk hxy) (hnz r) h

omit [Fintype B] [Nonempty B] in
private def adjointSplitPacketChart {b : Gate} {Packet : Type} (chart : SplitPacketChart b Packet) :
    SplitPacketChart bᴴ Packet where
  input := chart.output
  output := chart.input
  weight p a r := star (chart.weight p r a)
  weight_ne p a r := by simpa using chart.weight_ne p r a
  column := by
    intro p a r v j
    obtain ⟨⟨q,s⟩,rfl⟩ := chart.input.surjective j
    simp only [Matrix.conjTranspose_apply, chart.column, apply_ite star, star_zero,
      EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    by_cases h : q = p ∧ s = r ∧ v = a
    · rcases h with ⟨rfl,rfl,rfl⟩
      simp
    · have h₁ : ¬ (r = s ∧ (p = q ∧ a = v)) := by
        rintro ⟨hr,hq,hv⟩
        exact h ⟨hq.symm,hr.symm,hv.symm⟩
      have h₂ : ¬ (v = a ∧ (q = p ∧ s = r)) := by
        rintro ⟨hv,hq,hr⟩
        exact h ⟨hq,hr,hv⟩
      simp [h₁,h₂]

omit [Fintype B] [Nonempty B] in
private theorem chart_input_cannot_be_local {b : Gate} {Packet : Type}
    (chart : SplitPacketChart b Packet) (i j : M) (V : QMat)
    (hCol : ∀ a k r, b (a,k) (r,i) = if k = j then V a r else 0) : False := by
  obtain ⟨⟨p,e⟩,rfl⟩ := chart.input.surjective i
  have he (r : Qubit) : chart.output (p,r) = j := by
    by_contra hn
    have hz := hCol e (chart.output (p,r)) r
    rw [if_neg hn, chart.column, if_pos ⟨rfl,rfl⟩] at hz
    exact chart.weight_ne p e r hz
  have hn : (0 : Qubit) = 1 := congrArg Prod.snd (chart.output.injective ((he 0).trans (he 1).symm))
  exact zero_ne_one hn

include hDiag hNe hKern hSlice hr hLarge hg hG hSliceB in
/-- A fully split letter has proper phase-graph colorings in both chart directions. -/
theorem r3_g16_adjoint_chart_proper
    (b : Gate) (hb : localLiftB b ∈ ctx.G)
    (hSp : IsR3SplitOrLocal b Set.univ) {Packet : Type} (chart : SplitPacketChart b Packet) :
    (∀ i j, H i j ≠ 0 → (chart.input.symm i).2 ≠ (chart.input.symm j).2) ∧
    (∀ i j, H i j ≠ 0 → (chart.output.symm i).2 ≠ (chart.output.symm j).2) := by
  have hb' : localLiftB bᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftB_conjTranspose]
    exact ctx.hG_adj _ hb
  let c := compOf H hH (0, Classical.choice ‹Nonempty B›)
  obtain ⟨S, hS⟩ := r3_ge3_g16A_siteB_split_or_local ctx H hH hDiag hNe hKern hSlice hSliceB
    c (hLarge c) hr ⟨g,hg,hG⟩ bᴴ hb'
  have hFull : S = Set.univ := Set.eq_univ_of_forall fun i => by
    by_contra hi
    obtain ⟨j,V,_,_,hCols⟩ := hS.1 i hi
    exact chart_input_cannot_be_local (adjointSplitPacketChart chart) i j V hCols
  rw [hFull] at hS
  exact ⟨r3_g16_full_split_output_proper ctx H hH hDiag hNe hKern hSlice hr hLarge
    g hg hG bᴴ hb' hS (adjointSplitPacketChart chart),
    r3_g16_full_split_output_proper ctx H hH hDiag hNe hKern hSlice hr hLarge g hg hG b hb hSp chart⟩

include hDiag hNe hKern hSlice hg hG in
/-- The local alternative supplies whole-component transport. -/
theorem r3_g16_localB_component_transport
    (b : Gate) (hb : localLiftB b ∈ ctx.G)
    (hLocal : IsR3SplitOrLocal b ∅) (c : GraphComp H hH) :
    ∃ d : GraphComp H hH, localLiftB b * (Wproj (compSet H hH c)) * (localLiftB b)ᴴ =
      Wproj (compSet H hH d) := by
  obtain ⟨d, π, V, hCols, hSet⟩ := transport_siteB_component ctx H hH hDiag hNe
    hKern hSlice g hg hG b hb hLocal c
  have hUnit := localLiftA_unitary_right b
    (ctx.swap.hG_unit _ ((liftA_mem_swap_iff ctx b).mpr hb)).2
  refine ⟨d, whole_siteB_transport b _ _ ?_⟩
  rw [← hSet]
  exact monomial_support_transport b hUnit π V hCols _

include hDiag hNe hKern hSlice hr hLarge hg hG hSliceB in
/-- The nonlocal Bob alternative is a fully split chart with both signed
Alice sandwiches diagonal on the off-diagonal mediator units. -/
theorem r3_g16_equatorialB_local_or_full_split
    (b : Gate) (hb : localLiftB b ∈ ctx.G) :
    IsR3SplitOrLocal b ∅ ∨
      IsR3SplitOrLocal b Set.univ ∧
        ∃ (Packet : Type) (chart : SplitPacketChart b Packet),
          (∀ i j, H i j ≠ 0 → (chart.input.symm i).2 ≠ (chart.input.symm j).2) ∧
          (∀ i j, H i j ≠ 0 → (chart.output.symm i).2 ≠ (chart.output.symm j).2) ∧
          (∀ a : Gate, localLiftA a ∈ ctx.G →
            let W := (localLiftB b)ᴴ * localLiftA a * localLiftB b
            ∀ i j, i ≠ j →
              partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * Wᴴ) = 0 ∧
              ∀ k, (compressedEffect ctx.ω.matrix W k * Matrix.single i j 1).trace = 0) := by
  let c := compOf H hH (0, Classical.choice ‹Nonempty B›)
  obtain ⟨S, hS⟩ := r3_ge3_g16A_siteB_split_or_local ctx H hH hDiag hNe hKern hSlice hSliceB
    c (hLarge c) hr ⟨g,hg,hG⟩ b hb
  by_cases h : S = ∅
  · exact Or.inl (h ▸ hS)
  · have hFull := r3_g16_split_set_full ctx H hH hDiag hNe hKern hSlice hr hLarge
      g hg hG b hb S hS (Set.nonempty_iff_ne_empty.mpr h)
    rw [hFull] at hS
    have hUnit := (localLiftA_unitary_left b (ctx.swap.hG_unit _
      ((liftA_mem_swap_iff ctx b).mpr hb)).1)
    obtain ⟨Packet,⟨chart⟩⟩ := split_packet_chart_of_full_split b hUnit hS
    obtain ⟨hI, hO⟩ := r3_g16_adjoint_chart_proper ctx H hH hDiag hNe hKern hSlice hr hLarge
      g hg hG hSliceB b hb hS chart
    refine Or.inr ⟨hS, Packet, chart, hI, hO, ?_⟩
    intro a ha
    apply r3_bob_sandwich_diagonal_shadow ctx H hH hDiag hNe hKern a b ha hb
      (fun i => (chart.input.symm i).2) _ hI
    intro r k s i hi
    obtain ⟨⟨p,e⟩,rfl⟩ := chart.input.surjective i
    have hne : r ≠ e := by simpa using hi
    rw [chart.column, if_neg (fun h => hne h.1)]

end AllLarge

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Final
