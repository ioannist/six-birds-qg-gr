import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Close

/-! Signed probes and support transport for the large-component G16 branch. -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Uncond

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open SixBirdsQGGR.Verdict.HeadlineShadowGDecision
open SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumContext
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2GraphDispatch
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Repair
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3PureChoi
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Full
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2

open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Close

open private r3_gate_obs_in_L_complex r3_g16_comp_K_props r3_g16_Q_left3_aux
  r3_rank0_Sminus_point_A3_eq r3_g16_half_sector_le2_and_bell from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Full
open private weightedBusEffect
  liftA_mem_swap_iff diag_pauliZ_tensor_one wholeSupportProj_diag from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2

open private g16_pauli_offdiag_blocks signed_probe_zero_of_opposite_fixed_columns
  SignedProbePacket SignedProbePacket.inputs SignedProbePacket.outputs
  SignedProbePacket.wire SignedProbePacket.weight SignedProbePacket.mem_outputs
  SignedProbePacket.leaves SignedProbePacket.selects SignedProbePacket.width
  probe_packet_of_split_or_local probe_packets_disjoint
  localLiftB_pullback_on_disjoint_columns
  kronecker_support_diagonal exists_two_neighbors_in_large_component g16_forward_sign from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Close

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "M" => Qubit × B
local notation "Gate" => CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))

local notation "WholeGate" => CMatrix (Whole M) (Whole M)

/-- A population effect from the defining context detects every ordered graph edge. -/
theorem r3_g16_defining_population_hits_edges
    (ctx : QuantumContext B) (H : CMatrix M M) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (a b : M) (hab : H a b ≠ 0) :
    ∃ k, ∀ i j, H i j ≠ 0 → compressedEffect ctx.ω.matrix ctx.T k i j ≠ 0 := by
  have hab' : a ≠ b := fun h => hab (h ▸ hDiag b)
  have hNe : H ≠ 0 := fun h => hab (by rw [h]; rfl)
  have hk : ∃ k, compressedEffect ctx.ω.matrix ctx.T k a b ≠ 0 := by
    by_contra! h
    let X : CMatrix M M := Matrix.single b a 1
    have hIn : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
      refine ⟨fun k => ?_, fun c => ?_⟩
      · simpa [X, Matrix.trace_mul_single] using h k
      · simp [X, Matrix.trace_mul_single, orderProj, Matrix.diagonal_apply_ne _ hab']
    exact hab (by simpa [X, Matrix.trace_mul_single] using ((hKern X).mp hIn).2)
  obtain ⟨k, hk⟩ := hk
  obtain ⟨δ, c, hForm⟩ := compressedEffect_in_L_real ctx H hH hDiag hNe hKern ctx.T ctx.hT_mem k
  have hc : (c : ℂ) ≠ 0 := by
    intro h
    exact hk (by simp [hForm, h, Matrix.diagonal_apply_ne _ hab'])
  refine ⟨k, fun i j hij => ?_⟩
  have hne : i ≠ j := fun h => hij (h ▸ hDiag j)
  simpa [hForm, Matrix.diagonal_apply_ne _ hne] using mul_ne_zero hc hij

private theorem sum_rotate_three {α β γ : Type*}
    (s : Finset α) (t : Finset β) (u : Finset γ) (f : α → β → γ → ℂ) :
    (∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, f a b c) =
      ∑ b ∈ t, ∑ c ∈ u, ∑ a ∈ s, f a b c := by
  calc
    _ = ∑ b ∈ t, ∑ a ∈ s, ∑ c ∈ u, f a b c := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem sum_swap_pairs {α β γ δ : Type*}
    (s : Finset α) (t : Finset β) (u : Finset γ) (v : Finset δ)
    (f : α → β → γ → δ → ℂ) :
    (∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, ∑ d ∈ v, f a b c d) =
      ∑ c ∈ u, ∑ d ∈ v, ∑ a ∈ s, ∑ b ∈ t, f a b c d := by
  calc
    _ = ∑ a ∈ s, ∑ c ∈ u, ∑ d ∈ v, ∑ b ∈ t, f a b c d :=
      Finset.sum_congr rfl fun _ _ => sum_rotate_three _ _ _ _
    _ = _ := sum_rotate_three _ _ _ _

private theorem signed_probe_kernel_contraction
    (ctx : QuantumContext B) (g h : Gate) (P : CMatrix Qubit Qubit)
    (m n : M) (A : SignedProbePacket h m) (C : SignedProbePacket h n)
    (hInputs : Disjoint (SignedProbePacket.inputs A) (SignedProbePacket.inputs C))
    (hZero : ∀ (O : CMatrix Qubit Qubit) i j, i ≠ j →
      weightedBusEffect ctx.ω.matrix
        ((localLiftA g * localLiftB h)ᴴ * ((P ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)) *
          (localLiftA g * localLiftB h)) i j = 0) :
    ∑ a : Qubit, ∑ b : Qubit, ctx.ω.matrix (b, (SignedProbePacket.wire C)) (a, (SignedProbePacket.wire A)) *
      (gᴴ * (P ⊗ₖ (1 : CMatrix M M)) * g) (a, m) (b, n) = 0 := by
  let Q := gᴴ * (P ⊗ₖ (1 : CMatrix M M)) * g
  let R (s : M) (E : SignedProbePacket h s) : CMatrix ((SignedProbePacket.inputs E) × Qubit) (Qubit × (SignedProbePacket.outputs E)) :=
    fun i k => h (i.2, k.2.1) (k.1, i.1.1)
  let D : CMatrix (Qubit × (SignedProbePacket.outputs C)) (Qubit × (SignedProbePacket.outputs A)) :=
    fun l k => ∑ a : Qubit, ∑ b : Qubit, ctx.ω.matrix (b, l.1) (a, k.1) * Q (a, k.2) (b, l.2)
  let L (s : M) (E : SignedProbePacket h s) : CMatrix Unit ((SignedProbePacket.inputs E) × Qubit) :=
    fun _ i => (SignedProbePacket.weight E) i.1.1 i.2
  let pos (s : M) (E : SignedProbePacket h s) : Qubit × (SignedProbePacket.outputs E) :=
    ((SignedProbePacket.wire E), ⟨s, (SignedProbePacket.mem_outputs E)⟩)
  have hSelect (s : M) (E : SignedProbePacket h s) :
      L s E * R s E = Matrix.single () (pos s E) 1 := by
    ext ⟨⟩ ⟨b, k⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    dsimp only [L, R]
    rw [Finset.sum_coe_sort (SignedProbePacket.inputs E) (fun i => ∑ a : Qubit, (SignedProbePacket.weight E) i a * h (a, k.1) (b, i))]
    simpa [pos, Matrix.single_apply, Subtype.ext_iff, eq_comm] using (SignedProbePacket.selects E) b k.1
  have hRZero : R n C * D * (R m A)ᴴ = 0 := by
    ext ⟨j, v⟩ ⟨i, u⟩
    have hij : i.1 ≠ j.1 := fun e => Finset.disjoint_left.mp hInputs i.2 (e ▸ j.2)
    let O : CMatrix Qubit Qubit := Matrix.single u v 1
    let OB : WholeGate :=
      ((1 : CMatrix Qubit Qubit) ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)
    let Y := OB * localLiftA Q
    have hY : (localLiftA g)ᴴ * ((P ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)) * localLiftA g = Y := by
      have hFac : (P ⊗ₖ O) ⊗ₖ (1 : CMatrix M M) =
          OB * localLiftA (P ⊗ₖ (1 : CMatrix M M)) := by
        simp only [OB, localLiftA_kronecker, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul, Matrix.mul_one]
      have hc : (localLiftA g)ᴴ * OB = OB * (localLiftA g)ᴴ := by
        rw [HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
        exact localLiftA_comm_siteB gᴴ O
      simp only [Y, hFac, ← Matrix.mul_assoc, hc, ← HeadlineShadowGQFTExclusion.localLiftA_mul,
        Q, ← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    have hY' (k l : M) (a b a' b' : Qubit) :
        Y ((a, b), k) ((a', b'), l) = O b b' * Q (a, k) (a', l) := by
      rw [show Y = OB * localLiftA Q from rfl, Matrix.mul_apply, Fintype.sum_prod_type]
      simp [OB, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
        HeadlineShadowGQFTExclusion.localLiftA_apply]
    have he := hZero O i.1 j.1 hij
    have heq : (localLiftA g * localLiftB h)ᴴ * ((P ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)) *
        (localLiftA g * localLiftB h) = (localLiftB h)ᴴ * Y * localLiftB h := by
      rw [← hY]
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [heq] at he
    have hExpand : weightedBusEffect ctx.ω.matrix ((localLiftB h)ᴴ * Y * localLiftB h) i.1 j.1 =
        ∑ b' : Qubit, ∑ b : Qubit, ∑ k ∈ (SignedProbePacket.outputs A), ∑ l ∈ (SignedProbePacket.outputs C),
          h (v, l) (b', j.1) *
            (∑ a : Qubit, ∑ a' : Qubit, ctx.ω.matrix (a', b') (a, b) * Q (a, k) (a', l)) *
            star (h (u, k) (b, i.1)) := by
      simp only [weightedBusEffect, Fintype.sum_prod_type]
      simp_rw [localLiftB_pullback_on_disjoint_columns h Y i.1 j.1 (SignedProbePacket.outputs A) (SignedProbePacket.outputs C)
        ((SignedProbePacket.leaves A) i.1 i.2) ((SignedProbePacket.leaves C) j.1 j.2), hY']
      simp only [O, Matrix.single_apply]
      simp_rw [Finset.mul_sum]
      have hEntry (a' b' a b : Qubit) :
          ∑ k ∈ (SignedProbePacket.outputs A), ∑ x : Qubit, ∑ l ∈ (SignedProbePacket.outputs C), ∑ y : Qubit,
            ctx.ω.matrix (a', b') (a, b) *
              (star (h (x, k) (b, i.1)) *
                ((if u = x ∧ v = y then 1 else 0) * Q (a, k) (a', l) *
                  h (y, l) (b', j.1))) =
          ∑ k ∈ (SignedProbePacket.outputs A), ∑ l ∈ (SignedProbePacket.outputs C),
            h (v, l) (b', j.1) * (ctx.ω.matrix (a', b') (a, b) * Q (a, k) (a', l)) *
              star (h (u, k) (b, i.1)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single u]
        · refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_eq_single v]
          · simp only [and_self, if_true, one_mul]
            ring
          · intro y _ hy
            simp [Ne.symm hy]
          · simp
        · intro x _ hx
          simp [Ne.symm hx]
        · simp
      -- Rearrange the finite contractions so the selector acts before the matter trace.
      simp_rw [hEntry, Finset.sum_mul]
      let term (a' b' a b : Qubit) (k l : M) :=
        h (v, l) (b', j.1) * (ctx.ω.matrix (a', b') (a, b) * Q (a, k) (a', l)) *
          star (h (u, k) (b, i.1))
      let I := SignedProbePacket.outputs A
      let J := SignedProbePacket.outputs C
      change (∑ a' : Qubit, ∑ b' : Qubit, ∑ a : Qubit, ∑ b : Qubit, ∑ k ∈ I, ∑ l ∈ J,
        term a' b' a b k l) = ∑ b' : Qubit, ∑ b : Qubit, ∑ k ∈ I, ∑ l ∈ J,
          ∑ a : Qubit, ∑ a' : Qubit, term a' b' a b k l
      calc
        _ = ∑ b' : Qubit, ∑ a' : Qubit, ∑ a : Qubit, ∑ b : Qubit, ∑ k ∈ I, ∑ l ∈ J,
            term a' b' a b k l := Finset.sum_comm
        _ = ∑ b' : Qubit, ∑ b : Qubit, ∑ a' : Qubit, ∑ a : Qubit, ∑ k ∈ I, ∑ l ∈ J,
            term a' b' a b k l :=
          Finset.sum_congr rfl fun _ _ => (sum_rotate_three _ _ _ _).symm
        _ = ∑ b' : Qubit, ∑ b : Qubit, ∑ k ∈ I, ∑ l ∈ J, ∑ a' : Qubit, ∑ a : Qubit,
            term a' b' a b k l :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => sum_swap_pairs _ _ _ _ _
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hExpand] at he
    change (R n C * D * (R m A)ᴴ) (j, v) (i, u) = 0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, R, D,
      Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
    rw [Finset.sum_comm (s := Finset.univ (α := Qubit))
      (t := Finset.univ (α := SignedProbePacket.outputs A))]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Qubit))
      (t := Finset.univ (α := SignedProbePacket.outputs C))]
    let f (b' b : Qubit) (k l : M) : ℂ :=
      ∑ a : Qubit, ∑ a' : Qubit,
        h (v, l) (b', j.1) * (ctx.ω.matrix (a', b') (a, b) * Q (a, k) (a', l)) *
          star (h (u, k) (b, i.1))
    change (∑ k : SignedProbePacket.outputs A, ∑ l : SignedProbePacket.outputs C,
      ∑ b : Qubit, ∑ b' : Qubit, f b' b k l) = 0
    calc
      _ = ∑ b' : Qubit, ∑ b : Qubit, ∑ k : SignedProbePacket.outputs A,
          ∑ l : SignedProbePacket.outputs C, f b' b k l := by
        exact (sum_swap_pairs _ _ _ _ _).trans Finset.sum_comm
      _ = 0 := by
        have hEffect : (∑ b' : Qubit, ∑ b : Qubit, ∑ k ∈ SignedProbePacket.outputs A,
            ∑ l ∈ SignedProbePacket.outputs C, f b' b k l) = 0 := by
          simpa only [f, Finset.mul_sum, Finset.sum_mul] using he
        refine (Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun b _ => ?_).trans hEffect
        rw [Finset.sum_coe_sort (SignedProbePacket.outputs A)
          (fun k => ∑ l : SignedProbePacket.outputs C, f b' b k l)]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_coe_sort (SignedProbePacket.outputs C) _
  have hR := congrArg (fun X => L n C * X * (L m A)ᴴ) hRZero
  have hContract : (L n C * R n C) * D * (L m A * R m A)ᴴ = 0 := by
    simpa only [Matrix.mul_assoc, Matrix.mul_zero, Matrix.zero_mul, Matrix.conjTranspose_mul] using hR
  rw [hSelect, hSelect] at hContract
  have hh := congrFun (congrFun hContract ()) ()
  simpa [Matrix.conjTranspose_single, Matrix.single_mul_mul_single, D, pos, Q] using hh

/-- The opposite-wire probe excludes a split pair with two nonisolated input
labels. Its output packets may include isolated spectators. -/
theorem r3_ge3_g16_siteB_no_two_nonisolated_split_inputs
    (ctx : QuantumContext B) (H : CMatrix M M) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix))
    (g h : Gate) (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (hG16 : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (S : Set M) (hSp : IsR3SplitOrLocal h S)
    (hDetect : (∃ i j k : M, H i j ≠ 0 ∧ H i k ≠ 0 ∧ H j k ≠ 0) ∨
      ((∀ a b : Qubit, reducedA_r3 ctx.swap.ω.matrix a b ≠ 0) ∧
        ∃ c : GraphComp H hH, 3 ≤ (compSet H hH c).card))
    (i i' j j' : M) (hi' : H i i' ≠ 0) (hj' : H j j' ≠ 0) (c : Qubit)
    (hiCol : ∀ a b k, b ≠ c → h (b, k) (a, i) = 0)
    (hjCol : ∀ a b k, b ≠ 1 - c → h (b, k) (a, j) = 0) : False := by
  have hZero := signed_probe_zero_of_opposite_fixed_columns ctx H hDiag hNe hKern g h hg hh
    i i' j j' hi' hj' c hiCol hjCol
  obtain ⟨P, κ, hκ, hAt⟩ := g16_pauli_offdiag_blocks ctx H hH hDiag hNe hKern hSlice g hg hG16
  let σ := reducedA_r3 ctx.swap.ω.matrix
  have hhR := localLiftA_unitary_right h (ctx.swap.hG_unit _ ((liftA_mem_swap_iff ctx h).mpr hh)).2
  let packet (m : M) := (probe_packet_of_split_or_local h S hSp hhR m).some
  let wire (m : M) := SignedProbePacket.wire (packet m)
  have hKill (m n : M)
      (hSep : (m ≠ n ∧ wire m = wire n) ∨ n ∉ SignedProbePacket.outputs (packet m))
      (hHmn : H m n ≠ 0) (hσ : σ (wire n) (wire m) ≠ 0) : False := by
    have hmm : m ≠ n := fun e => hHmn (e ▸ hDiag m)
    obtain ⟨hDisj, _⟩ := probe_packets_disjoint h hhR m n (packet m) (packet n) hSep
    have he := signed_probe_kernel_contraction ctx g h P m n (packet m) (packet n) hDisj (hZero P)
    simp_rw [hAt m n ⟨n, hHmn⟩ hmm, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero] at he
    have hσzero : σ (wire n) (wire m) * (κ * H m n) = 0 := by
      change (∑ a : Qubit, ctx.ω.matrix (a, wire n) (a, wire m)) * (κ * H m n) = 0
      simpa [← Finset.sum_mul] using he
    exact mul_ne_zero hσ (mul_ne_zero hκ hHmn) hσzero
  rcases hDetect with ⟨x, y, z, hxy, hxz, hyz⟩ | ⟨hAll, d, hd⟩
  · have hDiagPos (a : Qubit) : σ a a ≠ 0 := by
      let v : Qubit → ℂ := fun i => if i = a then 1 else 0
      have hv : v ≠ 0 := by
        intro he
        have he' := congrFun he a
        simp [v] at he'
      have hp := reducedA_r3_posDef_of_finrank_ge2 ctx.swap.ω hrB v hv
      intro hZ
      change 0 < (star v ⬝ᵥ σ.mulVec v).re at hp
      simp [v, dotProduct, Matrix.mulVec, mul_ite, ite_mul, hZ] at hp
    have hSame (a b : M) (he : H a b ≠ 0) (hw : wire a = wire b) : False :=
      hKill a b (.inl ⟨fun e => he (e ▸ hDiag a), hw⟩) he (by rw [← hw]; exact hDiagPos _)
    have hColors (a b c : Qubit) : a = b ∨ a = c ∨ b = c := by
      fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
    rcases hColors (wire x) (wire y) (wire z) with h | h | h
    · exact hSame x y hxy h
    · exact hSame x z hxz h
    · exact hSame y z hyz h
  · obtain ⟨x, _, y, z, hxy, hxz, hyz, hHy, hHz⟩ :=
      exists_two_neighbors_in_large_component H hH d hd
    let O := SignedProbePacket.outputs (packet x)
    by_cases hy : y ∈ O
    · have hz : z ∉ O := by
        intro h
        have hx : x ∈ O := SignedProbePacket.mem_outputs (packet x)
        have hSub : ({x, y, z} : Finset M) ⊆ O := by
          simp [Finset.insert_subset, hx, hy, h]
        have hCard := Finset.card_le_card hSub
        have h₃ : ({x, y, z} : Finset M).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
        rw [h₃] at hCard
        have hWidth : O.card ≤ 2 := SignedProbePacket.width (packet x)
        omega
      exact hKill x z (.inr hz) hHz (hAll _ _)
    · exact hKill x y (.inr hy) hHy (hAll _ _)


section SaturatedSign

variable (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
variable (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X : CMatrix (Qubit × B) (Qubit × B),
  InQuantumShadowKernel (B := B) ctx.ω.matrix ctx.T X ↔
    (∀ i, X i i = 0) ∧ Matrix.trace (H * X : CMatrix (Qubit × B) (Qubit × B)) = 0)
variable (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
variable (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)

local notation "Qproj" => fun (S : Finset M) =>
  (1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj S
local notation "Zgate" => pauliZ ⊗ₖ (1 : CMatrix M M)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem neg_kronecker_left (U : CMatrix Qubit Qubit) (V : CMatrix M M) :
    (-U) ⊗ₖ V = -(U ⊗ₖ V) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp [Matrix.kroneckerMap_apply]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem neg_kronecker_right (U : CMatrix Qubit Qubit) (V : CMatrix M M) :
    U ⊗ₖ (-V) = -(U ⊗ₖ V) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp [Matrix.kroneckerMap_apply]

include hr c hc in
private theorem g16_axis_from_component
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (v₁ v₂ v₃ : Fin 3 → ℝ) (hon : IsOrientedONB v₁ v₂ v₃) :
    let F := (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1
    ∀ (_hc₁ : F.cK v₁ = 0) (_hc₂ : F.cK v₂ = 0) (_hb : ∀ v, F.b v = 0)
    (_hc₃ : F.cK v₃ ≠ 0)
    (_hnoniso : ∀ (d : GraphComp H hH) i j, compOf H hH i = d → compOf H hH j = d →
      H i j ≠ 0 → ∀ k, compOf H hH k = d → F.DK v₁ k = 0 ∧ F.DK v₂ k = 0)
    (_hlarge : ∀ (d : GraphComp H hH), 3 ≤ (compSet H hH d).card →
      ∀ i, compOf H hH i = d → F.DB v₃ i = 0 ∧ F.A v₃ i i = F.E v₃ i i),
    pauliVec v₃ = pauliZ ∨ pauliVec v₃ = -pauliZ := by
  intro F hc₁ hc₂ hb hc₃ hnoniso hlarge
  have hG : IsR3G16Gate F := ⟨v₁, v₂, v₃, hon, hc₁, hc₂, hb, hc₃, hnoniso, hlarge⟩
  obtain ⟨i, hi, j, _, hij, _, _, he, _⟩ := exists_two_neighbors_in_large_component H hH c hc
  have hic := (Finset.mem_filter.mp hi).2
  have hjc := ((compOf_eq_iff H hH i j).mpr (Relation.ReflTransGen.single ⟨hij, he⟩)).symm.trans hic
  have hL := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hR := localLiftA_unitary_right g (ctx.hG_unit _ hg).2
  let pkg := r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg
  obtain ⟨_, _, _, _, hKP, hPK, _, hleft, hright, _⟩ :=
    r3_g16_comp_K_props H hH hDiag g hL hR F pkg.2.1 pkg.2.2.1 pkg.2.2.2
      v₁ v₂ v₃ hon hc₁ hc₂ hb hc₃ c hc (hnoniso c i j hic hjc he) (hlarge c hc)
  obtain ⟨_, _, _, _, _, _, T, J, _, _, _, _, _, hT, _, _, _, _, _, _, _, _, _,
    _, hJsq, _, _, hX, _⟩ := r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c hc g hg hG
  let P : CMatrix M M := Matrix.diagonal (fun i => if compOf H hH i = c then 1 else 0)
  let K : CMatrix M M := fun i j => if compOf H hH i = c ∧ compOf H hH j = c then F.A v₃ i j else 0
  let X := pauliX ⊗ₖ P
  let V := pauliVec v₃ ⊗ₖ (1 : CMatrix M M)
  have hLP : ((1 : CMatrix Qubit Qubit) ⊗ₖ P) * (gᴴ * V * g) =
      (1 : CMatrix Qubit Qubit) ⊗ₖ K := hleft
  have hRP : (gᴴ * V * g) * ((1 : CMatrix Qubit Qubit) ⊗ₖ P) =
      (1 : CMatrix Qubit Qubit) ⊗ₖ K := hright
  have hComm : (gᴴ * V * g) * X = X * (gᴴ * V * g) := by
    have hX₁ : X = ((1 : CMatrix Qubit Qubit) ⊗ₖ P) * (pauliX ⊗ₖ (1 : CMatrix M M)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    have hX₂ : X = (pauliX ⊗ₖ (1 : CMatrix M M)) * ((1 : CMatrix Qubit Qubit) ⊗ₖ P) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    calc
      _ = ((gᴴ * V * g) * ((1 : CMatrix Qubit Qubit) ⊗ₖ P)) *
          (pauliX ⊗ₖ (1 : CMatrix M M)) := by simp only [hX₁, Matrix.mul_assoc]
      _ = pauliX ⊗ₖ K := by rw [hRP, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      _ = (pauliX ⊗ₖ (1 : CMatrix M M)) * (((1 : CMatrix Qubit Qubit) ⊗ₖ P) *
          (gᴴ * V * g)) := by rw [hLP, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      _ = _ := by rw [← Matrix.mul_assoc, ← hX₂]
  have hConj : V * (g * X * gᴴ) = (g * X * gᴴ) * V := by
    have heq := congrArg (fun Q => g * Q * gᴴ) hComm
    calc
      _ = g * ((gᴴ * V * g) * X) * gᴴ := by
        simp only [← Matrix.mul_assoc, hR, Matrix.one_mul]
      _ = g * (X * (gᴴ * V * g)) * gᴴ := heq
      _ = _ := by simp only [Matrix.mul_assoc, hR, Matrix.mul_one]
  change g * X * gᴴ = pauliZ ⊗ₖ J at hX
  rw [hX, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one] at hConj
  have hJn : J ≠ 0 := by
    intro heq
    obtain ⟨m, hm⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    have he := congrFun (congrFun hJsq m) m
    simp [heq, hm] at he
  obtain ⟨m, n, hm⟩ : ∃ m n, J m n ≠ 0 := by
    by_contra! h
    exact hJn (Matrix.ext h)
  have hComm' : pauliVec v₃ * pauliZ = pauliZ * pauliVec v₃ := by
    ext a b
    apply mul_right_cancel₀ hm
    exact congrFun (congrFun hConj (a, m)) (b, n)
  have hOff := congrFun (congrFun hComm' 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, pauliVec, pauliZ, pauliX, pauliY] at hOff
  have hr0 := congrArg Complex.re hOff
  have hr1 := congrArg Complex.im hOff
  simp only [Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_add, sub_zero, mul_one, add_zero] at hr0 hr1
  have hx : v₃ 0 = 0 := by linarith
  have hy : v₃ 1 = 0 := by linarith
  have hz : v₃ 2 ^ 2 = 1 := by
    have he := hon.2.2.1
    simp [vec3Dot, hx, hy, pow_two] at he ⊢
    exact he
  rcases (sq_eq_one_iff.mp hz) with h | h
  · left
    simp [pauliVec, hx, hy, h]
  · right
    simp [pauliVec, hx, hy, h]


omit [DecidableEq B] [Nonempty B] in
private theorem graph_sign_normalization_unique
    (Q P : CMatrix M M) (hP : P ≠ 0) (x y : ℝ)
    (hx : (((x / 2 : ℝ) : ℂ) • Q) * (((x / 2 : ℝ) : ℂ) • Q) = P)
    (hy : (((y / 2 : ℝ) : ℂ) • Q) * (((y / 2 : ℝ) : ℂ) • Q) = P) :
    |x| = |y| := by
  have hQ : Q * Q ≠ 0 := by
    intro hz
    apply hP
    rw [Matrix.smul_mul, Matrix.mul_smul, hz, smul_zero, smul_zero] at hx
    exact hx.symm
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul] at hx hy
  obtain ⟨i, j, hj⟩ : ∃ i j, (Q * Q) i j ≠ 0 := by
    by_contra! hf
    exact hQ (Matrix.ext hf)
  have hd := congrFun (congrFun (hx.trans hy.symm) i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hd
  have h := mul_right_cancel₀ hj hd
  have hn : (x / 2) * (x / 2) = (y / 2) * (y / 2) := by exact_mod_cast h
  have hsq : x ^ 2 = y ^ 2 := by nlinarith
  exact (sq_eq_sq_iff_abs_eq_abs x y).mp hsq

local notation "P[" S "]" => (mediatorSupportProj S)
local notation "H[" S "]" => (mediatorSupportProj S * H * mediatorSupportProj S)

include hr c hc in
/-- A G16 gate reads the same normalized graph sign on any closed supported
set on which the restricted sign squares to the coordinate projector. -/
theorem r3_ge3_g16Z_on_saturated_support
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (S : Finset M) (θ : ℝ)
    (hS : ∀ i ∈ S, ∃ j ∈ S, H i j ≠ 0)
    (hClosed : ∀ i ∈ S, ∀ j ∉ S, H i j = 0)
    (hSrc : (((θ / 2 : ℝ) : ℂ) • H[compSet H hH c]) *
      (((θ / 2 : ℝ) : ℂ) • H[compSet H hH c]) = P[compSet H hH c])
    (hSq : (((θ / 2 : ℝ) : ℂ) • H[S]) * (((θ / 2 : ℝ) : ℂ) • H[S]) = P[S]) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      (Qproj S) * (gᴴ * Zgate * g) =
        ε • ((1 : CMatrix Qubit Qubit) ⊗ₖ (((θ / 2 : ℝ) : ℂ) • H[S])) := by
  obtain ⟨_, _, z, _, e, _, _, _, _, _, _, he, _, _, _, _, hKSq, _, _, hZleft, _, _, _, _, _, _, _, _⟩ :=
    r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c hc g hg hG
  let pkg := r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg
  let F := pkg.1
  obtain ⟨v₁, v₂, v₃, hon, h₁, h₂, hB, h₃, hNoniso, hLarge⟩ := hG
  have hAxis := g16_axis_from_component ctx H hH hDiag hNe hKern hSlice hr c hc g hg
    v₁ v₂ v₃ hon h₁ h₂ hB h₃ hNoniso hLarge
  let I := compSet H hH c
  have hPc : Matrix.diagonal (fun i => if compOf H hH i = c then (1 : ℂ) else 0) = P[I] := by
    simp [mediatorSupportProj, I, compSet]
  have hKc :
      (fun i j => if compOf H hH i = c ∧ compOf H hH j = c then ((z / 2 : ℝ) : ℂ) * H i j else 0) =
        ((z / 2 : ℝ) : ℂ) • H[I] := by
    ext i j
    by_cases hi : compOf H hH i = c <;> by_cases hj : compOf H hH j = c <;>
      simp [I, compSet, mediatorSupportProj, hi, hj, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [hKc, hPc] at hKSq hZleft
  have hPne : P[I] ≠ 0 := by
    obtain ⟨i, hi⟩ := compSet_nonempty H hH c
    intro hz
    have h := congrFun (congrFun hz i) i
    simp [mediatorSupportProj, hi, I] at h
  have hzθ : |z| = |θ| := graph_sign_normalization_unique H[I] P[I] hPne z θ hKSq hSrc
  obtain ⟨i, hi, j, _, hij, _, _, hEdge, _⟩ := exists_two_neighbors_in_large_component H hH c hc
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := ((compOf_eq_iff H hH i j).mpr (Relation.ReflTransGen.single ⟨hij, hEdge⟩)).symm.trans hi'
  have hAt := (r3_rank0_Sminus_point_A3_eq F v₁ v₂ v₃ hon h₁ h₂ (hB v₁) (hB v₂)
    h₃ i (hNoniso c i j hi' hj' hEdge i hi') j hij).1
  rw [pkg.2.1] at hAt
  have hZ := congrFun (congrFun hZleft (0, i)) (0, j)
  have hZ' : (gᴴ * Zgate * g) (0, i) (0, j) = (e : ℂ) * (((z / 2 : ℝ) : ℂ) * H i j) := by
    change (((1 : CMatrix Qubit Qubit) ⊗ₖ P[I]) * (gᴴ * Zgate * g)) (0, i) (0, j) =
      ((e : ℂ) • ((1 : CMatrix Qubit Qubit) ⊗ₖ (((z / 2 : ℝ) : ℂ) • H[I]))) (0, i) (0, j) at hZ
    rw [kronecker_support_diagonal, Matrix.diagonal_mul,
      if_pos (show i ∈ I from hi), one_mul] at hZ
    simpa [I, compSet, hi', hj', mediatorSupportProj, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.kroneckerMap_apply, smul_eq_mul] using hZ
  have hNorm : |F.cK v₃| = |z| := by
    rcases hAxis with h | h
    · rw [h, hZ'] at hAt
      have hEq : (e : ℂ) * ((z / 2 : ℝ) : ℂ) = ((F.cK v₃ / 2 : ℝ) : ℂ) :=
        mul_right_cancel₀ hEdge (by simpa only [mul_assoc] using hAt)
      have hrEq : e * (z / 2) = F.cK v₃ / 2 := by exact_mod_cast hEq
      rcases he with he | he <;> rw [he] at hrEq
      · have hz : F.cK v₃ = z := by linarith
        rw [hz]
      · have hz : F.cK v₃ = -z := by linarith
        simp [hz]
    · rw [h, neg_kronecker_left, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply, hZ'] at hAt
      have hEq : -(e : ℂ) * ((z / 2 : ℝ) : ℂ) = ((F.cK v₃ / 2 : ℝ) : ℂ) :=
        mul_right_cancel₀ hEdge (by simpa only [neg_mul, mul_assoc] using hAt)
      have hrEq : -e * (z / 2) = F.cK v₃ / 2 := by exact_mod_cast hEq
      rcases he with he | he <;> rw [he] at hrEq
      · have hz : F.cK v₃ = -z := by linarith
        simp [hz]
      · have hz : F.cK v₃ = z := by linarith
        rw [hz]
  let K (x : ℝ) : CMatrix M M := fun i j =>
    if i ∈ S ∧ j ∈ S then ((x / 2 : ℝ) : ℂ) * H i j else 0
  have hK (x : ℝ) : K x = ((x / 2 : ℝ) : ℂ) • H[S] := by
    ext i j
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp [K, mediatorSupportProj, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj]
  have hSq' : K θ * K θ = P[S] := by simpa only [hK] using hSq
  obtain ⟨_, hPull⟩ := r3_g16_Q_left3_aux H hH hDiag g
    (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
    (localLiftA_unitary_right g (ctx.hG_unit _ hg).2)
    F pkg.2.1 pkg.2.2.1 pkg.2.2.2 v₁ v₂ v₃ hon h₁ h₂ hB h₃ hNoniso
    θ (hNorm.trans hzθ) S hS hClosed hSq'
  change (Qproj S) * (gᴴ * (pauliVec v₃ ⊗ₖ (1 : CMatrix M M)) * g) =
    (1 : CMatrix Qubit Qubit) ⊗ₖ K (F.cK v₃) at hPull
  rw [hK] at hPull
  rcases abs_eq_abs.mp (hNorm.trans hzθ) with h | h <;> rw [h] at hPull
  · rcases hAxis with h | h
    · exact ⟨1, Or.inl rfl, by simpa [h] using hPull⟩
    · exact ⟨-1, Or.inr rfl, by
        simpa [h, neg_kronecker_left, Matrix.mul_neg, Matrix.neg_mul] using congrArg Neg.neg hPull⟩
  · rcases hAxis with h | h
    · exact ⟨-1, Or.inr rfl, by
        simpa [h, neg_div, neg_smul, neg_kronecker_right] using hPull⟩
    · exact ⟨1, Or.inl rfl, by
        simpa [h, neg_div, neg_smul, neg_kronecker_left, neg_kronecker_right,
          Matrix.mul_neg, Matrix.neg_mul] using congrArg Neg.neg hPull⟩


/-- A monomial B letter transports the entire normalized support and its
involution, including supports consisting of two separate edge components. -/
theorem r3_g16_monomial_siteB_transports_saturated_support
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix))
    (h : Gate) (hh : localLiftB h ∈ ctx.G)
    (π : M ≃ M) (U : M → CMatrix Qubit Qubit) (hU : ∀ i, (U i)ᴴ * U i = 1)
    (hCols : ∀ b' m' b m, h (b', m') (b, m) = if m' = π m then U m b' b else 0)
    (S : Finset M) (θ : ℂ)
    (hClosed : ∀ i ∈ S, ∀ j ∉ S, H i j = 0)
    (hSq : (θ • H[S]) * (θ • H[S]) = P[S]) :
    let T := S.map π.toEmbedding
    T.card = S.card ∧
    (∀ i ∈ T, ∀ j ∉ T, H i j = 0) ∧
    (θ • H[T]) * (θ • H[T]) = P[T] ∧
    h * (Qproj S) * hᴴ = Qproj T := by
  let T := S.map π.toEmbedding
  obtain ⟨hGraph, _⟩ := r3_g16_monomial_siteB_edge_law ctx H hH hDiag hNe hKern hSlice g h hg hh
    hG π U hU hCols
  obtain ⟨D, _, hDsq, hD⟩ := r3_g16_monomial_siteB_intertwines_restricted_sign
    ctx H hH hDiag hNe hKern hSlice hrB g h hg hh hG π U hU hCols
  have hRight := localLiftA_unitary_right h (ctx.swap.hG_unit _ ((liftA_mem_swap_iff ctx h).mpr hh)).2
  have hMap (i : M) : π i ∈ T ↔ i ∈ S := by
    simp [T, Finset.mem_map_equiv]
  have hPreserve : (Qproj T) * h = h * (Qproj S) := by
    change ((1 : CMatrix Qubit Qubit) ⊗ₖ P[T]) * h = h * ((1 : CMatrix Qubit Qubit) ⊗ₖ P[S])
    rw [kronecker_support_diagonal, kronecker_support_diagonal]
    ext ⟨b, j⟩ ⟨a, i⟩
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hj : j = π i
    · subst j
      by_cases hi : i ∈ S <;> simp [hMap, hi]
    · simp [hCols, hj]
  have hMove : h * (Qproj S) * hᴴ = Qproj T := by
    rw [← hPreserve, Matrix.mul_assoc, hRight, Matrix.mul_one]
  refine ⟨Finset.card_map _, ?_, ?_, hMove⟩
  · intro i hi j hj
    change i ∈ T at hi
    change j ∉ T at hj
    have hi' := (hMap (π.symm i)).mp (by rwa [π.apply_symm_apply])
    have hj' : π.symm j ∉ S := by
      intro hj₀
      have heq := (hMap (π.symm j)).mpr hj₀
      rw [π.apply_symm_apply] at heq
      exact hj heq
    by_contra he
    have he' : H (π (π.symm i)) (π (π.symm j)) ≠ 0 := by simpa using he
    exact (hGraph _ _).mp he' (hClosed _ hi' _ hj')
  · let L := (1 : CMatrix Qubit Qubit) ⊗ₖ (θ • H[S])
    let R := D ⊗ₖ (θ • H[T])
    have hInter : h * L = R * h := by
      simpa only [L, R, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul] using
        congrArg (θ • ·) (hD S)
    have hLSq : L * L = Qproj S := by
      rw [show L = (1 : CMatrix Qubit Qubit) ⊗ₖ (θ • H[S]) from rfl,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, hSq]
    have hRSq : R * R = (1 : CMatrix Qubit Qubit) ⊗ₖ ((θ • H[T]) * (θ • H[T])) := by
      rw [show R = D ⊗ₖ (θ • H[T]) from rfl, ← Matrix.mul_kronecker_mul, hDsq]
    have heq : (R * R) * h = h * (L * L) := by
      rw [Matrix.mul_assoc, ← hInter, ← Matrix.mul_assoc, ← hInter, Matrix.mul_assoc]
    have hFinish : R * R = Qproj T := by
      have he := congrArg (· * hᴴ) heq
      dsimp only at he
      rw [Matrix.mul_assoc (R * R), hRight, Matrix.mul_one, hLSq, hMove] at he
      exact he
    rw [hRSq] at hFinish
    ext i j
    simpa [Matrix.kroneckerMap_apply] using congrFun (congrFun hFinish (0, i)) (0, j)


include hr c hc in
/-- Class-D A letters have local columns on the original large component.
The argument applies even when the G16 output support is two edge components. -/
theorem r3_ge3_g16A_classD_local_on_large_input
    (g a : Gate) (hg : localLiftA g ∈ ctx.G) (ha : localLiftA a ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (S : Set M) (haS : IsR3SplitOrLocal a S) :
    ∀ i ∈ compSet H hH c, i ∉ S := by
  let k := g * a
  have hk : localLiftA k ∈ ctx.G := by
    rw [show k = g * a from rfl, ← HeadlineShadowGQFTExclusion.localLiftA_mul]
    exact ctx.hG_mul _ hg _ ha
  have hga : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  have haa : localLiftA aᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact ctx.hG_adj _ ha
  have hAU := localLiftA_unitary_left a (ctx.hG_unit _ ha).1
  have hAV := localLiftA_unitary_right a (ctx.hG_unit _ ha).2
  have hGU := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hKU := localLiftA_unitary_left k (ctx.hG_unit _ hk).1
  have hkG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice k hk).1 := by
    rcases r3_ge3_oneSite_dichotomy ctx hr H hH hDiag hNe hKern hSlice c hc k hk with hD | hG'
    · have hBack : k * aᴴ = g := by rw [show k = g * a from rfl, Matrix.mul_assoc, hAV, Matrix.mul_one]
      have hBackG : localLiftA (k * aᴴ) ∈ ctx.G := by rw [hBack]; exact hg
      have hTransfer (m : Gate) (hm : localLiftA m ∈ ctx.G) (he : m = g) :
          IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice m hm).1 := by
        subst m
        exact hG
      exact (r3_ge3_splitOrLocal_product_excludes_g16 ctx H hH hDiag hNe hKern hSlice hr c hc
        k aᴴ hk haa
        ⟨_, (r3_classD_to_splitOrLocal ctx H hH hDiag hNe hKern hSlice c hc k hk
          (fun v => (hD v).1) (fun v => (hD v).2)).1⟩
        (isR3SplitOrLocal_conjTranspose a S haS hAV) hBackG
        (hTransfer _ hBackG hBack)).elim
    · exact hG'
  obtain ⟨_, _, z, θ, _, e, T, _, _, _, hAbs, _, he, _, hT, hClosed, hSrc, hDst, hMove,
    _, _, hInv, _⟩ := r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c hc k hk hkG
  let I := compSet H hH c
  have hPc : Matrix.diagonal (fun i => if compOf H hH i = c then (1 : ℂ) else 0) = P[I] := by
    simp [mediatorSupportProj, I, compSet]
  have hKc :
      (fun i j => if compOf H hH i = c ∧ compOf H hH j = c then ((z / 2 : ℝ) : ℂ) * H i j else 0) =
        ((z / 2 : ℝ) : ℂ) • H[I] := by
    ext i j
    by_cases hi : compOf H hH i = c <;> by_cases hj : compOf H hH j = c <;>
      simp [I, compSet, mediatorSupportProj, hi, hj, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hKt :
      (Matrix.of fun i j => if i ∈ T ∧ j ∈ T then ((θ / 2 : ℝ) : ℂ) * H i j else 0) =
        ((θ / 2 : ℝ) : ℂ) • H[T] := by
    ext i j
    by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;>
      simp [mediatorSupportProj, hi, hj, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [hPc, hKc] at hSrc
  rw [hKt] at hDst hInv
  let K := (1 : CMatrix Qubit Qubit) ⊗ₖ (((θ / 2 : ℝ) : ℂ) • H[T])
  have hSrc' : (((θ / 2 : ℝ) : ℂ) • H[I]) * (((θ / 2 : ℝ) : ℂ) • H[I]) = P[I] := by
    rcases abs_eq_abs.mp hAbs.symm with h | h
    · simpa [h] using hSrc
    · simpa [h, neg_div, neg_smul] using hSrc
  obtain ⟨ε, hε, hPull⟩ := r3_ge3_g16Z_on_saturated_support ctx H hH hDiag hNe hKern hSlice hr c hc
    gᴴ hga (r3_g16_adj ctx hr H hH hDiag hNe hKern hSlice c hc g hg hG)
    T θ hT hClosed hSrc' hDst
  rw [Matrix.conjTranspose_conjTranspose] at hPull
  have hInv' : (Qproj T) * (k * Zgate * kᴴ) = (e : ℂ) • K := hInv
  have hee : (e : ℂ) * (e : ℂ) = 1 := by rcases he with he | he <;> norm_num [he]
  let r : ℂ := ε * (e : ℂ)
  have hRel : (Qproj T) * (g * Zgate * gᴴ) =
      r • ((Qproj T) * (k * Zgate * kᴴ)) := by
    have hScale : (ε * (e : ℂ)) * (e : ℂ) = ε := by rw [mul_assoc, hee, mul_one]
    dsimp only [r]
    rw [hPull, hInv', smul_smul, hScale]
  have hkMove : k * (Qproj I) * kᴴ = Qproj T := by
    rw [hPc] at hMove
    exact hMove
  have hkInter : kᴴ * (Qproj T) = (Qproj I) * kᴴ := by
    rw [← hkMove, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hKU, Matrix.one_mul]
  have hBack : gᴴ * k = a := by rw [show k = g * a from rfl, ← Matrix.mul_assoc, hGU, Matrix.one_mul]
  have hBack' : kᴴ * g = aᴴ := by
    simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hBack
  have hCompare : (Qproj I) * (aᴴ * Zgate * a) = r • ((Qproj I) * Zgate) := by
    calc
      _ = kᴴ * ((Qproj T) * (g * Zgate * gᴴ)) * k := by
        rw [← Matrix.mul_assoc kᴴ (Qproj T), hkInter]
        simp only [Matrix.mul_assoc, hBack]
        rw [← Matrix.mul_assoc kᴴ g, hBack']
      _ = r • (kᴴ * ((Qproj T) * (k * Zgate * kᴴ)) * k) := by
        simpa only [Matrix.smul_mul, Matrix.mul_smul] using
          congrArg (fun D : Gate => kᴴ * D * k) hRel
      _ = _ := by
        rw [← Matrix.mul_assoc kᴴ (Qproj T), hkInter]
        simp only [Matrix.mul_assoc, hKU, Matrix.mul_one]
        rw [← Matrix.mul_assoc kᴴ k, hKU, Matrix.one_mul]
  intro i hi hiS
  obtain ⟨_, d, m₀, m₁, f₀, f₁, _, _, _, _, _, _, _, _, _, _, h₀, h₁, _, _⟩ := haS.2 i hiS
  have hCol (b p : Qubit) (m : M) (hp : p ≠ d) : a (p, m) (b, i) = 0 := by
    fin_cases b
    · simp [h₀, hp]
    · simp [h₁, hp]
  have hEntry (b : Qubit) : (aᴴ * Zgate * a) (b, i) (b, i) = pauliZ d d := by
    rw [Matrix.mul_assoc, diag_pauliZ_tensor_one, Matrix.mul_apply]
    simp only [Matrix.diagonal_mul, Matrix.conjTranspose_apply]
    have hTerm (j : Qubit × M) :
        star (a j (b, i)) * (pauliZ j.1 j.1 * a j (b, i)) =
          pauliZ d d * (star (a j (b, i)) * a j (b, i)) := by
      rcases j with ⟨p, m⟩
      by_cases hp : p = d
      · subst p
        ring
      · simp [hCol b p m hp]
    simp_rw [hTerm, ← Finset.mul_sum, ← Matrix.conjTranspose_apply, ← Matrix.mul_apply, hAU,
      Matrix.one_apply_eq, mul_one]
  have hEq (b : Qubit) : pauliZ d d = r * pauliZ b b := by
    have hh := congrFun (congrFun hCompare (b, i)) (b, i)
    change (((1 : CMatrix Qubit Qubit) ⊗ₖ P[I]) * (aᴴ * Zgate * a)) (b, i) (b, i) =
      (r • (((1 : CMatrix Qubit Qubit) ⊗ₖ P[I]) * Zgate)) (b, i) (b, i) at hh
    rw [kronecker_support_diagonal, Matrix.diagonal_mul, if_pos (show i ∈ I from hi), one_mul, hEntry] at hh
    simpa [diag_pauliZ_tensor_one, Matrix.diagonal_mul, (show i ∈ I from hi), smul_eq_mul] using hh
  have hz := hEq 0
  have ho := hEq 1
  simp [pauliZ] at hz ho
  have hrne : r ≠ 0 := by
    rcases hε with hε | hε <;> rcases he with he | he <;> norm_num [r, hε, he]
  exact hrne (by linear_combination (ho - hz) / 2)


omit [Nonempty B] in
private theorem local_columns_transport_support (a : Gate) (hA : a * aᴴ = 1)
    (S : Set M) (hSp : IsR3SplitOrLocal a S)
    (I : Finset M) (hLocal : ∀ i ∈ I, i ∉ S) :
    ∃ T : Finset M, T.card = I.card ∧ a * (Qproj I) * aᴴ = Qproj T := by
  have hSat := r3_3B2_g_row_sat a hA S hSp
  choose p U hUl hUr hCol using fun i : I => hSp.1 i (hLocal _ i.property)
  have hArrives (i : I) (b d : Qubit) (j : M) (hji : j ≠ i) :
      a (b, p i) (d, j) = 0 :=
    hSat.1 i (hLocal _ i.property) _ _ (hUr i) (hCol i) b d j hji
  have hInj : Function.Injective p := by
    intro i j hp
    by_contra hij
    have hji : j.val ≠ i.val := fun e => hij (Subtype.ext e.symm)
    have hUzero : U j = 0 := by
      ext b d
      simpa [hCol j, hp] using hArrives i b d j hji
    have hOne := congrFun (congrFun (hUl j) 0) 0
    simp [hUzero] at hOne
  let f : I ↪ M := ⟨p, hInj⟩
  let T := I.attach.map f
  have hT (j : M) : j ∈ T ↔ ∃ i : I, p i = j := by simp [T, f, Finset.mem_map]
  refine ⟨T, by simp [T], ?_⟩
  have hComm : (Qproj T) * a = a * (Qproj I) := by
    change ((1 : CMatrix Qubit Qubit) ⊗ₖ P[T]) * a = a * ((1 : CMatrix Qubit Qubit) ⊗ₖ P[I])
    rw [kronecker_support_diagonal, kronecker_support_diagonal]
    ext ⟨b, j⟩ ⟨d, i⟩
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hi : i ∈ I
    · let x : I := ⟨i, hi⟩
      by_cases hj : j ∈ T
      · simp [hi, hj]
      · have hjx : j ≠ p x := fun he => hj (hT j |>.mpr ⟨x, he.symm⟩)
        have hzero : a (b, j) (d, i) = 0 := by simpa [x, hjx] using hCol x b j d
        simp [hzero]
    · by_cases hj : j ∈ T
      · obtain ⟨x, rfl⟩ := (hT j).mp hj
        have hix : i ≠ x.val := fun he => hi (he ▸ x.property)
        rw [hArrives x b d i hix]
        simp
      · simp [hi, hj]
  rw [← hComm, Matrix.mul_assoc, hA, Matrix.mul_one]

include hr c hc in
/-- The Site-A group sends a large component to a four-label coordinate
support, even when there are arbitrarily many two-label components. -/
theorem r3_ge3_g16A_coordinate_siteA_orbit
    (g a : Gate) (hg : localLiftA g ∈ ctx.G) (ha : localLiftA a ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1) :
    ∃ T : Finset M, T.card = 4 ∧ a * (Qproj (compSet H hH c)) * aᴴ = Qproj T := by
  rcases r3_ge3_oneSite_dichotomy ctx hr H hH hDiag hNe hKern hSlice c hc a ha with hD | hAg
  · have hS := (r3_classD_to_splitOrLocal ctx H hH hDiag hNe hKern hSlice c hc a ha
      (fun v => (hD v).1) (fun v => (hD v).2)).1
    have hLocal := r3_ge3_g16A_classD_local_on_large_input
      ctx H hH hDiag hNe hKern hSlice hr c hc g a hg ha hG _ hS
    obtain ⟨T, hCard, hMove⟩ := local_columns_transport_support a
      (localLiftA_unitary_right a (ctx.hG_unit _ ha).2) _ hS _ hLocal
    have hc4 := (r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c hc g hg hG).1
    exact ⟨T, hCard.trans hc4, hMove⟩
  · obtain ⟨_, _, _, _, _, _, T, _, _, _, _, _, _, hT, _, _, _, _, hMove, _⟩ :=
      r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c hc a ha hAg
    exact ⟨T, hT, by simpa only [mediatorSupportProj, compSet, Finset.mem_filter,
      Finset.mem_univ, true_and] using hMove⟩


local notation "Wproj" => fun (S : Finset M) =>
  (1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj S
local notation "Zwhole" => (pauliZ ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix M M)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem liftA_smul_eq (t : ℂ) (A : Gate) : localLiftA (t • A) = t • localLiftA A := by
  ext ⟨⟨a, b⟩, i⟩ ⟨⟨u, v⟩, j⟩
  by_cases heq : b = v <;> simp [HeadlineShadowGQFTExclusion.localLiftA_apply, heq, smul_eq_mul]

include hr c hc in
/-- A suffix can transport the A sign on just the four-label G16 image.
PPT follows on the originating component even when the sign flips. -/
theorem r3_ge3_g16A_component_ppt_of_restricted_Z_suffix
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (T : Finset M) (hMove : g * (Qproj (compSet H hH c)) * gᴴ = Qproj T)
    (V : WholeGate) (hV : V ∈ ctx.G)
    (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hSign : Zwhole * (V * (Wproj T)) = (s : ℂ) • (V * (Zwhole * (Wproj T))))
    (ρ : CMatrix M M) (hρ : ρ.PosSemidef)
    (hρI : ∀ i j, i ∉ compSet H hH c ∨ j ∉ compSet H hH c → ρ i j = 0) :
    let W := V * localLiftA g
    (Classification.partialTranspose (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  let I := compSet H hH c
  let L := localLiftA g
  let W := V * L
  obtain ⟨_, _, z, _, e, _, _, _, hz, _, _, he, _, _, _, _, hKSq, _, _, _, hZ, _⟩ :=
    r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c hc g hg hG
  let κ : ℝ := s * e * (z / 2)
  let K := (κ : ℂ) • H[I]
  have hPc : Matrix.diagonal (fun i => if compOf H hH i = c then (1 : ℂ) else 0) = P[I] := by
    simp [mediatorSupportProj, I, compSet]
  have hKc :
      (fun i j => if compOf H hH i = c ∧ compOf H hH j = c then ((z / 2 : ℝ) : ℂ) * H i j else 0) =
        ((z / 2 : ℝ) : ℂ) • H[I] := by
    ext i j
    by_cases hi : compOf H hH i = c <;> by_cases hj : compOf H hH j = c <;>
      simp [I, compSet, mediatorSupportProj, hi, hj, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [hPc, hKc] at hKSq hZ
  have hκ : (κ : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact mul_ne_zero (mul_ne_zero (by rcases hs with h | h <;> simp [h])
      (by rcases he with h | h <;> simp [h])) (div_ne_zero hz two_ne_zero)
  have hKcases : K = (((z / 2 : ℝ) : ℂ) • H[I]) ∨ K = -(((z / 2 : ℝ) : ℂ) • H[I]) := by
    rcases hs with hs | hs <;> rcases he with he | he <;>
      simp only [K, κ, hs, he, one_mul, neg_one_mul, neg_neg, Complex.ofReal_neg, neg_smul, true_or, or_true]
  have hKsq : K * K = P[I] := by
    rcases hKcases with heq | heq <;> simp only [heq, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hKSq]
  have hP : (P[I]).IsHermitian := by
    ext i j
    by_cases h : i = j
    · subst j
      by_cases hi : i ∈ I <;> simp [mediatorSupportProj, Matrix.conjTranspose_apply, hi]
    · simp [mediatorSupportProj, Matrix.conjTranspose_apply, h, Ne.symm h]
  have hKh : K.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp [K, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hP.eq, hH.eq, Matrix.mul_assoc]
  have hGleft := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hGright := localLiftA_unitary_right g (ctx.hG_unit _ hg).2
  have hAIm : (Qproj T) * g = g * (Qproj I) := by
    rw [← hMove, Matrix.mul_assoc (g * (Qproj I)), hGleft, Matrix.mul_one]
  have hIm : (Wproj T) * L = L * (Wproj I) := by
    simpa only [← HeadlineShadowGQFTExclusion.localLiftA_mul, localLiftA_kronecker,
      Matrix.one_kronecker_one, L] using congrArg localLiftA hAIm
  have hA : Zgate * g * (Qproj I) =
      ((e * (z / 2) : ℝ) : ℂ) • (g * ((1 : CMatrix Qubit Qubit) ⊗ₖ H[I])) := by
    have hh := congrArg (g * ·) hZ
    simpa only [← Matrix.mul_assoc, hGright, Matrix.one_mul, Matrix.mul_smul,
      Matrix.kronecker_smul, smul_smul, Complex.ofReal_mul] using hh
  have hAZ : Zwhole * L * (Wproj I) =
      ((e * (z / 2) : ℝ) : ℂ) • (L * ((1 : CMatrix Path Path) ⊗ₖ H[I])) := by
    simpa only [← HeadlineShadowGQFTExclusion.localLiftA_mul, localLiftA_kronecker,
      Matrix.one_kronecker_one, liftA_smul_eq, L] using congrArg localLiftA hA
  have hTransport : Zwhole * (W * (Wproj I)) = W * ((1 : CMatrix Path Path) ⊗ₖ K) := by
    calc
      _ = (Zwhole * (V * (Wproj T))) * L := by
        simp [W, Matrix.mul_assoc, hIm]
      _ = (s : ℂ) • (V * (Zwhole * L * (Wproj I))) := by
        rw [hSign, Matrix.smul_mul]
        simp only [Matrix.mul_assoc, hIm]
      _ = _ := by
        rw [hAZ]
        simp only [K, κ, W, Matrix.mul_smul, smul_smul, Matrix.kronecker_smul,
          Complex.ofReal_mul, mul_assoc]
  exact r3_component_sign_transport_ppt ctx H hDiag hNe hKern I (compSet_nonempty H hH c)
    W (ctx.hG_mul _ hV _ hg) (κ : ℂ) hκ K hKh hKsq rfl hTransport ρ hρ hρI


/-- The left monomial B factor in the defining-operator sandwich only
relabels the population outcome. Any new population restriction must come
from the B factor on the input of the defining operator. -/
theorem r3_monomial_siteB_defining_population_sandwich
    (h : Gate) (hh : localLiftB h ∈ ctx.G)
    (π : M ≃ M) (U : M → CMatrix Qubit Qubit)
    (hCols : ∀ b' m' b m, h (b', m') (b, m) = if m' = π m then U m b' b else 0)
    (k : M) :
    let L := localLiftB h
    compressedEffect ctx.ω.matrix (Lᴴ * ctx.T * L) k =
      compressedEffect ctx.ω.matrix (ctx.T * L) (π k) := by
  let L := localLiftB h
  let P (m : M) : WholeGate := (1 : CMatrix Path Path) ⊗ₖ Matrix.single m m 1
  have hIso := (ctx.hG_unit _ hh).2
  have hDiagP (m : M) : P m = Matrix.diagonal (fun x : Whole M => if x.2 = m then 1 else 0) := by
    have he := diagProj_eq_sum_single ({m} : Finset M)
    simp only [Finset.sum_singleton] at he
    change P[{m}] = Matrix.single m m (1 : ℂ) at he
    rw [show P m = (1 : CMatrix Path Path) ⊗ₖ Matrix.single m m 1 from rfl, ← he]
    simpa only [Finset.mem_singleton] using wholeSupportProj_diag ({m} : Finset M)
  have hInter : P (π k) * L = L * P k := by
    rw [hDiagP, hDiagP]
    ext ⟨⟨a, b⟩, i⟩ ⟨⟨c, d⟩, j⟩
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hj : j = k
    · subst j
      by_cases hi : i = π k <;>
        simp [L, HeadlineShadowGQFTExclusion.localLiftB_apply, hCols, hi]
    · by_cases hi : i = π k
      · subst i
        simp [L, HeadlineShadowGQFTExclusion.localLiftB_apply, hCols, hj, Ne.symm hj]
      · simp [hj, hi]
  have hMove : L * P k * Lᴴ = P (π k) := by
    rw [← hInter, Matrix.mul_assoc, hIso, Matrix.mul_one]
  have hSandwich : (Lᴴ * ctx.T * L)ᴴ * P k * (Lᴴ * ctx.T * L) =
      (ctx.T * L)ᴴ * P (π k) * (ctx.T * L) := by
    rw [← hMove]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  change compressedEffect ctx.ω.matrix (Lᴴ * ctx.T * L) k =
    compressedEffect ctx.ω.matrix (ctx.T * L) (π k)
  exact congrArg (weightedBusEffect ctx.ω.matrix) hSandwich


include hr c hc in
/-- A split-or-local A letter preserves or reverses the displayed A sign
on a G16 image, without a graph restriction on the four output labels. -/
theorem r3_ge3_splitOrLocal_siteA_Z_normalizes_g16_image
    (g a : Gate) (hg : localLiftA g ∈ ctx.G) (ha : localLiftA a ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (S : Set M) (haS : IsR3SplitOrLocal a S)
    (T : Finset M) (hT : g * (Qproj (compSet H hH c)) * gᴴ = Qproj T) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      Zgate * (a * (Qproj T)) = (s : ℂ) • (a * (Zgate * (Qproj T))) := by
  let k := a * g
  have hk : localLiftA k ∈ ctx.G := by
    rw [show k = a * g from rfl, ← HeadlineShadowGQFTExclusion.localLiftA_mul]
    exact ctx.hG_mul _ ha _ hg
  have hAu := localLiftA_unitary_left a (ctx.hG_unit _ ha).1
  have hAv := localLiftA_unitary_right a (ctx.hG_unit _ ha).2
  have hgU := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hkG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice k hk).1 := by
    rcases r3_ge3_oneSite_dichotomy ctx hr H hH hDiag hNe hKern hSlice c hc k hk with hD | hG'
    · have haa : localLiftA aᴴ ∈ ctx.G := by
        rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
        exact ctx.hG_adj _ ha
      have hBack : aᴴ * k = g := by rw [show k = a * g from rfl, ← Matrix.mul_assoc, hAu, Matrix.one_mul]
      have hBackG : localLiftA (aᴴ * k) ∈ ctx.G := by rw [hBack]; exact hg
      have hTransfer (m : Gate) (hm : localLiftA m ∈ ctx.G) (he : m = g) :
          IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice m hm).1 := by
        subst m
        exact hG
      exact (r3_ge3_splitOrLocal_product_excludes_g16 ctx H hH hDiag hNe hKern hSlice hr c hc
        aᴴ k haa hk (isR3SplitOrLocal_conjTranspose a S haS hAv)
        ⟨_, (r3_classD_to_splitOrLocal ctx H hH hDiag hNe hKern hSlice c hc k hk
          (fun v => (hD v).1) (fun v => (hD v).2)).1⟩ hBackG
        (hTransfer _ hBackG hBack)).elim
    · exact hG'
  let I := compSet H hH c
  let K := (1 : CMatrix Qubit Qubit) ⊗ₖ H[I]
  let Z : Gate := Zgate
  let P : Gate := Qproj T
  obtain ⟨κ, hκ, hgSign⟩ := g16_forward_sign ctx H hH hDiag hNe hKern hSlice hr c hc g hg hG
  obtain ⟨τ, _, hkSign⟩ := g16_forward_sign ctx H hH hDiag hNe hKern hSlice hr c hc k hk hkG
  have h1 : Z * P = κ • (g * K * gᴴ) := by
    rw [show P = Qproj T from rfl, ← hT]
    simpa only [Z, K, Matrix.smul_mul, Matrix.mul_assoc] using congrArg (· * gᴴ) hgSign
  have h2 : Z * (a * P) = τ • (a * (g * K * gᴴ)) := by
    rw [show P = Qproj T from rfl, ← hT]
    simpa only [Z, K, k, Matrix.smul_mul, Matrix.mul_assoc] using congrArg (· * gᴴ) hkSign
  let r := τ / κ
  have hInter : Z * (a * P) = r • (a * (Z * P)) := by
    rw [h2, h1, Matrix.mul_smul, smul_smul]
    exact (congrArg (· • (a * (g * K * gᴴ))) (div_mul_cancel₀ τ hκ)).symm
  have hZP : Z * P = P * Z := by
    change (pauliZ ⊗ₖ (1 : CMatrix M M)) * ((1 : CMatrix Qubit Qubit) ⊗ₖ P[T]) =
      ((1 : CMatrix Qubit Qubit) ⊗ₖ P[T]) * (pauliZ ⊗ₖ (1 : CMatrix M M))
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hZsq : Z * Z = 1 := by
    have hZZ : pauliZ * pauliZ = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Z, ← Matrix.mul_kronecker_mul, hZZ, Matrix.one_mul, Matrix.one_kronecker_one]
  let A := a * P
  have hA : Z * A = r • (A * Z) := by
    rw [hInter, hZP, Matrix.mul_assoc]
  have hPne : P ≠ 0 := by
    intro hp
    have hI : (Qproj I : Gate) ≠ 0 := by
      obtain ⟨i, hi⟩ := compSet_nonempty H hH c
      intro hz
      have hh := congrFun (congrFun hz (0, i)) (0, i)
      change (((1 : CMatrix Qubit Qubit) ⊗ₖ P[I]) (0, i) (0, i)) = 0 at hh
      simp [Matrix.kroneckerMap_apply, mediatorSupportProj, I, hi] at hh
    apply hI
    have hh := congrArg (fun X : Gate => gᴴ * X * g) hT
    change gᴴ * (g * (Qproj I) * gᴴ) * g = gᴴ * P * g at hh
    rw [hp, Matrix.mul_zero, Matrix.zero_mul] at hh
    simpa only [Matrix.mul_assoc, hgU, Matrix.mul_one, ← Matrix.mul_assoc gᴴ g, Matrix.one_mul] using hh
  have hAne : A ≠ 0 := by
    intro hz
    have hh := congrArg (aᴴ * ·) hz
    change aᴴ * (a * P) = aᴴ * 0 at hh
    rw [← Matrix.mul_assoc, hAu, Matrix.one_mul, Matrix.mul_zero] at hh
    exact hPne hh
  have hEq : A = (r * r) • A := by
    calc
      _ = Z * (Z * A) := by rw [← Matrix.mul_assoc, hZsq, Matrix.one_mul]
      _ = Z * (r • (A * Z)) := congrArg (Z * ·) hA
      _ = r • ((Z * A) * Z) := by simp only [Matrix.mul_smul, Matrix.mul_assoc]
      _ = _ := by rw [hA, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, hZsq, Matrix.mul_one]
  obtain ⟨x, y, hxy⟩ : ∃ x y, A x y ≠ 0 := by
    by_contra! hn
    exact hAne (Matrix.ext hn)
  have hrSq : r ^ 2 = 1 := by
    have hh := congrFun (congrFun hEq x) y
    have he : (1 : ℂ) * A x y = (r * r) * A x y := by simpa only [one_mul, Matrix.smul_apply, smul_eq_mul] using hh
    exact (by simpa [pow_two] using (mul_right_cancel₀ hxy he).symm)
  rcases sq_eq_one_iff.mp hrSq with hr' | hr'
  · exact ⟨1, Or.inl rfl, by simpa only [hr', Complex.ofReal_one] using hInter⟩
  · exact ⟨-1, Or.inr rfl, by simpa only [hr', Complex.ofReal_neg, Complex.ofReal_one] using hInter⟩


include hr c hc in
/-- A G16 letter followed by a B step that stabilizes its image and a
split-or-local A step is PPT on the originating component. In particular
the B step may use different unitary factors on the two edges of the image. -/
theorem r3_ge3_g16A_component_ppt_of_siteB_then_classD
    (g h a : Gate) (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (ha : localLiftA a ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (S : Set M) (haS : IsR3SplitOrLocal a S)
    (T : Finset M) (hT : g * (Qproj (compSet H hH c)) * gᴴ = Qproj T)
    (hB : (Wproj T) * localLiftB h = localLiftB h * (Wproj T))
    (ρ : CMatrix M M) (hρ : ρ.PosSemidef)
    (hρI : ∀ i j, i ∉ compSet H hH c ∨ j ∉ compSet H hH c → ρ i j = 0) :
    let W := localLiftA a * localLiftB h * localLiftA g
    (Classification.partialTranspose (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  obtain ⟨s, hs, hSign⟩ := r3_ge3_splitOrLocal_siteA_Z_normalizes_g16_image
    ctx H hH hDiag hNe hKern hSlice hr c hc g a hg ha hG S haS T hT
  let P : WholeGate := Wproj T
  let Z : WholeGate := Zwhole
  let A := localLiftA a
  let L := localLiftB h
  have hAZ : Z * (A * P) = (s : ℂ) • (A * (Z * P)) := by
    simpa only [← HeadlineShadowGQFTExclusion.localLiftA_mul, localLiftA_kronecker,
      Matrix.one_kronecker_one, liftA_smul_eq, Z, A, P] using congrArg localLiftA hSign
  have hZL : Z * L = L * Z := localLiftB_comm_siteA h pauliZ
  have hB' : P * L = L * P := hB
  have hV : Z * ((A * L) * P) = (s : ℂ) • ((A * L) * (Z * P)) := by
    calc
      _ = (Z * (A * P)) * L := by simp only [Matrix.mul_assoc, hB']
      _ = (s : ℂ) • ((A * (Z * P)) * L) := by rw [hAZ, Matrix.smul_mul]
      _ = _ := by
        simp only [Matrix.mul_assoc, hB']
        rw [← Matrix.mul_assoc Z L, hZL, Matrix.mul_assoc]
  exact r3_ge3_g16A_component_ppt_of_restricted_Z_suffix ctx H hH hDiag hNe hKern hSlice hr c hc
    g hg hG T hT (A * L) (ctx.hG_mul _ ha _ hh) s hs hV ρ hρ hρI

end SaturatedSign

section CommonBSignedAxis

private abbrev QMat := CMatrix Qubit Qubit

private theorem qubit_conjugation_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : CMatrix ι ι) (hU : Uᴴ * U = 1) :
    Function.Injective (fun E : CMatrix ι ι => U * E * Uᴴ) := by
  intro A B h
  have he := congrArg (fun E : CMatrix ι ι => Uᴴ * E * U) h
  have hCancel (E : CMatrix ι ι) : Uᴴ * (U * E * Uᴴ) * U = E := by
    simp only [Matrix.mul_assoc, hU, Matrix.mul_one, ← Matrix.mul_assoc Uᴴ U, Matrix.one_mul]
  exact (hCancel A).symm.trans (he.trans (hCancel B))

private theorem qubit_conjugate_involution (U D : QMat) (hU : Uᴴ * U = 1)
    (hD : D.IsHermitian) (hsq : D * D = 1) :
    (U * D * Uᴴ).IsHermitian ∧ (U * D * Uᴴ) * (U * D * Uᴴ) = 1 := by
  refine ⟨?_, ?_⟩
  · simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hD.eq, Matrix.mul_assoc]
  · simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul,
      ← Matrix.mul_assoc D D, hsq, mul_eq_one_comm.mp hU]

private theorem qubit_conjugate_not_scalar (U D : QMat) (hU : Uᴴ * U = 1)
    (hD : D ≠ 1 ∧ D ≠ -1) :
    U * D * Uᴴ ≠ 1 ∧ U * D * Uᴴ ≠ -1 := by
  have he := qubit_conjugation_injective U hU
  have hR := mul_eq_one_comm.mp hU
  refine ⟨fun h => hD.1 (he (?_)), fun h => hD.2 (he (?_))⟩
  · simpa only [Matrix.mul_one, hR] using h
  · simpa only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, hR] using h

private theorem qubit_commuting_involution_choices (D E : QMat)
    (hDh : D.IsHermitian) (hD : D * D = 1) (hDne : D ≠ 1 ∧ D ≠ -1)
    (hE : E * E = 1) (hDE : D * E = E * D) :
    E = 1 ∨ E = -1 ∨ E = D ∨ E = -D := by
  let U : QMat := hDh.eigenvectorUnitary
  have hUl : Uᴴ * U = 1 := Unitary.coe_star_mul_self hDh.eigenvectorUnitary
  have hUr : U * Uᴴ = 1 := Unitary.coe_mul_star_self hDh.eigenvectorUnitary
  let f (A : QMat) := Uᴴ * A * U
  have hMul (A C : QMat) : f (A * C) = f A * f C := by
    simp only [f, Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul]
  have hOne : f 1 = 1 := by simp [f, hUl]
  have hNeg (A : QMat) : f (-A) = -f A := by simp [f]
  have hi : Function.Injective f := by
    simpa only [f, Matrix.conjTranspose_conjTranspose] using
      qubit_conjugation_injective Uᴴ (by simpa only [Matrix.conjTranspose_conjTranspose] using hUr)
  let d (q : Qubit) : ℂ := hDh.eigenvalues q
  have hSpec : D = U * Matrix.diagonal d * Uᴴ := by
    simpa only [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_apply]
      using hDh.spectral_theorem
  have hfD : f D = Matrix.diagonal d := by
    unfold f
    rw [hSpec]
    simp only [Matrix.mul_assoc, hUl, Matrix.mul_one, ← Matrix.mul_assoc Uᴴ U, Matrix.one_mul]
  have hd (q : Qubit) : d q = 1 ∨ d q = -1 := by
    have hh := congrArg f hD
    rw [hMul, hfD, hOne, Matrix.diagonal_mul_diagonal] at hh
    have hq := congrFun (congrFun hh q) q
    exact sq_eq_one_iff.mp (by simpa only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, pow_two] using hq)
  have hdne : d 0 ≠ d 1 := by
    intro hd01
    rcases hd 0 with hd0 | hd0
    · apply hDne.1
      apply hi
      rw [hfD, hOne]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [hd0, ← hd01]
    · apply hDne.2
      apply hi
      rw [hfD, hNeg, hOne]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [hd0, ← hd01]
  have hfDE := congrArg f hDE
  rw [hMul, hMul, hfD] at hfDE
  have hOff (a b : Qubit) (hab : a ≠ b) : f E a b = 0 := by
    have hdab : d a ≠ d b := by
      fin_cases a <;> fin_cases b
      · exact (hab rfl).elim
      · exact hdne
      · exact Ne.symm hdne
      · exact (hab rfl).elim
    have e := congrFun (congrFun hfDE a) b
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at e
    exact (mul_eq_zero.mp (show (d a - d b) * f E a b = 0 by linear_combination e)).resolve_left
      (sub_ne_zero.mpr hdab)
  let e (q : Qubit) := f E q q
  have hfE : f E = Matrix.diagonal e := by
    ext a b
    by_cases hab : a = b
    · subst b
      simp [e]
    · rw [hOff a b hab, Matrix.diagonal_apply_ne _ hab]
  have he (q : Qubit) : e q = 1 ∨ e q = -1 := by
    have hh := congrArg f hE
    rw [hMul, hfE, hOne, Matrix.diagonal_mul_diagonal] at hh
    have hq := congrFun (congrFun hh q) q
    exact sq_eq_one_iff.mp (by simpa only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, pow_two] using hq)
  have hBack (x y : QMat) (h : f x = f y) : x = y := hi h
  rcases he 0 with he0 | he0 <;> rcases he 1 with he1 | he1
  · exact Or.inl (hBack _ _ (by
      rw [hfE, hOne]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [he0, he1]))
  · rcases hd 0 with hd0 | hd0 <;> rcases hd 1 with hd1 | hd1
    · exact (hdne (hd0.trans hd1.symm)).elim
    · exact Or.inr (Or.inr (Or.inl (hBack _ _ (by
        rw [hfE, hfD]
        ext a b
        fin_cases a <;> fin_cases b <;> simp [he0, he1, hd0, hd1]))))
    · exact Or.inr (Or.inr (Or.inr (hBack _ _ (by
        rw [hfE, hNeg, hfD]
        ext a b
        fin_cases a <;> fin_cases b <;> simp [he0, he1, hd0, hd1]))))
    · exact (hdne (hd0.trans hd1.symm)).elim
  · rcases hd 0 with hd0 | hd0 <;> rcases hd 1 with hd1 | hd1
    · exact (hdne (hd0.trans hd1.symm)).elim
    · exact Or.inr (Or.inr (Or.inr (hBack _ _ (by
        rw [hfE, hNeg, hfD]
        ext a b
        fin_cases a <;> fin_cases b <;> simp [he0, he1, hd0, hd1]))))
    · exact Or.inr (Or.inr (Or.inl (hBack _ _ (by
        rw [hfE, hfD]
        ext a b
        fin_cases a <;> fin_cases b <;> simp [he0, he1, hd0, hd1]))))
    · exact (hdne (hd0.trans hd1.symm)).elim
  · exact Or.inr (Or.inl (hBack _ _ (by
      rw [hfE, hNeg, hOne]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [he0, he1])))

omit [Nonempty B] in
private theorem monomial_B_columns_mul (a b : Gate) (π η : M ≃ M) (U V : M → QMat)
    (ha : ∀ p k q i, a (p, k) (q, i) = if k = π i then U i p q else 0)
    (hb : ∀ p k q i, b (p, k) (q, i) = if k = η i then V i p q else 0) :
    ∀ p k q i, (a * b) (p, k) (q, i) =
      if k = (η.trans π) i then (U (η i) * V i) p q else 0 := by
  intro p k q i
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_eq_single (η i)]
  · simp only [ha, hb, if_true, Equiv.trans_apply]
    by_cases hk : k = π (η i) <;> simp [hk, Matrix.mul_apply]
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro v _
    simp [hb, hj]
  · simp

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem signed_axis_product_at_edge
    (H : CMatrix M M) (π η : M ≃ M) (U V : M → QMat)
    (D E J : QMat) (i j : M) (hij : H i j ≠ 0) (hη : H (η i) (η j) ≠ 0)
    (hU : (U (η i))ᴴ * U (η i) = 1) (hV : (V i)ᴴ * V i = 1)
    (ha : (H (π (η i)) (π (η j)) / H (η i) (η j)) • U (η j) = D * U (η i))
    (hb : (H (η i) (η j) / H i j) • V j = E * V i)
    (hab : (H (π (η i)) (π (η j)) / H i j) • (U (η j) * V j) =
      J * (U (η i) * V i)) :
    J = D * (U (η i) * E * (U (η i))ᴴ) := by
  have hScale : H (π (η i)) (π (η j)) / H i j =
      (H (π (η i)) (π (η j)) / H (η i) (η j)) * (H (η i) (η j) / H i j) := by
    field_simp [hη, hij]
  rw [hScale, ← smul_smul, ← Matrix.mul_smul, ← Matrix.smul_mul, ha, hb] at hab
  have hR := congrArg (fun X : QMat => X * (V i)ᴴ * (U (η i))ᴴ) hab
  have hUU := mul_eq_one_comm.mp hU
  have hVV := mul_eq_one_comm.mp hV
  simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc (V i) (V i)ᴴ, hVV, Matrix.one_mul,
    ← Matrix.mul_assoc (U (η i)) (U (η i))ᴴ, hUU, Matrix.mul_one] using hR.symm


omit [Fintype B] [DecidableEq B] [Nonempty B] in
private def BEdgeAxis (H : CMatrix M M) (π : M ≃ M) (U : M → QMat) (D : QMat) : Prop :=
  ∀ i j, H i j ≠ 0 → (H (π i) (π j) / H i j) • U j = D * U i

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private def BMonomialColumns (a : Gate) (π : M ≃ M) (U : M → QMat) : Prop :=
  ∀ p k q i, a (p, k) (q, i) = if k = π i then U i p q else 0

variable (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
variable (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X : CMatrix (Qubit × B) (Qubit × B),
  InQuantumShadowKernel (B := B) ctx.ω.matrix ctx.T X ↔
    (∀ i, X i i = 0) ∧ Matrix.trace (H * X : CMatrix (Qubit × B) (Qubit × B)) = 0)
variable (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix))

include hrB in
private theorem g16_axis_product
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (a b : Gate) (ha : localLiftB a ∈ ctx.G) (hb : localLiftB b ∈ ctx.G)
    (π η : M ≃ M) (U V : M → QMat)
    (hU : ∀ i, (U i)ᴴ * U i = 1) (hV : ∀ i, (V i)ᴴ * V i = 1)
    (haCols : BMonomialColumns a π U) (hbCols : BMonomialColumns b η V)
    (D E : QMat) (hD : BEdgeAxis H π U D) (hE : BEdgeAxis H η V E) :
    ∃ J : QMat, J.IsHermitian ∧ J * J = 1 ∧
      BEdgeAxis H (η.trans π) (fun i => U (η i) * V i) J ∧
      ∀ k, (∃ l, H k l ≠ 0) → J = D * (U k * E * (U k)ᴴ) := by
  have hab : localLiftB (a * b) ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftB_mul]
    exact ctx.hG_mul _ ha _ hb
  have hUV (i : M) : (U (η i) * V i)ᴴ * (U (η i) * V i) = 1 := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U (η i))ᴴ (U (η i)),
      hU, Matrix.one_mul, hV]
  obtain ⟨_, _, J, _, hJh, hJ, _, hLaw⟩ := r3_g16_monomial_siteB_signed_edge_transport
    ctx H hH hDiag hNe hKern hSlice hrB g (a * b) hg hab hG (η.trans π)
    (fun i => U (η i) * V i) hUV (monomial_B_columns_mul a b π η U V haCols hbCols)
  have hJE : BEdgeAxis H (η.trans π) (fun i => U (η i) * V i) J :=
    fun i j hij => (hLaw i j hij).2
  obtain ⟨hGraph, _⟩ := r3_g16_monomial_siteB_edge_law ctx H hH hDiag hNe hKern hSlice g b hg hb
    hG η V hV hbCols
  refine ⟨J, hJh, hJ, hJE, ?_⟩
  rintro k ⟨l, hkl⟩
  let i := η.symm k
  let j := η.symm l
  have hi : η i = k := η.apply_symm_apply k
  have hj : η j = l := η.apply_symm_apply l
  have hη : H (η i) (η j) ≠ 0 := by rwa [hi, hj]
  have hij := (hGraph i j).mp hη
  have he := signed_axis_product_at_edge H π η U V D E J i j hij hη (hU _) (hV _)
    (hD _ _ hη) (hE _ _ hij) (hJE _ _ hij)
  rwa [hi] at he

private theorem axis_commutes_of_hermitian_product (D E J : QMat)
    (hD : D.IsHermitian) (hE : E.IsHermitian) (hJ : J.IsHermitian) (he : J = D * E) :
    D * E = E * D := by
  calc
    _ = J := he.symm
    _ = Jᴴ := hJ.eq.symm
    _ = _ := by rw [he, Matrix.conjTranspose_mul, hD.eq, hE.eq]

include hrB in
/-- A nonscalar signed edge action fixes a common B axis for the entire
monomial B subgroup. Each letter conjugates the axis with one sign across
all nonisolated labels, including disconnected edges. -/
theorem r3_g16_monomial_siteB_common_signed_axis
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (b₀ : Gate) (hb₀ : localLiftB b₀ ∈ ctx.G)
    (η : M ≃ M) (V : M → QMat) (hV : ∀ i, (V i)ᴴ * V i = 1)
    (hbCols : ∀ p k q i, b₀ (p, k) (q, i) = if k = η i then V i p q else 0)
    (D₀ : QMat) (hD₀h : D₀.IsHermitian) (hD₀ : D₀ * D₀ = 1)
    (hD₀ne : D₀ ≠ 1 ∧ D₀ ≠ -1)
    (hEdge₀ : ∀ i j, H i j ≠ 0 → (H (η i) (η j) / H i j) • V j = D₀ * V i)
    (a : Gate) (ha : localLiftB a ∈ ctx.G) (π : M ≃ M) (U : M → QMat)
    (hU : ∀ i, (U i)ᴴ * U i = 1)
    (haCols : ∀ p k q i, a (p, k) (q, i) = if k = π i then U i p q else 0) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ k, (∃ l, H k l ≠ 0) → U k * D₀ * (U k)ᴴ = ε • D₀ := by
  obtain ⟨i₀, j₀, hij₀⟩ : ∃ i j, H i j ≠ 0 := by
    by_contra! h
    exact hNe (Matrix.ext h)
  have hBaseProbe :
      ∀ (D : QMat) (hDh : D.IsHermitian) (hD : D * D = 1)
        (hDne : D ≠ 1 ∧ D ≠ -1) (J : QMat) (hJh : J.IsHermitian),
        J = D₀ * (V i₀ * D * (V i₀)ᴴ) →
        V i₀ * D * (V i₀)ᴴ = D₀ ∨ V i₀ * D * (V i₀)ᴴ = -D₀ := by
    intro D hDh hD hDne J hJh he
    let Q := V i₀ * D * (V i₀)ᴴ
    obtain ⟨hQh, hQ⟩ := qubit_conjugate_involution (V i₀) D (hV i₀) hDh hD
    have hQne := qubit_conjugate_not_scalar (V i₀) D (hV i₀) hDne
    have hComm := axis_commutes_of_hermitian_product D₀ Q J hD₀h hQh hJh he
    rcases qubit_commuting_involution_choices D₀ Q hD₀h hD₀ hD₀ne hQ hComm with e | e | e | e
    · exact (hQne.1 e).elim
    · exact (hQne.2 e).elim
    · exact Or.inl e
    · exact Or.inr e
  obtain ⟨J₀, hJ₀h, _, _, hJ₀⟩ := g16_axis_product ctx H hH hDiag hNe hKern hSlice hrB
    g hg hG b₀ b₀ hb₀ hb₀ η η V V hV hV hbCols hbCols D₀ D₀ hEdge₀ hEdge₀
  have hBase := hBaseProbe D₀ hD₀h hD₀ hD₀ne J₀ hJ₀h (hJ₀ i₀ ⟨j₀, hij₀⟩)
  have hChoices (b : Gate) (hb : localLiftB b ∈ ctx.G) (σ : M ≃ M) (W : M → QMat)
      (hW : ∀ i, (W i)ᴴ * W i = 1) (hbCol : BMonomialColumns b σ W)
      (D : QMat) (hDh : D.IsHermitian) (hD : D * D = 1) (hE : BEdgeAxis H σ W D) :
      D = 1 ∨ D = -1 ∨ D = D₀ ∨ D = -D₀ := by
    by_cases hSc : D = 1 ∨ D = -1
    · exact hSc.elim Or.inl (fun e => Or.inr (Or.inl e))
    have hDne : D ≠ 1 ∧ D ≠ -1 :=
      ⟨fun h => hSc (Or.inl h), fun h => hSc (Or.inr h)⟩
    obtain ⟨J, hJh, _, _, hRel⟩ := g16_axis_product ctx H hH hDiag hNe hKern hSlice hrB
      g hg hG b₀ b hb₀ hb η σ V W hV hW hbCols hbCol D₀ D hEdge₀ hE
    have hJ := hBaseProbe D hDh hD hDne J hJh (hRel i₀ ⟨j₀, hij₀⟩)
    let f (A : QMat) := V i₀ * A * (V i₀)ᴴ
    have hf : Function.Injective f := qubit_conjugation_injective _ (hV i₀)
    have hn : f (-D₀) = -f D₀ := by simp [f]
    right
    right
    change f D = D₀ ∨ f D = -D₀ at hJ
    change f D₀ = D₀ ∨ f D₀ = -D₀ at hBase
    rcases hJ with hJ | hJ <;> rcases hBase with h0 | h0
    · exact Or.inl (hf (hJ.trans h0.symm))
    · exact Or.inr (hf (by rw [hJ, hn, h0, neg_neg]))
    · exact Or.inr (hf (by rw [hJ, hn, h0]))
    · exact Or.inl (hf (hJ.trans h0.symm))
  obtain ⟨_, _, D, _, hDh, hD, _, hLaw⟩ := r3_g16_monomial_siteB_signed_edge_transport
    ctx H hH hDiag hNe hKern hSlice hrB g a hg ha hG π U hU haCols
  have hE : BEdgeAxis H π U D := fun i j he => (hLaw i j he).2
  obtain ⟨J, hJh, hJ, hJE, hProduct⟩ := g16_axis_product ctx H hH hDiag hNe hKern hSlice hrB
    g hg hG a b₀ ha hb₀ π η U V hU hV haCols hbCols D D₀ hE hEdge₀
  have hDChoice := hChoices a ha π U hU haCols D hDh hD hE
  have hab : localLiftB (a * b₀) ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftB_mul]
    exact ctx.hG_mul _ ha _ hb₀
  have hUV (i : M) : (U (η i) * V i)ᴴ * (U (η i) * V i) = 1 := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U (η i))ᴴ (U (η i)),
      hU, Matrix.one_mul, hV]
  have hJChoice := hChoices (a * b₀) hab (η.trans π) (fun i => U (η i) * V i)
    hUV (monomial_B_columns_mul a b₀ π η U V haCols hbCols) J hJh hJ hJE
  have hReturn (k : M) (hk : ∃ l, H k l ≠ 0) : U k * D₀ * (U k)ᴴ = D * J := by
    rw [hProduct k hk, ← Matrix.mul_assoc, hD, Matrix.one_mul]
  have hDJChoice : D * J = 1 ∨ D * J = -1 ∨ D * J = D₀ ∨ D * J = -D₀ := by
    rcases hDChoice with h | h | h | h <;> rcases hJChoice with hj | hj | hj | hj <;>
      simp [h, hj, hD₀]
  have hQne := qubit_conjugate_not_scalar (U i₀) D₀ (hU i₀) hD₀ne
  have hAt := hReturn i₀ ⟨j₀, hij₀⟩
  rcases hDJChoice with h | h | h | h
  · exact (hQne.1 (hAt.trans h)).elim
  · exact (hQne.2 (hAt.trans h)).elim
  · exact ⟨1, Or.inl rfl, fun k hk => by rw [hReturn k hk, h, one_smul]⟩
  · exact ⟨-1, Or.inr rfl, fun k hk => by rw [hReturn k hk, h, neg_smul, one_smul]⟩

end CommonBSignedAxis

section ControlledPhaseReturn

local notation "Wproj" => fun (S : Finset M) =>
  (1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj S

omit [DecidableEq B] [Nonempty B] in
private theorem trace_tensor_right (A : CMatrix Path Path) (X : CMatrix M M) :
    partialTraceRight (A ⊗ₖ X) = X.trace • A := by
  ext i j
  simp [partialTraceRight, Matrix.kroneckerMap_apply, Matrix.trace, ← Finset.mul_sum,
    smul_eq_mul, mul_comm]

omit [Nonempty B] in
private theorem coordinate_projection_pinches (S : Finset M) (X : CMatrix M M)
    (hX : ∀ i j, i ∉ S ∨ j ∉ S → X i j = 0) :
    mediatorSupportProj S * X * mediatorSupportProj S = X := by
  ext i j
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · simp [mediatorSupportProj, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj]
  · simp [mediatorSupportProj, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj, hX _ _ (.inr hj)]
  all_goals simp [mediatorSupportProj, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj, hX _ _ (.inl hi)]

omit [Fintype B] [Nonempty B] in
private theorem coordinate_projection_selfadjoint (S : Finset M) :
    (mediatorSupportProj S).IsHermitian := by
  ext i j
  by_cases h : i = j
  · subst j
    by_cases hi : i ∈ S <;> simp [mediatorSupportProj, Matrix.conjTranspose_apply, hi]
  · simp [mediatorSupportProj, Matrix.conjTranspose_apply, h, Ne.symm h]

/-- If a restricted word is the sum of two product operations with bus factors
the identity and a Hermitian involution, a shadow-kernel contrast can remove
all interference. The surviving weights on positive inputs are nonnegative. -/
theorem r3_g16_component_ppt_of_invisible_control
    (ctx : QuantumContext B) (S : Finset M) (W : WholeGate) (hW : W ∈ ctx.G)
    (J : CMatrix M M) (hJ : J.IsHermitian) (hJSq : J * J = mediatorSupportProj S)
    (A₀ B₀ A₁ B₁ : CMatrix Qubit Qubit)
    (hShape : W * (Wproj S) =
      (A₀ ⊗ₖ B₀) ⊗ₖ mediatorSupportProj S + (A₁ ⊗ₖ B₁) ⊗ₖ J)
    (X : CMatrix M M) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (hXS : ∀ i j, i ∉ S ∨ j ∉ S → X i j = 0)
    (hXtr : X.trace = 0) (hJX : (J * X).trace ≠ 0)
    (ρ : CMatrix M M) (hρ : ρ.PosSemidef)
    (hρS : ∀ i j, i ∉ S ∨ j ∉ S → ρ i j = 0) :
    (Classification.partialTranspose (partialTraceRight
      (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  let P := mediatorSupportProj S
  let P' := Wproj S
  let E := A₀ ⊗ₖ B₀
  let F := A₁ ⊗ₖ B₁
  let ω := ctx.ω.matrix
  let C := E * ω * Fᴴ + F * ω * Eᴴ
  have hP : P.IsHermitian := coordinate_projection_selfadjoint S
  have hP' : P'ᴴ = P' := by
    change ((1 : CMatrix Path Path) ⊗ₖ P)ᴴ = _
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hP.eq]
    rfl
  have hJ_sq : J * J = P := hJSq
  have hRead (Y : CMatrix M M) (hY : ∀ i j, i ∉ S ∨ j ∉ S → Y i j = 0) :
      partialTraceRight (W * (ω ⊗ₖ Y) * Wᴴ) =
        Y.trace • (E * ω * Eᴴ) + (J * Y * Jᴴ).trace • (F * ω * Fᴴ) + (J * Y).trace • C := by
    have hL (i j : M) (hi : i ∉ S) : Y i j = 0 := hY i j (.inl hi)
    have hR (i j : M) (hj : j ∉ S) : Y i j = 0 := hY i j (.inr hj)
    have hPY : P * Y = Y := by
      ext i j
      by_cases hi : i ∈ S <;> simp [P, mediatorSupportProj, Matrix.diagonal_mul, hi, hL]
    have hYP : Y * P = Y := by
      ext i j
      by_cases hj : j ∈ S <;> simp [P, mediatorSupportProj, Matrix.mul_diagonal, hj, hR]
    have hPinch : P' * (ω ⊗ₖ Y) * P' = ω ⊗ₖ Y := by
      dsimp only [P']
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hPY, hYP]
    have hRestrict : W * (ω ⊗ₖ Y) * Wᴴ = (W * P') * (ω ⊗ₖ Y) * (W * P')ᴴ := by
      rw [Matrix.conjTranspose_mul, hP']
      calc
        _ = W * (P' * (ω ⊗ₖ Y) * P') * Wᴴ := by rw [hPinch]
        _ = _ := by simp only [Matrix.mul_assoc]
    have hSum (L R Z : WholeGate) :
        (L + R) * Z * (L + R)ᴴ =
          (L * Z * Lᴴ + R * Z * Rᴴ) + (L * Z * Rᴴ + R * Z * Lᴴ) := by
      simp only [Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul]
      abel
    have hShape' : W * P' = E ⊗ₖ P + F ⊗ₖ J := hShape
    rw [hRestrict, hShape', hSum]
    simp only [partialTraceRight_add, Matrix.conjTranspose_kronecker, hP.eq,
      ← Matrix.mul_kronecker_mul, hPY, trace_tensor_right, hJ.eq,
      Matrix.mul_assoc J Y P, hYP, Matrix.trace_mul_comm Y J, C, smul_add]
  have hTraceJ (Y : CMatrix M M) (hY : ∀ i j, i ∉ S ∨ j ∉ S → Y i j = 0) :
      (J * Y * Jᴴ).trace = Y.trace := by
    have hPY : P * Y = Y := by
      ext i j
      by_cases hi : i ∈ S
      · simp [P, mediatorSupportProj, Matrix.diagonal_mul, hi]
      · simp [P, mediatorSupportProj, Matrix.diagonal_mul, hi, hY i j (.inl hi)]
    rw [hJ.eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hJ_sq, hPY]
  have hZero := (ctx.hAnn W hW X hX).1
  rw [hRead X hXS, hTraceJ X hXS, hXtr, zero_smul, zero_smul, zero_add, zero_add] at hZero
  have hC : C = 0 := (smul_eq_zero.mp hZero).resolve_left hJX
  rw [hRead ρ hρS, hTraceJ ρ hρS, hC, smul_zero, add_zero]
  have hTr := Complex.nonneg_iff.mp hρ.trace_nonneg
  have hRe : ((ρ.trace.re : ℝ) : ℂ) = ρ.trace := by
    apply Complex.ext <;> simp [hTr.2]
  rw [← hRe]
  apply isPSDProductSum_ppt
  have hSep := isPSDProductSum_of_separable ctx.hSep
  exact isPSDProductSum_add
    (isPSDProductSum_smul hTr.1 (isPSDProductSum_conj_local A₀ B₀ hSep))
    (isPSDProductSum_smul hTr.1 (isPSDProductSum_conj_local A₁ B₁ hSep))

set_option maxHeartbeats 500000 in
/-- A traceless Hermitian control commuting with the graph sign on a
connected component supplies the required invisible contrast whenever
its trace pairing with the graph sign vanishes. -/
theorem r3_g16_control_contrast_on_component
    (ctx : QuantumContext B) (H : CMatrix M M) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c : GraphComp H hH) (J : CMatrix M M)
    (hJ : J.IsHermitian) (hJne : J ≠ 0) (hJtr : J.trace = 0)
    (hJH : Matrix.trace (H * J) = 0)
    (hComm : H * J = J * H)
    (hSupp : ∀ i j, i ∉ compSet H hH c ∨ j ∉ compSet H hH c → J i j = 0) :
    ∃ X : CMatrix M M, InQuantumShadowKernel ctx.ω.matrix ctx.T X ∧
      (∀ i j, i ∉ compSet H hH c ∨ j ∉ compSet H hH c → X i j = 0) ∧
      X.trace = 0 ∧ (J * X).trace ≠ 0 := by
  let d (i : M) := J i i
  let D := Matrix.diagonal d
  let X := J - D
  have hXd (i : M) : X i i = 0 := by simp [X, D, d]
  have hTrace : X.trace = 0 := by simp [Matrix.trace, hXd]
  have hDX : (D * X).trace = 0 := by simp [Matrix.trace, D, Matrix.diagonal_mul, hXd]
  have hHD : (H * D).trace = 0 := by simp [Matrix.trace, D, Matrix.mul_diagonal, hDiag]
  have hKH : (H * X).trace = 0 := by simp [X, Matrix.mul_sub, Matrix.trace_sub, hJH, hHD]
  have hXs (i j : M) (he : i ∉ compSet H hH c ∨ j ∉ compSet H hH c) : X i j = 0 := by
    by_cases hij : i = j
    · subst j
      exact hXd i
    · simp [X, D, hSupp _ _ he, Matrix.diagonal_apply_ne _ hij]
  have hXherm : X.IsHermitian := by
    have hDherm : D.IsHermitian := by
      ext i j
      by_cases h : i = j
      · subst j
        simpa [D, d] using congrFun (congrFun hJ.eq i) i
      · simp [D, Matrix.conjTranspose_apply, h, Ne.symm h]
    exact hJ.sub hDherm
  have hXne : X ≠ 0 := by
    intro hz
    have hEq : J = D := sub_eq_zero.mp hz
    rw [hEq] at hComm
    have hd (i j : M) (he : H i j ≠ 0) : d i = d j := by
      apply mul_right_cancel₀ he
      have hh := congrFun (congrFun hComm i) j
      simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal] at hh
      simpa only [mul_comm (d j)] using hh.symm
    obtain ⟨i, hi⟩ := compSet_nonempty H hH c
    have hSame (j : M) (hj : j ∈ compSet H hH c) : d j = d i := by
      have h := (compOf_eq_iff H hH i j).mp
        ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
      clear hj
      induction h with
      | refl => rfl
      | @tail y z _ hy ih => exact (hd y z hy.2).symm.trans ih
    have hSum := hJtr
    change (∑ j : M, d j) = 0 at hSum
    have hDsum : (∑ j : M, d j) = (∑ j ∈ compSet H hH c, d i) := by
      rw [← Finset.sum_subset (Finset.subset_univ (compSet H hH c))]
      · exact Finset.sum_congr rfl hSame
      · intro j _ hj
        exact hSupp j j (.inl hj)
    rw [hDsum, Finset.sum_const, nsmul_eq_mul] at hSum
    have hc0 : ((compSet H hH c).card : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (Finset.card_pos.mpr ⟨i, hi⟩))
    have hi0 := (mul_eq_zero.mp hSum).resolve_left hc0
    apply hJne
    rw [hEq]
    ext j k
    by_cases hjk : j = k
    · subst k
      by_cases hj : j ∈ compSet H hH c
      · simp [D, hSame j hj, hi0]
      · simpa [D, d] using hSupp j j (.inl hj)
    · exact Matrix.diagonal_apply_ne _ hjk
  refine ⟨X, (hKern X).mpr ⟨hXd, hKH⟩, hXs, hTrace, ?_⟩
  have hForm : J = X + D := by simp [X]
  have hTr : (J * X).trace = (X * X).trace := by
    calc
      _ = ((X + D) * X).trace := congrArg (fun Y : CMatrix M M => (Y * X).trace) hForm
      _ = _ := by rw [Matrix.add_mul, Matrix.trace_add, hDX, add_zero]
  intro hz
  apply hXne
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  exact (congrArg (fun Y : CMatrix M M => (Y * X).trace) hXherm.eq).trans (hTr.symm.trans hz)


omit [Fintype B] [Nonempty B] in
private theorem coordinate_projection_union_disjoint (S T : Finset M) (h : Disjoint S T) :
    mediatorSupportProj (S ∪ T) = mediatorSupportProj S + mediatorSupportProj T := by
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ S
    · have hn : i ∉ T := fun ht => Finset.disjoint_left.mp h hi ht
      simp [mediatorSupportProj, hi, hn]
    · simp [mediatorSupportProj, hi]
  · simp [mediatorSupportProj, hij]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem liftA_add_eq (A D : Gate) : localLiftA (A + D) = localLiftA A + localLiftA D := by
  ext ⟨⟨a, b⟩, i⟩ ⟨⟨u, v⟩, j⟩
  simp [HeadlineShadowGQFTExclusion.localLiftA_apply, mul_add]

/-- PPT of the even G16 sandwich with two independent B unitaries on the
destination bins. The bin pullback has an identity part and a graph-invisible
control. No commutation between the two B unitaries is required. -/
theorem r3_ge3_g16A_two_bin_sandwich_ppt
    (ctx : QuantumContext B) (H : CMatrix M M) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c : GraphComp H hH) (g h : Gate) (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (T₀ T₁ : Finset M) (hDisj : Disjoint T₀ T₁)
    (hMove : g * ((1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj (compSet H hH c)) * gᴴ =
      (1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj (T₀ ∪ T₁))
    (U₀ U₁ : QMat)
    (hOn : localLiftB h * (Wproj (T₀ ∪ T₁)) =
      ((1 : CMatrix Qubit Qubit) ⊗ₖ U₀) ⊗ₖ mediatorSupportProj T₀ +
      ((1 : CMatrix Qubit Qubit) ⊗ₖ U₁) ⊗ₖ mediatorSupportProj T₁)
    (J : CMatrix M M) (hJh : J.IsHermitian) (hJne : J ≠ 0)
    (hJ : J * J = mediatorSupportProj (compSet H hH c))
    (hJtrace : J.trace = 0) (hJH : (H * J).trace = 0) (hComm : H * J = J * H)
    (hJS : ∀ i j, i ∉ compSet H hH c ∨ j ∉ compSet H hH c → J i j = 0)
    (hBin : gᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj T₀) * g =
      (1 / 2 : ℂ) • (((1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj (compSet H hH c)) +
        pauliZ ⊗ₖ J))
    (ρ : CMatrix M M) (hρ : ρ.PosSemidef)
    (hρS : ∀ i j, i ∉ compSet H hH c ∨ j ∉ compSet H hH c → ρ i j = 0) :
    let W := (localLiftA g)ᴴ * localLiftB h * localLiftA g
    (Classification.partialTranspose (partialTraceRight
      (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  let I := compSet H hH c
  let T := T₀ ∪ T₁
  let G := localLiftA g
  let L := localLiftB h
  let W := Gᴴ * L * G
  let A := Wproj I
  let D := (pauliZ ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ J
  let Bf (U : QMat) : WholeGate :=
    ((1 : CMatrix Qubit Qubit) ⊗ₖ U) ⊗ₖ (1 : CMatrix M M)
  have hW : W ∈ ctx.G := ctx.hG_mul _ (ctx.hG_mul _ (ctx.hG_adj _ hg) _ hh) _ hg
  have hU : Gᴴ * G = 1 := (ctx.hG_unit _ hg).1
  have hFull : G * A * Gᴴ = Wproj T := by
    simpa only [G, A, I, T, ← HeadlineShadowGQFTExclusion.localLiftA_mul,
      ← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose, localLiftA_kronecker,
      Matrix.one_kronecker_one] using congrArg localLiftA hMove
  have hInter : (Wproj T) * G = G * A := by
    rw [← hFull, Matrix.mul_assoc (G * A), hU, Matrix.mul_one]
  have hSum : (Wproj T₀) + (Wproj T₁) = Wproj T := by
    change ((1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj T₀) +
      ((1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj T₁) =
        ((1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj T)
    rw [← Matrix.kronecker_add, ← coordinate_projection_union_disjoint T₀ T₁ hDisj]
  have hQ₀ : Gᴴ * (Wproj T₀) * G = (1 / 2 : ℂ) • (A + D) := by
    simpa only [G, A, I, D, ← HeadlineShadowGQFTExclusion.localLiftA_mul,
      ← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose, localLiftA_kronecker,
      Matrix.one_kronecker_one, liftA_smul_eq, liftA_add_eq] using congrArg localLiftA hBin
  have hQ₁ : Gᴴ * (Wproj T₁) * G = (1 / 2 : ℂ) • (A - D) := by
    have hz := congrArg (fun P : WholeGate => Gᴴ * P * G) hSum
    change Gᴴ * ((Wproj T₀) + (Wproj T₁)) * G = Gᴴ * (Wproj T) * G at hz
    rw [Matrix.mul_add, Matrix.add_mul, hQ₀, Matrix.mul_assoc Gᴴ (Wproj T), hInter,
      ← Matrix.mul_assoc Gᴴ G, hU, Matrix.one_mul] at hz
    have he : (1 / 2 : ℂ) • (A + D) + (1 / 2 : ℂ) • (A - D) = A := by module
    exact add_left_cancel (hz.trans he.symm)
  have hFcomm (U : QMat) : Gᴴ * Bf U = Bf U * Gᴴ := by
    dsimp only [G, Bf]
    rw [HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact localLiftA_comm_siteB gᴴ U
  have hBf (U : QMat) (S : Finset M) : Bf U * (Wproj S) = ((1 : CMatrix Qubit Qubit) ⊗ₖ U) ⊗ₖ
      mediatorSupportProj S := by
    change (((1 : CMatrix Qubit Qubit) ⊗ₖ U) ⊗ₖ (1 : CMatrix M M)) *
      ((1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj S) = _
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hWA : W * A = Bf U₀ * (Gᴴ * (Wproj T₀) * G) +
      Bf U₁ * (Gᴴ * (Wproj T₁) * G) := by
    calc
      _ = Gᴴ * (L * (Wproj T)) * G := by simp only [W, Matrix.mul_assoc, hInter]
      _ = _ := by
        rw [show L * (Wproj T) = _ from hOn, ← hBf U₀ T₀, ← hBf U₁ T₁,
          Matrix.mul_add, Matrix.add_mul]
        have he (V : QMat) (P : WholeGate) :
            Gᴴ * (Bf V * P) * G = Bf V * (Gᴴ * P * G) := by
          rw [← Matrix.mul_assoc Gᴴ (Bf V) P, hFcomm]
          simp only [Matrix.mul_assoc]
        rw [he, he]
  have hShape : W * A =
      ((1 : CMatrix Qubit Qubit) ⊗ₖ ((1 / 2 : ℂ) • (U₀ + U₁))) ⊗ₖ mediatorSupportProj I +
      (pauliZ ⊗ₖ ((1 / 2 : ℂ) • (U₀ - U₁))) ⊗ₖ J := by
    rw [hWA, hQ₀, hQ₁]
    dsimp only [Bf, A, D]
    simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sub, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
    ext ⟨⟨a, b⟩, i⟩ ⟨⟨d, e⟩, j⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
      Matrix.sub_apply]
    ring
  obtain ⟨X, hX, hXS, hXtr, hXJ⟩ :=
    r3_g16_control_contrast_on_component ctx H hH hDiag hKern c J hJh hJne hJtrace hJH hComm hJS
  exact r3_g16_component_ppt_of_invisible_control ctx I W hW J hJh hJ
    1 ((1 / 2 : ℂ) • (U₀ + U₁)) pauliZ ((1 / 2 : ℂ) • (U₀ - U₁))
    hShape X hX hXS hXtr hXJ ρ hρ hρS

end ControlledPhaseReturn

set_option maxHeartbeats 550000 in
private theorem g16_image_rows_half_gram
    (ctx : QuantumContext B) (H : CMatrix M M) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (T : Finset M)
    (hT : g * ((1 : QMat) ⊗ₖ mediatorSupportProj (compSet H hH c)) * gᴴ =
      (1 : QMat) ⊗ₖ mediatorSupportProj T) :
    ∀ (a : Qubit) m, m ∈ T →
      let R : CMatrix Qubit M := fun b k => g (a, m) (b, k)
      R * Rᴴ = (1 / 2 : ℂ) • (1 : QMat) := by
  obtain ⟨hc4, _, z, _, e, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hZ, _⟩ :=
    r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c hc g hg hG
  obtain ⟨v₁, v₂, v₃, hon, h₁, h₂, hb, h₃, hNoniso, hLarge⟩ := hG
  let pkg := r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg
  let F := pkg.1
  have hAxis := g16_axis_from_component ctx H hH hDiag hNe hKern hSlice hr c hc g hg
    v₁ v₂ v₃ hon h₁ h₂ hb h₃ hNoniso hLarge
  obtain ⟨i, hi, j, _, hij, _, _, he, _⟩ := exists_two_neighbors_in_large_component H hH c hc
  have hic := (Finset.mem_filter.mp hi).2
  have hjc := ((compOf_eq_iff H hH i j).mpr (Relation.ReflTransGen.single ⟨hij, he⟩)).symm.trans hic
  have hSm := hNoniso c i j hic hjc he
  have hGl := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hGr := localLiftA_unitary_right g (ctx.hG_unit _ hg).2
  obtain ⟨_, _, _, _, _, _, _, _, hPull, _⟩ :=
    r3_g16_comp_K_props H hH hDiag g hGl hGr F pkg.2.1 pkg.2.2.1 pkg.2.2.2
      v₁ v₂ v₃ hon h₁ h₂ hb h₃ c hc hSm (hLarge c hc)
  obtain ⟨_, _, hBell⟩ := r3_g16_half_sector_le2_and_bell ctx hr H hH hDiag hNe hKern hSlice g hg
    v₁ v₂ v₃ hon h₁ h₂ hb h₃ c hc hSm (hLarge c hc)
  let P : CMatrix M M := Matrix.diagonal (fun k => if compOf H hH k = c then 1 else 0)
  let K : CMatrix M M := fun i j => if compOf H hH i = c ∧ compOf H hH j = c then F.A v₃ i j else 0
  let J : CMatrix M M := fun i j => if compOf H hH i = c ∧ compOf H hH j = c then ((z / 2 : ℝ) : ℂ) * H i j else 0
  let Q := pauliVec v₃
  let P' := mediatorSupportProj T
  change (gᴴ * (Q ⊗ₖ (1 : CMatrix M M)) * g) * ((1 : QMat) ⊗ₖ P) =
    (1 : QMat) ⊗ₖ K at hPull
  change (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) * ((1 : QMat) ⊗ₖ P) =
    (e : ℂ) • ((1 : QMat) ⊗ₖ J) at hZ
  have hMove : g * ((1 : QMat) ⊗ₖ P) * gᴴ = (1 : QMat) ⊗ₖ P' := by
    simpa [P, P', mediatorSupportProj, compSet] using hT
  have hKdiag (i : M) : K i i = 0 := by
    have hElem (L : CMatrix M M) : (((1 : QMat) ⊗ₖ L) (0, i) (0, i)) = L i i := by
      simp [Matrix.kroneckerMap_apply]
    have hJdiag : J i i = 0 := by simp [J, hDiag]
    rcases hAxis with h | h
    · change Q = pauliZ at h
      rw [h, hZ] at hPull
      have heq := congrFun (congrFun hPull (0, i)) (0, i)
      simpa only [Matrix.smul_apply, hElem, hJdiag, smul_zero] using heq.symm
    · change Q = -pauliZ at h
      rw [h, neg_kronecker_left, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, hZ] at hPull
      have heq := congrFun (congrFun hPull (0, i)) (0, i)
      simpa only [Matrix.neg_apply, Matrix.smul_apply, hElem, hJdiag, smul_zero, neg_zero] using heq.symm
  have hTrP : P.trace = 4 := by
    simp only [P, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq, ← Finset.sum_filter]
    change (∑ _ ∈ compSet H hH c, (1 : ℂ)) = 4
    simp [hc4]
  have hTrK : K.trace = 0 := by simp [Matrix.trace, hKdiag]
  have hPush : g * ((1 : QMat) ⊗ₖ K) * gᴴ = Q ⊗ₖ P' := by
    rw [← hPull]
    calc
      _ = (Q ⊗ₖ (1 : CMatrix M M)) * (g * ((1 : QMat) ⊗ₖ P) * gᴴ) := by
        simp only [← Matrix.mul_assoc, hGr, Matrix.one_mul]
      _ = _ := by rw [hMove, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  intro a m hm
  have hChoose : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      (1 / 2 : ℂ) • ((1 : QMat) + (s : ℂ) • Q) = Matrix.single a a 1 := by
    change pauliVec v₃ = pauliZ ∨ pauliVec v₃ = -pauliZ at hAxis
    change pauliVec v₃ = _ ∨ pauliVec v₃ = _ at hAxis
    have hChoose' (Q' : QMat) (hs : Q' = pauliZ ∨ Q' = -pauliZ) :
        ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
          (1 / 2 : ℂ) • ((1 : QMat) + (s : ℂ) • Q') = Matrix.single a a 1 := by
      fin_cases a <;> rcases hs with hs | hs
      · refine ⟨1, Or.inl rfl, ?_⟩
        rw [hs]
        ext b d
        fin_cases b <;> fin_cases d <;> norm_num [pauliZ, Matrix.single_apply]
      · refine ⟨-1, Or.inr rfl, ?_⟩
        rw [hs]
        ext b d
        fin_cases b <;> fin_cases d <;> norm_num [pauliZ, Matrix.single_apply]
      · refine ⟨-1, Or.inr rfl, ?_⟩
        rw [hs]
        ext b d
        fin_cases b <;> fin_cases d <;> norm_num [pauliZ, Matrix.single_apply]
      · refine ⟨1, Or.inl rfl, ?_⟩
        rw [hs]
        ext b d
        fin_cases b <;> fin_cases d <;> norm_num [pauliZ, Matrix.single_apply]
    exact hChoose' Q hAxis
  obtain ⟨s, hs, hWire⟩ := hChoose
  let Ps := (1 / 2 : ℂ) • (P + (s : ℂ) • K)
  let Qs := (1 / 2 : ℂ) • ((1 : QMat) + (s : ℂ) • Q)
  obtain ⟨_, J', _, _, hJs, _, _, _, _, _, hB⟩ := hBell s hs
  change g * ((1 : QMat) ⊗ₖ Ps) * gᴴ = Qs ⊗ₖ J' at hJs
  have hPushPs : g * ((1 : QMat) ⊗ₖ Ps) * gᴴ = Qs ⊗ₖ P' := by
    simp only [Ps, Matrix.kronecker_smul, Matrix.kronecker_add, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hMove, hPush, Qs, Matrix.add_kronecker,
      Matrix.smul_kronecker]
  have hJ' : J' = P' := by
    have hh := hJs.symm.trans hPushPs
    change (Qs : QMat) ⊗ₖ J' = Qs ⊗ₖ P' at hh
    change Qs = Matrix.single a a 1 at hWire
    rw [hWire] at hh
    ext i j
    simpa [Matrix.kroneckerMap_apply, Matrix.single_apply] using congrFun (congrFun hh (a, i)) (a, j)
  have hTracePs : Ps.trace = 2 := by
    simp [Ps, Matrix.trace_smul, Matrix.trace_add, hTrP, hTrK]
    norm_num
  obtain ⟨_, _, _, _, _, hRows⟩ := hB.2 hTracePs
  let u : Qubit → ℂ := fun b => if b = a then 1 else 0
  have hu (b d : Qubit) : Qs b d = u b * star (u d) := by
    rw [show Qs = Matrix.single a a 1 from hWire]
    by_cases hb : b = a <;> by_cases hd : d = a <;>
      simp [u, hb, hd, eq_comm (a := a)]
  have hm' : J' m m = 1 := by simp [hJ', P', mediatorSupportProj, hm]
  have h := hRows u hu m hm'
  let R : CMatrix Qubit M := fun b k => g (a, m) (b, k)
  have hRow : (fun (b : Qubit) (j : M) => ∑ r : Qubit, star (u r) * g (r, m) (b, j)) = R := by
    ext b j
    simp [u, R, apply_ite star, ite_mul]
  change (show CMatrix Qubit M from fun b j => ∑ r : Qubit, star (u r) * g (r, m) (b, j)) *
    (fun (b : Qubit) (j : M) => ∑ r : Qubit, star (u r) * g (r, m) (b, j))ᴴ =
      (1 / 2 : ℂ) • (1 : QMat) at h
  rwa [hRow] at h


section MatchingImage

local notation "Qproj" => fun (S : Finset M) => (1 : QMat) ⊗ₖ mediatorSupportProj S
local notation "Zgate" => pauliZ ⊗ₖ (1 : CMatrix M M)
local notation "Xgate" => pauliX ⊗ₖ (1 : CMatrix M M)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem kron_pure_matrix_entry (A : QMat) (X : CMatrix M M)
    (a b : Qubit) (i j : M) : (A ⊗ₖ X) (a, i) (b, j) = A a b * X i j := rfl

omit [Nonempty B] in
set_option maxHeartbeats 500000 in
private theorem matching_image_X_offdiag_zero
    (H : CMatrix M M) (g : Gate) (hG : gᴴ * g = 1)
    (S T : Finset M)
    (hMove : g * (Qproj S) * gᴴ = Qproj T)
    (K : CMatrix M M) (hK : ∀ i j, K i j =
      if i ∈ T ∧ j ∈ T then H i j else 0)
    (γ : ℂ) (hγ : γ ≠ 0)
    (hPull : (Qproj T) * (g * Zgate * gᴴ) = γ • ((1 : QMat) ⊗ₖ K))
    (m n : M) (hm : m ∈ T) (hn : n ∈ T) (hedge : H m n ≠ 0)
    (hRow : ∀ j : M, j ≠ n → H m j = 0)
    (hGram : let R : CMatrix Qubit M := fun b k => g (0, m) (b, k)
      R * Rᴴ = (1 / 2 : ℂ) • (1 : QMat)) :
    (g * (pauliX ⊗ₖ mediatorSupportProj S) * gᴴ) (0, m) (0, n) = 0 := by
  let P := mediatorSupportProj S
  have hInter : (Qproj T) * g = g * (Qproj S) := by
    rw [← hMove, Matrix.mul_assoc (g * (Qproj S)), hG, Matrix.mul_one]
  have hOutside (a b : Qubit) (k l : M) (hk : k ∈ T) (hl : l ∉ S) :
      g (a, k) (b, l) = 0 := by
    have he := congrFun (congrFun hInter (a, k)) (b, l)
    change (((1 : QMat) ⊗ₖ mediatorSupportProj T) * g) (a, k) (b, l) =
      (g * ((1 : QMat) ⊗ₖ mediatorSupportProj S)) (a, k) (b, l) at he
    rwa [kronecker_support_diagonal, kronecker_support_diagonal, Matrix.diagonal_mul,
      Matrix.mul_diagonal, if_pos hk, if_neg hl, one_mul, mul_zero] at he
  let edgePhase := γ * H m n
  have hedgePhase : edgePhase ≠ 0 := mul_ne_zero hγ hedge
  have hRel (b : Qubit) (i : M) : g (0, m) (b, i) * pauliZ b b = edgePhase * g (0, n) (b, i) := by
    have he := congrArg (· * g) hPull
    change ((Qproj T) * (g * Zgate * gᴴ)) * g =
      (γ • ((1 : QMat) ⊗ₖ K)) * g at he
    have hl : ((Qproj T) * (g * Zgate * gᴴ)) * g = (Qproj T) * (g * Zgate) := by
      simp only [Matrix.mul_assoc, hG, Matrix.mul_one]
    rw [hl, Matrix.smul_mul] at he
    have hp := congrFun (congrFun he (0, m)) (b, i)
    change (((1 : QMat) ⊗ₖ mediatorSupportProj T) * (g * Zgate)) (0, m) (b, i) =
      (γ • (((1 : QMat) ⊗ₖ K) * g)) (0, m) (b, i) at hp
    rw [kronecker_support_diagonal, Matrix.diagonal_mul, if_pos hm, one_mul, diag_pauliZ_tensor_one,
      Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul] at hp
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at hp
    rw [Fin.sum_univ_two] at hp
    norm_num [kron_pure_matrix_entry, Matrix.one_apply] at hp
    have hOnly : (∑ j : M, K m j * g (0, j) (b, i)) = H m n * g (0, n) (b, i) := by
      rw [Finset.sum_eq_single n]
      · simp [hK, hm, hn]
      · intro j _ hj
        simp [hK, hRow _ hj]
      · simp
    rw [hOnly] at hp
    simpa only [edgePhase, mul_assoc] using hp
  let R : CMatrix Qubit M := fun b k => g (0, m) (b, k)
  have h01 : (∑ i : M, R 0 i * star (R 1 i)) = 0 := by
    have h := congrFun (congrFun hGram 0) 1
    simpa [R, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  have h10 : (∑ i : M, R 1 i * star (R 0 i)) = 0 := by
    have h := congrFun (congrFun hGram 1) 0
    simpa [R, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  have hXp (a : Qubit) (i : M) :
      ((pauliX ⊗ₖ P) * gᴴ) (a, i) (0, n) =
      ∑ d : Qubit, pauliX a d * ((if i ∈ S then 1 else 0) * star (g (0, n) (d, i))) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [P, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]
    · intro j _ hj
      simp [P, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hj)]
    · simp
  change (g * (pauliX ⊗ₖ P) * gᴴ) (0, m) (0, n) = 0
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [hXp]
  have he (a : Qubit) (i : M) : g (0, m) (a, i) *
      (∑ d : Qubit, pauliX a d * ((if i ∈ S then 1 else 0) * star (g (0, n) (d, i)))) =
      ∑ d : Qubit, pauliX a d * (g (0, m) (a, i) * star (g (0, n) (d, i))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hi : i ∈ S
    · simp [hi, mul_left_comm]
    · simp [hOutside _ _ _ _ hm hi]
  simp_rw [he]
  rw [Fin.sum_univ_two]
  have hSum₀ (i : M) : (∑ d : Qubit, pauliX 0 d *
      (g (0, m) (0, i) * star (g (0, n) (d, i)))) =
      g (0, m) (0, i) * star (g (0, n) (1, i)) := by
    norm_num [Fin.sum_univ_two, pauliX]
  have hSum₁ (i : M) : (∑ d : Qubit, pauliX 1 d *
      (g (0, m) (1, i) * star (g (0, n) (d, i)))) =
      g (0, m) (1, i) * star (g (0, n) (0, i)) := by
    norm_num [Fin.sum_univ_two, pauliX]
  simp_rw [hSum₀, hSum₁]
  have hStar₀ (i : M) : star edgePhase * star (g (0, n) (0, i)) = star (g (0, m) (0, i)) := by
    have hh := congrArg star (hRel 0 i)
    simpa [pauliZ, star_mul', mul_comm] using hh.symm
  have hStar₁ (i : M) : star edgePhase * star (g (0, n) (1, i)) = -star (g (0, m) (1, i)) := by
    have hh := congrArg star (hRel 1 i)
    simpa [pauliZ, star_mul', mul_comm] using hh.symm
  apply mul_left_cancel₀ (star_ne_zero.mpr hedgePhase)
  rw [mul_zero, mul_add]
  simp_rw [Finset.mul_sum]
  have hTerm₀ (i : M) : star edgePhase * (g (0, m) (0, i) * star (g (0, n) (1, i))) =
      -(R 0 i * star (R 1 i)) := by
    rw [mul_left_comm, hStar₁, mul_neg]
  have hTerm₁ (i : M) : star edgePhase * (g (0, m) (1, i) * star (g (0, n) (0, i))) =
      R 1 i * star (R 0 i) := by
    rw [mul_left_comm, hStar₀]
  simp_rw [hTerm₀, hTerm₁, Finset.sum_neg_distrib]
  rw [h01, h10, neg_zero, add_zero]


omit [DecidableEq B] [Nonempty B] in
private theorem pauli_mask_trace_control
    (P J E : CMatrix M M)
    (V : Gate)
    (hV : V = (1 / 2 : ℂ) • (((1 : QMat) ⊗ₖ P) + pauliZ ⊗ₖ J)) :
    Matrix.trace ((pauliZ ⊗ₖ E) * V) = Matrix.trace (E * J) := by
  have hZZ : pauliZ * pauliZ = (1 : QMat) := by
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, pauliZ]
  have hZtrace : pauliZ.trace = 0 := by norm_num [Matrix.trace, Fin.sum_univ_two, pauliZ]
  have hItrace : (1 : QMat).trace = 2 := by norm_num [Matrix.trace, Fin.sum_univ_two]
  rw [hV, Matrix.mul_smul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, hZZ, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_kronecker,
    Matrix.trace_kronecker, hZtrace, hItrace, zero_mul, zero_add, smul_eq_mul]
  ring

omit [Nonempty B] in
set_option maxHeartbeats 550000 in
private theorem complementary_qubit_projection_blocks
    (S : Finset M) (Q : Gate)
    (hQ : Q.IsHermitian) (hQsq : Q * Q = Q)
    (hQrow : (Qproj S) * Q = Q) (hQcol : Q * (Qproj S) = Q)
    (hZ : Zgate * Q = Q * Zgate)
    (hX : Xgate * Q * Xgate = Qproj S - Q) :
    ∃ J : CMatrix M M, J.IsHermitian ∧ J * J = mediatorSupportProj S ∧
      (∀ i j, i ∉ S ∨ j ∉ S → J i j = 0) ∧
      Q = (1 / 2 : ℂ) • ((Qproj S) + pauliZ ⊗ₖ J) := by
  let P := mediatorSupportProj S
  let A : CMatrix M M := fun i j => Q (0, i) (0, j)
  let B₁ : CMatrix M M := fun i j => Q (1, i) (1, j)
  have hP : P * P = P := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : i ∈ S <;> simp [P, mediatorSupportProj, hi]
    · simp [P, mediatorSupportProj, hij]
  have hOutside (a b : Qubit) (i j : M) (h : i ∉ S ∨ j ∉ S) : Q (a, i) (b, j) = 0 := by
    rcases h with hi | hj
    · have he := congrFun (congrFun hQrow (a, i)) (b, j)
      change (((1 : QMat) ⊗ₖ mediatorSupportProj S) * Q) (a, i) (b, j) =
        Q (a, i) (b, j) at he
      rw [kronecker_support_diagonal, Matrix.diagonal_mul, if_neg hi, zero_mul] at he
      exact he.symm
    · have he := congrFun (congrFun hQcol (a, i)) (b, j)
      change (Q * ((1 : QMat) ⊗ₖ mediatorSupportProj S)) (a, i) (b, j) =
        Q (a, i) (b, j) at he
      rw [kronecker_support_diagonal, Matrix.mul_diagonal, if_neg hj, mul_zero] at he
      exact he.symm
  have hOff (a b : Qubit) (i j : M) (hab : a ≠ b) : Q (a, i) (b, j) = 0 := by
    have he := congrFun (congrFun hZ (a, i)) (b, j)
    rw [diag_pauliZ_tensor_one, Matrix.diagonal_mul, Matrix.mul_diagonal] at he
    have hn : pauliZ a a - pauliZ b b ≠ 0 := by
      fin_cases a <;> fin_cases b <;> norm_num [pauliZ] at *
    exact (mul_eq_zero.mp (show (pauliZ a a - pauliZ b b) * Q (a, i) (b, j) = 0 by
      linear_combination he)).resolve_left hn
  have hA : A.IsHermitian := by
    ext i j
    simpa only [Matrix.conjTranspose_apply] using congrFun (congrFun hQ.eq (0, i)) (0, j)
  have hAA : A * A = A := by
    ext i j
    have he := congrFun (congrFun hQsq (0, i)) (0, j)
    simpa [A, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, hOff] using he
  have hPA : P * A = A := by
    ext i j
    by_cases hi : i ∈ S <;> simp [P, A, mediatorSupportProj, Matrix.diagonal_mul, hi, hOutside, Or.inl]
  have hAP : A * P = A := by
    ext i j
    by_cases hj : j ∈ S <;> simp [P, A, mediatorSupportProj, Matrix.mul_diagonal, hj, hOutside, Or.inr]
  have hB₁ : B₁ = P - A := by
    ext i j
    have h := congrFun (congrFun hX (0, i)) (0, j)
    have hLeft (q : Qubit × M) : (Xgate * Q) (0, i) q = Q (1, i) q := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp [Matrix.kroneckerMap_apply, pauliX, Matrix.one_apply, ite_mul]
    have hEntry : (Xgate * Q * Xgate) (0, i) (0, j) = B₁ i j := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp_rw [hLeft]
      simp [B₁, Matrix.kroneckerMap_apply, pauliX, Matrix.one_apply, mul_ite, eq_comm]
    rw [hEntry] at h
    simpa [P, A, Matrix.kroneckerMap_apply] using h
  let J := (2 : ℂ) • A - P
  have hJh : J.IsHermitian := by
    change (((2 : ℂ) • A - P)ᴴ) = _
    simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hA.eq,
      (coordinate_projection_selfadjoint S).eq, P, J]
  have hJJ : J * J = P := by
    simp only [J, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      hAA, hAP, hPA, hP]
    module
  have hJS (i j : M) (he : i ∉ S ∨ j ∉ S) : J i j = 0 := by
    have hz : P i j = 0 := by
      by_cases hij : i = j
      · subst j
        have hi : i ∉ S := he.elim (fun h => h) (fun h => h)
        simp [P, mediatorSupportProj, hi]
      · exact Matrix.diagonal_apply_ne _ hij
    simp [J, A, hOutside _ _ _ _ he, hz]
  refine ⟨J, hJh, hJJ, hJS, ?_⟩
  ext ⟨a, i⟩ ⟨b, j⟩
  fin_cases a <;> fin_cases b
  · simp [Matrix.kroneckerMap_apply, pauliZ, P, J, A]
  · simp [Matrix.kroneckerMap_apply, pauliZ, hOff]
  · simp [Matrix.kroneckerMap_apply, pauliZ, hOff]
  · change B₁ i j = _
    rw [hB₁]
    simp [Matrix.kroneckerMap_apply, pauliZ, P, J, A]
    ring


omit [Nonempty B] in
private theorem hermitian_square_support (J : CMatrix M M) (S : Finset M)
    (hJh : J.IsHermitian) (hJ : J * J = mediatorSupportProj S) :
    ∀ i j, i ∉ S ∨ j ∉ S → J i j = 0 := by
  have hRow (i : M) (hi : i ∉ S) : ∀ j, J i j = 0 := by
    have h := congrFun (congrFun hJ i) i
    change (J * J) i i = mediatorSupportProj S i i at h
    have hj (j : M) : J j i = star (J i j) := by
      simpa only [Matrix.conjTranspose_apply] using (congrFun (congrFun hJh.eq j) i).symm
    rw [Matrix.mul_apply, show mediatorSupportProj S i i = 0 by simp [mediatorSupportProj, hi]] at h
    simp_rw [hj, Complex.star_def, Complex.mul_conj] at h
    have hr := congrArg Complex.re h
    simp only [Complex.re_sum, Complex.ofReal_re, Complex.zero_re] at hr
    exact fun j => Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => Complex.normSq_nonneg (J i k)).mp hr j (Finset.mem_univ j))
  intro i j he
  rcases he with hi | hj
  · exact hRow i hi j
  · simpa only [Matrix.conjTranspose_apply, hRow j hj i, star_zero]
      using (congrFun (congrFun hJh.eq i) j).symm

omit [Nonempty B] in
private theorem hermitian_rows_at_pair_swap (Y : CMatrix M M) (T₀ T₁ : Finset M)
    (hY : ∀ i j, i ∉ T₀ ∪ T₁ ∨ j ∉ T₀ ∪ T₁ → Y i j = 0)
    (hI : ∀ i ∈ T₀, ∀ j ∈ T₀, Y i j = 0)
    (hII : ∀ i ∈ T₁, ∀ j ∈ T₁, Y i j = 0) :
    Y * mediatorSupportProj T₀ = mediatorSupportProj T₁ * Y := by
  ext i j
  rw [mediatorSupportProj, mediatorSupportProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hj : j ∈ T₀ <;> by_cases hi : i ∈ T₁
  · simp [hj, hi]
  · have hz : Y i j = 0 := by
      by_cases hi₀ : i ∈ T₀
      · exact hI _ hi₀ _ hj
      · exact hY _ _ (.inl (by simp [hi, hi₀]))
    simp [hj, hi, hz]
  · have hz : Y i j = 0 := by
      by_cases hj₁ : j ∈ T₁
      · exact hII _ hi _ hj₁
      · exact hY _ _ (.inr (by simp [hj, hj₁]))
    simp [hj, hi, hz]
  · simp [hj, hi]

omit [Nonempty B] in
private theorem support_proj_commutes_closed_H (H : CMatrix M M) (hH : H.IsHermitian)
    (S : Finset M) (hS : ∀ i ∈ S, ∀ j ∉ S, H i j = 0) :
    mediatorSupportProj S * H = H * mediatorSupportProj S := by
  ext i j
  rw [mediatorSupportProj, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · simp [hi, hj]
  · simp [hi, hj, hS _ hi _ hj]
  · have hs := congrFun (congrFun hH.eq i) j
    simp only [Matrix.conjTranspose_apply, hS _ hj _ hi, star_zero] at hs
    simp [hi, hj, hs.symm]
  · simp [hi, hj]

omit [Nonempty B] in
private theorem support_proj_mul_of_subset {E F : Finset M} (hEF : E ⊆ F) :
    mediatorSupportProj F * mediatorSupportProj E = mediatorSupportProj E ∧
      mediatorSupportProj E * mediatorSupportProj F = mediatorSupportProj E := by
  have hprod : mediatorSupportProj F * mediatorSupportProj E = mediatorSupportProj E := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : i ∈ E
      · simp [mediatorSupportProj, hi, hEF hi]
      · simp [mediatorSupportProj, hi]
    · simp [mediatorSupportProj, hij]
  refine ⟨hprod, ?_⟩
  simpa only [Matrix.conjTranspose_mul, (coordinate_projection_selfadjoint E).eq,
    (coordinate_projection_selfadjoint F).eq] using congrArg Matrix.conjTranspose hprod

set_option maxHeartbeats 1100000 in
/-- Pulling back one edge of a two-edge G16 image gives complementary
A blocks. Their difference is a traceless graph-invisible involution on
the original large component. -/
theorem r3_ge3_g16A_matching_image_invisible_control
    (ctx : QuantumContext B) (H : CMatrix M M) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (T₀ T₁ : Finset M) (hD : Disjoint T₀ T₁)
    (hCard₀ : T₀.card = 2) (hCard₁ : T₁.card = 2)
    (hClosed₀ : ∀ i ∈ T₀, ∀ j ∉ T₀, H i j = 0)
    (hClosed₁ : ∀ i ∈ T₁, ∀ j ∉ T₁, H i j = 0)
    (hmov : g * (Qproj (compSet H hH c)) * gᴴ = Qproj (T₀ ∪ T₁)) :
    ∃ J : CMatrix M M, J.IsHermitian ∧ J * J = mediatorSupportProj (compSet H hH c) ∧
      J ≠ 0 ∧ J.trace = 0 ∧ (H * J).trace = 0 ∧ H * J = J * H ∧
      (∀ i j, i ∉ compSet H hH c ∨ j ∉ compSet H hH c → J i j = 0) ∧
      gᴴ * (Qproj T₀) * g =
        (1 / 2 : ℂ) • ((Qproj (compSet H hH c)) + pauliZ ⊗ₖ J) := by
  let S := compSet H hH c
  let T := T₀ ∪ T₁
  let P := mediatorSupportProj S
  let R := mediatorSupportProj T
  let P0 := mediatorSupportProj T₀
  let P1 := mediatorSupportProj T₁
  let A := Qproj S
  let L := Qproj T₀
  let L' := Qproj T₁
  let RT := Qproj T
  let Hc := P * H * P
  let Ht := R * H * R
  let Zs := pauliZ ⊗ₖ P
  let Xs := pauliX ⊗ₖ P
  let K := (1 : QMat) ⊗ₖ Hc
  let Q := gᴴ * L * g
  have hGU := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hGR := localLiftA_unitary_right g (ctx.hG_unit _ hg).2
  obtain ⟨_, _, κ, τ, e, f, T', Y, hκ, hτ, _, he, hf, _, hNoniso, _, _, _, hTransport,
    _, hZin, hZout, hZoutR, hYh, hYsq, hYd, _, hX, _⟩ :=
    r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c hc g hg hG
  have hEqPc : Matrix.diagonal (fun i => if compOf H hH i = c then (1 : ℂ) else 0) = P := by
    simp [P, S, compSet, mediatorSupportProj]
  rw [hEqPc] at hTransport hZin hX
  have hEqT : T' = T := by
    have hT' : (Qproj T') = RT := hTransport.symm.trans hmov
    change ((1 : QMat) ⊗ₖ mediatorSupportProj T') = ((1 : QMat) ⊗ₖ mediatorSupportProj T) at hT'
    ext i
    have h := congrFun (congrFun hT' (0, i)) (0, i)
    simp only [kron_pure_matrix_entry, Matrix.one_apply_eq, one_mul, mediatorSupportProj,
      Matrix.diagonal_apply_eq] at h
    by_cases h₁ : i ∈ T' <;> by_cases h₂ : i ∈ T <;>
      simp [h₁, h₂] at h ⊢
  rw [hEqT] at hNoniso hZout hZoutR hYsq
  have hMov : g * A * gᴴ = RT := hmov
  have hHC : (fun i j => if compOf H hH i = c ∧ compOf H hH j = c
      then ((κ / 2 : ℝ) : ℂ) * H i j else 0) = ((κ / 2 : ℝ) : ℂ) • Hc := by
    ext i j
    by_cases hi : compOf H hH i = c <;> by_cases hj : compOf H hH j = c <;>
      simp [Hc, P, S, compSet, mediatorSupportProj, hi, hj, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hHT : (Matrix.of fun i j => if i ∈ T ∧ j ∈ T then ((τ / 2 : ℝ) : ℂ) * H i j else 0) =
      ((τ / 2 : ℝ) : ℂ) • Ht := by
    ext i j
    by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;>
      simp [Ht, R, mediatorSupportProj, hi, hj, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [hHC] at hZin
  rw [hHT] at hZout hZoutR
  let ζ := (e : ℂ) * ((κ / 2 : ℝ) : ℂ)
  let γ := (f : ℂ) * ((τ / 2 : ℝ) : ℂ)
  have hζ : ζ ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (by rcases he with h | h <;> simp [h]))
      (Complex.ofReal_ne_zero.mpr (div_ne_zero hκ two_ne_zero))
  have hγ : γ ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (by rcases hf with h | h <;> simp [h]))
      (Complex.ofReal_ne_zero.mpr (div_ne_zero hτ two_ne_zero))
  have hZfrom : (gᴴ * Zgate * g) * A = ζ • K := by
    simpa only [ζ, K, A, Matrix.kronecker_smul, smul_smul] using hZin
  have hZinto : RT * (g * Zgate * gᴴ) = γ • ((1 : QMat) ⊗ₖ Ht) := by
    simpa only [γ, RT, R, Matrix.kronecker_smul, smul_smul] using hZout
  have hZintoR : (g * Zgate * gᴴ) * RT = γ • ((1 : QMat) ⊗ₖ Ht) := by
    simpa only [γ, RT, R, Matrix.kronecker_smul, smul_smul] using hZoutR
  let push (D : Gate) := g * D * gᴴ
  have hPushInj : Function.Injective push := qubit_conjugation_injective g hGU
  have hMul (D E : Gate) : push (D * E) = push D * push E := by
    simp only [push, Matrix.mul_assoc, ← Matrix.mul_assoc gᴴ g, hGU, Matrix.one_mul]
  have hPushTrace (D : Gate) : (push D).trace = D.trace := by
    rw [show push D = g * D * gᴴ from rfl, Matrix.trace_mul_comm (g * D) gᴴ,
      ← Matrix.mul_assoc, hGU, Matrix.one_mul]
  have hPushQ : push Q = L := by
    simp only [push, Q, Matrix.mul_assoc, hGR, Matrix.mul_one,
      ← Matrix.mul_assoc g gᴴ, Matrix.one_mul]
  have hPushA : push A = RT := hMov
  have hZsEq : Zgate * A = Zs ∧ A * Zgate = Zs := by
    constructor <;> rw [← Matrix.mul_kronecker_mul] <;> simp [Zs, P]
  have hXsEq : Xgate * A = Xs ∧ A * Xgate = Xs := by
    constructor <;> rw [← Matrix.mul_kronecker_mul] <;> simp [Xs, P]
  have hPushZ : push Zs = γ • ((1 : QMat) ⊗ₖ Ht) := by
    rw [← hZsEq.1, hMul, hPushA]
    exact hZintoR
  have hPushK : push K = ζ⁻¹ • (pauliZ ⊗ₖ R) := by
    have heq : ζ • push K = pauliZ ⊗ₖ R := by
      have heq := congrArg push hZfrom
      rw [hMul, hPushA] at heq
      change (g * (gᴴ * Zgate * g) * gᴴ) * RT = g * (ζ • K) * gᴴ at heq
      rw [Matrix.mul_smul, Matrix.smul_mul] at heq
      have hz : g * (gᴴ * Zgate * g) * gᴴ = Zgate := by
        simp only [Matrix.mul_assoc, hGR, Matrix.mul_one,
          ← Matrix.mul_assoc g gᴴ, Matrix.one_mul]
      rw [hz, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul] at heq
      exact heq.symm
    rw [← heq, smul_smul, inv_mul_cancel₀ hζ, one_smul]
  have hPushX : push Xs = pauliZ ⊗ₖ Y := hX
  have hR0 : R * P0 = P0 ∧ P0 * R = P0 := support_proj_mul_of_subset Finset.subset_union_left
  have hR1 : R * P1 = P1 ∧ P1 * R = P1 := support_proj_mul_of_subset Finset.subset_union_right
  have hQA : A * Q = Q ∧ Q * A = Q := by
    have hLR : RT * L = L ∧ L * RT = L := by
      constructor <;> rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
      · rw [hR0.1]
      · rw [hR0.2]
    constructor <;> apply hPushInj
    · rw [hMul A Q, hPushA, hPushQ]
      exact hLR.1
    · rw [hMul Q A, hPushA, hPushQ]
      exact hLR.2
  have hYsupp := hermitian_square_support Y T hYh hYsq
  have hInPair (E : Finset M) (hET : E ⊆ T) (hCard : E.card = 2)
      (hClosed : ∀ i ∈ E, ∀ j ∉ E, H i j = 0) :
      ∀ i ∈ E, ∀ j ∈ E, Y i j = 0 := by
    intro i hi j hj
    by_cases hij : i = j
    · subst j
      exact hYd i
    have hSet : E = {i, j} := by
      have hSub : ({i, j} : Finset M) ⊆ E := by simp [Finset.insert_subset, hi, hj]
      exact (Finset.eq_of_subset_of_card_le hSub (by simp [hCard, Finset.card_pair hij])).symm
    have hRow (k : M) (hk : k ≠ j) : H i k = 0 := by
      by_cases h : k = i
      · subst k; exact hDiag i
      · exact hClosed _ hi _ (by simp [hSet, h, hk])
    have he : H i j ≠ 0 := by
      obtain ⟨k, _, hk⟩ := hNoniso i (hET hi)
      by_cases h : k = j
      · simpa only [h] using hk
      · exact (hk (hRow _ h)).elim
    have hGram := g16_image_rows_half_gram ctx H hH hDiag hNe hKern hSlice hr c hc g hg hG T hmov
      0 i (hET hi)
    have hK (a b : M) : Ht a b = if a ∈ T ∧ b ∈ T then H a b else 0 := by
      by_cases ha : a ∈ T <;> by_cases hb : b ∈ T <;>
        simp [Ht, R, mediatorSupportProj, Matrix.diagonal_mul, Matrix.mul_diagonal, ha, hb]
    have hZero := matching_image_X_offdiag_zero H g hGU S T hmov Ht hK γ hγ hZinto
      i j (hET hi) (hET hj) he hRow hGram
    change (push Xs) (0, i) (0, j) = 0 at hZero
    rwa [hPushX, kron_pure_matrix_entry, show pauliZ 0 0 = 1 by simp [pauliZ], one_mul] at hZero
  have h0 := hInPair T₀ Finset.subset_union_left hCard₀ hClosed₀
  have h1 := hInPair T₁ Finset.subset_union_right hCard₁ hClosed₁
  have hYL : Y * P0 = P1 * Y := hermitian_rows_at_pair_swap Y T₀ T₁ hYsupp h0 h1
  have hYLY : Y * P0 * Y = P1 := by
    change Y * Y = R at hYsq
    rw [hYL, Matrix.mul_assoc, hYsq]
    exact hR1.2
  have hLt : L + L' = RT := by
    rw [← Matrix.kronecker_add, ← coordinate_projection_union_disjoint _ _ hD]
  have hXQ : Xgate * Q * Xgate = A - Q := by
    have hm : Xgate * Q * Xgate = Xs * Q * Xs := by
      have hl : Xs * Q = Xgate * Q := by
        calc
          Xs * Q = (Xgate * A) * Q := congrArg (· * Q) hXsEq.1.symm
          _ = Xgate * Q := by rw [Matrix.mul_assoc, hQA.1]
      have hr' : Q * Xs = Q * Xgate := by
        calc
          Q * Xs = Q * (A * Xgate) := congrArg (Q * ·) hXsEq.2.symm
          _ = Q * Xgate := by rw [← Matrix.mul_assoc, hQA.2]
      calc
        Xgate * Q * Xgate = (Xs * Q) * Xgate := congrArg (· * Xgate) hl.symm
        _ = Xs * (Q * Xgate) := Matrix.mul_assoc _ _ _
        _ = Xs * (Q * Xs) := congrArg (Xs * ·) hr'.symm
        _ = Xs * Q * Xs := (Matrix.mul_assoc _ _ _).symm
    rw [hm]
    apply hPushInj
    rw [hMul (Xs * Q) Xs, hMul Xs Q, hPushX, hPushQ]
    have hEq : push (A - Q) = RT - L := by
      change g * (A - Q) * gᴴ = _
      rw [Matrix.mul_sub, Matrix.sub_mul]
      change push A - push Q = _
      rw [hPushA, hPushQ]
    rw [hEq, ← hLt, add_sub_cancel_left]
    have hZZ : pauliZ * pauliZ = (1 : QMat) := by
      ext a b
      fin_cases a <;> fin_cases b <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, pauliZ]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hZZ, hYLY]
  have hHtP0 : Ht * P0 = P0 * Ht := by
    have he := support_proj_commutes_closed_H H hH T₀ hClosed₀
    change (R * H * R) * P0 = P0 * (R * H * R)
    calc
      _ = R * (H * P0) := by simp only [Matrix.mul_assoc, hR0.1]
      _ = P0 * H := by rw [← he, ← Matrix.mul_assoc, hR0.1]
      _ = P0 * (R * H * R) := by
        rw [← Matrix.mul_assoc P0, ← Matrix.mul_assoc P0, hR0.2, he,
          Matrix.mul_assoc H, hR0.2, ← he]
  have hZQ : Zgate * Q = Q * Zgate := by
    have hl : Zgate * Q = Zs * Q := by rw [← hZsEq.1, Matrix.mul_assoc, hQA.1]
    have hr' : Q * Zgate = Q * Zs := by rw [← hZsEq.2, ← Matrix.mul_assoc, hQA.2]
    rw [hl, hr']
    apply hPushInj
    rw [hMul Zs Q, hMul Q Zs, hPushZ, hPushQ]
    simp only [L, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    change γ • ((1 : QMat) ⊗ₖ (Ht * P0)) = γ • ((1 : QMat) ⊗ₖ (P0 * Ht))
    rw [hHtP0]
  have hQherm : Q.IsHermitian := by
    have he : Lᴴ = L := by
      change (((1 : QMat) ⊗ₖ mediatorSupportProj T₀)ᴴ) = _
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        (coordinate_projection_selfadjoint T₀).eq]
    change (gᴴ * L * g)ᴴ = gᴴ * L * g
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, he]
  have hQsq : Q * Q = Q := by
    have hLsq : L * L = L := by
      have he : P0 * P0 = P0 := (support_proj_mul_of_subset (Finset.Subset.refl T₀)).1
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, he]
    apply hPushInj
    rw [hMul, hPushQ, hLsq]
  obtain ⟨J, hJh, hJ, hJS, hQform⟩ :=
    complementary_qubit_projection_blocks S Q hQherm hQsq hQA.1 hQA.2 hZQ hXQ
  have hJne : J ≠ 0 := by
    intro he
    obtain ⟨i, hi⟩ := compSet_nonempty H hH c
    have hk := congrFun (congrFun hJ i) i
    simp [he, mediatorSupportProj, S, hi] at hk
  have hZtr : pauliZ.trace = 0 := by norm_num [Matrix.trace, Fin.sum_univ_two, pauliZ]
  have hJtr : J.trace = 0 := by
    rw [← Matrix.one_mul J, ← pauli_mask_trace_control P J 1 Q hQform]
    have haux : Zgate * Q = Zs * Q := by rw [← hZsEq.1, Matrix.mul_assoc, hQA.1]
    rw [haux, ← hPushTrace (Zs * Q), hMul, hPushZ, hPushQ]
    simp only [L, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.trace_smul,
      Matrix.trace_kronecker]
    have hx : (Ht * mediatorSupportProj T₀).trace = 0 := by
      change (Ht * P0).trace = 0
      have hx' (i : M) : (Ht * P0) i i = 0 := by
        simp [Ht, P0, R, mediatorSupportProj, Matrix.mul_diagonal, Matrix.diagonal_mul, hDiag]
      simp [Matrix.trace, hx']
    simp [hx]
  have hKQ : K * Q = Q * K := by
    apply hPushInj
    rw [hMul K Q, hMul Q K, hPushK, hPushQ]
    simp only [L, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
    rw [hR0.1, hR0.2]
  have hHcJ : Hc * J = J * Hc := by
    change ((1 : QMat) ⊗ₖ Hc) * Q = Q * ((1 : QMat) ⊗ₖ Hc) at hKQ
    rw [hQform, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul] at hKQ
    simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one] at hKQ
    ext i j
    have ee := congrFun (congrFun hKQ (0, i)) (0, j)
    simp only [Matrix.smul_apply, Matrix.add_apply, kron_pure_matrix_entry, Matrix.one_apply_eq,
      show pauliZ 0 0 = 1 by simp [pauliZ], one_mul, smul_eq_mul] at ee
    have hPcomm : Hc * P = P * Hc := by
      ext i j
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
        simp [Hc, P, mediatorSupportProj, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj]
    change (1/2 : ℂ) * ((Hc * P) i j + (Hc * J) i j) =
      1/2 * ((P * Hc) i j + (J * Hc) i j) at ee
    rw [congrFun (congrFun hPcomm i) j] at ee
    linear_combination 2 * ee
  have hPX : P * J = J ∧ J * P = J := by
    constructor <;> ext i j
    · by_cases hi : i ∈ S <;> simp [P, mediatorSupportProj, Matrix.diagonal_mul, hi, hJS, Or.inl]
    · by_cases hj : j ∈ S <;> simp [P, mediatorSupportProj, Matrix.mul_diagonal, hj, hJS, Or.inr]
  have hHS : ∀ i ∈ S, ∀ j ∉ S, H i j = 0 := by
    intro i hi j hj
    exact H_eq_zero_across_comp H hH (fun he => hj (by simpa [S, compSet, ← he] using hi))
  have hPH : P * H = H * P := support_proj_commutes_closed_H H hH S hHS
  have hPidem : P * P = P := (support_proj_mul_of_subset (Finset.Subset.refl S)).1
  have hHJ : Hc * J = H * J := by
    change (P * H * P) * J = H * J
    rw [hPH, Matrix.mul_assoc H P P, hPidem, Matrix.mul_assoc, hPX.1]
  have hJH : J * Hc = J * H := by
    change J * (P * H * P) = J * H
    rw [← Matrix.mul_assoc J (P * H) P, ← Matrix.mul_assoc J P H, hPX.2,
      Matrix.mul_assoc, ← hPH, ← Matrix.mul_assoc, hPX.2]
  have hJHtr : (H * J).trace = 0 := by
    rw [← hHJ, ← pauli_mask_trace_control P J Hc Q hQform]
    have hZK : pauliZ ⊗ₖ Hc = Zs * K := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
      have hPc : P * Hc = Hc := by
        change P * (P * H * P) = Hc
        rw [← Matrix.mul_assoc P (P * H) P, ← Matrix.mul_assoc P P H, hPidem]
      rw [hPc]
    rw [hZK, ← hPushTrace ((Zs * K) * Q), hMul (Zs * K) Q, hMul Zs K, hPushZ, hPushK, hPushQ]
    simp only [L, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.trace_smul, Matrix.trace_kronecker, hZtr, zero_mul, smul_zero]
  exact ⟨J, hJh, hJ, hJne, hJtr, hJHtr, hHJ.symm.trans (hHcJ.trans hJH), hJS, hQform⟩

/-- An admitted B operation acting by a separate unitary on each edge of a
two-edge G16 image gives a PPT sandwich on the original large component. -/
theorem r3_ge3_g16A_matching_image_sandwich_ppt
    (ctx : QuantumContext B) (H : CMatrix M M) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g h : Gate) (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (T₀ T₁ : Finset M) (hD : Disjoint T₀ T₁)
    (hCard₀ : T₀.card = 2) (hCard₁ : T₁.card = 2)
    (hClosed₀ : ∀ i ∈ T₀, ∀ j ∉ T₀, H i j = 0)
    (hClosed₁ : ∀ i ∈ T₁, ∀ j ∉ T₁, H i j = 0)
    (hmov : g * (Qproj (compSet H hH c)) * gᴴ = Qproj (T₀ ∪ T₁))
    (U₀ U₁ : QMat)
    (hOn : localLiftB h * ((1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj (T₀ ∪ T₁)) =
      ((1 : QMat) ⊗ₖ U₀) ⊗ₖ mediatorSupportProj T₀ +
      ((1 : QMat) ⊗ₖ U₁) ⊗ₖ mediatorSupportProj T₁)
    (ρ : CMatrix M M) (hρ : ρ.PosSemidef)
    (hρS : ∀ i j, i ∉ compSet H hH c ∨ j ∉ compSet H hH c → ρ i j = 0) :
    let W := (localLiftA g)ᴴ * localLiftB h * localLiftA g
    (Classification.partialTranspose (partialTraceRight
      (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  obtain ⟨J, hJh, hJ, hJne, hJtr, hJHtr, hComm, hJS, hBin⟩ :=
    r3_ge3_g16A_matching_image_invisible_control ctx H hH hDiag hNe hKern hSlice hr c hc g hg hG
      T₀ T₁ hD hCard₀ hCard₁ hClosed₀ hClosed₁ hmov
  exact r3_ge3_g16A_two_bin_sandwich_ppt ctx H hH hDiag hKern c g h hg hh
    T₀ T₁ hD hmov U₀ U₁ hOn J hJh hJne hJ hJtr hJHtr hComm hJS hBin ρ hρ hρS

end MatchingImage
end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Uncond
