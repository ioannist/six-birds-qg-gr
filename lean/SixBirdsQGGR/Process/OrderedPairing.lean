import SixBirdsQGGR.Process.ReplacementPairing
import SixBirdsQGGR.Process.FinalReduction
import SixBirdsQGGR.Process.TraceProbability

/-! Ordered-comb test maps and their actual trace-pairing return. The cone
quantifies arbitrary unnormalized PSD matrices satisfying the source order
equations; no finite family enumeration or trace-four restriction is used. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Process

theorem TraceSelfAdjoint.comp_commuting {ι : Type*} [Fintype ι]
    {R S : CMatrix ι ι → CMatrix ι ι} (hR : TraceSelfAdjoint R) (hS : TraceSelfAdjoint S)
    (hc : ∀ A, R (S A) = S (R A)) : TraceSelfAdjoint (R ∘ S) := by
  intro A B
  change Matrix.trace (R (S A) * B) = Matrix.trace (A * R (S B))
  rw [hR, hS, ← hc]

theorem trace_inflate_pairing (M : CMatrix Lab Lab) (W : CMatrix Wire Wire) :
    Matrix.trace (inflateFinal M * W) = (1/4 : ℂ) * Matrix.trace (M * discardFinal W) := by
  have hi : (inflateFinal M).submatrix splitWire.symm splitWire.symm =
      (1/4 : ℂ) • (M ⊗ₖ (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit))) := by
    ext ⟨i,f⟩ ⟨j,g⟩
    by_cases h : f = g <;> simp [inflateFinal, splitWire, attach, finalIndex,
      labIndex, Matrix.one_apply, h, div_eq_mul_inv, mul_comm]
  rw [← trace_relabel_pair splitWire.symm (inflateFinal M) W, hi,
    Matrix.smul_mul, Matrix.trace_smul, trace_tensor_identity, ← discardFinal_partialTrace]
  rfl

def liftLab (R : CMatrix Lab Lab → CMatrix Lab Lab) (W : CMatrix Wire Wire) :=
  inflateFinal (R (discardFinal W))

theorem liftLab_selfAdjoint {R : CMatrix Lab Lab → CMatrix Lab Lab}
    (hR : TraceSelfAdjoint R) : TraceSelfAdjoint (liftLab R) := by
  intro A B
  change Matrix.trace (inflateFinal (R (discardFinal A)) * B) =
    Matrix.trace (A * inflateFinal (R (discardFinal B)))
  rw [trace_inflate_pairing, hR, Matrix.trace_mul_comm A,
    trace_inflate_pairing, Matrix.trace_mul_comm (R (discardFinal B))]

def orderFirstAB (W : CMatrix Wire Wire) := W - liftLab id W + liftLab replaceBO W
def orderSecondAB (W : CMatrix Wire Wire) :=
  W - liftLab replaceB W + liftLab (replaceAO ∘ replaceB) W
def orderFirstBA (W : CMatrix Wire Wire) := W - liftLab id W + liftLab replaceAO W
def orderSecondBA (W : CMatrix Wire Wire) :=
  W - liftLab replaceA W + liftLab (replaceBO ∘ replaceA) W

def orderedProjectionAB (W : CMatrix Wire Wire) := orderSecondAB (orderFirstAB W)
def orderedProjectionBA (W : CMatrix Wire Wire) := orderSecondBA (orderFirstBA W)

theorem traceSelfAdjoint_difference {ι : Type*} [Fintype ι]
    {R S : CMatrix ι ι → CMatrix ι ι} (hR : TraceSelfAdjoint R) (hS : TraceSelfAdjoint S) :
    TraceSelfAdjoint (fun W => W - R W + S W) := by
  intro A B
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
    Matrix.trace_add, Matrix.trace_sub, hR A B, hS A B]

theorem orderFirstAB_selfAdjoint : TraceSelfAdjoint orderFirstAB :=
  traceSelfAdjoint_difference (liftLab_selfAdjoint (fun _ _ => rfl))
    (liftLab_selfAdjoint replaceBO_selfAdjoint)

theorem orderFirstBA_selfAdjoint : TraceSelfAdjoint orderFirstBA :=
  traceSelfAdjoint_difference (liftLab_selfAdjoint (fun _ _ => rfl))
    (liftLab_selfAdjoint replaceAO_selfAdjoint)

theorem orderSecondAB_selfAdjoint : TraceSelfAdjoint orderSecondAB :=
  traceSelfAdjoint_difference (liftLab_selfAdjoint replaceB_selfAdjoint)
    (liftLab_selfAdjoint (replaceAO_selfAdjoint.comp_commuting replaceB_selfAdjoint replaceAO_replaceB))

theorem orderSecondBA_selfAdjoint : TraceSelfAdjoint orderSecondBA :=
  traceSelfAdjoint_difference (liftLab_selfAdjoint replaceA_selfAdjoint)
    (liftLab_selfAdjoint (replaceBO_selfAdjoint.comp_commuting replaceA_selfAdjoint replaceBO_replaceA))

theorem orderAB_stages_fixed (W : CMatrix Wire Wire) (h : OrderedAB W) :
    orderFirstAB W = W ∧ orderSecondAB W = W := by
  obtain ⟨h1,h2⟩ := (orderedAB_iff W).mp h
  simp only [orderFirstAB, orderSecondAB, liftLab, Function.comp_apply, id_eq, h1, h2]
  exact ⟨by abel, by abel⟩

theorem orderBA_stages_fixed (W : CMatrix Wire Wire) (h : OrderedBA W) :
    orderFirstBA W = W ∧ orderSecondBA W = W := by
  obtain ⟨h1,h2⟩ := (orderedBA_iff W).mp h
  simp only [orderFirstBA, orderSecondBA, liftLab, Function.comp_apply, id_eq, h1, h2]
  exact ⟨by abel, by abel⟩

theorem orderedProjectionAB_fixed (W : CMatrix Wire Wire) (h : OrderedAB W) :
    orderedProjectionAB W = W := by
  rw [orderedProjectionAB, (orderAB_stages_fixed W h).1, (orderAB_stages_fixed W h).2]

theorem orderedProjectionBA_fixed (W : CMatrix Wire Wire) (h : OrderedBA W) :
    orderedProjectionBA W = W := by
  rw [orderedProjectionBA, (orderBA_stages_fixed W h).1, (orderBA_stages_fixed W h).2]

theorem orderedProjectionAB_pairing (P X : CMatrix Wire Wire) (hX : OrderedAB X) :
    Matrix.trace (orderedProjectionAB P * X) = Matrix.trace (P * X) := by
  rw [orderedProjectionAB, orderSecondAB_selfAdjoint,
    (orderAB_stages_fixed X hX).2, orderFirstAB_selfAdjoint, (orderAB_stages_fixed X hX).1]

theorem orderedProjectionBA_pairing (P X : CMatrix Wire Wire) (hX : OrderedBA X) :
    Matrix.trace (orderedProjectionBA P * X) = Matrix.trace (P * X) := by
  rw [orderedProjectionBA, orderSecondBA_selfAdjoint,
    (orderBA_stages_fixed X hX).2, orderFirstBA_selfAdjoint, (orderBA_stages_fixed X hX).1]

def CausalCone (X : CMatrix Wire Wire) : Prop :=
  ∃ A B, A.PosSemidef ∧ OrderedAB A ∧ B.PosSemidef ∧ OrderedBA B ∧ X = A + B

theorem ordered_witness_bound_AB (P : CMatrix Wire Wire) (a : ℂ)
    (hd : (a • (1 : CMatrix Wire Wire) - orderedProjectionAB P).PosSemidef)
    (X : CMatrix Wire Wire) (hX : X.PosSemidef) (ho : OrderedAB X) :
    0 ≤ Matrix.trace ((a • (1 : CMatrix Wire Wire) - P) * X) := by
  have hp := trace_psd_pairing _ X hd hX
  simpa only [Matrix.sub_mul, Matrix.trace_sub, orderedProjectionAB_pairing P X ho] using hp

theorem ordered_witness_bound_BA (P : CMatrix Wire Wire) (a : ℂ)
    (hd : (a • (1 : CMatrix Wire Wire) - orderedProjectionBA P).PosSemidef)
    (X : CMatrix Wire Wire) (hX : X.PosSemidef) (ho : OrderedBA X) :
    0 ≤ Matrix.trace ((a • (1 : CMatrix Wire Wire) - P) * X) := by
  have hp := trace_psd_pairing _ X hd hX
  simpa only [Matrix.sub_mul, Matrix.trace_sub, orderedProjectionBA_pairing P X ho] using hp

/-- Conditional certificate consumer only: concrete dual PSD matrices must be
constructed independently before this implies a witness for a given P. -/
theorem causalCone_witness_bound (P : CMatrix Wire Wire) (a : ℂ)
    (ha : (a • (1 : CMatrix Wire Wire) - orderedProjectionAB P).PosSemidef)
    (hb : (a • (1 : CMatrix Wire Wire) - orderedProjectionBA P).PosSemidef)
    (X : CMatrix Wire Wire) (hX : CausalCone X) :
    0 ≤ Matrix.trace ((a • (1 : CMatrix Wire Wire) - P) * X) := by
  obtain ⟨A,B,hA,hoA,hB,hoB,rfl⟩ := hX
  rw [Matrix.mul_add, Matrix.trace_add]
  exact add_nonneg (ordered_witness_bound_AB P a ha A hA hoA)
    (ordered_witness_bound_BA P a hb B hB hoB)

theorem discardFinal_smul (a : ℂ) (W : CMatrix Wire Wire) :
    discardFinal (a • W) = a • discardFinal W := by
  ext i j
  simp [discardFinal]
  ring

theorem replaceAO_smul (a : ℂ) (M : CMatrix Lab Lab) : replaceAO (a • M) = a • replaceAO M := by
  simpa using replaceAO_linear a 0 M 0

theorem replaceBO_smul (a : ℂ) (M : CMatrix Lab Lab) : replaceBO (a • M) = a • replaceBO M := by
  simpa using replaceBO_linear a 0 M 0

theorem replaceA_smul (a : ℂ) (M : CMatrix Lab Lab) : replaceA (a • M) = a • replaceA M := by
  simpa using replaceA_linear a 0 M 0

theorem replaceB_smul (a : ℂ) (M : CMatrix Lab Lab) : replaceB (a • M) = a • replaceB M := by
  simpa using replaceB_linear a 0 M 0

theorem orderedAB_smul (a : ℂ) (W : CMatrix Wire Wire) (h : OrderedAB W) : OrderedAB (a • W) := by
  obtain ⟨h1,h2⟩ := (orderedAB_iff W).mp h
  apply (orderedAB_iff _).mpr
  simp only [ReducedOrderedAB, discardFinal_smul, replaceAO_smul, replaceBO_smul,
    replaceB_smul, h1, h2, and_self]

theorem orderedBA_smul (a : ℂ) (W : CMatrix Wire Wire) (h : OrderedBA W) : OrderedBA (a • W) := by
  obtain ⟨h1,h2⟩ := (orderedBA_iff W).mp h
  apply (orderedBA_iff _).mpr
  simp only [ReducedOrderedBA, discardFinal_smul, replaceAO_smul, replaceBO_smul,
    replaceA_smul, h1, h2, and_self]

end SixBirdsQGGR.Process
