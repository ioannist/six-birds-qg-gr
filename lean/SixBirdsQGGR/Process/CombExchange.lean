import SixBirdsQGGR.Process.CombOrder

/-! Exact exchange of external lab names. This is a wire permutation, not a
claim that exchanging chronologically composed operations is lawful. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.Comb

def exchangeWire (i : Wire) : Wire :=
  (i.2.2.1,i.2.2.2.1,i.1,i.2.1,i.2.2.2.2.1,i.2.2.2.2.2)
def exchangeLab (i : Lab) : Lab := (i.2.2.1,i.2.2.2,i.1,i.2.1)
def exchange (W : CMatrix Wire Wire) : CMatrix Wire Wire :=
  W.submatrix exchangeWire exchangeWire
def exchangeReduced (M : CMatrix Lab Lab) : CMatrix Lab Lab :=
  M.submatrix exchangeLab exchangeLab

theorem exchange_involution (W : CMatrix Wire Wire) : exchange (exchange W) = W := rfl

theorem discard_exchange (W : CMatrix Wire Wire) :
    discardFinal (exchange W) = exchangeReduced (discardFinal W) := rfl

theorem replaceAO_exchange (M : CMatrix Lab Lab) :
    replaceAO (exchangeReduced M) = exchangeReduced (replaceBO M) := by
  ext i j
  simp [replaceAO,replaceBO,exchangeReduced,exchangeLab,Matrix.submatrix_apply]

theorem replaceBO_exchange (M : CMatrix Lab Lab) :
    replaceBO (exchangeReduced M) = exchangeReduced (replaceAO M) := by
  ext i j
  simp [replaceAO,replaceBO,exchangeReduced,exchangeLab,Matrix.submatrix_apply]

theorem replaceA_exchange (M : CMatrix Lab Lab) :
    replaceA (exchangeReduced M) = exchangeReduced (replaceB M) := by
  ext i j
  simp [replaceA,replaceB,exchangeReduced,exchangeLab,Matrix.submatrix_apply]

theorem exchange_order (W : CMatrix Wire Wire) (h : OrderedAB W) :
    OrderedBA (exchange W) := by
  obtain ⟨h1,h2⟩ := (orderedAB_iff W).mp h
  apply (orderedBA_iff _).mpr
  simp only [ReducedOrderedBA,discard_exchange,replaceAO_exchange,
    replaceA_exchange,replaceBO_exchange,h1,h2,and_self]

theorem exchange_positive (W : CMatrix Wire Wire) (h : W.PosSemidef) :
    (exchange W).PosSemidef := h.submatrix exchangeWire

theorem exchange_trace (W : CMatrix Wire Wire) : Matrix.trace (exchange W) = Matrix.trace W := by
  let e : Wire ≃ Wire := ⟨exchangeWire,exchangeWire,fun _ => rfl,fun _ => rfl⟩
  simpa only [Matrix.trace,Matrix.diag_apply,exchange,Matrix.submatrix_apply] using
    e.sum_comp (fun i => W i i)

variable {R E D U V : Type*} [Fintype R] [Fintype E] [Fintype D]
  [Fintype U] [Fintype V] [DecidableEq E] [DecidableEq D]
variable (C : Circuit R E D U V)

def processBA : CMatrix Wire Wire := exchange (process C)

theorem processBA_positive : (processBA C).PosSemidef :=
  exchange_positive _ (process_positive C)
theorem processBA_ordered : OrderedBA (processBA C) := exchange_order _ (process_ordered C)
theorem processBA_trace : Matrix.trace (processBA C) = 4 := by
  rw [processBA,exchange_trace,process_trace]

end SixBirdsQGGR.Process.Comb
