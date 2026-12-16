import SixBirdsQGGR.Process.FinalOperations

/-! Reported final instruments: branches remain unnormalized and are never
silently treated as normalized valid processes. Forgetting reports returns
the actual total channel output, which need not equal its input. -/
noncomputable section
open scoped BigOperators ComplexOrder
universe ua ub uc va vb vc
namespace SixBirdsQGGR.Process.FinalOperations

structure Instrument where
  reports : ℕ
  noise : ℕ
  operator : Fin reports → Fin noise → CMatrix Final Final
  complete : (∑ o, ∑ r, (operator o r).conjTranspose * operator o r) = 1

def Instrument.branch (I : Instrument) (o : Fin I.reports) (W : CMatrix Wire Wire) :=
  apply (I.operator o) W

def Instrument.totalFamily (I : Instrument) (p : Fin I.reports × Fin I.noise) :=
  I.operator p.1 p.2

theorem Instrument.total_complete (I : Instrument) :
    (∑ p, (I.totalFamily p).conjTranspose * I.totalFamily p) = 1 := by
  simpa only [Instrument.totalFamily,Fintype.sum_prod_type] using I.complete

def Instrument.channel (I : Instrument) : KrausChannel Final :=
  KrausChannel.ofFamily I.totalFamily I.total_complete

def Instrument.total (I : Instrument) (W : CMatrix Wire Wire) := apply I.totalFamily W

theorem Instrument.forget (I : Instrument) (W : CMatrix Wire Wire) :
    (∑ o, I.branch o W) = I.total W := by
  ext i j
  simp only [Instrument.branch,Instrument.total,apply,krausMap,Instrument.totalFamily,
    Fintype.sum_prod_type,Matrix.sum_apply]

theorem Instrument.branch_positive (I : Instrument) (o : Fin I.reports)
    (W : CMatrix Wire Wire) (hW : W.PosSemidef) : (I.branch o W).PosSemidef :=
  apply_positive _ W hW

theorem Instrument.total_projector_valid (I : Instrument) (W : CMatrix Wire Wire)
    (hW : ProjectorValid W) : ProjectorValid (I.total W) :=
  apply_projector_valid I.totalFamily I.total_complete W hW

theorem Instrument.total_probability_valid (I : Instrument) (W : CMatrix Wire Wire)
    (hpW : W.PosSemidef) (hW : ProbabilityValid.{ua,ub,uc,va,vb,vc} W) :
    ProbabilityValid.{ua,ub,uc,va,vb,vc} (I.total W) :=
  apply_probability_valid I.totalFamily I.total_complete W hpW hW

theorem Instrument.discard_forget (I : Instrument) (W : CMatrix Wire Wire) :
    discardFinal (∑ o, I.branch o W) = discardFinal W := by
  rw [I.forget]
  exact discard_apply I.totalFamily I.total_complete W

theorem Instrument.trace_forget (I : Instrument) (W : CMatrix Wire Wire) :
    Matrix.trace (∑ o, I.branch o W) = Matrix.trace W := by
  rw [I.forget]
  exact apply_trace I.totalFamily I.total_complete W

/-- A coarser report retains every hidden outcome in its fiber. -/
def Instrument.group {α : Type*} [Fintype α] [DecidableEq α]
    (I : Instrument) (f : Fin I.reports → α) (a : α) (W : CMatrix Wire Wire) :=
  ∑ o, if f o = a then I.branch o W else 0

theorem Instrument.group_positive {α : Type*} [Fintype α] [DecidableEq α]
    (I : Instrument) (f : Fin I.reports → α) (a : α) (W : CMatrix Wire Wire)
    (hW : W.PosSemidef) : (I.group f a W).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro o _
  split_ifs
  · exact I.branch_positive o W hW
  · exact Matrix.PosSemidef.zero

theorem Instrument.group_forget {α : Type*} [Fintype α] [DecidableEq α]
    (I : Instrument) (f : Fin I.reports → α) (W : CMatrix Wire Wire) :
    (∑ a, I.group f a W) = I.total W := by
  unfold Instrument.group
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  exact I.forget W

end SixBirdsQGGR.Process.FinalOperations
