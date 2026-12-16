import SixBirdsQGGR.Process.FinalInstruments

/-! Finite final-party protocols with report-dependent continuation. Public
leaf histories and hidden Kraus histories are different dependent types.
Completeness is derived by tree induction, not a field of the protocol. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.InstrumentTrees
open FinalOperations

inductive Protocol where
  | stop : Protocol
  | step (instrument : Instrument) (next : Fin instrument.reports → Protocol) : Protocol

def Leaves : Protocol → Type
  | .stop => Unit
  | .step I next => (o : Fin I.reports) × Leaves (next o)

instance leavesFintype (T : Protocol) : Fintype (Leaves T) := by
  induction T with
  | stop => exact inferInstanceAs (Fintype Unit)
  | step I next ih =>
    letI (o : Fin I.reports) : Fintype (Leaves (next o)) := ih o
    exact inferInstanceAs (Fintype ((o : Fin I.reports) × Leaves (next o)))

instance leavesDecidableEq (T : Protocol) : DecidableEq (Leaves T) := Classical.decEq _

def Hidden : (T : Protocol) → Leaves T → Type
  | .stop, _ => Unit
  | .step I next, ⟨o,l⟩ => Fin I.noise × Hidden (next o) l

instance hiddenFintype (T : Protocol) (l : Leaves T) : Fintype (Hidden T l) := by
  induction T with
  | stop => exact inferInstanceAs (Fintype Unit)
  | step I next ih =>
    rcases l with ⟨o,l⟩
    letI : Fintype (Hidden (next o) l) := ih o l
    exact inferInstanceAs (Fintype (Fin I.noise × Hidden (next o) l))

def operator : (T : Protocol) → (l : Leaves T) → Hidden T l → CMatrix Final Final
  | .stop, _, _ => 1
  | .step I next, ⟨o,l⟩, (r,h) => operator (next o) l h * I.operator o r

theorem complete (T : Protocol) :
    (∑ l : Leaves T, ∑ h : Hidden T l,
      (operator T l h).conjTranspose * operator T l h) = 1 := by
  induction T with
  | stop => simp [Leaves,Hidden,operator]
  | step I next ih =>
    change (∑ l : (o : Fin I.reports) × Leaves (next o),
      ∑ h : Fin I.noise × Hidden (next l.1) l.2,
        (operator (next l.1) l.2 h.2 * I.operator l.1 h.1).conjTranspose *
          (operator (next l.1) l.2 h.2 * I.operator l.1 h.1)) = 1
    rw [Fintype.sum_sigma]
    simp only [Fintype.sum_prod_type,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    calc
      _ = ∑ o : Fin I.reports, ∑ r : Fin I.noise,
          (I.operator o r).conjTranspose *
            (∑ l : Leaves (next o), ∑ h : Hidden (next o) l,
              (operator (next o) l h).conjTranspose * operator (next o) l h) *
                I.operator o r := by
        apply Finset.sum_congr rfl
        intro o _
        rw [Finset.sum_comm]
        simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
      _ = 1 := by simp_rw [ih,Matrix.mul_one]; exact I.complete

abbrev Events (T : Protocol) := (l : Leaves T) × Hidden T l

def family (T : Protocol) (e : Events T) : CMatrix Final Final := operator T e.1 e.2

theorem family_complete (T : Protocol) :
    (∑ e : Events T, (family T e).conjTranspose * family T e) = 1 := by
  simpa only [family,Fintype.sum_sigma] using complete T

def channel (T : Protocol) : KrausChannel Final :=
  KrausChannel.ofFamily (family T) (family_complete T)

def branch (T : Protocol) (l : Leaves T) (W : CMatrix Wire Wire) : CMatrix Wire Wire :=
  FinalOperations.apply (operator T l) W

def total (T : Protocol) (W : CMatrix Wire Wire) : CMatrix Wire Wire :=
  FinalOperations.apply (family T) W

theorem forget (T : Protocol) (W : CMatrix Wire Wire) :
    (∑ l, branch T l W) = total T W := by
  ext i j
  simp only [branch,total,FinalOperations.apply,krausMap,family,Fintype.sum_sigma,
    Matrix.sum_apply]

theorem total_channel (T : Protocol) (W : CMatrix Wire Wire) :
    FinalOperations.apply (channel T).operator W = total T W := by
  ext i j
  change krausMap (channel T).operator (FinalOperations.block W (labIndex i) (labIndex j))
    (finalIndex i) (finalIndex j) = _
  rw [channel,KrausChannel.ofFamily_krausMap]
  rfl

theorem branch_positive (T : Protocol) (l : Leaves T) (W : CMatrix Wire Wire)
    (hW : W.PosSemidef) : (branch T l W).PosSemidef :=
  apply_positive _ W hW

theorem total_positive (T : Protocol) (W : CMatrix Wire Wire)
    (hW : W.PosSemidef) : (total T W).PosSemidef := apply_positive _ W hW

theorem total_trace (T : Protocol) (W : CMatrix Wire Wire) :
    Matrix.trace (total T W) = Matrix.trace W := apply_trace _ (family_complete T) W

theorem total_discard (T : Protocol) (W : CMatrix Wire Wire) :
    discardFinal (total T W) = discardFinal W := discard_apply _ (family_complete T) W

theorem total_projector_valid (T : Protocol) (W : CMatrix Wire Wire)
    (hW : ProjectorValid W) : ProjectorValid (total T W) :=
  apply_projector_valid _ (family_complete T) W hW

universe ua ub uc va vb vc
theorem total_probability_valid (T : Protocol) (W : CMatrix Wire Wire)
    (hpW : W.PosSemidef) (hW : ProbabilityValid.{ua,ub,uc,va,vb,vc} W) :
    ProbabilityValid.{ua,ub,uc,va,vb,vc} (total T W) :=
  apply_probability_valid _ (family_complete T) W hpW hW

end SixBirdsQGGR.Process.InstrumentTrees
