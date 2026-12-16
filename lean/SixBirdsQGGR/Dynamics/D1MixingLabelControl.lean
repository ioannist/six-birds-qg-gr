import SixBirdsQGGR.Process.Continuation
import SixBirdsQGGR.Process.SectorReadouts

/-! P3075 UNEXECUTED SOURCE. A literal D1 discriminating control: the actual
final-control label swap is a complete physical channel, genuinely exchanges
sectors, and nevertheless descends through weighted dephasing and both full
matrix-defined sector parents. No nominal-domain closure, arbitrary process
conjugation, physical arrow, or full D1 completion is asserted. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder

namespace SixBirdsQGGR.Dynamics.D1MixingLabelControl
open Process

universe u ua ub uc va vb vc

section PermutationMatrix
variable {I : Type u} [Fintype I] [DecidableEq I]

/-- Row permutation of the identity: conjugation returns the actual reindexing. -/
def permutationMatrix (e : I ≃ I) : CMatrix I I :=
  (1 : CMatrix I I).submatrix e id

theorem permutationMatrix_valid (e : I ≃ I) : IsEncoding (permutationMatrix e) := by
  change ((1 : CMatrix I I).submatrix e id)ᴴ*((1 : CMatrix I I).submatrix e id)=1
  rw [Matrix.conjTranspose_submatrix,Matrix.conjTranspose_one,
    Matrix.submatrix_mul_equiv,Matrix.one_mul]
  rfl

theorem permutationMatrix_conjugation (e : I ≃ I) (X : CMatrix I I) :
    permutationMatrix e*X*(permutationMatrix e)ᴴ=X.submatrix e e := by
  have hl : permutationMatrix e*X=X.submatrix e id := by
    ext i j
    exact congrArg (fun Y : CMatrix I I => Y (e i) j) (Matrix.one_mul X)
  rw [hl,permutationMatrix,Matrix.conjTranspose_submatrix,Matrix.conjTranspose_one]
  ext i j
  exact congrArg (fun Y : CMatrix I I => Y (e i) (e j)) (Matrix.mul_one X)

end PermutationMatrix

def labelSwap : Qubit ≃ Qubit := Equiv.swap 0 1
def finalSwap : Final ≃ Final := Equiv.prodCongr (Equiv.refl Qubit) labelSwap
def wireSwap : Wire ≃ Wire :=
  FinalOperations.finalFirst.trans
    ((Equiv.prodCongr finalSwap (Equiv.refl Lab)).trans FinalOperations.finalFirst.symm)

theorem labelSwap_zero : labelSwap 0=1 := by decide
theorem labelSwap_one : labelSwap 1=0 := by decide

/-- One complete nonselective channel on the actual target/control final party. -/
def swapChannel : KrausChannel Final :=
  KrausChannel.ofIsometry (permutationMatrix finalSwap) (permutationMatrix_valid finalSwap)

def update (W : CMatrix Wire Wire) : CMatrix Wire Wire :=
  FinalOperations.apply swapChannel.operator W

theorem update_entry (W : CMatrix Wire Wire) (a b : Lab) (f g : Final) :
    update W (attach a f) (attach b g)=W (attach a (finalSwap f)) (attach b (finalSwap g)) := by
  have hk : krausMap swapChannel.operator (FinalOperations.block W a b)=
      permutationMatrix finalSwap * FinalOperations.block W a b * (permutationMatrix finalSwap)ᴴ := by
    simp [swapChannel,KrausChannel.ofIsometry,krausMap]
  change krausMap swapChannel.operator (FinalOperations.block W a b) f g=_
  rw [hk,permutationMatrix_conjugation]
  rfl

/-- Actual full six-wire return, retaining every laboratory and target entry. -/
theorem update_reindex (W : CMatrix Wire Wire) : update W=W.submatrix wireSwap wireSwap := by
  ext ⟨a,b,c,d,t,g⟩ ⟨a',b',c',d',t',g'⟩
  exact update_entry W (a,b,c,d) (a',b',c',d') (t,g) (t',g')

theorem update_conjugation (W : CMatrix Wire Wire) :
    update W=permutationMatrix wireSwap*W*(permutationMatrix wireSwap)ᴴ :=
  (update_reindex W).trans (permutationMatrix_conjugation wireSwap W).symm

theorem update_zero : update (0 : CMatrix Wire Wire)=0 := by
  rw [update_reindex]
  rfl

theorem update_smul (r : ℂ) (W : CMatrix Wire Wire) : update (r • W)=r • update W := by
  rw [update_reindex,update_reindex]
  rfl

theorem update_trace (W : CMatrix Wire Wire) : Matrix.trace (update W)=Matrix.trace W :=
  FinalOperations.apply_trace swapChannel.operator swapChannel.complete W

theorem update_discard (W : CMatrix Wire Wire) : discardFinal (update W)=discardFinal W :=
  FinalOperations.discard_apply swapChannel.operator swapChannel.complete W

theorem update_projector_valid (W : CMatrix Wire Wire) (hW : ProjectorValid W) :
    ProjectorValid (update W) :=
  FinalOperations.apply_projector_valid swapChannel.operator swapChannel.complete W hW

theorem update_probability_valid (W : CMatrix Wire Wire) (hp : W.PosSemidef)
    (hW : ProbabilityValid.{ua,ub,uc,va,vb,vc} W) :
    ProbabilityValid.{ua,ub,uc,va,vb,vc} (update W) :=
  FinalOperations.apply_probability_valid swapChannel.operator swapChannel.complete W hp hW

theorem update_reachable (W : CMatrix Wire Wire) (hW : Continuation.Reachable W) :
    Continuation.Reachable (update W) :=
  Continuation.reachable_word W hW [swapChannel]

/-- Complete block payloads are exchanged, not merely their masses. -/
theorem sectorBlock_square (W : CMatrix Wire Wire) (c : Qubit) :
    sectorBlock (update W) c=update (sectorBlock W (labelSwap c)) := by
  rw [update_reindex,update_reindex]
  ext i j
  change (if i.2.2.2.2.2=c ∧ j.2.2.2.2.2=c then W (wireSwap i) (wireSwap j) else 0)=
    (if labelSwap i.2.2.2.2.2=labelSwap c ∧ labelSwap j.2.2.2.2.2=labelSwap c
      then W (wireSwap i) (wireSwap j) else 0)
  simp only [labelSwap.injective.eq_iff]

theorem sectorWeight_square (W : CMatrix Wire Wire) (c : Qubit) :
    sectorWeight (update W) c=sectorWeight W (labelSwap c) := by
  change Matrix.trace (sectorBlock (update W) c)/4=Matrix.trace (sectorBlock W (labelSwap c))/4
  rw [sectorBlock_square,update_trace]

/-- Unweighted normalized conditional combs return with the original zero
convention, for ALL complex process matrices and both sectors. -/
theorem conditionalComb_square (W : CMatrix Wire Wire) (c : Qubit) :
    conditionalComb (update W) c=update (conditionalComb W (labelSwap c)) := by
  unfold conditionalComb
  rw [sectorWeight_square]
  by_cases hz : sectorWeight W (labelSwap c)=0
  · rw [if_pos hz,if_pos hz,update_zero]
  · rw [if_neg hz,if_neg hz,update_smul,sectorBlock_square]

/-- Mixing sector labels is compatible with full dephasing fibres. -/
theorem dephase_square (W : CMatrix Wire Wire) : dephase (update W)=update (dephase W) := by
  rw [update_reindex,update_reindex]
  ext i j
  change (if i.2.2.2.2.2=j.2.2.2.2.2 then W (wireSwap i) (wireSwap j) else 0)=
    (if labelSwap i.2.2.2.2.2=labelSwap j.2.2.2.2.2 then W (wireSwap i) (wireSwap j) else 0)
  simp only [labelSwap.injective.eq_iff]

theorem full_dephasing_descent : dephase ∘ update=dephase ∘ update ∘ dephase := by
  funext W
  change dephase (update W)=dephase (update (dephase W))
  rw [dephase_square,dephase_square,dephase_idempotent]

/-- Explicit actual descended map on the full dephased matrix image. -/
theorem descended_evolution :
    ∃ F : CMatrix Wire Wire → CMatrix Wire Wire, ∀ W, F (dephase W)=dephase (update W) :=
  ⟨update,fun W => (dephase_square W).symm⟩

theorem geometry_descended_evolution :
    ∃ F : (Qubit → ℂ) → (Qubit → ℂ), ∀ W,
      F (sectorWeight W)=sectorWeight (update W) := by
  refine ⟨fun q c => q (labelSwap c),?_⟩
  intro W
  funext c
  exact (sectorWeight_square W c).symm

theorem quantum_descended_evolution :
    ∃ F : (Qubit → CMatrix Wire Wire) → (Qubit → CMatrix Wire Wire), ∀ W,
      F (conditionalComb W)=conditionalComb (update W) := by
  refine ⟨fun q c => update (q (labelSwap c)),?_⟩
  intro W
  funext c
  exact (conditionalComb_square W c).symm

/-- The actual normalized sector-zero preparation is sent to sector one.
This is a nonempty physical mixing control, not just a label inequality. -/
theorem actual_sector_exchange (target : Qubit → ℂ) (ht : Normalized target) :
    sectorWeight (switch target (sectorDensity 0).matrix) 0=1 ∧
    sectorWeight (switch target (sectorDensity 0).matrix) 1=0 ∧
    sectorWeight (update (switch target (sectorDensity 0).matrix)) 0=0 ∧
    sectorWeight (update (switch target (sectorDensity 0).matrix)) 1=1 := by
  rw [sectorWeight_square,sectorWeight_square,labelSwap_zero,labelSwap_one]
  simp [sectorWeight_switch target ht,sectorDensity]

theorem actual_exchange_lawful (target : Qubit → ℂ) (ht : Normalized target) :
    Continuation.Reachable (update (switch target (sectorDensity 0).matrix)) ∧
    ProjectorValid (update (switch target (sectorDensity 0).matrix)) ∧
    ProbabilityValid.{ua,ub,uc,va,vb,vc} (update (switch target (sectorDensity 0).matrix)) := by
  have hr := update_reachable _ (Continuation.seed_reachable target ht (sectorDensity 0))
  exact ⟨hr,Continuation.reachable_projector_valid _ hr,Continuation.reachable_probability_valid _ hr⟩

end SixBirdsQGGR.Dynamics.D1MixingLabelControl

#print axioms SixBirdsQGGR.Dynamics.D1MixingLabelControl.permutationMatrix_valid
#print axioms SixBirdsQGGR.Dynamics.D1MixingLabelControl.permutationMatrix_conjugation
#print axioms SixBirdsQGGR.Dynamics.D1MixingLabelControl.labelSwap_zero
#print axioms SixBirdsQGGR.Dynamics.D1MixingLabelControl.labelSwap_one
#print axioms SixBirdsQGGR.Dynamics.D1MixingLabelControl.update_entry
#print axioms SixBirdsQGGR.Dynamics.D1MixingLabelControl.update_reindex
#print axioms SixBirdsQGGR.Dynamics.D1MixingLabelControl.update_conjugation
#print axioms SixBirdsQGGR.Dynamics.D1MixingLabelControl.update_zero
#print axioms SixBirdsQGGR.Dynamics.D1MixingLabelControl.update_smul
#print axioms SixBirdsQGGR.Dynamics.D1MixingLabelControl.update_trace
#print axioms SixBirdsQGGR.Dynamics.D1MixingLabelControl.update_discard
#print axioms SixBirdsQGGR.Dynamics.D1MixingLabelControl.update_projector_valid
#print axioms SixBirdsQGGR.Dynamics.D1MixingLabelControl.update_probability_valid
#print axioms SixBirdsQGGR.Dynamics.D1MixingLabelControl.update_reachable
#print axioms SixBirdsQGGR.Dynamics.D1MixingLabelControl.sectorBlock_square
#print axioms SixBirdsQGGR.Dynamics.D1MixingLabelControl.sectorWeight_square
#print axioms SixBirdsQGGR.Dynamics.D1MixingLabelControl.conditionalComb_square
#print axioms SixBirdsQGGR.Dynamics.D1MixingLabelControl.dephase_square
#print axioms SixBirdsQGGR.Dynamics.D1MixingLabelControl.full_dephasing_descent
#print axioms SixBirdsQGGR.Dynamics.D1MixingLabelControl.descended_evolution
#print axioms SixBirdsQGGR.Dynamics.D1MixingLabelControl.geometry_descended_evolution
#print axioms SixBirdsQGGR.Dynamics.D1MixingLabelControl.quantum_descended_evolution
#print axioms SixBirdsQGGR.Dynamics.D1MixingLabelControl.actual_sector_exchange
#print axioms SixBirdsQGGR.Dynamics.D1MixingLabelControl.actual_exchange_lawful
end
