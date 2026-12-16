import SixBirdsQGGR.Process.BranchCompletion
import SixBirdsQGGR.Process.InstrumentGraftControls
import SixBirdsQGGR.Foundation.States

/-! Intrinsic recognition of selected finite final-instrument continuations.
The criterion is positivity and Lab-marginal domination by a normalized switch
seed. Every such matrix is realized by an actual two-report final instrument.
This concerns arbitrary finite final Kraus operations, not restricted
block-diagonal controls, and does not assert normalized selected validity. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.ContinuationImage
open FinalOperations InstrumentTrees

def rootControl (ρ : Density Qubit) (c : Qubit) : ℂ :=
  (Real.sqrt (ρ.matrix c c).re : ℂ)

theorem rootControl_diagonal (ρ : Density Qubit) (c : Qubit) :
    rootControl ρ c * star (rootControl ρ c)=ρ.matrix c c := by
  have hn := (Complex.nonneg_iff.mp (ρ.positive.diag_nonneg (i:=c))).1
  calc
    _ = ((Real.sqrt (ρ.matrix c c).re * Real.sqrt (ρ.matrix c c).re : ℝ) : ℂ) := by
      simp [rootControl]
    _ = ((ρ.matrix c c).re : ℂ) := by rw [Real.mul_self_sqrt hn]
    _ = _ := control_weight_real ρ c

def pureControl (ρ : Density Qubit) : Density Qubit :=
  Density.pure (rootControl ρ) (by
    simp_rw [rootControl_diagonal]
    exact ρ.trace_one)

theorem pureControl_diagonal (ρ : Density Qubit) (c : Qubit) :
    (pureControl ρ).matrix c c=ρ.matrix c c := rootControl_diagonal ρ c

theorem pureControl_marginal (ψ : Qubit → ℂ) (ρ : Density Qubit) :
    discardFinal (switch ψ (pureControl ρ).matrix)=discardFinal (switch ψ ρ.matrix) := by
  simp only [discardFinal_switch,pureControl_diagonal]

def seedAmplitude (ψ : Qubit → ℂ) (ρ : Density Qubit) : CMatrix Lab Final :=
  fun l f => amplitude ψ (attach l f) * rootControl ρ f.2

theorem pure_seed (ψ : Qubit → ℂ) (ρ : Density Qubit) :
    (switch ψ (pureControl ρ).matrix).submatrix splitWire.symm splitWire.symm =
      PurificationBranch.seed (seedAmplitude ψ ρ) := by
  ext i j
  change switch ψ (pureControl ρ).matrix (attach i.1 i.2) (attach j.1 j.2)=_
  rw [switch_entry]
  change amplitude ψ (attach i.1 i.2) *
    (rootControl ρ i.2.2 * star (rootControl ρ j.2.2)) *
    star (amplitude ψ (attach j.1 j.2)) =
    (amplitude ψ (attach i.1 i.2) * rootControl ρ i.2.2) *
      star (amplitude ψ (attach j.1 j.2) * rootControl ρ j.2.2)
  rw [star_mul]
  ring

theorem act_return {n : ℕ} (K : Fin n → CMatrix Final Final) (W : CMatrix Wire Wire) :
    (apply K W).submatrix splitWire.symm splitWire.symm =
      PurificationBranch.act K (W.submatrix splitWire.symm splitWire.symm) := rfl

theorem exists_instrument (ψ : Qubit → ℂ) (ρ : Density Qubit) (W : CMatrix Wire Wire)
    (hW : W.PosSemidef)
    (h : (discardFinal (switch ψ ρ.matrix)-discardFinal W).PosSemidef) :
    ∃ (I : Instrument) (o : Fin I.reports), I.branch o (switch ψ (pureControl ρ).matrix)=W := by
  let V := seedAmplitude ψ ρ
  have hv : V*Vᴴ=discardFinal (switch ψ ρ.matrix) := by
    rw [← PurificationBranch.seed_marginal,← pure_seed,← discardFinal_partialTrace,
      pureControl_marginal]
  have hd : (V*Vᴴ-partialTraceRight (W.submatrix splitWire.symm splitWire.symm)).PosSemidef := by
    rwa [hv,← discardFinal_partialTrace]
  obtain ⟨n,K,hK,hc⟩ := PurificationBranch.exists_branch V
    (W.submatrix splitWire.symm splitWire.symm) (hW.submatrix _) hd
  refine ⟨BranchCompletion.instrument K hc,(0 : Fin 2),?_⟩
  rw [BranchCompletion.selected_return]
  have he : (apply K (switch ψ (pureControl ρ).matrix)).submatrix splitWire.symm splitWire.symm=
      W.submatrix splitWire.symm splitWire.symm := by
    rw [act_return,pure_seed]
    exact hK
  ext i j
  simpa using congrArg (fun M => M (splitWire i) (splitWire j)) he

theorem discard_sub (A B : CMatrix Wire Wire) : discardFinal (A-B)=discardFinal A-discardFinal B := by
  ext i j
  simp [discardFinal,Finset.sum_sub_distrib]

theorem branch_domination (T : Protocol) (l : Leaves T) (W : CMatrix Wire Wire)
    (hW : W.PosSemidef) : (discardFinal W-discardFinal (InstrumentTrees.branch T l W)).PosSemidef := by
  have he : (∑ k ∈ Finset.univ.erase l, InstrumentTrees.branch T k W)=total T W-InstrumentTrees.branch T l W := by
    apply eq_sub_iff_add_eq.mpr
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ l),forget]
  have hp : (total T W-InstrumentTrees.branch T l W).PosSemidef := by
    rw [← he]
    exact Matrix.posSemidef_sum _ (fun k _ => InstrumentTrees.branch_positive T k W hW)
  have hd := discardFinal_positive _ hp
  rwa [discard_sub,total_discard] at hd

/-- This is a matrix criterion, not a definition by a generated orbit. -/
def Recognized (W : CMatrix Wire Wire) : Prop := W.PosSemidef ∧
  ∃ (ψ : Qubit → ℂ) (_ : Normalized ψ) (ρ : Density Qubit),
    (discardFinal (switch ψ ρ.matrix)-discardFinal W).PosSemidef

theorem tree_recognized (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit)
    (T : Protocol) (l : Leaves T) : Recognized (InstrumentTrees.branch T l (switch ψ ρ.matrix)) :=
  ⟨InstrumentTrees.branch_positive _ _ _ (switch_positive ψ ρ),ψ,hψ,ρ,
    branch_domination _ _ _ (switch_positive ψ ρ)⟩

theorem recognized_iff_instrument (W : CMatrix Wire Wire) : Recognized W ↔
    ∃ (ψ : Qubit → ℂ) (_ : Normalized ψ) (ρ : Density Qubit)
      (I : Instrument) (o : Fin I.reports), W=I.branch o (switch ψ ρ.matrix) := by
  constructor
  · rintro ⟨hp,ψ,hψ,ρ,hd⟩
    obtain ⟨I,o,he⟩ := exists_instrument ψ ρ W hp hd
    exact ⟨ψ,hψ,pureControl ρ,I,o,he.symm⟩
  · rintro ⟨ψ,hψ,ρ,I,o,rfl⟩
    have hp := tree_recognized ψ hψ ρ (.step I (fun _ => .stop)) ⟨o,()⟩
    have he : InstrumentTrees.branch (.step I (fun _ => .stop)) ⟨o,()⟩ (switch ψ ρ.matrix)=
        I.branch o (switch ψ ρ.matrix) := by
      ext i j
      simp [InstrumentTrees.branch,operator,Hidden,Instrument.branch,apply,krausMap,
        Fintype.sum_prod_type,Matrix.sum_apply]
    rwa [he] at hp

end SixBirdsQGGR.Process.ContinuationImage
