import SixBirdsQGGR.Process.CombRealizedTesters
import SixBirdsQGGR.Process.CombMixtureValidity
import SixBirdsQGGR.Process.CombOutputControls

/-! Complex source-Choi realization, zero spectral support, and actual
subnormalized selected-outcome controls. The complete two-report instrument
is physical; a selected report is not promoted to a deterministic channel. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Process.Comb.NormalizationControls

def phaseBox (h : Qubit) : CMatrix Qubit (Qubit×Qubit) := fun o p =>
  if p.1=h ∧ o=p.2 then (if o=0 then 1 else Complex.I) else 0
theorem phase_complete : ∑ h, (phaseBox h).conjTranspose * phaseBox h = 1 := by
  ext ⟨a,i⟩ ⟨b,j⟩
  fin_cases a <;> fin_cases i <;> fin_cases b <;> fin_cases j <;>
    norm_num [phaseBox,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.one_apply]
def phaseChoi : AncChoi Qubit := sourceChoi phaseBox
theorem phase_positive : phaseChoi.PosSemidef := sourceChoi_positive phaseBox
theorem phase_tp : AncTP phaseChoi := by
  intro a b
  have h := sourceChoi_tp phaseBox phase_complete a b
  by_cases hab : a=b <;> simpa [phaseChoi,hab] using h
theorem phase_complex_entry : phaseChoi ((0,0),0) ((0,1),1) = Complex.I := by
  norm_num [phaseChoi,sourceChoi_entry,phaseBox,Fin.sum_univ_two]
theorem realized_phase_entry :
    sourceChoi (ChoiRealization.operators phaseChoi phase_positive) ((0,0),0) ((0,1),1) = Complex.I := by
  rw [ChoiRealization.choi_return,phase_complex_entry]

theorem zero_labels : Fintype.card (ChoiRealization.Labels (0:AncChoi Qubit) Matrix.PosSemidef.zero) = 0 := by
  change Fintype.card (PositiveGramFactor.Support (0:AncChoi Qubit) Matrix.PosSemidef.zero) = 0
  rw [PositiveGramFactor.support_card_eq_rank]
  simp

def halfChoi : AncChoi Qubit := (1/2:ℂ) • phaseChoi
theorem half_positive : halfChoi.PosSemidef :=
  phase_positive.smul (by norm_num [Complex.nonneg_iff])
theorem half_total : (∑ _ : Qubit, halfChoi) = phaseChoi := by
  ext i j
  simp only [Fin.sum_univ_two,halfChoi,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring
theorem half_total_tp : AncTP (∑ _ : Qubit, halfChoi) := by rw [half_total]; exact phase_tp
theorem realized_half_complete :
    (∑ r, (ChoiRealization.family (fun _ : Qubit => halfChoi) (fun _ => half_positive) r).conjTranspose *
      ChoiRealization.family (fun _ : Qubit => halfChoi) (fun _ => half_positive) r) = 1 :=
  realized_family_complete _ _ half_total_tp
theorem half_not_tp : ¬ AncTP halfChoi := by
  intro h
  have he := h (0,0) (0,0)
  have ht := phase_tp (0,0) (0,0)
  have hf : (∑ x, halfChoi ((0,0),x) ((0,0),x)) = 1/2 := by
    simp only [halfChoi,Matrix.smul_apply,smul_eq_mul,← Finset.mul_sum]
    rw [ht]
    norm_num
  rw [hf] at he
  norm_num at he

theorem outcome_smul_left {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (z : ℂ) (M : AncChoi α) (N : AncChoi β) (F : CMatrix (γ×Final) (γ×Final))
    (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) (W : CMatrix Wire Wire) :
    outcomeProbability (z • M) N F σ W = z * outcomeProbability M N F σ W := by
  have ht : ancTest (z • M) N = z • ancTest M N := by
    ext i j
    simp [ancTest,Matrix.smul_apply,smul_eq_mul,mul_assoc]
  have he : (z • ancTest M N) ⊗ₖ F = z • (ancTest M N ⊗ₖ F) := by
    ext i j
    simp [Matrix.kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc]
  simp only [outcomeProbability,ht,he,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]

variable {R E D U V β γ : Type*} [Fintype R] [Fintype E] [Fintype D]
  [Fintype U] [Fintype V] [DecidableEq E] [DecidableEq D]
  [Fintype β] [Fintype γ] [DecidableEq γ]

theorem half_success (C : Circuit R E D U V) (N : AncChoi β) (hN : AncTP N)
    (σ : Density ((Qubit×β)×γ)) : outcomeProbability halfChoi N 1 σ.matrix (process C) = 1/2 := by
  rw [halfChoi,outcome_smul_left,outcome_identity_trace C _ _ _ phase_tp hN,σ.trace_one,mul_one]

def referenceDensity : Density ((Qubit×Qubit)×Qubit) :=
  ⟨OutputControls.shared,OutputControls.shared_positive,OutputControls.shared_trace⟩
theorem swap_tp : AncTP (sourceChoi OutputControls.swapBox) := by
  intro a b
  have h := sourceChoi_tp OutputControls.swapBox OutputControls.swap_box_complete a b
  by_cases hab : a=b <;> simpa [hab] using h
theorem half_reference : outcomeProbability halfChoi (sourceChoi OutputControls.swapBox) 1
    referenceDensity.matrix (process OutputControls.circuit) = 1/2 :=
  half_success OutputControls.circuit _ swap_tp referenceDensity

end SixBirdsQGGR.Process.Comb.NormalizationControls
