import SixBirdsQGGR.Operational.L0.ExportedNormalization
import SixBirdsQGGR.Operational.L0.ExpandedRecognition

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.History.ExportedMemory
open Process
variable {α β α' β' γ H K : Type*}
  [Fintype α] [Fintype β] [Fintype α'] [Fintype β'] [Fintype γ]
  [Fintype H] [Fintype K]

theorem family_normalized [DecidableEq α] [DecidableEq β]
    (s : Data) (hs : Positive s) (hn : History.Normalized s)
    (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ)
    (A : H → CMatrix (α' × Qubit) (α × Qubit))
    (B : K → CMatrix (β' × Qubit) (β × Qubit))
    (hA : ∑ h, (A h).conjTranspose * A h = 1)
    (hB : ∑ k, (B k).conjTranspose * B k = 1)
    (σ : Density ((α × β) × γ)) : Matrix.trace (family s ψ A B σ.matrix) = 1 := by
  classical
  rw [← family_return,trace_processOutput,← outcomeProbability_identity]
  exact outcomeProbability_switch_identity_normalized ψ hψ (recognizedDensity s hs hn) σ _ _
    (erase_source_tp A hA) (erase_source_tp B hB)

end SixBirdsQGGR.Operational.History.ExportedMemory

namespace SixBirdsQGGR.Operational.LocalMemory.Exported
open Process History History.ExportedMemory
variable {A B : Alphabet} {i : Fin A.states} {j : Fin B.states}
  {γ : Type*} [Fintype γ]

theorem erased_total_tp (T : Program A i) :
    AncTP (∑ l, eraseChoi (choi T l)) := by
  classical
  intro x y
  have h := congrArg (fun X => X x y) (raw_complete T)
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.one_apply,Fintype.sum_prod_type] at h
  simp only [Matrix.sum_apply,eraseChoi,choi,sourceChoi_entry]
  rw [Finset.sum_comm]
  calc
    _ = ∑ l : Leaves T, ∑ h : RawHidden T l,
        ∑ m : A.memory (terminal T l), ∑ t : Qubit,
          star (rawOperator T l h (m,t) x) * rawOperator T l h (m,t) y := by
      apply Finset.sum_congr rfl
      intro l _
      rw [sum_pull_two]
      apply Finset.sum_congr rfl
      intro k _
      exact Finset.sum_comm
    _ = _ := h

/-- Complete total mass with both terminal memories retained. The proof traces
those outputs only to compare against the already checked ancillary law. -/
theorem all_programs_normalized (s : History.Data) (hs : History.Positive s)
    (hn : History.Normalized s) (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ)
    (T : Program A i) (U : Program B j)
    (σ : Density ((A.memory i × B.memory j) × γ)) :
    (∑ l : Leaves T, ∑ m : Leaves U, Matrix.trace (output s ψ T U l m σ.matrix)) = 1 := by
  classical
  simp_rw [native_output_return,trace_processOutput,← outcomeProbability_identity]
  simp_rw [← outcomeProbability_sum_right]
  rw [← outcomeProbability_sum_left]
  exact outcomeProbability_switch_identity_normalized ψ hψ (recognizedDensity s hs hn) σ _ _
    (erased_total_tp T) (erased_total_tp U)

theorem output_positive (s : History.Data) (hs : History.Positive s) (ψ : Qubit → ℂ)
    (T : Program A i) (U : Program B j) (l : Leaves T) (m : Leaves U)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ))
    (hσ : σ.PosSemidef) : (output s ψ T U l m σ).PosSemidef :=
  family_positive s hs ψ _ _ σ hσ

/-- Each leaf may have its own final joint POVM on its own exported carrier. -/
theorem complete_measured_total [DecidableEq γ] {C : Type*} [Fintype C]
    (s : History.Data) (hs : History.Positive s) (hn : History.Normalized s)
    (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ)
    (T : Program A i) (U : Program B j)
    (σ : Density ((A.memory i × B.memory j) × γ))
    (E : (l : Leaves T) → (m : Leaves U) → C →
      CMatrix (Out (A.memory (terminal T l)) (B.memory (terminal U m)) γ)
        (Out (A.memory (terminal T l)) (B.memory (terminal U m)) γ))
    (hE : ∀ l m, ∑ c, E l m c = 1) :
    (∑ l, ∑ m, ∑ c, Matrix.trace (E l m c * output s ψ T U l m σ.matrix)) = 1 := by
  have h (l : Leaves T) (m : Leaves U) :
      (∑ c, Matrix.trace (E l m c * output s ψ T U l m σ.matrix)) =
        Matrix.trace (output s ψ T U l m σ.matrix) := by
    rw [← Matrix.trace_sum,← Matrix.sum_mul,hE,Matrix.one_mul]
  simp_rw [h]
  exact all_programs_normalized s hs hn ψ hψ T U σ

theorem measured_nonnegative (s : History.Data) (hs : History.Positive s) (ψ : Qubit → ℂ)
    (T : Program A i) (U : Program B j) (l : Leaves T) (m : Leaves U)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ))
    (hσ : σ.PosSemidef)
    (E : CMatrix (Out (A.memory (terminal T l)) (B.memory (terminal U m)) γ)
      (Out (A.memory (terminal T l)) (B.memory (terminal U m)) γ))
    (hE : E.PosSemidef) : 0 ≤ Matrix.trace (E * output s ψ T U l m σ) :=
  trace_psd_pairing _ _ hE (output_positive s hs ψ T U l m σ hσ)

theorem complete_probability_law [DecidableEq γ] {C : Type*} [Fintype C]
    (s : History.Data) (hs : History.Positive s) (hn : History.Normalized s)
    (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ)
    (T : Program A i) (U : Program B j)
    (σ : Density ((A.memory i × B.memory j) × γ))
    (E : (l : Leaves T) → (m : Leaves U) → C →
      CMatrix (Out (A.memory (terminal T l)) (B.memory (terminal U m)) γ)
        (Out (A.memory (terminal T l)) (B.memory (terminal U m)) γ))
    (hpE : ∀ l m c, (E l m c).PosSemidef) (hE : ∀ l m, ∑ c, E l m c = 1) :
    (∑ l, ∑ m, ∑ c, (Matrix.trace (E l m c * output s ψ T U l m σ.matrix)).re) = 1 ∧
    ∀ l m c, 0 ≤ (Matrix.trace (E l m c * output s ψ T U l m σ.matrix)).re ∧
      (Matrix.trace (E l m c * output s ψ T U l m σ.matrix)).re ≤ 1 := by
  have hp (l : Leaves T) (m : Leaves U) (c : C) :
      0 ≤ (Matrix.trace (E l m c * output s ψ T U l m σ.matrix)).re :=
    (Complex.nonneg_iff.mp (measured_nonnegative s hs ψ T U l m σ.matrix σ.positive
      (E l m c) (hpE l m c))).1
  have ht : (∑ l, ∑ m, ∑ c,
      (Matrix.trace (E l m c * output s ψ T U l m σ.matrix)).re) = 1 := by
    simp only [← Complex.re_sum]
    rw [complete_measured_total s hs hn ψ hψ T U σ E hE]
    rfl
  refine ⟨ht,?_⟩
  intro l m c
  refine ⟨hp l m c,?_⟩
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun r : Leaves T × Leaves U × C =>
      (Matrix.trace (E r.1 r.2.1 r.2.2 * output s ψ T U r.1 r.2.1 σ.matrix)).re)
    (fun r _ => hp r.1 r.2.1 r.2.2) (Finset.mem_univ (l,m,c))
  simpa only [Fintype.sum_prod_type,ht] using h

/-- A zero-mass reported branch is a zero full matrix, before any subsequent
joint CP readout. It is retained as a declared public label. -/
theorem zero_mass_output (s : History.Data) (hs : History.Positive s) (ψ : Qubit → ℂ)
    (T : Program A i) (U : Program B j) (l : Leaves T) (m : Leaves U)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ))
    (hσ : σ.PosSemidef) (hz : Matrix.trace (output s ψ T U l m σ) = 0) :
    output s ψ T U l m σ = 0 := by
  apply History.Limits.zero_mass_output _ (output_positive s hs ψ T U l m σ hσ)
  simp [History.Limits.outputMass,hz]

end SixBirdsQGGR.Operational.LocalMemory.Exported
