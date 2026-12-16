import SixBirdsQGGR.Process.CombOutputReturn
import SixBirdsQGGR.Operational.LocalMemoryPrograms

/-! Applicability to every typed local-memory program and every public leaf.
Local programs retain/change memory inside one lab visit; the circuit's E/D
memories are separate inter-visit quantum wires. Hidden Kraus labels are never
summed coherently. Public report forgetting returns the actual total output. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.Comb
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]

theorem tester_output_sum_left {J : Type*} [Fintype J]
    (W : CMatrix Wire Wire) (M : J → AncChoi α) (N : AncChoi β)
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    testerOutput W (∑ j, M j) N σ = ∑ j, testerOutput W (M j) N σ := by
  ext f g
  have h := outcomeProbability_sum_left M N (Matrix.single g f 1) σ W
  simp_rw [← tester_output_pairing] at h
  simpa only [Matrix.trace_single_mul,one_mul,one_smul,Matrix.sum_apply] using h

theorem tester_output_sum_right {J : Type*} [Fintype J]
    (W : CMatrix Wire Wire) (M : AncChoi α) (N : J → AncChoi β)
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    testerOutput W M (∑ j, N j) σ = ∑ j, testerOutput W M (N j) σ := by
  ext f g
  have h := outcomeProbability_sum_right M N (Matrix.single g f 1) σ W
  simp_rw [← tester_output_pairing] at h
  simpa only [Matrix.trace_single_mul,one_mul,one_smul,Matrix.sum_apply] using h

open Operational.LocalMemory
variable {R E D U V : Type*} [Fintype R] [Fintype E] [Fintype D]
  [Fintype U] [Fintype V] [DecidableEq E] [DecidableEq D]
variable (C : Circuit R E D U V)
variable {A B : Alphabet} {i : Fin A.states} {j : Fin B.states}

def programOutput (T : Program A i) (S : Program B j) (l : Leaves T) (m : Leaves S)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ)) :=
  nativeOutput C (operator T l) (operator S m) σ

def programTotal (T : Program A i) (S : Program B j)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ)) :=
  nativeOutput C (family T) (family S) σ

theorem program_output_return (T : Program A i) (S : Program B j) (l : Leaves T) (m : Leaves S)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ)) :
    programOutput C T S l m σ = testerOutput (process C) (choi T l) (choi S m) σ :=
  native_output_return C _ _ σ

theorem program_born_return (T : Program A i) (S : Program B j) (l : Leaves T) (m : Leaves S)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ))
    (F : CMatrix (γ×Final) (γ×Final)) :
    Matrix.trace (F * programOutput C T S l m σ) =
      outcomeProbability (choi T l) (choi S m) F σ (process C) :=
  native_born_return C _ _ σ F

theorem program_forget (T : Program A i) (S : Program B j)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ)) :
    (∑ l, ∑ m, programOutput C T S l m σ) = programTotal C T S σ := by
  rw [programTotal,native_output_return,← choi_forget T,← choi_forget S,
    tester_output_sum_left]
  simp_rw [tester_output_sum_right,program_output_return]

theorem program_output_positive (T : Program A i) (S : Program B j)
    (l : Leaves T) (m : Leaves S)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ))
    (hσ : σ.PosSemidef) : (programOutput C T S l m σ).PosSemidef :=
  native_output_positive C _ _ σ hσ

end SixBirdsQGGR.Process.Comb
