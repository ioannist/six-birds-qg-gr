import SixBirdsQGGR.Process.LocalInstrument
import SixBirdsQGGR.Process.InstrumentTreeLaws
import SixBirdsQGGR.Operational.HistoryInstrumentTrees

/-! Actual rational Kraus realization of the joint-final tomography POVMs.
There are two public reports and three hidden operators per report. Hidden
operators are summed incoherently; no square-root or desired effect is a field.
All statements concern the four-dimensional joint target/control interface. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.FinalTomography
open LocalFrame FinalOperations InstrumentTrees

def operator (r : Setting) (o : Qubit) (k : Fin 3) : CMatrix Final Final :=
  if k = 0 then if o = 0 then 0 else 1 - projector r
  else (1/2 : ℂ) • projector r

theorem operator_effect (r : Setting) (o : Qubit) :
    (∑ k : Fin 3, (operator r o k).conjTranspose * operator r o k) = finalEffect r o := by
  have hp := (projector_positive r).isHermitian.eq
  fin_cases o <;>
    simp [operator,Fin.sum_univ_succ,finalEffect,Matrix.conjTranspose_smul,
      Matrix.conjTranspose_sub,hp,smul_smul,
      Matrix.sub_mul,Matrix.mul_sub,projector_square] <;> simp only [two_mul] <;> module

theorem complete (r : Setting) :
    (∑ o : Qubit, ∑ k : Fin 3, (operator r o k).conjTranspose * operator r o k) = 1 := by
  simp_rw [operator_effect]
  exact final_complete r

def instrument (r : Setting) : Instrument := ⟨2,3,operator r,complete r⟩
def protocol (r : Setting) : Protocol := .step (instrument r) (fun _ => .stop)
def leaf (r : Setting) (o : Qubit) : Leaves (protocol r) := ⟨o,()⟩

theorem compiled_operator (r : Setting) (o : Qubit) (h : Hidden (protocol r) (leaf r o)) :
    InstrumentTrees.operator (protocol r) (leaf r o) h = operator r o h.1 := by
  rcases h with ⟨k,u⟩
  cases u
  change 1 * operator r o k = operator r o k
  exact Matrix.one_mul _

theorem mass_return (r : Setting) (o : Qubit) (x : CMatrix Final Final) :
    Matrix.trace (krausMap (operator r o) x) = Matrix.trace (finalEffect r o * x) := by
  simp only [krausMap,Matrix.trace_sum]
  have hc (k : Fin 3) : Matrix.trace (operator r o k * x * (operator r o k).conjTranspose) =
      Matrix.trace (((operator r o k).conjTranspose * operator r o k) * x) := by
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc]
  simp_rw [hc]
  rw [← Matrix.trace_sum,← Matrix.sum_mul,operator_effect]

theorem native_mass_return (r : Setting) (o : Qubit) (x : CMatrix Final Final) :
    Operational.History.Output.treeMass (protocol r) (leaf r o) x =
      (Matrix.trace (finalEffect r o * x)).re := by
  unfold Operational.History.Output.treeMass Operational.History.Output.treeLeaf
  rw [Operational.History.Output.evolve_return]
  have he : krausMap (InstrumentTrees.operator (protocol r) (leaf r o)) x =
      krausMap (operator r o) x := by
    simp only [krausMap]
    simp_rw [compiled_operator]
    change (∑ h : Fin 3 × Unit, operator r o h.1 * x * (operator r o h.1).conjTranspose) = _
    simp [Fintype.sum_prod_type]
  rw [he,mass_return]

theorem operation_completely_positive {κ : Type*} [Fintype κ] [DecidableEq κ]
    (r : Setting) (o : Qubit) (x : CMatrix (Final × κ) (Final × κ))
    (hx : x.PosSemidef) : (matrixAmplification (krausMap (operator r o)) x).PosSemidef :=
  matrixAmplification_kraus_positive _ x hx

end SixBirdsQGGR.Process.FinalTomography
