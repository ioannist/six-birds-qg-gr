import SixBirdsQGGR.Verdict.Positive.Dynamics

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Verdict.Positive
open ConcreteSemantics Mediation Process

open Packages

def recordOf (j : Reach) (i : Fin candidate.menu.length) :=
  queryValue candidate (candidate.menu.get i) j

theorem effect_read (M : Mat Full) (k : Addr) :
    (effect k * M).trace = popAll M k := by
  rw [Matrix.trace,Fintype.sum_prod_type]
  simp [effect,Matrix.diag_apply, Matrix.diagonal_mul, popAll, ite_mul]

theorem reads (j : Reach) (k : Addr) :
    queryValue candidate (test k) j = (popAll j.val.1 k).re :=
  congrArg Complex.re (effect_read j.val.1 k)

theorem input_from_record {ρ σ : Density Addr}
    (h : recordOf (realized ρ) = recordOf (realized σ)) : samePop ρ σ := by
  apply input_population _ _ (output_hermitian _) (output_hermitian _)
  intro k
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp (test_mem k)
  have he := congrFun h i
  rwa [recordOf, recordOf, hi, reads, reads, native_state, native_state] at he

theorem record_complete : FiberConstant recordOf
    (fun j => (quantum candidate j,geometry candidate j)) := by
  intro j k
  obtain ⟨ρ,rfl⟩ := reached j
  obtain ⟨σ,rfl⟩ := reached k
  intro h
  obtain ⟨ha,hb⟩ := same_now (input_from_record h)
  exact Prod.ext ha hb

theorem recognition : RecognizesQuantum candidate ∧ RecognizesGeometry candidate := by
  obtain ⟨f,hf⟩ := (factorsOnImage_iff_fiberConstant _ _).mpr record_complete
  let decode (r : Fin candidate.menu.length → ℝ) :=
    if h : r ∈ Set.range recordOf then f ⟨r,h⟩ else
      (quantum candidate (realized mediator),geometry candidate (realized mediator))
  have dh (j : Reach) : decode (recordOf j) = (quantum candidate j,geometry candidate j) := by
    dsimp only [decode]
    rw [dif_pos (show recordOf j ∈ Set.range recordOf from ⟨j,rfl⟩)]
    exact (hf j).symm
  exact ⟨⟨fun r => (decode r).1,fun j => congrArg Prod.fst (dh j)⟩,
    ⟨fun r => (decode r).2,fun j => congrArg Prod.snd (dh j)⟩⟩

theorem preparation_return : PreparationReturn candidate := by
  intro j
  obtain ⟨ρ,rfl⟩ := reached j
  exact ⟨sample ρ,rfl⟩

