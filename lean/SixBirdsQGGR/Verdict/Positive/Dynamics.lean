import SixBirdsQGGR.Verdict.Positive.Reached

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Verdict.Positive
open ConcreteSemantics Mediation Process

open Packages Dynamics.TrackBFullMatrixParents

theorem same_future {ρ σ : Density Addr} (h : samePop ρ σ)
    (u : List Code) (v : List (Fin candidate.contextCount)) :
    futureQuantum candidate u v (realized ρ) = futureQuantum candidate u v (realized σ) ∧
    futureGeometry candidate u v (realized ρ) = futureGeometry candidate u v (realized σ) := by
  have he : v = [] := by cases v with
    | nil => rfl
    | cons i _ => exact Fin.elim0 i
  subst v
  have hh (τ : Density Addr) : (futureObject candidate u [] (realized τ)).1 =
      act (ProcessEmbedding.circuit alpha u) (output τ.matrix) := by
    rw [← native_state]; rfl
  have hw := same_order h
  obtain ⟨hl,hr⟩ := future_eq ρ.matrix σ.matrix h u
  constructor
  · apply Prod.ext
    · change partialTraceRight (futureObject candidate u [] (realized ρ)).1 =
        partialTraceRight (futureObject candidate u [] (realized σ)).1
      rw [hh,hh,hl]
    · refine Prod.ext ?_ rfl
      change conditionalComb (realized ρ).val.2 = conditionalComb (realized σ).val.2
      rw [← conditionalComb_dephase (realized ρ).val.2, hw, conditionalComb_dephase]
  · apply Prod.ext
    · apply congrArg Sum.inl
      funext i
      change (popAll (futureObject candidate u [] (realized ρ)).1 i).re =
        (popAll (futureObject candidate u [] (realized σ)).1 i).re
      rw [hh,hh,hr]
    · refine Prod.ext ?_ rfl
      change sectorWeight (realized ρ).val.2 = sectorWeight (realized σ).val.2
      rw [← sectorWeight_dephase (realized ρ).val.2, hw, sectorWeight_dephase]

theorem same_now {ρ σ : Density Addr} (h : samePop ρ σ) :
    quantum candidate (realized ρ) = quantum candidate (realized σ) ∧
    geometry candidate (realized ρ) = geometry candidate (realized σ) := by
  have h0 (j : Reach) : futureObject candidate [] [] j = j.val := by
    simp [futureObject, ProcessEmbedding.circuit, Continuation.run]
  have hs := same_future h [] []
  unfold futureQuantum futureGeometry at hs
  rw [h0,h0] at hs
  exact hs

theorem geometry_factor : FactorsOnImage (geometry candidate) (quantum candidate) := by
  apply (factorsOnImage_iff_fiberConstant _ _).mpr
  intro j k
  obtain ⟨ρ,rfl⟩ := reached j
  obtain ⟨σ,rfl⟩ := reached k
  exact fun h => (same_now (input_from_geometry h)).1

theorem all_dynamics : DynamicsThroughG candidate := by
  intro u v
  let f := fun j => (futureQuantum candidate u v j, futureGeometry candidate u v j)
  have he : FiberConstant (geometry candidate) f := by
    intro j k h
    obtain ⟨ρ,rfl⟩ := reached j
    obtain ⟨σ,rfl⟩ := reached k
    obtain ⟨hQ,hG⟩ := same_future (input_from_geometry h) u v
    exact Prod.ext hQ hG
  obtain ⟨g,hg⟩ := (factorsOnImage_iff_fiberConstant _ _).mpr he
  exact ⟨g, fun j => (hg j).symm⟩

