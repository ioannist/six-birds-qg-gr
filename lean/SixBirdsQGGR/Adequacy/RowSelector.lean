import SixBirdsQGGR.Adequacy.MinimumRepair

noncomputable section
namespace SixBirdsQGGR.MinimumRepair
open Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  {k r : ℕ}

def coordinateRows (T : E →ₗ[ℝ] (Fin k → ℝ)) (i : Fin k) : E →ₗ[ℝ] ℝ :=
  (LinearMap.proj i).comp T

/-- Every output is one selected original coordinate, with no linear recombination. -/
def coordinateSelector (idx : Fin r → Fin k) :
    (Fin k → ℝ) →ₗ[ℝ] (Fin r → ℝ) := LinearMap.pi (fun j => LinearMap.proj (idx j))

theorem coordinateRows_span (T : E →ₗ[ℝ] (Fin k → ℝ)) :
    Submodule.span ℝ (Set.range (coordinateRows T)) = LinearMap.range T.dualMap := by
  have hr : coordinateRows T = T.dualMap ∘ (Pi.basisFun ℝ (Fin k)).dualBasis := by
    funext i
    ext x
    simp [coordinateRows, LinearMap.dualMap_apply, Basis.dualBasis_apply, Pi.basisFun_repr]
  rw [hr]
  calc
    Submodule.span ℝ (Set.range (T.dualMap ∘ (Pi.basisFun ℝ (Fin k)).dualBasis)) =
        (Submodule.span ℝ (Set.range (Pi.basisFun ℝ (Fin k)).dualBasis)).map T.dualMap := by
      rw [Submodule.map_span, Set.range_comp]
    _ = LinearMap.range T.dualMap := by rw [Basis.span_eq, Submodule.map_top]

theorem coordinateRows_finrank (T : E →ₗ[ℝ] (Fin k → ℝ)) :
    finrank ℝ (Submodule.span ℝ (Set.range (coordinateRows T))) =
      finrank ℝ (LinearMap.range T) := by
  rw [coordinateRows_span, LinearMap.finrank_range_dualMap_eq_finrank_range]

theorem selected_rows_determine (T : E →ₗ[ℝ] (Fin k → ℝ)) (idx : Fin r → Fin k)
    (hs : Submodule.span ℝ (Set.range (coordinateRows T ∘ idx)) =
      Submodule.span ℝ (Set.range (coordinateRows T)))
    (x : E) (hx : coordinateSelector idx (T x) = 0) : T x = 0 := by
  have hv : Submodule.span ℝ (Set.range (coordinateRows T ∘ idx)) ≤
      (Module.Dual.eval ℝ E x).ker := by
    apply Submodule.span_le.mpr
    rintro f ⟨i, rfl⟩
    exact congrFun hx i
  rw [hs] at hv
  ext i
  exact hv (Submodule.subset_span (Set.mem_range_self i))

/-- A rank-sized independent spanning selection of actual coordinate rows exists,
including rank zero. The selected map has exactly the original kernel. -/
theorem exists_coordinate_selector (T : E →ₗ[ℝ] (Fin k → ℝ)) :
    ∃ idx : Fin (finrank ℝ (LinearMap.range T)) ↪ Fin k,
      LinearIndependent ℝ (coordinateRows T ∘ idx) ∧
      Submodule.span ℝ (Set.range (coordinateRows T ∘ idx)) =
        Submodule.span ℝ (Set.range (coordinateRows T)) ∧
      ((coordinateSelector idx).comp T).ker = T.ker := by
  classical
  obtain ⟨κ, a, ha, hs, hi⟩ := exists_linearIndependent' ℝ (coordinateRows T)
  haveI : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  have hc : Fintype.card κ = finrank ℝ (LinearMap.range T) := by
    calc
      Fintype.card κ = finrank ℝ (Submodule.span ℝ (Set.range (coordinateRows T ∘ a))) :=
        (finrank_span_eq_card hi).symm
      _ = finrank ℝ (LinearMap.range T) := by rw [hs, coordinateRows_finrank]
  let e : κ ≃ Fin (finrank ℝ (LinearMap.range T)) := Fintype.equivFinOfCardEq hc
  let idx : Fin (finrank ℝ (LinearMap.range T)) ↪ Fin k :=
    ⟨fun i => a (e.symm i), ha.comp e.symm.injective⟩
  have hr : Set.range (coordinateRows T ∘ idx) = Set.range (coordinateRows T ∘ a) := by
    ext f
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e.symm i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨e i, by simp [idx]⟩
  have hs' : Submodule.span ℝ (Set.range (coordinateRows T ∘ idx)) =
      Submodule.span ℝ (Set.range (coordinateRows T)) := by rw [hr, hs]
  refine ⟨idx, ?_, hs', ?_⟩
  · change LinearIndependent ℝ ((coordinateRows T ∘ a) ∘ e.symm)
    exact hi.comp _ e.symm.injective
  · apply le_antisymm
    · intro x hx
      exact selected_rows_determine T idx hs' x hx
    · intro x hx
      change coordinateSelector idx (T x) = 0
      rw [show T x = 0 from hx, map_zero]

end SixBirdsQGGR.MinimumRepair
