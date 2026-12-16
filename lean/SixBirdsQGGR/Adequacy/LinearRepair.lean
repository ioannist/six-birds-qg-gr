import SixBirdsQGGR.Adequacy.RowSelector

noncomputable section
namespace SixBirdsQGGR.MinimumRepair
open SixBirdsNeedles.XiCore

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {k r : ℕ}

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

def coordinates (k : ℕ) : EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] (Fin k → ℝ) :=
  WithLp.linearEquiv 2 ℝ (Fin k → ℝ)

def selectEuclidean (idx : Fin r → Fin k) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  ((coordinates r).symm.toLinearMap.comp
    ((coordinateSelector idx).comp (coordinates k).toLinearMap)).toContinuousLinearMap

def residualCoordinates (L : E →L[ℝ] F) (D : E →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    E →ₗ[ℝ] (Fin k → ℝ) :=
  (coordinates k).toLinearMap.comp (residualMap D L).toLinearMap

def addedMeasurement (L : E →L[ℝ] F) (D : E →L[ℝ] EuclideanSpace ℝ (Fin k))
    (idx : Fin r → Fin k) : E →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  selectEuclidean idx ∘L residualMap D L

/-- Projection realizes the restricted map without changing its range. -/
theorem residual_range (L : E →L[ℝ] F) (D : E →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    LinearMap.range (residualMap D L).toLinearMap =
      LinearMap.range (hiddenMap L.toLinearMap D.toLinearMap) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨L.ker.starProjection x, L.ker.starProjection_apply_mem x⟩, rfl⟩
  · rintro ⟨x, rfl⟩
    refine ⟨x.val, ?_⟩
    change D (L.ker.starProjection x.val) = D x.val
    rw [Submodule.starProjection_eq_self_iff.mpr x.property]

theorem residualCoordinates_rank (L : E →L[ℝ] F)
    (D : E →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    Module.finrank ℝ (LinearMap.range (residualCoordinates L D)) =
      hiddenRank L.toLinearMap D.toLinearMap := by
  rw [residualCoordinates, LinearMap.range_comp, (coordinates k).finrank_map_eq,
    residual_range]
  rfl

theorem selected_repair_kernel (L : E →L[ℝ] F)
    (D : E →L[ℝ] EuclideanSpace ℝ (Fin k)) (idx : Fin r → Fin k)
    (hs : Submodule.span ℝ (Set.range (coordinateRows (residualCoordinates L D) ∘ idx)) =
      Submodule.span ℝ (Set.range (coordinateRows (residualCoordinates L D)))) :
    (joint L (addedMeasurement L D idx)).ker ≤ D.ker := by
  intro x hx
  rw [ker_joint] at hx
  have hm : selectEuclidean idx ((residualMap D L) x) = 0 := hx.2
  have hsx : coordinateSelector idx (residualCoordinates L D x) = 0 := by
    have h := congrArg (coordinates r) hm
    simpa [selectEuclidean, residualCoordinates] using h
  have hq := selected_rows_determine (residualCoordinates L D) idx hs x hsx
  change D x = 0
  apply (coordinates k).injective
  simpa [residualCoordinates, residualMap,
    Submodule.starProjection_eq_self_iff.mpr hx.1] using hq

theorem selected_repair_zero (L : E →L[ℝ] F)
    (D : E →L[ℝ] EuclideanSpace ℝ (Fin k)) (idx : Fin r → Fin k)
    (hs : Submodule.span ℝ (Set.range (coordinateRows (residualCoordinates L D) ∘ idx)) =
      Submodule.span ℝ (Set.range (coordinateRows (residualCoordinates L D)))) :
    xi D (joint L (addedMeasurement L D idx)) = 0 := by
  have h := exact_adequacy D (joint L (addedMeasurement L D idx))
  exact (h.1.trans (h.2.1.trans h.2.2)).mpr (selected_repair_kernel L D idx hs)

/-- M=R D PkerL uses exactly r independent original target rows and kills Xi. -/
theorem exists_minimum_repair (L : E →L[ℝ] F)
    (D : E →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    ∃ idx : Fin (hiddenRank L.toLinearMap D.toLinearMap) ↪ Fin k,
      LinearIndependent ℝ (coordinateRows (residualCoordinates L D) ∘ idx) ∧
      xi D (joint L (addedMeasurement L D idx)) = 0 := by
  have h : ∃ idx : Fin (Module.finrank ℝ (LinearMap.range (residualCoordinates L D))) ↪ Fin k,
      LinearIndependent ℝ (coordinateRows (residualCoordinates L D) ∘ idx) ∧
      xi D (joint L (addedMeasurement L D idx)) = 0 := by
    obtain ⟨idx, hi, hs, _⟩ := exists_coordinate_selector (residualCoordinates L D)
    exact ⟨idx, hi, selected_repair_zero L D idx hs⟩
  rw [← residualCoordinates_rank L D]
  exact h

/-- The singular Schur expression vanishes for the same constructed supplement. -/
theorem selected_schur_zero (L : E →L[ℝ] F)
    (D : E →L[ℝ] EuclideanSpace ℝ (Fin k)) (idx : Fin r → Fin k)
    (hs : Submodule.span ℝ (Set.range (coordinateRows (residualCoordinates L D) ∘ idx)) =
      Submodule.span ℝ (Set.range (coordinateRows (residualCoordinates L D)))) :
    xi D L - conditionalCross D (addedMeasurement L D idx) L ∘L
      pinv (xi (addedMeasurement L D idx) L) ∘L
      (conditionalCross D (addedMeasurement L D idx) L).adjoint = 0 := by
  rw [← chain_rule, selected_repair_zero L D idx hs]

/-- Any linear supplement making Xi vanish must have at least r scalar outputs. -/
theorem any_exact_repair_lower_bound {m : ℕ} (L : E →L[ℝ] F)
    (D : E →L[ℝ] EuclideanSpace ℝ (Fin k))
    (M : E →L[ℝ] EuclideanSpace ℝ (Fin m)) (hz : xi D (joint L M) = 0) :
    hiddenRank L.toLinearMap D.toLinearMap ≤ m := by
  have h := exact_adequacy D (joint L M)
  have hk := (h.1.trans (h.2.1.trans h.2.2)).mp hz
  rw [ker_joint] at hk
  have hk' : (L.toLinearMap.prod M.toLinearMap).ker ≤ D.toLinearMap.ker := by
    simpa only [LinearMap.ker_prod] using hk
  simpa using repair_dimension_lower_bound L.toLinearMap D.toLinearMap M.toLinearMap hk'

/-- Constructed application to the actual traceless HS carrier and native pinching. -/
theorem native_minimum_repair {ι X : Type*} [Fintype ι] [DecidableEq X]
    (labels : ι → X) (D : HS.TracelessSpace ι →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    ∃ idx : Fin (hiddenRank (Adequacy.native labels).toLinearMap D.toLinearMap) ↪ Fin k,
      LinearIndependent ℝ (coordinateRows (E := HS.TracelessSpace ι)
        (residualCoordinates (E := HS.TracelessSpace ι) (F := HS.TracelessSpace ι)
          (Adequacy.native labels) D) ∘ idx) ∧
      xi D (joint (E := HS.TracelessSpace ι) (F := HS.TracelessSpace ι)
        (Adequacy.native labels) (addedMeasurement (E := HS.TracelessSpace ι)
          (F := HS.TracelessSpace ι) (Adequacy.native labels) D idx)) = 0 :=
  exists_minimum_repair (E := HS.TracelessSpace ι) (F := HS.TracelessSpace ι)
    (Adequacy.native labels) D

end SixBirdsQGGR.MinimumRepair
