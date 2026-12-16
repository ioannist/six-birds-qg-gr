import SixBirdsQGGR.Foundation.Hermitian
import SixBirdsQGGR.Foundation.Pinching

noncomputable section
open scoped BigOperators InnerProductSpace
namespace SixBirdsQGGR.HS

/-- Matrix entries with the Euclidean norm, hence the Hilbert–Schmidt geometry. -/
abbrev MatrixSpace (ι : Type*) := EuclideanSpace ℂ (ι × ι)

instance matrixSpaceRealInner (ι : Type*) [Fintype ι] :
    InnerProductSpace ℝ (MatrixSpace ι) := PiLp.innerProductSpace _

def hermitianSubmodule (ι : Type*) [Fintype ι] : Submodule ℝ (MatrixSpace ι) where
  carrier := {v | ∀ i j, star (v (j, i)) = v (i, j)}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw i j
    change star (v (j, i) + w (j, i)) = v (i, j) + w (i, j)
    rw [star_add, hv, hw]
  smul_mem' := by
    intro c v hv i j
    change star (c • v (j, i)) = c • v (i, j)
    rw [star_smul, star_trivial, hv]

/-- The inherited real inner product is the sum of entrywise real complex products. -/
abbrev HermitianSpace (ι : Type*) [Fintype ι] := hermitianSubmodule ι

instance hermitianSpaceRealInner (ι : Type*) [Fintype ι] :
    InnerProductSpace ℝ (HermitianSpace ι) := Submodule.innerProductSpace _

def toMatrix {ι : Type*} [Fintype ι] (v : HermitianSpace ι) : CMatrix ι ι :=
  fun i j => v.val (i, j)

theorem toMatrix_injective {ι : Type*} [Fintype ι] :
    Function.Injective (toMatrix (ι := ι)) := by
  intro v w h
  apply Subtype.ext
  ext p
  exact congrArg (fun M : CMatrix ι ι => M p.1 p.2) h

@[simp] theorem toMatrix_add {ι : Type*} [Fintype ι] (v w : HermitianSpace ι) :
    toMatrix (v + w) = toMatrix v + toMatrix w := rfl

@[simp] theorem toMatrix_smul {ι : Type*} [Fintype ι] (c : ℝ) (v : HermitianSpace ι) :
    toMatrix (c • v) = c • toMatrix v := rfl

theorem toMatrix_hermitian {ι : Type*} [Fintype ι] (v : HermitianSpace ι) :
    (toMatrix v).conjTranspose = toMatrix v := by
  ext i j
  exact v.property i j

def hermitianEquiv (ι : Type*) [Fintype ι] : Hermitian ι ≃ₗ[ℝ] HermitianSpace ι where
  toFun A := ⟨WithLp.toLp 2 (fun p => A.val p.1 p.2), by
    intro i j
    exact congrArg (fun M : Matrix ι ι ℂ => M i j) A.property⟩
  invFun v := ⟨toMatrix v, toMatrix_hermitian v⟩
  left_inv A := by rfl
  right_inv v := by apply Subtype.ext; ext p; rfl
  map_add' A B := by apply Subtype.ext; ext p; rfl
  map_smul' c A := by apply Subtype.ext; ext p; rfl

instance hermitianSpaceFinite (ι : Type*) [Fintype ι] :
    FiniteDimensional ℝ (HermitianSpace ι) :=
  FiniteDimensional.of_surjective (hermitianEquiv ι).toLinearMap (hermitianEquiv ι).surjective

instance hermitianSpaceComplete (ι : Type*) [Fintype ι] : CompleteSpace (HermitianSpace ι) :=
  FiniteDimensional.complete ℝ _

theorem finrank_hermitianSpace (ι : Type*) [Fintype ι] :
    Module.finrank ℝ (HermitianSpace ι) = Fintype.card ι ^ 2 :=
  (hermitianEquiv ι).finrank_eq.symm.trans (finrank_hermitian ι)

theorem inner_eq_sum {ι : Type*} [Fintype ι] (v w : HermitianSpace ι) :
    inner ℝ v w = ∑ i, ∑ j, (star (toMatrix v i j) * toMatrix w i j).re := by
  change inner ℝ v.val w.val = _
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [Complex.inner, toMatrix, starRingEnd_apply, mul_comm]

/-- For Hermitian matrices the real HS inner product is the ordinary trace pairing. -/
theorem inner_eq_trace {ι : Type*} [Fintype ι] (v w : HermitianSpace ι) :
    inner ℝ v w = (Matrix.trace (toMatrix v * toMatrix w)).re := by
  rw [inner_eq_sum]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (star (v.val (j, i)) * w.val (j, i)).re = (v.val (i, j) * w.val (j, i)).re
  rw [v.property i j]

/-- Real trace on the actual Hilbert–Schmidt Hermitian carrier. -/
def realTrace (ι : Type*) [Fintype ι] : HermitianSpace ι →ₗ[ℝ] ℝ where
  toFun v := (Matrix.trace (toMatrix v)).re
  map_add' v w := by simp [toMatrix, Matrix.trace, Complex.add_re, Finset.sum_add_distrib]
  map_smul' c v := by simp [toMatrix, Matrix.trace, Complex.smul_re, Finset.mul_sum]

def tracelessSubmodule (ι : Type*) [Fintype ι] : Submodule ℝ (HermitianSpace ι) :=
  (realTrace ι).ker

abbrev TracelessSpace (ι : Type*) [Fintype ι] := tracelessSubmodule ι

instance tracelessSpaceRealInner (ι : Type*) [Fintype ι] :
    InnerProductSpace ℝ (TracelessSpace ι) := Submodule.innerProductSpace _

instance tracelessSpaceFinite (ι : Type*) [Fintype ι] :
    FiniteDimensional ℝ (TracelessSpace ι) :=
  FiniteDimensional.of_injective (tracelessSubmodule ι).subtype Subtype.val_injective

instance tracelessSpaceComplete (ι : Type*) [Fintype ι] : CompleteSpace (TracelessSpace ι) :=
  FiniteDimensional.complete ℝ _

def diagonalUnit {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) : HermitianSpace ι :=
  hermitianEquiv ι ⟨Matrix.single i i 1, by
    change (Matrix.single i i (1 : ℂ)).conjTranspose = _
    simp⟩

@[simp] theorem realTrace_diagonalUnit {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    realTrace ι (diagonalUnit i) = 1 := by
  change (Matrix.trace (Matrix.single i i (1 : ℂ))).re = 1
  rw [Matrix.trace_single_eq_same]
  rfl

theorem realTrace_surjective (ι : Type*) [Fintype ι] [Nonempty ι] :
    Function.Surjective (realTrace ι) := by
  classical
  intro c
  refine ⟨c • diagonalUnit (Classical.choice inferInstance), ?_⟩
  simp

theorem finrank_tracelessSpace (ι : Type*) [Fintype ι] [Nonempty ι] :
    Module.finrank ℝ (TracelessSpace ι) = Fintype.card ι ^ 2 - 1 := by
  have h := (realTrace ι).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (realTrace_surjective ι),
    finrank_top, Module.finrank_self, finrank_hermitianSpace] at h
  change Module.finrank ℝ (LinearMap.ker (realTrace ι)) = _
  omega

/-- Pinching retains entire sector blocks, with its original matrix entries. -/
def pinch {ι X : Type*} [Fintype ι] [DecidableEq X] (labels : ι → X) :
    HermitianSpace ι →ₗ[ℝ] HermitianSpace ι where
  toFun v := ⟨WithLp.toLp 2 (fun p => if labels p.1 = labels p.2 then v.val p else 0), by
    intro i j
    change star (if labels j = labels i then v.val (j, i) else 0) =
      if labels i = labels j then v.val (i, j) else 0
    by_cases h : labels i = labels j
    · rw [if_pos h, if_pos h.symm, v.property]
    · rw [if_neg h, if_neg (Ne.symm h), star_zero]⟩
  map_add' v w := by
    apply Subtype.ext
    ext p
    change (if labels p.1 = labels p.2 then v.val p + w.val p else 0) =
      (if labels p.1 = labels p.2 then v.val p else 0) +
        (if labels p.1 = labels p.2 then w.val p else 0)
    split_ifs <;> simp
  map_smul' c v := by
    apply Subtype.ext
    ext p
    change (if labels p.1 = labels p.2 then c • v.val p else 0) =
      c • (if labels p.1 = labels p.2 then v.val p else 0)
    split_ifs <;> simp_all

@[simp] theorem toMatrix_pinch {ι X : Type*} [Fintype ι] [DecidableEq X]
    (labels : ι → X) (v : HermitianSpace ι) :
    toMatrix (pinch labels v) = pinching labels (toMatrix v) := rfl

theorem pinch_idempotent {ι X : Type*} [Fintype ι] [DecidableEq X]
    (labels : ι → X) : IsIdempotentElem (pinch labels) := by
  ext v p
  change (if labels p.1 = labels p.2 then
    (if labels p.1 = labels p.2 then v.val p else 0) else 0) =
      if labels p.1 = labels p.2 then v.val p else 0
  split_ifs <;> rfl

theorem pinch_symmetric {ι X : Type*} [Fintype ι] [DecidableEq X]
    (labels : ι → X) : (pinch labels).IsSymmetric := by
  intro v w
  rw [inner_eq_sum, inner_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (star (if labels i = labels j then toMatrix v i j else 0) * toMatrix w i j).re =
    (star (toMatrix v i j) * (if labels i = labels j then toMatrix w i j else 0)).re
  split_ifs <;> simp

theorem pinch_isSymmetricProjection {ι X : Type*} [Fintype ι] [DecidableEq X]
    (labels : ι → X) : (pinch labels).IsSymmetricProjection :=
  ⟨pinch_idempotent labels, pinch_symmetric labels⟩

def pinchContinuous {ι X : Type*} [Fintype ι] [DecidableEq X] (labels : ι → X) :
    HermitianSpace ι →L[ℝ] HermitianSpace ι := (pinch labels).toContinuousLinearMap

theorem pinch_eq_range_projection {ι X : Type*} [Fintype ι] [DecidableEq X]
    (labels : ι → X) :
    pinchContinuous labels = (LinearMap.range (pinch labels)).starProjection := by
  obtain ⟨_, h⟩ := LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp
    (pinch_isSymmetricProjection labels)
  ext x : 1
  exact LinearMap.congr_fun h x

/-- The native row range consists exactly of block-diagonal Hermitian matrices. -/
theorem mem_range_pinch_iff {ι X : Type*} [Fintype ι] [DecidableEq X]
    (labels : ι → X) (v : HermitianSpace ι) :
    v ∈ LinearMap.range (pinch labels) ↔
      ∀ i j, labels i ≠ labels j → toMatrix v i j = 0 := by
  constructor
  · rintro ⟨w, rfl⟩ i j h
    change (if labels i = labels j then w.val (i, j) else 0) = 0
    rw [if_neg h]
  · intro h
    refine ⟨v, ?_⟩
    apply Subtype.ext
    ext p
    change (if labels p.1 = labels p.2 then v.val p else 0) = v.val p
    split_ifs with hp
    · rfl
    · exact (h p.1 p.2 hp).symm

@[simp] theorem realTrace_pinch {ι X : Type*} [Fintype ι] [DecidableEq X]
    (labels : ι → X) (v : HermitianSpace ι) : realTrace ι (pinch labels v) = realTrace ι v := by
  change (Matrix.trace (pinching labels (toMatrix v))).re = _
  rw [Sbtq.trace_recordPinch]
  rfl

def pinchTraceless {ι X : Type*} [Fintype ι] [DecidableEq X] (labels : ι → X) :
    TracelessSpace ι →ₗ[ℝ] TracelessSpace ι :=
  (pinch labels).restrict fun v hv => by
    change realTrace ι (pinch labels v) = 0
    rw [realTrace_pinch]
    exact hv

def pinchTracelessContinuous {ι X : Type*} [Fintype ι] [DecidableEq X] (labels : ι → X) :
    TracelessSpace ι →L[ℝ] TracelessSpace ι :=
  (pinchTraceless labels).toContinuousLinearMap

theorem pinchTraceless_isSymmetricProjection {ι X : Type*} [Fintype ι] [DecidableEq X]
    (labels : ι → X) : (pinchTraceless labels).IsSymmetricProjection := by
  constructor
  · apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact LinearMap.congr_fun (pinch_idempotent labels) v.val
  · intro v w
    exact pinch_symmetric labels v.val w.val

instance pinchTracelessRangeProjection {ι X : Type*} [Fintype ι] [DecidableEq X]
    (labels : ι → X) : (LinearMap.range (pinchTraceless labels)).HasOrthogonalProjection :=
  (pinchTraceless_isSymmetricProjection labels).hasOrthogonalProjection_range

theorem pinchTraceless_eq_range_projection {ι X : Type*} [Fintype ι] [DecidableEq X]
    (labels : ι → X) :
    pinchTracelessContinuous labels = (LinearMap.range (pinchTraceless labels)).starProjection := by
  obtain ⟨_, h⟩ := LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp
    (pinchTraceless_isSymmetricProjection labels)
  ext x : 1
  exact LinearMap.congr_fun h x

end SixBirdsQGGR.HS
