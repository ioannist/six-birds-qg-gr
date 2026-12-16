import SixBirdsQGGR.Continuum.KerrNativeFullRegionalQuantumReturn

/-!
P5834 SOURCE ONLY. Original V2.C2.JOINT / FAMILY / CONSUMPTION.
P5824 is an UNACCEPTED SOURCE dependency pending root qualification.
Material values are routed coherently, never discarded or replaced by sector
probabilities. No desired routing/reduction/limit is an assumed record field.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology BigOperators InnerProductSpace TensorProduct Matrix ComplexOrder ENNReal

attribute [default_instance 200] Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace SixBirdsQGGR.Continuum.C2KerrNativeRegionalMaterialRouting
open C2KerrCornerAttachment C2KerrNativeCellQuantum C2KerrNativeMixedContinuum
open C2KerrNativeMeasurementLimit C2KerrNativeTripleInstrument
open C2KerrNativeMixedMeasurement C2KerrNativeSampling
open C2KerrNativeFullRegionalQuantumReturn

abbrev Pattern := Bool × (Bool × Bool)

private theorem completion_isometry_norm
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (f : X →ₗᵢ[ℂ] Y) (x : UniformSpace.Completion X) :
    ‖(f.toContinuousLinearMap.extend UniformSpace.Completion.toComplL) x‖ = ‖x‖ := by
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq (f.toContinuousLinearMap.extend
      (UniformSpace.Completion.toComplL : X →L[ℂ] UniformSpace.Completion X)).continuous.norm
      continuous_norm) ?_
  intro z
  have he : (f.toContinuousLinearMap.extend UniformSpace.Completion.toComplL)
      (z : UniformSpace.Completion X) = f z :=
    ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
      (UniformSpace.Completion.isUniformInducing_coe X) z
  rw [he, UniformSpace.Completion.norm_coe]
  exact f.norm_map z

private theorem varying_bounded_maps_tendsto
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (T : ℕ → X →L[ℂ] Y) (C : ℝ) (u : ℕ → X) (x : X) (y : Y)
    (hu : Tendsto u atTop (𝓝 x))
    (hT : Tendsto (fun n => T n x) atTop (𝓝 y))
    (hb : ∀ n z, ‖T n z‖ ≤ C * ‖z‖) :
    Tendsto (fun n => T n (u n)) atTop (𝓝 y) := by
  have hd : Tendsto (fun n => dist (T n x) (T n (u n))) atTop (𝓝 (0 : ℝ)) := by
    apply squeeze_zero (fun _ => dist_nonneg) (fun n => show dist _ _ ≤ C * dist x (u n) from by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact hb n (x - u n))
    simpa (config := {congrConsts := false}) only [dist_self, mul_zero] using
      ((tendsto_const_nhds (x := x)).dist hu).const_mul C
  exact hT.congr_dist hd

private theorem born_initial_budget_tendsto
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    (v : ℕ → Z) (u : ℕ → ℕ → Z) (g : ℕ → ℝ)
    (hg : Summable (fun i => g i ^ 2)) (hg0 : ∀ i, 0 ≤ g i)
    (hu : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (v i)))
    (hdom : ∀ n i, ‖u n i‖ ≤ g i) (A : Z →L[ℂ] Z) :
    Tendsto (fun n => born (u n) A) atTop (𝓝 (born v A)) := by
  unfold born
  apply tendsto_tsum_of_dominated_convergence (hg.mul_left ‖A‖)
  · intro i
    exact (hu i).inner (A.continuous.tendsto _ |>.comp (hu i))
  · exact Eventually.of_forall (fun n i => by
      have hs : ‖u n i‖ ^ 2 ≤ g i ^ 2 := by
        nlinarith [hdom n i,norm_nonneg (u n i),hg0 i]
      calc
        _ ≤ ‖u n i‖ * ‖A (u n i)‖ := norm_inner_le_norm _ _
        _ ≤ ‖u n i‖ * (‖A‖ * ‖u n i‖) :=
          mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
        _ = ‖A‖ * ‖u n i‖ ^ 2 := by ring
        _ ≤ ‖A‖ * g i ^ 2 := mul_le_mul_of_nonneg_left hs (norm_nonneg A))

variable (P : Parameters) (Mat : Type) [Fintype Mat] [DecidableEq Mat]

def regionMaterial (b : Bool) (a : Mat) (u : H P) : Occupation (F := MaterialParticle P Mat) :=
  if b then occupied (lp.single 2 a u) else vacuum

def environmentMaterial (b : Bool) (a : Mat) (u : H P) : Occupation (F := MaterialParticle P Mat) :=
  if b then vacuum else occupied (lp.single 2 a u)

def regionMarker (b : Bool) (u : H P) : Occupation (F := H P) := if b then occupied u else vacuum
def environmentMarker (b : Bool) (u : H P) : Occupation (F := H P) := if b then vacuum else occupied u

def regionalTerm (p : Pattern) (m : Material Mat) (u v w : H P) : RegionalAmbient P Mat :=
  C2CompletedHilbertTensor.pure (1 : ℂ) (regionMaterial P Mat p.1 m.1 u)
    (regionMaterial P Mat p.2.1 m.2 v) (regionMarker P p.2.2 w)

def environmentTerm (p : Pattern) (m : Material Mat) (u v w : H P) : RegionalAmbient P Mat :=
  C2CompletedHilbertTensor.pure (1 : ℂ) (environmentMaterial P Mat p.1 m.1 u)
    (environmentMaterial P Mat p.2.1 m.2 v) (environmentMarker P p.2.2 w)

def routingTerm (p : Pattern) (m : Material Mat) (u v w : H P) : RegionalEnvironmentAmbient P Mat :=
  C2CompletedHilbertTensor.pure (1 : ℂ) (regionalTerm P Mat p m u v w)
    (environmentTerm P Mat p m u v w) (1 : ℂ)

theorem material_pair_inner (b c : Bool) (a d : Mat) (u v : H P) :
    inner ℂ (regionMaterial P Mat b a u) (regionMaterial P Mat c d v) *
      inner ℂ (environmentMaterial P Mat b a u) (environmentMaterial P Mat c d v) =
      if b = c ∧ a = d then inner ℂ u v else 0 := by
  cases b <;> cases c <;> by_cases ha : a = d <;>
    simp (config := {congrConsts := false}) [regionMaterial, environmentMaterial, occupied, vacuum, WithLp.prod_inner_apply,
      lp.inner_single_left, lp.single_apply, Pi.single_apply, ha]

theorem marker_pair_inner (b c : Bool) (u v : H P) :
    inner ℂ (regionMarker P b u) (regionMarker P c v) *
      inner ℂ (environmentMarker P b u) (environmentMarker P c v) =
      if b = c then inner ℂ u v else 0 := by
  cases b <;> cases c <;>
    simp (config := {congrConsts := false}) [regionMarker, environmentMarker, occupied, vacuum, WithLp.prod_inner_apply]

/-- Material labels are retained on whichever side is occupied. Different
occupancy sectors are orthogonal even when material/position values coincide. -/
theorem routingTerm_inner (p q : Pattern) (m n : Material Mat)
    (u v w x y z : H P) :
    inner ℂ (routingTerm P Mat p m u v w) (routingTerm P Mat q n x y z) =
      if p = q ∧ m = n then inner ℂ u x * inner ℂ v y * inner ℂ w z else 0 := by
  calc
    _ = (inner ℂ (regionMaterial P Mat p.1 m.1 u) (regionMaterial P Mat q.1 n.1 x) *
          inner ℂ (environmentMaterial P Mat p.1 m.1 u) (environmentMaterial P Mat q.1 n.1 x)) *
        (inner ℂ (regionMaterial P Mat p.2.1 m.2 v) (regionMaterial P Mat q.2.1 n.2 y) *
          inner ℂ (environmentMaterial P Mat p.2.1 m.2 v) (environmentMaterial P Mat q.2.1 n.2 y)) *
        (inner ℂ (regionMarker P p.2.2 w) (regionMarker P q.2.2 z) *
          inner ℂ (environmentMarker P p.2.2 w) (environmentMarker P q.2.2 z)) := by
      simp (config := {congrConsts := false}) only [routingTerm, regionalTerm, environmentTerm, C2CompletedHilbertTensor.pure_inner,
        RCLike.inner_apply, map_one, mul_one, one_mul]
      ring
    _ = _ := by
      rw [material_pair_inner, material_pair_inner, marker_pair_inner]
      split_ifs <;> simp_all (config := {congrConsts := false}) [Prod.ext_iff]

theorem routingTerm_add_first (p : Pattern) (m : Material Mat) (u u' v w : H P) :
    routingTerm P Mat p m (u + u') v w = routingTerm P Mat p m u v w + routingTerm P Mat p m u' v w := by
  have ho (x y : MaterialParticle P Mat) : occupied (x+y) = occupied x + occupied y := by
    simp (config := {congrConsts := false}) [occupied, ← WithLp.toLp_add]
  rcases p with ⟨b,c,d⟩
  cases b <;> simp (config := {congrConsts := false}) [routingTerm, regionalTerm, environmentTerm,
    regionMaterial, environmentMaterial, lp.single_add, ho, C2CompletedHilbertTensor.pure, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add,
    UniformSpace.Completion.coe_add]

theorem routingTerm_smul_first (p : Pattern) (m : Material Mat) (a : ℂ) (u v w : H P) :
    routingTerm P Mat p m (a • u) v w = a • routingTerm P Mat p m u v w := by
  have ho (c : ℂ) (x : MaterialParticle P Mat) : occupied (c • x) = c • occupied x := by
    simp (config := {congrConsts := false}) [occupied, ← WithLp.toLp_smul]
  rcases p with ⟨b,c,d⟩
  cases b <;> simp (config := {congrConsts := false}) [routingTerm, regionalTerm, environmentTerm,
    regionMaterial, environmentMaterial, lp.single_smul, ho, C2CompletedHilbertTensor.pure, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_smul,
    UniformSpace.Completion.coe_smul, RingHom.id_apply, smul_smul]

theorem routingTerm_add_middle (p : Pattern) (m : Material Mat) (u v v' w : H P) :
    routingTerm P Mat p m u (v + v') w = routingTerm P Mat p m u v w + routingTerm P Mat p m u v' w := by
  have ho (x y : MaterialParticle P Mat) : occupied (x+y) = occupied x + occupied y := by
    simp (config := {congrConsts := false}) [occupied, ← WithLp.toLp_add]
  rcases p with ⟨b,c,d⟩
  cases c <;> simp (config := {congrConsts := false}) [routingTerm, regionalTerm, environmentTerm,
    regionMaterial, environmentMaterial, lp.single_add, ho, C2CompletedHilbertTensor.pure, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add,
    UniformSpace.Completion.coe_add]

theorem routingTerm_smul_middle (p : Pattern) (m : Material Mat) (a : ℂ) (u v w : H P) :
    routingTerm P Mat p m u (a • v) w = a • routingTerm P Mat p m u v w := by
  have ho (c : ℂ) (x : MaterialParticle P Mat) : occupied (c • x) = c • occupied x := by
    simp (config := {congrConsts := false}) [occupied, ← WithLp.toLp_smul]
  rcases p with ⟨b,c,d⟩
  cases c <;> simp (config := {congrConsts := false}) [routingTerm, regionalTerm, environmentTerm,
    regionMaterial, environmentMaterial, lp.single_smul, ho, C2CompletedHilbertTensor.pure, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_smul,
    UniformSpace.Completion.coe_smul, RingHom.id_apply, smul_smul]

theorem routingTerm_add_last (p : Pattern) (m : Material Mat) (u v w w' : H P) :
    routingTerm P Mat p m u v (w + w') = routingTerm P Mat p m u v w + routingTerm P Mat p m u v w' := by
  have ho (x y : H P) : occupied (x+y) = occupied x + occupied y := by
    simp (config := {congrConsts := false}) [occupied, ← WithLp.toLp_add]
  rcases p with ⟨b,c,d⟩
  cases d <;> simp (config := {congrConsts := false}) [routingTerm, regionalTerm, environmentTerm,
    regionMarker, environmentMarker, ho, C2CompletedHilbertTensor.pure, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add,
    UniformSpace.Completion.coe_add]

theorem routingTerm_smul_last (p : Pattern) (m : Material Mat) (a : ℂ) (u v w : H P) :
    routingTerm P Mat p m u v (a • w) = a • routingTerm P Mat p m u v w := by
  have ho (c : ℂ) (x : H P) : occupied (c • x) = c • occupied x := by
    simp (config := {congrConsts := false}) [occupied, ← WithLp.toLp_smul]
  rcases p with ⟨b,c,d⟩
  cases d <;> simp (config := {congrConsts := false}) [routingTerm, regionalTerm, environmentTerm,
    regionMarker, environmentMarker, ho, C2CompletedHilbertTensor.pure, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_smul,
    UniformSpace.Completion.coe_smul, RingHom.id_apply, smul_smul]

def routingTrilinear (p : Pattern) (m : Material Mat) :
    H P →ₗ[ℂ] H P →ₗ[ℂ] H P →ₗ[ℂ] RegionalEnvironmentAmbient P Mat where
  toFun u :=
    { toFun := fun v =>
        { toFun := fun w => routingTerm P Mat p m u v w
          map_add' := routingTerm_add_last P Mat p m u v
          map_smul' := fun a w => routingTerm_smul_last P Mat p m a u v w }
      map_add' := by intro v v'; ext w; exact routingTerm_add_middle P Mat p m u v v' w
      map_smul' := by intro a v; ext w; exact routingTerm_smul_middle P Mat p m a u v w }
  map_add' := by intro u u'; ext v w; exact routingTerm_add_first P Mat p m u u' v w
  map_smul' := by intro a u; ext v w; exact routingTerm_smul_first P Mat p m a u v w

def sectorMultilinear (p : Pattern) : EuclideanSpace ℂ (Material Mat) →ₗ[ℂ]
    H P →ₗ[ℂ] H P →ₗ[ℂ] H P →ₗ[ℂ] RegionalEnvironmentAmbient P Mat where
  toFun a := ∑ m : Material Mat, a m • routingTrilinear P Mat p m
  map_add' := by intro a b; simp (config := {congrConsts := false}) [add_smul, Finset.sum_add_distrib]
  map_smul' := by intro c a; simp (config := {congrConsts := false}) [smul_smul, Finset.smul_sum]

def sectorAlgebraic (p : Pattern) : C2CompletedHilbertTensor.Algebraic
    (EuclideanSpace ℂ (Material Mat)) (H P) (H P) (H P) →ₗ[ℂ] RegionalEnvironmentAmbient P Mat :=
  TensorProduct.lift (TensorProduct.lift (TensorProduct.lift (sectorMultilinear P Mat p)))

theorem sectorAlgebraic_pure (p : Pattern) (a : EuclideanSpace ℂ (Material Mat)) (u v w : H P) :
    sectorAlgebraic P Mat p (((a ⊗ₜ[ℂ] u) ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] w) =
      ∑ m : Material Mat, a m • routingTerm P Mat p m u v w := by
  simp (config := {congrConsts := false}) [sectorAlgebraic, sectorMultilinear, routingTrilinear]

theorem sector_pure_inner (p : Pattern) (a b : EuclideanSpace ℂ (Material Mat))
    (u v w x y z : H P) :
    inner ℂ (∑ m : Material Mat, a m • routingTerm P Mat p m u v w)
      (∑ n : Material Mat, b n • routingTerm P Mat p n x y z) =
      inner ℂ a b * inner ℂ u x * inner ℂ v y * inner ℂ w z := by
  simp (config := {congrConsts := false}) only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, routingTerm_inner,
    starRingEnd_apply, eq_self_iff_true, true_and, mul_ite, ite_mul, mul_zero, zero_mul]
  simp (config := {congrConsts := false}) only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [show inner ℂ a b = ∑ m : Material Mat, star (a m) * b m by
    simp (config := {congrConsts := false}) [PiLp.inner_apply, RCLike.inner_apply, mul_comm]]
  simp (config := {congrConsts := false}) only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m _
  ring

/-! All algebraic four-tensors are covered, not only pure products. -/
theorem sectorAlgebraic_inner (p : Pattern)
    (s t : C2CompletedHilbertTensor.Algebraic
      (EuclideanSpace ℂ (Material Mat)) (H P) (H P) (H P)) :
    inner ℂ (sectorAlgebraic P Mat p s) (sectorAlgebraic P Mat p t) = inner ℂ s t := by
  have hpure (a : EuclideanSpace ℂ (Material Mat)) (u v w : H P)
      (t : C2CompletedHilbertTensor.Algebraic
        (EuclideanSpace ℂ (Material Mat)) (H P) (H P) (H P)) :
      inner ℂ (sectorAlgebraic P Mat p (((a ⊗ₜ[ℂ] u) ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] w))
        (sectorAlgebraic P Mat p t) = inner ℂ (((a ⊗ₜ[ℂ] u) ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] w) t := by
    induction t using TensorProduct.induction_on with
    | zero => simp (config := {congrConsts := false})
    | tmul ab z =>
      induction ab using TensorProduct.induction_on with
      | zero => simp (config := {congrConsts := false})
      | tmul av y =>
        induction av using TensorProduct.induction_on with
        | zero => simp (config := {congrConsts := false})
        | tmul b x => simpa (config := {congrConsts := false}) only [sectorAlgebraic_pure, TensorProduct.inner_tmul] using
            sector_pure_inner P Mat p a b u v w x y z
        | add av bv ha hb => simpa (config := {congrConsts := false}) only [TensorProduct.add_tmul, map_add, inner_add_right] using congrArg₂ (· + ·) ha hb
      | add ab bb ha hb => simpa (config := {congrConsts := false}) only [TensorProduct.add_tmul, map_add, inner_add_right] using congrArg₂ (· + ·) ha hb
    | add t t' ht ht' => simpa (config := {congrConsts := false}) only [map_add, inner_add_right] using congrArg₂ (· + ·) ht ht'
  induction s using TensorProduct.induction_on with
  | zero => simp (config := {congrConsts := false})
  | tmul ab w =>
    induction ab using TensorProduct.induction_on with
    | zero => simp (config := {congrConsts := false})
    | tmul av v =>
      induction av using TensorProduct.induction_on with
      | zero => simp (config := {congrConsts := false})
      | tmul a u => exact hpure a u v w t
      | add av bv ha hb => simpa (config := {congrConsts := false}) only [TensorProduct.add_tmul, map_add, inner_add_left] using congrArg₂ (· + ·) ha hb
    | add ab bb ha hb => simpa (config := {congrConsts := false}) only [TensorProduct.add_tmul, map_add, inner_add_left] using congrArg₂ (· + ·) ha hb
  | add s s' hs hs' => simpa (config := {congrConsts := false}) only [map_add, inner_add_left] using congrArg₂ (· + ·) hs hs'

def sectorAlgebraicIsometry (p : Pattern) : C2CompletedHilbertTensor.Algebraic
    (EuclideanSpace ℂ (Material Mat)) (H P) (H P) (H P) →ₗᵢ[ℂ] RegionalEnvironmentAmbient P Mat :=
  (sectorAlgebraic P Mat p).isometryOfInner (sectorAlgebraic_inner P Mat p)

def sectorRoutingCLM (p : Pattern) : K P Mat →L[ℂ] RegionalEnvironmentAmbient P Mat :=
  (sectorAlgebraicIsometry P Mat p).toContinuousLinearMap.extend UniformSpace.Completion.toComplL

theorem sectorRouting_coe (p : Pattern) (s : C2CompletedHilbertTensor.Algebraic
    (EuclideanSpace ℂ (Material Mat)) (H P) (H P) (H P)) :
    sectorRoutingCLM P Mat p (s : K P Mat) = sectorAlgebraic P Mat p s := by
  exact ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _) s

attribute [local irreducible] sectorRoutingCLM

theorem sectorRouting_norm (p : Pattern) (x : K P Mat) : ‖sectorRoutingCLM P Mat p x‖ = ‖x‖ := by
  unfold sectorRoutingCLM
  exact completion_isometry_norm (sectorAlgebraicIsometry P Mat p) x

def sectorRouting (p : Pattern) : K P Mat →ₗᵢ[ℂ] RegionalEnvironmentAmbient P Mat where
  __ := (sectorRoutingCLM P Mat p).toLinearMap
  norm_map' := sectorRouting_norm P Mat p

theorem sectorRouting_pure (p : Pattern) (a : EuclideanSpace ℂ (Material Mat)) (u v w : H P) :
    sectorRouting P Mat p (C2CompletedHilbertTensor.pure a u v w) =
      ∑ m : Material Mat, a m • routingTerm P Mat p m u v w := by
  change sectorRoutingCLM P Mat p
    ((((a ⊗ₜ[ℂ] u) ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] w : C2CompletedHilbertTensor.Algebraic _ _ _ _) : K P Mat) = _
  exact (sectorRouting_coe P Mat p (((a ⊗ₜ[ℂ] u) ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] w)).trans
    (sectorAlgebraic_pure P Mat p a u v w)

def patternWord (B : C2KerrNativeMeasurementLimit.Region P) (p : Pattern) : List (Letter P) :=
  [(0, B, p.1), (1, B, p.2.1), (2, B, p.2.2)]

/-- Actual routing on every completed native state: finite coherent sum of
the eight ordered-material sector isometries after the ACTUAL pattern words. -/
def nativeMaterialRouting (B : C2KerrNativeMeasurementLimit.Region P) :
    K P Mat →L[ℂ] RegionalEnvironmentAmbient P Mat :=
  ∑ p : Pattern, (sectorRouting P Mat p).toContinuousLinearMap.comp
    (limitWord P Mat (patternWord P B p))

def stageMaterialRouting (n : ℕ) (B : C2KerrNativeMeasurementLimit.Region P) :
    K P Mat →L[ℂ] RegionalEnvironmentAmbient P Mat :=
  ∑ p : Pattern, (sectorRouting P Mat p).toContinuousLinearMap.comp
    (stageWord P Mat n (patternWord P B p))

theorem materialRouting_strong_tendsto (B : C2KerrNativeMeasurementLimit.Region P) (x : K P Mat) :
    Tendsto (fun n => stageMaterialRouting P Mat n B x) atTop
      (𝓝 (nativeMaterialRouting P Mat B x)) := by
  simp (config := {congrConsts := false}) only [stageMaterialRouting, nativeMaterialRouting, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply]
  exact tendsto_finset_sum _ (fun p _ =>
    (sectorRouting P Mat p).continuous.tendsto _ |>.comp
      (coarse_word_tendsto P Mat (patternWord P B p) x))

theorem stageMaterialRouting_bound (n : ℕ) (B : C2KerrNativeMeasurementLimit.Region P) (x : K P Mat) :
    ‖stageMaterialRouting P Mat n B x‖ ≤ 8 * ‖x‖ := by
  change ‖∑ p : Pattern, sectorRouting P Mat p (stageWord P Mat n (patternWord P B p) x)‖ ≤ _
  calc
    _ ≤ ∑ p : Pattern, ‖sectorRouting P Mat p (stageWord P Mat n (patternWord P B p) x)‖ := norm_sum_le _ _
    _ ≤ ∑ _p : Pattern, ‖x‖ := Finset.sum_le_sum (fun p _ => by
      rw [(sectorRouting P Mat p).norm_map]
      exact C2KerrNativeMixedMeasurement.stageWord_contractive P Mat n _ _)
    _ = _ := by norm_num [Fintype.card_prod]

def regionLabels (n : ℕ) (B : Set (Attached P)) : Finset (Sample P n) :=
  Finset.univ.filter (fun i => site P n i ∈ B)

def sourcePattern (n : ℕ) (B : Set (Attached P)) (r : Source P Mat n) : Pattern :=
  (decide (sourceSelected P Mat n 0 B r), decide (sourceSelected P Mat n 1 B r),
    decide (sourceSelected P Mat n 2 B r))

def historyPattern (n : ℕ) (R : Finset (Sample P n)) (r : Source P Mat n) : Pattern :=
  (decide (r.2.1 ∈ R), decide (r.2.2.1 ∈ R), decide (r.2.2.2 ∈ R))

theorem source_pattern_matrix (n : ℕ) (B : C2KerrNativeMeasurementLimit.Region P) (p : Pattern) :
    sourceWordMatrix P Mat n (patternWord P B p) =
      Matrix.diagonal (fun r => if p = sourcePattern P Mat n B.val r then (1 : ℂ) else 0) := by
  have hletter (l : Letter P) : sourceLetterMatrix P Mat n l =
      Matrix.diagonal (fun r : Source P Mat n =>
        if (sourceSelected P Mat n l.1 l.2.1.val r ↔ l.2.2 = true) then (1 : ℂ) else 0) := rfl
  simp (config := {congrConsts := false}) only [sourceWordMatrix, patternWord, List.foldl_cons, List.foldl_nil,
    hletter, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
  congr 1
  funext r
  rcases p with ⟨b, c, d⟩
  cases b <;> cases c <;> cases d <;>
    by_cases h0 : sourceSelected P Mat n 0 B.val r <;>
    by_cases h1 : sourceSelected P Mat n 1 B.val r <;>
    by_cases h2 : sourceSelected P Mat n 2 B.val r <;>
    simp (config := {congrConsts := false}) [sourcePattern, h0, h1, h2]

theorem source_pattern_single (n : ℕ) (B : C2KerrNativeMeasurementLimit.Region P)
    (p : Pattern) (r : Source P Mat n) :
    sourceWord P Mat n (patternWord P B p) (EuclideanSpace.single r 1) =
      if p = sourcePattern P Mat n B.val r then EuclideanSpace.single r 1 else 0 := by
  rw [← sourceWordMatrix_operator, source_pattern_matrix]
  ext s
  by_cases hs : s = r
  · subst s
    simp (config := {congrConsts := false}) [FiniteOperator.matrixOperator, Matrix.toEuclideanLin_apply, Matrix.mulVec_diagonal,
      EuclideanSpace.single_apply, apply_ite]
  · simp (config := {congrConsts := false}) [FiniteOperator.matrixOperator, Matrix.toEuclideanLin_apply, Matrix.mulVec_diagonal,
      EuclideanSpace.single_apply, hs, apply_ite]

private theorem fieldIsometry_single (n : ℕ) (r : Source P Mat n) :
    fieldIsometry P Mat n (EuclideanSpace.single r 1) = fieldColumn P Mat n r := by
  change (∑ s : Source P Mat n, (EuclideanSpace.single r (1 : ℂ)) s • fieldColumn P Mat n s) = _
  simp (config := {congrConsts := false}) [EuclideanSpace.single_apply]

theorem stage_pattern_column (n : ℕ) (B : C2KerrNativeMeasurementLimit.Region P)
    (p : Pattern) (r : Source P Mat n) :
    stageWord P Mat n (patternWord P B p) (fieldColumn P Mat n r) =
      if p = sourcePattern P Mat n B.val r then fieldColumn P Mat n r else 0 := by
  have h := congrArg (fun T => T (EuclideanSpace.single r 1))
    (original_word_intertwines P Mat n (patternWord P B p))
  simpa (config := {congrConsts := false}) only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    fieldIsometry_single, source_pattern_single, apply_ite, map_zero] using h

theorem stage_routing_column (n : ℕ) (B : C2KerrNativeMeasurementLimit.Region P)
    (r : Source P Mat n) :
    stageMaterialRouting P Mat n B (fieldColumn P Mat n r) =
      sectorRouting P Mat (sourcePattern P Mat n B.val r) (fieldColumn P Mat n r) := by
  simp (config := {congrConsts := false}) only [stageMaterialRouting, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
    stage_pattern_column, apply_ite, map_zero]
  simp (config := {congrConsts := false})

theorem source_pattern_literal (n : ℕ) (B : Set (Attached P)) (r : Source P Mat n)
    (hr : ¬ zeroPosition P Mat n r) :
    sourcePattern P Mat n B r = historyPattern P Mat n (regionLabels P n B) r := by
  have h0 : 0 < (weight P n r.2.1).toReal :=
    ENNReal.toReal_pos (fun h => hr (Or.inl h)) (weight_lt_top P n _).ne
  have h1 : 0 < (weight P n r.2.2.1).toReal :=
    ENNReal.toReal_pos (fun h => hr (Or.inr (Or.inl h))) (weight_lt_top P n _).ne
  have h2 : 0 < (weight P n r.2.2.2).toReal :=
    ENNReal.toReal_pos (fun h => hr (Or.inr (Or.inr h))) (weight_lt_top P n _).ne
  simp (config := {congrConsts := false}) [sourcePattern, historyPattern, regionLabels, sourceSelected, positionAt, h0, h1, h2]

def finiteHistoryColumn (n : ℕ) (R : Finset (Sample P n)) (r : Source P Mat n) :
    RegionalEnvironmentAmbient P Mat :=
  C2CompletedHilbertTensor.pure (1 : ℂ)
    (regionalHistoryColumn P Mat n ⟨Subtype.val, Subtype.val_injective⟩ (sourceHistorySplit R r).1)
    (regionalHistoryColumn P Mat n ⟨Subtype.val, Subtype.val_injective⟩ (sourceHistorySplit R r).2) (1 : ℂ)

theorem finiteHistoryColumn_orthonormal (n : ℕ) (R : Finset (Sample P n)) :
    Orthonormal ℂ (finiteHistoryColumn P Mat n R) := by
  rw [orthonormal_iff_ite]
  intro r s
  have hk := orthonormal_iff_ite.mp
    (regionalHistoryColumn_orthonormal P Mat n
      (⟨Subtype.val, Subtype.val_injective⟩ : {i : Sample P n // i ∈ R} ↪ Sample P n))
  have he := orthonormal_iff_ite.mp
    (regionalHistoryColumn_orthonormal P Mat n
      (⟨Subtype.val, Subtype.val_injective⟩ : {i : Sample P n // i ∉ R} ↪ Sample P n))
  simp (config := {congrConsts := false}) only [finiteHistoryColumn, C2CompletedHilbertTensor.pure_inner, hk, he,
    RCLike.inner_apply, map_one, mul_one, one_mul]
  have hinj : Function.Injective (sourceHistorySplit (M := Mat) R) :=
    sourceHistorySplit_injective (M := Mat) R
  have hiff : (sourceHistorySplit R r).1 = (sourceHistorySplit R s).1 ∧
      (sourceHistorySplit R r).2 = (sourceHistorySplit R s).2 ↔ r = s := by
    constructor
    · intro h
      exact hinj (Prod.ext h.1 h.2)
    · intro h
      cases h
      exact ⟨rfl,rfl⟩
  by_cases h1 : (sourceHistorySplit R r).1 = (sourceHistorySplit R s).1
  · by_cases h2 : (sourceHistorySplit R r).2 = (sourceHistorySplit R s).2
    · have hrs : r = s := hiff.mp ⟨h1,h2⟩
      simp (config := {congrConsts := false}) only [if_pos h1,if_pos h2,if_pos hrs,one_mul]
    · have hrs : r ≠ s := fun h => h2 (hiff.mpr h).2
      simp (config := {congrConsts := false}) only [if_pos h1,if_neg h2,if_neg hrs,mul_zero]
  · have hrs : r ≠ s := fun h => h1 (hiff.mpr h).1
    simp (config := {congrConsts := false}) only [if_neg h1,if_neg hrs,zero_mul]

def finiteHistoryIsometry (n : ℕ) (R : Finset (Sample P n)) :
    EuclideanSpace ℂ (Source P Mat n) →ₗᵢ[ℂ] RegionalEnvironmentAmbient P Mat :=
  C2CommonHilbert.synthesisIsometry (finiteHistoryColumn P Mat n R)
    (finiteHistoryColumn_orthonormal P Mat n R)

/-- Exact routing of BOTH ordered materials in EVERY occupancy sector. -/
theorem routingTerm_history_column (n : ℕ) (R : Finset (Sample P n)) (r : Source P Mat n) :
    routingTerm P Mat (historyPattern P Mat n R r) r.1
      (basis P n r.2.1) (basis P n r.2.2.1) (basis P n r.2.2.2) = finiteHistoryColumn P Mat n R r := by
  by_cases h0 : r.2.1 ∈ R <;> by_cases h1 : r.2.2.1 ∈ R <;> by_cases h2 : r.2.2.2 ∈ R <;>
    simp (config := {congrConsts := false}) [routingTerm, regionalTerm, environmentTerm, regionMaterial, environmentMaterial,
      regionMarker, environmentMarker, historyPattern, finiteHistoryColumn, sourceHistorySplit,
      sourceHistory, restrictToken, restrictMarker, regionalHistoryColumn, materialHistoryColumn,
      markerHistoryColumn, h0, h1, h2]

theorem stage_routing_good_column (n : ℕ) (B : C2KerrNativeMeasurementLimit.Region P)
    (r : Source P Mat n) (hr : ¬ zeroPosition P Mat n r) :
    stageMaterialRouting P Mat n B (fieldColumn P Mat n r) =
      finiteHistoryColumn P Mat n (regionLabels P n B.val) r := by
  let p := historyPattern P Mat n (regionLabels P n B.val) r
  have hs : sectorRouting P Mat (sourcePattern P Mat n B.val r) (fieldColumn P Mat n r) =
      sectorRouting P Mat p (fieldColumn P Mat n r) :=
    congrArg (fun q : Pattern => sectorRouting P Mat q (fieldColumn P Mat n r))
      (source_pattern_literal P Mat n B.val r hr)
  have hc := congrArg (sectorRouting P Mat p) (fieldColumn_actual P Mat n r)
  have hp := sectorRouting_pure P Mat p (EuclideanSpace.single r.1 1)
    (basis P n r.2.1) (basis P n r.2.2.1) (basis P n r.2.2.2)
  have hsum : (∑ m : Material Mat, (EuclideanSpace.single r.1 (1 : ℂ)) m •
      routingTerm P Mat p m (basis P n r.2.1) (basis P n r.2.2.1) (basis P n r.2.2.2)) =
      routingTerm P Mat p r.1 (basis P n r.2.1) (basis P n r.2.2.1) (basis P n r.2.2.2) := by
    simp (config := {congrConsts := false}) only [EuclideanSpace.single_apply, ite_smul,
      one_smul, zero_smul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact (stage_routing_column P Mat n B r).trans
    (hs.trans (hc.trans (hp.trans (hsum.trans (routingTerm_history_column P Mat n _ r)))))

/-- Zero labels remain literal coordinates. The finite intertwiner holds
on the earned support, using their proved ZERO amplitudes, not deletion. -/
theorem stage_routing_source_intertwiner (n : ℕ) (B : C2KerrNativeMeasurementLimit.Region P)
    (c : EuclideanSpace ℂ (Source P Mat n))
    (hz : ∀ r, zeroPosition P Mat n r → c r = 0) :
    stageMaterialRouting P Mat n B (fieldIsometry P Mat n c) =
      finiteHistoryIsometry P Mat n (regionLabels P n B.val) c := by
  change stageMaterialRouting P Mat n B (∑ r : Source P Mat n, c r • fieldColumn P Mat n r) =
    ∑ r : Source P Mat n, c r • finiteHistoryColumn P Mat n (regionLabels P n B.val) r
  rw [map_sum]
  simp (config := {congrConsts := false}) only [map_smul]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : zeroPosition P Mat n r
  · simp (config := {congrConsts := false}) only [hz r hr, zero_smul]
  · exact congrArg (fun y : RegionalEnvironmentAmbient P Mat => c r • y)
      (stage_routing_good_column P Mat n B r hr)

theorem actual_post_word_routing_intertwiner (v : ℕ → K P Mat)
    (hbulk : ∀ i, fieldBulk P Mat (v i) = v i) (w : List (Letter P))
    (n i : ℕ) (B : C2KerrNativeMeasurementLimit.Region P) :
    stageMaterialRouting P Mat n B (postInput P Mat v w n i) =
      finiteHistoryIsometry P Mat n (regionLabels P n B.val)
        (sourceAmplitude P Mat (postInput P Mat v w n) n i) := by
  have hcode : fieldIsometry P Mat n (sourceAmplitude P Mat (postInput P Mat v w n) n i) =
      postInput P Mat v w n i := by
    exact (congrArg (fun T : K P Mat →L[ℂ] K P Mat => T (postInput P Mat v w n i))
      (fieldStage_is_J_adjoint P Mat n)).symm.trans (postInput_code_fixed P Mat v w n i)
  exact (congrArg (stageMaterialRouting P Mat n B) hcode).symm.trans
    (stage_routing_source_intertwiner P Mat n B _
      (fun r hr => post_sourceAmplitude_zero_label P Mat v hbulk w n i r hr))

theorem material_routing_sampled_tendsto (B : C2KerrNativeMeasurementLimit.Region P)
    (x : K P Mat) (hx : fieldBulk P Mat x = x) :
    Tendsto (fun n => stageMaterialRouting P Mat n B (fieldStage P Mat n x)) atTop
      (𝓝 (nativeMaterialRouting P Mat B x)) := by
  have hs : Tendsto (fun n => fieldStage P Mat n x) atTop (𝓝 x) :=
    (congrArg (fun y : K P Mat => Tendsto (fun n => fieldStage P Mat n x) atTop (𝓝 y)) hx).mp
      (fieldStage_tendsto P Mat x)
  exact varying_bounded_maps_tendsto (stageMaterialRouting P Mat · B) 8
    (fun n => fieldStage P Mat n x) x (nativeMaterialRouting P Mat B x) hs
    (materialRouting_strong_tendsto P Mat B x) (fun n z => stageMaterialRouting_bound P Mat n B z)

theorem sampled_material_routing_norm (B : C2KerrNativeMeasurementLimit.Region P)
    (x : K P Mat) (hx : fieldBulk P Mat x = x) (n : ℕ) :
    ‖stageMaterialRouting P Mat n B (fieldStage P Mat n x)‖ = ‖fieldStage P Mat n x‖ := by
  let c := sourceAmplitude P Mat (fun _ => x) n 0
  have hz (r : Source P Mat n) (hr : zeroPosition P Mat n r) : c r = 0 :=
    sourceAmplitude_zero_label P Mat (fun _ => x) (fun _ => hx) n 0 r hr
  have hc : fieldIsometry P Mat n c = fieldStage P Mat n x :=
    (congrArg (fun T : K P Mat →L[ℂ] K P Mat => T x) (fieldStage_is_J_adjoint P Mat n)).symm
  calc
    _ = ‖finiteHistoryIsometry P Mat n (regionLabels P n B.val) c‖ :=
      congrArg norm ((congrArg (stageMaterialRouting P Mat n B) hc).symm.trans
        (stage_routing_source_intertwiner P Mat n B c hz))
    _ = ‖c‖ := (finiteHistoryIsometry P Mat n _).norm_map c
    _ = ‖fieldStage P Mat n x‖ :=
      ((fieldIsometry P Mat n).norm_map c).symm.trans (congrArg norm hc)

/-- The completed routing is a genuine isometry on the ACTUAL native bulk
carrier; its norm is earned from finite exact history isometries and strong
approximation, without assuming a regrouping norm law. -/
theorem native_material_routing_bulk_norm (B : C2KerrNativeMeasurementLimit.Region P)
    (x : K P Mat) (hx : fieldBulk P Mat x = x) : ‖nativeMaterialRouting P Mat B x‖ = ‖x‖ := by
  have hs := (material_routing_sampled_tendsto P Mat B x hx).norm
  have hxlim : Tendsto (fun n => fieldStage P Mat n x) atTop (𝓝 x) :=
    (congrArg (fun y : K P Mat => Tendsto (fun n => fieldStage P Mat n x) atTop (𝓝 y)) hx).mp
      (fieldStage_tendsto P Mat x)
  have ht : Tendsto (fun n => ‖stageMaterialRouting P Mat n B (fieldStage P Mat n x)‖)
      atTop (𝓝 ‖x‖) :=
    hxlim.norm.congr (fun n => (sampled_material_routing_norm P Mat B x hx n).symm)
  exact tendsto_nhds_unique hs ht

def nativeBulkMaterialRouting (B : C2KerrNativeMeasurementLimit.Region P) :
    BulkField P Mat →ₗᵢ[ℂ] RegionalEnvironmentAmbient P Mat where
  __ := (nativeMaterialRouting P Mat B).toLinearMap.comp (bulkFieldEmbedding P Mat).toLinearMap
  norm_map' := by
    intro x
    exact (native_material_routing_bulk_norm P Mat B _
      (fieldBulk_bulkFieldEmbedding P Mat x)).trans ((bulkFieldEmbedding P Mat).norm_map x)

/-! Genuine reduction by an actual Hilbert sum, not continuity of partial
trace in operator norm. No countable-basis or trace-class axiom is assumed. -/
section HilbertReduction
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

abbrev PairSpace := C2CompletedHilbertTensor.Completed (A := ℂ) (B := E) (C := F) (D := ℂ)

def pairVector (x : E) (y : F) : PairSpace (E := E) (F := F) :=
  C2CompletedHilbertTensor.pure (1 : ℂ) x y (1 : ℂ)

private theorem pairVector_synthesis {J : Type*} [Fintype J]
    (c : J → ℂ) (u : J → E) (y : F) :
    pairVector (∑ j, c j • u j) y = ∑ j, c j • pairVector (u j) y := by
  simp (config := {congrConsts := false}) only [pairVector,C2CompletedHilbertTensor.pure,
    TensorProduct.tmul_sum,TensorProduct.sum_tmul,← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul,map_sum,map_smul,RingHom.id_apply]

def pairRightCLM (x : E) : F →L[ℂ] PairSpace (E := E) (F := F) :=
  ({ toFun := pairVector x
     map_add' := by intro y z; simp (config := {congrConsts := false}) [pairVector, C2CompletedHilbertTensor.pure,
       TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, UniformSpace.Completion.coe_add]
     map_smul' := by intro c y; simp (config := {congrConsts := false}) [pairVector, C2CompletedHilbertTensor.pure,
       ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, RingHom.id_apply] } :
    F →ₗ[ℂ] PairSpace (E := E) (F := F)).mkContinuous ‖x‖ (by
      intro y
      simp (config := {congrConsts := false}) [pairVector, C2CompletedHilbertTensor.pure_norm])

variable {I : Type*} (b : HilbertBasis I ℂ F)

def environmentFiber (i : I) : E →ₗᵢ[ℂ] PairSpace (E := E) (F := F) :=
  ({ toFun := fun x => pairVector x (b i)
     map_add' := by intro x y; simp (config := {congrConsts := false}) [pairVector, C2CompletedHilbertTensor.pure,
       TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, UniformSpace.Completion.coe_add]
     map_smul' := by intro c x; simp (config := {congrConsts := false}) [pairVector, C2CompletedHilbertTensor.pure,
       ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, RingHom.id_apply] } :
    E →ₗ[ℂ] PairSpace (E := E) (F := F)).isometryOfInner (by
      intro x y
      simp (config := {congrConsts := false}) [pairVector, C2CompletedHilbertTensor.pure_inner,
        inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one])

theorem environmentFiber_orthogonal :
    OrthogonalFamily ℂ (fun _ : I => E) (environmentFiber (E := E) b) := by
  intro i j hij x y
  simp (config := {congrConsts := false}) [environmentFiber, pairVector, C2CompletedHilbertTensor.pure_inner,
    orthonormal_iff_ite.mp b.orthonormal i j, hij]

theorem environmentFiber_total :
    IsHilbertSum ℂ (fun _ : I => E) (environmentFiber (E := E) b) := by
  apply IsHilbertSum.mk (environmentFiber_orthogonal b)
  let M : Submodule ℂ (PairSpace (E := E) (F := F)) :=
    ⨆ i : I, LinearMap.range (environmentFiber (E := E) b i).toLinearMap
  have hp (x : E) (y : F) : pairVector x y ∈ M.topologicalClosure := by
    change pairVector x y ∈ closure (M : Set (PairSpace (E := E) (F := F)))
    have hs := (pairRightCLM x).hasSum (b.hasSum_repr y)
    simp (config := {congrConsts := false}) only [map_smul] at hs
    apply mem_closure_of_tendsto hs
    apply Eventually.of_forall
    intro s
    apply M.sum_mem
    intro i _
    apply M.smul_mem
    exact Submodule.mem_iSup_of_mem i (LinearMap.mem_range_self _ x)
  intro x _
  change x ∈ M.topologicalClosure
  refine UniformSpace.Completion.induction_on x (Submodule.isClosed_topologicalClosure M) ?_
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simpa (config := {congrConsts := false}) only [TensorProduct.zero_tmul, UniformSpace.Completion.coe_zero] using M.topologicalClosure.zero_mem
  | tmul ab d =>
    induction ab using TensorProduct.induction_on with
    | zero => simpa (config := {congrConsts := false}) only [TensorProduct.zero_tmul, UniformSpace.Completion.coe_zero] using M.topologicalClosure.zero_mem
    | tmul ar y =>
      induction ar using TensorProduct.induction_on with
      | zero => simpa (config := {congrConsts := false}) only [TensorProduct.zero_tmul, UniformSpace.Completion.coe_zero] using M.topologicalClosure.zero_mem
      | tmul a r =>
        change C2CompletedHilbertTensor.pure a r y d ∈ M.topologicalClosure
        have he : C2CompletedHilbertTensor.pure a r y d = (a * d) • pairVector r y := by
          conv_lhs => rw [show a = a • (1 : ℂ) by simp, show d = d • (1 : ℂ) by simp]
          simp (config := {congrConsts := false}) only [pairVector, C2CompletedHilbertTensor.pure,
            ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
            map_smul, RingHom.id_apply, smul_smul, mul_comm]
        rw [he]
        exact M.topologicalClosure.smul_mem _ (hp r y)
      | add ar br ha hb =>
        simpa (config := {congrConsts := false}) only [TensorProduct.add_tmul, UniformSpace.Completion.coe_add] using
          M.topologicalClosure.add_mem ha hb
    | add ab bb ha hb =>
      simpa (config := {congrConsts := false}) only [TensorProduct.add_tmul, UniformSpace.Completion.coe_add] using
        M.topologicalClosure.add_mem ha hb
  | add t t' ht ht' =>
    simpa (config := {congrConsts := false}) only [UniformSpace.Completion.coe_add] using M.topologicalClosure.add_mem ht ht'

def sliceEquiv : PairSpace (E := E) (F := F) ≃ₗᵢ[ℂ] lp (fun _ : I => E) 2 :=
  (environmentFiber_total (E := E) b).linearIsometryEquiv

theorem slice_pair (i : I) (x : E) (y : F) :
    sliceEquiv (E := E) b (pairVector x y) i = inner ℂ (b i) y • x := by
  apply ext_inner_left ℂ
  intro z
  have hi : sliceEquiv (E := E) b (environmentFiber b i z) = lp.single 2 i z := by
    apply (sliceEquiv b).symm.injective
    simp (config := {congrConsts := false}) [sliceEquiv, IsHilbertSum.linearIsometryEquiv_symm_apply_single]
  have h := (sliceEquiv (E := E) b).inner_map_map (environmentFiber b i z) (pairVector x y)
  rw [hi, lp.inner_single_left] at h
  change inner ℂ z (sliceEquiv (E := E) b (pairVector x y) i) =
    inner ℂ (pairVector z (b i)) (pairVector x y) at h
  simpa (config := {congrConsts := false}) only [environmentFiber, pairVector, C2CompletedHilbertTensor.pure_inner,
    RCLike.inner_apply, map_one, mul_one, one_mul, inner_smul_right, mul_comm] using h

def sliceDensity (f : lp (fun _ : I => E) 2) : E →L[ℂ] E :=
  ∑' i, InnerProductSpace.rankOne ℂ (f i) (f i)

theorem slice_energy (f : lp (fun _ : I => E) 2) :
    HasSum (fun i => ‖f i‖ ^ 2) (‖f‖ ^ 2) := by
  simpa (config := {congrConsts := false}) only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) f

theorem sliceDensity_summable (f : lp (fun _ : I => E) 2) :
    Summable (fun i => InnerProductSpace.rankOne ℂ (f i) (f i)) := by
  apply (slice_energy f).summable.of_norm_bounded
  intro i
  simp (config := {congrConsts := false}) [InnerProductSpace.norm_rankOne, pow_two]

theorem sliceDensity_norm (f : lp (fun _ : I => E) 2) : ‖sliceDensity f‖ ≤ ‖f‖ ^ 2 :=
  tsum_of_norm_bounded (slice_energy f) (fun i => by simp (config := {congrConsts := false}) [InnerProductSpace.norm_rankOne, pow_two])

private theorem rankOne_difference_bound (x y : E) :
    ‖InnerProductSpace.rankOne ℂ x x - InnerProductSpace.rankOne ℂ y y‖ ≤
      (‖x‖ + ‖y‖) * ‖x - y‖ := by
  have h : InnerProductSpace.rankOne ℂ x x - InnerProductSpace.rankOne ℂ y y =
      InnerProductSpace.rankOne ℂ (x - y) x + InnerProductSpace.rankOne ℂ y (x - y) := by
    simp (config := {congrConsts := false}) only [map_sub, ContinuousLinearMap.sub_apply]
    abel
  rw [h]
  calc
    _ ≤ ‖InnerProductSpace.rankOne ℂ (x - y) x‖ +
        ‖InnerProductSpace.rankOne ℂ y (x - y)‖ := norm_add_le _ _
    _ = _ := by simp (config := {congrConsts := false}) only [InnerProductSpace.norm_rankOne]; ring

/-- Dimension-free reduction continuity from the ACTUAL purification vector
norm, proved using Hilbert-sum slices and Hölder; not operator-norm continuity
of an unbounded infinite partial-trace map. -/
theorem sliceDensity_difference (f g : lp (fun _ : I => E) 2) :
    ‖sliceDensity f - sliceDensity g‖ ≤ (‖f‖ + ‖g‖) * ‖f - g‖ := by
  have hp : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hf := lp.tsum_mul_le_mul_norm (p := (2 : ℝ≥0∞)) (q := (2 : ℝ≥0∞)) hp f (f - g)
  have hg := lp.tsum_mul_le_mul_norm (p := (2 : ℝ≥0∞)) (q := (2 : ℝ≥0∞)) hp g (f - g)
  have hb : Summable (fun i => (‖f i‖ + ‖g i‖) * ‖f i - g i‖) := by
    simpa (config := {congrConsts := false}) only [add_mul, lp.coeFn_sub, Pi.sub_apply] using hf.1.add hg.1
  rw [sliceDensity, sliceDensity, ← (sliceDensity_summable f).tsum_sub (sliceDensity_summable g)]
  calc
    _ ≤ ∑' i, (‖f i‖ + ‖g i‖) * ‖f i - g i‖ :=
      tsum_of_norm_bounded hb.hasSum (fun i => rankOne_difference_bound _ _)
    _ ≤ ‖f‖ * ‖f - g‖ + ‖g‖ * ‖f - g‖ := by
      have he : (∑' i, (‖f i‖ + ‖g i‖) * ‖f i - g i‖) =
          (∑' i, ‖f i‖ * ‖(f - g) i‖) + (∑' i, ‖g i‖ * ‖(f - g) i‖) := by
        simpa (config := {congrConsts := false}) only [add_mul, lp.coeFn_sub, Pi.sub_apply] using
          hf.1.tsum_add hg.1
      rw [he]
      exact add_le_add hf.2 hg.2
    _ = _ := by ring

def reducedPure (z : PairSpace (E := E) (F := F)) : E →L[ℂ] E := sliceDensity (sliceEquiv b z)

theorem reducedPure_norm (z : PairSpace (E := E) (F := F)) : ‖reducedPure b z‖ ≤ ‖z‖ ^ 2 := by
  simpa (config := {congrConsts := false}) only [reducedPure, (sliceEquiv b).norm_map] using sliceDensity_norm (sliceEquiv b z)

theorem reducedPure_difference (z w : PairSpace (E := E) (F := F)) :
    ‖reducedPure b z - reducedPure b w‖ ≤ (‖z‖ + ‖w‖) * ‖z - w‖ := by
  simpa (config := {congrConsts := false}) only [reducedPure, ← map_sub, (sliceEquiv b).norm_map] using
    sliceDensity_difference (sliceEquiv b z) (sliceEquiv b w)

private theorem rankOne_finite_expansion {J : Type*} [Fintype J]
    (a : J → ℂ) (u : J → E) :
    InnerProductSpace.rankOne ℂ (∑ j, a j • u j) (∑ j, a j • u j) =
      ∑ j, ∑ k, (a j * star (a k)) • InnerProductSpace.rankOne ℂ (u j) (u k) := by
  ext x
  simp (config := {congrConsts := false}) only [InnerProductSpace.rankOne_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, sum_inner, inner_smul_left, Finset.sum_smul,
    Finset.smul_sum, smul_smul, Finset.sum_mul, starRingEnd_apply]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  ring

/-- Exact partial trace in ANY finite orthonormal environmental frame,
inside the completed carrier. Parseval, not a postulated reduction identity. -/
theorem reducedPure_finite_frame {J : Type*} [Fintype J] [DecidableEq J]
    (u : J → E) (e : J → F) (he : Orthonormal ℂ e) :
    reducedPure b (∑ j, pairVector (u j) (e j)) =
      ∑ j, InnerProductSpace.rankOne ℂ (u j) (u j) := by
  have hs : HasSum (fun i : I => ∑ j : J, ∑ k : J,
      (inner ℂ (e k) (b i) * inner ℂ (b i) (e j)) • InnerProductSpace.rankOne ℂ (u j) (u k))
      (∑ j : J, ∑ k : J, inner ℂ (e k) (e j) • InnerProductSpace.rankOne ℂ (u j) (u k)) := by
    apply hasSum_sum
    intro j _
    apply hasSum_sum
    intro k _
    exact (b.hasSum_inner_mul_inner (e k) (e j)).smul_const _
  have hslice (i : I) :
      sliceEquiv b (∑ j, pairVector (u j) (e j)) i =
        ∑ j, inner ℂ (b i) (e j) • u j := by
    rw [map_sum]
    simp (config := {congrConsts := false}) only [lp.coeFn_sum, Finset.sum_apply, slice_pair]
  have hx (i : I) :
      InnerProductSpace.rankOne ℂ
        (sliceEquiv b (∑ j, pairVector (u j) (e j)) i)
        (sliceEquiv b (∑ j, pairVector (u j) (e j)) i) =
      ∑ j : J, ∑ k : J,
        (inner ℂ (e k) (b i) * inner ℂ (b i) (e j)) • InnerProductSpace.rankOne ℂ (u j) (u k) := by
    rw [hslice i, rankOne_finite_expansion]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    have hc : star (inner ℂ (b i) (e k)) = inner ℂ (e k) (b i) := by
      simpa (config := {congrConsts := false}) only [starRingEnd_apply] using
        (inner_conj_symm (𝕜 := ℂ) (e k) (b i))
    rw [hc]
    congr 1
    ring
  unfold reducedPure sliceDensity
  simp_rw (config := {congrConsts := false}) [hx]
  rw [hs.tsum_eq]
  simp (config := {congrConsts := false}) [orthonormal_iff_ite.mp he, ite_smul]

def reducedEnsemble (v : ℕ → PairSpace (E := E) (F := F)) : E →L[ℂ] E := ∑' i, reducedPure b (v i)

theorem reducedEnsemble_summable (v : ℕ → PairSpace (E := E) (F := F))
    (hv : Summable (energy v)) : Summable (fun i => reducedPure b (v i)) := by
  exact hv.of_norm_bounded (fun i => reducedPure_norm b (v i))

/-- Actual reduction convergence from a common INITIAL energy budget. It
does not require domination by possibly vanishing post-amplitude energies. -/
theorem reducedEnsemble_tendsto (v : ℕ → PairSpace (E := E) (F := F))
    (u : ℕ → ℕ → PairSpace (E := E) (F := F)) (g : ℕ → ℝ)
    (hg : Summable (fun i => g i ^ 2)) (hg0 : ∀ i, 0 ≤ g i)
    (hu : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (v i)))
    (hdom : ∀ n i, ‖u n i‖ ≤ g i) :
    Tendsto (fun n => reducedEnsemble b (u n)) atTop (𝓝 (reducedEnsemble b v)) := by
  have hv (i : ℕ) : ‖v i‖ ≤ g i := le_of_tendsto (hu i).norm (Eventually.of_forall (fun n => hdom n i))
  unfold reducedEnsemble
  apply tendsto_tsum_of_dominated_convergence hg
  · intro i
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hz : Tendsto (fun n => (‖u n i‖ + ‖v i‖) * ‖u n i - v i‖) atTop (𝓝 (0 : ℝ)) := by
      simpa (config := {congrConsts := false}) only [sub_self, norm_zero, mul_zero] using
        ((hu i).norm.add (tendsto_const_nhds (x := ‖v i‖))).mul
          (((hu i).sub (tendsto_const_nhds (x := v i))).norm)
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => reducedPure_difference b _ _) hz
  · exact Eventually.of_forall (fun n i => (reducedPure_norm b _).trans (by
      nlinarith [hdom n i, norm_nonneg (u n i), hg0 i]))

theorem reducedPure_zero : reducedPure (E := E) b (0 : PairSpace (E := E) (F := F)) = 0 := by
  simp (config := {congrConsts := false}) [reducedPure, sliceDensity]

private theorem positive_tsum {J : Type*} (T : J → E →L[ℂ] E) (hs : Summable T)
    (hp : ∀ j, (T j).IsPositive) : (∑' j, T j).IsPositive := by
  apply (ContinuousLinearMap.isPositive_toLinearMap_iff _).mp
  apply (LinearMap.isPositive_iff_complex _).mpr
  intro x
  have hps (s : Finset J) : (∑ j ∈ s, T j).IsPositive :=
    ContinuousLinearMap.isPositive_sum _ (fun j _ => hp j)
  have hl : Tendsto (fun s : Finset J => inner ℂ ((∑ j ∈ s, T j) x) x) atTop
      (𝓝 (inner ℂ ((∑' j, T j) x) x)) :=
    (((ContinuousLinearMap.apply ℂ E x).continuous.tendsto _).comp hs.hasSum).inner tendsto_const_nhds
  have he (s : Finset J) := (LinearMap.isPositive_iff_complex _).mp (hps s).toLinearMap x
  refine ⟨?_, ?_⟩
  · exact tendsto_nhds_unique
      ((Complex.continuous_ofReal.tendsto _).comp ((Complex.continuous_re.tendsto _).comp hl))
      (hl.congr' (Eventually.of_forall (fun s => (he s).1.symm)))
  · exact ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hl)
      (Eventually.of_forall (fun s => (he s).2))

theorem reducedPure_positive (z : PairSpace (E := E) (F := F)) : (reducedPure b z).IsPositive :=
  positive_tsum _ (sliceDensity_summable (sliceEquiv b z))
    (fun i => InnerProductSpace.isPositive_rankOne_self _)

theorem reducedEnsemble_positive (v : ℕ → PairSpace (E := E) (F := F))
    (hv : Summable (energy v)) : (reducedEnsemble b v).IsPositive :=
  positive_tsum _ (reducedEnsemble_summable b v hv) (fun i => reducedPure_positive b _)

theorem reducedEnsemble_cutoff (v : ℕ → PairSpace (E := E) (F := F)) (N : ℕ) :
    reducedEnsemble b (cutoff v N) = ∑ i ∈ Finset.range N, reducedPure b (v i) := by
  unfold reducedEnsemble
  rw [tsum_eq_sum (s := Finset.range N) (fun i hi => by
    simp (config := {congrConsts := false}) only [Finset.mem_range] at hi
    rw [cutoff, if_neg hi, reducedPure_zero])]
  apply Finset.sum_congr rfl
  intro i hi
  rw [cutoff, if_pos (Finset.mem_range.mp hi)]

def coordinateOperator (T : E →L[ℂ] E) : lp (fun _ : I => E) 2 →L[ℂ] lp (fun _ : I => E) 2 := by
  have hm (f : lp (fun _ : I => E) 2) : Memℓp (fun i => T (f i)) 2 := by
    apply memℓp_gen
    apply ((slice_energy f).summable.mul_left (‖T‖ ^ 2)).of_norm_bounded
    intro i
    have ht := T.le_opNorm (f i)
    simp (config := {congrConsts := false}) only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _)]
    rw [← mul_pow]
    gcongr <;> exact ht
  let L : lp (fun _ : I => E) 2 →ₗ[ℂ] lp (fun _ : I => E) 2 :=
    { toFun := fun f => ⟨fun i => T (f i), hm f⟩
      map_add' := by intro f g; ext i; exact T.map_add _ _
      map_smul' := by intro c f; ext i; exact T.map_smul c _ }
  apply L.mkContinuous ‖T‖
  intro f
  apply lp.norm_le_of_tsum_le (by norm_num) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hb (i : I) : ‖T (f i)‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖f i‖ ^ 2 := by
    rw [← mul_pow]
    gcongr
    exact T.le_opNorm (f i)
  have hs : Summable (fun i => ‖T (f i)‖ ^ 2) := by
    simpa (config := {congrConsts := false}) using (hm f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  simpa (config := {congrConsts := false}) only [L, ENNReal.toReal_ofNat, Real.rpow_two, tsum_mul_left,
    (slice_energy f).tsum_eq, mul_pow] using
      hs.tsum_le_tsum hb ((slice_energy f).summable.mul_left (‖T‖ ^ 2))

theorem coordinateOperator_apply (T : E →L[ℂ] E) (f : lp (fun _ : I => E) 2) (i : I) :
    coordinateOperator (I := I) T f i = T (f i) := rfl

theorem coordinateOperator_norm (T : E →L[ℂ] E) : ‖coordinateOperator (I := I) T‖ ≤ ‖T‖ := by
  unfold coordinateOperator
  apply LinearMap.mkContinuous_norm_le
  exact norm_nonneg T

/-- Genuine bounded local observable lift, built from an ACTUAL Hilbert-sum
isometry and a coordinatewise bounded operator. No tensor-map premise. -/
def localObservableLift (T : E →L[ℂ] E) : PairSpace (E := E) (F := F) →L[ℂ] PairSpace (E := E) (F := F) :=
  (sliceEquiv (E := E) b).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((coordinateOperator T).comp (sliceEquiv b).toContinuousLinearEquiv.toContinuousLinearMap)

theorem localObservableLift_bound (T : E →L[ℂ] E) (z : PairSpace (E := E) (F := F)) :
    ‖localObservableLift b T z‖ ≤ ‖T‖ * ‖z‖ := by
  change ‖(sliceEquiv b).symm (coordinateOperator T (sliceEquiv b z))‖ ≤ _
  rw [(sliceEquiv b).symm.norm_map]
  exact (coordinateOperator T).le_opNorm _ |>.trans (by
    rw [(sliceEquiv b).norm_map]
    exact mul_le_mul_of_nonneg_right (coordinateOperator_norm T) (norm_nonneg z))

theorem localObservableLift_pair (T : E →L[ℂ] E) (x : E) (y : F) :
    localObservableLift b T (pairVector x y) = pairVector (T x) y := by
  apply (sliceEquiv b).injective
  ext i
  simp (config := {congrConsts := false}) only [localObservableLift, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.apply_symm_apply, coordinateOperator_apply, slice_pair, map_smul]

theorem localObservableLift_one : localObservableLift (E := E) b (1 : E →L[ℂ] E) = 1 := by
  apply ContinuousLinearMap.ext
  intro z
  apply (sliceEquiv b).injective
  ext i
  simp (config := {congrConsts := false}) [localObservableLift, coordinateOperator_apply]

theorem localObservableLift_finite_frame {J : Type*} [Fintype J] [DecidableEq J]
    (u : J → E) (e : J → F) (he : Orthonormal ℂ e) (T : E →L[ℂ] E) :
    inner ℂ (∑ j, pairVector (u j) (e j))
      (localObservableLift b T (∑ j, pairVector (u j) (e j))) =
      ∑ j, inner ℂ (u j) (T (u j)) := by
  have hl : localObservableLift b T (∑ j, pairVector (u j) (e j)) =
      ∑ j, pairVector (T (u j)) (e j) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact localObservableLift_pair b T (u j) (e j)
  rw [hl]
  simp (config := {congrConsts := false}) [sum_inner, inner_sum, pairVector,
    C2CompletedHilbertTensor.pure_inner, RCLike.inner_apply, orthonormal_iff_ite.mp he]

end HilbertReduction

def EnvironmentIndex : Set (RegionalAmbient P Mat) :=
  Classical.choose (exists_hilbertBasis ℂ (RegionalAmbient P Mat))

def environmentBasis : HilbertBasis (EnvironmentIndex P Mat) ℂ (RegionalAmbient P Mat) :=
  Classical.choose (Classical.choose_spec (exists_hilbertBasis ℂ (RegionalAmbient P Mat)))

def encodedHistoryAmplitude (n : ℕ) (R : Finset (Sample P n))
    (c : EuclideanSpace ℂ (Source P Mat n)) :
    EuclideanSpace ℂ (History {i : Sample P n // i ∈ R} Mat × History {i : Sample P n // i ∉ R} Mat) :=
  Matrix.toEuclideanLin (splitHistoryEncoder R) c

def regionalAmplitude (n : ℕ) (R : Finset (Sample P n))
    (c : EuclideanSpace ℂ (Source P Mat n)) (e : History {i : Sample P n // i ∉ R} Mat) :
    EuclideanSpace ℂ (History {i : Sample P n // i ∈ R} Mat) :=
  WithLp.toLp 2 (fun h => encodedHistoryAmplitude P Mat n R c (h, e))

private theorem basis_synthesis {I J Z : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    [AddCommMonoid Z] [Module ℂ Z] (f : I → J) (c : I → ℂ) (v : J → Z) :
    (∑ j : J, (basisEncoding f *ᵥ c) j • v j) = ∑ i : I, c i • v (f i) := by
  simp (config := {congrConsts := false}) only [Matrix.mulVec, dotProduct, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp (config := {congrConsts := false}) [basisEncoding, ite_smul]

theorem finite_history_frame (n : ℕ) (R : Finset (Sample P n))
    (c : EuclideanSpace ℂ (Source P Mat n)) :
    finiteHistoryIsometry P Mat n R c =
      ∑ e : History {i : Sample P n // i ∉ R} Mat,
        pairVector (regionalHistoryIsometry P Mat n R (regionalAmplitude P Mat n R c e))
          (regionalHistoryColumn P Mat n ⟨Subtype.val, Subtype.val_injective⟩ e) := by
  have hs := basis_synthesis (sourceHistorySplit R) (fun r => c r)
    (fun h : History {i : Sample P n // i ∈ R} Mat × History {i : Sample P n // i ∉ R} Mat =>
      pairVector (regionalHistoryColumn P Mat n ⟨Subtype.val, Subtype.val_injective⟩ h.1)
        (regionalHistoryColumn P Mat n ⟨Subtype.val, Subtype.val_injective⟩ h.2))
  change (∑ r : Source P Mat n, c r •
    pairVector
      (regionalHistoryColumn P Mat n ⟨Subtype.val, Subtype.val_injective⟩ (sourceHistorySplit R r).1)
      (regionalHistoryColumn P Mat n ⟨Subtype.val, Subtype.val_injective⟩ (sourceHistorySplit R r).2)) = _
  refine hs.symm.trans ?_
  calc
    _ = ∑ h : History {i : Sample P n // i ∈ R} Mat,
        ∑ e : History {i : Sample P n // i ∉ R} Mat,
        (splitHistoryEncoder R *ᵥ fun r => c r) (h,e) •
          pairVector (regionalHistoryColumn P Mat n ⟨Subtype.val, Subtype.val_injective⟩ h)
            (regionalHistoryColumn P Mat n ⟨Subtype.val, Subtype.val_injective⟩ e) :=
      Fintype.sum_prod_type _
    _ = ∑ e : History {i : Sample P n // i ∉ R} Mat,
        ∑ h : History {i : Sample P n // i ∈ R} Mat,
        (splitHistoryEncoder R *ᵥ fun r => c r) (h,e) •
          pairVector (regionalHistoryColumn P Mat n ⟨Subtype.val, Subtype.val_injective⟩ h)
            (regionalHistoryColumn P Mat n ⟨Subtype.val, Subtype.val_injective⟩ e) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      have hsyn : regionalHistoryIsometry P Mat n R (regionalAmplitude P Mat n R c e) =
          ∑ h : History {i : Sample P n // i ∈ R} Mat,
            (splitHistoryEncoder R *ᵥ fun r => c r) (h,e) •
              regionalHistoryColumn P Mat n ⟨Subtype.val, Subtype.val_injective⟩ h := rfl
      exact (pairVector_synthesis
        (fun h => (splitHistoryEncoder R *ᵥ fun r => c r) (h,e))
        (regionalHistoryColumn P Mat n ⟨Subtype.val, Subtype.val_injective⟩)
        (regionalHistoryColumn P Mat n ⟨Subtype.val, Subtype.val_injective⟩ e)).symm.trans
        (congrArg (fun z : RegionalAmbient P Mat => pairVector z
          (regionalHistoryColumn P Mat n ⟨Subtype.val, Subtype.val_injective⟩ e)) hsyn.symm)

private theorem matrixOperator_outer {I : Type} [Fintype I] [DecidableEq I]
    (c : EuclideanSpace ℂ I) :
    FiniteOperator.matrixOperator (Matrix.vecMulVec c (star c)) = InnerProductSpace.rankOne ℂ c c := by
  apply ContinuousLinearMap.ext
  intro x
  change Matrix.toEuclideanLin (Matrix.vecMulVec c (star c)) x = _
  have h := Matrix.toEuclideanLin.apply_symm_apply (InnerProductSpace.rankOne ℂ c c).toLinearMap
  rw [InnerProductSpace.symm_toEuclideanLin_rankOne] at h
  exact congrArg (fun T : EuclideanSpace ℂ I →ₗ[ℂ] EuclideanSpace ℂ I => T x) h

private theorem lift_outer {I Z : Type} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] Z) (c : EuclideanSpace ℂ I) :
    FiniteOperator.lift J (Matrix.vecMulVec c (star c)) = InnerProductSpace.rankOne ℂ (J c) (J c) := by
  simp (config := {congrConsts := false}) only [FiniteOperator.lift, matrixOperator_outer, InnerProductSpace.comp_rankOne,
    InnerProductSpace.rankOne_comp, ContinuousLinearMap.adjoint_adjoint, LinearIsometry.coe_toContinuousLinearMap]

def historyMarginalLinear (n : ℕ) (R : Finset (Sample P n)) :
    CMatrix (Source P Mat n) (Source P Mat n) →ₗ[ℂ]
      CMatrix (History {i : Sample P n // i ∈ R} Mat) (History {i : Sample P n // i ∈ R} Mat) where
  toFun X := partialTraceRight (splitHistoryEncoder R * X * (splitHistoryEncoder R).conjTranspose)
  map_add' := by
    intro X Y
    ext h k
    simp (config := {congrConsts := false}) [Matrix.mul_add, Matrix.add_mul, partialTraceRight, Finset.sum_add_distrib]
  map_smul' := by
    intro a X
    ext h k
    simp (config := {congrConsts := false}) [Matrix.mul_smul, Matrix.smul_mul, partialTraceRight, Finset.mul_sum]

private def finiteLiftLinear {I Z : Type} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] Z) : CMatrix I I →ₗ[ℂ] (Z →L[ℂ] Z) where
  toFun := FiniteOperator.lift J
  map_add' := by intro X Y; exact FiniteOperator.lift_add J X Y
  map_smul' := by
    intro a X
    ext x
    simp (config := {congrConsts := false}) only [FiniteOperator.lift,FiniteOperator.matrixOperator,
      map_smul,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,RingHom.id_apply]

private def rawRegionalLinear (n : ℕ) (R : Finset (Sample P n)) :
    CMatrix (Source P Mat n) (Source P Mat n) →ₗ[ℂ]
      (RegionalAmbient P Mat →L[ℂ] RegionalAmbient P Mat) :=
  (finiteLiftLinear (regionalHistoryIsometry P Mat n R)).comp (historyMarginalLinear P Mat n R)

def rawRegionalOperator (n : ℕ) (R : Finset (Sample P n))
    (X : CMatrix (Source P Mat n) (Source P Mat n)) : RegionalAmbient P Mat →L[ℂ] RegionalAmbient P Mat :=
  FiniteOperator.lift (regionalHistoryIsometry P Mat n R)
    (partialTraceRight (splitHistoryEncoder R * X * (splitHistoryEncoder R).conjTranspose))

theorem rawRegionalOperator_actual (n : ℕ) (R : Finset (Sample P n)) (ρ : Density (Source P Mat n)) :
    rawRegionalOperator P Mat n R ρ.matrix = originalRegionalAmbientDensity P Mat n ρ R := rfl

theorem rawRegionalOperator_outer (n : ℕ) (R : Finset (Sample P n))
    (c : EuclideanSpace ℂ (Source P Mat n)) :
    rawRegionalOperator P Mat n R (Matrix.vecMulVec c (star c)) =
      reducedPure (environmentBasis P Mat) (finiteHistoryIsometry P Mat n R c) := by
  have hm : partialTraceRight (splitHistoryEncoder R * Matrix.vecMulVec c (star c) *
      (splitHistoryEncoder R).conjTranspose) =
      ∑ e : History {i : Sample P n // i ∉ R} Mat,
        Matrix.vecMulVec (regionalAmplitude P Mat n R c e) (star (regionalAmplitude P Mat n R c e)) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
    ext h k
    simp (config := {congrConsts := false}) [partialTraceRight, regionalAmplitude, encodedHistoryAmplitude,
      Matrix.toEuclideanLin_apply, Matrix.vecMulVec_apply, Matrix.sum_apply]
  let J := regionalHistoryIsometry P Mat n R
  let ce := regionalAmplitude P Mat n R c
  let env := regionalHistoryColumn P Mat n (⟨Subtype.val,Subtype.val_injective⟩ :
    {i : Sample P n // i ∉ R} ↪ Sample P n)
  have h1 : rawRegionalOperator P Mat n R (Matrix.vecMulVec c (star c)) =
      ∑ e, FiniteOperator.lift J (Matrix.vecMulVec (ce e) (star (ce e))) :=
    (congrArg (finiteLiftLinear J) hm).trans
      (map_sum (finiteLiftLinear J) (fun e => Matrix.vecMulVec (ce e) (star (ce e))) Finset.univ)
  have h2 : (∑ e, FiniteOperator.lift J (Matrix.vecMulVec (ce e) (star (ce e)))) =
      ∑ e, InnerProductSpace.rankOne ℂ (J (ce e)) (J (ce e)) :=
    Finset.sum_congr rfl (fun e _ => lift_outer J (ce e))
  have h3 : reducedPure (environmentBasis P Mat) (finiteHistoryIsometry P Mat n R c) =
      ∑ e, InnerProductSpace.rankOne ℂ (J (ce e)) (J (ce e)) :=
    (congrArg (reducedPure (environmentBasis P Mat)) (finite_history_frame P Mat n R c)).trans
      (reducedPure_finite_frame (environmentBasis P Mat) (fun e => J (ce e)) env
        (regionalHistoryColumn_orthonormal P Mat n ⟨Subtype.val,Subtype.val_injective⟩))
  exact h1.trans (h2.trans h3.symm)

theorem rawRegionalOperator_zero (n : ℕ) (R : Finset (Sample P n)) :
    rawRegionalOperator P Mat n R 0 = 0 := by
  exact (rawRegionalLinear P Mat n R).map_zero

theorem rawRegionalOperator_add (n : ℕ) (R : Finset (Sample P n))
    (X Y : CMatrix (Source P Mat n) (Source P Mat n)) :
    rawRegionalOperator P Mat n R (X + Y) = rawRegionalOperator P Mat n R X + rawRegionalOperator P Mat n R Y := by
  exact (rawRegionalLinear P Mat n R).map_add X Y

theorem rawRegionalOperator_smul (n : ℕ) (R : Finset (Sample P n)) (a : ℂ)
    (X : CMatrix (Source P Mat n) (Source P Mat n)) :
    rawRegionalOperator P Mat n R (a • X) = a • rawRegionalOperator P Mat n R X := by
  exact (rawRegionalLinear P Mat n R).map_smul a X

theorem rawRegionalOperator_finset_sum (n : ℕ) (R : Finset (Sample P n)) (s : Finset ℕ)
    (X : ℕ → CMatrix (Source P Mat n) (Source P Mat n)) :
    rawRegionalOperator P Mat n R (∑ i ∈ s, X i) = ∑ i ∈ s, rawRegionalOperator P Mat n R (X i) := by
  exact map_sum (rawRegionalLinear P Mat n R) X s

/-- THE full original regional partial-trace square after EVERY fixed native
word, including all partial occupancies/nonvacuum environment sectors. -/
theorem actual_post_source_regional_reduction (v : ℕ → K P Mat)
    (hbulk : ∀ i, fieldBulk P Mat (v i) = v i) (w : List (Letter P)) (n N : ℕ)
    (B : C2KerrNativeMeasurementLimit.Region P) :
    rawRegionalOperator P Mat n (regionLabels P n B.val) (postMatrix P Mat v w n N) =
      reducedEnsemble (environmentBasis P Mat)
        (cutoff (fun i => stageMaterialRouting P Mat n B (postInput P Mat v w n i)) N) := by
  let R := regionLabels P n B.val
  let u := fun i => stageMaterialRouting P Mat n B (postInput P Mat v w n i)
  have h1 : rawRegionalOperator P Mat n R (postMatrix P Mat v w n N) =
      ∑ i ∈ Finset.range N, rawRegionalOperator P Mat n R
        (Matrix.vecMulVec (sourceAmplitude P Mat (postInput P Mat v w n) n i)
          (star (sourceAmplitude P Mat (postInput P Mat v w n) n i))) :=
    rawRegionalOperator_finset_sum P Mat n R (Finset.range N) _
  have h2 : (∑ i ∈ Finset.range N, rawRegionalOperator P Mat n R
      (Matrix.vecMulVec (sourceAmplitude P Mat (postInput P Mat v w n) n i)
        (star (sourceAmplitude P Mat (postInput P Mat v w n) n i)))) =
      ∑ i ∈ Finset.range N, reducedPure (environmentBasis P Mat) (u i) := by
    apply Finset.sum_congr rfl
    intro i _
    exact (rawRegionalOperator_outer P Mat n R _).trans
      (congrArg (reducedPure (environmentBasis P Mat))
        (actual_post_word_routing_intertwiner P Mat v hbulk w n i B).symm)
  exact h1.trans (h2.trans (reducedEnsemble_cutoff (environmentBasis P Mat) u N).symm)

theorem routed_postInput_tendsto (v : ℕ → K P Mat)
    (hbulk : ∀ i, fieldBulk P Mat (v i) = v i) (w : List (Letter P))
    (B : C2KerrNativeMeasurementLimit.Region P) (i : ℕ) :
    Tendsto (fun n => stageMaterialRouting P Mat n B (postInput P Mat v w n i)) atTop
      (𝓝 (nativeMaterialRouting P Mat B (targetAmplitude P Mat v w i))) := by
  exact varying_bounded_maps_tendsto (stageMaterialRouting P Mat · B) 8
    (fun n => postInput P Mat v w n i) (targetAmplitude P Mat v w i)
    (nativeMaterialRouting P Mat B (targetAmplitude P Mat v w i))
    (postInput_tendsto P Mat v w hbulk i)
    (materialRouting_strong_tendsto P Mat B _) (fun n z => stageMaterialRouting_bound P Mat n B z)

theorem routed_postInput_norm (v : ℕ → K P Mat)
    (hbulk : ∀ i, fieldBulk P Mat (v i) = v i) (w : List (Letter P)) (n i : ℕ)
    (B : C2KerrNativeMeasurementLimit.Region P) :
    ‖stageMaterialRouting P Mat n B (postInput P Mat v w n i)‖ = ‖postInput P Mat v w n i‖ := by
  rw [actual_post_word_routing_intertwiner P Mat v hbulk w n i B,
    (finiteHistoryIsometry P Mat n _).norm_map]
  have hcode : fieldIsometry P Mat n (sourceAmplitude P Mat (postInput P Mat v w n) n i) =
      postInput P Mat v w n i := by
    exact (congrArg (fun T : K P Mat →L[ℂ] K P Mat => T (postInput P Mat v w n i))
      (fieldStage_is_J_adjoint P Mat n)).symm.trans (postInput_code_fixed P Mat v w n i)
  rw [← hcode, (fieldIsometry P Mat n).norm_map]

theorem full_regional_raw_return (v : Ensemble (K P Mat))
    (hbulk : ∀ i, fieldBulk P Mat (v.amplitude i) = v.amplitude i) (w : List (Letter P))
    (B : C2KerrNativeMeasurementLimit.Region P) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => rawRegionalOperator P Mat n (regionLabels P n B.val)
      (postMatrix P Mat v.amplitude w n (N n))) atTop
      (𝓝 (reducedEnsemble (environmentBasis P Mat)
        (fun i => nativeMaterialRouting P Mat B (targetAmplitude P Mat v.amplitude w i)))) := by
  have hu (i : ℕ) : Tendsto (fun n => cutoff
      (fun j => stageMaterialRouting P Mat n B (postInput P Mat v.amplitude w n j)) (N n) i) atTop
      (𝓝 (nativeMaterialRouting P Mat B (targetAmplitude P Mat v.amplitude w i))) :=
    cutoff_tendsto _ _ (fun j => routed_postInput_tendsto P Mat v.amplitude hbulk w B j) N hN i
  have hd (n i : ℕ) : ‖cutoff
      (fun j => stageMaterialRouting P Mat n B (postInput P Mat v.amplitude w n j)) (N n) i‖ ≤
      ‖v.amplitude i‖ := by
    dsimp only [cutoff]
    split_ifs
    · rw [routed_postInput_norm P Mat v.amplitude hbulk w n i B]
      exact postInput_contractive P Mat v.amplitude w n i
    · rw [norm_zero]; exact norm_nonneg _
  have h := reducedEnsemble_tendsto (environmentBasis P Mat)
    (fun i => nativeMaterialRouting P Mat B (targetAmplitude P Mat v.amplitude w i))
    (fun n => cutoff (fun i => stageMaterialRouting P Mat n B (postInput P Mat v.amplitude w n i)) (N n))
    (fun i => ‖v.amplitude i‖) v.summable_energy (fun _ => norm_nonneg _) hu hd
  simpa (config := {congrConsts := false}) only [actual_post_source_regional_reduction P Mat v.amplitude hbulk w] using h

/-- FULL original regional q_Q, in the earned common regional operator-norm
topology. Positive finite masses are earned eventually, and the displayed
finite recovery equation returns EVERY original site-density entry. -/
theorem full_regional_positive_posterior_return (v : Ensemble (K P Mat))
    (hbulk : ∀ i, fieldBulk P Mat (v.amplitude i) = v.amplitude i) (w : List (Letter P))
    (B : C2KerrNativeMeasurementLimit.Region P) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hp : 0 < mass (targetAmplitude P Mat v.amplitude w)) :
    (∀ᶠ n in atTop, 0 < postMass P Mat v.amplitude w n (N n)) ∧
    (∀ n (hn : 0 < postMass P Mat v.amplitude w n (N n)),
      let ρ := posterior P Mat v.amplitude w n (N n) hn
      let X := normalizedSourceMatrix P Mat (postInput P Mat v.amplitude w n) n (N n)
      let R := regionLabels P n B.val
      rawRegionalOperator P Mat n R X = originalRegionalAmbientDensity P Mat n ρ R ∧
      (C2KerrNativeRegionalQuantumAdapter.regionalState P Mat n ρ R).matrix =
        historyEncoder * ambientHistoryKernel P Mat n R (rawRegionalOperator P Mat n R X) *
          (historyEncoder).conjTranspose) ∧
    Tendsto (fun n => rawRegionalOperator P Mat n (regionLabels P n B.val)
      (normalizedSourceMatrix P Mat (postInput P Mat v.amplitude w n) n (N n))) atTop
      (𝓝 (((mass (targetAmplitude P Mat v.amplitude w))⁻¹ : ℂ) •
        reducedEnsemble (environmentBasis P Mat)
          (fun i => nativeMaterialRouting P Mat B (targetAmplitude P Mat v.amplitude w i)))) := by
  have hm := (raw_mixed_measurement_return P Mat v w hbulk N hN).2.2
  have hc : Tendsto (fun n => ((postMass P Mat v.amplitude w n (N n))⁻¹ : ℂ)) atTop
      (𝓝 (((mass (targetAmplitude P Mat v.amplitude w))⁻¹ : ℂ))) := by
    simpa (config := {congrConsts := false}) only [Function.comp_def, Complex.ofReal_inv] using
      (Complex.continuous_ofReal.tendsto _).comp (hm.inv₀ hp.ne')
  refine ⟨postMass_eventually_positive P Mat v w hbulk N hN hp, ?_, ?_⟩
  · intro n hn
    dsimp only
    have he := rawRegionalOperator_actual P Mat n (regionLabels P n B.val)
      (posterior P Mat v.amplitude w n (N n) hn)
    refine ⟨he, ?_⟩
    change rawRegionalOperator P Mat n (regionLabels P n B.val)
      (normalizedSourceMatrix P Mat (postInput P Mat v.amplitude w n) n (N n)) = _ at he
    rw [he]
    exact original_regional_ambient_recovery P Mat n _ _
  · have h := hc.smul (full_regional_raw_return P Mat v hbulk w B N hN)
    simpa (config := {congrConsts := false}) only [normalizedSourceMatrix, rawRegionalOperator_smul, postMass, postMatrix] using h

theorem empty_word_original_source (v : ℕ → K P Mat) (n N : ℕ) :
    postMatrix P Mat v [] n N = sourceMatrix P Mat v n N ∧
    postMass P Mat v [] n N = sourceMass P Mat v n N := by
  have hx := postMatrix_actual_update P Mat v [] n N
  simp (config := {congrConsts := false}) only [sourceWordMatrix, List.foldl_nil, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one] at hx
  have ht := congrArg Matrix.trace hx
  rw [postMatrix_trace, sourceMatrix_trace] at ht
  exact ⟨hx, Complex.ofReal_injective ht⟩

theorem empty_word_normalized_original (v : ℕ → K P Mat) (n N : ℕ) :
    normalizedSourceMatrix P Mat (postInput P Mat v [] n) n N = normalizedSourceMatrix P Mat v n N := by
  have h := empty_word_original_source P Mat v n N
  change ((postMass P Mat v [] n N)⁻¹ : ℂ) • postMatrix P Mat v [] n N = _
  rw [h.1, h.2]
  rfl

theorem original_normalized_regional_square (v : ℕ → K P Mat) (n N : ℕ)
    (hm : 0 < sourceMass P Mat v n N) (B : C2KerrNativeMeasurementLimit.Region P) :
    let ρ := normalizedSource P Mat v n N hm
    let R := regionLabels P n B.val
    rawRegionalOperator P Mat n R (normalizedSourceMatrix P Mat v n N) =
      originalRegionalAmbientDensity P Mat n ρ R ∧
    (C2KerrNativeRegionalQuantumAdapter.regionalState P Mat n ρ R).matrix =
      historyEncoder * ambientHistoryKernel P Mat n R
        (rawRegionalOperator P Mat n R (normalizedSourceMatrix P Mat v n N)) *
          (historyEncoder).conjTranspose := by
  dsimp only
  have h := rawRegionalOperator_actual P Mat n (regionLabels P n B.val) (normalizedSource P Mat v n N hm)
  refine ⟨h, ?_⟩
  change rawRegionalOperator P Mat n (regionLabels P n B.val)
    (normalizedSourceMatrix P Mat v n N) = _ at h
  rw [h]
  exact original_regional_ambient_recovery P Mat n _ _

/-- No confinement or product-state hypothesis: every ACTUAL native
BulkField ensemble returns its FULL region B density, with all eight occupancy
sectors, on the unchanged original sampler and every cofinal cutoff. -/
theorem native_full_regional_quantum_return (v : Ensemble (BulkField P Mat))
    (B : C2KerrNativeMeasurementLimit.Region P) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    let e := bulkFieldEnsemble P Mat v
    (∀ᶠ n in atTop, 0 < sourceMass P Mat e.amplitude n (N n)) ∧
    Tendsto (fun n => rawRegionalOperator P Mat n (regionLabels P n B.val)
      (normalizedSourceMatrix P Mat e.amplitude n (N n))) atTop
      (𝓝 (reducedEnsemble (environmentBasis P Mat)
        (fun i => nativeMaterialRouting P Mat B (e.amplitude i)))) := by
  dsimp only
  have hamp : targetAmplitude P Mat (bulkFieldEnsemble P Mat v).amplitude [] =
      (bulkFieldEnsemble P Mat v).amplitude := by
    funext i
    rfl
  have hp : mass (targetAmplitude P Mat (bulkFieldEnsemble P Mat v).amplitude []) = 1 :=
    (congrArg (fun f : ℕ → K P Mat => C2KerrNativeMixedContinuum.mass f) hamp).trans
      (bulkFieldEnsemble P Mat v).mass_one
  have h := full_regional_positive_posterior_return P Mat (bulkFieldEnsemble P Mat v)
    (bulkFieldEnsemble_supported P Mat v) [] B N hN (by rw [hp]; norm_num)
  refine ⟨sourceMass_eventually_positive P Mat (bulkFieldEnsemble P Mat v)
    (bulkFieldEnsemble_supported P Mat v) N hN, ?_⟩
  simpa (config := {congrConsts := false}) [hamp, (bulkFieldEnsemble P Mat v).mass_one, empty_word_normalized_original] using h.2.2

theorem native_full_regional_cofinal_return (v : Ensemble (BulkField P Mat))
    (B : C2KerrNativeMeasurementLimit.Region P) (stage : ℕ → ℕ) (hs : Tendsto stage atTop atTop) :
    let e := bulkFieldEnsemble P Mat v
    Tendsto (fun k => rawRegionalOperator P Mat (stage k) (regionLabels P (stage k) B.val)
      (normalizedSourceMatrix P Mat e.amplitude (stage k) (stage k))) atTop
      (𝓝 (reducedEnsemble (environmentBasis P Mat)
        (fun i => nativeMaterialRouting P Mat B (e.amplitude i)))) :=
  (native_full_regional_quantum_return P Mat v B (fun n => n) tendsto_id).2.comp hs

/-- Explicit normal-state witness for the continuum reduced operator: its
rank-one slices have TOTAL energy one. This is stronger than merely obtaining
a weak limit of finite trace-one matrices with potentially escaping trace. -/
theorem native_regional_normalization (v : Ensemble (BulkField P Mat))
    (B : C2KerrNativeMeasurementLimit.Region P) :
    let e := bulkFieldEnsemble P Mat v
    let z := fun i => nativeMaterialRouting P Mat B (e.amplitude i)
    (∑' i : ℕ, ∑' j : EnvironmentIndex P Mat,
      ‖sliceEquiv (environmentBasis P Mat) (z i) j‖ ^ 2) = 1 ∧
    (reducedEnsemble (environmentBasis P Mat) z).IsPositive := by
  dsimp only
  have hn (i : ℕ) : ‖nativeMaterialRouting P Mat B ((bulkFieldEnsemble P Mat v).amplitude i)‖ =
      ‖(bulkFieldEnsemble P Mat v).amplitude i‖ :=
    native_material_routing_bulk_norm P Mat B _ (bulkFieldEnsemble_supported P Mat v i)
  have hz : Summable (energy
      (fun i => nativeMaterialRouting P Mat B ((bulkFieldEnsemble P Mat v).amplitude i))) := by
    have he : energy
        (fun i => nativeMaterialRouting P Mat B ((bulkFieldEnsemble P Mat v).amplitude i)) =
        energy (bulkFieldEnsemble P Mat v).amplitude := by
      funext i
      exact congrArg (fun r : ℝ => r ^ 2) (hn i)
    rw [he]
    exact (bulkFieldEnsemble P Mat v).summable_energy
  refine ⟨?_, reducedEnsemble_positive _ _ hz⟩
  calc
    _ = ∑' i : ℕ, ‖(bulkFieldEnsemble P Mat v).amplitude i‖ ^ 2 := by
      apply tsum_congr
      intro i
      rw [(slice_energy _).tsum_eq, (sliceEquiv (environmentBasis P Mat)).norm_map, hn]
    _ = 1 := (bulkFieldEnsemble P Mat v).mass_one

private def readoutLinear {I Z : Type} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] Z) (T : Z →L[ℂ] Z) : CMatrix I I →ₗ[ℂ] ℂ where
  toFun X := FiniteOperator.readout J T X
  map_add' := by intro X Y; simp (config := {congrConsts := false}) [FiniteOperator.readout, add_mul, Finset.sum_add_distrib]
  map_smul' := by intro a X; simp (config := {congrConsts := false}) [FiniteOperator.readout, mul_assoc, Finset.mul_sum]

def rawRegionalReadout (n : ℕ) (R : Finset (Sample P n)) (T : RegionalAmbient P Mat →L[ℂ] RegionalAmbient P Mat) :
    CMatrix (Source P Mat n) (Source P Mat n) →ₗ[ℂ] ℂ :=
  (readoutLinear (regionalHistoryIsometry P Mat n R) T).comp (historyMarginalLinear P Mat n R)

theorem rawRegionalReadout_actual (n : ℕ) (R : Finset (Sample P n))
    (T : RegionalAmbient P Mat →L[ℂ] RegionalAmbient P Mat) (ρ : Density (Source P Mat n)) :
    rawRegionalReadout P Mat n R T ρ.matrix =
      FiniteOperator.readout (regionalHistoryIsometry P Mat n R) T (regionalHistoryState ρ R).matrix := rfl

private theorem readout_outer {I Z : Type} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] Z) (c : EuclideanSpace ℂ I) (T : Z →L[ℂ] Z) :
    FiniteOperator.readout J T (Matrix.vecMulVec c (star c)) = inner ℂ (J c) (T (J c)) := by
  have hc : c = ∑ i, c i • EuclideanSpace.single i (1 : ℂ) := by
    ext j
    simp (config := {congrConsts := false}) [EuclideanSpace.single_apply, Pi.single_apply]
  have hJ : J c = ∑ i, c i • J (EuclideanSpace.single i 1) := by
    conv_lhs => rw [hc]
    simp (config := {congrConsts := false}) only [map_sum, map_smul]
  simp (config := {congrConsts := false}) only [FiniteOperator.readout, Matrix.vecMulVec_apply, Pi.star_apply, hJ,
    map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    Finset.mul_sum, Finset.sum_mul, starRingEnd_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem rawRegionalReadout_outer (n : ℕ) (R : Finset (Sample P n))
    (T : RegionalAmbient P Mat →L[ℂ] RegionalAmbient P Mat)
    (c : EuclideanSpace ℂ (Source P Mat n)) :
    rawRegionalReadout P Mat n R T (Matrix.vecMulVec c (star c)) =
      inner ℂ (finiteHistoryIsometry P Mat n R c)
        (localObservableLift (environmentBasis P Mat) T (finiteHistoryIsometry P Mat n R c)) := by
  have hm : historyMarginalLinear P Mat n R (Matrix.vecMulVec c (star c)) =
      ∑ e : History {i : Sample P n // i ∉ R} Mat,
        Matrix.vecMulVec (regionalAmplitude P Mat n R c e) (star (regionalAmplitude P Mat n R c e)) := by
    change partialTraceRight _ = _
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
    ext h k
    simp (config := {congrConsts := false}) [partialTraceRight, regionalAmplitude, encodedHistoryAmplitude,
      Matrix.toEuclideanLin_apply, Matrix.vecMulVec_apply, Matrix.sum_apply]
  let J := regionalHistoryIsometry P Mat n R
  let ce := regionalAmplitude P Mat n R c
  let env := regionalHistoryColumn P Mat n (⟨Subtype.val,Subtype.val_injective⟩ :
    {i : Sample P n // i ∉ R} ↪ Sample P n)
  have h1 : rawRegionalReadout P Mat n R T (Matrix.vecMulVec c (star c)) =
      ∑ e, FiniteOperator.readout J T (Matrix.vecMulVec (ce e) (star (ce e))) :=
    (congrArg (readoutLinear J T) hm).trans
      (map_sum (readoutLinear J T) (fun e => Matrix.vecMulVec (ce e) (star (ce e))) Finset.univ)
  have h2 : (∑ e, FiniteOperator.readout J T (Matrix.vecMulVec (ce e) (star (ce e)))) =
      ∑ e, inner ℂ (J (ce e)) (T (J (ce e))) :=
    Finset.sum_congr rfl (fun e _ => readout_outer J (ce e) T)
  have h3 : inner ℂ (finiteHistoryIsometry P Mat n R c)
      (localObservableLift (environmentBasis P Mat) T (finiteHistoryIsometry P Mat n R c)) =
      ∑ e, inner ℂ (J (ce e)) (T (J (ce e))) :=
    (congrArg (fun z : RegionalEnvironmentAmbient P Mat =>
      inner ℂ z (localObservableLift (environmentBasis P Mat) T z))
      (finite_history_frame P Mat n R c)).trans
      (localObservableLift_finite_frame (environmentBasis P Mat) (fun e => J (ce e)) env
        (regionalHistoryColumn_orthonormal P Mat n ⟨Subtype.val,Subtype.val_injective⟩) T)
  exact h1.trans (h2.trans h3.symm)

theorem rawRegionalReadout_post (v : ℕ → K P Mat)
    (hbulk : ∀ i, fieldBulk P Mat (v i) = v i) (w : List (Letter P)) (n N : ℕ)
    (B : C2KerrNativeMeasurementLimit.Region P) (T : RegionalAmbient P Mat →L[ℂ] RegionalAmbient P Mat) :
    rawRegionalReadout P Mat n (regionLabels P n B.val) T (postMatrix P Mat v w n N) =
      ∑ i ∈ Finset.range N, inner ℂ (stageMaterialRouting P Mat n B (postInput P Mat v w n i))
        (localObservableLift (environmentBasis P Mat) T (stageMaterialRouting P Mat n B (postInput P Mat v w n i))) := by
  have h1 : rawRegionalReadout P Mat n (regionLabels P n B.val) T (postMatrix P Mat v w n N) =
      ∑ i ∈ Finset.range N, rawRegionalReadout P Mat n (regionLabels P n B.val) T
        (Matrix.vecMulVec (sourceAmplitude P Mat (postInput P Mat v w n) n i)
          (star (sourceAmplitude P Mat (postInput P Mat v w n) n i))) :=
    map_sum (rawRegionalReadout P Mat n (regionLabels P n B.val) T) _ (Finset.range N)
  refine h1.trans (Finset.sum_congr rfl ?_)
  intro i _
  exact (rawRegionalReadout_outer P Mat n _ T _).trans
    (congrArg (fun z : RegionalEnvironmentAmbient P Mat =>
      inner ℂ z (localObservableLift (environmentBasis P Mat) T z))
      (actual_post_word_routing_intertwiner P Mat v hbulk w n i B).symm)

private theorem born_cutoff_actual {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    (z : ℕ → Z) (N : ℕ) (T : Z →L[ℂ] Z) :
    born (cutoff z N) T = ∑ i ∈ Finset.range N, inner ℂ (z i) (T (z i)) := by
  unfold born
  rw [tsum_eq_sum (s := Finset.range N) (fun i hi => by
    simp (config := {congrConsts := false}) only [Finset.mem_range] at hi
    simp (config := {congrConsts := false}) [cutoff, if_neg hi])]
  apply Finset.sum_congr rfl
  intro i hi
  rw [cutoff, if_pos (Finset.mem_range.mp hi)]

/-- Every fixed bounded COMPLEX regional test has an earned bounded lift,
an exact original finite partial-trace readout, and an actual continuum return. -/
theorem full_regional_born_return (v : Ensemble (K P Mat))
    (hbulk : ∀ i, fieldBulk P Mat (v.amplitude i) = v.amplitude i) (w : List (Letter P))
    (B : C2KerrNativeMeasurementLimit.Region P) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (T : RegionalAmbient P Mat →L[ℂ] RegionalAmbient P Mat) :
    Tendsto (fun n => rawRegionalReadout P Mat n (regionLabels P n B.val) T
      (postMatrix P Mat v.amplitude w n (N n))) atTop
      (𝓝 (born (fun i => nativeMaterialRouting P Mat B (targetAmplitude P Mat v.amplitude w i))
        (localObservableLift (environmentBasis P Mat) T))) := by
  let A := localObservableLift (environmentBasis P Mat) T
  let u := fun n => cutoff (fun i => stageMaterialRouting P Mat n B (postInput P Mat v.amplitude w n i)) (N n)
  have hu (i : ℕ) : Tendsto (fun n => u n i) atTop
      (𝓝 (nativeMaterialRouting P Mat B (targetAmplitude P Mat v.amplitude w i))) :=
    cutoff_tendsto _ _ (fun j => routed_postInput_tendsto P Mat v.amplitude hbulk w B j) N hN i
  have hd (n i : ℕ) : ‖u n i‖ ≤ ‖v.amplitude i‖ := by
    dsimp only [u, cutoff]
    split_ifs
    · rw [routed_postInput_norm P Mat v.amplitude hbulk w n i B]
      exact postInput_contractive P Mat v.amplitude w n i
    · simp (config := {congrConsts := false}) only [norm_zero]; exact norm_nonneg _
  have h := born_initial_budget_tendsto
    (fun i => nativeMaterialRouting P Mat B (targetAmplitude P Mat v.amplitude w i))
    u (fun i => ‖v.amplitude i‖) v.summable_energy (fun _ => norm_nonneg _) hu hd A
  exact h.congr (fun n => (born_cutoff_actual
    (fun i => stageMaterialRouting P Mat n B (postInput P Mat v.amplitude w n i)) (N n) A).trans
      (rawRegionalReadout_post P Mat v.amplitude hbulk w n (N n) B T).symm)

theorem full_regional_normalized_born_return (v : Ensemble (K P Mat))
    (hbulk : ∀ i, fieldBulk P Mat (v.amplitude i) = v.amplitude i) (w : List (Letter P))
    (B : C2KerrNativeMeasurementLimit.Region P) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hp : 0 < mass (targetAmplitude P Mat v.amplitude w))
    (T : RegionalAmbient P Mat →L[ℂ] RegionalAmbient P Mat) :
    Tendsto (fun n => rawRegionalReadout P Mat n (regionLabels P n B.val) T
      (normalizedSourceMatrix P Mat (postInput P Mat v.amplitude w n) n (N n))) atTop
      (𝓝 (((mass (targetAmplitude P Mat v.amplitude w))⁻¹ : ℂ) *
        born (fun i => nativeMaterialRouting P Mat B (targetAmplitude P Mat v.amplitude w i))
          (localObservableLift (environmentBasis P Mat) T))) := by
  have hm := (raw_mixed_measurement_return P Mat v w hbulk N hN).2.2
  have hc : Tendsto (fun n => ((postMass P Mat v.amplitude w n (N n))⁻¹ : ℂ)) atTop
      (𝓝 (((mass (targetAmplitude P Mat v.amplitude w))⁻¹ : ℂ))) := by
    simpa (config := {congrConsts := false}) only [Function.comp_def, Complex.ofReal_inv] using
      (Complex.continuous_ofReal.tendsto _).comp (hm.inv₀ hp.ne')
  simpa (config := {congrConsts := false}) only [normalizedSourceMatrix, postMass, postMatrix, map_smul, smul_eq_mul] using
    hc.mul (full_regional_born_return P Mat v hbulk w B N hN T)

/-- Every original finite SITE-region matrix readout is retained by the
ambient representation, with its lift CONSTRUCTED rather than supplied. -/
theorem every_original_regional_readout (n : ℕ) (R : Finset (Sample P n))
    (ρ : Density (Source P Mat n))
    (O : CMatrix (C2TensorRegions.Kept (A := C2D3DistributedField.Local (P := Mat)) R)
      (C2TensorRegions.Kept (A := C2D3DistributedField.Local (P := Mat)) R)) :
    Matrix.trace (O * (C2KerrNativeRegionalQuantumAdapter.regionalState P Mat n ρ R).matrix) =
      rawRegionalReadout P Mat n R
        (FiniteOperator.lift (regionalHistoryIsometry P Mat n R)
          ((historyEncoder).conjTranspose * O * historyEncoder)) ρ.matrix := by
  rw [rawRegionalReadout_actual, FiniteOperator.readout_return,
    (actual_full_regional_history_square P Mat n ρ R).1]
  exact trace_encoded_pairing historyEncoder (regionalHistoryState ρ R).matrix O

theorem native_full_regional_born_return (v : Ensemble (BulkField P Mat))
    (B : C2KerrNativeMeasurementLimit.Region P) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (T : RegionalAmbient P Mat →L[ℂ] RegionalAmbient P Mat) :
    let e := bulkFieldEnsemble P Mat v
    Tendsto (fun n => rawRegionalReadout P Mat n (regionLabels P n B.val) T
      (normalizedSourceMatrix P Mat e.amplitude n (N n))) atTop
      (𝓝 (born (fun i => nativeMaterialRouting P Mat B (e.amplitude i))
        (localObservableLift (environmentBasis P Mat) T))) := by
  dsimp only
  have hamp : targetAmplitude P Mat (bulkFieldEnsemble P Mat v).amplitude [] =
      (bulkFieldEnsemble P Mat v).amplitude := by
    funext i
    rfl
  have hp : mass (targetAmplitude P Mat (bulkFieldEnsemble P Mat v).amplitude []) = 1 :=
    (congrArg (fun f : ℕ → K P Mat => C2KerrNativeMixedContinuum.mass f) hamp).trans
      (bulkFieldEnsemble P Mat v).mass_one
  have h := full_regional_normalized_born_return P Mat (bulkFieldEnsemble P Mat v)
    (bulkFieldEnsemble_supported P Mat v) [] B N hN (by rw [hp]; norm_num) T
  simpa (config := {congrConsts := false}) [hamp, (bulkFieldEnsemble P Mat v).mass_one, empty_word_normalized_original] using h

theorem routed_target_norm (v : ℕ → K P Mat)
    (hbulk : ∀ i, fieldBulk P Mat (v i) = v i) (w : List (Letter P))
    (B : C2KerrNativeMeasurementLimit.Region P) (i : ℕ) :
    ‖nativeMaterialRouting P Mat B (targetAmplitude P Mat v w i)‖ = ‖targetAmplitude P Mat v w i‖ := by
  have h1 := (routed_postInput_tendsto P Mat v hbulk w B i).norm
  have h2 : Tendsto (fun n => ‖stageMaterialRouting P Mat n B (postInput P Mat v w n i)‖)
      atTop (𝓝 ‖targetAmplitude P Mat v w i‖) := by
    simpa (config := {congrConsts := false}) only [routed_postInput_norm P Mat v hbulk w] using (postInput_tendsto P Mat v w hbulk i).norm
  exact tendsto_nhds_unique h1 h2

theorem posterior_regional_energy (v : Ensemble (K P Mat))
    (hbulk : ∀ i, fieldBulk P Mat (v.amplitude i) = v.amplitude i) (w : List (Letter P))
    (B : C2KerrNativeMeasurementLimit.Region P) :
    let z := fun i => nativeMaterialRouting P Mat B (targetAmplitude P Mat v.amplitude w i)
    (∑' i : ℕ, ∑' j : EnvironmentIndex P Mat,
      ‖sliceEquiv (environmentBasis P Mat) (z i) j‖ ^ 2) = mass (targetAmplitude P Mat v.amplitude w) ∧
      (reducedEnsemble (environmentBasis P Mat) z).IsPositive := by
  dsimp only
  have hz : Summable (energy
      (fun i => nativeMaterialRouting P Mat B (targetAmplitude P Mat v.amplitude w i))) := by
    have he : energy
        (fun i => nativeMaterialRouting P Mat B (targetAmplitude P Mat v.amplitude w i)) =
        energy (targetAmplitude P Mat v.amplitude w) := by
      funext i
      exact congrArg (fun r : ℝ => r ^ 2) (routed_target_norm P Mat v.amplitude hbulk w B i)
    rw [he]
    exact target_summable P Mat v w
  refine ⟨?_, reducedEnsemble_positive _ _ hz⟩
  unfold C2KerrNativeMixedContinuum.mass energy
  apply tsum_congr
  intro i
  rw [(slice_energy _).tsum_eq, (sliceEquiv (environmentBasis P Mat)).norm_map,
    routed_target_norm P Mat v.amplitude hbulk w B i]

end SixBirdsQGGR.Continuum.C2KerrNativeRegionalMaterialRouting

attribute [default_instance 100] Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
