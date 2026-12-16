import SixBirdsQGGR.Substrate.CanonicalGeometrySupport

/-! P3284 UNEXECUTED Source: synthetic stochastic controls on the original
whole real Simplex32 and canonical raw-power-then-normalize protocol.
These kernels are controls, not asserted members of the retained-case census.
All frame indices and both full original readouts are retained.
-/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Substrate.CanonicalAutonomyControls
open SixBirdsQGGR.Substrate

abbrev Preparation := BornCalculus.Simplex32
abbrev GeometryParent := (Fin 4 → Fin 4 → ENNReal) × (Fin 4 → ℝ)

def identityKernel : Retained.Kernel := 1
def identicalKernel (r : Preparation) : Retained.Kernel := fun _ j => r.val j

theorem identity_nonnegative (i j : Fin 32) : 0 ≤ identityKernel i j := by
  change 0 ≤ (1 : Retained.Kernel) i j
  rw [Matrix.one_apply]
  split_ifs <;> norm_num

theorem identity_rows_one (i : Fin 32) : Retained.rows identityKernel i = 1 := by
  change (∑ j : Fin 32, if i = j then (1 : ℝ) else 0) = 1
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]

theorem identity_rows_positive (i : Fin 32) : 0 < Retained.rows identityKernel i := by
  rw [identity_rows_one]
  norm_num

theorem identity_stochastic : GeoSBT.IsStochastic identityKernel := by
  intro i
  exact ⟨identity_nonnegative i, identity_rows_one i⟩

theorem identity_power (m : ℕ) : identityKernel ^ m = identityKernel := by
  change (1 : Retained.Kernel) ^ m = 1
  exact one_pow m

theorem identity_raw (p : Preparation) : Retained.raw identityKernel p.val = p.val := by
  funext j
  change (∑ i : Fin 32, p.val i * (if i = j then (1 : ℝ) else 0)) = p.val j
  rw [Finset.sum_eq_single j]
  · rw [if_pos rfl, mul_one]
  · intro i _ hij
    rw [if_neg hij, mul_zero]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

theorem identity_total (p : Preparation) : Retained.total identityKernel p.val = 1 := by
  change (∑ j : Fin 32, Retained.raw identityKernel p.val j) = 1
  rw [identity_raw p]
  exact p.property.2

theorem identity_raw_power (m : ℕ) (p : Preparation) :
    Retained.raw (identityKernel ^ m) p.val = p.val := by
  rw [identity_power m, identity_raw p]

theorem identity_normalized (p : Preparation) :
    Retained.normalized identityKernel p.val = p.val := by
  funext j
  change Retained.raw identityKernel p.val j / Retained.total identityKernel p.val = p.val j
  rw [identity_raw p, identity_total p, div_one]

theorem identity_normalized_power (m : ℕ) (p : Preparation) :
    Retained.normalized (identityKernel ^ m) p.val = p.val := by
  rw [identity_power m, identity_normalized p]

theorem identical_nonnegative (r : Preparation) (i j : Fin 32) :
    0 ≤ identicalKernel r i j := r.property.1 j

theorem identical_rows_one (r : Preparation) (i : Fin 32) :
    Retained.rows (identicalKernel r) i = 1 := r.property.2

theorem identical_rows_positive (r : Preparation) (i : Fin 32) :
    0 < Retained.rows (identicalKernel r) i := by
  rw [identical_rows_one r i]
  norm_num

theorem identical_stochastic (r : Preparation) : GeoSBT.IsStochastic (identicalKernel r) := by
  intro i
  exact ⟨identical_nonnegative r i, identical_rows_one r i⟩

theorem identical_idempotent (r : Preparation) :
    identicalKernel r * identicalKernel r = identicalKernel r := by
  ext i j
  change (∑ k : Fin 32, r.val k * r.val j) = r.val j
  rw [← Finset.sum_mul, r.property.2, one_mul]

theorem identical_power_succ (r : Preparation) (m : ℕ) :
    identicalKernel r ^ (m + 1) = identicalKernel r := by
  induction m with
  | zero => exact pow_one (identicalKernel r)
  | succ m ih =>
    change identicalKernel r ^ ((m + 1) + 1) = identicalKernel r
    rw [pow_succ, ih, identical_idempotent r]

theorem identical_raw (r p : Preparation) : Retained.raw (identicalKernel r) p.val = r.val := by
  funext j
  change (∑ i : Fin 32, p.val i * r.val j) = r.val j
  rw [← Finset.sum_mul, p.property.2, one_mul]

theorem identical_total (r p : Preparation) : Retained.total (identicalKernel r) p.val = 1 := by
  change (∑ j : Fin 32, Retained.raw (identicalKernel r) p.val j) = 1
  rw [identical_raw r p]
  exact r.property.2

theorem identical_raw_power_succ (r : Preparation) (m : ℕ) (p : Preparation) :
    Retained.raw (identicalKernel r ^ (m + 1)) p.val = r.val := by
  rw [identical_power_succ r m, identical_raw r p]

theorem identical_normalized (r p : Preparation) :
    Retained.normalized (identicalKernel r) p.val = r.val := by
  funext j
  change Retained.raw (identicalKernel r) p.val j / Retained.total (identicalKernel r) p.val = r.val j
  rw [identical_raw r p, identical_total r p, div_one]

theorem identical_normalized_power_succ (r : Preparation) (m : ℕ) (p : Preparation) :
    Retained.normalized (identicalKernel r ^ (m + 1)) p.val = r.val := by
  rw [identical_power_succ r m, identical_normalized r p]

/-- Both outputs are lawful Simplex32 values by the actual canonical constructor. -/
def identityDynamics (m : ℕ) (p : Preparation) : Preparation :=
  Retained.originalDynamics identityKernel identity_nonnegative identity_rows_positive m p

def identicalDynamics (r : Preparation) (m : ℕ) (p : Preparation) : Preparation :=
  Retained.originalDynamics (identicalKernel r)
    (identical_nonnegative r) (identical_rows_positive r) m p

theorem identityDynamics_return (m : ℕ) (p : Preparation) : identityDynamics m p = p := by
  apply Subtype.ext
  change Retained.normalized (identityKernel ^ m) p.val = p.val
  exact identity_normalized_power m p

theorem identicalDynamics_succ (r : Preparation) (m : ℕ) (p : Preparation) :
    identicalDynamics r (m + 1) p = r := by
  apply Subtype.ext
  change Retained.normalized (identicalKernel r ^ (m + 1)) p.val = r.val
  exact identical_normalized_power_succ r m p

theorem identicalDynamics_positive (r : Preparation) (m : ℕ) (hm : 0 < m)
    (p : Preparation) : identicalDynamics r m p = r := by
  cases m with
  | zero => omega
  | succ n => exact identicalDynamics_succ r n p

theorem identicalDynamics_zero (r p : Preparation) : identicalDynamics r 0 p = p := by
  apply Subtype.ext
  change Retained.normalized (identicalKernel r ^ 0) p.val = p.val
  rw [pow_zero]
  exact identity_normalized p

/-- Control families preserve every original frame/case index. Rows may vary with a. -/
def identityFamily : Fin 2122 → Retained.Kernel := fun _ => identityKernel
def identicalFamily (rows : Fin 2122 → Preparation) : Fin 2122 → Retained.Kernel :=
  fun a => identicalKernel (rows a)

theorem identity_quantum_factors (a : Fin 2122) (m : ℕ) :
    ∃ g : Set.range (InputFamily.qQ a) → BornCalculus.M2,
      ∀ p : Preparation, InputFamily.qQ a (identityDynamics m p) =
        g ⟨InputFamily.qQ a p, p, rfl⟩ := by
  refine ⟨fun y => y.val, ?_⟩
  intro p
  rw [identityDynamics_return m p]

theorem identical_quantum_factors (rows : Fin 2122 → Preparation) (a : Fin 2122) (m : ℕ) :
    ∃ g : Set.range (InputFamily.qQ a) → BornCalculus.M2,
      ∀ p : Preparation, InputFamily.qQ a (identicalDynamics (rows a) m p) =
        g ⟨InputFamily.qQ a p, p, rfl⟩ := by
  cases m with
  | zero =>
    refine ⟨fun y => y.val, ?_⟩
    intro p
    rw [identicalDynamics_zero]
  | succ n =>
    refine ⟨fun _ => InputFamily.qQ a (rows a), ?_⟩
    intro p
    rw [identicalDynamics_succ]

theorem identity_geometry_factors (a : Fin 2122) (m : ℕ) :
    ∃ g : Set.range (InputFamily.qG identityFamily a) → GeometryParent,
      ∀ p : Preparation, InputFamily.qG identityFamily a (identityDynamics m p) =
        g ⟨InputFamily.qG identityFamily a p, p, rfl⟩ := by
  refine ⟨fun y => y.val, ?_⟩
  intro p
  rw [identityDynamics_return m p]

theorem identical_geometry_factors (rows : Fin 2122 → Preparation) (a : Fin 2122) (m : ℕ) :
    ∃ g : Set.range (InputFamily.qG (identicalFamily rows) a) → GeometryParent,
      ∀ p : Preparation,
        InputFamily.qG (identicalFamily rows) a (identicalDynamics (rows a) m p) =
          g ⟨InputFamily.qG (identicalFamily rows) a p, p, rfl⟩ := by
  cases m with
  | zero =>
    refine ⟨fun y => y.val, ?_⟩
    intro p
    rw [identicalDynamics_zero]
  | succ n =>
    refine ⟨fun _ => InputFamily.qG (identicalFamily rows) a (rows a), ?_⟩
    intro p
    rw [identicalDynamics_succ]

/-- The weak metric-only readout is constant even for an arbitrary lawful update. -/
theorem kernel_metric_factors_any_dynamics {Y : Type*}
    (K : Fin 2122 → Retained.Kernel) (a : Fin 2122)
    (T : Preparation → Preparation) (parent : Preparation → Y) :
    ∃ g : Set.range parent → (Fin 4 → Fin 4 → ENNReal),
      ∀ p : Preparation, (InputFamily.qG K a (T p)).1 = g ⟨parent p, p, rfl⟩ :=
  ⟨fun _ => InputFamily.distance K a, fun _ => rfl⟩

end SixBirdsQGGR.Substrate.CanonicalAutonomyControls

#print axioms SixBirdsQGGR.Substrate.CanonicalAutonomyControls.identity_nonnegative
#print axioms SixBirdsQGGR.Substrate.CanonicalAutonomyControls.identity_rows_one
#print axioms SixBirdsQGGR.Substrate.CanonicalAutonomyControls.identity_rows_positive
#print axioms SixBirdsQGGR.Substrate.CanonicalAutonomyControls.identity_stochastic
#print axioms SixBirdsQGGR.Substrate.CanonicalAutonomyControls.identity_power
#print axioms SixBirdsQGGR.Substrate.CanonicalAutonomyControls.identity_raw
#print axioms SixBirdsQGGR.Substrate.CanonicalAutonomyControls.identity_total
#print axioms SixBirdsQGGR.Substrate.CanonicalAutonomyControls.identity_raw_power
#print axioms SixBirdsQGGR.Substrate.CanonicalAutonomyControls.identity_normalized
#print axioms SixBirdsQGGR.Substrate.CanonicalAutonomyControls.identity_normalized_power
#print axioms SixBirdsQGGR.Substrate.CanonicalAutonomyControls.identical_nonnegative
#print axioms SixBirdsQGGR.Substrate.CanonicalAutonomyControls.identical_rows_one
#print axioms SixBirdsQGGR.Substrate.CanonicalAutonomyControls.identical_rows_positive
#print axioms SixBirdsQGGR.Substrate.CanonicalAutonomyControls.identical_stochastic
#print axioms SixBirdsQGGR.Substrate.CanonicalAutonomyControls.identical_idempotent
#print axioms SixBirdsQGGR.Substrate.CanonicalAutonomyControls.identical_power_succ
#print axioms SixBirdsQGGR.Substrate.CanonicalAutonomyControls.identical_raw
#print axioms SixBirdsQGGR.Substrate.CanonicalAutonomyControls.identical_total
#print axioms SixBirdsQGGR.Substrate.CanonicalAutonomyControls.identical_raw_power_succ
#print axioms SixBirdsQGGR.Substrate.CanonicalAutonomyControls.identical_normalized
#print axioms SixBirdsQGGR.Substrate.CanonicalAutonomyControls.identical_normalized_power_succ
#print axioms SixBirdsQGGR.Substrate.CanonicalAutonomyControls.identityDynamics_return
#print axioms SixBirdsQGGR.Substrate.CanonicalAutonomyControls.identicalDynamics_succ
#print axioms SixBirdsQGGR.Substrate.CanonicalAutonomyControls.identicalDynamics_positive
#print axioms SixBirdsQGGR.Substrate.CanonicalAutonomyControls.identicalDynamics_zero
#print axioms SixBirdsQGGR.Substrate.CanonicalAutonomyControls.identity_quantum_factors
#print axioms SixBirdsQGGR.Substrate.CanonicalAutonomyControls.identical_quantum_factors
#print axioms SixBirdsQGGR.Substrate.CanonicalAutonomyControls.identity_geometry_factors
#print axioms SixBirdsQGGR.Substrate.CanonicalAutonomyControls.identical_geometry_factors
#print axioms SixBirdsQGGR.Substrate.CanonicalAutonomyControls.kernel_metric_factors_any_dynamics
