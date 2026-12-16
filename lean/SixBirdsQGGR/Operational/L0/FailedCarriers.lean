import SixBirdsQGGR.Operational.L0.ReadoutControls
import SixBirdsQGGR.Operational.HistoryControls

/-! Separate failed finite-table carrier and a nonconstant two-label weak
control. The latter uses actual fixed-|0⟩ sector preparations: both parents
faithfully recover the sector, so their induced closures coincide. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.History.OriginalFailedCarriers
open Process Wiring OriginalReadoutControls Packages Experiments Experiments.Physical

def finiteReading (s : Data) : Fin 4 → ℝ := ![zReadout s,xReadout s,yReadout s,contextReadout s]
def finiteTable (s : Data) (r : Fin 4) (o : Qubit) := if o=0 then finiteReading s r else mass s-finiteReading s r

def FiniteAdmission (s : Data) : Prop := History.Normalized s ∧
  ∀ (r : Fin 4) (o : Qubit),0 ≤ finiteTable s r o ∧ finiteTable s r o ≤ 1

theorem finite_table_complete (s : Data) (r : Fin 4) : (∑ o : Qubit,finiteTable s r o) = mass s := by
  simp [finiteTable,Fin.sum_univ_two]

theorem finite_control_admitted : FiniteAdmission Wiring.finiteControl := by
  obtain ⟨hn,hz,hx,hc⟩ := finite_control_readouts
  have hy : yReadout Wiring.finiteControl = 1/2 := by
    rw [y_readout]
    norm_num [Wiring.finiteControl,mass]
  refine ⟨hn,?_⟩
  intro r o
  have hm : mass Wiring.finiteControl=1 := hn
  fin_cases r <;> fin_cases o <;> norm_num [finiteTable,finiteReading,hz,hx,hy,hc,hm]

theorem finite_matrix_exact : History.matrix Wiring.finiteControl = !![(1 : ℂ),1/4;1/4,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [History.matrix,Wiring.finiteControl]

theorem finite_determinant : (History.matrix Wiring.finiteControl).det = -(1/16 : ℂ) := by
  rw [finite_matrix_exact]
  norm_num [Matrix.det_fin_two]

theorem finite_not_psd : ¬ (History.matrix Wiring.finiteControl).PosSemidef :=
  fun h => finite_control_not_positive ((positive_iff_matrix _).mpr h)

theorem finite_exact_negative_probe :
    response Wiring.finiteControl (fun i => if i=0 then (5/13 : ℂ) else -1) = -(15/676) :=
  rational_native_negative_event

/-- Rejection is by an actual native declared filter word, not only a finite
matrix determinant or a chosen continuous probe direction. -/
theorem finite_rejected_by_actual_word : ∃ P : List TrustedFilter.Symbol,
    History.probability Wiring.finiteControl P (TrustedFilter.selected P) 0 < 0 := by
  obtain ⟨P,hP⟩ := TrustedFilter.nonpositive_candidate_fails_word (History.matrix Wiring.finiteControl)
    (matrix_hermitian _) finite_not_psd
  refine ⟨P,lt_of_not_ge ?_⟩
  intro hp
  apply hP
  rw [← selected_event_return]
  exact Complex.nonneg_iff.mpr ⟨hp,by simp⟩

def AlternativeCarrier := {s : Data // FiniteAdmission s}
def alternativeBadPoint : AlternativeCarrier := ⟨Wiring.finiteControl,finite_control_admitted⟩

/-- The failed carrier cannot have a total density representation preserving
the three required calibrated readouts. It is outside the successful domain. -/
theorem alternative_no_calibrated_representation :
    ¬ ∃ f : AlternativeCarrier → Density Qubit,∀ s : AlternativeCarrier,
      zReadout (fromMatrix (f s).matrix)=zReadout s.val ∧
      xReadout (fromMatrix (f s).matrix)=xReadout s.val ∧
      contextReadout (fromMatrix (f s).matrix)=contextReadout s.val := by
  rintro ⟨f,hf⟩
  obtain ⟨t,ht,hn,hm⟩ := density_has_native_data (f alternativeBadPoint)
  have he : fromMatrix (f alternativeBadPoint).matrix=t := by
    apply matrix_injective
    rw [matrix_from_hermitian _ (f alternativeBadPoint).positive.isHermitian,hm]
  obtain ⟨hz,hx,hc⟩ := hf alternativeBadPoint
  rw [he] at hz hx hc
  have h := tomography_faithful t Wiring.finiteControl hn finite_control_readouts.1 hz hx hc
  exact finite_control_not_positive (h ▸ ht)

def weakSource (c : Qubit) : Nominal.Carrier :=
  Nominal.realize WitnessModel.target WitnessModel.target_normalized (sectorDensity c)
def weakGeometry (c : Qubit) := Nominal.geometry (weakSource c)
def weakQuantum (c : Qubit) := Nominal.quantum (weakSource c)

theorem weak_source_geometry (c d : Qubit) :
    Nominal.geometry (weakSource c) d = if d=c then 1 else 0 := by
  apply Complex.ofReal_injective
  rw [weakSource,Nominal.geometry_realize]
  fin_cases c <;> fin_cases d <;> norm_num [sectorDensity_entry]

theorem weak_geometry_injective : Function.Injective weakGeometry := by
  intro c d h
  by_contra hcd
  have he := congrFun h c
  simp only [weakGeometry,weak_source_geometry,if_pos rfl,if_neg hcd] at he
  norm_num at he

theorem weak_quantum_injective : Function.Injective weakQuantum := by
  intro c d h
  by_contra hcd
  have he := FullParentSections.quantum_controls_support (weakSource c) (weakSource d) h c
  simp only [weak_source_geometry,if_pos rfl,if_neg hcd] at he
  norm_num at he

theorem weak_nonconstant : weakGeometry 0 ≠ weakGeometry 1 ∧ weakQuantum 0 ≠ weakQuantum 1 := by
  constructor
  · intro h
    have he := weak_geometry_injective h
    norm_num at he
  · intro h
    have he := weak_quantum_injective h
    norm_num at he

theorem weak_closures_equivalent : FactorsOnImage weakGeometry weakQuantum ∧ FactorsOnImage weakQuantum weakGeometry := by
  constructor
  · apply (factorsOnImage_iff_fiberConstant _ _).mpr
    intro c d h
    exact congrArg weakQuantum (weak_geometry_injective h)
  · apply (factorsOnImage_iff_fiberConstant _ _).mpr
    intro c d h
    exact congrArg weakGeometry (weak_quantum_injective h)

def weakGeometrySection : ReachedSection weakGeometry where
  lift a := Classical.choose a.property
  section_law a := Classical.choose_spec a.property

def weakQuantumSection : ReachedSection weakQuantum where
  lift a := Classical.choose a.property
  section_law a := Classical.choose_spec a.property

theorem weak_reconstructions_coincide (c : Qubit) :
    weakGeometrySection.reconstruct c = c ∧ weakQuantumSection.reconstruct c = c :=
  ⟨weak_geometry_injective (weakGeometrySection.observe_reconstruct c),
    weak_quantum_injective (weakQuantumSection.observe_reconstruct c)⟩

theorem weak_not_siblings : ¬ SiblingReadouts weakQuantum weakGeometry :=
  fun h => h.1 weak_closures_equivalent.2

end SixBirdsQGGR.Operational.History.OriginalFailedCarriers
