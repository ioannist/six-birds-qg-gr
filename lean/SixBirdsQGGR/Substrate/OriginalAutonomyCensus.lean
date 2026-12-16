import SixBirdsQGGR.Substrate.NatInverseBank0
import SixBirdsQGGR.Substrate.NatInverseBank1
import SixBirdsQGGR.Substrate.NatInverseBank2
import SixBirdsQGGR.Substrate.NatInverseBank3
import SixBirdsQGGR.Substrate.NatInverseBank4
import SixBirdsQGGR.Substrate.NatInverseBank5
import SixBirdsQGGR.Substrate.NatInverseBank6
import SixBirdsQGGR.Substrate.NatInverseBank7
import SixBirdsQGGR.Substrate.QuantumCensusApplicability
import SixBirdsQGGR.Substrate.RationalGeometryReturns
import SixBirdsQGGR.Substrate.CachedGeometryExecutableChecks
import SixBirdsQGGR.Substrate.CanonicalAutonomyControls

/-!
Root original L6 assembly. This Source is not yet executed.

The finite bank below supplies actual raw-kernel matrix inputs for every one
of the 1304 original codes. The original context retains all 2122 selectors,
all natural raw powers, the whole real preparation simplex, separate Born
and full metric-measure readouts, and the fine identity refinement.

The source does not assume a census result or matrix applicability as an input
to its final theorem. Exact finite arithmetic, the actual real return, and the
previously checked quantum and geometry laws must all be imported successfully.
-/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Substrate.OriginalAutonomyContext
open SixBirdsQGGR.Substrate

abbrev Preparation := BornCalculus.Simplex32
abbrev GeometryParent := (Fin 4 → Fin 4 → ENNReal) × (Fin 4 → ℝ)
abbrev advance := TrackAContinuation.retainedDynamics
abbrev quantum (a : Fin 2122) := InputFamily.qQ a
abbrev geometry (a : Fin 2122) := InputFamily.qG InputCode.retainedK a

def QuantumFactors (a : Fin 2122) (m : ℕ) : Prop :=
  ∃ g : Set.range (quantum a) → BornCalculus.M2,
    ∀ p : Preparation, quantum a (advance a m p) = g ⟨quantum a p, p, rfl⟩

def QuantumSplit (a : Fin 2122) (m : ℕ) : Prop :=
  ∃ p q : Preparation, quantum a p = quantum a q ∧
    quantum a (advance a m p) ≠ quantum a (advance a m q)

def GeometryFactors (a : Fin 2122) (m : ℕ) : Prop :=
  ∃ g : Set.range (geometry a) → GeometryParent,
    ∀ p : Preparation, geometry a (advance a m p) = g ⟨geometry a p, p, rfl⟩

def GeometrySplit (a : Fin 2122) (m : ℕ) : Prop :=
  ∃ p q : Preparation, geometry a p = geometry a q ∧
    geometry a (advance a m p) ≠ geometry a (advance a m q)

def FineAutonomous (a : Fin 2122) (m : ℕ) : Prop :=
  ∃ g : Set.range (InputFamily.join a) → Preparation,
    ∀ p : Preparation, InputFamily.join a (advance a m p) =
      g ⟨InputFamily.join a p, p, rfl⟩

/-- The two previously separate lanes use the identical original constructor. -/
theorem geometry_dynamics_return (a : Fin 2122) (m : ℕ) (p : Preparation) :
    CanonicalGeometrySupport.advance a m p = advance a m p := rfl

theorem selector_return (a : Fin 2122) :
    QuantumCensusApplicability.selectorCode a = CanonicalGeometrySupport.caseIndex a := rfl

theorem literal_update_return (a : Fin 2122) (m : ℕ) (p : Preparation) :
    (advance a m p).val = BornCalculus.normalizedKernel32
      (InputCode.retainedK a ^ m) p :=
  TrackAContinuation.retainedDynamics_return a m p

/-- Whole real preparations, using the very table held in the Prepared value.
The rational table is returned to the actual real normalized raw power. -/
theorem prepared_future_return (a : Fin 2122) (m : ℕ)
    (prepared : CachedGeometryClassifier.Prepared)
    (hprepared : prepared = CachedGeometryClassifier.prepare a m)
    (p : Preparation) :
    InputFamily.measure (advance a m p) =
      RationalGeometryReturns.tableFuture
        (CachedGeometryClassifier.readTable prepared.tableCache) p := by
  subst prepared
  rw [CachedGeometryClassifier.prepare_table_return]
  exact RationalGeometryReturns.actual_future_return a m p

/-- Same full Option Certificate, including all point/half indices. -/
theorem prepared_classifier_return (a : Fin 2122) (m : ℕ)
    (prepared : CachedGeometryClassifier.Prepared)
    (hprepared : prepared = CachedGeometryClassifier.prepare a m) :
    prepared.result = RationalGeometryClassifier.classifyInput a m := by
  subst prepared
  exact CachedGeometryClassifier.cachedClassifyInput_eq a m

theorem prepared_certificate_return (a : Fin 2122) (m : ℕ)
    (prepared : CachedGeometryClassifier.Prepared)
    (hprepared : prepared = CachedGeometryClassifier.prepare a m)
    (d : RationalGeometryClassifier.Certificate) (h : prepared.result = some d) :
    RationalGeometryReturns.CertificateReturn a m d := by
  rw [prepared_classifier_return a m prepared hprepared] at h
  exact RationalGeometryReturns.computed_certificate_sound a m d h

/-- Output evidence is constructed from this Prepared object's computed tag.
No factor or split proof is an input, and no independent classifier is queried. -/
def deliverPrepared (a : Fin 2122) (m : ℕ)
    (prepared : CachedGeometryClassifier.Prepared)
    (hprepared : prepared = CachedGeometryClassifier.prepare a m) :
    RationalGeometryReturns.DeliveryFor (geometry a)
      (fun p => geometry a (advance a m p)) := by
  have hresult := prepared_classifier_return a m prepared hprepared
  cases h : prepared.result with
  | none =>
    have ht := RationalGeometryClassifier.classifyInput_total a m
    rw [← hresult, h] at ht
    simp at ht
  | some d =>
    have hd : RationalGeometryClassifier.classifyInput a m = some d :=
      hresult.symm.trans h
    exact RationalGeometryReturns.deliverOutput a m d hd

/-- All 2,122 ORIGINAL selectors, every natural raw power, full qG parent.
The disjunction is obtained by the proved finite classifier, not target EM. -/
theorem all_original_geometry_factor_or_split (a : Fin 2122) (m : ℕ) :
    GeometryFactors a m ∨ GeometrySplit a m := by
  cases deliverPrepared a m (CachedGeometryClassifier.prepare a m) rfl with
  | factor g returns => exact Or.inl ⟨g, returns⟩
  | split p q he hn => exact Or.inr ⟨p, q, he, hn⟩

theorem original_fine_autonomous (a : Fin 2122) (m : ℕ) : FineAutonomous a m :=
  ⟨fun y => advance a m y.val, fun _ => rfl⟩

theorem original_zero_power_controls (a : Fin 2122) :
    QuantumFactors a 0 ∧ GeometryFactors a 0 := by
  constructor
  · exact QuantumCensusApplicability.zero_power_factors a
  · exact CanonicalGeometrySupport.zero_power_full_parent_factors a

/-- Matrix-only input predicate. It contains no autonomy/factor/split target. -/
def QuantumMatrixInput (k : Fin 1304) : Prop :=
  (QuantumCensusApplicability.rawKernel k).det ≠ 0 ∧
    (∀ i, 0 < QuantumCensusApplicability.rawKernel k i i) ∧
    (∃ i j, i ≠ j ∧ 0 < QuantumCensusApplicability.rawKernel k i j)

theorem selected_original_quantum_positive (a : Fin 2122)
    (h : QuantumMatrixInput (QuantumCensusApplicability.selectorCode a)) (m : ℕ) :
    QuantumSplit a (m + 1) ∧ ¬ QuantumFactors a (m + 1) := by
  exact ⟨QuantumCensusApplicability.selected_all_positive_qQ_split a _ rfl
      h.1 h.2.1 h.2.2 m,
    QuantumCensusApplicability.selected_all_positive_qQ_no_factor a _ rfl
      h.1 h.2.1 h.2.2 m⟩

/-- A final original-context return for any ACTUALLY COVERED selector.
All matrix applicability remains explicit; in particular, no 0–77 compatibility
or 223–1303 applicability is inferred from historical acceptance counts. -/
theorem original_context_return (a : Fin 2122) (m : ℕ)
    (h : QuantumMatrixInput (QuantumCensusApplicability.selectorCode a)) :
    (QuantumFactors a m ∨ QuantumSplit a m) ∧
      (GeometryFactors a m ∨ GeometrySplit a m) ∧ FineAutonomous a m := by
  refine ⟨?_, all_original_geometry_factor_or_split a m, original_fine_autonomous a m⟩
  cases m with
  | zero => exact Or.inl (original_zero_power_controls a).1
  | succ n => exact Or.inr (selected_original_quantum_positive a h n).1

/-- Uniform selector assembly: the only unpopulated premise is the finite
all-code matrix theorem. This conditional theorem is not full L6 completion. -/
theorem original_bank_return
    (inputs : ∀ k : Fin 1304, QuantumMatrixInput k)
    (a : Fin 2122) (m : ℕ) :
    (QuantumFactors a m ∨ QuantumSplit a m) ∧
      (GeometryFactors a m ∨ GeometrySplit a m) ∧ FineAutonomous a m :=
  original_context_return a m (inputs (QuantumCensusApplicability.selectorCode a))

/-- The prescribed metric-only control for the actual retained dynamics. -/
theorem original_metric_only_control {Y : Type*} (a : Fin 2122) (m : ℕ)
    (parent : Preparation → Y) :
    ∃ g : Set.range parent → (Fin 4 → Fin 4 → ENNReal),
      ∀ p : Preparation, (geometry a (advance a m p)).1 = g ⟨parent p, p, rfl⟩ :=
  CanonicalAutonomyControls.kernel_metric_factors_any_dynamics
    InputCode.retainedK a (advance a m) parent

end SixBirdsQGGR.Substrate.OriginalAutonomyContext

#print axioms SixBirdsQGGR.Substrate.OriginalAutonomyContext.geometry_dynamics_return
#print axioms SixBirdsQGGR.Substrate.OriginalAutonomyContext.selector_return
#print axioms SixBirdsQGGR.Substrate.OriginalAutonomyContext.literal_update_return
#print axioms SixBirdsQGGR.Substrate.OriginalAutonomyContext.prepared_future_return
#print axioms SixBirdsQGGR.Substrate.OriginalAutonomyContext.prepared_classifier_return
#print axioms SixBirdsQGGR.Substrate.OriginalAutonomyContext.prepared_certificate_return
#print axioms SixBirdsQGGR.Substrate.OriginalAutonomyContext.deliverPrepared
#print axioms SixBirdsQGGR.Substrate.OriginalAutonomyContext.all_original_geometry_factor_or_split
#print axioms SixBirdsQGGR.Substrate.OriginalAutonomyContext.original_fine_autonomous
#print axioms SixBirdsQGGR.Substrate.OriginalAutonomyContext.original_zero_power_controls
#print axioms SixBirdsQGGR.Substrate.OriginalAutonomyContext.selected_original_quantum_positive
#print axioms SixBirdsQGGR.Substrate.OriginalAutonomyContext.original_context_return
#print axioms SixBirdsQGGR.Substrate.OriginalAutonomyContext.original_bank_return
#print axioms SixBirdsQGGR.Substrate.OriginalAutonomyContext.original_metric_only_control

namespace SixBirdsQGGR.Substrate.NatInverseBankReturn
theorem complete_bank_matrix_inputs (k : Fin 1304) :
    CompleteBankConstruction.MatrixInput k := by
  let p : Fin 8 × Fin 163 := finProdFinEquiv.symm k
  have he : finProdFinEquiv p = k := (finProdFinEquiv : Fin 8 × Fin 163 ≃ Fin 1304).apply_symm_apply k
  rw [← he]
  rcases p with ⟨b, r⟩
  fin_cases b
  · exact NatInverseBank0.bank_inputs r
  · exact NatInverseBank1.bank_inputs r
  · exact NatInverseBank2.bank_inputs r
  · exact NatInverseBank3.bank_inputs r
  · exact NatInverseBank4.bank_inputs r
  · exact NatInverseBank5.bank_inputs r
  · exact NatInverseBank6.bank_inputs r
  · exact NatInverseBank7.bank_inputs r
end SixBirdsQGGR.Substrate.NatInverseBankReturn
#print axioms SixBirdsQGGR.Substrate.NatInverseBankReturn.complete_bank_matrix_inputs

namespace SixBirdsQGGR.Substrate.OriginalAutonomyContext

/-- All original raw codes, with the actual real matrix predicate. -/
theorem all_original_matrix_inputs (k : Fin 1304) : QuantumMatrixInput k :=
  NatInverseBankReturn.complete_bank_matrix_inputs k

/-- Every original quantum frame splits at every strictly positive raw power. -/
theorem all_original_quantum_positive (a : Fin 2122) (m : ℕ) :
    QuantumSplit a (m + 1) ∧ ¬ QuantumFactors a (m + 1) :=
  selected_original_quantum_positive a
    (all_original_matrix_inputs (QuantumCensusApplicability.selectorCode a)) m

/-- Original L6 on its complete original carrier, with no bank premise. -/
theorem all_original_census_return (a : Fin 2122) (m : ℕ) :
    (QuantumFactors a m ∨ QuantumSplit a m) ∧
      (GeometryFactors a m ∨ GeometrySplit a m) ∧ FineAutonomous a m :=
  original_bank_return all_original_matrix_inputs a m

end SixBirdsQGGR.Substrate.OriginalAutonomyContext

#print axioms SixBirdsQGGR.Substrate.OriginalAutonomyContext.all_original_matrix_inputs
#print axioms SixBirdsQGGR.Substrate.OriginalAutonomyContext.all_original_quantum_positive
#print axioms SixBirdsQGGR.Substrate.OriginalAutonomyContext.all_original_census_return
