import Lean.Util.CollectAxioms
import SixBirdsQGGR.Substrate.ParentSections
import SixBirdsQGGR.Substrate.SiblingCensus.RetainedPairs
import SixBirdsQGGR.Join.PackageSemantics

/-! SOURCE candidate: selected canonical re-preparation F51 packages on the
whole actual Track A simplex. Design/status/residual meanings were fixed first.
Cross-residual audits explicitly accept established information loss, not zero
residual or commutation. No hardware/D1/physical or full-L5 claim. -/
noncomputable section
open scoped ENNReal
namespace SixBirdsQGGR.Substrate.CanonicalPackages
open Packages

abbrev Preparation := InputFamily.Preparation
abbrev QuantumValue := BornCalculus.M2
abbrev GeometryValue := (Fin 4 → Fin 4 → ℝ≥0∞) × (Fin 4 → ℝ)
abbrev QuantumClaim := Preparation × QuantumValue
abbrev GeometryClaim := Preparation × GeometryValue
abbrev JoinClaim := Sum QuantumClaim GeometryClaim

/-! The entire source preparation and proposed payload remain in every claim. -/
def quantumStatus (a : Fin 2122) (k : QuantumClaim) : Bool := by
  classical
  exact decide (InputFamily.qQ a k.1 = k.2)

def geometryStatus (a : Fin 2122) (k : GeometryClaim) : Bool := by
  classical
  exact decide (InputFamily.qG InputCode.retainedK a k.1 = k.2)

def joinStatus (a : Fin 2122) : JoinClaim → Sum Bool Bool
  | .inl k => .inl (quantumStatus a k)
  | .inr k => .inr (geometryStatus a k)

def claimTag : JoinClaim → Bool
  | .inl _ => false
  | .inr _ => true

def quantumPayload : JoinClaim → Option QuantumClaim
  | .inl k => some k
  | .inr _ => none

def geometryPayload : JoinClaim → Option GeometryClaim
  | .inl _ => none
  | .inr k => some k

def RolePreservation : Prop :=
  (∀ k : QuantumClaim, claimTag (.inl k) = false ∧ quantumPayload (.inl k) = some k) ∧
  (∀ k : GeometryClaim, claimTag (.inr k) = true ∧ geometryPayload (.inr k) = some k)

theorem role_preservation : RolePreservation :=
  ⟨fun _ => ⟨rfl,rfl⟩, fun _ => ⟨rfl,rfl⟩⟩

theorem quantum_status_translation (a : Fin 2122) (k : QuantumClaim) :
    joinStatus a (.inl k) = Sum.inl (quantumStatus a k) := rfl

theorem geometry_status_translation (a : Fin 2122) (k : GeometryClaim) :
    joinStatus a (.inr k) = Sum.inr (geometryStatus a k) := rfl

theorem quantum_status_true_iff (a : Fin 2122) (k : QuantumClaim) :
    quantumStatus a k = true ↔ InputFamily.qQ a k.1 = k.2 := by
  classical
  simp [quantumStatus]

theorem geometry_status_true_iff (a : Fin 2122) (k : GeometryClaim) :
    geometryStatus a k = true ↔ InputFamily.qG InputCode.retainedK a k.1 = k.2 := by
  classical
  simp [geometryStatus]

theorem quantum_status_false_iff (a : Fin 2122) (k : QuantumClaim) :
    quantumStatus a k = false ↔ InputFamily.qQ a k.1 ≠ k.2 := by
  classical
  simp [quantumStatus]

theorem geometry_status_false_iff (a : Fin 2122) (k : GeometryClaim) :
    geometryStatus a k = false ↔ InputFamily.qG InputCode.retainedK a k.1 ≠ k.2 := by
  classical
  simp [geometryStatus]

theorem honest_claims_pass (a : Fin 2122) (p : Preparation) :
    quantumStatus a (p,InputFamily.qQ a p) = true ∧
      geometryStatus a (p,InputFamily.qG InputCode.retainedK a p) = true :=
  ⟨(quantum_status_true_iff a _).mpr rfl, (geometry_status_true_iff a _).mpr rfl⟩

/-- Even reached, well-formed proposed payloads give genuine false claims. -/
theorem reached_false_quantum_claim (a : Fin 2122) :
    ∃ p q : Preparation, quantumStatus a (p,InputFamily.qQ a q) = false := by
  obtain ⟨p,q,_he,hne⟩ := (SiblingCensus.all_retained_opposite_split_pairs a).2
  exact ⟨p,q,(quantum_status_false_iff a _).mpr hne⟩

theorem reached_false_geometry_claim (a : Fin 2122) :
    ∃ p q : Preparation,
      geometryStatus a (p,InputFamily.qG InputCode.retainedK a q) = false := by
  obtain ⟨p,q,_he,hne⟩ := (SiblingCensus.all_retained_opposite_split_pairs a).1
  exact ⟨p,q,(geometry_status_false_iff a _).mpr hne⟩

/-! Bool is the represented preparation-map alphabet, not the D1 monoid. -/
def action (a : Fin 2122) (o : Bool) (p : Preparation) : Preparation :=
  if o then ParentSections.geometryReset p else ParentSections.quantumReset a p

theorem quantum_word (a : Fin 2122) (p : Preparation) :
    runWord (action a) [false] p = ParentSections.quantumReset a p := rfl

theorem geometry_word (a : Fin 2122) (p : Preparation) :
    runWord (action a) [true] p = ParentSections.geometryReset p := rfl

theorem quantum_word_parent_return (a : Fin 2122) (p : Preparation) :
    InputFamily.qQ a (runWord (action a) [false] p) = InputFamily.qQ a p :=
  ParentSections.quantum_reset_readout a p

theorem geometry_word_parent_return (a : Fin 2122) (p : Preparation) :
    InputFamily.qG InputCode.retainedK a (runWord (action a) [true] p) =
      InputFamily.qG InputCode.retainedK a p := ParentSections.retained_geometry_reset_readout a p

theorem quantum_route_status (a : Fin 2122) (p : Preparation) (v : QuantumValue) :
    quantumStatus a (runWord (action a) [false] p,v) = quantumStatus a (p,v) := by
  classical
  simp only [quantumStatus, quantum_word_parent_return]

theorem geometry_route_status (a : Fin 2122) (p : Preparation) (v : GeometryValue) :
    geometryStatus a (runWord (action a) [true] p,v) = geometryStatus a (p,v) := by
  classical
  simp only [geometryStatus, geometry_word_parent_return]

theorem quantum_reset_fiber_constant (a : Fin 2122) (p q : Preparation)
    (h : InputFamily.qQ a p = InputFamily.qQ a q) :
    ParentSections.quantumReset a p = ParentSections.quantumReset a q := by
  rw [ParentSections.quantum_reset_is_section a p, ParentSections.quantum_reset_is_section a q]
  exact congrArg (ParentSections.quantumSection a) (Subtype.ext h)

theorem geometry_reset_fiber_constant (a : Fin 2122) (p q : Preparation)
    (h : InputFamily.qG InputCode.retainedK a p = InputFamily.qG InputCode.retainedK a q) :
    ParentSections.geometryReset p = ParentSections.geometryReset q := by
  rw [ParentSections.geometry_reset_is_section InputCode.retainedK a p,
    ParentSections.geometry_reset_is_section InputCode.retainedK a q]
  exact congrArg (ParentSections.geometrySection InputCode.retainedK a) (Subtype.ext h)

/-- Canonical Q really loses some geometry information, in every retained case. -/
theorem quantum_reset_changes_geometry (a : Fin 2122) :
    ∃ p : Preparation, InputFamily.qG InputCode.retainedK a (ParentSections.quantumReset a p) ≠
      InputFamily.qG InputCode.retainedK a p := by
  obtain ⟨p,q,he,hne⟩ := (SiblingCensus.all_retained_opposite_split_pairs a).1
  have hr := quantum_reset_fiber_constant a p q he
  by_cases hp : InputFamily.qG InputCode.retainedK a (ParentSections.quantumReset a p) =
      InputFamily.qG InputCode.retainedK a p
  · refine ⟨q,?_⟩
    intro hq
    apply hne
    calc
      InputFamily.qG InputCode.retainedK a p =
          InputFamily.qG InputCode.retainedK a (ParentSections.quantumReset a p) := hp.symm
      _ = InputFamily.qG InputCode.retainedK a (ParentSections.quantumReset a q) :=
        congrArg (InputFamily.qG InputCode.retainedK a) hr
      _ = InputFamily.qG InputCode.retainedK a q := hq
  · exact ⟨p,hp⟩

/-- Canonical G really loses some quantum information, in every retained case. -/
theorem geometry_reset_changes_quantum (a : Fin 2122) :
    ∃ p : Preparation, InputFamily.qQ a (ParentSections.geometryReset p) ≠ InputFamily.qQ a p := by
  obtain ⟨p,q,he,hne⟩ := (SiblingCensus.all_retained_opposite_split_pairs a).2
  have hr := geometry_reset_fiber_constant a p q he
  by_cases hp : InputFamily.qQ a (ParentSections.geometryReset p) = InputFamily.qQ a p
  · refine ⟨q,?_⟩
    intro hq
    apply hne
    calc
      InputFamily.qQ a p = InputFamily.qQ a (ParentSections.geometryReset p) := hp.symm
      _ = InputFamily.qQ a (ParentSections.geometryReset q) := congrArg (InputFamily.qQ a) hr
      _ = InputFamily.qQ a q := hq
  · exact ⟨p,hp⟩

/-! Actual typed before/after pairs, with true=returned, false=changed. -/
def geometryResidual (a : Fin 2122) (p : Preparation) : GeometryValue × GeometryValue :=
  (InputFamily.qG InputCode.retainedK a (ParentSections.quantumReset a p),
    InputFamily.qG InputCode.retainedK a p)

def quantumResidual (a : Fin 2122) (p : Preparation) : QuantumValue × QuantumValue :=
  (InputFamily.qQ a (ParentSections.geometryReset p),InputFamily.qQ a p)

def geometryResidualStatus (a : Fin 2122) (p : Preparation) : Bool := by
  classical
  exact decide ((geometryResidual a p).1 = (geometryResidual a p).2)

def quantumResidualStatus (a : Fin 2122) (p : Preparation) : Bool := by
  classical
  exact decide ((quantumResidual a p).1 = (quantumResidual a p).2)

theorem geometry_residual_formula (a : Fin 2122) (p : Preparation) :
    geometryResidual a p =
      ((InputFamily.distance InputCode.retainedK a,
          InputFamily.measure (ParentSections.quantumReset a p)),
        (InputFamily.distance InputCode.retainedK a,InputFamily.measure p)) := rfl

theorem quantum_residual_formula (a : Fin 2122) (p : Preparation) :
    quantumResidual a p =
      (BornCalculus.frameEncoding (InputFamily.frame a) (ParentSections.geometryReset p),
        BornCalculus.frameEncoding (InputFamily.frame a) p) := rfl

theorem geometry_residual_return_iff (a : Fin 2122) (p : Preparation) :
    geometryResidualStatus a p = true ↔
      InputFamily.measure (ParentSections.quantumReset a p) = InputFamily.measure p := by
  classical
  simp [geometryResidualStatus, geometryResidual, InputFamily.qG]

theorem geometry_residual_changed_iff (a : Fin 2122) (p : Preparation) :
    geometryResidualStatus a p = false ↔
      InputFamily.qG InputCode.retainedK a (ParentSections.quantumReset a p) ≠
        InputFamily.qG InputCode.retainedK a p := by
  classical
  simp [geometryResidualStatus, geometryResidual]

theorem quantum_residual_return_iff (a : Fin 2122) (p : Preparation) :
    quantumResidualStatus a p = true ↔
      InputFamily.qQ a (ParentSections.geometryReset p) = InputFamily.qQ a p := by
  classical
  simp [quantumResidualStatus, quantumResidual]

theorem quantum_residual_changed_iff (a : Fin 2122) (p : Preparation) :
    quantumResidualStatus a p = false ↔
      InputFamily.qQ a (ParentSections.geometryReset p) ≠ InputFamily.qQ a p := by
  classical
  simp [quantumResidualStatus, quantumResidual]

theorem both_residuals_have_changed_witnesses (a : Fin 2122) :
    (∃ p : Preparation, geometryResidualStatus a p = false) ∧
      (∃ p : Preparation, quantumResidualStatus a p = false) := by
  obtain ⟨p,hp⟩ := quantum_reset_changes_geometry a
  obtain ⟨q,hq⟩ := geometry_reset_changes_quantum a
  exact ⟨⟨p,(geometry_residual_changed_iff a p).mpr hp⟩,
    ⟨q,(quantum_residual_changed_iff a q).mpr hq⟩⟩

/-- Explicit admissible outcome: correct classification AND established loss.
This does not declare zero residual, universal return, or commutation. -/
def residualAudit (a : Fin 2122) : Bool → Prop
  | false => (∀ p, geometryResidualStatus a p = false ↔
      InputFamily.qG InputCode.retainedK a (ParentSections.quantumReset a p) ≠
        InputFamily.qG InputCode.retainedK a p) ∧
      ∃ p, geometryResidualStatus a p = false
  | true => (∀ p, quantumResidualStatus a p = false ↔
      InputFamily.qQ a (ParentSections.geometryReset p) ≠ InputFamily.qQ a p) ∧
      ∃ p, quantumResidualStatus a p = false

theorem residual_audit_passes (a : Fin 2122) (c : Bool) : residualAudit a c := by
  cases c
  · exact ⟨geometry_residual_changed_iff a,(both_residuals_have_changed_witnesses a).1⟩
  · exact ⟨quantum_residual_changed_iff a,(both_residuals_have_changed_witnesses a).2⟩

def parentFormed (a : Fin 2122) : Prop :=
  (∀ p ∈ ParentSections.quantumFormed a, ParentSections.quantumReset a p = p) ∧
  (∀ p ∈ ParentSections.geometryFormed, ParentSections.geometryReset p = p) ∧
  (∀ p ∈ ParentSections.joinFormed, ParentSections.joinReset a p = p)

theorem parent_formed (a : Fin 2122) : parentFormed a :=
  ⟨ParentSections.quantum_formed_fixed a, ParentSections.geometry_formed_fixed,
    ParentSections.join_formed_fixed a⟩

def laws (a : Fin 2122) :
    F51Data Preparation Preparation Preparation QuantumValue Preparation GeometryValue
      QuantumClaim GeometryClaim JoinClaim Bool Bool (Sum Bool Bool) Bool where
  qU := InputFamily.join a
  interpretA := id
  observeA := InputFamily.qQ a
  interpretB := id
  observeB := InputFamily.qG InputCode.retainedK a
  πA := InputFamily.qQ a
  πB := InputFamily.qG InputCode.retainedK a
  routeUA := ParentSections.quantumReset a
  routeUB := ParentSections.geometryReset
  routeA := id
  routeB := id
  claimA := Sum.inl
  claimB := Sum.inr
  statusA := quantumStatus a
  statusB := geometryStatus a
  statusU := joinStatus a
  translateA := Sum.inl
  translateB := Sum.inr
  parentFormed := parentFormed a
  rolePreserved := RolePreservation
  residualPasses := residualAudit a

theorem laws_squares (a : Fin 2122) : (laws a).Squares :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem laws_routes (a : Fin 2122) : (laws a).Routes :=
  ⟨ParentSections.quantum_reset_readout a, ParentSections.retained_geometry_reset_readout a⟩

theorem laws_statuses (a : Fin 2122) : (laws a).Statuses :=
  ⟨quantum_status_translation a, geometry_status_translation a⟩

theorem laws_exact (a : Fin 2122) : (laws a).Exact :=
  ⟨laws_squares a, parent_formed a, laws_routes a, laws_statuses a,
    role_preservation, residual_audit_passes a⟩

def package (a : Fin 2122) :
    PackageData Preparation Preparation QuantumValue GeometryValue Bool
      QuantumClaim GeometryClaim JoinClaim Bool Bool (Sum Bool Bool) Bool where
  laws := laws a
  liftA := ParentSections.quantumSection a
  liftB := ParentSections.retainedGeometrySection a
  liftR := ParentSections.joinSection a
  formedA := ParentSections.quantumFormed a
  formedB := ParentSections.geometryFormed
  formedR := ParentSections.joinFormed
  action := action a
  routeWordA := [false]
  routeWordB := [true]
  regimeDescription := "Whole Simplex32; actual retained Track A frame/metric+law; selected canonical Q/G re-preparations; tagged equality claims; classified nonzero cross-residuals."
  auditEntries := [1,2]

theorem package_sections (a : Fin 2122) : (package a).Sections :=
  ⟨ParentSections.quantum_section a, ParentSections.retained_geometry_section a,
    ParentSections.join_section a⟩

theorem package_EA (a : Fin 2122) (p : Preparation) :
    (package a).EA p = ParentSections.quantumReset a p := rfl

theorem package_EB (a : Fin 2122) (p : Preparation) :
    (package a).EB p = ParentSections.geometryReset p := rfl

theorem package_ER (a : Fin 2122) (p : Preparation) : (package a).ER p = p := rfl

theorem package_formed (a : Fin 2122) : (package a).Formed :=
  ⟨ParentSections.quantum_formed_fixed a, ParentSections.geometry_formed_fixed,
    ParentSections.join_formed_fixed a⟩

theorem package_protocol_routes (a : Fin 2122) : (package a).ProtocolRoutes :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem original_siblings (a : Fin 2122) :
    SiblingReadouts (InputFamily.qQ a) (InputFamily.qG InputCode.retainedK a) :=
  (siblings_iff_opposite_splits _ _).mpr (SiblingCensus.all_retained_opposite_split_pairs a)

set_option maxRecDepth 16384 in
theorem package_declared (a : Fin 2122) : (package a).Declared := by
  change ("Whole Simplex32; actual retained Track A frame/metric+law; selected canonical Q/G re-preparations; tagged equality claims; classified nonzero cross-residuals." ≠ "" ∧ ([1,2] : List Nat) ≠ [])
  decide

theorem package_common_refinement (a : Fin 2122) :
    CommonRefinement (package a).qA (package a).qB (package a).L :=
  (laws a).commonRefinement_of_squares (laws_squares a)

theorem package_sibling_closures (a : Fin 2122) : (package a).SiblingClosures :=
  ⟨original_siblings a, ⟨(package_sections a).1, (package_sections a).2.1⟩,
    ⟨(package_formed a).1, (package_formed a).2.1⟩,
    package_declared a, package_common_refinement a⟩

theorem package_join (a : Fin 2122) : (package a).PackageJoin :=
  ⟨package_sections a, package_formed a, laws_exact a,
    package_protocol_routes a, package_sibling_closures a⟩

/-- The original comparison readouts return through the actual package join. -/
theorem parent_retention (a : Fin 2122) (p : Preparation) :
    InputFamily.qQ a ((package a).ER p) = InputFamily.qQ a p ∧
      InputFamily.qG InputCode.retainedK a ((package a).ER p) =
        InputFamily.qG InputCode.retainedK a p :=
  (package a).parent_retention (package_join a) p

theorem reconstruction_retention (a : Fin 2122) (p : Preparation) :
    (package a).EA ((package a).ER p) = (package a).EA p ∧
      (package a).EB ((package a).ER p) = (package a).EB p :=
  (package a).parent_reconstruction_retention (package_join a) p

theorem selected_route_returns (a : Fin 2122) (p : Preparation) :
    InputFamily.qQ a (runWord (action a) [false] p) = InputFamily.qQ a p ∧
      InputFamily.qG InputCode.retainedK a (runWord (action a) [true] p) =
        InputFamily.qG InputCode.retainedK a p :=
  (package a).route_parent_returns (package_join a) p

end SixBirdsQGGR.Substrate.CanonicalPackages

#print axioms SixBirdsQGGR.Substrate.CanonicalPackages.reached_false_quantum_claim
#print axioms SixBirdsQGGR.Substrate.CanonicalPackages.reached_false_geometry_claim
#print axioms SixBirdsQGGR.Substrate.CanonicalPackages.quantum_reset_changes_geometry
#print axioms SixBirdsQGGR.Substrate.CanonicalPackages.geometry_reset_changes_quantum
#print axioms SixBirdsQGGR.Substrate.CanonicalPackages.laws_exact
#print axioms SixBirdsQGGR.Substrate.CanonicalPackages.package_join
#print axioms SixBirdsQGGR.Substrate.CanonicalPackages.parent_retention
#print axioms SixBirdsQGGR.Substrate.CanonicalPackages.reconstruction_retention

set_option maxRecDepth 16384
set_option pp.fullNames true
set_option pp.universes true
open Lean in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `SixBirdsQGGR.Substrate.CanonicalPackages do throwError "P906 unexpected main module {env.mainModule}"
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.Substrate.CanonicalPackages.Preparation, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.QuantumValue, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.GeometryValue, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.QuantumClaim, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.GeometryClaim, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.JoinClaim, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.quantumStatus, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.geometryStatus, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.joinStatus, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.claimTag, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.quantumPayload, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.geometryPayload, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.RolePreservation, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.role_preservation, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.quantum_status_translation, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.geometry_status_translation, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.quantum_status_true_iff, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.geometry_status_true_iff, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.quantum_status_false_iff, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.geometry_status_false_iff, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.honest_claims_pass, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.reached_false_quantum_claim, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.reached_false_geometry_claim, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.action, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.quantum_word, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.geometry_word, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.quantum_word_parent_return, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.geometry_word_parent_return, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.quantum_route_status, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.geometry_route_status, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.quantum_reset_fiber_constant, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.geometry_reset_fiber_constant, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.quantum_reset_changes_geometry, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.geometry_reset_changes_quantum, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.geometryResidual, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.quantumResidual, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.geometryResidualStatus, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.quantumResidualStatus, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.geometry_residual_formula, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.quantum_residual_formula, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.geometry_residual_return_iff, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.geometry_residual_changed_iff, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.quantum_residual_return_iff, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.quantum_residual_changed_iff, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.both_residuals_have_changed_witnesses, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.residualAudit, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.residual_audit_passes, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.parentFormed, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.parent_formed, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.laws, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.laws_squares, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.laws_routes, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.laws_statuses, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.laws_exact, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.package, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.package_sections, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.package_EA, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.package_EB, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.package_ER, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.package_formed, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.package_protocol_routes, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.original_siblings, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.package_declared, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.package_common_refinement, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.package_sibling_closures, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.package_join, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.parent_retention, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.reconstruction_retention, "THEOREM"),
    (`SixBirdsQGGR.Substrate.CanonicalPackages.selected_route_returns, "THEOREM")
  ]
  for (n, wanted) in inventory do
    let some info := env.checked.get.find? n | throwError "P906 missing {n}"
    let actual : String := match info with
      | .thmInfo _ => "THEOREM"
      | .defnInfo _ => "DEFINITION"
      | .inductInfo _ => "INDUCTIVE"
      | .ctorInfo _ => "CONSTRUCTOR"
      | _ => "OTHER"
    unless actual == wanted do throwError "P906 wrong kind {n}: {actual}, wanted {wanted}"
    if (env.getModuleIdxFor? n).isSome then throwError "P906 root imported rather than locally constructed {n}"
    if info.isUnsafe || info.isPartial then throwError "P906 unsafe/partial {n}"
    logInfo m!"P906_CHECKED_{actual} {n} : {info.type}"
  let roots := inventory.map Prod.fst
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "P906 missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "P906 unexpected axiom {n}"
  logInfo m!"P906_MAIN_MODULE:{env.mainModule}"
  logInfo m!"P906_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P906_AUDIT:{(Json.mkObj [("status",toJson "PASS"),("roots",toJson roots.size),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"

