import SixBirdsQGGR.Verdict.CoherentJournal.CoherentJournalQuantumReturn

/-! The frozen package, literal projector menu, and both original represented
shadow predicates on the same coherent native word. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open scoped BigOperators ComplexOrder Matrix

namespace SixBirdsQGGR.Verdict.CoherentJournal
open Matrix Process Mediation ConcreteSemantics Packages

private def reachedInverse {A B : Type*} {f : A → B} (b : Set.range f) : A :=
  Classical.choose b.property

private theorem reachedInverse_section {A B : Type*} {f : A → B} (b : Set.range f) :
    f (reachedInverse b) = b.val :=
  Classical.choose_spec b.property

private theorem reachedInverse_point {A B : Type*} {f : A → B}
    (h : Function.Injective f) (a : A) :
    reachedInverse (⟨f a, a, rfl⟩ : Set.range f) = a :=
  h (reachedInverse_section ⟨f a, a, rfl⟩)

private theorem represented_injective (m : Model) : Function.Injective (represented m) :=
  Subtype.val_injective

/-- A matching package with the two actual parent sections and the
original comparison. The reached stability is proved separately. -/
private def parentPackage (m : Model) : Package m where
  laws := {
    qU := represented m, interpretA := id, observeA := quantum m,
    interpretB := id, observeB := geometry m,
    πA := quantumObject m, πB := geometryObject m,
    routeUA := dephaseObject m, routeUB := dephaseObject m,
    routeA := id, routeB := id, claimA := Sum.inl, claimB := Sum.inr,
    statusA := quantumAnswer, statusB := geometryAnswer m, statusU := claimAnswer m,
    translateA := fun f => f ∘ quantum m, translateB := fun f => f ∘ geometry m,
    parentFormed := (∀ j ∈ formedA m, reachedInverse (⟨quantum m j,j,rfl⟩ : Set.range (quantum m)) = j) ∧
      (∀ j ∈ formedB m, reachedInverse (⟨geometry m j,j,rfl⟩ : Set.range (geometry m)) = j),
    rolePreserved := Function.Injective (Sum.inl : QuantumQuestion → Claim m) ∧
      Function.Injective (Sum.inr : GeometryQuestion m → Claim m) ∧
      (∀ a b, (Sum.inl a : Claim m) ≠ Sum.inr b),
    residualPasses := fun _ : Unit => ∀ j,
      quantumObject m (dephaseObject m j.val) = quantum m j ∧
      geometryObject m (dephaseObject m j.val) = geometry m j }
  liftA := reachedInverse
  liftB := reachedInverse
  liftR := reachedInverse
  formedA := formedA m
  formedB := formedB m
  formedR := Set.univ
  action := fun _ => id
  routeWordA := [()]
  routeWordB := [()]
  regimeDescription := "Coherent sixteen-population native journal with fixed ready state and target"
  auditEntries := [modelSize m]

private theorem parentPackage_lawful (m : Model) (hq : Function.Injective (quantum m))
    (hg : Function.Injective (geometry m)) (hcmp : ∀ j : State m, comparison m j = j.val) :
    BaseLawful m (parentPackage m) := by
  have hA (j : State m) (_ : j ∈ formedA m) : (parentPackage m).EA j = j :=
    reachedInverse_point hq j
  have hB (j : State m) (_ : j ∈ formedB m) : (parentPackage m).EB j = j :=
    reachedInverse_point hg j
  have hR (j : State m) : (parentPackage m).ER j = j :=
    reachedInverse_point (represented_injective m) j
  have hMatch : Matching m (parentPackage m) := by
    refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
    exact fun j => (hcmp j).symm
  have hExact : (parentPackage m).laws.Exact := by
    refine ⟨⟨fun _ => rfl,fun _ => rfl⟩,⟨⟨hA,hB⟩,
      ⟨quantumObject_dephaseObject m,geometryObject_dephaseObject m⟩,
      ⟨fun _ => rfl,fun _ => rfl⟩,
      ⟨Sum.inl_injective,Sum.inr_injective,by intro a b h; cases h⟩,?_⟩⟩
    intro u j
    exact ⟨quantumObject_dephaseObject m j.val, geometryObject_dephaseObject m j.val⟩
  refine ⟨hMatch, ⟨reachedInverse_section,reachedInverse_section,reachedInverse_section⟩,
    ⟨hA,hB,fun j _ => hR j⟩, hExact, ⟨hcmp,hcmp⟩, ?_, ?_⟩
  · refine ⟨?_, List.cons_ne_nil _ _⟩
    change ("Coherent sixteen-population native journal with fixed ready state and target" : String) ≠ ""
    decide
  · intro j
    rw [hR]
    exact ⟨rfl,rfl⟩

section JournalModel
variable (control : Density Qubit) (target : {v : Qubit → ℂ // Normalized v})
  (force : ForceSource) (spectral : SpectralSource) (temporal : TemporalSource)

local notation "JModel" => representedModel control target force spectral temporal

theorem journal_comparison_identity
    (hcontrol : diagonalControl control.matrix = control.matrix) (j : State JModel) :
    comparison JModel j = j.val := by
  obtain ⟨_,_,hW⟩ := model_cut control target force spectral temporal j
  apply Prod.ext
  · change nativeOrderPinch JModel j.val.1 = j.val.1
    ext ⟨a,g⟩ ⟨b,h⟩
    rw [nativeOrderPinch_entry]
    simp [mediatorOrderLabel, representedModel, core16]
  · change dephase j.val.2 = j.val.2
    rw [hW, dephase_switch, hcontrol]

def menuReadout (j : State JModel) : Fin (JModel).menu.length → ℝ :=
  fun i => queryValue JModel ((JModel).menu.get i) j

private def menuIndex (i : Fin (JModel).menu.length) : Fin 16 :=
  Fin.cast (by simp [representedModel]) i

private theorem menu_value (j : State JModel) (i : Fin (JModel).menu.length) :
    menuReadout control target force spectral temporal j i =
      (∑ a : Matter, j.val.1 (a, menuIndex control target force spectral temporal i)
        (a, menuIndex control target force spectral temporal i)).re := by
  let k := menuIndex control target force spectral temporal i
  let X : CMatrix (Matter × Fin 16) (Matter × Fin 16) := j.val.1
  change queryValue JModel ((List.ofFn (fun n : Fin 16 => Query.native
    (Matrix.diagonal fun p : Matter × Fin 16 => if p.2 = n then 1 else 0))).get i) j = _
  rw [List.get_ofFn]
  change ((Matrix.diagonal (fun p : Matter × Fin 16 => if p.2 = k then 1 else 0) *
    X).trace).re = (∑ a : Matter, X (a,k) (a,k)).re
  simp [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Fintype.sum_prod_type,
    Finset.sum_ite_eq', ite_mul]

theorem journal_menu_injective :
    Function.Injective (menuReadout control target force spectral temporal) := by
  intro j k h
  obtain ⟨R,hR,hW⟩ := model_cut control target force spectral temporal j
  obtain ⟨S,hS,hW'⟩ := model_cut control target force spectral temporal k
  have hp : population (journalDensity R).matrix = population (journalDensity S).matrix := by
    funext l
    let i : Fin (JModel).menu.length := Fin.cast (by simp [representedModel]) (labelLayout.symm l)
    have hi : menuIndex control target force spectral temporal i = labelLayout.symm l :=
      Fin.ext rfl
    have hl := congrFun h i
    rw [menu_value, menu_value, hi, hR, hS] at hl
    change (∑ a : Matter, (journalDensity R).matrix (a,labelLayout (labelLayout.symm l))
      (a,labelLayout (labelLayout.symm l))).re =
      (∑ a : Matter, (journalDensity S).matrix (a,labelLayout (labelLayout.symm l))
        (a,labelLayout (labelLayout.symm l))).re at hl
    rw [labelLayout.apply_symm_apply] at hl
    exact hl
  have hrs := reached_inputs_of_equal_populations R S hp
  exact Subtype.ext (Prod.ext (by rw [hR, hS, hrs]) (hW.trans hW'.symm))

theorem journal_recognition :
    RecognizesQuantum JModel ∧ RecognizesGeometry JModel ∧ PreparationReturn JModel := by
  let readout := menuReadout control target force spectral temporal
  have hinj := journal_menu_injective control target force spectral temporal
  refine ⟨⟨Function.extend readout (quantum JModel) (fun _ => (0,0,0)), ?_⟩,
    ⟨Function.extend readout (geometry JModel) (fun _ => (.inl (fun _ => 0),0,0,0)), ?_⟩, ?_⟩
  · exact hinj.extend_apply _ _
  · exact hinj.extend_apply _ _
  · rintro ⟨_,⟨p,rfl⟩⟩
    exact ⟨p,rfl⟩

theorem journal_shadow_predicates (hcontrol : diagonalControl control.matrix = control.matrix) :
    ShadowQPredicate JModel ∧ ShadowGPredicate JModel := by
  have hcut := model_cut control target force spectral temporal
  have hq := represented_quantum_injective JModel labelLayout _ hcut
  have hg := represented_geometry_injective JModel labelLayout rfl _ hcut
  have hl : ∃ d : Package JModel, BaseLawful JModel d :=
    ⟨parentPackage JModel, parentPackage_lawful JModel hq hg
      (journal_comparison_identity control target force spectral temporal hcontrol)⟩
  obtain ⟨hrq,hrg,hrp⟩ := journal_recognition control target force spectral temporal
  exact ⟨
    ⟨(factorsOnImage_iff_fiberConstant _ _).mpr (fun _ _ h => congrArg _ (hq h)), hl,
      journal_model_original_quantum_dynamics control target force spectral temporal, hrq,hrg,hrp⟩,
    ⟨(factorsOnImage_iff_fiberConstant _ _).mpr (fun _ _ h => congrArg _ (hg h)), hl,
      journal_model_original_dynamics control target force spectral temporal, hrq,hrg,hrp⟩⟩

#print axioms journal_comparison_identity
#print axioms journal_menu_injective
#print axioms journal_recognition
#print axioms journal_shadow_predicates

end JournalModel

theorem mixed_control_journal_shadow_predicates (target : {v : Qubit → ℂ // Normalized v})
    (force : ForceSource) (spectral : SpectralSource) (temporal : TemporalSource) :
    let m := representedModel Classification.mixedEnvironment target force spectral temporal
    ShadowQPredicate m ∧ ShadowGPredicate m := by
  apply journal_shadow_predicates
  ext i j
  by_cases h : i = j
  · simp [diagonalControl, h]
  · simp [diagonalControl, Classification.mixedEnvironment, Matrix.smul_apply, h]

#print axioms mixed_control_journal_shadow_predicates

end SixBirdsQGGR.Verdict.CoherentJournal
