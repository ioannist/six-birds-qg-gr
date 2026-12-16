import SixBirdsQGGR.Process.SingleSectorReturns
import SixBirdsQGGR.Process.InstrumentGraftControls

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.SingleAlphabet
open SingleSectorControls Operational.Experiments.Physical Operational.Experiments.Physical.Nominal
open Operational.History.Output InstrumentTrees

/-- The literal one-element control/report alphabet, explicitly equivalent to
all active qubit flags in the chosen sector. -/
def activeEquiv (c:Qubit) : Unit ≃ {d:Qubit // d=c} where
 toFun _ := ⟨c,rfl⟩
 invFun _ := ()
 left_inv := by intro u; cases u; rfl
 right_inv := by rintro ⟨d,hd⟩; subst d; rfl

def unitControl : Density Unit where
 matrix := 1
 positive := Matrix.PosSemidef.one
 trace_one := by simp [Matrix.trace]

def embedControl (c:Qubit) : CMatrix Qubit Unit := fun d _=>if d=c then 1 else 0

theorem embed_isometry (c:Qubit) : IsEncoding (embedControl c) := by
 ext u v
 cases u;cases v
 simp [IsEncoding,embedControl,Matrix.mul_apply,Matrix.conjTranspose_apply]

theorem encoded_unit_control (c:Qubit) :
 (unitControl.encode (embedControl c) (embed_isometry c)).matrix=(sectorDensity c).matrix := by
 ext i j
 simp [Density.encode,unitControl,embedControl,sectorDensity_entry,Matrix.mul_apply,
  Matrix.conjTranspose_apply,Matrix.one_apply,ite_and]
 split_ifs <;> simp_all

def unitGamma (ψ:Qubit→ℂ) (c:Qubit) : CMatrix Wire Unit := gamma ψ*embedControl c

/-- Actual Unit-carrier source, then isometrically interpreted on original wires. -/
def unitProcess (ψ:Qubit→ℂ) (c:Qubit) : CMatrix Wire Wire :=
 unitGamma ψ c*unitControl.matrix*(unitGamma ψ c).conjTranspose

theorem unit_process_return (ψ:Qubit→ℂ) (c:Qubit) :
 unitProcess ψ c=switch ψ (sectorDensity c).matrix := by
 rw [←encoded_unit_control c]
 simp only [unitProcess,unitGamma,switch,Density.encode,Matrix.conjTranspose_mul,Matrix.mul_assoc]

def unitNative (ψ:Qubit→ℂ) (hψ:Normalized ψ) (c:Qubit) : Carrier :=
 realize ψ hψ (unitControl.encode (embedControl c) (embed_isometry c))

theorem unit_native_return (ψ:Qubit→ℂ) (hψ:Normalized ψ) (c:Qubit) :
 unitNative ψ hψ c=native ψ hψ c := by
 apply Subtype.ext
 apply matrix_injective
 rw [unitNative,realize_matrix,native_matrix,encoded_unit_control]

theorem unit_full_native_event (ψ:Qubit→ℂ) (hψ:Normalized ψ) (c:Qubit)
 (P Q:List Operational.TrustedLab.Symbol) (w:Operational.TrustedLab.Outcomes P)
 (v:Operational.TrustedLab.Outcomes Q) (r:LocalFrame.Setting) (o:Qubit) :
 event (unitNative ψ hψ c).val P Q w v r o=event (native ψ hψ c).val P Q w v r o := by
 rw [unit_native_return]

/-- All original reports, including the absent zero report, are grouped.
No report is selected, removed or normalized by its probability. -/
def collapseFlag (_:Qubit) : Unit := ()

def oneLabelTree : Protocol := channelProtocol (channel flagTree)
def oneLabelLeaf (_:Unit) : Leaves oneLabelTree := ⟨⟨0,by decide⟩,()⟩

def one_label_equiv : Unit ≃ Leaves oneLabelTree where
 toFun := oneLabelLeaf
 invFun _ := ()
 left_inv := by intro u; cases u; rfl
 right_inv := by rintro ⟨i,u⟩; fin_cases i; cases u; rfl

theorem one_label_card : Fintype.card (Leaves oneLabelTree)=1 := by
 exact (Fintype.card_congr one_label_equiv.symm).trans (by decide)

theorem collapse_surjective : Function.Surjective collapseFlag := by
 intro u
 cases u
 exact ⟨0,rfl⟩

theorem one_label_complete :
 (∑l:Leaves oneLabelTree,∑r:Hidden oneLabelTree l,
  (operator oneLabelTree l r).conjTranspose*operator oneLabelTree l r)=1 := complete _

theorem one_label_branch (W:CMatrix Wire Wire) (u:Unit) :
 InstrumentTrees.branch oneLabelTree (oneLabelLeaf u) W=dephase W := by
 unfold oneLabelTree oneLabelLeaf channelProtocol
 rw [branch_step,branch_stop]
 change FinalOperations.apply (channel flagTree).operator W=dephase W
 rw [total_channel]
 exact computational_tree_total W

theorem one_label_all_reports (W:CMatrix Wire Wire) (u:Unit) :
 InstrumentTrees.branch oneLabelTree (oneLabelLeaf u) W=
  ∑d:Qubit,InstrumentTrees.branch flagTree (flagLeaf d) W := by
 rw [one_label_branch]
 simp_rw [flag_branch]
 rw [←FinalOperations.computational_total,←FinalOperations.Instrument.forget]
 simp_rw [FinalOperations.computational_branch]
 rfl

/-- Full-state complete behavior equivalence on the reached Unit-source carrier. -/
theorem one_label_native_identity (ψ:Qubit→ℂ) (hψ:Normalized ψ) (c:Qubit) (u:Unit) :
 advance (unitNative ψ hψ c).val oneLabelTree (oneLabelLeaf u)=(unitNative ψ hψ c).val := by
 apply matrix_injective
 rw [advance_return,one_label_branch,unit_native_return,native_matrix,sector_fixed]

theorem retained_original_zero_report (ψ:Qubit→ℂ) (hψ:Normalized ψ) (c d:Qubit) (hd:d≠c) :
 matrix (advance (unitNative ψ hψ c).val flagTree (flagLeaf d))=0 := by
 rw [unit_native_return]
 exact native_absent_state_zero ψ hψ c d hd

/-- On weight one, qQ is the full native event table of the Unit carrier. -/
theorem quantum_full_event (ψ:Qubit→ℂ) (hψ:Normalized ψ) (c:Qubit)
 (P Q:List Operational.TrustedLab.Symbol) (w:Operational.TrustedLab.Outcomes P)
 (v:Operational.TrustedLab.Outcomes Q) (r:LocalFrame.Setting) (o:Qubit) :
 quantum (unitNative ψ hψ c) c P Q w v r o=event (unitNative ψ hψ c).val P Q w v r o := by
 rw [unit_native_return,quantum,native_live_state,native_geometry_live,div_one]

/-- A carrier with actual native states, not duplicated target/source codes. -/
def Carrier (c:Qubit) := {n:Nominal.Carrier // ∃(ψ:Qubit→ℂ)(hψ:Normalized ψ),n=unitNative ψ hψ c}

def qQ (c:Qubit) (n:Carrier c) : QuantumTable := quantum n.val

def nativeState (c:Qubit) (n:Carrier c) : State := n.val.val

theorem quantum_parent_faithful (c:Qubit) (n m:Carrier c) (he:qQ c n=qQ c m) :
 nativeState c n=nativeState c m := by
 obtain ⟨ψ,hψ,hn⟩:=n.property
 obtain ⟨χ,hχ,hm⟩:=m.property
 apply matrix_injective
 have hM := congrFun ((quantum_eq_iff n.val m.val).mp he) c
 change quantumMatrix n.val c=quantumMatrix m.val c at hM
 rw [hn,hm,unit_native_return,unit_native_return,native_quantum_matrix,native_quantum_matrix,
  if_pos rfl,if_pos rfl] at hM
 simpa only [nativeState,hn,hm,unit_native_return,native_matrix] using hM

theorem every_physical_observable_factors {α:Type} (c:Qubit) (f:State→α) :
 Packages.FactorsOnImage (qQ c) (fun n=>f (nativeState c n)) := by
 apply (Packages.factorsOnImage_iff_fiberConstant _ _).mpr
 intro n m he
 exact congrArg f (quantum_parent_faithful c n m he)

theorem no_strict_beyond_quantum_parent {α:Type} (c:Qubit) (f:State→α) :
 ¬Packages.SplitPair (qQ c) (fun n=>f (nativeState c n)) :=
 (Packages.factorsOnImage_iff_no_split _ _).mp (every_physical_observable_factors c f)


abbrev SingleQuantumTable := Unit → (P Q:List Operational.TrustedLab.Symbol) →
 Operational.TrustedLab.Outcomes P → Operational.TrustedLab.Outcomes Q → LocalFrame.Setting → Qubit → ℝ

def singleQ (c:Qubit) (n:Carrier c) : SingleQuantumTable := fun _=>quantum n.val c

theorem single_quantum_event (c:Qubit) (n:Carrier c) (u:Unit)
 (P Q:List Operational.TrustedLab.Symbol) (w:Operational.TrustedLab.Outcomes P)
 (v:Operational.TrustedLab.Outcomes Q) (r:LocalFrame.Setting) (o:Qubit) :
 singleQ c n u P Q w v r o=event (nativeState c n) P Q w v r o := by
 obtain ⟨ψ,hψ,hn⟩:=n.property
 change quantum n.val c P Q w v r o=event n.val.val P Q w v r o
 rw [hn,quantum_full_event]

theorem literal_quantum_faithful (c:Qubit) (n m:Carrier c) (he:singleQ c n=singleQ c m) :
 nativeState c n=nativeState c m := by
 apply (events_faithful _ _).mp
 intro P Q w v r o
 have hh:=congrArg (fun T:SingleQuantumTable=>T () P Q w v r o) he
 simpa only [single_quantum_event] using hh

theorem every_observable_factors_literal_parent {α:Type} (c:Qubit) (f:State→α) :
 Packages.FactorsOnImage (singleQ c) (fun n=>f (nativeState c n)) := by
 apply (Packages.factorsOnImage_iff_fiberConstant _ _).mpr
 intro n m he
 exact congrArg f (literal_quantum_faithful c n m he)

theorem no_strict_literal_alphabet {α:Type} (c:Qubit) (f:State→α) :
 ¬Packages.SplitPair (singleQ c) (fun n=>f (nativeState c n)) :=
 (Packages.factorsOnImage_iff_no_split _ _).mp (every_observable_factors_literal_parent c f)


def singleGeometry (c:Qubit) (n:Carrier c) (_:Unit) : ℝ := ∑d:Qubit,geometry n.val d

theorem literal_geometry_one (c:Qubit) (n:Carrier c) (u:Unit) : singleGeometry c n u=1 := geometry_total _

theorem literal_native_complete_behavior (ψ:Qubit→ℂ) (hψ:Normalized ψ) (c:Qubit) (u:Unit)
 (P Q:List Operational.TrustedLab.Symbol) (w:Operational.TrustedLab.Outcomes P)
 (v:Operational.TrustedLab.Outcomes Q) (r:LocalFrame.Setting) (o:Qubit) :
 event (advance (unitNative ψ hψ c).val oneLabelTree (oneLabelLeaf u)) P Q w v r o=
 event (unitNative ψ hψ c).val P Q w v r o := by rw [one_label_native_identity]

theorem literal_full_cp_behavior {J R:Type} [Fintype J] [Fintype R]
 (ψ:Qubit→ℂ) (hψ:Normalized ψ) (c:Qubit) (u:Unit) (M N:Choi) (K:R→CMatrix J Final) :
 krausMap K (processOutput M N (matrix (advance (unitNative ψ hψ c).val oneLabelTree (oneLabelLeaf u))))=
 krausMap K (processOutput M N (matrix (unitNative ψ hψ c).val)) := by rw [one_label_native_identity]

end SixBirdsQGGR.Process.SingleAlphabet
