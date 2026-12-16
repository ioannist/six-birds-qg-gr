import SixBirdsQGGR.Process.RetainedEscapes

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.CausalCompletion.EscapeAssembly
open Operational Operational.Experiments Operational.TrustedLab Operational.History.Output
open DescriptorDevice LocalOperation

/-- The actual original word/report descriptor is the same full CP element as
X. This compares signatures, not effects, and retains its original report type. -/
theorem original_flip_descriptor :
    (wordInstrument [.flip]).operation (0,()) = flipInstrument.operation () := by
  apply Subtype.ext
  change wordChoi [.flip] (0,()) = Controls.flipHistory.signature.val
  rw [singleton_choi,flip_choi,Controls.flipHistory,ofFamily_choi]
  rfl

theorem original_flip_history_signature :
    (ProtocolTransport.wordHistory [.flip] (0,())).signature = Controls.flipHistory.signature := by
  apply Subtype.ext
  rw [ProtocolTransport.wordHistory_signature]
  exact congrArg Subtype.val original_flip_descriptor

/-- The nominal quantum operation on the original declared subsystem is the
actual original word CP map, including arbitrary complementary memory blocks. -/
theorem original_flip_advertised_output :
    (AssignedPorts.withMemory (E:=Qubit) (ProtocolTransport.wordHistory [.flip] (0,()))).output fallback.matrix =
      advertisedFlipOutput := by
  unfold advertisedFlipOutput
  ext ⟨o,e⟩ ⟨p,f⟩
  rw [AssignedPorts.memory_output_entry,AssignedPorts.memory_output_entry]
  exact congrArg (fun X : CMatrix Qubit Qubit => X o p)
    ((signature_eq_iff_output _ _).mp original_flip_history_signature (AssignedPorts.block fallback.matrix e f))

theorem original_flip_call (p : DescriptorDevice.Source) :
    callA (prepare p true) (wordInstrument [.flip]) (0,()) =
      some (1,afterA p true ((wordInstrument [.flip]).operation (0,()))) := by
  rw [AB_first_input,original_flip_descriptor,flip_first_one]

theorem original_flip_not_calibrated (p : DescriptorDevice.Source) :
    (afterA p true ((wordInstrument [.flip]).operation (0,()))).finalState.matrix ≠
      (AssignedPorts.withMemory (E:=Qubit) (ProtocolTransport.wordHistory [.flip] (0,()))).output fallback.matrix := by
  rw [original_flip_advertised_output,original_flip_descriptor]
  exact actual_flip_not_calibrated p

theorem original_flip_zero_descriptor : ((wordInstrument [.flip]).operation (1,())).val = 0 := by
  change wordChoi [.flip] (1,()) = 0
  rw [singleton_choi]
  ext ⟨a,x⟩ ⟨b,y⟩
  norm_num [choi,sourceChoi_entry,kraus,padded]

theorem original_flip_zero_first (p : DescriptorDevice.Source) :
    first p ((wordInstrument [.flip]).operation (1,())) = 0 := by
  rw [first,original_flip_zero_descriptor]
  change (Matrix.trace (labTest 0 identityChoi * labAB p.target)).re = 0
  have hz : labTest (0 : Choi) identityChoi = 0 := by
    ext i j
    simp [labTest]
  rw [hz,Matrix.zero_mul,Matrix.trace_zero]
  rfl

/-- The original zero report remains a declared output of the actual input
transition. It is not removed to obtain the live Unit-labelled diagnostic. -/
theorem original_flip_zero_call (p : DescriptorDevice.Source) :
    callA (prepare p true) (wordInstrument [.flip]) (1,()) =
      some (0,afterA p true ((wordInstrument [.flip]).operation (1,()))) := by
  rw [AB_first_input,original_flip_zero_first]

theorem original_flip_zero_words (p : Preparation) (Q : List Symbol) (v : Outcomes Q) :
    executeWords p [.flip] Q (1,()) v = 0 := by
  rw [executeWords_process]
  have hz : wordChoi [.flip] (1,()) = 0 := original_flip_zero_descriptor
  rw [hz]
  ext f g
  simp [processOutput,labTest]

theorem original_flip_zero_tree (p : Preparation) (Q : List Symbol) (v : Outcomes Q)
    (T : InstrumentTrees.Protocol) (l : InstrumentTrees.Leaves T) :
    executeActualTree p [.flip] Q (1,()) v T l = 0 := by
  rw [executeActualTree_return,executeTree,original_flip_zero_words]
  simp [treeLeaf,evolve_return,krausMap]

/-- The exact original setting and both original reports witness the failed
calibration, with the zero report retained throughout all later final trees. -/
theorem reference_original_calibration :
    callA (prepare referenceSource true) (wordInstrument [.flip]) (0,()) =
      some (1,afterA referenceSource true ((wordInstrument [.flip]).operation (0,()))) ∧
    (afterA referenceSource true ((wordInstrument [.flip]).operation (0,()))).finalState.matrix ≠
      (AssignedPorts.withMemory (E:=Qubit) (ProtocolTransport.wordHistory [.flip] (0,()))).output fallback.matrix ∧
    callA (prepare referenceSource true) (wordInstrument [.flip]) (1,()) =
      some (0,afterA referenceSource true ((wordInstrument [.flip]).operation (1,()))) :=
  ⟨original_flip_call referenceSource,original_flip_not_calibrated referenceSource,
    original_flip_zero_call referenceSource⟩

end SixBirdsQGGR.Process.CausalCompletion.EscapeAssembly
