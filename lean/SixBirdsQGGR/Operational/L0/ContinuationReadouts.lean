import SixBirdsQGGR.Operational.L0.ConditionalParents
import SixBirdsQGGR.Operational.L0.FullPackage

/-! Actual continuation flag-event tables, context-specific normalizers and
conditional readouts. They are defined on native behavior before comparison
with a process matrix. Only the nominal sector family has a setting-independent
flag parent and fixed-order conditional-comb interpretation. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.History.ContinuationReadouts
open Process InstrumentTrees Experiments Experiments.Physical TrustedLab

abbrev QueryTable := Nominal.QuantumTable

def weighted (s : State) : QueryTable := fun c P Q w v r o =>
  event (advance s Nominal.flagTree (Nominal.flagLeaf c)) P Q w v r o

def normalizer (s : State) (c : Qubit) (P Q : List Symbol) (r : LocalFrame.Setting) : ℝ :=
  ∑ w : Outcomes P, ∑ v : Outcomes Q, ∑ o : Qubit, weighted s c P Q w v r o

def geometry (s : State) : Qubit → ℝ := fun c => normalizer s c [] [] 0

def quantum (s : State) : QueryTable := fun c P Q w v r o =>
  weighted s c P Q w v r o / normalizer s c P Q r

/-- Independently specified represented queried event, with actual local/final
settings and the selected computational flag, not the global process trace. -/
def processWeighted (W : CMatrix Wire Wire) : QueryTable := fun c P Q w v r o =>
  (bornFinal (wordChoi P w) (wordChoi Q v) (LocalFrame.finalEffect r o) (sectorBlock W c)).re

def processNormalizer (W : CMatrix Wire Wire) (c : Qubit) (P Q : List Symbol) (r : LocalFrame.Setting) : ℝ :=
  ∑ w : Outcomes P, ∑ v : Outcomes Q, ∑ o : Qubit, processWeighted W c P Q w v r o

def processGeometry (W : CMatrix Wire Wire) : Qubit → ℝ := fun c => processNormalizer W c [] [] 0

def processQuantum (W : CMatrix Wire Wire) : QueryTable := fun c P Q w v r o =>
  processWeighted W c P Q w v r o / processNormalizer W c P Q r

theorem weighted_return (s : State) : weighted s = processWeighted (Physical.matrix s) := by
  funext c P Q w v r o
  rw [weighted,event_return,advance_return,Nominal.flag_branch]
  rfl

theorem normalizer_return (s : State) (c : Qubit) (P Q : List Symbol) (r : LocalFrame.Setting) :
    normalizer s c P Q r = processNormalizer (Physical.matrix s) c P Q r := by
  simp only [normalizer,weighted_return,processNormalizer]

theorem geometry_return (s : State) : geometry s = processGeometry (Physical.matrix s) := by
  funext c
  exact normalizer_return s c [] [] 0

theorem quantum_return (s : State) : quantum s = processQuantum (Physical.matrix s) := by
  funext c P Q w v r o
  simp only [quantum,weighted_return,normalizer_return,processQuantum]

theorem process_normalizer_formula (W : CMatrix Wire Wire) (c : Qubit)
    (P Q : List Symbol) (r : LocalFrame.Setting) :
    processNormalizer W c P Q r =
      (bornFinal (∑ w : Outcomes P,wordChoi P w) (∑ v : Outcomes Q,wordChoi Q v) (sectorEffect c) W).re := by
  unfold processNormalizer processWeighted
  simp_rw [← Complex.re_sum,← TrustedFilter.born_sum_final]
  rw [LocalFrame.final_complete]
  simp_rw [← History.Wiring.born_sum_right]
  rw [← TrustedFilter.born_sum_left,bornFinal_sector]
  rfl

theorem normalizer_final_setting_independent (s : State) (c : Qubit) (P Q : List Symbol)
    (r t : LocalFrame.Setting) : normalizer s c P Q r = normalizer s c P Q t := by
  rw [normalizer_return,normalizer_return,process_normalizer_formula,process_normalizer_formula]

theorem normalizer_nonnegative (s : State) (c : Qubit) (P Q : List Symbol) (r : LocalFrame.Setting) :
    0 ≤ normalizer s c P Q r := by
  apply Finset.sum_nonneg
  intro w _
  apply Finset.sum_nonneg
  intro v _
  apply Finset.sum_nonneg
  intro o _
  exact (event_bounds _ _ _ _ _ _ _).1

theorem weighted_le_normalizer (s : State) (c : Qubit) (P Q : List Symbol)
    (w : Outcomes P) (v : Outcomes Q) (r : LocalFrame.Setting) (o : Qubit) :
    weighted s c P Q w v r o ≤ normalizer s c P Q r := by
  have hp (p : Outcomes P × Outcomes Q × Qubit) : 0 ≤ weighted s c P Q p.1 p.2.1 r p.2.2 :=
    (event_bounds _ _ _ _ _ _ _).1
  have h := Finset.single_le_sum (s := Finset.univ) (fun p _ => hp p) (Finset.mem_univ (w,v,o))
  simpa only [Fintype.sum_prod_type,normalizer] using h

theorem conditional_context_law (s : State) (c : Qubit) (P Q : List Symbol) (r : LocalFrame.Setting)
    (hlive : 0 < normalizer s c P Q r) :
    (∑ w : Outcomes P,∑ v : Outcomes Q,∑ o : Qubit,quantum s c P Q w v r o) = 1 ∧
    ∀ w v o,0 ≤ quantum s c P Q w v r o ∧ quantum s c P Q w v r o ≤ 1 := by
  constructor
  · simp only [quantum,← Finset.sum_div]
    exact div_self hlive.ne'
  · intro w v o
    exact ⟨div_nonneg (event_bounds _ _ _ _ _ _ _).1 hlive.le,
      (div_le_one hlive).mpr (weighted_le_normalizer s c P Q w v r o)⟩

theorem zero_context_kept (s : State) (c : Qubit) (P Q : List Symbol) (r : LocalFrame.Setting)
    (hz : normalizer s c P Q r = 0) :
    ∀ w v o, weighted s c P Q w v r o = 0 ∧ quantum s c P Q w v r o = 0 := by
  intro w v o
  have h := weighted_le_normalizer s c P Q w v r o
  rw [hz] at h
  exact ⟨le_antisymm h (event_bounds _ _ _ _ _ _ _).1,by simp [quantum,hz]⟩

theorem nominal_normalizer (n : Nominal.Carrier) (c : Qubit) (P Q : List Symbol) (r : LocalFrame.Setting) :
    normalizer n.val c P Q r = Nominal.geometry n c := by
  rw [normalizer_return,process_normalizer_formula,← Nominal.source_matrix,Preparation.seed]
  rw [bornFinal_sector_switch _ (Nominal.source n).normalized (Nominal.source n).control _ _
    (word_total_tp P) (word_total_tp Q)]
  have h := congrArg Complex.re (Nominal.geometry_source n c)
  simpa only [Complex.ofReal_re] using h.symm

theorem nominal_geometry (n : Nominal.Carrier) : geometry n.val = Nominal.geometry n := by
  funext c
  exact nominal_normalizer n c [] [] 0

theorem nominal_quantum (n : Nominal.Carrier) : quantum n.val = Nominal.quantum n := by
  funext c P Q w v r o
  rw [quantum,nominal_normalizer]
  rfl

theorem weighted_dephase (s : State) : weighted (Nominal.dephasePhysical s) = weighted s := by
  rw [weighted_return,weighted_return,Nominal.dephase_physical_matrix]
  funext c P Q w v r o
  simp only [processWeighted,Recombination.sector_block_dephase]

theorem geometry_dephase (s : State) : geometry (Nominal.dephasePhysical s) = geometry s := by
  funext c
  simp only [geometry,normalizer,weighted_dephase]

theorem quantum_dephase (s : State) : quantum (Nominal.dephasePhysical s) = quantum s := by
  funext c P Q w v r o
  simp only [quantum,normalizer,weighted_dephase]

end SixBirdsQGGR.Operational.History.ContinuationReadouts
