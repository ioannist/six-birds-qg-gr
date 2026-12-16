import SixBirdsQGGR.Operational.NominalPreparation

/-! Native parent readouts on full nominal states. Geometry is the actual
identity-lab computational flag probability. Quantum statistics first measure
that flag and divide actual subsequent calibrated event masses by its source
probability, with zero convention at absent flags. Their matrix identifications
and faithful quantum readout are proved; no parent matrix is a readout field. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Operational.Experiments.Physical.Nominal
open Process InstrumentTrees

def geometry (n : Carrier) (c : Qubit) : ℝ := protocol n [] [] () () .discard 0 .sector c

theorem geometry_return (n : Carrier) (c : Qubit) : (geometry n c : ℂ) = sectorWeight (matrix n.val) c := by
  rw [geometry,protocol_return]
  have hi : TrustedLab.wordChoi [] () = identityChoi := identityChoi_is_identity_channel.symm
  rw [hi]
  have he : History.Wiring.readingEffect .sector c = (sectorDensity c).matrix := History.Protocols.sector_target c
  rw [he]
  change bornFinal identityChoi identityChoi (flaggedEffect 1 c) (matrix n.val) = _
  rw [flagged_identity_is_sector,← source_matrix]
  exact identity_labs_sector_readout _ (source n).normalized (source n).control c

theorem geometry_source (n : Carrier) (c : Qubit) : (geometry n c : ℂ) = (source n).control.matrix c c := by
  rw [geometry_return,← source_matrix,Preparation.seed,sectorWeight_switch _ (source n).normalized]

theorem geometry_realize (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ) (ρ : Density Qubit) (c : Qubit) :
    (geometry (realize ψ hψ ρ) c : ℂ) = ρ.matrix c c := by
  rw [geometry_return,realize_matrix,sectorWeight_switch ψ hψ]

theorem geometry_nonnegative (n : Carrier) (c : Qubit) : 0 ≤ geometry n c := by
  have h : 0 ≤ (source n).control.matrix c c := (source n).control.positive.diag_nonneg
  rw [← geometry_source] at h
  exact_mod_cast h

theorem geometry_total (n : Carrier) : (∑ c : Qubit, geometry n c) = 1 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum]
  simp_rw [geometry_source]
  exact (source n).control.trace_one

theorem sector_protocol_return (n : Carrier) (P Q : List TrustedLab.Symbol)
    (w : TrustedLab.Outcomes P) (v : TrustedLab.Outcomes Q) (c : Qubit) :
    (protocol n P Q w v .discard 0 .sector c : ℂ) =
      bornFinal (TrustedLab.wordChoi P w) (TrustedLab.wordChoi Q v) (sectorEffect c) (matrix n.val) := by
  rw [protocol_return]
  have he : History.Wiring.readingEffect .sector c = (sectorDensity c).matrix := History.Protocols.sector_target c
  rw [he]
  change bornFinal _ _ (flaggedEffect 1 c) _ = _
  rw [flagged_identity_is_sector]

/-- Nonselective local instruments only: no conditioning on lab outcomes. -/
theorem native_sector_marginal (n : Carrier) (P Q : List TrustedLab.Symbol) (c : Qubit) :
    (∑ w : TrustedLab.Outcomes P, ∑ v : TrustedLab.Outcomes Q,
      protocol n P Q w v .discard 0 .sector c) = geometry n c := by
  apply Complex.ofReal_injective
  simp_rw [Complex.ofReal_sum,sector_protocol_return,← History.Wiring.born_sum_right]
  rw [← TrustedFilter.born_sum_left,← source_matrix,geometry_source]
  exact bornFinal_sector_switch _ (source n).normalized (source n).control _ _
    (TrustedLab.word_total_tp P) (TrustedLab.word_total_tp Q) c

def flagTree : Protocol := InstrumentBranchObservability.computationalTree
def flagLeaf (c : Qubit) : Leaves flagTree := ⟨c,()⟩

theorem flag_branch (W : CMatrix Wire Wire) (c : Qubit) :
    InstrumentTrees.branch flagTree (flagLeaf c) W = sectorBlock W c := by
  change InstrumentTrees.branch (.step FinalOperations.computationalInstrument (fun _ => .stop)) ⟨c,()⟩ W = _
  rw [branch_step,branch_stop]
  exact FinalOperations.computational_branch W c

abbrev QuantumTable := (c : Qubit) → (P Q : List TrustedLab.Symbol) →
  TrustedLab.Outcomes P → TrustedLab.Outcomes Q → LocalFrame.Setting → Qubit → ℝ

def quantum (n : Carrier) : QuantumTable := fun c P Q w v r o =>
  event (advance n.val flagTree (flagLeaf c)) P Q w v r o / geometry n c

def quantumMatrix (n : Carrier) (c : Qubit) : CMatrix Wire Wire := conditionalComb (matrix n.val) c

theorem quantum_matrix_positive (n : Carrier) (c : Qubit) : (quantumMatrix n c).PosSemidef := by
  rw [quantumMatrix,← source_matrix]
  exact conditionalComb_positive _ (source n).normalized (source n).control.matrix c

theorem quantum_return (n : Carrier) (c : Qubit) (P Q : List TrustedLab.Symbol)
    (w : TrustedLab.Outcomes P) (v : TrustedLab.Outcomes Q) (r : LocalFrame.Setting) (o : Qubit) :
    quantum n c P Q w v r o = (bornFinal (TrustedLab.wordChoi P w) (TrustedLab.wordChoi Q v)
      (LocalFrame.finalEffect r o) (quantumMatrix n c)).re := by
  rw [quantum,event_return,advance_return,flag_branch]
  by_cases hz : geometry n c = 0
  · have hc : sectorWeight (matrix n.val) c = 0 := by rw [← geometry_return,hz]; rfl
    simp [quantumMatrix,conditionalComb_zero_weight _ _ hc,hz,bornFinal]
  · have hc : sectorWeight (matrix n.val) c ≠ 0 := by
      rw [← geometry_return]
      exact_mod_cast hz
    rw [quantumMatrix,conditionalComb,if_neg hc,bornFinal_smul_process,← geometry_return,
      ← Complex.ofReal_inv]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring

theorem absent_flag_zero_matrix (n : Carrier) (c : Qubit) (h : geometry n c = 0) :
    matrix (advance n.val flagTree (flagLeaf c)) = 0 := by
  rw [advance_return,flag_branch,← source_matrix,Preparation.seed,sectorBlock_switch,
    ← geometry_source,h]
  simp

theorem quantum_zero (n : Carrier) (c : Qubit) (h : geometry n c = 0) :
    ∀ P Q w v r o, quantum n c P Q w v r o = 0 := by
  intro P Q w v r o
  simp [quantum,h]

theorem quantum_eq_iff (n m : Carrier) : quantum n = quantum m ↔ quantumMatrix n = quantumMatrix m := by
  constructor
  · intro h
    funext c
    apply (TomographyFaithful.selected_real_iff _ _ (quantum_matrix_positive n c)
      (quantum_matrix_positive m c)).mp
    intro r
    have he := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun h c)
      [.tomography r.1]) [.tomography r.2.1]) (0,())) (0,())) r.2.2) 0
    simp only [quantum_return,TrustedLab.singleton_choi,TrustedLab.tomography_choi] at he
    exact he
  · intro h
    funext c P Q w v r o
    rw [quantum_return,quantum_return,congrFun h c]

theorem quantum_original_conditioned_return (n : Carrier) (c : Qubit) (hc : geometry n c ≠ 0)
    (M N : Choi) (H : CMatrix Qubit Qubit) :
    bornFinal M N (flaggedEffect H c) (matrix n.val) / (geometry n c : ℂ) =
      bornFinal M N (flaggedEffect H c) (quantumMatrix n c) := by
  rw [geometry_return,quantumMatrix,← source_matrix]
  apply conditioned_born_division _ (source n).normalized
  rw [← geometry_source]
  exact_mod_cast hc

theorem original_conditioned_protocol (n : Carrier) (c : Qubit) (hc : geometry n c ≠ 0)
    (P Q : List TrustedLab.Symbol) (w : TrustedLab.Outcomes P) (v : TrustedLab.Outcomes Q)
    (r : History.Protocols.TargetSetting) (f : Qubit) :
    (protocol n P Q w v r f .sector c : ℂ) / (geometry n c : ℂ) =
      bornFinal (TrustedLab.wordChoi P w) (TrustedLab.wordChoi Q v)
        (flaggedEffect (History.Protocols.targetEffect r f) c) (quantumMatrix n c) := by
  rw [protocol_return]
  have he : History.Wiring.readingEffect .sector c = (sectorDensity c).matrix := History.Protocols.sector_target c
  rw [he]
  exact quantum_original_conditioned_return n c hc _ _ _

end SixBirdsQGGR.Operational.Experiments.Physical.Nominal
