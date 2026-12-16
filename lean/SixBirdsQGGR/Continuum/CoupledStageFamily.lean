import SixBirdsQGGR.Continuum.ActualCorrelatedPayload
import SixBirdsQGGR.Continuum.D3AnalyticJets
import SixBirdsQGGR.Stage2.NativeD3Bridge

/-! SOURCE ONLY. A fixed-interior, correlated growing family and an actual
finite-prefix extension theorem. These prospective imports require Root's
checked owning-parent qualification. No original C1 admission or physical-norm
identification is asserted. Coordinates are z=(target p,control q); the ORIGINAL
NativeD3Bridge consequently returns D3.fullState q p, not D3.fullState p q. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker Topology

namespace SixBirdsQGGR.Continuum.CoupledStageFamily

abbrev Parameter := D3CountingMatter.Parameter

/-- Globally affine; no continuity of the total `safe` function is assumed. -/
def affineControl (q : ℝ) : CMatrix Process.Qubit Process.Qubit :=
  Matrix.diagonal (fun i => if i = 0 then (q : ℂ) else 1-q)

theorem affineControl_continuous : Continuous affineControl := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  dsimp only [affineControl]
  simp only [Matrix.diagonal_apply]
  split_ifs <;> fun_prop

theorem affineControl_eq_qubit (q : ℝ) (hq : 0 ≤ q ∧ q ≤ 1) :
    affineControl q = (D3CountingMatter.qubit q).matrix := by
  change Matrix.diagonal (fun i : Process.Qubit => if i = 0 then (q : ℂ) else 1-q) =
    Matrix.diagonal (fun i => (D3CountingMatter.weight q i : ℂ))
  congr 1
  funext i
  dsimp only [D3CountingMatter.weight]
  rw [D3CountingMatter.safe_eq hq]
  fin_cases i <;> simp

theorem control0_continuous :
    Continuous (fun A : ActualCorrelatedStages.SourceMatrices => ActualCorrelatedStages.control 0 (A 0)) := by
  change Continuous (fun A : ActualCorrelatedStages.SourceMatrices =>
    fun i j : Process.Qubit => ∑ r : ActualCorrelatedStages.Spectator 0, A 0 (i,r) (j,r))
  fun_prop

/-- Admission for THIS declared family is given independently by actual PSD,
trace, marginal and affine control constraints, not by a decoder's image. -/
def jointSet (delta : ℝ) : Set (Parameter × ActualCorrelatedStages.SourceMatrices) :=
  {x | x.1 ∈ D3AnalyticJets.box delta ∧ x.2 ∈ ActualCorrelatedStages.compatible ∧
    ActualCorrelatedStages.control 0 (x.2 0) = affineControl x.1.2}

theorem jointSet_closed (delta : ℝ) : IsClosed (jointSet delta) := by
  change IsClosed ({x : Parameter × ActualCorrelatedStages.SourceMatrices |
      x.1 ∈ D3AnalyticJets.box delta} ∩
    ({x : Parameter × ActualCorrelatedStages.SourceMatrices |
      x.2 ∈ ActualCorrelatedStages.compatible} ∩
    {x : Parameter × ActualCorrelatedStages.SourceMatrices |
      ActualCorrelatedStages.control 0 (x.2 0) = affineControl x.1.2}))
  exact ((D3AnalyticJets.box_compact delta).isClosed.preimage continuous_fst).inter
    ((ActualCorrelatedStages.compatible_closed.preimage continuous_snd).inter
      (isClosed_eq (control0_continuous.comp continuous_snd)
        (affineControl_continuous.comp continuous_fst.snd)))

theorem jointSet_compact (delta : ℝ) : IsCompact (jointSet delta) :=
  ((D3AnalyticJets.box_compact delta).prod ActualCorrelatedStages.compatible_compact).of_isClosed_subset
    (jointSet_closed delta) (fun _ hx => ⟨hx.1,hx.2.1⟩)

abbrev Joint (delta : ℝ) := {x : Parameter × ActualCorrelatedStages.SourceMatrices // x ∈ jointSet delta}

instance jointCompactSpace (delta : ℝ) : CompactSpace (Joint delta) :=
  isCompact_iff_compactSpace.mp (jointSet_compact delta)

def parameter {delta : ℝ} (x : Joint delta) : D3AnalyticJets.Point delta := ⟨x.val.1,x.property.1⟩

/-- Explicit orientation: original control first, original target second. -/
def swappedPoint {delta : ℝ} (z : D3AnalyticJets.Point delta) : D3AnalyticJets.Point delta :=
  ⟨(z.val.2,z.val.1),z.property.2,z.property.1⟩

theorem swappedPoint_continuous (delta : ℝ) :
    Continuous (swappedPoint (delta := delta)) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.snd.prodMk continuous_subtype_val.fst

def chart {delta : ℝ} (hd : 0 < delta) (z : D3AnalyticJets.Point delta) : Stage2.NativeD3Bridge.Chart :=
  ⟨(swappedPoint z).val,D3AnalyticJets.point_chart hd (swappedPoint z)⟩

theorem control_at_every_stage {delta : ℝ} (x : Joint delta) (n : ℕ) :
    ActualCorrelatedStages.control n (x.val.2 n) = affineControl x.val.1.2 :=
  (ActualCorrelatedStages.control_eq_initial x.val.2 x.property.2.1 n).trans x.property.2.2

theorem original_control_return {delta : ℝ} (hd : 0 < delta)
    (x : Joint delta) (n : ℕ) :
    ActualCorrelatedStages.control n (x.val.2 n) = (D3CountingMatter.qubit x.val.1.2).matrix := by
  rw [control_at_every_stage]
  exact affineControl_eq_qubit _
    ⟨(D3AnalyticJets.point_chart hd (parameter x)).2.2.1.le,
      (D3AnalyticJets.point_chart hd (parameter x)).2.2.2.le⟩

theorem chart_control {delta : ℝ} (hd : 0 < delta) (z : D3AnalyticJets.Point delta) :
    (Stage2.NativeD3Bridge.control (chart hd z)).matrix = affineControl z.val.2 := by
  calc
    (Stage2.NativeD3Bridge.control (chart hd z)).matrix = Process.C1FiniteFamily.controlReadout (Stage2.NativeD3Bridge.nativeMatrix (chart hd z)) :=
      (Stage2.NativeD3Bridge.native_control _).symm
    _ = (D3CountingMatter.qubit z.val.2).matrix := Stage2.NativeD3Bridge.native_control_eq_geometric_qubit _
    _ = affineControl z.val.2 := (affineControl_eq_qubit _
      ⟨(D3AnalyticJets.point_chart hd z).2.2.1.le,(D3AnalyticJets.point_chart hd z).2.2.2.le⟩).symm

/-- Every actual finite-stage physical matrix, with correlated spectators. -/
def physical {delta : ℝ} (x : Joint delta) (n : ℕ) :=
  ActualCorrelatedStages.encoded n (Stage2.NativeD3Bridge.target x.val.1.1) (x.val.2 n)

theorem physical_positive {delta : ℝ} (x : Joint delta) (n : ℕ) :
    (physical x n).PosSemidef :=
  ActualCorrelatedStages.encoded_positive n _ _ (x.property.2.1.1 n).1

theorem physical_trace_one {delta : ℝ} (x : Joint delta) (n : ℕ) :
    Matrix.trace (physical x n) = 1 :=
  (ActualCorrelatedStages.encoded_trace n _ (Stage2.NativeD3Bridge.target_normalized _) _).trans (x.property.2.1.1 n).2

def returnedNative {delta : ℝ} (x : Joint delta) (n : ℕ) : CMatrix Process.Wire Process.Wire :=
  (4 : ℂ) • partialTraceRight (physical x n)

/-- Same original switch, full matrix equality, with its trace-four convention. -/
theorem native_dictionary {delta : ℝ} (hd : 0 < delta) (x : Joint delta) (n : ℕ) :
    returnedNative x n = Stage2.NativeD3Bridge.nativeMatrix (chart hd (parameter x)) := by
  change (4 : ℂ) • partialTraceRight
    (ActualCorrelatedStages.encoded n (Stage2.NativeD3Bridge.target x.val.1.1) (x.val.2 n)) = _
  rw [ActualCorrelatedStages.original_switch_return,control_at_every_stage]
  change Process.switch (Stage2.NativeD3Bridge.target (parameter x).val.1)
    (affineControl (parameter x).val.2) = _
  rw [← chart_control hd (parameter x)]
  rfl

theorem both_parent_return {delta : ℝ} (hd : 0 < delta) (x : Joint delta) (n : ℕ) :
    Process.sectorWeight (returnedNative x n) =
      (fun c => if c = 0 then (x.val.1.2 : ℂ) else 1-x.val.1.2) ∧
    Process.conditionalComb (returnedNative x n) = Process.branch (Stage2.NativeD3Bridge.target x.val.1.1) := by
  rw [native_dictionary hd]
  exact ⟨funext (Stage2.NativeD3Bridge.native_geometry _),funext (Stage2.NativeD3Bridge.native_conditional _)⟩

/-- The original full D3 state is returned by its actual branch-0 adapter.
The order q,p is forced by the already established native dictionary. -/
theorem d3_full_state_return {delta : ℝ} (hd : 0 < delta) (x : Joint delta) (n : ℕ) :
    Stage2.NativeD3Bridge.fullAdapter (returnedNative x n) =
      (D3CountingMatter.fullState x.val.1.2 x.val.1.1).matrix := by
  rw [native_dictionary hd]
  exact Stage2.NativeD3Bridge.fullAdapter_native _

theorem every_physical_operator_return {delta : ℝ} (x : Joint delta) (n : ℕ)
    (T : CMatrix (Process.Wire × ActualCorrelatedStages.Spectator n) (Process.Wire × ActualCorrelatedStages.Spectator n)) :
    Matrix.trace (T * physical x n) =
      Matrix.trace (((Process.encoding (Stage2.NativeD3Bridge.target x.val.1.1) ⊗ₖ
        (1 : CMatrix (ActualCorrelatedStages.Spectator n) (ActualCorrelatedStages.Spectator n)))ᴴ * T *
        (Process.encoding (Stage2.NativeD3Bridge.target x.val.1.1) ⊗ₖ
        (1 : CMatrix (ActualCorrelatedStages.Spectator n) (ActualCorrelatedStages.Spectator n)))) * x.val.2 n) :=
  ActualCorrelatedStages.every_growing_operator_return n _ _ T

theorem physical_compression {delta : ℝ} (x : Joint delta) (n : ℕ) :
    (Process.encoding (Stage2.NativeD3Bridge.target x.val.1.1) ⊗ₖ
      (1 : CMatrix (ActualCorrelatedStages.Spectator n) (ActualCorrelatedStages.Spectator n)))ᴴ *
      physical x n *
      (Process.encoding (Stage2.NativeD3Bridge.target x.val.1.1) ⊗ₖ
      (1 : CMatrix (ActualCorrelatedStages.Spectator n) (ActualCorrelatedStages.Spectator n))) =
      x.val.2 n :=
  ActualCorrelatedStages.encoded_compression n _ (Stage2.NativeD3Bridge.target_normalized _) _

/-- This is a nominal source at each stage, not the endpoint of an arbitrary
update history. Only here is the complete context normalizer flag mass. -/
def nominal {delta : ℝ} (x : Joint delta) (n : ℕ) :=
  ActualCorrelatedStages.retainedNominal n (Stage2.NativeD3Bridge.target x.val.1.1) (Stage2.NativeD3Bridge.target_normalized _) x.val.2 x.property.2.1

theorem nominal_matrix_return {delta : ℝ} (x : Joint delta) (n : ℕ) :
    Operational.Experiments.Physical.matrix (nominal x n).val = returnedNative x n :=
  ActualCorrelatedStages.retainedNominal_matrix n _ _ _ _

theorem nominal_geometry_return {delta : ℝ} (x : Joint delta) (n : ℕ) (c : Process.Qubit) :
    (Operational.Experiments.Physical.Nominal.geometry (nominal x n) c : ℂ) =
      if c = 0 then (x.val.1.2 : ℂ) else 1-x.val.1.2 := by
  have h := ActualCorrelatedStages.retainedNominal_geometry n
    (Stage2.NativeD3Bridge.target x.val.1.1) (Stage2.NativeD3Bridge.target_normalized _)
    x.val.2 x.property.2.1 c
  change (Operational.Experiments.Physical.Nominal.geometry (nominal x n) c : ℂ) =
    ActualCorrelatedStages.control n (x.val.2 n) c c at h
  rw [control_at_every_stage] at h
  simpa only [affineControl,Matrix.diagonal_apply_eq] using h

theorem flag_floor {delta : ℝ} (x : Joint delta) (n : ℕ) (c : Process.Qubit) :
    delta ≤ (ActualCorrelatedStages.control n (x.val.2 n) c c).re := by
  rw [control_at_every_stage]
  dsimp only [affineControl]
  simp only [Matrix.diagonal_apply_eq]
  fin_cases c
  · simpa using x.property.1.2.1
  · have h := x.property.1.2.2
    simp only [Fin.mk_eq_zero,Nat.one_ne_zero,if_false,Complex.sub_re,
      Complex.one_re,Complex.ofReal_re]
    linarith

theorem all_nominal_queries_return {delta : ℝ} (hd : 0 < delta) (x : Joint delta) (n : ℕ)
    (c : Process.Qubit) (P Q : List Operational.TrustedLab.Symbol)
    (w : Operational.TrustedLab.Outcomes P) (v : Operational.TrustedLab.Outcomes Q)
    (r : Process.LocalFrame.Setting) (o : Process.Qubit) :
    Operational.Experiments.Physical.Nominal.quantum (nominal x n) c P Q w v r o =
      (Process.bornFinal (Operational.TrustedLab.wordChoi P w)
        (Operational.TrustedLab.wordChoi Q v) (Process.LocalFrame.finalEffect r o)
        (Process.branch (Stage2.NativeD3Bridge.target x.val.1.1) c)).re := by
  have h := ActualCorrelatedStages.retainedNominal_all_queries n (Stage2.NativeD3Bridge.target x.val.1.1)
    (Stage2.NativeD3Bridge.target_normalized _) x.val.2 x.property.2.1 c P Q w v r o
  change Operational.Experiments.Physical.Nominal.quantum (nominal x n) c P Q w v r o =
    (Process.bornFinal _ _ _ (Process.conditionalComb (returnedNative x n) c)).re at h
  rw [(both_parent_return hd x n).2] at h
  exact h

theorem nominal_normalizer_return {delta : ℝ} (x : Joint delta) (n : ℕ)
    (c : Process.Qubit) (P Q : List Operational.TrustedLab.Symbol)
    (r : Process.LocalFrame.Setting) :
    Operational.History.ContinuationReadouts.normalizer (nominal x n).val c P Q r =
      Operational.Experiments.Physical.Nominal.geometry (nominal x n) c :=
  ActualCorrelatedStages.retainedNominal_context_normalizer n _ _ _ _ c P Q r

/-- A nonempty joint fiber for EVERY interior parameter, not just a single
chosen product point. This seed is used only to prove nonemptiness. The
admitted carrier remains all compatible correlated families. -/
def seedDensity (q : ℝ) (n : ℕ) : Density (ActualCorrelatedStages.Source n) :=
  Nat.rec (motive := fun n => Density (ActualCorrelatedStages.Source n))
    ((D3CountingMatter.qubit q).tensor ActualCorrelatedStages.unitDensity)
    (fun n d => ActualCorrelatedStages.appendNoise n d) n

theorem seed_compatible (q : ℝ) :
    (fun n => (seedDensity q n).matrix) ∈ ActualCorrelatedStages.compatible :=
  ⟨fun n => ActualCorrelatedStages.density_mem _,fun n => ActualCorrelatedStages.appendNoise_restrict n _⟩

theorem seed_control (q : ℝ) :
    ActualCorrelatedStages.control 0 (seedDensity q 0).matrix = (D3CountingMatter.qubit q).matrix := by
  ext i j
  change (∑ u : Unit, (D3CountingMatter.qubit q).matrix i j *
    (1 : CMatrix Unit Unit) u u) = (D3CountingMatter.qubit q).matrix i j
  simp only [Fintype.sum_unique,Matrix.one_apply,if_pos rfl,if_true,mul_one]

theorem every_parameter_admitted {delta : ℝ} (hd : 0 < delta) (z : D3AnalyticJets.Point delta) :
    ∃ x : Joint delta, x.val.1 = z.val := by
  refine ⟨⟨(z.val,fun n => (seedDensity z.val.2 n).matrix),
    z.property,seed_compatible _,?_⟩,rfl⟩
  exact (seed_control _).trans (affineControl_eq_qubit _
    ⟨(D3AnalyticJets.point_chart hd z).2.2.1.le,(D3AnalyticJets.point_chart hd z).2.2.2.le⟩).symm

theorem joint_nonempty (delta : ℝ) (hd : 0 < delta) (hu : delta ≤ 1/2) :
    Nonempty (Joint delta) := by
  obtain ⟨z,hz⟩ := D3AnalyticJets.box_nonempty delta hu
  obtain ⟨x,_⟩ := every_parameter_admitted hd ⟨z,hz⟩
  exact ⟨x⟩

/-! Finite admission uses actual matrices and their equations, before any
extension is constructed. The extension is a proved surjectivity theorem. -/
abbrev PrefixMatrices (N : ℕ) :=
  (i : Fin (N+1)) → CMatrix (ActualCorrelatedStages.Source i.val) (ActualCorrelatedStages.Source i.val)

def lawfulPrefix (N : ℕ) (B : PrefixMatrices N) : Prop :=
  (∀ i, B i ∈ ActualCorrelatedStages.states (ActualCorrelatedStages.Source i.val)) ∧
    ∀ i : Fin N, ActualCorrelatedStages.restrict i.val (B ⟨i.val+1,by omega⟩) = B ⟨i.val,by omega⟩

def finiteSet (delta : ℝ) (N : ℕ) : Set (Parameter × PrefixMatrices N) :=
  {x | x.1 ∈ D3AnalyticJets.box delta ∧ lawfulPrefix N x.2 ∧
    ActualCorrelatedStages.control 0 (x.2 ⟨0,by omega⟩) = affineControl x.1.2}

abbrev FiniteStage (delta : ℝ) (N : ℕ) :=
  {x : Parameter × PrefixMatrices N // x ∈ finiteSet delta N}

def project {delta : ℝ} (N : ℕ) (x : Joint delta) : FiniteStage delta N :=
  ⟨(x.val.1,fun i => x.val.2 i.val),x.property.1,
    ⟨fun i => x.property.2.1.1 i.val,fun i => x.property.2.1.2 i.val⟩,x.property.2.2⟩

/-- A dependent primitive recursion. Before the prefix ends it chooses the
GIVEN next density; afterwards it appends the actual tracial spectator. -/
def extendDensity (N : ℕ) (B : PrefixMatrices N) (hB : lawfulPrefix N B)
    (n : ℕ) : Density (ActualCorrelatedStages.Source n) :=
  Nat.rec (motive := fun n => Density (ActualCorrelatedStages.Source n))
    (ActualCorrelatedStages.asDensity (B ⟨0,by omega⟩) (hB.1 _))
    (fun n d => if h : n < N then
      ActualCorrelatedStages.asDensity (B ⟨n+1,by omega⟩) (hB.1 _) else ActualCorrelatedStages.appendNoise n d) n

theorem extendDensity_succ (N : ℕ) (B : PrefixMatrices N) (hB : lawfulPrefix N B) (n : ℕ) :
    extendDensity N B hB (n+1) =
      if h : n < N then ActualCorrelatedStages.asDensity (B ⟨n+1,by omega⟩) (hB.1 _)
      else ActualCorrelatedStages.appendNoise n (extendDensity N B hB n) := rfl

theorem extend_exact (N : ℕ) (B : PrefixMatrices N) (hB : lawfulPrefix N B)
    (n : ℕ) (hn : n ≤ N) :
    (extendDensity N B hB n).matrix = B ⟨n,by omega⟩ := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [extendDensity_succ,dif_pos (show n < N by omega)]
    rfl

theorem extend_compatible (N : ℕ) (B : PrefixMatrices N) (hB : lawfulPrefix N B) :
    (fun n => (extendDensity N B hB n).matrix) ∈ ActualCorrelatedStages.compatible := by
  refine ⟨fun n => ActualCorrelatedStages.density_mem _,?_⟩
  intro n
  change ActualCorrelatedStages.restrict n (extendDensity N B hB (n+1)).matrix =
    (extendDensity N B hB n).matrix
  rw [extendDensity_succ]
  by_cases h : n < N
  · rw [dif_pos h,extend_exact N B hB n (by omega)]
    exact hB.2 ⟨n,h⟩
  · rw [dif_neg h]
    exact ActualCorrelatedStages.appendNoise_restrict n _

def extend {delta : ℝ} {N : ℕ} (u : FiniteStage delta N) : Joint delta :=
  ⟨(u.val.1,fun n => (extendDensity N u.val.2 u.property.2.1 n).matrix),
    u.property.1,extend_compatible N u.val.2 u.property.2.1,u.property.2.2⟩

theorem project_extend {delta : ℝ} {N : ℕ} (u : FiniteStage delta N) :
    project N (extend u) = u := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · funext i
    exact extend_exact N u.val.2 u.property.2.1 i.val (by omega)

/-- Genuine coverage of EVERY independently admitted finite prefix, including
arbitrary compatible correlations and singular spectator densities. -/
theorem finite_stage_coverage (delta : ℝ) (N : ℕ) :
    Function.Surjective (project (delta := delta) N) :=
  fun u => ⟨extend u,project_extend u⟩

theorem project_continuous (delta : ℝ) (N : ℕ) :
    Continuous (project (delta := delta) N) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.fst.prodMk
    (continuous_pi fun i => (continuous_apply i.val).comp continuous_subtype_val.snd)

theorem finite_stage_compact (delta : ℝ) (N : ℕ) :
    CompactSpace (FiniteStage delta N) := by
  apply isCompact_univ_iff.mp
  have h := isCompact_range (project_continuous delta N)
  rw [Set.range_eq_univ.mpr (finite_stage_coverage delta N)] at h
  exact h

def stageRestrict {delta : ℝ} {N K : ℕ} (hNK : N ≤ K)
    (u : FiniteStage delta K) : FiniteStage delta N :=
  ⟨(u.val.1,fun i => u.val.2 ⟨i.val,by omega⟩),u.property.1,
    ⟨fun i => u.property.2.1.1 _,fun i => u.property.2.1.2 ⟨i.val,by omega⟩⟩,
    u.property.2.2⟩

theorem stages_compose {delta : ℝ} {N K : ℕ} (hNK : N ≤ K) (x : Joint delta) :
    stageRestrict hNK (project K x) = project N x := rfl

def finitePhysical {delta : ℝ} {N : ℕ} (u : FiniteStage delta N) (i : Fin (N+1)) :=
  ActualCorrelatedStages.encoded i.val (Stage2.NativeD3Bridge.target u.val.1.1) (u.val.2 i)

theorem physical_projection {delta : ℝ} (N : ℕ) (x : Joint delta) (i : Fin (N+1)) :
    finitePhysical (project N x) i = physical x i.val := rfl

theorem every_prefix_native_return {delta : ℝ} (hd : 0 < delta) {N : ℕ}
    (u : FiniteStage delta N) (i : Fin (N+1)) :
    (4 : ℂ) • partialTraceRight (finitePhysical u i) =
      Stage2.NativeD3Bridge.nativeMatrix (chart hd ⟨u.val.1,u.property.1⟩) := by
  have he := congrArg (fun v : FiniteStage delta N => finitePhysical v i) (project_extend u)
  change physical (extend u) i.val = finitePhysical u i at he
  rw [← he]
  exact native_dictionary hd (extend u) i.val

theorem every_prefix_d3_return {delta : ℝ} (hd : 0 < delta) {N : ℕ}
    (u : FiniteStage delta N) (i : Fin (N+1)) :
    Stage2.NativeD3Bridge.fullAdapter ((4 : ℂ) • partialTraceRight (finitePhysical u i)) =
      (D3CountingMatter.fullState u.val.1.2 u.val.1.1).matrix := by
  rw [every_prefix_native_return hd]
  exact Stage2.NativeD3Bridge.fullAdapter_native _

theorem all_finite_operator_questions {delta : ℝ} (N : ℕ) (x : Joint delta)
    (i : Fin (N+1))
    (T : CMatrix (Process.Wire × ActualCorrelatedStages.Spectator i.val) (Process.Wire × ActualCorrelatedStages.Spectator i.val)) :
    Matrix.trace (T * finitePhysical (project N x) i) = Matrix.trace (T * physical x i.val) := rfl

theorem finite_parent_questions {delta : ℝ} (N : ℕ) (x : Joint delta) (i : Fin (N+1)) :
    Process.C1FiniteFamily.NativeFixedLawTower.nativeReadout
      ((4 : ℂ) • partialTraceRight (finitePhysical (project N x) i)) =
      Process.C1FiniteFamily.NativeFixedLawTower.nativeReadout (returnedNative x i.val) := rfl

/-- Parameter-only D3 mixed jets are retained on the SAME joint family. They
do not purport to be jets of every growing physical matrix/test/history. -/
def entropyJets {delta : ℝ} (hd : 0 < delta) (x : Joint delta) : D3AnalyticJets.StrongJets :=
  D3AnalyticJets.jets delta hd (swappedPoint (parameter x))

theorem entropyJets_continuous {delta : ℝ} (hd : 0 < delta) : Continuous (entropyJets hd) := by
  apply (D3AnalyticJets.jets_continuous delta hd).comp
  apply (swappedPoint_continuous delta).comp
  apply Continuous.subtype_mk
  exact continuous_subtype_val.fst

theorem joint_jet_graph_compact {delta : ℝ} (hd : 0 < delta) :
    IsCompact (Set.range (fun x : Joint delta => (x,entropyJets hd x))) :=
  isCompact_range (continuous_id.prodMk (entropyJets_continuous hd))

theorem every_entropy_mixed_derivative {delta : ℝ} (hd : 0 < delta)
    (x : Joint delta) (k : ℕ) :
    (D3AnalyticJets.weight delta hd k)⁻¹ • D3AnalyticJets.coordinate k (entropyJets hd x) =
      D3AnalyticJets.derivative k (x.val.1.2,x.val.1.1) :=
  D3AnalyticJets.recover_every_mixed_derivative delta hd (swappedPoint (parameter x)) k

theorem entropy_zero_order_return {delta : ℝ} (hd : 0 < delta) (x : Joint delta) :
    D3AnalyticJets.decode delta hd (entropyJets hd x) =
      D3AnalyticJets.actual (x.val.1.2,x.val.1.1) :=
  D3AnalyticJets.actual_zero_order_return delta hd (swappedPoint (parameter x))

def finiteEntropyJets {delta : ℝ} {N : ℕ} (hd : 0 < delta)
    (u : FiniteStage delta N) : D3AnalyticJets.StrongJets :=
  D3AnalyticJets.jets delta hd (swappedPoint ⟨u.val.1,u.property.1⟩)

theorem entropy_jet_projection {delta : ℝ} (hd : 0 < delta) (N : ℕ) (x : Joint delta) :
    finiteEntropyJets hd (project N x) = entropyJets hd x := rfl

end SixBirdsQGGR.Continuum.CoupledStageFamily

#print axioms SixBirdsQGGR.Continuum.CoupledStageFamily.jointSet_compact
#print axioms SixBirdsQGGR.Continuum.CoupledStageFamily.joint_nonempty
#print axioms SixBirdsQGGR.Continuum.CoupledStageFamily.native_dictionary
#print axioms SixBirdsQGGR.Continuum.CoupledStageFamily.both_parent_return
#print axioms SixBirdsQGGR.Continuum.CoupledStageFamily.d3_full_state_return
#print axioms SixBirdsQGGR.Continuum.CoupledStageFamily.every_physical_operator_return
#print axioms SixBirdsQGGR.Continuum.CoupledStageFamily.physical_compression
#print axioms SixBirdsQGGR.Continuum.CoupledStageFamily.all_nominal_queries_return
#print axioms SixBirdsQGGR.Continuum.CoupledStageFamily.nominal_normalizer_return
#print axioms SixBirdsQGGR.Continuum.CoupledStageFamily.extend_compatible
#print axioms SixBirdsQGGR.Continuum.CoupledStageFamily.project_extend
#print axioms SixBirdsQGGR.Continuum.CoupledStageFamily.finite_stage_coverage
#print axioms SixBirdsQGGR.Continuum.CoupledStageFamily.finite_stage_compact
#print axioms SixBirdsQGGR.Continuum.CoupledStageFamily.stages_compose
#print axioms SixBirdsQGGR.Continuum.CoupledStageFamily.every_prefix_d3_return
#print axioms SixBirdsQGGR.Continuum.CoupledStageFamily.all_finite_operator_questions
#print axioms SixBirdsQGGR.Continuum.CoupledStageFamily.every_entropy_mixed_derivative
#print axioms SixBirdsQGGR.Continuum.CoupledStageFamily.entropy_jet_projection
