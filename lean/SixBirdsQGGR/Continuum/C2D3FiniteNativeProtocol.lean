import SixBirdsQGGR.Continuum.C2D3CompletedFieldReturn
import SixBirdsQGGR.Operational.L0.NativeProtocols

/-!
P4999. SOURCE ONLY; NO COMPILER OR AXIOM CHECK HAS BEEN RUN.
Original milestones V2.C2.JOINT / V2.C2.CONSUMPTION: a bounded finite operational
bridge, not their joint continuum/metric/dynamics completion.

The declared trusted apparatus has TWO letters, not every matrix: prepare the
literal computed D3/site ket from Unit, and perform the joint projective readout
of left internal register and geometric marker position, with one extra public
reject report for the ENTIRE code complement. Stop retains the full density.
The qubit in LocalMemory is a spectator. The field is actual laboratory memory,
not a relabeling of the History.Data or the Process.Qubit source.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker Classical Topology
namespace SixBirdsQGGR.Continuum.C2D3FiniteNativeProtocol
open C2D3DistributedField

section Partition
variable {I O : Type*} [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O]

/-- Literal computational-basis projectors for a specified finite classifier. -/
def projector (label : I → O) (o : O) : CMatrix I I :=
  Matrix.diagonal (fun i => if label i=o then 1 else 0)

theorem projector_gram (label : I → O) (o : O) :
    (projector label o).conjTranspose * projector label o = projector label o := by
  unfold projector
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hi : label i=o <;> simp (config := {congrConsts := false}) [hi]

theorem projector_complete (label : I → O) :
    (∑ o, (projector label o).conjTranspose * projector label o) = 1 := by
  simp_rw (config := {congrConsts := false}) [projector_gram]
  ext i j
  by_cases hij : i=j
  · subst j; simp (config := {congrConsts := false}) [projector, Matrix.sum_apply]
  · simp (config := {congrConsts := false}) [projector, Matrix.sum_apply, Matrix.diagonal_apply, hij]

theorem projector_positive (label : I → O) (o : O) :
    (projector label o).PosSemidef := by
  apply Matrix.posSemidef_diagonal_iff.mpr
  intro i
  by_cases hi : label i=o <;> simp (config := {congrConsts := false}) [hi]

/-- The selected update is an actual CP map, not a normalized postselection. -/
def update (label : I → O) (o : O) (X : CMatrix I I) : CMatrix I I :=
  projector label o * X * (projector label o).conjTranspose

theorem update_positive (label : I → O) (o : O) (X : CMatrix I I)
    (hX : X.PosSemidef) : (update label o X).PosSemidef :=
  hX.mul_mul_conjTranspose_same _

theorem update_total_trace (label : I → O) (X : CMatrix I I) :
    (∑ o, Matrix.trace (update label o X)) = Matrix.trace X := by
  simpa (config := {congrConsts := false}) only [krausMap, update, Matrix.trace_sum] using
    trace_krausMap (projector label) (projector_complete label) X

/-- Weighted public outcome data reconstruct an observable. The weights need
not be probabilities; this covers the fixed-reference modular readout. -/
def reportedObservable (label : I → O) (d : O → ℂ) : CMatrix I I :=
  Matrix.diagonal (fun i => d (label i))

theorem reportedObservable_sum (label : I → O) (d : O → ℂ) :
    reportedObservable label d = ∑ o, d o • projector label o := by
  ext i j
  by_cases hij : i=j
  · subst j
    simp (config := {congrConsts := false}) [reportedObservable, projector, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, mul_ite]
  · simp (config := {congrConsts := false}) [reportedObservable, projector, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.diagonal_apply, hij]

theorem weighted_report_return (label : I → O) (d : O → ℂ) (X : CMatrix I I) :
    (∑ o, d o * Matrix.trace (update label o X)) =
      Matrix.trace (reportedObservable label d * X) := by
  have ht (o : O) : Matrix.trace (update label o X) =
      Matrix.trace (projector label o * X) := by
    rw [update, Matrix.trace_mul_cycle, projector_gram]
  simp_rw (config := {congrConsts := false}) [ht]
  rw [reportedObservable_sum, Matrix.sum_mul, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro o ho
  rw [Matrix.smul_mul, Matrix.trace_smul]
  rfl

/-- One explicit pure preparation from a one-dimensional input. -/
def prepareColumn (v : I → ℂ) : CMatrix I Unit := fun i _ => v i

theorem prepareColumn_complete (v : I → ℂ) (hv : ∑ i, v i*star (v i)=1) :
    (prepareColumn v).conjTranspose * prepareColumn v = 1 := by
  ext a b
  cases a; cases b
  simpa (config := {congrConsts := false}) [prepareColumn, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm] using hv

theorem prepareColumn_return (v : I → ℂ) :
    prepareColumn v * (1 : CMatrix Unit Unit) * (prepareColumn v).conjTranspose =
      Matrix.vecMulVec v (star v) := by
  ext i j
  simp (config := {congrConsts := false}) [prepareColumn, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec]

theorem update_probability_nonnegative (label : I → O) (o : O) (ρ : Density I) :
    0 ≤ (Matrix.trace (update label o ρ.matrix)).re :=
  (Complex.nonneg_iff.mp (update_positive label o ρ.matrix ρ.positive).trace_nonneg).1

theorem update_probability_total (label : I → O) (ρ : Density I) :
    (∑ o, (Matrix.trace (update label o ρ.matrix)).re)=1 := by
  rw [← Complex.re_sum, update_total_trace, ρ.trace_one]
  rfl

end Partition

section Field
variable {E P : Type} [Fintype E] [DecidableEq E] [Fintype P] [DecidableEq P]
abbrev Report := Option (P × E)
abbrev Field := Config (E := E) (P := P)
abbrev Src := Source (E := E) (P := P)

/-- None is a REAL public code-complement outcome, not omitted zero data. -/
def nativeLabel (c : Field (E := E) (P := P)) : Report (E := E) (P := P) :=
  if h : ∃ u : Src (E := E) (P := P), placement u=c then
    some ((Classical.choose h).1.1, (Classical.choose h).2.2.2)
  else none

def sourceLabel (u : Src (E := E) (P := P)) : Report (E := E) (P := P) :=
  some (u.1.1,u.2.2.2)

theorem nativeLabel_placement (u : Src (E := E) (P := P)) :
    nativeLabel (placement u) = sourceLabel u := by
  have hex : ∃ v : Src (E := E) (P := P), placement v=placement u := ⟨u,rfl⟩
  have he : Classical.choose hex=u := placement_injective (Classical.choose_spec hex)
  simp (config := {congrConsts := false}) [nativeLabel, hex, he, sourceLabel]

theorem nativeLabel_reject_iff (c : Field (E := E) (P := P)) :
    nativeLabel c=none ↔ c ∉ Set.range (placement (E := E) (P := P)) := by
  by_cases h : ∃ u : Src (E := E) (P := P), placement u=c
  · rcases h with ⟨u,rfl⟩
    simp (config := {congrConsts := false}) [nativeLabel_placement, sourceLabel]
  · simp (config := {congrConsts := false}) [nativeLabel, h, Set.mem_range]

abbrev nativeK := projector (nativeLabel (E := E) (P := P))
abbrev sourceK := projector (sourceLabel (E := E) (P := P))

theorem nativeK_complete :
    (∑ o : Report (E := E) (P := P), (nativeK o).conjTranspose * nativeK o)=1 :=
  projector_complete _

theorem sourceK_complete :
    (∑ o : Report (E := E) (P := P), (sourceK o).conjTranspose * sourceK o)=1 :=
  projector_complete _

/-- Completeness includes the full complement, even on non-code inputs. -/
theorem reject_is_complement_projector :
    nativeK (E := E) (P := P) none = Matrix.diagonal
      (fun c => if c ∉ Set.range (placement (E := E) (P := P)) then 1 else 0) := by
  simp (config := {congrConsts := false}) only [nativeK, projector, nativeLabel_reject_iff]

theorem source_reject_zero : sourceK (E := E) (P := P) none=0 := by
  ext u v
  simp (config := {congrConsts := false}) [sourceK, projector, sourceLabel, Matrix.diagonal_apply]

/-- Actual instrument intertwining: full matrix equality, including coherences. -/
theorem letter_intertwines (o : Report (E := E) (P := P)) :
    nativeK o * (C2D3DistributedField.siteEncoder (E := E) (P := P)) = (C2D3DistributedField.siteEncoder (E := E) (P := P)) * sourceK o := by
  ext c u
  delta C2D3DistributedField.siteEncoder
  rw [mul_basisEncoding]
  change (projector nativeLabel o) c (placement u) = _
  simp (config := {congrConsts := false}) only [projector, Matrix.mul_diagonal]
  by_cases hc : c=placement u
  · subst c
    simp (config := {congrConsts := false}) [basisEncoding, nativeLabel_placement]
  · simp (config := {congrConsts := false}) [Matrix.diagonal_apply, basisEncoding, hc]

theorem letter_update_return (o : Report (E := E) (P := P))
    (X : CMatrix (Src (E := E) (P := P)) (Src (E := E) (P := P))) :
    update nativeLabel o ((C2D3DistributedField.siteEncoder (E := E) (P := P)) * X * (Matrix.conjTranspose (C2D3DistributedField.siteEncoder (E := E) (P := P)))) =
      (C2D3DistributedField.siteEncoder (E := E) (P := P)) * update sourceLabel o X * (Matrix.conjTranspose (C2D3DistributedField.siteEncoder (E := E) (P := P))) := by
  have hadj := congrArg Matrix.conjTranspose (letter_intertwines (E := E) (P := P) o)
  simp (config := {congrConsts := false}) only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hadj
  unfold update
  calc
    _ = (nativeK o * (C2D3DistributedField.siteEncoder (E := E) (P := P))) * X *
        ((Matrix.conjTranspose (C2D3DistributedField.siteEncoder (E := E) (P := P))) * (nativeK o).conjTranspose) := by
      simp (config := {congrConsts := false}) only [Matrix.mul_assoc]
    _ = _ := by rw [letter_intertwines, hadj]; simp (config := {congrConsts := false}) only [Matrix.mul_assoc]

/-- Every chronological report word, including a reject at any depth. -/
noncomputable def wordUpdate {I : Type*} [Fintype I] [DecidableEq I]
    (label : I → Report (E := E) (P := P)) (X : CMatrix I I)
    (w : List (Report (E := E) (P := P))) : CMatrix I I :=
  match w with
  | [] => X
  | o::w => wordUpdate label (update label o X) w
termination_by structural w

theorem all_word_updates_return (w : List (Report (E := E) (P := P)))
    (X : CMatrix (Src (E := E) (P := P)) (Src (E := E) (P := P))) :
    wordUpdate nativeLabel ((C2D3DistributedField.siteEncoder (E := E) (P := P)) * X * (Matrix.conjTranspose (C2D3DistributedField.siteEncoder (E := E) (P := P)))) w =
      (C2D3DistributedField.siteEncoder (E := E) (P := P)) * wordUpdate sourceLabel X w * (Matrix.conjTranspose (C2D3DistributedField.siteEncoder (E := E) (P := P))) := by
  induction w generalizing X with
  | nil => rfl
  | cons o w ih =>
    simp (config := {congrConsts := false}) only [wordUpdate, letter_update_return]
    exact ih _

theorem all_word_probabilities_return (w : List (Report (E := E) (P := P)))
    (X : CMatrix (Src (E := E) (P := P)) (Src (E := E) (P := P))) :
    Matrix.trace (wordUpdate nativeLabel ((C2D3DistributedField.siteEncoder (E := E) (P := P)) * X * (Matrix.conjTranspose (C2D3DistributedField.siteEncoder (E := E) (P := P)))) w) =
      Matrix.trace (wordUpdate sourceLabel X w) := by
  rw [all_word_updates_return]
  exact encoding_trace (C2D3DistributedField.siteEncoder (E := E) (P := P)) siteEncoder_isometry _

/-- Report-dependent stopping is allowed. Public leaves include every reject
and zero leaf; hidden apparatus labels are not identified with public reports. -/
inductive ReadTree (O : Type) where
  | stop : ReadTree O
  | step (next : O → ReadTree O) : ReadTree O

noncomputable def ReadLeaves {O : Type} (T : ReadTree O) : Type :=
  match T with
  | .stop => Unit
  | .step next => (o : O) × ReadLeaves (next o)
termination_by structural T

instance readLeavesFinite {O : Type} [Fintype O] (T : ReadTree O) :
    Fintype (ReadLeaves T) := by
  induction T with
  | stop => exact inferInstanceAs (Fintype Unit)
  | step next ih =>
    letI (o : O) : Fintype (ReadLeaves (next o)) := ih o
    exact inferInstanceAs (Fintype ((o : O) × ReadLeaves (next o)))

noncomputable def leafUpdate {I : Type} [Fintype I] [DecidableEq I]
    (label : I → Report (E := E) (P := P))
    (T : ReadTree (Report (E := E) (P := P))) (l : ReadLeaves T)
    (X : CMatrix I I) : CMatrix I I :=
  match T, l with
  | .stop, _ => X
  | .step next, ⟨o,l⟩ => leafUpdate label (next o) l (update label o X)
termination_by structural T

theorem all_tree_leaf_updates_return (T : ReadTree (Report (E := E) (P := P)))
    (l : ReadLeaves T) (X : CMatrix (Src (E := E) (P := P)) (Src (E := E) (P := P))) :
    leafUpdate nativeLabel T l ((C2D3DistributedField.siteEncoder (E := E) (P := P)) * X * (Matrix.conjTranspose (C2D3DistributedField.siteEncoder (E := E) (P := P)))) =
      (C2D3DistributedField.siteEncoder (E := E) (P := P)) * leafUpdate sourceLabel T l X * (Matrix.conjTranspose (C2D3DistributedField.siteEncoder (E := E) (P := P))) := by
  induction T generalizing X with
  | stop => rfl
  | step next ih =>
    rcases l with ⟨o,l⟩
    simp (config := {congrConsts := false}) only [leafUpdate, letter_update_return]
    exact ih o l _

theorem all_tree_leaf_probabilities_return (T : ReadTree (Report (E := E) (P := P)))
    (l : ReadLeaves T) (X : CMatrix (Src (E := E) (P := P)) (Src (E := E) (P := P))) :
    Matrix.trace (leafUpdate nativeLabel T l ((C2D3DistributedField.siteEncoder (E := E) (P := P)) * X * (Matrix.conjTranspose (C2D3DistributedField.siteEncoder (E := E) (P := P))))) =
      Matrix.trace (leafUpdate sourceLabel T l X) := by
  rw [all_tree_leaf_updates_return]
  exact encoding_trace (C2D3DistributedField.siteEncoder (E := E) (P := P)) siteEncoder_isometry _

theorem all_tree_leaf_positive {I : Type} [Fintype I] [DecidableEq I]
    (label : I → Report (E := E) (P := P))
    (T : ReadTree (Report (E := E) (P := P))) (l : ReadLeaves T)
    (X : CMatrix I I) (hX : X.PosSemidef) : (leafUpdate label T l X).PosSemidef := by
  induction T generalizing X with
  | stop => exact hX
  | step next ih =>
    rcases l with ⟨o,l⟩
    exact ih o l _ (update_positive label o X hX)

theorem all_tree_total_trace {I : Type} [Fintype I] [DecidableEq I]
    (label : I → Report (E := E) (P := P))
    (T : ReadTree (Report (E := E) (P := P))) (X : CMatrix I I) :
    (∑ l : ReadLeaves T, Matrix.trace (leafUpdate label T l X)) = Matrix.trace X := by
  induction T generalizing X with
  | stop => simp (config := {congrConsts := false}) only [ReadLeaves, leafUpdate, Fintype.sum_unique]
  | step next ih =>
    change (∑ l : (o : Report (E := E) (P := P)) × ReadLeaves (next o),
      Matrix.trace (leafUpdate label (next l.1) l.2 (update label l.1 X))) = _
    rw [Fintype.sum_sigma]
    simp_rw (config := {congrConsts := false}) [ih]
    exact update_total_trace label X

/-- Compatible diagonal readouts are obtained from PUBLIC outcome weights. -/
theorem readout_compression (d : Report (E := E) (P := P) → ℂ) :
    (Matrix.conjTranspose (C2D3DistributedField.siteEncoder (E := E) (P := P))) * reportedObservable nativeLabel d * (C2D3DistributedField.siteEncoder (E := E) (P := P)) =
      Matrix.diagonal (fun u : Src (E := E) (P := P) => d (sourceLabel u)) := by
  unfold reportedObservable
  delta C2D3DistributedField.siteEncoder
  rw [C2SiteTensor.diagonal_compression _ placement_injective]
  simp (config := {congrConsts := false}) only [Function.comp_def, nativeLabel_placement]

theorem field_readout_return (ρ : Density (Material (P := P)))
    (σ : Density (Position (E := E))) (d : Report (E := E) (P := P) → ℂ) :
    Matrix.trace (reportedObservable nativeLabel d * (fieldState ρ σ).matrix) =
      Matrix.trace (Matrix.diagonal (fun u : Src (E := E) (P := P) =>
        d (sourceLabel u)) * (ρ.tensor σ).matrix) := by
  change Matrix.trace (_ * ((C2D3DistributedField.siteEncoder (E := E) (P := P)) * _ * (Matrix.conjTranspose (C2D3DistributedField.siteEncoder (E := E) (P := P))))) = _
  rw [trace_encoded_pairing, readout_compression]

/-- Public weights ignore the independently retained marker value. -/
def internalWeights (d : P → ℂ) : Report (E := E) (P := P) → ℂ
  | none => 0
  | some ag => d ag.1

def markerWeights (t : E) : Report (E := E) (P := P) → ℂ
  | none => 0
  | some ag => if ag.2=t then 1 else 0

theorem internal_readout_is_site_readout (ρ : Density (Material (P := P)))
    (σ : Density (Position (E := E))) (d : P → ℂ) :
    Matrix.trace (reportedObservable nativeLabel (internalWeights d) * (fieldState ρ σ).matrix) =
      Matrix.trace (leftSiteDiagonal d * (fieldState ρ σ).matrix) := by
  change Matrix.trace (_ * ((C2D3DistributedField.siteEncoder (E := E) (P := P)) * _ * (Matrix.conjTranspose (C2D3DistributedField.siteEncoder (E := E) (P := P))))) =
    Matrix.trace (_ * ((C2D3DistributedField.siteEncoder (E := E) (P := P)) * _ * (Matrix.conjTranspose (C2D3DistributedField.siteEncoder (E := E) (P := P)))))
  rw [trace_encoded_pairing, trace_encoded_pairing, readout_compression,
    leftSiteDiagonal_compression]
  rfl

theorem marker_readout_is_site_readout (ρ : Density (Material (P := P)))
    (σ : Density (Position (E := E))) (t : E) :
    Matrix.trace (reportedObservable nativeLabel (markerWeights (P := P) t) *
      (fieldState ρ σ).matrix) =
      Matrix.trace (markerEffect t * (fieldState ρ σ).matrix) := by
  change Matrix.trace (_ * ((C2D3DistributedField.siteEncoder (E := E) (P := P)) * _ * (Matrix.conjTranspose (C2D3DistributedField.siteEncoder (E := E) (P := P))))) =
    Matrix.trace (_ * ((C2D3DistributedField.siteEncoder (E := E) (P := P)) * _ * (Matrix.conjTranspose (C2D3DistributedField.siteEncoder (E := E) (P := P)))))
  rw [trace_encoded_pairing, trace_encoded_pairing, readout_compression,
    markerEffect_compression]
  rfl

theorem field_reject_update_zero (ρ : Density (Material (P := P)))
    (σ : Density (Position (E := E))) :
    update nativeLabel none (fieldState ρ σ).matrix=0 := by
  change update nativeLabel none ((C2D3DistributedField.siteEncoder (E := E) (P := P)) * _ * (Matrix.conjTranspose (C2D3DistributedField.siteEncoder (E := E) (P := P))))=0
  rw [letter_update_return]
  simp (config := {congrConsts := false}) only [update, source_reject_zero, Matrix.zero_mul, Matrix.mul_zero]

theorem preparation_spectator_return (v : Field (E := E) (P := P) → ℂ)
    (τ : CMatrix Process.Qubit Process.Qubit) :
    (prepareColumn v ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit)) *
      ((1 : CMatrix Unit Unit) ⊗ₖ τ) *
      (prepareColumn v ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit)).conjTranspose =
        Matrix.vecMulVec v (star v) ⊗ₖ τ := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]
  have hvv : prepareColumn v * (prepareColumn v).conjTranspose =
      Matrix.vecMulVec v (star v) := by
    simpa (config := {congrConsts := false}) only [Matrix.mul_one] using prepareColumn_return v
  rw [Matrix.mul_one, hvv]

/-- Tensoring a SPECIFIED rectangular primitive with spectator identity does
not supply arbitrary operations: below only prepareColumn and nativeK occur. -/
theorem spectator_complete {I J R : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [Fintype R] (K : R → CMatrix J I)
    (hK : ∑ r, (K r).conjTranspose * K r=1) :
    (∑ r, (K r ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit)).conjTranspose *
      (K r ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit)))=1 := by
  simp (config := {congrConsts := false}) only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  calc
    _ = (∑ r, (K r).conjTranspose*K r) ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit) := by
      ext a b
      simp (config := {congrConsts := false}) only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
    _ = 1 := by rw [hK, Matrix.one_kronecker_one]

/-- There are precisely two memory types: the preparation input and the full
promoted tensor field, with no code-subspace restriction on the latter. -/
abbrev memory : Fin 2 → Type
  | 0 => Unit
  | _ => Field (E := E) (P := P)

noncomputable def memoryFintype (s : Fin 2) : Fintype (memory (E := E) (P := P) s) := by
  refine Fin.cases ?_ (fun b => Fin.cases ?_ (fun c => Fin.elim0 c) b) s
  · exact inferInstanceAs (Fintype Unit)
  · exact inferInstanceAs (Fintype (Field (E := E) (P := P)))

attribute [local instance] memoryFintype

abbrev input (a : Fin 2) : Fin 2 := a
abbrev reports (a : Fin 2) : ℕ := if a=0 then 1 else Fintype.card (Report (E := E) (P := P))

/-- Letter 0 prepares, letter 1 reads. No raw matrix is an alphabet parameter. -/
def primitive (v : Field (E := E) (P := P) → ℂ) (a : Fin 2) :
    Fin (reports (E := E) (P := P) a) → Fin 1 →
    CMatrix (memory (E := E) (P := P) 1 × Process.Qubit)
      (memory (E := E) (P := P) (input a) × Process.Qubit) := by
  refine Fin.cases ?_ (fun b => Fin.cases ?_ (fun c => Fin.elim0 c) b) a
  · exact fun _ _ => prepareColumn v ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit)
  · exact fun o _ => nativeK ((Fintype.equivFin (Report (E := E) (P := P))).symm o) ⊗ₖ
      (1 : CMatrix Process.Qubit Process.Qubit)

theorem primitive_complete (v : Field (E := E) (P := P) → ℂ)
    (hv : ∑ c, v c*star (v c)=1) (a : Fin 2) :
    (∑ o, ∑ h, (primitive v a o h).conjTranspose * primitive v a o h)=1 := by
  fin_cases a
  · change (∑ _ : Fin 1, ∑ _ : Fin 1,
      (prepareColumn v ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit)).conjTranspose *
        (prepareColumn v ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit))) = _
    calc
      _ = (1 : CMatrix (Unit × Process.Qubit) (Unit × Process.Qubit)) := by
        simpa (config := {congrConsts := false}) only [Fintype.sum_unique] using
          spectator_complete (fun _ : Fin 1 => prepareColumn v)
            (by simpa (config := {congrConsts := false}) only [Fintype.sum_unique] using prepareColumn_complete v hv)
      _ = _ := by
        ext i j
        by_cases hij : i=j <;> simp (config := {congrConsts := false}) [Matrix.one_apply, hij]
  · change (∑ o : Fin (Fintype.card (Report (E := E) (P := P))), ∑ _ : Fin 1,
      (nativeK ((Fintype.equivFin (Report (E := E) (P := P))).symm o) ⊗ₖ
        (1 : CMatrix Process.Qubit Process.Qubit)).conjTranspose *
      (nativeK ((Fintype.equivFin (Report (E := E) (P := P))).symm o) ⊗ₖ
        (1 : CMatrix Process.Qubit Process.Qubit))) = _
    have hc := spectator_complete (nativeK (E := E) (P := P)) nativeK_complete
    rw [← (Fintype.equivFin (Report (E := E) (P := P))).symm.sum_comp] at hc
    calc
      _ = (1 : CMatrix (Field (E := E) (P := P) × Process.Qubit)
          (Field (E := E) (P := P) × Process.Qubit)) := by
        simpa (config := {congrConsts := false}) only [Fintype.sum_unique] using hc
      _ = _ := by
        ext i j
        by_cases hij : i=j <;> simp (config := {congrConsts := false}) [Matrix.one_apply, hij]

/-- An ACTUAL LocalMemory alphabet. Its normalization field is proved above;
there is no assumed target state, instrument, protocol return or admission field. -/
@[reducible]
def alphabet (v : Field (E := E) (P := P) → ℂ) (hv : ∑ c, v c*star (v c)=1) :
    Operational.LocalMemory.Alphabet where
  states := 2
  memory := memory
  memoryFinite := fun s => memoryFintype s
  symbols := 2
  input := input
  output := fun _ => 1
  reports := reports
  noise := fun _ => 1
  operator := primitive v
  complete := primitive_complete v hv

/-- The protocol-free output retains the full complex field matrix. -/
def prepared (v : Field (E := E) (P := P) → ℂ) (hv : ∑ c, v c*star (v c)=1) :
    Operational.LocalMemory.Program (alphabet v hv) 0 :=
  .step 0 (fun _ => .stop 1)

/-- Every readout continuation compiles into the same declared alphabet. -/
def readOnce (v : Field (E := E) (P := P) → ℂ) (hv : ∑ c, v c*star (v c)=1) :
    Operational.LocalMemory.Program (alphabet v hv) 1 :=
  .step 1 (fun _ => .stop 1)

/-- Actual compiler realization of every declared adaptive tree. -/
noncomputable def compileTree (v : Field (E := E) (P := P) → ℂ) (hv : ∑ c, v c*star (v c)=1) :
    ReadTree (Report (E := E) (P := P)) →
      Operational.LocalMemory.Program (alphabet v hv) 1
  | .stop => .stop 1
  | .step next => .step 1 (fun o => compileTree v hv
      (next ((Fintype.equivFin (Report (E := E) (P := P))).symm o)))

noncomputable def leafCompilerEquiv (v : Field (E := E) (P := P) → ℂ)
    (hv : ∑ c, v c*star (v c)=1) (T : ReadTree (Report (E := E) (P := P))) :
    ReadLeaves T ≃ Operational.LocalMemory.Leaves (compileTree v hv T) :=
  match T with
  | .stop => Equiv.refl Unit
  | .step next =>
    (Equiv.sigmaCongrRight (fun o => leafCompilerEquiv v hv (next o))).trans
      (Equiv.sigmaCongrLeft' (Fintype.equivFin (Report (E := E) (P := P))))
termination_by structural T

noncomputable def compileLeaf (v : Field (E := E) (P := P) → ℂ) (hv : ∑ c, v c*star (v c)=1)
    (T : ReadTree (Report (E := E) (P := P))) : ReadLeaves T →
      Operational.LocalMemory.Leaves (compileTree v hv T) := leafCompilerEquiv v hv T

theorem compileLeaf_injective (v : Field (E := E) (P := P) → ℂ)
    (hv : ∑ c, v c*star (v c)=1) (T : ReadTree (Report (E := E) (P := P))) :
    Function.Injective (compileLeaf v hv T) := by
  exact (leafCompilerEquiv v hv T).injective

noncomputable def uncompileLeaf (v : Field (E := E) (P := P) → ℂ)
    (hv : ∑ c, v c*star (v c)=1) (T : ReadTree (Report (E := E) (P := P))) :
    Operational.LocalMemory.Leaves (compileTree v hv T) → ReadLeaves T :=
  (leafCompilerEquiv v hv T).symm

theorem compileLeaf_surjective (v : Field (E := E) (P := P) → ℂ)
    (hv : ∑ c, v c*star (v c)=1) (T : ReadTree (Report (E := E) (P := P))) :
    Function.Surjective (compileLeaf v hv T) := by
  exact (leafCompilerEquiv v hv T).surjective

noncomputable def nativePathOperator (T : ReadTree (Report (E := E) (P := P))) (l : ReadLeaves T) :
    CMatrix (Field (E := E) (P := P)) (Field (E := E) (P := P)) :=
  match T, l with
  | .stop, _ => 1
  | .step next, ⟨o,l⟩ => nativePathOperator (next o) l * nativeK o
termination_by structural T

theorem native_path_update (T : ReadTree (Report (E := E) (P := P)))
    (l : ReadLeaves T) (X : CMatrix (Field (E := E) (P := P)) (Field (E := E) (P := P))) :
    nativePathOperator T l * X * (nativePathOperator T l).conjTranspose =
      leafUpdate nativeLabel T l X := by
  induction T generalizing X with
  | stop => simp (config := {congrConsts := false}) only [nativePathOperator, leafUpdate, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one]
  | step next ih =>
    rcases l with ⟨o,l⟩
    simp (config := {congrConsts := false}) only [nativePathOperator, leafUpdate, update, Matrix.conjTranspose_mul,
      Matrix.mul_assoc]
    simpa (config := {congrConsts := false}) only [update, Matrix.mul_assoc] using ih o l (update nativeLabel o X)

theorem compiled_tree_terminal (v : Field (E := E) (P := P) → ℂ)
    (hv : ∑ c, v c*star (v c)=1)
    (T : ReadTree (Report (E := E) (P := P))) (l : ReadLeaves T) :
    Operational.LocalMemory.terminal (compileTree v hv T) (compileLeaf v hv T l)=1 := by
  have hall (U : ReadTree (Report (E := E) (P := P))) :
      ∀ m : Operational.LocalMemory.Leaves (compileTree v hv U),
        Operational.LocalMemory.terminal (compileTree v hv U) m = 1 := by
    induction U with
    | stop => intro m; cases m; rfl
    | step next ih =>
      intro m
      rcases m with ⟨o,m⟩
      change Operational.LocalMemory.terminal
        (compileTree v hv (next ((Fintype.equivFin (Report (E := E) (P := P))).symm o))) m = 1
      exact ih _ m
  exact hall T (compileLeaf v hv T l)

private theorem row_submatrix_mul {A B C D : Type*} [Fintype B]
    (X : CMatrix A B) (Y : CMatrix B C) (f : D → A) :
    X.submatrix f id * Y = (X * Y).submatrix f id := by
  ext d c
  rfl

/-- The EXISTING compiler's actual raw operator is the constructed native path,
with spectator qubit. This is the operational applicability square. -/
theorem compiled_tree_operator (v : Field (E := E) (P := P) → ℂ)
    (hv : ∑ c, v c*star (v c)=1)
    (T : ReadTree (Report (E := E) (P := P))) (l : ReadLeaves T)
    (h : Operational.LocalMemory.RawHidden (compileTree v hv T) (compileLeaf v hv T l)) :
    Operational.LocalMemory.rawOperator (compileTree v hv T) (compileLeaf v hv T l) h =
      (nativePathOperator T l ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit)).submatrix
        (cast (congrArg (fun t : Fin 2 => memory (E := E) (P := P) t × Process.Qubit)
          (compiled_tree_terminal v hv T l))) id := by
  have hterminal (U : ReadTree (Report (E := E) (P := P)))
      (m : Operational.LocalMemory.Leaves (compileTree v hv U)) :
      Operational.LocalMemory.terminal (compileTree v hv U) m = 1 := by
    obtain ⟨k,hk⟩ := (leafCompilerEquiv v hv U).surjective m
    rw [← hk]
    exact compiled_tree_terminal v hv U k
  have hall (U : ReadTree (Report (E := E) (P := P))) :
      ∀ (m : Operational.LocalMemory.Leaves (compileTree v hv U))
        (a : Operational.LocalMemory.RawHidden (compileTree v hv U) m),
      Operational.LocalMemory.rawOperator (compileTree v hv U) m a =
        (nativePathOperator U (uncompileLeaf v hv U m) ⊗ₖ
          (1 : CMatrix Process.Qubit Process.Qubit)).submatrix
          (cast (congrArg (fun t : Fin 2 => memory (E := E) (P := P) t × Process.Qubit)
            (hterminal U m))) id := by
    induction U with
    | stop =>
      intro m a
      cases m
      change _ = ((1 : CMatrix (Field (E := E) (P := P))
          (Field (E := E) (P := P))) ⊗ₖ
          (1 : CMatrix Process.Qubit Process.Qubit)).submatrix _ id
      rw [Matrix.one_kronecker_one]
      ext i j
      by_cases hij : i=j <;>
        simp (config := {congrConsts := false}) [compileTree,
          Operational.LocalMemory.rawOperator, Matrix.submatrix_apply, Matrix.one_apply, hij]
    | step next ih =>
      intro m a
      rcases m with ⟨o,m⟩
      rcases a with ⟨b,a⟩
      let R := Operational.LocalMemory.Space (alphabet v hv)
        (Operational.LocalMemory.terminal
          (compileTree v hv (next ((Fintype.equivFin (Report (E := E) (P := P))).symm o))) m)
      change @HMul.hMul
        (CMatrix R (Field (E := E) (P := P) × Process.Qubit))
        (CMatrix (Field (E := E) (P := P) × Process.Qubit)
          (Field (E := E) (P := P) × Process.Qubit))
        (CMatrix R (Field (E := E) (P := P) × Process.Qubit)) inferInstance
        (Operational.LocalMemory.rawOperator
          (compileTree v hv (next ((Fintype.equivFin (Report (E := E) (P := P))).symm o))) m a)
        (primitive v 1 o b) = _
      rw [ih _ m a]
      change ((nativePathOperator
          (next ((Fintype.equivFin (Report (E := E) (P := P))).symm o))
          (uncompileLeaf v hv _ m) ⊗ₖ
          (1 : CMatrix Process.Qubit Process.Qubit)).submatrix _ id) *
        (nativeK ((Fintype.equivFin (Report (E := E) (P := P))).symm o) ⊗ₖ
          (1 : CMatrix Process.Qubit Process.Qubit)) =
        ((nativePathOperator
          (next ((Fintype.equivFin (Report (E := E) (P := P))).symm o))
          (uncompileLeaf v hv _ m) *
          nativeK ((Fintype.equivFin (Report (E := E) (P := P))).symm o)) ⊗ₖ
          (1 : CMatrix Process.Qubit Process.Qubit)).submatrix _ id
      rw [row_submatrix_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hreturn := hall T (compileLeaf v hv T l) h
  have hinverse : uncompileLeaf v hv T (compileLeaf v hv T l) = l :=
    (leafCompilerEquiv v hv T).symm_apply_apply l
  rw [hinverse] at hreturn
  exact hreturn

theorem compiled_hidden_card (v : Field (E := E) (P := P) → ℂ)
    (hv : ∑ c, v c*star (v c)=1)
    (T : ReadTree (Report (E := E) (P := P))) (l : ReadLeaves T) :
    Fintype.card (Operational.LocalMemory.RawHidden
      (compileTree v hv T) (compileLeaf v hv T l))=1 := by
  have hall (U : ReadTree (Report (E := E) (P := P))) :
      ∀ m : Operational.LocalMemory.Leaves (compileTree v hv U),
        Fintype.card (Operational.LocalMemory.RawHidden (compileTree v hv U) m) = 1 := by
    induction U with
    | stop => intro m; cases m; rfl
    | step next ih =>
      intro m
      rcases m with ⟨o,m⟩
      change Fintype.card (Fin 1 × Operational.LocalMemory.RawHidden
        (compileTree v hv (next ((Fintype.equivFin (Report (E := E) (P := P))).symm o))) m) = 1
      rw [Fintype.card_prod, Fintype.card_fin, ih _ m, one_mul]
  exact hall T (compileLeaf v hv T l)

theorem compiled_preparation_operator (v : Field (E := E) (P := P) → ℂ)
    (hv : ∑ c, v c*star (v c)=1) :
    Operational.LocalMemory.rawOperator (prepared v hv) ⟨0,()⟩ (0,()) =
      prepareColumn v ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit) := by
  change @HMul.hMul
    (CMatrix (Field (E := E) (P := P) × Process.Qubit)
      (Field (E := E) (P := P) × Process.Qubit))
    (CMatrix (Field (E := E) (P := P) × Process.Qubit) (Unit × Process.Qubit))
    (CMatrix (Field (E := E) (P := P) × Process.Qubit) (Unit × Process.Qubit))
    inferInstance _ _ = _
  simp (config := {congrConsts := false}) only [Operational.LocalMemory.rawOperator, id_eq, Matrix.one_mul]
  rfl

end Field

section Actual
open C2GlobalNativeSampling C2D3CompletedFieldReturn

/-- Applicability uses the COMPUTED actual D3/site coefficients and their
independently derived normalization, not a field supplying the desired density. -/
def actualAlphabet (M : ℝ) (hM : 0<M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (n : ℕ) (hg : goodStage M hM z hz n) :
    Operational.LocalMemory.Alphabet :=
  alphabet (siteKet M hM z hz n) (siteKet_normalized M hM z hz n hg)

theorem actual_preparation_complete (M : ℝ) (hM : 0<M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (n : ℕ) (hg : goodStage M hM z hz n) :
    (prepareColumn (siteKet M hM z hz n)).conjTranspose *
      prepareColumn (siteKet M hM z hz n)=1 :=
  prepareColumn_complete _ (siteKet_normalized M hM z hz n hg)

theorem actual_preparation_full_density (M : ℝ) (hM : 0<M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (n : ℕ) (hg : goodStage M hM z hz n) :
    prepareColumn (siteKet M hM z hz n) * (1 : CMatrix Unit Unit) *
      (prepareColumn (siteKet M hM z hz n)).conjTranspose =
        (actualFieldState M hM z hz n hg).matrix := by
  rw [prepareColumn_return, actual_site_density_return]

/-- Full original material/coherence return is a theorem of this preparation. -/
theorem actual_preparation_material_return (M : ℝ) (hM : 0<M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (n : ℕ) (hg : goodStage M hM z hz n) :
    materialKernel (prepareColumn (siteKet M hM z hz n) * (1 : CMatrix Unit Unit) *
      (prepareColumn (siteKet M hM z hz n)).conjTranspose) =
        (D3CountingMatter.fullState (finiteParameter M hM z hz n).1
          (finiteParameter M hM z hz n).2).matrix := by
  rw [actual_preparation_full_density]
  exact actual_full_material_return M hM z hz n hg

/-- Same apparatus: the selected material energy is a PUBLIC weighted
outcome statistic, not an operator silently added to the available letters. -/
theorem actual_native_energy_return (M : ℝ) (hM : 0<M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (n : ℕ) (hg : goodStage M hM z hz n) :
    (∑ o, internalWeights (E := Sample M hM n)
      (fun a : OriginalPhysical => if a.2.1=0 then 1 else 0) o *
      Matrix.trace (update nativeLabel o (actualFieldState M hM z hz n hg).matrix)).re =
        D3CountingMatter.matterEnergy (finiteParameter M hM z hz n).2 := by
  rw [weighted_report_return]
  let ρ : Density (Material (P := OriginalPhysical)) :=
    D3CountingMatter.fullState (finiteParameter M hM z hz n).1
      (finiteParameter M hM z hz n).2
  let σ : Density (Position (E := Sample M hM n)) :=
    positionState (actualMode M hM z hz n 0) (actualMode M hM z hz n 1)
      (actualMarker M hM z hz n)
      (coefficient_weight_one _ (actualMode_unit M hM z hz n hg 0))
      (coefficient_weight_one _ (actualMode_unit M hM z hz n hg 1))
      (coefficient_weight_one _ (actualMarker_unit M hM z hz n hg))
  have hr := internal_readout_is_site_readout
    (E := Sample M hM n) (P := OriginalPhysical) ρ σ
    (fun a : OriginalPhysical => if a.2.1=0 then (1 : ℂ) else 0)
  have he : (Matrix.trace (C2D3DistributedField.actualSiteEnergy (E := Sample M hM n) *
      (actualFieldState M hM z hz n hg).matrix)).re =
      D3CountingMatter.matterEnergy (finiteParameter M hM z hz n).2 :=
    C2D3DistributedField.actual_site_energy_return M hM z hz n hg
  delta C2D3DistributedField.actualSiteEnergy C2D3DistributedField.actualFieldState at he
  delta C2D3DistributedField.actualFieldState
  dsimp only [ρ, σ] at hr
  have hobs {I O : Type} (dec : DecidableEq I) (label : I → O) (d : O → ℂ) :
      @reportedObservable I O dec label d =
        @reportedObservable I O (Classical.decEq I) label d :=
    congrArg (fun c : DecidableEq I => @reportedObservable I O c label d)
      (Subsingleton.elim dec (Classical.decEq I))
  rw [hobs] at hr
  rw [hobs]
  with_reducible exact (congrArg Complex.re hr).trans he

/-- Selected central area and reference modular output have DIFFERENT public
weight functions. Neither requires an unrestricted modular-identity premise. -/
theorem actual_native_area_return (M : ℝ) (hM : 0<M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (n : ℕ) (hg : goodStage M hM z hz n) (p : ℝ) :
    (∑ o, internalWeights (E := Sample M hM n)
      (fun _ : OriginalPhysical => (D3CountingMatter.h (D3CountingMatter.safe p) : ℂ)) o *
      Matrix.trace (update nativeLabel o (actualFieldState M hM z hz n hg).matrix)).re =
        D3CountingMatter.h (D3CountingMatter.safe p) := by
  rw [weighted_report_return]
  let ρ : Density (Material (P := OriginalPhysical)) :=
    D3CountingMatter.fullState (finiteParameter M hM z hz n).1
      (finiteParameter M hM z hz n).2
  let σ : Density (Position (E := Sample M hM n)) :=
    positionState (actualMode M hM z hz n 0) (actualMode M hM z hz n 1)
      (actualMarker M hM z hz n)
      (coefficient_weight_one _ (actualMode_unit M hM z hz n hg 0))
      (coefficient_weight_one _ (actualMode_unit M hM z hz n hg 1))
      (coefficient_weight_one _ (actualMarker_unit M hM z hz n hg))
  have hr := internal_readout_is_site_readout
    (E := Sample M hM n) (P := OriginalPhysical) ρ σ
    (fun _ : OriginalPhysical => (D3CountingMatter.h (D3CountingMatter.safe p) : ℂ))
  have he : (Matrix.trace (C2D3DistributedField.actualSiteArea (E := Sample M hM n) p *
      (actualFieldState M hM z hz n hg).matrix)).re =
      D3CountingMatter.h (D3CountingMatter.safe p) :=
    C2D3DistributedField.actual_site_area_return M hM z hz n hg p
  delta C2D3DistributedField.actualSiteArea C2D3DistributedField.actualFieldState at he
  delta C2D3DistributedField.actualFieldState
  dsimp only [ρ, σ] at hr
  have hobs {I O : Type} (dec : DecidableEq I) (label : I → O) (d : O → ℂ) :
      @reportedObservable I O dec label d =
        @reportedObservable I O (Classical.decEq I) label d :=
    congrArg (fun c : DecidableEq I => @reportedObservable I O c label d)
      (Subsingleton.elim dec (Classical.decEq I))
  rw [hobs] at hr
  rw [hobs]
  with_reducible exact (congrArg Complex.re hr).trans he

theorem actual_native_area_is_selected_cut (M : ℝ) (hM : 0<M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (n : ℕ) (hg : goodStage M hM z hz n)
    (hr : D3CountingMatter.chart (finiteParameter M hM z hz n))
    (hn : (finiteParameter M hM z hz n).1≠1/2) :
    (∑ o, internalWeights (E := Sample M hM n)
      (fun _ : OriginalPhysical => (D3CountingMatter.h
        (D3CountingMatter.safe (finiteParameter M hM z hz n).1) : ℂ)) o *
      Matrix.trace (update nativeLabel o (actualFieldState M hM z hz n hg).matrix)).re =
      CutGraph.minCut D3CountingMatter.Geometry.graph D3CountingMatter.Geometry.terminals
        D3CountingMatter.Geometry.region
        (D3CountingMatter.Geometry.capacity (finiteParameter M hM z hz n).1) := by
  rw [actual_native_area_return]
  exact (D3CountingMatter.area_expectation _ _).symm.trans
    (D3CountingMatter.registered_cut_area_return hr hn)

theorem actual_native_reference_modular_return (M : ℝ) (hM : 0<M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (n : ℕ) (hg : goodStage M hM z hz n) (p q : ℝ) :
    (∑ o, internalWeights (E := Sample M hM n)
      (fun a : OriginalPhysical => ((-Real.log
        (D3CountingMatter.weight q a.2.1 * D3CountingMatter.weight p a.2.2) : ℝ) : ℂ)) o *
      Matrix.trace (update nativeLabel o (actualFieldState M hM z hz n hg).matrix)) =
      Matrix.trace ((D3CountingMatter.fullState (finiteParameter M hM z hz n).1
        (finiteParameter M hM z hz n).2).marginalRight.matrix *
        D3CountingMatter.referenceModular p q) := by
  rw [weighted_report_return]
  let ρ : Density (Material (P := OriginalPhysical)) :=
    D3CountingMatter.fullState (finiteParameter M hM z hz n).1
      (finiteParameter M hM z hz n).2
  let σ : Density (Position (E := Sample M hM n)) :=
    positionState (actualMode M hM z hz n 0) (actualMode M hM z hz n 1)
      (actualMarker M hM z hz n)
      (coefficient_weight_one _ (actualMode_unit M hM z hz n hg 0))
      (coefficient_weight_one _ (actualMode_unit M hM z hz n hg 1))
      (coefficient_weight_one _ (actualMarker_unit M hM z hz n hg))
  have hr := internal_readout_is_site_readout
    (E := Sample M hM n) (P := OriginalPhysical) ρ σ
    (fun a : OriginalPhysical => ((-Real.log
      (D3CountingMatter.weight q a.2.1 * D3CountingMatter.weight p a.2.2) : ℝ) : ℂ))
  have he : Matrix.trace (C2D3DistributedField.actualSiteReferenceModular
      (E := Sample M hM n) p q * (actualFieldState M hM z hz n hg).matrix) =
      Matrix.trace ((D3CountingMatter.fullState (finiteParameter M hM z hz n).1
        (finiteParameter M hM z hz n).2).marginalRight.matrix *
        D3CountingMatter.referenceModular p q) :=
    C2D3DistributedField.actual_site_modular_return M hM z hz n hg p q
  delta C2D3DistributedField.actualSiteReferenceModular C2D3DistributedField.actualFieldState at he
  delta C2D3DistributedField.actualFieldState
  dsimp only [ρ, σ] at hr
  have hobs {I O : Type} (dec : DecidableEq I) (label : I → O) (d : O → ℂ) :
      @reportedObservable I O dec label d =
        @reportedObservable I O (Classical.decEq I) label d :=
    congrArg (fun c : DecidableEq I => @reportedObservable I O c label d)
      (Subsingleton.elim dec (Classical.decEq I))
  rw [hobs] at hr
  rw [hobs]
  with_reducible exact hr.trans he

theorem actual_native_marker_return (M : ℝ) (hM : 0<M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (n : ℕ) (hg : goodStage M hM z hz n) (e : Sample M hM n) :
    (∑ o, markerWeights (P := OriginalPhysical) e o *
      Matrix.trace (update nativeLabel o (actualFieldState M hM z hz n hg).matrix)).re =
      (weight M hM n e).toReal *
        (if site M hM n e ∈ actualRegion M hM z hz 0 ∨
          site M hM n e ∈ actualRegion M hM z hz 1 then 1 else 0) /
      (C2NativeAEBoundedQuantum.sampledRegionMass M hM n (actualRegion M hM z hz 0) +
        C2NativeAEBoundedQuantum.sampledRegionMass M hM n (actualRegion M hM z hz 1)) := by
  rw [weighted_report_return]
  let ρ : Density (Material (P := OriginalPhysical)) :=
    D3CountingMatter.fullState (finiteParameter M hM z hz n).1
      (finiteParameter M hM z hz n).2
  let σ : Density (Position (E := Sample M hM n)) :=
    positionState (actualMode M hM z hz n 0) (actualMode M hM z hz n 1)
      (actualMarker M hM z hz n)
      (coefficient_weight_one _ (actualMode_unit M hM z hz n hg 0))
      (coefficient_weight_one _ (actualMode_unit M hM z hz n hg 1))
      (coefficient_weight_one _ (actualMarker_unit M hM z hz n hg))
  have hr := marker_readout_is_site_readout
    (E := Sample M hM n) (P := OriginalPhysical) ρ σ e
  have he : C2D3DistributedField.markerBorn (actualFieldState M hM z hz n hg) e =
      (weight M hM n e).toReal *
        (if site M hM n e ∈ actualRegion M hM z hz 0 ∨
          site M hM n e ∈ actualRegion M hM z hz 1 then 1 else 0) /
      (C2NativeAEBoundedQuantum.sampledRegionMass M hM n (actualRegion M hM z hz 0) +
        C2NativeAEBoundedQuantum.sampledRegionMass M hM n (actualRegion M hM z hz 1)) :=
    C2D3DistributedField.actual_markerBorn_native M hM z hz n hg e
  delta C2D3DistributedField.markerBorn C2D3DistributedField.actualFieldState at he
  delta C2D3DistributedField.actualFieldState
  dsimp only [ρ, σ] at hr
  have hobs {I O : Type} (dec : DecidableEq I) (label : I → O) (d : O → ℂ) :
      @reportedObservable I O dec label d =
        @reportedObservable I O (Classical.decEq I) label d :=
    congrArg (fun c : DecidableEq I => @reportedObservable I O c label d)
      (Subsingleton.elim dec (Classical.decEq I))
  rw [hobs] at hr
  rw [hobs]
  with_reducible exact (congrArg Complex.re hr).trans he

/-- The area-branch hypotheses and nonzero preparation hypotheses hold on
an earned common cofinal tail when the ORIGINAL chart point selects that cut. -/
theorem actual_admissible_selected_stages_eventually (M : ℝ) (hM : 0<M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) (hn : z.1≠1/2) :
    ∀ᶠ n in Filter.atTop,
      goodStage M hM z hz n ∧ D3CountingMatter.chart (finiteParameter M hM z hz n) ∧
        (finiteParameter M hM z hz n).1≠1/2 := by
  have ht : Filter.Tendsto (fun n => (finiteParameter M hM z hz n).1)
      Filter.atTop (nhds z.1) :=
    (continuous_fst.tendsto z).comp
      (C2NativeDistributedRegionModes.finiteRecoveredParameter_tendsto M hM z hz)
  have hp := ht.eventually
    (isOpen_ne.mem_nhds hn)
  filter_upwards [goodStage_eventually M hM z hz,
    actual_finite_parameter_eventually_chart M hM z hz, hp] with n hg hc hp
  exact ⟨hg,hc,hp⟩

/-- Every finite program in this explicit alphabet inherits the EXISTING
compiler theorem. There is no identification with a different fixed alphabet. -/
theorem actual_all_programs_complete (M : ℝ) (hM : 0<M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (n : ℕ) (hg : goodStage M hM z hz n)
    (s : Fin 2) (T : Operational.LocalMemory.Program (actualAlphabet M hM z hz n hg) s) :
    (∑ l, ∑ h,
      (Operational.LocalMemory.rawOperator T l h).conjTranspose *
        Operational.LocalMemory.rawOperator T l h)=1 :=
  Operational.LocalMemory.raw_complete T

end Actual
end SixBirdsQGGR.Continuum.C2D3FiniteNativeProtocol

end
