import SixBirdsQGGR.Continuum.C2D3FiniteNativeProtocol
import SixBirdsQGGR.Process.TraceProbability
import SixBirdsQGGR.Foundation.KrausAmplification

/-!
P5009 SOURCE ONLY. NO COMPILER / CHECKER RUN.
Full finite q_Q tomography for original V2.C2.JOINT: source indices are the
ENTIRE actual (Physical×Physical)×(Sample×Sample×Sample), not internal indices
alone. Named basis and real/imaginary pair projectors form an explicit finite
instrument alphabet. Every instrument has a separate FULL Config complement
reject. Actual preparation is the computed P4999/P4969 preparation, not a state
or protocol-return assumption. No continuum, locality or dynamics completion.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker Classical
namespace SixBirdsQGGR.Continuum.C2D3OperationalTomography

section Frame
variable {I : Type} [Fintype I] [DecidableEq I]

/-- The repeated-index settings are basis measurements. Distinct indices give
both relative phases. Ordered duplicates are harmless; the alphabet is finite. -/
abbrev Setting (I : Type) := I × I × Fin 2

def phase (p : Fin 2) : ℂ := if p=0 then 1 else Complex.I

def frameVector (s : Setting I) (a : I) : ℂ :=
  if s.1=s.2.1 then (if a=s.1 then 1 else 0)
  else if a=s.1 then 1 else if a=s.2.1 then phase s.2.2 else 0

def frameWeight (s : Setting I) : ℂ := if s.1=s.2.1 then 1 else 1/2

def frame (s : Setting I) : CMatrix I I :=
  frameWeight s • Matrix.vecMulVec (frameVector s) (star (frameVector s))

theorem frameWeight_nonnegative (s : Setting I) : 0≤frameWeight s := by
  by_cases h : s.1=s.2.1 <;> norm_num [frameWeight,h,Complex.nonneg_iff]

theorem frame_positive (s : Setting I) : (frame s).PosSemidef :=
  (Matrix.posSemidef_vecMulVec_self_star (frameVector s)).smul (frameWeight_nonnegative s)

/-- Normalization is computed from two literal coefficients, not assumed. -/
theorem frame_weighted_norm (s : Setting I) :
    frameWeight s * (∑ a, star (frameVector s a) * frameVector s a)=1 := by
  rcases s with ⟨i,j,p⟩
  by_cases hij : i=j
  · subst j
    simp (config := {congrConsts := false}) [frameWeight,frameVector]
  · have he (a : I) : star (frameVector (i,j,p) a) * frameVector (i,j,p) a =
        (if a=i then (1 : ℂ) else 0) + (if a=j then 1 else 0) := by
      by_cases hai : a=i
      · subst a; simp (config := {congrConsts := false}) [frameVector,hij]
      · by_cases haj : a=j
        · subst a
          fin_cases p <;> norm_num [frameVector,phase,hij,Ne.symm hij]
        · simp (config := {congrConsts := false}) [frameVector,hij,hai,haj]
    simp_rw (config := {congrConsts := false}) [he]
    norm_num [frameWeight,hij,Finset.sum_add_distrib]

theorem frame_square (s : Setting I) : frame s * frame s=frame s := by
  ext a b
  change (∑ k, (frameWeight s * (frameVector s a * star (frameVector s k))) *
    (frameWeight s * (frameVector s k * star (frameVector s b)))) =
      frameWeight s * (frameVector s a * star (frameVector s b))
  calc
    _ = (frameWeight s * (frameVector s a * star (frameVector s b))) *
        (frameWeight s * ∑ k, star (frameVector s k) * frameVector s k) := by
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ = _ := by rw [frame_weighted_norm,mul_one]

theorem frame_trace_one (s : Setting I) : Matrix.trace (frame s)=1 := by
  simpa (config := {congrConsts := false}) only [frame,Matrix.trace_smul,Matrix.trace_vecMulVec,dotProduct,
    Pi.star_apply,mul_comm] using frame_weighted_norm s

def frameDensity (s : Setting I) : Density I where
  matrix := frame s
  positive := frame_positive s
  trace_one := frame_trace_one s

theorem frame_complement_positive (s : Setting I) : (1-frame s).PosSemidef := by
  have hp := Matrix.posSemidef_conjTranspose_mul_self (1-frame s)
  have he : (1-frame s).conjTranspose*(1-frame s)=1-frame s := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,(frame_positive s).isHermitian.eq]
    simp (config := {congrConsts := false}) only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,frame_square]
    abel
  rwa [he] at hp

theorem frame_diagonal (i : I) (p : Fin 2) :
    frame (i,i,p)=Matrix.single i i 1 := by
  ext a b
  by_cases ha : a=i <;> by_cases hb : b=i <;>
    simp_all (config := {congrConsts := false}) [frame,frameWeight,frameVector,Matrix.vecMulVec,Matrix.single_apply,ha,hb,eq_comm]

theorem frame_pair (i j : I) (hij : i≠j) (p : Fin 2) :
    frame (i,j,p) = (1/2 : ℂ) • (Matrix.single i i 1 + Matrix.single j j 1 +
      Matrix.single i j (star (phase p)) + Matrix.single j i (phase p)) := by
  ext a b
  by_cases hai : a=i <;> by_cases haj : a=j <;>
    by_cases hbi : b=i <;> by_cases hbj : b=j <;>
      simp_all [frame,frameWeight,frameVector,Matrix.vecMulVec,Matrix.single_apply,
        Matrix.smul_apply,smul_eq_mul,phase,eq_comm] <;>
      fin_cases p <;> norm_num [phase]

theorem basis_trace (i : I) (X : CMatrix I I) :
    Matrix.trace (frame (i,i,0)*X)=X i i := by
  rw [frame_diagonal,Matrix.trace_single_mul]
  simp (config := {congrConsts := false})

theorem real_pair_trace (i j : I) (hij : i≠j) (X : CMatrix I I) :
    Matrix.trace (frame (i,j,0)*X) = (X i i+X j j+X j i+X i j)/2 := by
  rw [frame_pair i j hij]
  simp (config := {congrConsts := false}) only [Matrix.smul_mul,Matrix.add_mul,Matrix.trace_add,Matrix.trace_smul,
    Matrix.trace_single_mul,smul_eq_mul]
  norm_num [phase]
  ring

theorem imag_pair_trace (i j : I) (hij : i≠j) (X : CMatrix I I) :
    Matrix.trace (frame (i,j,1)*X) =
      (X i i+X j j-Complex.I*X j i+Complex.I*X i j)/2 := by
  rw [frame_pair i j hij]
  simp (config := {congrConsts := false}) only [Matrix.smul_mul,Matrix.add_mul,Matrix.trace_add,Matrix.trace_smul,
    Matrix.trace_single_mul,smul_eq_mul]
  norm_num [phase]
  ring

/-- A coherence control within the FULL source carrier. Reversing the
imaginary pair gives an orthogonal density: the new phase probe separates it. -/
theorem imaginary_pair_control (i j : I) (hij : i≠j) :
    Matrix.trace (frame (i,j,1)*frame (i,j,1))=1 ∧
      Matrix.trace (frame (i,j,1)*frame (j,i,1))=0 := by
  refine ⟨by rw [frame_square,frame_trace_one],?_⟩
  rw [imag_pair_trace i j hij,frame_pair j i hij.symm]
  norm_num [Matrix.smul_apply,Matrix.add_apply,Matrix.single_apply,phase,
    hij,Ne.symm hij,smul_eq_mul,Complex.I_mul_I] <;>
  ring_nf <;> norm_num [Complex.I_sq]

/-- Explicit complex inversion. The sign follows vector e_i + I e_j. -/
theorem entry_reconstruction (i j : I) (hij : i≠j) (X : CMatrix I I) :
    X i j = Matrix.trace (frame (i,j,0)*X) -
      Complex.I*Matrix.trace (frame (i,j,1)*X) +
        ((Complex.I-1)/2)*(X i i+X j j) := by
  rw [real_pair_trace i j hij,imag_pair_trace i j hij]
  ring_nf <;> norm_num [Complex.I_sq] <;> ring

/-- A literal inversion algorithm for the finite PUBLIC REAL data table. -/
def reconstruct (p : Setting I → ℝ) : CMatrix I I := fun i j =>
  if i=j then (p (i,i,0) : ℂ)
  else (p (i,j,0) : ℂ)-Complex.I*(p (i,j,1) : ℂ)+
    ((Complex.I-1)/2)*((p (i,i,0) : ℂ)+(p (j,j,0) : ℂ))

/-- Complex data are injective on ALL matrices, not just density diagonals. -/
theorem complex_frame_faithful (X Y : CMatrix I I)
    (h : ∀ s : Setting I, Matrix.trace (frame s*X)=Matrix.trace (frame s*Y)) : X=Y := by
  have hd (i : I) : X i i=Y i i := by simpa (config := {congrConsts := false}) only [basis_trace] using h (i,i,0)
  ext i j
  by_cases hij : i=j
  · subst j; exact hd i
  · rw [entry_reconstruction i j hij X,entry_reconstruction i j hij Y,
      h (i,j,0),h (i,j,1),hd i,hd j]

/-- PSD Born data are real, by the actual generic trace-positivity theorem. -/
theorem frame_born_im_zero (s : Setting I) (X : CMatrix I I) (hX : X.PosSemidef) :
    (Matrix.trace (frame s*X)).im=0 :=
  (Complex.nonneg_iff.mp (Process.trace_psd_pairing _ _ (frame_positive s) hX)).2.symm

theorem real_frame_faithful (X Y : CMatrix I I) (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (h : ∀ s : Setting I, (Matrix.trace (frame s*X)).re=(Matrix.trace (frame s*Y)).re) : X=Y := by
  apply complex_frame_faithful X Y
  intro s
  exact Complex.ext (h s) (by rw [frame_born_im_zero s X hX,frame_born_im_zero s Y hY])

theorem real_data_reconstruction (X : CMatrix I I) (hX : X.PosSemidef) :
    reconstruct (fun s => (Matrix.trace (frame s*X)).re)=X := by
  have hr (s : Setting I) : ((Matrix.trace (frame s*X)).re : ℂ)=Matrix.trace (frame s*X) := by
    apply Complex.ext
    · rfl
    · simpa (config := {congrConsts := false}) using (frame_born_im_zero s X hX).symm
  have hd (i : I) : ((X i i).re : ℂ)=X i i := by
    simpa (config := {congrConsts := false}) only [basis_trace] using hr (i,i,0)
  ext i j
  by_cases hij : i=j
  · subst j
    simp (config := {congrConsts := false}) only [reconstruct,ite_true,hr,basis_trace,hd]
  · simp (config := {congrConsts := false}) only [reconstruct,hij,ite_false,hr,basis_trace,hd]
    exact (entry_reconstruction i j hij X).symm

def sourceK (s : Setting I) (o : Fin 3) : CMatrix I I :=
  if o=0 then frame s else if o=1 then 1-frame s else 0

theorem sourceK_hermitian (s : Setting I) (o : Fin 3) : (sourceK s o).IsHermitian := by
  fin_cases o
  · exact (frame_positive s).isHermitian
  · exact (frame_complement_positive s).isHermitian
  · simp (config := {congrConsts := false}) [sourceK,Matrix.IsHermitian]

theorem sourceK_square (s : Setting I) (o : Fin 3) : sourceK s o*sourceK s o=sourceK s o := by
  fin_cases o
  · simpa (config := {congrConsts := false}) [sourceK] using frame_square s
  · change (1-frame s)*(1-frame s)=1-frame s
    calc
      _ = 1-frame s-frame s+frame s*frame s := by noncomm_ring
      _ = _ := by rw [frame_square]; abel
  · simp (config := {congrConsts := false}) [sourceK]

theorem source_complete (s : Setting I) :
    (∑ o : Fin 3, (sourceK s o).conjTranspose*sourceK s o)=1 := by
  simp_rw (config := {congrConsts := false}) [(sourceK_hermitian s _).eq,sourceK_square]
  simp (config := {congrConsts := false}) [Fin.sum_univ_succ,sourceK]

def sourceUpdate (s : Setting I) (o : Fin 3) (X : CMatrix I I) : CMatrix I I :=
  sourceK s o*X*(sourceK s o).conjTranspose

theorem source_selected_mass (s : Setting I) (X : CMatrix I I) :
    Matrix.trace (sourceUpdate s 0 X)=Matrix.trace (frame s*X) := by
  rw [sourceUpdate,Matrix.trace_mul_cycle,(sourceK_hermitian s 0).eq,sourceK_square]
  rfl

end Frame

section IsometricInstrument
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (V : CMatrix J I) (hV : IsEncoding V)

def lift (A : CMatrix I I) : CMatrix J J := V*A*V.conjTranspose

def code : CMatrix J J := V*V.conjTranspose

include hV in
theorem lift_mul (A B : CMatrix I I) : lift V A*lift V B=lift V (A*B) := by
  unfold lift
  calc
    _ = V*A*(V.conjTranspose*V)*B*V.conjTranspose := by simp (config := {congrConsts := false}) only [Matrix.mul_assoc]
    _ = _ := by rw [hV,Matrix.mul_one]; simp (config := {congrConsts := false}) only [Matrix.mul_assoc]

theorem lift_adjoint (A : CMatrix I I) : (lift V A).conjTranspose=lift V A.conjTranspose := by
  simp (config := {congrConsts := false}) only [lift,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem lift_one : lift V (1 : CMatrix I I)=code V := by simp (config := {congrConsts := false}) [lift,code]

include hV in
theorem code_square : code V*code V=code V := by
  simpa (config := {congrConsts := false}) only [lift_one,Matrix.one_mul] using lift_mul V hV (1 : CMatrix I I) 1

/-- Only this explicitly constructed source frame is lifted. A third literal
Kraus operator pays the entire ambient code complement. -/
def nativeK (s : Setting I) (o : Fin 3) : CMatrix J J :=
  if o=2 then 1-code V else lift V (sourceK s o)

include hV in
theorem native_complete (s : Setting I) :
    (∑ o : Fin 3, (nativeK V s o).conjTranspose*nativeK V s o)=1 := by
  have hc : (code V).conjTranspose=code V := by
    simp (config := {congrConsts := false}) only [code,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have hcomp : (1-code V).conjTranspose*(1-code V)=1-code V := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hc]
    simp (config := {congrConsts := false}) only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,code_square V hV]
    abel
  have hg (o : Fin 3) :
      (lift V (sourceK s o)).conjTranspose*lift V (sourceK s o)=lift V (sourceK s o) := by
    rw [lift_adjoint,(sourceK_hermitian s o).eq,lift_mul V hV,sourceK_square]
  rw [Fin.sum_univ_three]
  simp (config := {congrConsts := false}) only [nativeK,show (0 : Fin 3)≠2 by decide,show (1 : Fin 3)≠2 by decide,
    ite_false,ite_true]
  rw [hg,hg,hcomp]
  simp (config := {congrConsts := false}) only [sourceK,ite_true,show (1 : Fin 3)≠0 by decide,ite_false,lift,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,code]
  abel

include hV in
theorem native_intertwines (s : Setting I) (o : Fin 3) :
    nativeK V s o*V=V*sourceK s o := by
  delta IsEncoding at hV
  by_cases ho : o=2
  · subst o
    simp (config := {congrConsts := false}) only [nativeK,ite_true,sourceK,show (2 : Fin 3)≠0 by decide,
      show (2 : Fin 3)≠1 by decide,ite_false,Matrix.mul_zero]
    rw [Matrix.sub_mul,Matrix.one_mul,code,Matrix.mul_assoc,hV,Matrix.mul_one]
    exact sub_self V
  · simp (config := {congrConsts := false}) only [nativeK,ho,ite_false,lift,Matrix.mul_assoc,hV,Matrix.mul_one]

def nativeUpdate (s : Setting I) (o : Fin 3) (A : CMatrix J J) : CMatrix J J :=
  nativeK V s o*A*(nativeK V s o).conjTranspose

theorem native_update_positive (s : Setting I) (o : Fin 3) (A : CMatrix J J)
    (hA : A.PosSemidef) : (nativeUpdate V s o A).PosSemidef :=
  hA.mul_mul_conjTranspose_same _

theorem native_update_completely_positive {K : Type} [Fintype K] [DecidableEq K]
    (s : Setting I) (o : Fin 3) (A : CMatrix (J × K) (J × K)) (hA : A.PosSemidef) :
    (matrixAmplification (nativeUpdate V s o) A).PosSemidef := by
  have hm : nativeUpdate V s o = krausMap (fun _ : Fin 1 => nativeK V s o) := by
    funext X
    simp (config := {congrConsts := false}) only [nativeUpdate,krausMap,Fintype.sum_unique]
  rw [hm]
  exact matrixAmplification_kraus_positive _ A hA

include hV in
theorem native_total_trace (s : Setting I) (A : CMatrix J J) :
    (∑ o, Matrix.trace (nativeUpdate V s o A))=Matrix.trace A := by
  simpa (config := {congrConsts := false}) only [nativeUpdate,krausMap,Matrix.trace_sum] using
    trace_krausMap (nativeK V s) (native_complete V hV s) A

theorem native_probability_nonnegative (s : Setting I) (o : Fin 3) (ρ : Density J) :
    0≤(Matrix.trace (nativeUpdate V s o ρ.matrix)).re :=
  (Complex.nonneg_iff.mp (native_update_positive V s o ρ.matrix ρ.positive).trace_nonneg).1

include hV in
theorem native_probability_normalized (s : Setting I) (ρ : Density J) :
    (∑ o, (Matrix.trace (nativeUpdate V s o ρ.matrix)).re)=1 := by
  rw [← Complex.re_sum,native_total_trace V hV,ρ.trace_one]
  rfl

include hV in
theorem native_update_return (s : Setting I) (o : Fin 3) (X : CMatrix I I) :
    nativeUpdate V s o (lift V X)=lift V (sourceUpdate s o X) := by
  have hadj := congrArg Matrix.conjTranspose (native_intertwines V hV s o)
  simp (config := {congrConsts := false}) only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] at hadj
  unfold nativeUpdate sourceUpdate lift
  calc
    _ = (nativeK V s o*V)*X*(V.conjTranspose*(nativeK V s o).conjTranspose) := by
      simp (config := {congrConsts := false}) only [Matrix.mul_assoc]
    _ = _ := by rw [native_intertwines V hV,hadj]; simp (config := {congrConsts := false}) only [Matrix.mul_assoc]

include hV in
theorem native_mass_return (s : Setting I) (o : Fin 3) (X : CMatrix I I) :
    Matrix.trace (nativeUpdate V s o (lift V X))=Matrix.trace (sourceUpdate s o X) := by
  rw [native_update_return V hV]
  exact encoding_trace V hV _

include hV in
theorem native_selected_mass (s : Setting I) (X : CMatrix I I) :
    Matrix.trace (nativeUpdate V s 0 (lift V X))=Matrix.trace (frame s*X) := by
  rw [native_mass_return V hV,source_selected_mass]

include hV in
theorem native_reject_update_zero (s : Setting I) (X : CMatrix I I) :
    nativeUpdate V s 2 (lift V X)=0 := by
  rw [native_update_return V hV]
  simp (config := {congrConsts := false}) [sourceUpdate,sourceK,lift]

include hV in
/-- Real public reports determine EVERY source entry, including positional
coherences. No diagonal-source or product-density hypothesis is used. -/
theorem encoded_real_readout_faithful (X Y : CMatrix I I)
    (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (h : ∀ s : Setting I,
      (Matrix.trace (nativeUpdate V s 0 (lift V X))).re =
        (Matrix.trace (nativeUpdate V s 0 (lift V Y))).re) : X=Y := by
  apply real_frame_faithful X Y hX hY
  intro s
  simpa (config := {congrConsts := false}) only [native_selected_mass V hV] using h s

include hV in
theorem encoded_real_data_reconstruction (X : CMatrix I I) (hX : X.PosSemidef) :
    reconstruct (fun s => (Matrix.trace (nativeUpdate V s 0 (lift V X))).re)=X := by
  simp (config := {congrConsts := false}) only [native_selected_mass V hV]
  exact real_data_reconstruction X hX

include hV in
/-- Equal-source and equal-native tables are equivalent; this is the exact
finite full-q_Q comparison, with all three public outcomes retained. -/
theorem encoded_full_readout_iff (X Y : CMatrix I I)
    (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    (∀ (s : Setting I) (o : Fin 3),
      (Matrix.trace (nativeUpdate V s o (lift V X))).re =
        (Matrix.trace (nativeUpdate V s o (lift V Y))).re) ↔ X=Y := by
  constructor
  · intro h
    exact encoded_real_readout_faithful V hV X Y hX hY (fun s => h s 0)
  · rintro rfl s o
    rfl

end IsometricInstrument

section Protocols
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (V : CMatrix J I) (hV : IsEncoding V)

inductive Protocol (I : Type) where
  | stop : Protocol I
  | step (s : Setting I) (next : Fin 3 → Protocol I) : Protocol I

noncomputable def Leaves : Protocol I → Type
  | .stop => Unit
  | .step _ next => (o : Fin 3) × Leaves (next o)

instance leavesFinite (T : Protocol I) : Fintype (Leaves T) := by
  induction T with
  | stop => exact inferInstanceAs (Fintype Unit)
  | step s next ih =>
    letI (o : Fin 3) : Fintype (Leaves (next o)) := ih o
    exact inferInstanceAs (Fintype ((o : Fin 3) × Leaves (next o)))

noncomputable def sourceLeaf : (T : Protocol I) → Leaves T → CMatrix I I → CMatrix I I
  | .stop, _, X => X
  | .step s next, ⟨o,l⟩, X => sourceLeaf (next o) l (sourceUpdate s o X)

noncomputable def nativeLeaf : (T : Protocol I) → Leaves T → CMatrix J J → CMatrix J J
  | .stop, _, A => A
  | .step s next, ⟨o,l⟩, A => nativeLeaf (next o) l (nativeUpdate V s o A)

include hV in
theorem all_leaf_updates_return (T : Protocol I) (l : Leaves T) (X : CMatrix I I) :
    nativeLeaf V T l (lift V X)=lift V (sourceLeaf T l X) := by
  induction T generalizing X with
  | stop => rfl
  | step s next ih =>
    rcases l with ⟨o,l⟩
    simp (config := {congrConsts := false}) only [nativeLeaf,sourceLeaf,native_update_return V hV]
    exact ih o l _

include hV in
theorem all_leaf_probabilities_return (T : Protocol I) (l : Leaves T) (X : CMatrix I I) :
    Matrix.trace (nativeLeaf V T l (lift V X))=Matrix.trace (sourceLeaf T l X) := by
  rw [all_leaf_updates_return V hV]
  exact encoding_trace V hV _

theorem all_leaf_positive (T : Protocol I) (l : Leaves T) (A : CMatrix J J)
    (hA : A.PosSemidef) : (nativeLeaf V T l A).PosSemidef := by
  induction T generalizing A with
  | stop => exact hA
  | step s next ih =>
    rcases l with ⟨o,l⟩
    exact ih o l _ (native_update_positive V s o A hA)

include hV in
theorem all_leaves_total_trace (T : Protocol I) (A : CMatrix J J) :
    (∑ l : Leaves T, Matrix.trace (nativeLeaf V T l A))=Matrix.trace A := by
  induction T generalizing A with
  | stop => simp (config := {congrConsts := false}) only [Leaves,nativeLeaf,Fintype.sum_unique]
  | step s next ih =>
    change (∑ l : (o : Fin 3) × Leaves (next o),
      Matrix.trace (nativeLeaf V (next l.1) l.2 (nativeUpdate V s l.1 A))) = _
    rw [Fintype.sum_sigma]
    simp_rw (config := {congrConsts := false}) [ih]
    exact native_total_trace V hV s A

/-- A separately declared finite LocalMemory alphabet, containing precisely
the tomography settings above. Full Config is its actual memory type. -/
@[reducible] def tomographyAlphabet : Operational.LocalMemory.Alphabet where
  states := 1
  memory := fun _ => J
  memoryFinite := fun _ => inferInstance
  symbols := Fintype.card (Setting I)
  input := fun _ => 0
  output := fun _ => 0
  reports := fun _ => 3
  noise := fun _ => 1
  operator := fun a o _ => nativeK V ((Fintype.equivFin (Setting I)).symm a) o ⊗ₖ
    (1 : CMatrix Process.Qubit Process.Qubit)
  complete := fun a => by
    have hh := C2D3FiniteNativeProtocol.spectator_complete
      (nativeK V ((Fintype.equivFin (Setting I)).symm a))
      (native_complete V hV ((Fintype.equivFin (Setting I)).symm a))
    have hOne (dec : DecidableEq (J × Process.Qubit)) :
        @OfNat.ofNat (CMatrix (J × Process.Qubit) (J × Process.Qubit)) 1 (@One.toOfNat1 (CMatrix (J × Process.Qubit) (J × Process.Qubit)) (@Matrix.one (J × Process.Qubit) ℂ dec _ _)) =
        @OfNat.ofNat (CMatrix (J × Process.Qubit) (J × Process.Qubit)) 1 (@One.toOfNat1 (CMatrix (J × Process.Qubit) (J × Process.Qubit)) (@Matrix.one (J × Process.Qubit) ℂ (Classical.decEq (J × Process.Qubit)) _ _)) :=
      congrArg (fun d : DecidableEq (J × Process.Qubit) =>
        @OfNat.ofNat (CMatrix (J × Process.Qubit) (J × Process.Qubit)) 1 (@One.toOfNat1 (CMatrix (J × Process.Qubit) (J × Process.Qubit)) (@Matrix.one (J × Process.Qubit) ℂ d _ _)))
        (Subsingleton.elim dec (Classical.decEq (J × Process.Qubit)))
    rw [hOne] at hh
    rw [hOne]
    simpa (config := {congrConsts := false}) only [Fintype.sum_unique] using hh

noncomputable def compile : Protocol I → Operational.LocalMemory.Program (tomographyAlphabet V hV) 0
  | .stop => .stop 0
  | .step s next => .step ((Fintype.equivFin (Setting I)) s)
    (fun o => compile (next o))

noncomputable def compileLeaf : (T : Protocol I) → Leaves T →
    Operational.LocalMemory.Leaves (compile V hV T)
  | .stop, _ => ()
  | .step s next, ⟨o,l⟩ => ⟨o,compileLeaf (next o) l⟩

noncomputable def uncompileLeaf : (T : Protocol I) →
    Operational.LocalMemory.Leaves (compile V hV T) → Leaves T
  | .stop, _ => ()
  | .step s next, ⟨o,l⟩ => ⟨o,uncompileLeaf (next o) l⟩

theorem compileLeaf_left_inverse (T : Protocol I) (l : Leaves T) :
    uncompileLeaf V hV T (compileLeaf V hV T l)=l := by
  induction T with
  | stop => cases l; rfl
  | step s next ih =>
    rcases l with ⟨o,l⟩
    simp (config := {congrConsts := false}) only [compileLeaf,uncompileLeaf,ih o l]

theorem compileLeaf_right_inverse (T : Protocol I)
    (l : Operational.LocalMemory.Leaves (compile V hV T)) :
    compileLeaf V hV T (uncompileLeaf V hV T l)=l := by
  induction T with
  | stop => cases l; rfl
  | step s next ih =>
    rcases l with ⟨o,l⟩
    simp (config := {congrConsts := false}) only [compileLeaf,uncompileLeaf,ih o l]

theorem compiled_hidden_card (T : Protocol I) (l : Leaves T) :
    Fintype.card (Operational.LocalMemory.RawHidden (compile V hV T) (compileLeaf V hV T l))=1 := by
  induction T with
  | stop => rfl
  | step s next ih =>
    rcases l with ⟨o,l⟩
    change Fintype.card (Fin 1 × Operational.LocalMemory.RawHidden
      (compile V hV (next o)) (compileLeaf V hV (next o) l))=1
    rw [Fintype.card_prod,Fintype.card_fin,ih o l,one_mul]

noncomputable def pathOperator : (T : Protocol I) → Leaves T → CMatrix J J
  | .stop, _ => 1
  | .step s next, ⟨o,l⟩ => pathOperator (next o) l * nativeK V s o

theorem compiled_operator (T : Protocol I) (l : Leaves T)
    (h : Operational.LocalMemory.RawHidden (compile V hV T) (compileLeaf V hV T l)) :
    Operational.LocalMemory.rawOperator (compile V hV T) (compileLeaf V hV T l) h =
      pathOperator V T l ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit) := by
  induction T with
  | stop =>
    simp (config := {congrConsts := false}) only [compile,compileLeaf,Operational.LocalMemory.rawOperator,
      pathOperator,Matrix.one_kronecker_one,id_eq]
    exact congrArg (fun d : DecidableEq (J × Process.Qubit) =>
      @OfNat.ofNat (CMatrix (J × Process.Qubit) (J × Process.Qubit)) 1
        (@One.toOfNat1 (CMatrix (J × Process.Qubit) (J × Process.Qubit))
          (@Matrix.one (J × Process.Qubit) ℂ d _ _))) (Subsingleton.elim _ _)
  | step s next ih =>
    rcases l with ⟨o,l⟩
    rcases h with ⟨r,h⟩
    change Operational.LocalMemory.rawOperator _ _ h * _ = _
    rw [ih o l h]
    simp (config := {congrConsts := false}) only [tomographyAlphabet,Equiv.symm_apply_apply]
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
    rfl

theorem path_update (T : Protocol I) (l : Leaves T) (A : CMatrix J J) :
    pathOperator V T l*A*(pathOperator V T l).conjTranspose=nativeLeaf V T l A := by
  induction T generalizing A with
  | stop => simp (config := {congrConsts := false}) only [pathOperator,nativeLeaf,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  | step s next ih =>
    rcases l with ⟨o,l⟩
    simp (config := {congrConsts := false}) only [pathOperator,nativeLeaf,nativeUpdate,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    simpa (config := {congrConsts := false}) only [nativeUpdate,Matrix.mul_assoc] using ih o l (nativeUpdate V s o A)

end Protocols

section FiniteExtension
open C2D3DistributedField
variable {E P : Type} [Fintype E] [DecidableEq E] [Fintype P] [DecidableEq P]

abbrev FieldSetting := Setting (Source (E := E) (P := P))
abbrev ExtendedSymbol := Fin (Fintype.card (FieldSetting (E := E) (P := P))+1+1)

@[reducible] def extendedInput : ExtendedSymbol (E := E) (P := P) → Fin 2 :=
  Fin.cases 0 (fun _ => 1)

@[reducible] def extendedReports : ExtendedSymbol (E := E) (P := P) → ℕ :=
  Fin.cases 1 (fun b => Fin.cases
    (Fintype.card (C2D3FiniteNativeProtocol.Report (E := E) (P := P))) (fun _ => 3) b)

/-- Explicit finite union: original preparation, original diagonal read, and
ONLY the constructed full-source tomography instruments. -/
def extendedPrimitive (v : Config (E := E) (P := P) → ℂ)
    (a : ExtendedSymbol (E := E) (P := P)) :
    Fin (extendedReports a) → Fin 1 →
      CMatrix (C2D3FiniteNativeProtocol.memory (E := E) (P := P) 1 × Process.Qubit)
        (C2D3FiniteNativeProtocol.memory (E := E) (P := P) (extendedInput a) × Process.Qubit) := by
  refine Fin.cases ?_ (fun b => Fin.cases ?_ (fun t => ?_) b) a
  · exact C2D3FiniteNativeProtocol.primitive v 0
  · exact C2D3FiniteNativeProtocol.primitive v 1
  · exact fun o _ =>
      nativeK siteEncoder ((Fintype.equivFin (FieldSetting (E := E) (P := P))).symm t) o ⊗ₖ
        (1 : CMatrix Process.Qubit Process.Qubit)

theorem extendedPrimitive_complete (v : Config (E := E) (P := P) → ℂ)
    (hv : ∑ c, v c*star (v c)=1) (a : ExtendedSymbol (E := E) (P := P)) :
    (∑ o, ∑ h, (extendedPrimitive v a o h).conjTranspose*extendedPrimitive v a o h)=1 := by
  refine Fin.cases ?_ (fun b => Fin.cases ?_ (fun t => ?_) b) a
  · exact C2D3FiniteNativeProtocol.primitive_complete v hv 0
  · exact C2D3FiniteNativeProtocol.primitive_complete v hv 1
  · change (∑ o : Fin 3, ∑ _h : Fin 1,
      (nativeK siteEncoder ((Fintype.equivFin (FieldSetting (E := E) (P := P))).symm t) o ⊗ₖ
        (1 : CMatrix Process.Qubit Process.Qubit)).conjTranspose *
      (nativeK siteEncoder ((Fintype.equivFin (FieldSetting (E := E) (P := P))).symm t) o ⊗ₖ
        (1 : CMatrix Process.Qubit Process.Qubit))) = _
    have hh := C2D3FiniteNativeProtocol.spectator_complete
      (nativeK siteEncoder ((Fintype.equivFin (FieldSetting (E := E) (P := P))).symm t))
      (native_complete siteEncoder siteEncoder_isometry
        ((Fintype.equivFin (FieldSetting (E := E) (P := P))).symm t))
    have hOne (dec : DecidableEq (Config (E := E) (P := P) × Process.Qubit)) :
        @OfNat.ofNat (CMatrix (Config (E := E) (P := P) × Process.Qubit) (Config (E := E) (P := P) × Process.Qubit)) 1 (@One.toOfNat1 (CMatrix (Config (E := E) (P := P) × Process.Qubit) (Config (E := E) (P := P) × Process.Qubit)) (@Matrix.one (Config (E := E) (P := P) × Process.Qubit) ℂ dec _ _)) =
        @OfNat.ofNat (CMatrix (Config (E := E) (P := P) × Process.Qubit) (Config (E := E) (P := P) × Process.Qubit)) 1 (@One.toOfNat1 (CMatrix (Config (E := E) (P := P) × Process.Qubit) (Config (E := E) (P := P) × Process.Qubit)) (@Matrix.one (Config (E := E) (P := P) × Process.Qubit) ℂ (Classical.decEq (Config (E := E) (P := P) × Process.Qubit)) _ _)) :=
      congrArg (fun d : DecidableEq (Config (E := E) (P := P) × Process.Qubit) =>
        @OfNat.ofNat (CMatrix (Config (E := E) (P := P) × Process.Qubit) (Config (E := E) (P := P) × Process.Qubit)) 1 (@One.toOfNat1 (CMatrix (Config (E := E) (P := P) × Process.Qubit) (Config (E := E) (P := P) × Process.Qubit)) (@Matrix.one (Config (E := E) (P := P) × Process.Qubit) ℂ d _ _)))
        (Subsingleton.elim dec (Classical.decEq (Config (E := E) (P := P) × Process.Qubit)))
    rw [hOne] at hh
    rw [hOne]
    simpa (config := {congrConsts := false}) only [Fintype.sum_unique] using hh

@[reducible] def extendedAlphabet (v : Config (E := E) (P := P) → ℂ)
    (hv : ∑ c, v c*star (v c)=1) : Operational.LocalMemory.Alphabet where
  states := 2
  memory := C2D3FiniteNativeProtocol.memory
  memoryFinite := fun t => C2D3FiniteNativeProtocol.memoryFintype t
  symbols := Fintype.card (FieldSetting (E := E) (P := P))+1+1
  input := extendedInput
  output := fun _ => 1
  reports := extendedReports
  noise := fun _ => 1
  operator := extendedPrimitive v
  complete := extendedPrimitive_complete v hv

/-- The first TWO letters agree literally with P4999. Its preparation and four
readout results carry forward unchanged; no new review of them is needed. -/
theorem extended_prepare_letter (v : Config (E := E) (P := P) → ℂ) :
    extendedPrimitive v 0=C2D3FiniteNativeProtocol.primitive v 0 := rfl

theorem extended_diagonal_letter (v : Config (E := E) (P := P) → ℂ) :
    extendedPrimitive v (Fin.succ 0)=C2D3FiniteNativeProtocol.primitive v 1 := rfl

theorem extended_tomography_letter (v : Config (E := E) (P := P) → ℂ)
    (t : Fin (Fintype.card (FieldSetting (E := E) (P := P)))) :
    extendedPrimitive v (Fin.succ (Fin.succ t)) = fun o _ =>
      nativeK siteEncoder ((Fintype.equivFin (FieldSetting (E := E) (P := P))).symm t) o ⊗ₖ
        (1 : CMatrix Process.Qubit Process.Qubit) := rfl

/-- Named quantum protocols are programs in this SAME extended alphabet. -/
noncomputable def compileExtended (v : Config (E := E) (P := P) → ℂ)
    (hv : ∑ c, v c*star (v c)=1) : Protocol (Source (E := E) (P := P)) →
      Operational.LocalMemory.Program (extendedAlphabet v hv) 1
  | .stop => .stop 1
  | .step t next =>
      @Operational.LocalMemory.Program.step (extendedAlphabet v hv)
        (Fin.succ (Fin.succ ((Fintype.equivFin (FieldSetting (E := E) (P := P))) t)))
        (fun (o : Fin 3) => compileExtended v hv (next o))

def prepareThenExtended (v : Config (E := E) (P := P) → ℂ)
    (hv : ∑ c, v c*star (v c)=1) (T : Protocol (Source (E := E) (P := P))) :
    Operational.LocalMemory.Program (extendedAlphabet v hv) 0 :=
  .step 0 (fun _ => compileExtended v hv T)

end FiniteExtension

section ActualField
open C2D3DistributedField C2D3CompletedFieldReturn

abbrev ActualSource (M : ℝ) (hM : 0<M) (n : ℕ) :=
  Source (E := C2GlobalNativeSampling.Sample M hM n) (P := OriginalPhysical)

abbrev ActualConfig (M : ℝ) (hM : 0<M) (n : ℕ) :=
  Config (E := C2GlobalNativeSampling.Sample M hM n) (P := OriginalPhysical)

/-- ALL internal AND all three sampled-position indices occur in the setting. -/
abbrev ActualSetting (M : ℝ) (hM : 0<M) (n : ℕ) := Setting (ActualSource M hM n)

def actualTomographyAlphabet (M : ℝ) (hM : 0<M) (n : ℕ) :=
  tomographyAlphabet (siteEncoder (E := C2GlobalNativeSampling.Sample M hM n)
    (P := OriginalPhysical)) siteEncoder_isometry

def actualExtendedAlphabet (M : ℝ) (hM : 0<M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (n : ℕ) (hg : goodStage M hM z hz n) :
    Operational.LocalMemory.Alphabet :=
  extendedAlphabet (siteKet M hM z hz n) (siteKet_normalized M hM z hz n hg)

theorem actual_extended_programs_complete (M : ℝ) (hM : 0<M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (n : ℕ) (hg : goodStage M hM z hz n) (t : Fin 2)
    (T : Operational.LocalMemory.Program (actualExtendedAlphabet M hM z hz n hg) t) :
    (∑ l, ∑ h, (Operational.LocalMemory.rawOperator T l h).conjTranspose*
      Operational.LocalMemory.rawOperator T l h)=1 :=
  Operational.LocalMemory.raw_complete T

/-- Source density is computed from actual full D3 and actual sampled modes. -/
def actualSourceDensity (M : ℝ) (hM : 0<M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (n : ℕ) (hg : goodStage M hM z hz n) :
    Density (ActualSource M hM n) :=
  (D3CountingMatter.fullState (finiteParameter M hM z hz n).1
    (finiteParameter M hM z hz n).2).tensor
    (positionState _ _ _
      (coefficient_weight_one _ (actualMode_unit M hM z hz n hg 0))
      (coefficient_weight_one _ (actualMode_unit M hM z hz n hg 1))
      (coefficient_weight_one _ (actualMarker_unit M hM z hz n hg)))

theorem actual_field_is_encoded_source (M : ℝ) (hM : 0<M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (n : ℕ) (hg : goodStage M hM z hz n) :
    (actualFieldState M hM z hz n hg).matrix =
      lift siteEncoder (actualSourceDensity M hM z hz n hg).matrix := rfl

/-- Same independently computed preparation; no new endpoint-state field. -/
theorem actual_preparation_tomography_square (M : ℝ) (hM : 0<M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (n : ℕ) (hg : goodStage M hM z hz n)
    (s : ActualSetting M hM n) (o : Fin 3) :
    nativeUpdate siteEncoder s o
      (C2D3FiniteNativeProtocol.prepareColumn (siteKet M hM z hz n) *
        (1 : CMatrix Unit Unit) *
        (C2D3FiniteNativeProtocol.prepareColumn (siteKet M hM z hz n)).conjTranspose) =
      lift siteEncoder (sourceUpdate s o (actualSourceDensity M hM z hz n hg).matrix) := by
  rw [C2D3FiniteNativeProtocol.actual_preparation_full_density,actual_field_is_encoded_source]
  exact native_update_return siteEncoder siteEncoder_isometry s o _

theorem actual_preparation_probability_square (M : ℝ) (hM : 0<M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (n : ℕ) (hg : goodStage M hM z hz n)
    (s : ActualSetting M hM n) (o : Fin 3) :
    Matrix.trace (nativeUpdate siteEncoder s o
      (C2D3FiniteNativeProtocol.prepareColumn (siteKet M hM z hz n) *
        (1 : CMatrix Unit Unit) *
        (C2D3FiniteNativeProtocol.prepareColumn (siteKet M hM z hz n)).conjTranspose)) =
      Matrix.trace (sourceUpdate s o (actualSourceDensity M hM z hz n hg).matrix) := by
  rw [actual_preparation_tomography_square]
  exact encoding_trace siteEncoder siteEncoder_isometry _

/-- This output includes entries between different positions in any of THREE
spatial registers. It is not just reconstruction of a matter marginal. -/
theorem actual_original_source_reconstruction (M : ℝ) (hM : 0<M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (n : ℕ) (hg : goodStage M hM z hz n) :
    reconstruct (fun s : ActualSetting M hM n =>
      (Matrix.trace (nativeUpdate siteEncoder s 0 (actualFieldState M hM z hz n hg).matrix)).re)=
      (actualSourceDensity M hM z hz n hg).matrix := by
  rw [actual_field_is_encoded_source]
  exact encoded_real_data_reconstruction siteEncoder siteEncoder_isometry _
    (actualSourceDensity M hM z hz n hg).positive

theorem actual_native_field_reconstruction (M : ℝ) (hM : 0<M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (n : ℕ) (hg : goodStage M hM z hz n) :
    lift siteEncoder (reconstruct (fun s : ActualSetting M hM n =>
      (Matrix.trace (nativeUpdate siteEncoder s 0 (actualFieldState M hM z hz n hg).matrix)).re)) =
      (actualFieldState M hM z hz n hg).matrix := by
  rw [actual_original_source_reconstruction,actual_field_is_encoded_source]

theorem actual_original_material_from_reports (M : ℝ) (hM : 0<M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (n : ℕ) (hg : goodStage M hM z hz n) :
    partialTraceRight (reconstruct (fun s : ActualSetting M hM n =>
      (Matrix.trace (nativeUpdate siteEncoder s 0 (actualFieldState M hM z hz n hg).matrix)).re)) =
      (D3CountingMatter.fullState (finiteParameter M hM z hz n).1
        (finiteParameter M hM z hz n).2).matrix := by
  rw [actual_original_source_reconstruction]
  exact C2TensorRegions.tensor_trace_right _ _

theorem actual_all_protocol_updates_return (M : ℝ) (hM : 0<M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (n : ℕ) (hg : goodStage M hM z hz n)
    (T : Protocol (ActualSource M hM n)) (l : Leaves T) :
    nativeLeaf siteEncoder T l (actualFieldState M hM z hz n hg).matrix =
      lift siteEncoder (sourceLeaf T l (actualSourceDensity M hM z hz n hg).matrix) := by
  rw [actual_field_is_encoded_source]
  exact all_leaf_updates_return siteEncoder siteEncoder_isometry T l _

/-- The full quantum comparison is proved for EVERY pair of source densities,
not merely the D3 subfamily; carrier identification then supplies applicability. -/
theorem actual_full_quantum_readout_iff (M : ℝ) (hM : 0<M) (n : ℕ)
    (ρ σ : Density (ActualSource M hM n)) :
    (∀ (s : ActualSetting M hM n) (o : Fin 3),
      (Matrix.trace (nativeUpdate siteEncoder s o (lift siteEncoder ρ.matrix))).re =
        (Matrix.trace (nativeUpdate siteEncoder s o (lift siteEncoder σ.matrix))).re) ↔
      ρ.matrix=σ.matrix :=
  encoded_full_readout_iff siteEncoder siteEncoder_isometry ρ.matrix σ.matrix ρ.positive σ.positive

/-- In particular, full native field density, including positional coherences,
is determined on the ACTUAL original family by its finite public table. -/
theorem actual_d3_fields_determined (M : ℝ) (hM : 0<M) (n : ℕ)
    (z w : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (hw : D3CountingMatter.chart w) (hgz : goodStage M hM z hz n) (hgw : goodStage M hM w hw n)
    (h : ∀ s : ActualSetting M hM n,
      (Matrix.trace (nativeUpdate siteEncoder s 0 (actualFieldState M hM z hz n hgz).matrix)).re =
        (Matrix.trace (nativeUpdate siteEncoder s 0 (actualFieldState M hM w hw n hgw).matrix)).re) :
    (actualSourceDensity M hM z hz n hgz).matrix=(actualSourceDensity M hM w hw n hgw).matrix ∧
      (actualFieldState M hM z hz n hgz).matrix=(actualFieldState M hM w hw n hgw).matrix := by
  have hs := encoded_real_readout_faithful siteEncoder siteEncoder_isometry
    (actualSourceDensity M hM z hz n hgz).matrix (actualSourceDensity M hM w hw n hgw).matrix
    (actualSourceDensity M hM z hz n hgz).positive (actualSourceDensity M hM w hw n hgw).positive
    (by simpa (config := {congrConsts := false}) only [actual_field_is_encoded_source] using h)
  exact ⟨hs,by rw [actual_field_is_encoded_source,actual_field_is_encoded_source,hs]⟩

end ActualField
end SixBirdsQGGR.Continuum.C2D3OperationalTomography

end
