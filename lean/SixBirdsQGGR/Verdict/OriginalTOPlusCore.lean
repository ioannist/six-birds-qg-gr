import Lean.Util.CollectAxioms
import SixBirdsQGGR.Verdict.OriginalPositiveWitness

/-! P6183 proposed source ONLY; no compiler or axiom checks have been run.
The native bus is unchanged. Three local product instructions synthesize a
14-letter temporal operation on that SAME M. No desired label is a data field.
The larger apparatus allowance is explicit: 131072 adopted invocations.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Verdict.OriginalTOPlusCore
open Process Mediation Packages ConcreteSemantics FixedMediatorWords

abbrev Pair := Process.Qubit × Process.Qubit
abbrev Native := Classification.Path × Process.Qubit

/-- Rational-complex phased Hadamard, exp(i*pi/4) H. -/
def k : CMatrix Process.Qubit Process.Qubit := fun i j =>
  if i=1 ∧ j=1 then -(1+Complex.I)/2 else (1+Complex.I)/2
def a : CMatrix Process.Qubit Process.Qubit := Classification.pauliX
def b : CMatrix Process.Qubit Process.Qubit := fun i j =>
  if i=1 ∧ j=0 then -(1+Complex.I)/2 else (1+Complex.I)/2

theorem k_unitary : IsEncoding k := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [map_ofNat,map_div₀,Complex.div_re,Complex.div_im,k,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,
      Fin.sum_univ_two,Complex.ext_iff,Complex.mul_re,Complex.mul_im]
theorem a_unitary : IsEncoding a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [a,Classification.pauliX,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.one_apply,Fin.sum_univ_two]
theorem b_unitary : IsEncoding b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [map_ofNat,map_div₀,Complex.div_re,Complex.div_im,b,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,
      Fin.sum_univ_two,Complex.ext_iff,Complex.mul_re,Complex.mul_im]

def localBranch (c : Process.Qubit) : CMatrix Process.Qubit Process.Qubit := if c=0 then b*a else a*b
theorem branch_unitary (c : Process.Qubit) : IsEncoding (localBranch c) := by
  dsimp [localBranch]
  split_ifs
  · exact encoding_mul _ _ b_unitary a_unitary
  · exact encoding_mul _ _ a_unitary b_unitary

/-- Matter first, mediator second, matching NativeAlphabet.operation. -/
def temporalGate : CMatrix Pair Pair :=
  (ControlledSchur.controlled localBranch).submatrix (Equiv.prodComm Process.Qubit Process.Qubit)
    (Equiv.prodComm Process.Qubit Process.Qubit)

theorem reindex_unitary {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (U : CMatrix I I) (hU : IsEncoding U) (e : J ≃ I) :
    IsEncoding (U.submatrix e e) := by
  change (U.submatrix e e)ᴴ*U.submatrix e e=1
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
  rw [show Uᴴ*U=1 from hU,Matrix.submatrix_one_equiv]
theorem temporalGate_unitary : IsEncoding temporalGate :=
  reindex_unitary _ (ControlledSchur.controlled_isometry localBranch branch_unitary) _

def kmatter : CMatrix Pair Pair := k ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit)
def kmediator : CMatrix Pair Pair := (1 : CMatrix Process.Qubit Process.Qubit) ⊗ₖ k
theorem tensor_unitary (A B : CMatrix Process.Qubit Process.Qubit)
    (hA : IsEncoding A) (hB : IsEncoding B) : IsEncoding (A ⊗ₖ B) := by
  change (A ⊗ₖ B)ᴴ*(A ⊗ₖ B)=1
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
    show Aᴴ*A=1 from hA,show Bᴴ*B=1 from hB,Matrix.one_kronecker_one]
theorem kmatter_unitary : IsEncoding kmatter := tensor_unitary k 1 k_unitary (by simp [IsEncoding])
theorem kmediator_unitary : IsEncoding kmediator := tensor_unitary 1 k (by simp [IsEncoding]) k_unitary

def alphabet : ProcessEmbedding.NativeAlphabet (Fin 5) Process.Qubit where
  lab c := if c=0 ∨ c=2 then .a else .b
  operation c := if c=0 then PositiveBusBridge.alphabet.operation 0
    else if c=1 then PositiveBusBridge.alphabet.operation 1
    else if c=4 then kmediator else kmatter
  unitary c := by
    fin_cases c
    · exact PositiveBusBridge.alphabet.unitary 0
    · exact PositiveBusBridge.alphabet.unitary 1
    · exact kmatter_unitary
    · exact kmatter_unitary
    · exact kmediator_unitary

def oldCode (c : Fin 2) : Fin 5 := ⟨c.val,by omega⟩
def word : List (Fin 5) := [0,1,0,1]
def aWord : List (Fin 5) := [2,0,2,0,2]
def bWord : List (Fin 5) := [3,4,1,4,3,4,1,4,3]
def temporalWord : List (Fin 5) := aWord++bWord

theorem old_operation (c : Fin 2) : alphabet.operation (oldCode c)=PositiveBusBridge.alphabet.operation c := by
  fin_cases c <;> rfl
theorem old_global (c : Fin 2) : ProcessEmbedding.globalOperation alphabet (oldCode c)=
    ProcessEmbedding.globalOperation PositiveBusBridge.alphabet c := by
  fin_cases c <;> rfl
theorem old_circuit (s : List (Fin 2)) : ProcessEmbedding.circuit alphabet (s.map oldCode)=
    ProcessEmbedding.circuit PositiveBusBridge.alphabet s := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    change ProcessEmbedding.circuit alphabet (s.map oldCode)*
      ProcessEmbedding.globalOperation alphabet (oldCode c)=_
    rw [ih,old_global]
    rfl
theorem native_operator : ProcessEmbedding.circuit alphabet word=
    PositiveBusBridge.cz ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit) := by
  have h := old_circuit PositiveBusBridge.word
  change ProcessEmbedding.circuit alphabet word=_ at h
  exact h.trans PositiveBusBridge.actual_bus_operator

def embedA (U : CMatrix Pair Pair) : CMatrix Native Native :=
  ((1 : CMatrix Process.Qubit Process.Qubit) ⊗ₖ U).submatrix agLayout agLayout
def embedB (U : CMatrix Pair Pair) : CMatrix Native Native :=
  ((1 : CMatrix Process.Qubit Process.Qubit) ⊗ₖ U).submatrix bgLayout bgLayout
theorem embedA_mul (U V : CMatrix Pair Pair) : embedA (U*V)=embedA U*embedA V := by
  rw [embedA,embedA,embedA,Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul,Matrix.one_mul]
theorem embedB_mul (U V : CMatrix Pair Pair) : embedB (U*V)=embedB U*embedB V := by
  rw [embedB,embedB,embedB,Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul,Matrix.one_mul]

/-- The only new local synthesis calculation. All coefficients are in Q(i). -/
theorem local_x_to_z : kmediator*PositiveBusBridge.alphabet.operation 1*kmediator=
    Complex.I • PositiveBusBridge.alphabet.operation 0 := by
  delta PositiveBusBridge.alphabet
  ext ⟨i,c⟩ ⟨j,d⟩
  fin_cases i <;> fin_cases c <;> fin_cases j <;> fin_cases d <;>
    norm_num [kmediator,k,
      RetainedQubitFamilies.xSwitch,RetainedQubitFamilies.zSwitch,
      ControlledSchur.controlled,Classification.pauliX,Classification.pauliZ,
      Matrix.mul_apply,Matrix.kroneckerMap_apply,Matrix.one_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.smul_apply,smul_eq_mul,
      Complex.ext_iff,Complex.mul_re,Complex.mul_im]

def localAProduct : CMatrix Pair Pair := kmatter*PositiveBusBridge.alphabet.operation 0*
  kmatter*PositiveBusBridge.alphabet.operation 0*kmatter
/-! P6189 SOURCE ONLY, UNCOMPILED.
Insert in OriginalTOPlusCore AFTER def localAProduct and BEFORE theorem
local_a_synthesis. Existing namespace/noncomputable/open declarations suffice.
Only helpers immediately used by the two unchanged operator proof bodies.
-/

/-- Same-mediator block map, in actual (target,M) index order. -/
def p6189_blocks {X : Type*} [Fintype X] [DecidableEq X]
    (U : Process.Qubit → CMatrix X X) :
    CMatrix (X × Process.Qubit) (X × Process.Qubit) :=
  (ControlledSchur.controlled U).submatrix (Equiv.prodComm X Process.Qubit)
    (Equiv.prodComm X Process.Qubit)

theorem p6189_blocks_mul {X : Type*} [Fintype X] [DecidableEq X]
    (U V : Process.Qubit → CMatrix X X) :
    p6189_blocks U*p6189_blocks V=p6189_blocks (fun c => U c*V c) := by
  unfold p6189_blocks
  rw [Matrix.submatrix_mul_equiv,ControlledSchur.controlled_mul]

theorem p6189_blocks_smul {X : Type*} [Fintype X] [DecidableEq X]
    (z : ℂ) (U : Process.Qubit → CMatrix X X) :
    p6189_blocks (fun c => z • U c)=z • p6189_blocks U := by
  ext ⟨x,c⟩ ⟨y,d⟩
  by_cases h : c=d <;>
    simp [p6189_blocks,ControlledSchur.controlled,Matrix.submatrix_apply,
      Matrix.smul_apply,smul_eq_mul,h]

def p6189_zBranch (c : Process.Qubit) : CMatrix Process.Qubit Process.Qubit :=
  if c=0 then 1 else Classification.pauliZ

theorem p6189_kmatter_blocks : kmatter=p6189_blocks (fun _ => k) := by
  ext ⟨x,c⟩ ⟨y,d⟩
  by_cases h : c=d <;>
    simp [kmatter,p6189_blocks,ControlledSchur.controlled,Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply,Matrix.one_apply,h]

/-- CZ is diagonal and symmetric between its two qubits. No matrix products
are expanded here: only sixteen constant entries are compared. -/
theorem p6189_z_blocks : PositiveBusBridge.alphabet.operation 0=p6189_blocks p6189_zBranch := by
  delta PositiveBusBridge.alphabet
  ext ⟨x,c⟩ ⟨y,d⟩
  fin_cases x <;> fin_cases c <;> fin_cases y <;> fin_cases d <;>
    norm_num [RetainedQubitFamilies.zSwitch,
      ControlledSchur.controlled,p6189_blocks,p6189_zBranch,Classification.pauliZ,
      Matrix.submatrix_apply,Matrix.one_apply]

/-- These four leaves expand at most THREE 2x2 factors, never a 4x4 product. -/
theorem p6189_k_sq : k*k=Complex.I • (1 : CMatrix Process.Qubit Process.Qubit) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [k,Matrix.mul_apply,Matrix.one_apply,Matrix.smul_apply,
      smul_eq_mul,Fin.sum_univ_two,Complex.ext_iff,Complex.mul_re,Complex.mul_im]

theorem p6189_ba : b*a=k := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [k,a,b,Classification.pauliX,Matrix.mul_apply,
      Fin.sum_univ_two,Complex.ext_iff,Complex.mul_re,Complex.mul_im]

theorem p6189_zk : Classification.pauliZ*k=b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [k,b,Classification.pauliZ,Matrix.mul_apply,
      Fin.sum_univ_two,Complex.ext_iff,Complex.mul_re,Complex.mul_im]

theorem p6189_kzk : k*Classification.pauliZ*k=Complex.I • a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [k,a,Classification.pauliX,Classification.pauliZ,Matrix.mul_apply,
      Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_two,
      Complex.ext_iff,Complex.mul_re,Complex.mul_im]

theorem p6189_local_branch (c : Process.Qubit) :
    k*p6189_zBranch c*k*p6189_zBranch c*k=Complex.I • localBranch c := by
  fin_cases c
  · change k*1*k*1*k=Complex.I • (b*a)
    simp only [Matrix.mul_one]
    rw [p6189_k_sq,p6189_ba,Matrix.smul_mul,Matrix.one_mul]
  · change k*Classification.pauliZ*k*Classification.pauliZ*k=Complex.I • (a*b)
    rw [p6189_kzk,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_assoc,p6189_zk]

/-- Spectator identities return the two actual embeddings to M-controlled
AB blocks. These entry proofs have no sums and need no bit enumeration. -/
theorem p6189_embedA_blocks (U : Process.Qubit → CMatrix Process.Qubit Process.Qubit) :
    embedA (p6189_blocks U)=p6189_blocks
      (fun c => U c ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit)) := by
  ext ⟨⟨a0,b0⟩,c⟩ ⟨⟨a1,b1⟩,d⟩
  by_cases hM : c=d <;> by_cases hB : b0=b1 <;>
    simp [embedA,p6189_blocks,ControlledSchur.controlled,agLayout,
      Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.one_apply,hM,hB]

theorem p6189_embedB_blocks (V : Process.Qubit → CMatrix Process.Qubit Process.Qubit) :
    embedB (p6189_blocks V)=p6189_blocks
      (fun c => (1 : CMatrix Process.Qubit Process.Qubit) ⊗ₖ V c) := by
  ext ⟨⟨a0,b0⟩,c⟩ ⟨⟨a1,b1⟩,d⟩
  by_cases hM : c=d <;>
    simp [embedB,p6189_blocks,ControlledSchur.controlled,bgLayout,
      Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.one_apply,hM]

theorem p6189_embedA_smul (z : ℂ) (U : CMatrix Pair Pair) :
    embedA (z • U)=z • embedA U := by
  ext x y
  simp only [embedA,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,
    Matrix.smul_apply,smul_eq_mul]
  ring
theorem p6189_embedB_smul (z : ℂ) (U : CMatrix Pair Pair) :
    embedB (z • U)=z • embedB U := by
  ext x y
  simp only [embedB,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,
    Matrix.smul_apply,smul_eq_mul]
  ring

/-- Mixed Kronecker multiplication removes all spectator sums at once.
The order is B*A because the chronological A word is executed first. -/
theorem p6189_local_tensor (U V : Process.Qubit → CMatrix Process.Qubit Process.Qubit) :
    embedB (p6189_blocks V)*embedA (p6189_blocks U)=
      p6189_blocks (fun c => U c ⊗ₖ V c) := by
  rw [p6189_embedB_blocks,p6189_embedA_blocks,p6189_blocks_mul]
  congr 1
  funext c
  rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

theorem local_a_synthesis : localAProduct=Complex.I • temporalGate := by
  -- Preserve the complete 4x4 identity; evaluate only its two 2x2 M blocks.
  change kmatter*PositiveBusBridge.alphabet.operation 0*kmatter*
    PositiveBusBridge.alphabet.operation 0*kmatter=Complex.I • temporalGate
  simp only [p6189_kmatter_blocks,p6189_z_blocks,p6189_blocks_mul]
  have hbranches :
      (fun c : Process.Qubit => k*p6189_zBranch c*k*p6189_zBranch c*k)=
        (fun c => Complex.I • localBranch c) :=
    funext p6189_local_branch
  rw [hbranches,p6189_blocks_smul]
  rfl

theorem a_circuit : ProcessEmbedding.circuit alphabet aWord=embedA localAProduct := by
  change (((((1 : CMatrix Native Native)*embedA kmatter)*embedA
    (PositiveBusBridge.alphabet.operation 0))*embedA kmatter)*embedA
    (PositiveBusBridge.alphabet.operation 0))*embedA kmatter=embedA localAProduct
  simp only [Matrix.one_mul,← embedA_mul]
  rfl
theorem b_circuit : ProcessEmbedding.circuit alphabet bWord=embedB (-localAProduct) := by
  change (((((((((1 : CMatrix Native Native)*embedB kmatter)*embedB kmediator)*embedB
    (PositiveBusBridge.alphabet.operation 1))*embedB kmediator)*embedB kmatter)*embedB kmediator)*embedB
    (PositiveBusBridge.alphabet.operation 1))*embedB kmediator)*embedB kmatter=embedB (-localAProduct)
  simp only [Matrix.one_mul,← embedB_mul]
  congr 1
  have hgroup : kmatter*kmediator*PositiveBusBridge.alphabet.operation 1*kmediator*kmatter*
      kmediator*PositiveBusBridge.alphabet.operation 1*kmediator*kmatter=
      kmatter*(kmediator*PositiveBusBridge.alphabet.operation 1*kmediator)*kmatter*
      (kmediator*PositiveBusBridge.alphabet.operation 1*kmediator)*kmatter := by
    simp only [Matrix.mul_assoc]
  rw [hgroup,local_x_to_z]
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul,Complex.I_mul_I,neg_one_smul]
  rw [neg_mul]
  rfl

theorem circuit_append (s t : List (Fin 5)) : ProcessEmbedding.circuit alphabet (s++t)=
    ProcessEmbedding.circuit alphabet t*ProcessEmbedding.circuit alphabet s := by
  induction s with
  | nil =>
    change ProcessEmbedding.circuit alphabet t=ProcessEmbedding.circuit alphabet t*1
    exact (Matrix.mul_one _).symm
  | cons c s ih =>
    change ProcessEmbedding.circuit alphabet (s++t)*ProcessEmbedding.globalOperation alphabet c=
      ProcessEmbedding.circuit alphabet t*(ProcessEmbedding.circuit alphabet s*
        ProcessEmbedding.globalOperation alphabet c)
    rw [ih,Matrix.mul_assoc]

def temporalOperation : CMatrix (Process.Qubit × Classification.Path) (Process.Qubit × Classification.Path) :=
  ControlledSchur.controlled (fun c => localBranch c ⊗ₖ localBranch c)
theorem temporalOperation_unitary : IsEncoding temporalOperation :=
  ControlledSchur.controlled_isometry _ (fun c => tensor_unitary _ _ (branch_unitary c) (branch_unitary c))

/-- Tensor/index-order bridge: true on EVERY input matrix, not a point-state fit. -/
theorem temporal_operator : ProcessEmbedding.circuit alphabet temporalWord=
    temporalOperation.submatrix (Equiv.prodComm Classification.Path Process.Qubit)
      (Equiv.prodComm Classification.Path Process.Qubit) := by
  -- Full 8x8 operator return through controlled blocks, no global entry expansion.
  rw [temporalWord,circuit_append,a_circuit,b_circuit]
  simp only [local_a_synthesis]
  have hneg : -(Complex.I • temporalGate)=(-Complex.I) • temporalGate := by
    rw [neg_smul]
  rw [hneg,p6189_embedB_smul,p6189_embedA_smul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have hphase : (-Complex.I)*Complex.I=(1 : ℂ) := by
    norm_num [Complex.I_mul_I]
  rw [hphase,one_smul]
  change embedB (p6189_blocks localBranch)*embedA (p6189_blocks localBranch)=
    p6189_blocks (fun c => localBranch c ⊗ₖ localBranch c)
  exact p6189_local_tensor localBranch localBranch

abbrev core : FrozenCarrier.Theory :=
  ⟨2,by norm_num,5,alphabet,word,none,.shared 1 PositiveBusBridge.layout,.quantum⟩
def toOldPreparation (p : FrozenCarrier.Preparation core) : FrozenCarrier.Preparation PositiveBusBridge.core :=
  ⟨p.matter,p.mediator,p.target,p.target_normalized⟩
def fromOldPreparation (p : FrozenCarrier.Preparation PositiveBusBridge.core) : FrozenCarrier.Preparation core :=
  ⟨p.matter,p.mediator,p.target,p.target_normalized⟩
theorem native_matrix (p : FrozenCarrier.Preparation core) :
    (FrozenCarrier.nativeOutput core p).matrix=
      (FrozenCarrier.nativeOutput PositiveBusBridge.core (toOldPreparation p)).matrix := by
  change ProcessEmbedding.circuit alphabet word*(p.matter.matrix ⊗ₖ p.mediator.matrix)*
    (ProcessEmbedding.circuit alphabet word)ᴴ=
      ProcessEmbedding.circuit PositiveBusBridge.alphabet PositiveBusBridge.word*
        (p.matter.matrix ⊗ₖ p.mediator.matrix)*
        (ProcessEmbedding.circuit PositiveBusBridge.alphabet PositiveBusBridge.word)ᴴ
  rw [native_operator,PositiveBusBridge.actual_bus_operator]
theorem control_matrix (p : FrozenCarrier.Preparation core) :
    (FrozenCarrier.orderControl core p).matrix=p.mediator.matrix := by
  ext i j
  change (∑ k : Fin 1,p.mediator.matrix i j)=p.mediator.matrix i j
  simp
theorem raw_readout (p : FrozenCarrier.Preparation core) : FrozenCarrier.jointReadout core p=
    FrozenCarrier.jointReadout PositiveBusBridge.core (toOldPreparation p) :=
  Prod.ext (native_matrix p) rfl

def temporal : TemporalSource := {OriginalNullWitness.temporal with
  a1 := ⟨a,a_unitary⟩, b1 := ⟨b,b_unitary⟩,
  a2 := ⟨a,a_unitary⟩, b2 := ⟨b,b_unitary⟩,
  operation := temporalOperation,legal := temporalOperation_unitary}

/-- Reuse exactly the accepted event/choice/localization laws. -/
theorem actual_zych_law : ZychPrimitiveLaw temporal := by
  refine ⟨?_,OriginalNullWitness.actual_zych_law.2⟩
  change ControlledSchur.controlled (fun c => localBranch c ⊗ₖ localBranch c)=
    ControlledSchur.controlled (orderBranch temporal)
  congr 1
  funext c
  dsimp [localBranch,orderBranch,temporal]
  split_ifs <;> rfl

def queryOfOld : Query PositiveBusBridge.core → Query core
  | .native E => .native E
  | .order E => .order E

def generator (c : Fin 5) : CMatrix Pair Pair :=
  if c=0 then PositivePackage.Physics.zGenerator
  else if c=1 then PositivePackage.Physics.xGenerator else 0
def model : Model where
  core := core
  point := fromOldPreparation PositivePackage.Frame.model.point
  domain := ⟨none,none,none,true⟩
  referenceMediator := PositivePackage.Frame.model.referenceMediator
  temporal := temporal
  temporalWord := temporalWord
  force := PositivePackage.Physics.force
  spectral := OriginalNullWitness.spectral
  access := ⊤
  pathSectorCount := 1
  pathSector _ := 0
  generator := generator
  gravityCode c := if c=0 ∨ c=1 then true else false
  duration c := if c=0 ∨ c=1 then Real.pi else 0
  contextCount := 0
  contexts := Fin.elim0
  menu := PositivePackage.Frame.menu.map queryOfOld
  capacity := 131072

theorem actual_generator_law : GeneratorLaw model := by
  have hd (d : Fin 5) : 0 ≤ model.duration d := by
    change 0 ≤ (if d=0 ∨ d=1 then Real.pi else 0)
    split_ifs
    · exact Real.pi_pos.le
    · exact le_rfl
  intro c
  fin_cases c
  · exact PositivePackage.Physics.actual_generator_law (0 : Process.Qubit)
  · exact PositivePackage.Physics.actual_generator_law (1 : Process.Qubit)
  · refine ⟨by change (0 : CMatrix Pair Pair).IsHermitian; exact Matrix.isHermitian_zero,hd _,?_,?_⟩
    · intro h; change false=true at h; cases h
    · intro _; exact ⟨k,1,k_unitary,by simp [IsEncoding],rfl⟩
  · refine ⟨by change (0 : CMatrix Pair Pair).IsHermitian; exact Matrix.isHermitian_zero,hd _,?_,?_⟩
    · intro h; change false=true at h; cases h
    · intro _; exact ⟨k,1,k_unitary,by simp [IsEncoding],rfl⟩
  · refine ⟨by change (0 : CMatrix Pair Pair).IsHermitian; exact Matrix.isHermitian_zero,hd _,?_,?_⟩
    · intro h; change false=true at h; cases h
    · intro _; exact ⟨1,k,by simp [IsEncoding],k_unitary,rfl⟩

theorem actual_shared_temporal : SharedWordLaw model := by
  refine ⟨1,PositiveBusBridge.layout,rfl,?_⟩
  rw [show ProcessEmbedding.circuit model.core.alphabet model.temporalWord=
    temporalOperation.submatrix (Equiv.prodComm Classification.Path Process.Qubit)
      (Equiv.prodComm Classification.Path Process.Qubit) from temporal_operator]
  ext ⟨x,c⟩ ⟨y,d⟩
  change temporalOperation (c,x) (d,y)=temporalOperation (c,x) (d,y)*(1 : ℂ)
  exact (mul_one _).symm

theorem allowed_iff (p : FrozenCarrier.Preparation core) : allowed model p ↔
    allowed PositivePackage.Frame.model (toOldPreparation p) := by
  change (True ∧ True ∧ True ∧ True ∧ (true=true → ∀ c,
    0<((FrozenCarrier.orderControl core {model.point with mediator := p.mediator}).matrix c c).re)) ↔
      allowed PositiveBusBridge.model (toOldPreparation p)
  rw [control_matrix,PositiveBusBridge.allowed_iff]
  simp
  change (0 < (p.mediator.matrix 0 0).re ∧ 0 < (p.mediator.matrix 1 1).re) ↔
    ∀ c : Process.Qubit, 0 < (p.mediator.matrix c c).re
  constructor
  · intro h c
    fin_cases c
    · exact h.1
    · exact h.2
  · intro h
    exact ⟨h 0,h 1⟩

def preparationEquiv : Preparation model ≃ Preparation PositivePackage.Frame.model where
  toFun p := ⟨toOldPreparation p.val,(allowed_iff p.val).mp p.property⟩
  invFun p := ⟨fromOldPreparation p.val,(allowed_iff _).mpr p.property⟩
  left_inv p := by rcases p with ⟨⟨matter,mediator,target,ht⟩,hp⟩; rfl
  right_inv p := by rcases p with ⟨⟨matter,mediator,target,ht⟩,hp⟩; rfl

/-- Earned full matrix-image carrier equivalence, arbitrary AB density,
normalized complex target and every coherent positive-diagonal M retained. -/
def stateEquiv : State model ≃ State PositivePackage.Frame.model where
  toFun j := ⟨j.val,by
    obtain ⟨p,hp⟩ := j.property
    exact ⟨preparationEquiv p,(raw_readout p.val).symm.trans hp⟩⟩
  invFun j := ⟨j.val,by
    obtain ⟨p,hp⟩ := j.property
    exact ⟨preparationEquiv.symm p,(raw_readout _).trans hp⟩⟩
  left_inv j := Subtype.ext rfl
  right_inv j := Subtype.ext rfl

theorem stateEquiv_val (j : State model) : (stateEquiv j).val=j.val := rfl
theorem quantum_return (j : State model) : quantum model j=
    quantum PositivePackage.Frame.model (stateEquiv j) := rfl
theorem geometry_return (j : State model) : geometry model j=
    geometry PositivePackage.Frame.model (stateEquiv j) := rfl
theorem comparison_return (j : State model) : comparison model j=
    comparison PositivePackage.Frame.model (stateEquiv j) := rfl
theorem preparation_return (p : Preparation model) :
    stateEquiv (actualState model p)=actualState PositivePackage.Frame.model (preparationEquiv p) :=
  Subtype.ext (raw_readout p.val)
theorem query_return (q : Query PositiveBusBridge.core) (j : State model) :
    queryValue model (queryOfOld q) j=queryValue PositivePackage.Frame.model q (stateEquiv j) := by
  cases q <;> rfl

theorem formedA_return (j : State model) : j∈formedA model ↔
    stateEquiv j∈formedA PositivePackage.Frame.model := by
  constructor
  · rintro ⟨p,hM,hp⟩
    refine ⟨preparationEquiv p,hM,?_⟩
    rw [← preparation_return,hp]
  · rintro ⟨p,hM,hp⟩
    refine ⟨preparationEquiv.symm p,hM,?_⟩
    apply stateEquiv.injective
    rw [preparation_return,Equiv.apply_symm_apply]
    exact hp
theorem formedB_return (j : State model) : j∈formedB model ↔
    stateEquiv j∈formedB PositivePackage.Frame.model := by
  constructor
  · rintro ⟨p,hR,hT,hD,hp⟩
    refine ⟨preparationEquiv p,hR,hT,hD,?_⟩
    rw [← preparation_return,hp]
  · rintro ⟨p,hR,hT,hD,hp⟩
    refine ⟨preparationEquiv.symm p,hR,hT,hD,?_⟩
    apply stateEquiv.injective
    rw [preparation_return,Equiv.apply_symm_apply]
    exact hp

/-- The independently variable seed types are definitionally unchanged;
the changed word is paid only in the native-output square. -/
theorem quantumSeed_same : QuantumSeed model=QuantumSeed PositivePackage.Frame.model := rfl
theorem geometrySeed_same : GeometrySeed model=GeometrySeed PositivePackage.Frame.model := rfl
theorem source_prepare (a0 : QuantumSeed model) (b0 : GeometrySeed model) (u : Unit) :
    stateEquiv ((sourcePlan model).prepare a0 b0 u)=
      (sourcePlan PositivePackage.Frame.model).prepare a0 b0 u :=
  Subtype.ext (raw_readout _)
theorem source_readA (a0 : QuantumSeed model) :
    (sourcePlan model).readA a0=(sourcePlan PositivePackage.Frame.model).readA a0 := by
  apply Prod.ext
  · exact congrArg partialTraceRight (native_matrix _)
  · rfl
theorem source_readB (b0 : GeometrySeed model) :
    (sourcePlan model).readB b0=(sourcePlan PositivePackage.Frame.model).readB b0 := by
  apply Prod.ext
  · change Sum.inl (fun i => (partialTraceRight
      ((FrozenCarrier.nativeOutput core _).matrix.submatrix
        (Equiv.prodComm Classification.Path Process.Qubit).symm
        (Equiv.prodComm Classification.Path Process.Qubit).symm) i i).re)=_
    rw [native_matrix]
    rfl
  · rfl
theorem actual_source_independence : (sourcePlan model).Independent (quantum model) (geometry model) := by
  refine ⟨?_,?_,?_⟩
  · intro j
    obtain ⟨p,hp⟩ := j.property
    refine ⟨(⟨⟨p.val.matter,trivial⟩,
      ⟨⟨p.val.target,p.val.target_normalized⟩,trivial⟩⟩,
      ⟨p.val.mediator,p.property.2.2⟩,()),Subtype.ext hp⟩
  · intro a0 b0 u
    change quantum model ((sourcePlan model).prepare a0 b0 u)=(sourcePlan model).readA a0
    rw [quantum_return,source_prepare,source_readA]
    exact PositivePackage.Core.actual_source_independence.2.1 a0 b0 u
  · intro a0 b0 u
    change geometry model ((sourcePlan model).prepare a0 b0 u)=(sourcePlan model).readB b0
    rw [geometry_return,source_prepare,source_readB]
    exact PositivePackage.Core.actual_source_independence.2.2 a0 b0 u

theorem force_signal : forceSignal model=1 := PositivePackage.Physics.actual_force_signal
theorem entanglement_signal : entanglementSignal model=1/2 := by
  change negativity (Classification.partialTranspose
    (FrozenCarrier.nativeOutput core model.point).marginalRight.matrix)=_
  have h := congrArg partialTraceRight (native_matrix model.point)
  change (FrozenCarrier.nativeOutput core model.point).marginalRight.matrix=
    (FrozenCarrier.nativeOutput PositiveBusBridge.core PositivePackage.Physics.model.point).marginalRight.matrix at h
  rw [h]
  exact PositivePackage.Physics.actual_negativity

/-- Actual temporal output at the original ++ matter / + mediator point.
Global phase i has cancelled. This is a full 8x8 matrix equation. -/
def ghz : CMatrix (Process.Qubit × Classification.Path) (Process.Qubit × Classification.Path) :=
  fun x y => if x.2=(x.1,x.1) ∧ y.2=(y.1,y.1) then 1/2 else 0
/-! P6190 SOURCE ONLY, UNCOMPILED.
Insert in OriginalTOPlusCore after def ghz and before theorem temporal_density.
Only immediate helpers for the SAME original ++/+ temporal density statement.
No new input point, sqrt, primitive, source premise or resource override.
-/

/-- Tiny2x2 arithmetic: the chosen branch maps |+> to the c-th basis ray.
Unnormalized row sums avoid introducing any square roots. -/
theorem p6190_local_row_sum (c i : Process.Qubit) :
    (∑ j : Process.Qubit,localBranch c i j)=
      if i=c then (1+Complex.I : ℂ) else 0 := by
  fin_cases c <;> fin_cases i <;>
    norm_num [localBranch,a,b,Classification.pauliX,Matrix.mul_apply,
      Fin.sum_univ_two,Complex.ext_iff,Complex.mul_re,Complex.mul_im]

/-- SAME M's controlled delta first removes the other control label; the
Kronecker row sum is then a product of the two local row sums. -/
theorem p6190_temporal_row_sum (c : Process.Qubit) (x : Classification.Path) :
    (∑ q : Process.Qubit × Classification.Path,temporalOperation (c,x) q)=
      if x=(c,c) then (2*Complex.I : ℂ) else 0 := by
  calc
    (∑ q : Process.Qubit × Classification.Path,temporalOperation (c,x) q)=
        ∑ y : Classification.Path,(localBranch c ⊗ₖ localBranch c) x y := by
      simp [temporalOperation,ControlledSchur.controlled,Fintype.sum_prod_type]
    _=(∑ i : Process.Qubit,localBranch c x.1 i)*
        (∑ j : Process.Qubit,localBranch c x.2 j) := by
      simp only [Fintype.sum_prod_type,Matrix.kroneckerMap_apply,
        Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
    _=if x=(c,c) then (2*Complex.I : ℂ) else 0 := by
      rw [p6190_local_row_sum,p6190_local_row_sum]
      rcases x with ⟨a0,b0⟩
      by_cases hA : a0=c <;> by_cases hB : b0=c <;>
        simp [hA,hB,Prod.mk.injEq] <;>
        norm_num [Complex.ext_iff,Complex.mul_re,Complex.mul_im]

theorem p6190_temporal_mul_ones :
    temporalOperation *ᵥ (fun _ : Process.Qubit × Classification.Path => 1)=
      (fun q => if q.2=(q.1,q.1) then (2*Complex.I : ℂ) else 0) := by
  funext ⟨c,x⟩
  simpa only [Matrix.mulVec,dotProduct,mul_one] using p6190_temporal_row_sum c x

/-- Actual original point input, not a new density or assumed pure-state record. -/
theorem p6190_input_uniform :
    (FrozenCarrier.orderControl core model.point).matrix ⊗ₖ Classification.productInput.matrix=
      (fun _ _ : Process.Qubit × Classification.Path => (1/8 : ℂ)) := by
  rw [control_matrix,Classification.productInput_matrix]
  ext ⟨c,x⟩ ⟨d,y⟩
  change WitnessModel.control.matrix c d*(1/4 : ℂ)=1/8
  rw [WitnessModel.control_entry]
  norm_num

/-- Actual typed input in the rank-one ambient required by conjugation. -/
private theorem actual_input_rank_one :
    (FrozenCarrier.orderControl core model.point).matrix ⊗ₖ Classification.productInput.matrix=
      (1/8 : ℂ) • Matrix.vecMulVec
        (fun _ : Process.Qubit × Classification.Path => (1 : ℂ))
        (star (fun _ : Process.Qubit × Classification.Path => (1 : ℂ))) := by
  rw [p6190_input_uniform]
  apply Matrix.ext
  intro i j
  simp only [Matrix.smul_apply,Matrix.vecMulVec_apply,Pi.star_apply,
    smul_eq_mul,star_one,mul_one]

theorem temporal_density : (temporalDensity model model.point).matrix=ghz := by
  change temporalOperation*((FrozenCarrier.orderControl core model.point).matrix ⊗ₖ
    Classification.productInput.matrix)*temporalOperationᴴ=ghz
  rw [actual_input_rank_one,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.vecMul_conjTranspose]
  simp only [star_star,p6190_temporal_mul_ones]
  ext ⟨c,x⟩ ⟨d,y⟩
  by_cases hx : x=(c,c) <;> by_cases hy : y=(d,d) <;>
    norm_num [ghz,hx,hy,Matrix.smul_apply,Matrix.vecMulVec_apply,Pi.star_apply,
      smul_eq_mul,map_ofNat,map_mul,map_div₀,
      Complex.ext_iff,Complex.mul_re,Complex.mul_im]

def selected (z : Process.Qubit) : CMatrix Classification.Path Classification.Path :=
  fun x y => if x.1=x.2 ∧ y.1=y.2 then
    (if z=0 ∨ x.1=y.1 then 1/4 else -1/4) else 0
theorem temporal_selected (z : Process.Qubit) : temporalSelected model model.point z=selected z := by
  unfold temporalSelected
  rw [temporal_density]
  delta TemporalTest.orderProjector
  ext ⟨i,j⟩ ⟨l,n⟩
  fin_cases z <;> fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases n <;>
    norm_num [map_ofNat,map_div₀,Complex.div_re,Complex.div_im,selected,ghz,Classification.plusDensity,
      partialTraceRight,Matrix.submatrix_apply,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Matrix.kroneckerMap_apply,Matrix.one_apply,
      Equiv.prodComm_apply,Fintype.sum_prod_type,Fin.sum_univ_two]
theorem actual_bell_mass (z : Process.Qubit) : bellMass model model.point z=1/2 := by
  change (Matrix.trace (temporalSelected model model.point z)).re=1/2
  rw [temporal_selected]
  fin_cases z <;>
    norm_num [selected,Matrix.trace,Fintype.sum_prod_type,Fin.sum_univ_two]

theorem chsh_operator : TemporalTest.chshOperator=
    ((Real.sqrt 2 : ℂ)⁻¹) •
      ((2 : ℂ) • (TemporalTest.y ⊗ₖ TemporalTest.y-TemporalTest.z ⊗ₖ TemporalTest.z)) := by
  delta TemporalTest.chshOperator TemporalTest.c10 TemporalTest.c11
    TemporalTest.c20 TemporalTest.c21
  ext x y
  simp only [Matrix.add_apply,Matrix.sub_apply,
    Matrix.kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul]
  ring
theorem actual_bell_score (z : Process.Qubit) : bellScore model model.point z=
    if z=0 then -2*Real.sqrt 2 else 0 := by
  change (Matrix.trace (TemporalTest.chshOperator*temporalSelected model model.point z)).re /
    (Matrix.trace (temporalSelected model model.point z)).re=_
  rw [temporal_selected,chsh_operator]
  delta TemporalTest.y TemporalTest.z
  have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  fin_cases z <;>
    norm_num [selected,Classification.pauliZ,
      Matrix.trace,Matrix.mul_apply,Matrix.kroneckerMap_apply,Matrix.smul_apply,
      smul_eq_mul,Fintype.sum_prod_type,Fin.sum_univ_two,Complex.mul_re,
      Complex.mul_im,Complex.div_re,Complex.div_im]
  all_goals field_simp
  all_goals nlinarith [hs]
theorem actual_temporal_positive : temporalCompatible .pos model := by
  refine ⟨0,?_,?_⟩
  · rw [actual_bell_mass]; norm_num [TemporalTest.branchSensitivity]
  · rw [actual_bell_score]
    change 2+(1/100 : ℝ) < |-2*Real.sqrt 2|
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ)≤2)
    have hp := Real.sqrt_nonneg (2 : ℝ)
    rw [abs_of_nonpos (by nlinarith : -2*Real.sqrt 2≤0)]
    norm_num
    nlinarith

def row : Row := ⟨.pos,.seqAGBG,.pos,.pos,.unknown,.gpt⟩
theorem actual_source_hypotheses : SourceHypotheses row model := by
  refine ⟨⟨rfl,fun _ => Classification.productInput_separable⟩,
    PositivePackage.Physics.actual_newton,actual_generator_law,
    fun _ => ⟨actual_zych_law,actual_shared_temporal,Classification.productInput_separable⟩,?_⟩
  intro h
  exact (h rfl).elim
theorem actual_observations : ObsCompatible model row := by
  refine ⟨?_,?_,actual_temporal_positive,trivial⟩
  · change (1/40:ℝ)+1/1000<forceSignal model
    rw [force_signal]; norm_num
  · change (1/100:ℝ)+1/1000<entanglementSignal model
    rw [entanglement_signal]; norm_num

theorem menu_length : model.menu.length=PositivePackage.Frame.model.menu.length := by
  change (PositivePackage.Frame.menu.map queryOfOld).length=PositivePackage.Frame.menu.length
  exact List.length_map queryOfOld
def menuIndex (i : Fin PositivePackage.Frame.model.menu.length) : Fin model.menu.length :=
  ⟨i.val,by rw [menu_length]; exact i.isLt⟩
theorem menu_get (i : Fin PositivePackage.Frame.model.menu.length) :
    model.menu.get (menuIndex i)=queryOfOld (PositivePackage.Frame.model.menu.get i) := by
  change (PositivePackage.Frame.menu.map queryOfOld).get (menuIndex i)=
    queryOfOld (PositivePackage.Frame.menu.get i)
  simp only [List.get_eq_getElem,List.getElem_map]
  rfl
theorem menu_query_return (i : Fin PositivePackage.Frame.model.menu.length) (j : State model) :
    queryValue model (model.menu.get (menuIndex i)) j=
      queryValue PositivePackage.Frame.model (PositivePackage.Frame.model.menu.get i) (stateEquiv j) := by
  rw [menu_get,query_return]

theorem actual_quantum_recognition : RecognizesQuantum model := by
  obtain ⟨decode,hdecode⟩ := PositivePackage.Frame.actual_quantum_recognition
  refine ⟨fun t => decode (fun i => t (menuIndex i)),?_⟩
  intro j
  simpa only [menu_query_return,quantum_return] using hdecode (stateEquiv j)
theorem actual_geometry_recognition : RecognizesGeometry model := by
  obtain ⟨decode,hdecode⟩ := PositivePackage.Frame.actual_geometry_recognition
  refine ⟨fun t => decode (fun i => t (menuIndex i)),?_⟩
  intro j
  simpa only [menu_query_return,geometry_return] using hdecode (stateEquiv j)

def assay : Assay model where
  entries := PositivePackage.Frame.assay.entries.map (fun p => (menuIndex p.1,p.2))
theorem assay_return (j : State model) : assayValue model assay j=
    assayValue PositivePackage.Frame.model PositivePackage.Frame.assay (stateEquiv j) := by
  delta assayValue
  simp only [assay,List.map_map,Function.comp_def,menu_query_return]
theorem assay_original_trace (j : State model) : assayValue model assay j=
    (WitnessModel.readout j.val.2).re :=
  (assay_return j).trans (PositivePackage.Frame.assay_original_trace (stateEquiv j))

/-- Keep the abstract context set before specializing its cardinality. -/
private theorem constant_query_inventory {I : Type*} [Fintype I] :
    1+((Finset.univ : Finset I).toList.map (fun _ => (16 : ℕ))).sum=
      1+16*Fintype.card I := by
  simp [Finset.sum_map_toList,Nat.mul_comm]

theorem actual_assay_cost : assayCost model assay=65537 := by
  change 1+(assay.entries.map (fun p => queryCost model (model.menu.get p.1))).sum=65537
  simp only [assay,PositivePackage.Frame.assay,List.map_map,Function.comp_def,menu_get,
    PositivePackage.Frame.slot_query]
  change 1+((Finset.univ : Finset ProductFrame.Settings).toList.map (fun _ => (16 : ℕ))).sum=65537
  rw [constant_query_inventory]
  norm_num [Fintype.card_prod]
theorem actual_budget : assayCost model assay ≤ model.capacity := by
  rw [actual_assay_cost]
  change 65537≤(131072 : ℕ)
  decide

theorem actual_mediated_design : MediatedDesign model := by
  refine ⟨rfl,⟨(0 : Fin 5),rfl,rfl,?_⟩,⟨(1 : Fin 5),rfl,rfl,?_⟩⟩
  · exact PositivePackage.Physics.z_nonlocal
  · exact PositivePackage.Physics.x_nonlocal
theorem actual_within_original_family : refinementFamily.Within model := by
  refine ⟨actual_mediated_design,?_⟩
  change 2+5+4+14+0+model.menu.length≤32768
  rw [menu_length,PositivePackage.Frame.actual_menu_size]
  decide
theorem actual_admitted : admitted row model := by
  refine ⟨trivial,?_,?_,?_⟩
  · apply (allowed_iff model.point).mpr
    exact PositivePackage.Core.actual_admitted.2.1
  · intro c X h i j
    exact StarSubalgebra.mem_top
  · intro q hq
    change q∈PositivePackage.Frame.menu.map queryOfOld at hq
    obtain ⟨oldq,ho,rfl⟩ := List.mem_map.mp hq
    have hlegal := PositivePackage.Frame.actual_menu_legal oldq ho
    cases oldq <;> exact hlegal
theorem actual_compatible : model∈B row :=
  ⟨actual_admitted,actual_source_hypotheses,actual_observations⟩

/-- Strict parent-fiber gain transported through the earned full carrier and
Born assay squares. This is not the whole StrictData.Certificate. -/
theorem actual_strict_observable : StrictObservable (quantum model) (geometry model)
    (assayValue model assay) := by
  have hs := PositivePackage.Core.transported_original_strictness
  obtain ⟨j,k,hparents,hprobe⟩ := (strict_iff_pair_split _ _ _).mp hs
  apply (strict_iff_pair_split _ _ _).mpr
  refine ⟨stateEquiv.symm j,stateEquiv.symm k,?_,?_⟩
  · delta pair at hparents ⊢
    simpa only [quantum_return,geometry_return,Equiv.apply_symm_apply] using hparents
  · intro he
    apply hprobe
    have h := he
    rw [assay_return,assay_return,Equiv.apply_symm_apply,Equiv.apply_symm_apply] at h
    exact h

end SixBirdsQGGR.Verdict.OriginalTOPlusCore
end

/-!
P6187 SOURCE ONLY, UNCOMPILED. Append this fragment AFTER frozen P6183's closing
`end` in the SAME FIRST future owner OriginalTOPlusCore. There is intentionally
no import of a scratch owner and no copy of the accepted old source/object.

This is the concrete full JOIN return, not a generic transport library. All
canonical Matching/F51/source/comparison/schedule/cost fields are actual data;
their laws below are proved from the earned P6183 squares and accepted P6168.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Verdict.OriginalTOPlusCore.JoinReturn
open Process Mediation Packages ConcreteSemantics
open Operational.Experiments.Physical

/-- Same reached parent VALUE, now with a proved old-carrier witness. -/
def oldA (a0 : Set.range (quantum model)) :
    Set.range (quantum PositivePackage.Frame.model) :=
  ⟨a0.val,by
    obtain ⟨j,hj⟩ := a0.property
    exact ⟨stateEquiv j,(quantum_return j).symm.trans hj⟩⟩
def oldB (b0 : Set.range (geometry model)) :
    Set.range (geometry PositivePackage.Frame.model) :=
  ⟨b0.val,by
    obtain ⟨j,hj⟩ := b0.property
    exact ⟨stateEquiv j,(geometry_return j).symm.trans hj⟩⟩
def oldR (r0 : Set.range (represented model)) :
    Set.range (represented PositivePackage.Frame.model) :=
  ⟨r0.val,by
    obtain ⟨j,hj⟩ := r0.property
    exact ⟨stateEquiv j,hj⟩⟩

/-- Accepted concrete sections pulled back through the full state equivalence.
No new reset construction or assumptions of section laws. -/
def liftA (a0 : Set.range (quantum model)) : State model :=
  stateEquiv.symm (PositivePackage.Core.liftA (oldA a0))
def liftB (b0 : Set.range (geometry model)) : State model :=
  stateEquiv.symm (PositivePackage.Core.liftB (oldB b0))
def liftR (r0 : Set.range (represented model)) : State model :=
  stateEquiv.symm (PositivePackage.Core.liftR (oldR r0))

theorem liftA_corresponds (a0 : Set.range (quantum model)) :
    stateEquiv (liftA a0)=PositivePackage.Core.liftA (oldA a0) :=
  stateEquiv.apply_symm_apply _
theorem liftB_corresponds (b0 : Set.range (geometry model)) :
    stateEquiv (liftB b0)=PositivePackage.Core.liftB (oldB b0) :=
  stateEquiv.apply_symm_apply _
theorem liftR_corresponds (r0 : Set.range (represented model)) :
    stateEquiv (liftR r0)=PositivePackage.Core.liftR (oldR r0) :=
  stateEquiv.apply_symm_apply _

theorem liftA_section (a0 : Set.range (quantum model)) : quantum model (liftA a0)=a0.val := by
  rw [quantum_return,liftA_corresponds]
  exact PositivePackage.Core.liftA_section (oldA a0)
theorem liftB_section (b0 : Set.range (geometry model)) : geometry model (liftB b0)=b0.val := by
  rw [geometry_return,liftB_corresponds]
  exact PositivePackage.Core.liftB_section (oldB b0)
theorem liftR_section (r0 : Set.range (represented model)) : represented model (liftR r0)=r0.val := by
  calc
    represented model (liftR r0)=represented PositivePackage.Frame.model (stateEquiv (liftR r0)) := rfl
    _=r0.val := by
      rw [liftR_corresponds]
      exact PositivePackage.Core.liftR_section (oldR r0)

theorem liftA_fixes (j : State model) (hj : j∈formedA model) :
    liftA ⟨quantum model j,j,rfl⟩=j := by
  apply stateEquiv.injective
  rw [liftA_corresponds]
  have hr : oldA ⟨quantum model j,j,rfl⟩=
      ⟨quantum PositivePackage.Frame.model (stateEquiv j),stateEquiv j,rfl⟩ :=
    Subtype.ext (quantum_return j)
  rw [hr]
  exact PositivePackage.Core.liftA_fixes (stateEquiv j) ((formedA_return j).mp hj)
theorem liftB_fixes (j : State model) (hj : j∈formedB model) :
    liftB ⟨geometry model j,j,rfl⟩=j := by
  apply stateEquiv.injective
  rw [liftB_corresponds]
  have hr : oldB ⟨geometry model j,j,rfl⟩=
      ⟨geometry PositivePackage.Frame.model (stateEquiv j),stateEquiv j,rfl⟩ :=
    Subtype.ext (geometry_return j)
  rw [hr]
  exact PositivePackage.Core.liftB_fixes (stateEquiv j) ((formedB_return j).mp hj)

/-- Conjugate the accepted ACTUAL coupled-range action, preserving its full
native/process raw output. The canonical dephase law is proved below. -/
def action (_ : Unit) (j : State model) : State model :=
  stateEquiv.symm (PositiveBusBridge.action (stateEquiv j))
theorem action_readout (j : State model) :
    represented model (action () j)=dephaseObject model (represented model j) := by
  calc
    represented model (action () j)=
        represented PositivePackage.Frame.model (PositiveBusBridge.action (stateEquiv j)) := rfl
    _=comparison PositivePackage.Frame.model (stateEquiv j) :=
      PositiveBusBridge.actual_coupled_action (stateEquiv j)
    _=dephaseObject model (represented model j) := (comparison_return j).symm

/-- Actual canonical new-model package. Its fields contain no validity proof. -/
def package : Package model where
  laws := {
    qU := represented model
    interpretA := id
    observeA := quantum model
    interpretB := id
    observeB := geometry model
    πA := quantumObject model
    πB := geometryObject model
    routeUA := dephaseObject model
    routeUB := dephaseObject model
    routeA := id
    routeB := id
    claimA := Sum.inl
    claimB := Sum.inr
    statusA := quantumAnswer
    statusB := geometryAnswer model
    statusU := claimAnswer model
    translateA := fun f => f ∘ quantum model
    translateB := fun f => f ∘ geometry model
    parentFormed := (∀ j∈formedA model,liftA ⟨quantum model j,j,rfl⟩=j) ∧
      (∀ j∈formedB model,liftB ⟨geometry model j,j,rfl⟩=j)
    rolePreserved := Function.Injective (Sum.inl : QuantumQuestion → Claim model) ∧
      Function.Injective (Sum.inr : GeometryQuestion model → Claim model) ∧
      (∀ a0 b0,(Sum.inl a0 : Claim model)≠Sum.inr b0)
    residualPasses := fun _ : Unit => ∀ j,
      quantumObject model (dephaseObject model j.val)=quantum model j ∧
      geometryObject model (dephaseObject model j.val)=geometry model j }
  liftA := liftA
  liftB := liftB
  liftR := liftR
  formedA := formedA model
  formedB := formedB model
  formedR := Set.univ
  action := action
  routeWordA := [()]
  routeWordB := [()]
  regimeDescription := "Full restored-M quantum bus with shared temporal word; arbitrary AB and complex target; coherent positive-sector M"
  auditEntries := [6151,6183,6187]

theorem package_matching : Matching model package := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  exact action_readout
theorem package_sections : package.Sections := ⟨liftA_section,liftB_section,liftR_section⟩
theorem package_ER (j : State model) : package.ER j=j :=
  Subtype.ext (liftR_section ⟨represented model j,j,rfl⟩)
theorem package_formed : package.Formed := ⟨liftA_fixes,liftB_fixes,fun j _ => package_ER j⟩

/-- Every F51 field is canonical for the NEW model, including full status,
route, role and residual quantifiers. No old Exact flag is cast across types. -/
theorem package_exact : package.laws.Exact := by
  refine ⟨⟨fun _ => rfl,fun _ => rfl⟩,⟨⟨liftA_fixes,liftB_fixes⟩,
    ⟨quantumObject_dephaseObject model,geometryObject_dephaseObject model⟩,
    ⟨fun _ => rfl,fun _ => rfl⟩,
    ⟨Sum.inl_injective,Sum.inr_injective,by intro a0 b0 h; cases h⟩,?_⟩⟩
  intro u j
  exact ⟨quantumObject_dephaseObject model j.val,geometryObject_dephaseObject model j.val⟩
theorem package_routes : package.ProtocolRoutes :=
  ⟨fun j => (action_readout j).symm,fun j => (action_readout j).symm⟩
theorem package_declared : package.Declared := by
  change ("Full restored-M quantum bus with shared temporal word; arbitrary AB and complex target; coherent positive-sector M" : String) ≠ "" ∧
    ([6151,6183,6187] : List ℕ) ≠ []
  decide

theorem actual_BaseLawful : BaseLawful model package := by
  refine ⟨package_matching,package_sections,package_formed,package_exact,package_routes,package_declared,?_⟩
  intro j
  rw [package_ER]
  exact ⟨rfl,rfl⟩

/-- Reuse the two distinct accepted original parent splits on the FULL carrier. -/
theorem sibling_quantum_split : SplitPair (quantum model) (geometry model) := by
  obtain ⟨j,k,hq,hg⟩ := PositivePackage.Core.sibling_quantum_split
  refine ⟨stateEquiv.symm j,stateEquiv.symm k,?_,?_⟩
  · simpa only [quantum_return,Equiv.apply_symm_apply] using hq
  · intro he
    apply hg
    simpa only [geometry_return,Equiv.apply_symm_apply] using he
theorem sibling_geometry_split : SplitPair (geometry model) (quantum model) := by
  obtain ⟨j,k,hg,hq⟩ := PositivePackage.Core.sibling_geometry_split
  refine ⟨stateEquiv.symm j,stateEquiv.symm k,?_,?_⟩
  · simpa only [geometry_return,Equiv.apply_symm_apply] using hg
  · intro he
    apply hq
    simpa only [quantum_return,Equiv.apply_symm_apply] using he

theorem actual_package_join : package.PackageJoin := by
  refine ⟨package_sections,package_formed,package_exact,package_routes,?_⟩
  exact ⟨(siblings_iff_opposite_splits _ _).mpr ⟨sibling_quantum_split,sibling_geometry_split⟩,
    ⟨liftA_section,liftB_section⟩,⟨liftA_fixes,liftB_fixes⟩,package_declared,
    ⟨fun X => (quantumObject model X,geometryObject model X),fun _ => rfl⟩⟩

def coherent : State model := stateEquiv.symm PositivePackage.Core.coherent
def classical : State model := stateEquiv.symm PositivePackage.Core.classical
theorem coherent_is_observed_point : coherent.val=FrozenCarrier.jointReadout core model.point := by
  calc
    coherent.val=PositivePackage.Core.coherent.val := rfl
    _=FrozenCarrier.jointReadout PositiveBusBridge.core PositivePackage.Frame.model.point :=
      PositivePackage.Core.coherent_is_observed_point
    _=FrozenCarrier.jointReadout core model.point := (raw_readout model.point).symm
theorem strict_same_parents : quantum model coherent=quantum model classical ∧
    geometry model coherent=geometry model classical := by
  simpa only [quantum_return,geometry_return,coherent,classical,Equiv.apply_symm_apply] using
    PositivePackage.Core.strict_same_parents
theorem strict_same_comparison : comparison model coherent=comparison model classical := by
  simpa only [comparison_return,coherent,classical,Equiv.apply_symm_apply] using
    PositivePackage.Core.strict_same_comparison
theorem actual_strict_values : assayValue model assay coherent=-(1/16 : ℝ) ∧
    assayValue model assay classical=31/16 := by
  simpa only [assay_return,coherent,classical,Equiv.apply_symm_apply] using
    PositivePackage.Core.actual_strict_values

/-- The SAME retained order process reaches the accepted actual local-instrument
experiment. Its target phase quotient and all full-carrier variability remain. -/
def nominalOf (j : State model) : Nominal.PositiveCarrier :=
  PositivePackage.Core.nominalOf (stateEquiv j)
theorem nominalOf_process (j : State model) :
    (Nominal.positiveRepresent (nominalOf j)).val=j.val.2 :=
  PositivePackage.Core.nominalOf_process (stateEquiv j)
theorem actual_operational_assay_return (j : State model) :
    assayValue model assay j=OriginalStrictWitness.terminalProbe (nominalOf j) :=
  (assay_return j).trans (PositivePackage.Core.actual_operational_assay_return (stateEquiv j))
theorem actual_operational_reports (j : State model) (r : ProductFrame.Settings) :
    (∀ a0 b0 f : Process.Qubit,0≤OriginalStrictWitness.contextMass (nominalOf j) r a0 b0 f) ∧
    (∑ a0 : Process.Qubit,∑ b0 : Process.Qubit,∑ f : Process.Qubit,
      OriginalStrictWitness.contextMass (nominalOf j) r a0 b0 f)=1 :=
  PositivePackage.Core.actual_operational_reports (stateEquiv j) r

/-- The inherited experiment's OWN compiled ledger is preserved verbatim.
This does NOT identify its cost units with the new65537 adopted-query ledger. -/
theorem inherited_compiled_assay_payment (s : Operational.Experiments.Schedule) :
    Nominal.Join.Funded.candidate.cost s=20481 ∧
    Nominal.Join.Funded.candidate.paid s=20481 ∧
    Nominal.Join.Funded.candidate.allowance s=32768 ∧
    Nominal.Join.Funded.candidate.BudgetPaid :=
  PositivePackage.Core.accepted_compiled_assay_payment s

/-- NEW actual Fin5 schedule and adopted-query ledger, not a cast of the old
Fin2 schedule, old8193 payment or separate20481 compiled primitive ledger. -/
def strictData : StrictData model where
  package := package
  namedRefinement := comparison model
  schedule := schedule model
  program _ := []
  probe := assayValue model assay
  sources := sourcePlan model
  preparationCost := 1
  readoutCost := assayCost model assay-1
  unitCost _ := 1
  paid _ := assayCost model assay
  allowance _ := model.capacity
  costUnit := "adopted apparatus invocations"

theorem actual_antiProduct : strictData.AntiProduct := by
  refine ⟨⟨fun X => (quantumObject model X,geometryObject model X),fun j =>
    Prod.ext (comparison_parent_return model j).1 (comparison_parent_return model j).2⟩,?_,?_,?_⟩
  · change StrictObservable (quantum model) (geometry model) (assayValue model assay)
    exact OriginalTOPlusCore.actual_strict_observable
  · apply (not_factorsOnImage_iff_split _ _).mpr
    refine ⟨coherent,classical,strict_same_comparison,?_⟩
    change assayValue model assay coherent≠assayValue model assay classical
    rw [actual_strict_values.1,actual_strict_values.2]
    norm_num
  · change ¬FactorsOnImage (schedule model) (assayValue model assay)
    rintro ⟨f,hf⟩
    have hs (j k : State model) :
        (⟨schedule model j,j,rfl⟩ : Set.range (schedule model))=⟨schedule model k,k,rfl⟩ := by
      apply Subtype.ext
      rfl
    have he := (hf coherent).trans ((congrArg f (hs coherent classical)).trans (hf classical).symm)
    rw [actual_strict_values.1,actual_strict_values.2] at he
    norm_num at he

theorem actual_budget : strictData.BudgetPaid := by
  refine ⟨by decide,?_⟩
  intro j
  change 1+(assayCost model assay-1)≤assayCost model assay ∧ assayCost model assay≤131072
  rw [actual_assay_cost]
  norm_num
theorem actual_strict_certificate : strictData.Certificate :=
  ⟨actual_package_join,actual_antiProduct,OriginalTOPlusCore.actual_source_independence,actual_budget⟩

theorem actual_preparation_return : PreparationReturn model := by
  intro j
  obtain ⟨p,hp⟩ := j.property
  exact ⟨p,Subtype.ext hp⟩
def debit : Fin (assayCost model assay) ↪ Fin model.capacity :=
  ⟨Fin.castLE (by
    change assayCost model assay≤131072
    rw [actual_assay_cost]
    norm_num),by
      intro i j h
      apply Fin.ext
      exact congrArg (fun x : Fin model.capacity => x.val) h⟩

/-- Literal full new-model P_Join, including actual source/recognition,
preparation, canonical Matching, new schedule and injective payment ledger. -/
theorem actual_JoinPredicate : JoinPredicate model := by
  refine ⟨actual_shared_temporal,assay,strictData,package_matching,rfl,rfl,
    fun _ => rfl,rfl,rfl,rfl,rfl,fun _ => ⟨rfl,rfl⟩,rfl,⟨debit,trivial⟩,
    actual_quantum_recognition,actual_geometry_recognition,
    actual_preparation_return,actual_strict_certificate⟩

theorem actual_guard : GuardLaw row model := by
  refine ⟨⟨1,PositivePackage.Physics.actual_force_derivative⟩,
    fun _ => ⟨actual_zych_law,actual_shared_temporal⟩,?_,model,actual_within_original_family⟩
  intro h
  have hc : (Tri.pos : Tri)=Tri.neg := h.1
  cases hc

/-- Original headline SAME-system TO+ strict JOIN MEMBER, not row coverage,
singleton supported-label equality, exclusions or a conclusive physical report. -/
theorem original_headline_strict_row :
    model∈B row ∧ certificate row .join model ∧ Label.join∈V row :=
  ⟨actual_compatible,actual_JoinPredicate,model,actual_compatible,actual_JoinPredicate⟩

/-- Full declared original-family delivery, with actual positive temporal
observation at the SAME native GIE/strict point and the complete allowed carrier. -/
theorem original_headline_family_delivery :
    model∈B row ∧ BaseLawful model package ∧ refinementFamily.Within model ∧
    GuardLaw row model ∧ JoinPredicate model ∧
    forceSignal model=1 ∧ entanglementSignal model=1/2 ∧
    (∀ z,bellMass model model.point z=1/2) ∧
    (∀ z,bellScore model model.point z=if z=0 then -2*Real.sqrt 2 else 0) ∧
    temporalCompatible .pos model ∧ assayCost model assay=65537 ∧
    model.capacity=131072 ∧ Label.join∈V row :=
  ⟨actual_compatible,actual_BaseLawful,actual_within_original_family,actual_guard,
    actual_JoinPredicate,force_signal,entanglement_signal,actual_bell_mass,
    actual_bell_score,actual_temporal_positive,actual_assay_cost,rfl,
    original_headline_strict_row.2.2⟩

end SixBirdsQGGR.Verdict.OriginalTOPlusCore.JoinReturn
end

-- Inspection requests only. ROOT owns compilation, all exports and axiom audit.
