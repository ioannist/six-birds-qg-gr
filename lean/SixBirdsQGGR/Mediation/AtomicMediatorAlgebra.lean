import SixBirdsQGGR.Mediation.NativeGPTProcessApplication

/-! P3037 UNEXECUTED SOURCE. A specified finite atomic mediator algebra.
Commutation of every actual local primitive with I tensor each atomic
projector derives its support law; no CQ/SEP/word-return field is assumed.
The same actual circuit ignores initial mediator coherences at its AB
readout. This does not identify every abstract commuting algebra with this
specified atomic representation. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsQGGR.Mediation.AtomicMediatorAlgebra
open FixedMediatorWords ProcessEmbedding NativeClassicalWire

universe u v w
variable {N : Type u} {M : Type v} [Fintype N] [Fintype M]
  [DecidableEq N] [DecidableEq M]

/-- The actual rank-one coordinate mediator projections on the original M. -/
def mediatorProjector (m : M) : CMatrix M M := atomicMatrix m

theorem mediatorProjector_positive (m : M) : (mediatorProjector m).PosSemidef :=
  atomicMatrix_positive m

theorem mediatorProjector_idempotent (m : M) :
    mediatorProjector m * mediatorProjector m=mediatorProjector m := by
  change Matrix.diagonal (fun n => if n=m then (1 : ℂ) else 0) *
    Matrix.diagonal (fun n => if n=m then (1 : ℂ) else 0)=
      Matrix.diagonal (fun n => if n=m then (1 : ℂ) else 0)
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext n
  by_cases h : n=m <;> simp [h]

theorem mediatorProjector_resolution : (∑ m : M, mediatorProjector m)=1 := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [mediatorProjector,atomicMatrix,Matrix.sum_apply,Matrix.diagonal_apply,Matrix.one_apply]
  · simp [mediatorProjector,atomicMatrix,Matrix.sum_apply,Matrix.diagonal_apply,Matrix.one_apply,h]

/-- Matter identity tensored with the actual mediator atomic projector. -/
def atomicLift (m : M) : CMatrix (N × M) (N × M) :=
  (1 : CMatrix N N) ⊗ₖ mediatorProjector m

theorem atomicLift_diagonal (m : M) :
    atomicLift (N := N) m=Matrix.diagonal (fun x : N × M => if x.2=m then 1 else 0) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  by_cases hij : i=j <;> by_cases hkl : k=l <;>
    simp [atomicLift,mediatorProjector,atomicMatrix,Matrix.kroneckerMap_apply,
      Matrix.one_apply,Matrix.diagonal_apply,Prod.mk.injEq,hij,hkl]

/-- Independent structural hypothesis on an actual matrix, not an output law. -/
def AtomicCommutation (T : CMatrix (N × M) (N × M)) : Prop :=
  ∀ m, T * atomicLift m=atomicLift m * T

theorem CQ_of_atomicCommutation (T : CMatrix (N × M) (N × M))
    (hT : AtomicCommutation T) : CQ T := by
  intro i j m n hmn
  have he := congrArg (fun X : CMatrix (N × M) (N × M) => X (i,m) (j,n)) (hT m)
  change (T*atomicLift (N := N) m) (i,m) (j,n)=(atomicLift (N := N) m*T) (i,m) (j,n) at he
  rw [atomicLift_diagonal,Matrix.mul_diagonal,Matrix.diagonal_mul] at he
  simp only [if_neg (Ne.symm hmn),if_pos rfl,if_true,mul_zero,one_mul] at he
  exact he.symm

theorem atomicCommutation_of_CQ (T : CMatrix (N × M) (N × M))
    (hT : CQ T) : AtomicCommutation T := by
  intro k
  ext ⟨i,m⟩ ⟨j,n⟩
  rw [atomicLift_diagonal,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases hmn : m=n
  · subst n
    exact mul_comm _ _
  · rw [hT i j m n hmn,mul_zero,zero_mul]

theorem atomicCommutation_iff_CQ (T : CMatrix (N × M) (N × M)) :
    AtomicCommutation T ↔ CQ T :=
  ⟨CQ_of_atomicCommutation T,atomicCommutation_of_CQ T⟩

theorem CQ_one : CQ (1 : CMatrix (N × M) (N × M)) := by
  intro i j m n hmn
  change (if (i,m)=(j,n) then (1 : ℂ) else 0)=0
  exact if_neg (fun h => hmn (congrArg Prod.snd h))

theorem CQ_mul (T V : CMatrix (N × M) (N × M)) (hT : CQ T) (hV : CQ V) :
    CQ (T*V) := by
  have he : T*V=embedMatrix (fun m => block T m * block V m) := by
    calc
      T*V=embedMatrix (block T)*embedMatrix (block V) :=
        congrArg₂ (fun X Y : CMatrix (N × M) (N × M) => X*Y)
          (embedMatrix_block T hT).symm (embedMatrix_block V hV).symm
      _ = embedMatrix (fun m => block T m * block V m) :=
        (Matrix.blockDiagonal_mul (block T) (block V)).symm
  rw [he]
  exact embedMatrix_CQ _

theorem CQ_conjTranspose (T : CMatrix (N × M) (N × M)) (hT : CQ T) : CQ Tᴴ := by
  rw [← embedMatrix_block T hT]
  change CQ ((Matrix.blockDiagonal (block T))ᴴ)
  rw [Matrix.blockDiagonal_conjTranspose]
  exact embedMatrix_CQ _

theorem conjugation_preservesClassical (T : CMatrix (N × M) (N × M)) (hT : CQ T) :
    PreservesClassical (conjugation T) := by
  intro p _
  exact CQ_mul _ _ (CQ_mul _ _ hT (embedMatrix_CQ _)) (CQ_conjTranspose T hT)

/-- Actual dephasing on all complex matrices, without any positivity premise. -/
def dephaseMatrix (X : CMatrix (N × M) (N × M)) : CMatrix (N × M) (N × M) :=
  embedMatrix (block X)

theorem block_dephaseMatrix (X : CMatrix (N × M) (N × M)) (m : M) :
    block (dephaseMatrix X) m=block X m :=
  block_embedMatrix (block X) m

theorem partialTrace_dephaseMatrix (X : CMatrix (N × M) (N × M)) :
    partialTraceRight (dephaseMatrix X)=partialTraceRight X := by
  rw [partialTraceRight_blocks,partialTraceRight_blocks]
  exact Finset.sum_congr rfl (fun m _ => block_dephaseMatrix X m)

theorem atomic_sandwich_entry (X : CMatrix (N × M) (N × M)) (r : M) (x y : N × M) :
    (atomicLift (N := N) r * X * atomicLift (N := N) r) x y=
      if x.2=r ∧ y.2=r then X x y else 0 := by
  rw [atomicLift_diagonal,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases hx : x.2=r <;> by_cases hy : y.2=r <;>
    simp only [hx,hy,if_true,if_false,true_and,false_and,and_true,and_false,
      one_mul,mul_one,zero_mul,mul_zero]

theorem dephaseMatrix_atomic_sum (X : CMatrix (N × M) (N × M)) :
    dephaseMatrix X=∑ m, atomicLift (N := N) m * X * atomicLift (N := N) m := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rw [Matrix.sum_apply,Finset.sum_eq_single k]
  · rw [atomic_sandwich_entry]
    change (if k=l then X (i,k) (j,k) else 0)=_
    by_cases h : k=l
    · subst l
      simp only [and_self,if_pos rfl]
    · simp only [h,Ne.symm h,if_false,true_and,and_false,if_pos rfl]
  · intro m _ hmk
    rw [atomic_sandwich_entry]
    exact if_neg (fun h => hmk h.1.symm)
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

/-- Structural commutation makes dephasing commute with the actual conjugation
on ALL matrices; no extract-descent premise is supplied. -/
theorem dephaseMatrix_conjugation (T X : CMatrix (N × M) (N × M)) (hT : CQ T) :
    dephaseMatrix (T*X*Tᴴ)=T*dephaseMatrix X*Tᴴ := by
  have hc := atomicCommutation_of_CQ T hT
  have hs := atomicCommutation_of_CQ Tᴴ (CQ_conjTranspose T hT)
  rw [dephaseMatrix_atomic_sum,dephaseMatrix_atomic_sum,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m _
  calc
    atomicLift m * (T*X*Tᴴ) * atomicLift m=
        (atomicLift m*T)*X*(Tᴴ*atomicLift m) := by
      simp only [Matrix.mul_assoc]
    _ = (T*atomicLift m)*X*(atomicLift m*Tᴴ) := by rw [← hc m,hs m]
    _ = T*(atomicLift m*X*atomicLift m)*Tᴴ := by
      simp only [Matrix.mul_assoc]

theorem block_conjugation_descent (T X : CMatrix (N × M) (N × M)) (hT : CQ T) (m : M) :
    block (T*X*Tᴴ) m=block (T*dephaseMatrix X*Tᴴ) m := by
  have he := congrArg (fun Y => block Y m) (dephaseMatrix_conjugation T X hT)
  change block (dephaseMatrix (T*X*Tᴴ)) m=block (T*dephaseMatrix X*Tᴴ) m at he
  rw [block_dephaseMatrix] at he
  exact he

theorem extract_conjugation_descent (T : CMatrix (N × M) (N × M)) (hT : CQ T)
    (h : Hermitian (N × M)) :
    extract (conjugation T h)=NativeClassicalWire.translate (conjugation T) (extract h) := by
  funext m
  apply Subtype.ext
  change block (T*matrix h*Tᴴ) m=block (T*dephaseMatrix (matrix h)*Tᴴ) m
  exact block_conjugation_descent T (matrix h) hT m

theorem partialTrace_conjugation_descent (T X : CMatrix (N × M) (N × M)) (hT : CQ T) :
    partialTraceRight (T*X*Tᴴ)=partialTraceRight (T*dephaseMatrix X*Tᴴ) := by
  calc
    partialTraceRight (T*X*Tᴴ)=partialTraceRight (dephaseMatrix (T*X*Tᴴ)) :=
      (partialTrace_dephaseMatrix _).symm
    _ = partialTraceRight (T*dephaseMatrix X*Tᴴ) :=
      congrArg partialTraceRight (dephaseMatrix_conjugation T X hT)

theorem nativeReadout_conjugation_descent (T X : CMatrix (N × M) (N × M))
    (hT : CQ T) (q : M → ℝ) :
    nativeReadout q (T*X*Tᴴ)=nativeReadout q (T*dephaseMatrix X*Tᴴ) := by
  rw [nativeReadout_blocks,nativeReadout_blocks]
  exact Finset.sum_congr rfl (fun m _ =>
    congrArg (fun Y : CMatrix N N => q m • Y) (block_conjugation_descent T X hT m))

/-- Actual diagonalized mediator Density, preserving every original diagonal
entry and ordinary normalization, including singular and zero-weight cases. -/
def diagonalDensity (σ : Density M) : Density M where
  matrix := Matrix.diagonal (fun m => σ.matrix m m)
  positive := Matrix.PosSemidef.diagonal (fun m => σ.positive.diag_nonneg (i := m))
  trace_one := by
    rw [Matrix.trace_diagonal]
    exact σ.trace_one

theorem diagonalDensity_diagonal (σ : Density M) :
    NativeGPTProcessApplication.DiagonalMediator (diagonalDensity σ) := by
  intro m n hmn
  exact Matrix.diagonal_apply_ne _ hmn

theorem dephaseMatrix_tensor (R : CMatrix N N) (σ : Density M) :
    dephaseMatrix (R ⊗ₖ σ.matrix)=R ⊗ₖ (diagonalDensity σ).matrix := by
  ext ⟨i,m⟩ ⟨j,n⟩
  change (if m=n then R i j*σ.matrix m m else 0)=
    R i j*(Matrix.diagonal (fun k => σ.matrix k k)) m n
  by_cases h : m=n
  · subst n
    rw [if_pos rfl,Matrix.diagonal_apply_eq]
  · rw [if_neg h,Matrix.diagonal_apply_ne _ h,mul_zero]

section Native
variable {Code : Type w}

/-- Actual AG/BG lifts have the same mediator support as the local matrix. -/
theorem globalOperation_CQ (A : NativeAlphabet Code M) (c : Code)
    (hc : AtomicCommutation (A.operation c)) : CQ (globalOperation A c) := by
  have ht := CQ_of_atomicCommutation (A.operation c) hc
  rcases globalOperation_local A c with ha | hb
  · rw [ha]
    intro ⟨a,b⟩ ⟨d,e⟩ m n hmn
    change (1 : CMatrix Qubit Qubit) b e * A.operation c (a,m) (d,n)=0
    rw [ht a d m n hmn,mul_zero]
  · rw [hb]
    intro ⟨a,b⟩ ⟨d,e⟩ m n hmn
    change (1 : CMatrix Qubit Qubit) a d * A.operation c (b,m) (e,n)=0
    rw [ht b e m n hmn,mul_zero]

theorem jointPhi_preservesClassical (A : NativeAlphabet Code M) (c : Code)
    (hc : AtomicCommutation (A.operation c)) :
    PreservesClassical (NativeGPTProcessApplication.jointPhi A c) :=
  conjugation_preservesClassical _ (globalOperation_CQ A c hc)

theorem jointPhi_positive_CQ (A : NativeAlphabet Code M) (c : Code)
    (hc : AtomicCommutation (A.operation c)) (p : M → Hermitian Path) (hp : BlockPositive p) :
    (matrix (NativeGPTProcessApplication.jointPhi A c (embed p))).PosSemidef ∧
      CQ (matrix (NativeGPTProcessApplication.jointPhi A c (embed p))) :=
  ⟨conjugation_positive (globalOperation A c) (embed p) ((embed_positive_iff p).mpr hp),
    jointPhi_preservesClassical A c hc p hp⟩

theorem circuit_CQ (A : NativeAlphabet Code M) (declared : Set Code)
    (hcomm : ∀ c ∈ declared, AtomicCommutation (A.operation c)) :
    ∀ s, (∀ c ∈ s, c ∈ declared) → CQ (circuit A s) := by
  intro s
  induction s with
  | nil => intro _; exact CQ_one
  | cons c s ih =>
    intro hs
    change CQ (circuit A s * globalOperation A c)
    exact CQ_mul _ _ (ih (fun d hd => hs d (List.mem_cons_of_mem c hd)))
      (globalOperation_CQ A c (hcomm c (hs c (List.mem_cons_self ..))))

/-- All-Hermitian whole-word extraction descends through actual initial
dephasing; both sides run the SAME original native word. -/
theorem nativeRun_extract_descent (A : NativeAlphabet Code M) (declared : Set Code)
    (hcomm : ∀ c ∈ declared, AtomicCommutation (A.operation c))
    (s : List Code) (hs : ∀ c ∈ s, c ∈ declared) (h : Hermitian (Whole M)) :
    extract (nativeRun (NativeGPTProcessApplication.jointPhi A) s h)=
      extract (nativeRun (NativeGPTProcessApplication.jointPhi A) s (embed (extract h))) := by
  have hl : matrix (nativeRun (NativeGPTProcessApplication.jointPhi A) s h)=
      circuit A s * matrix h * (circuit A s)ᴴ :=
    NativeGPTProcessApplication.nativeRun_circuit A s h
  have hr : matrix (nativeRun (NativeGPTProcessApplication.jointPhi A) s (embed (extract h)))=
      circuit A s * matrix (embed (extract h)) * (circuit A s)ᴴ :=
    NativeGPTProcessApplication.nativeRun_circuit A s (embed (extract h))
  funext m
  apply Subtype.ext
  change block (matrix (nativeRun (NativeGPTProcessApplication.jointPhi A) s h)) m=
    block (matrix (nativeRun (NativeGPTProcessApplication.jointPhi A) s (embed (extract h)))) m
  rw [hl,hr]
  exact block_conjugation_descent (circuit A s) (matrix h) (circuit_CQ A declared hcomm s hs) m

/-- Same actual native reduced output for arbitrary coherent mediator input
and its actual diagonal density, on the unchanged alphabet and schedule. -/
theorem native_reduced_diagonalDensity (A : NativeAlphabet Code M) (declared : Set Code)
    (hcomm : ∀ c ∈ declared, AtomicCommutation (A.operation c))
    (s : List Code) (hs : ∀ c ∈ s, c ∈ declared) (ρ : Density Path) (σ : Density M) :
    ((nativeState A s (ρ.tensor σ)).marginalRight).matrix=
      ((nativeState A s (ρ.tensor (diagonalDensity σ))).marginalRight).matrix := by
  change partialTraceRight (circuit A s*(ρ.matrix ⊗ₖ σ.matrix)*(circuit A s)ᴴ)=
    partialTraceRight (circuit A s*(ρ.matrix ⊗ₖ (diagonalDensity σ).matrix)*(circuit A s)ᴴ)
  have he := partialTrace_conjugation_descent (circuit A s) (ρ.matrix ⊗ₖ σ.matrix)
    (circuit_CQ A declared hcomm s hs)
  rw [dephaseMatrix_tensor] at he
  exact he

theorem native_separable_of_atomicCommutation (A : NativeAlphabet Code M) (declared : Set Code)
    (hcomm : ∀ c ∈ declared, AtomicCommutation (A.operation c))
    (s : List Code) (hs : ∀ c ∈ s, c ∈ declared)
    (ρ : Density Path) (hρ : Classification.SeparableMatrix ρ.matrix) (σ : Density M) :
    Classification.SeparableMatrix ((nativeState A s (ρ.tensor σ)).marginalRight).matrix := by
  rw [native_reduced_diagonalDensity A declared hcomm s hs ρ σ]
  exact NativeGPTProcessApplication.actual_diagonal_native_separable A declared
    (fun c hc => jointPhi_preservesClassical A c (hcomm c hc)) s hs ρ hρ
    (diagonalDensity σ) (diagonalDensity_diagonal σ)

/-- Ent is read on the SAME actual physical output, with no PPT definition. -/
theorem native_no_entanglement_of_atomicCommutation
    (A : NativeAlphabet Code M) (declared : Set Code)
    (hcomm : ∀ c ∈ declared, AtomicCommutation (A.operation c))
    (s : List Code) (hs : ∀ c ∈ s, c ∈ declared)
    (ρ : Density Path) (hρ : Classification.SeparableMatrix ρ.matrix) (σ : Density M) :
    ¬ FiniteGPTOperationalDictionary.FrameworkEntangled
      (HermitianGPTSeparability.system Qubit) (HermitianGPTSeparability.system Qubit)
      (HermitianGPTSeparability.system Path) (HermitianGPTSeparability.product Qubit Qubit)
      (HermitianGPTSeparability.ofDensity ((nativeState A s (ρ.tensor σ)).marginalRight)) := by
  intro he
  exact ((HermitianGPTSeparability.two_qubit_density_entangled_iff _).mp he)
    (native_separable_of_atomicCommutation A declared hcomm s hs ρ hρ σ)

/-- Actual entangling phase word rejects the full primitive structural law;
commuting endpoint branches are insufficient for that law. -/
theorem phase_rejects_atomicCommutation (σ : Density Qubit) :
    ¬ (∀ c : Opcode, AtomicCommutation (qubitAlphabet.operation c)) := by
  intro hc
  have hsep := native_separable_of_atomicCommutation qubitAlphabet Set.univ
    (fun c _ => hc c) phaseSchedule (fun _ _ => Set.mem_univ _)
    Classification.productInput Classification.productInput_separable σ
  exact phase_native_entangles σ hsep

end Native
end SixBirdsQGGR.Mediation.AtomicMediatorAlgebra

#print axioms SixBirdsQGGR.Mediation.AtomicMediatorAlgebra.mediatorProjector_positive
#print axioms SixBirdsQGGR.Mediation.AtomicMediatorAlgebra.mediatorProjector_idempotent
#print axioms SixBirdsQGGR.Mediation.AtomicMediatorAlgebra.mediatorProjector_resolution
#print axioms SixBirdsQGGR.Mediation.AtomicMediatorAlgebra.atomicLift_diagonal
#print axioms SixBirdsQGGR.Mediation.AtomicMediatorAlgebra.CQ_of_atomicCommutation
#print axioms SixBirdsQGGR.Mediation.AtomicMediatorAlgebra.atomicCommutation_of_CQ
#print axioms SixBirdsQGGR.Mediation.AtomicMediatorAlgebra.atomicCommutation_iff_CQ
#print axioms SixBirdsQGGR.Mediation.AtomicMediatorAlgebra.CQ_one
#print axioms SixBirdsQGGR.Mediation.AtomicMediatorAlgebra.CQ_mul
#print axioms SixBirdsQGGR.Mediation.AtomicMediatorAlgebra.CQ_conjTranspose
#print axioms SixBirdsQGGR.Mediation.AtomicMediatorAlgebra.conjugation_preservesClassical
#print axioms SixBirdsQGGR.Mediation.AtomicMediatorAlgebra.block_dephaseMatrix
#print axioms SixBirdsQGGR.Mediation.AtomicMediatorAlgebra.partialTrace_dephaseMatrix
#print axioms SixBirdsQGGR.Mediation.AtomicMediatorAlgebra.atomic_sandwich_entry
#print axioms SixBirdsQGGR.Mediation.AtomicMediatorAlgebra.dephaseMatrix_atomic_sum
#print axioms SixBirdsQGGR.Mediation.AtomicMediatorAlgebra.dephaseMatrix_conjugation
#print axioms SixBirdsQGGR.Mediation.AtomicMediatorAlgebra.block_conjugation_descent
#print axioms SixBirdsQGGR.Mediation.AtomicMediatorAlgebra.extract_conjugation_descent
#print axioms SixBirdsQGGR.Mediation.AtomicMediatorAlgebra.partialTrace_conjugation_descent
#print axioms SixBirdsQGGR.Mediation.AtomicMediatorAlgebra.nativeReadout_conjugation_descent
#print axioms SixBirdsQGGR.Mediation.AtomicMediatorAlgebra.diagonalDensity_diagonal
#print axioms SixBirdsQGGR.Mediation.AtomicMediatorAlgebra.dephaseMatrix_tensor
#print axioms SixBirdsQGGR.Mediation.AtomicMediatorAlgebra.globalOperation_CQ
#print axioms SixBirdsQGGR.Mediation.AtomicMediatorAlgebra.jointPhi_preservesClassical
#print axioms SixBirdsQGGR.Mediation.AtomicMediatorAlgebra.jointPhi_positive_CQ
#print axioms SixBirdsQGGR.Mediation.AtomicMediatorAlgebra.circuit_CQ
#print axioms SixBirdsQGGR.Mediation.AtomicMediatorAlgebra.nativeRun_extract_descent
#print axioms SixBirdsQGGR.Mediation.AtomicMediatorAlgebra.native_reduced_diagonalDensity
#print axioms SixBirdsQGGR.Mediation.AtomicMediatorAlgebra.native_separable_of_atomicCommutation
#print axioms SixBirdsQGGR.Mediation.AtomicMediatorAlgebra.native_no_entanglement_of_atomicCommutation
#print axioms SixBirdsQGGR.Mediation.AtomicMediatorAlgebra.phase_rejects_atomicCommutation
end
