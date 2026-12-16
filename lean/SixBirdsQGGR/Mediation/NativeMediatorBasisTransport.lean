import SixBirdsQGGR.Mediation.AtomicMediatorAlgebra
import SixBirdsQGGR.Mediation.CommonMediatorBasis

/-! P3052 UNEXECUTED SOURCE. Actual same-M mediator basis covariance of
NativeAlphabet operations, local/global lifts, words, preparations and AB
readouts. A constructed common basis for ALL declared coupling coefficients
then gives a direct exclusion. No physical basis-change gate, target-return
field, chosen initial mediator state, or full Cl_alg identification is input. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsQGGR.Mediation.NativeMediatorBasisTransport
open FixedMediatorWords ProcessEmbedding

universe u v w
variable {M : Type u} [Fintype M] [DecidableEq M]

theorem unitary_right (V : CMatrix M M) (hV : IsEncoding V) : V*Vᴴ=1 :=
  mul_eq_one_comm.mp (show Vᴴ*V=1 from hV)

theorem unitary_adjoint (V : CMatrix M M) (hV : IsEncoding V) : IsEncoding Vᴴ := by
  change (Vᴴ)ᴴ*Vᴴ=1
  rw [Matrix.conjTranspose_conjTranspose]
  exact unitary_right V hV

def basisConjugate (V X : CMatrix M M) : CMatrix M M := Vᴴ*X*V

theorem basisConjugate_one (V : CMatrix M M) (hV : IsEncoding V) : basisConjugate V 1=1 := by
  change Vᴴ*1*V=1
  rw [Matrix.mul_one]
  exact hV

theorem basisConjugate_mul (V : CMatrix M M) (hV : IsEncoding V) (X Y : CMatrix M M) :
    basisConjugate V X * basisConjugate V Y=basisConjugate V (X*Y) := by
  change (Vᴴ*X*V)*(Vᴴ*Y*V)=Vᴴ*(X*Y)*V
  calc
    (Vᴴ*X*V)*(Vᴴ*Y*V)=Vᴴ*X*(V*Vᴴ)*Y*V := by simp only [Matrix.mul_assoc]
    _ = Vᴴ*(X*Y)*V := by
      rw [unitary_right V hV,Matrix.mul_one]
      simp only [Matrix.mul_assoc]

theorem basisConjugate_adjoint (V X : CMatrix M M) :
    (basisConjugate V X)ᴴ=basisConjugate V Xᴴ := by
  change (Vᴴ*X*V)ᴴ=Vᴴ*Xᴴ*V
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  exact (Matrix.mul_assoc _ _ _).symm

theorem basisConjugate_conjugation (V : CMatrix M M) (hV : IsEncoding V)
    (T X : CMatrix M M) :
    basisConjugate V T * basisConjugate V X * (basisConjugate V T)ᴴ=
      basisConjugate V (T*X*Tᴴ) := by
  rw [basisConjugate_adjoint,basisConjugate_mul V hV,basisConjugate_mul V hV]

theorem basisConjugate_valid (V T : CMatrix M M) (hV : IsEncoding V) (hT : IsEncoding T) :
    IsEncoding (basisConjugate V T) :=
  encoding_mul _ _ (encoding_mul _ _ (unitary_adjoint V hV) hT) hV

section Tensor
variable {N : Type v} [Fintype N] [DecidableEq N]

def basisLift (V : CMatrix M M) : CMatrix (N × M) (N × M) :=
  (1 : CMatrix N N) ⊗ₖ V

theorem basisLift_adjoint (V : CMatrix M M) : (basisLift (N := N) V)ᴴ=basisLift Vᴴ := by
  change ((1 : CMatrix N N) ⊗ₖ V)ᴴ=(1 : CMatrix N N) ⊗ₖ Vᴴ
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]

theorem basisLift_valid (V : CMatrix M M) (hV : IsEncoding V) :
    IsEncoding (basisLift (N := N) V) := by
  change ((1 : CMatrix N N) ⊗ₖ V)ᴴ*((1 : CMatrix N N) ⊗ₖ V)=1
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,show Vᴴ*V=1 from hV,
    Matrix.one_kronecker_one]

/-- Actual matter-index coefficient, retaining every original mediator entry. -/
def coefficient (X : CMatrix (N × M) (N × M)) (a b : N) : CMatrix M M :=
  X.submatrix (fun m => (a,m)) (fun n => (b,n))

theorem coefficient_basisLift_left (V : CMatrix M M)
    (X : CMatrix (N × M) (N × M)) (a b : N) :
    coefficient (basisLift V*X) a b=V*coefficient X a b := by
  ext m n
  change (∑ p : N × M, ((1 : CMatrix N N) a p.1*V m p.2)*X p (b,n))=
    ∑ k, V m k*X (a,k) (b,n)
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ i : N, if a=i then ∑ k, V m k*X (i,k) (b,n) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : a=i
      · rw [if_pos h]
        exact Finset.sum_congr rfl (fun k _ => by rw [Matrix.one_apply,if_pos h,one_mul])
      · rw [if_neg h]
        exact Finset.sum_eq_zero (fun k _ => by rw [Matrix.one_apply,if_neg h,zero_mul,zero_mul])
    _ = _ := Fintype.sum_ite_eq a _

theorem coefficient_basisLift_right (V : CMatrix M M)
    (X : CMatrix (N × M) (N × M)) (a b : N) :
    coefficient (X*basisLift V) a b=coefficient X a b*V := by
  ext m n
  change (∑ p : N × M, X (a,m) p*((1 : CMatrix N N) p.1 b*V p.2 n))=
    ∑ k, X (a,m) (b,k)*V k n
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ i : N, if i=b then ∑ k, X (a,m) (i,k)*V k n else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i=b
      · rw [if_pos h]
        exact Finset.sum_congr rfl (fun k _ => by rw [Matrix.one_apply,if_pos h,one_mul])
      · rw [if_neg h]
        exact Finset.sum_eq_zero (fun k _ => by rw [Matrix.one_apply,if_neg h,zero_mul,mul_zero])
    _ = _ := Fintype.sum_ite_eq' b _

theorem coefficient_basisConjugate (V : CMatrix M M)
    (X : CMatrix (N × M) (N × M)) (a b : N) :
    coefficient (basisConjugate (basisLift V) X) a b=
      basisConjugate V (coefficient X a b) := by
  change coefficient ((basisLift V)ᴴ*X*basisLift V) a b=Vᴴ*coefficient X a b*V
  rw [basisLift_adjoint,coefficient_basisLift_right,coefficient_basisLift_left]

/-- Unconditional actual partial trace is invariant on ALL complex joint
matrices, not just a specified preparation or a chosen output. -/
theorem partialTrace_basisConjugate (V : CMatrix M M) (hV : IsEncoding V)
    (X : CMatrix (N × M) (N × M)) :
    partialTraceRight (basisConjugate (basisLift V) X)=partialTraceRight X := by
  ext a b
  change Matrix.trace (coefficient (basisConjugate (basisLift V) X) a b)=
    Matrix.trace (coefficient X a b)
  rw [coefficient_basisConjugate]
  have he := encoding_trace Vᴴ (unitary_adjoint V hV) (coefficient X a b)
  rw [Matrix.conjTranspose_conjTranspose] at he
  exact he

theorem basisConjugate_tensor (V : CMatrix M M) (R : CMatrix N N) (X : CMatrix M M) :
    basisConjugate (basisLift V) (R ⊗ₖ X)=R ⊗ₖ basisConjugate V X := by
  change ((1 : CMatrix N N) ⊗ₖ V)ᴴ*(R ⊗ₖ X)*((1 : CMatrix N N) ⊗ₖ V)=_
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  rfl

end Tensor

def basisDensity (V : CMatrix M M) (hV : IsEncoding V) (σ : Density M) : Density M :=
  σ.encode Vᴴ (unitary_adjoint V hV)

theorem basisDensity_matrix (V : CMatrix M M) (hV : IsEncoding V) (σ : Density M) :
    (basisDensity V hV σ).matrix=basisConjugate V σ.matrix := by
  change Vᴴ*σ.matrix*(Vᴴ)ᴴ=Vᴴ*σ.matrix*V
  rw [Matrix.conjTranspose_conjTranspose]

theorem product_preparation_covariance (V : CMatrix M M) (hV : IsEncoding V)
    (ρ : Density Path) (σ : Density M) :
    basisConjugate (basisLift V) (ρ.tensor σ).matrix=(ρ.tensor (basisDensity V hV σ)).matrix := by
  change basisConjugate (basisLift V) (ρ.matrix ⊗ₖ σ.matrix)=
    ρ.matrix ⊗ₖ (basisDensity V hV σ).matrix
  rw [basisConjugate_tensor,basisDensity_matrix]

theorem basisLift_ag (V : CMatrix M M) :
    ((1 : CMatrix Qubit Qubit) ⊗ₖ basisLift (N := Qubit) V).submatrix agLayout agLayout=
      basisLift (N := Path) V := by
  ext ⟨⟨a,b⟩,m⟩ ⟨⟨c,d⟩,n⟩
  change (1 : CMatrix Qubit Qubit) b d*((1 : CMatrix Qubit Qubit) a c*V m n)=
    (1 : CMatrix Path Path) (a,b) (c,d)*V m n
  by_cases hac : a=c <;> by_cases hbd : b=d <;>
    simp [Matrix.one_apply,Prod.mk.injEq,hac,hbd]

theorem basisLift_bg (V : CMatrix M M) :
    ((1 : CMatrix Qubit Qubit) ⊗ₖ basisLift (N := Qubit) V).submatrix bgLayout bgLayout=
      basisLift (N := Path) V := by
  ext ⟨⟨a,b⟩,m⟩ ⟨⟨c,d⟩,n⟩
  change (1 : CMatrix Qubit Qubit) a c*((1 : CMatrix Qubit Qubit) b d*V m n)=
    (1 : CMatrix Path Path) (a,b) (c,d)*V m n
  by_cases hac : a=c <;> by_cases hbd : b=d <;>
    simp [Matrix.one_apply,Prod.mk.injEq,hac,hbd]

theorem reindex_basisConjugate (e : Whole M ≃ Qubit × (Qubit × M))
    (S T : CMatrix (Qubit × M) (Qubit × M)) :
    ((1 : CMatrix Qubit Qubit) ⊗ₖ basisConjugate S T).submatrix e e=
      basisConjugate (((1 : CMatrix Qubit Qubit) ⊗ₖ S).submatrix e e)
        (((1 : CMatrix Qubit Qubit) ⊗ₖ T).submatrix e e) := by
  change ((1 : CMatrix Qubit Qubit) ⊗ₖ (Sᴴ*T*S)).submatrix e e=
    (((1 : CMatrix Qubit Qubit) ⊗ₖ S).submatrix e e)ᴴ *
      (((1 : CMatrix Qubit Qubit) ⊗ₖ T).submatrix e e) *
      (((1 : CMatrix Qubit Qubit) ⊗ₖ S).submatrix e e)
  rw [Matrix.conjTranspose_submatrix,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

section Native
variable {Code : Type w}

/-- A coordinate change on the original native data: exactly the SAME Code
and lab fields, not a new physical operation or an enlarged schedule. -/
def basisAlphabet (A : NativeAlphabet Code M) (V : CMatrix M M) (hV : IsEncoding V) :
    NativeAlphabet Code M where
  lab := A.lab
  operation c := basisConjugate (basisLift V) (A.operation c)
  unitary c := basisConjugate_valid _ _ (basisLift_valid V hV) (A.unitary c)

theorem basisAlphabet_lab (A : NativeAlphabet Code M) (V : CMatrix M M) (hV : IsEncoding V)
    (c : Code) : (basisAlphabet A V hV).lab c=A.lab c := rfl

theorem basisAlphabet_coefficient (A : NativeAlphabet Code M) (V : CMatrix M M)
    (hV : IsEncoding V) (c : Code) (a b : Qubit) :
    coefficient ((basisAlphabet A V hV).operation c) a b=
      basisConjugate V (coefficient (A.operation c) a b) :=
  coefficient_basisConjugate V (A.operation c) a b

theorem globalOperation_covariance (A : NativeAlphabet Code M) (V : CMatrix M M)
    (hV : IsEncoding V) (c : Code) :
    globalOperation (basisAlphabet A V hV) c=
      basisConjugate (basisLift V) (globalOperation A c) := by
  cases hc : A.lab c with
  | a =>
    have ht : (basisAlphabet A V hV).lab c=Lab.a := hc
    rw [NativeGPTProcessApplication.globalOperation_A _ c ht,
      NativeGPTProcessApplication.globalOperation_A A c hc]
    change ((1 : CMatrix Qubit Qubit) ⊗ₖ
      basisConjugate (basisLift V) (A.operation c)).submatrix agLayout agLayout=
        basisConjugate (basisLift (N := Path) V)
          (((1 : CMatrix Qubit Qubit) ⊗ₖ A.operation c).submatrix agLayout agLayout)
    rw [reindex_basisConjugate,basisLift_ag]
  | b =>
    have ht : (basisAlphabet A V hV).lab c=Lab.b := hc
    rw [NativeGPTProcessApplication.globalOperation_B _ c ht,
      NativeGPTProcessApplication.globalOperation_B A c hc]
    change ((1 : CMatrix Qubit Qubit) ⊗ₖ
      basisConjugate (basisLift V) (A.operation c)).submatrix bgLayout bgLayout=
        basisConjugate (basisLift (N := Path) V)
          (((1 : CMatrix Qubit Qubit) ⊗ₖ A.operation c).submatrix bgLayout bgLayout)
    rw [reindex_basisConjugate,basisLift_bg]

theorem circuit_covariance (A : NativeAlphabet Code M) (V : CMatrix M M)
    (hV : IsEncoding V) (s : List Code) :
    circuit (basisAlphabet A V hV) s=basisConjugate (basisLift V) (circuit A s) := by
  induction s with
  | nil =>
    change 1=basisConjugate (basisLift (N := Path) V) 1
    exact (basisConjugate_one _ (basisLift_valid V hV)).symm
  | cons c s ih =>
    change circuit (basisAlphabet A V hV) s*globalOperation (basisAlphabet A V hV) c=
      basisConjugate (basisLift V) (circuit A s*globalOperation A c)
    rw [ih,globalOperation_covariance]
    exact basisConjugate_mul _ (basisLift_valid V hV) _ _

theorem nativeState_covariance (A : NativeAlphabet Code M) (V : CMatrix M M)
    (hV : IsEncoding V) (s : List Code) (ρ : Density Path) (σ : Density M) :
    (nativeState (basisAlphabet A V hV) s (ρ.tensor (basisDensity V hV σ))).matrix=
      basisConjugate (basisLift V) (nativeState A s (ρ.tensor σ)).matrix := by
  have hp : ρ.matrix ⊗ₖ (basisDensity V hV σ).matrix=
      basisConjugate (basisLift V) (ρ.matrix ⊗ₖ σ.matrix) :=
    (product_preparation_covariance V hV ρ σ).symm
  change circuit (basisAlphabet A V hV) s * (ρ.matrix ⊗ₖ (basisDensity V hV σ).matrix) *
    (circuit (basisAlphabet A V hV) s)ᴴ=
      basisConjugate (basisLift V) (circuit A s*(ρ.matrix ⊗ₖ σ.matrix)*(circuit A s)ᴴ)
  rw [circuit_covariance,hp]
  exact basisConjugate_conjugation _ (basisLift_valid V hV) _ _

/-- Both sides are actual reduced outputs, with the original schedule and
arbitrary original mediator preparation transported by its proved dictionary. -/
theorem native_reduced_covariance (A : NativeAlphabet Code M) (V : CMatrix M M)
    (hV : IsEncoding V) (s : List Code) (ρ : Density Path) (σ : Density M) :
    ((nativeState (basisAlphabet A V hV) s (ρ.tensor (basisDensity V hV σ))).marginalRight).matrix=
      ((nativeState A s (ρ.tensor σ)).marginalRight).matrix := by
  change partialTraceRight (nativeState (basisAlphabet A V hV) s
    (ρ.tensor (basisDensity V hV σ))).matrix=
      partialTraceRight (nativeState A s (ρ.tensor σ)).matrix
  rw [nativeState_covariance]
  exact partialTrace_basisConjugate V hV _

/-- A single basis, CONSTRUCTED from the whole represented commutative
coupling algebra, gives atomic commutation for every actual declared opcode. -/
theorem exists_atomic_basis_for_alphabet (A : NativeAlphabet Code M)
    (D : StarSubalgebra ℂ (CMatrix M M)) (hD : ∀ a b : D, a*b=b*a)
    (declared : Set Code)
    (hcoeff : ∀ c ∈ declared, ∀ a b : Qubit, coefficient (A.operation c) a b ∈ D) :
    ∃ (V : CMatrix M M) (hV : IsEncoding V),
      ∀ c ∈ declared, AtomicMediatorAlgebra.AtomicCommutation ((basisAlphabet A V hV).operation c) := by
  obtain ⟨V,hV,_hVr,hdiag⟩ := CommonMediatorBasis.exists_starAlgebra_diagonal_conjugation D hD
  refine ⟨V,hV,?_⟩
  intro c hc
  apply AtomicMediatorAlgebra.atomicCommutation_of_CQ
  intro a b m n hmn
  obtain ⟨μ,hμ⟩ := hdiag (coefficient (A.operation c) a b) (hcoeff c hc a b)
  have he : coefficient ((basisAlphabet A V hV).operation c) a b=Matrix.diagonal μ :=
    (basisAlphabet_coefficient A V hV c a b).trans hμ
  change coefficient ((basisAlphabet A V hV).operation c) a b m n=0
  rw [he]
  exact Matrix.diagonal_apply_ne _ hmn

/-- Direct exclusion for the precise full declared COUPLING coefficient
algebra condition, on every original input and the actual original output. -/
theorem native_separable_of_commutative_couplingAlgebra (A : NativeAlphabet Code M)
    (D : StarSubalgebra ℂ (CMatrix M M)) (hD : ∀ a b : D, a*b=b*a)
    (declared : Set Code)
    (hcoeff : ∀ c ∈ declared, ∀ a b : Qubit, coefficient (A.operation c) a b ∈ D)
    (s : List Code) (hs : ∀ c ∈ s, c ∈ declared)
    (ρ : Density Path) (hρ : Classification.SeparableMatrix ρ.matrix) (σ : Density M) :
    Classification.SeparableMatrix ((nativeState A s (ρ.tensor σ)).marginalRight).matrix := by
  obtain ⟨V,hV,hcomm⟩ := exists_atomic_basis_for_alphabet A D hD declared hcoeff
  have hsep := AtomicMediatorAlgebra.native_separable_of_atomicCommutation
    (basisAlphabet A V hV) declared hcomm s hs ρ hρ (basisDensity V hV σ)
  rw [native_reduced_covariance] at hsep
  exact hsep

theorem native_no_entanglement_of_commutative_couplingAlgebra (A : NativeAlphabet Code M)
    (D : StarSubalgebra ℂ (CMatrix M M)) (hD : ∀ a b : D, a*b=b*a)
    (declared : Set Code)
    (hcoeff : ∀ c ∈ declared, ∀ a b : Qubit, coefficient (A.operation c) a b ∈ D)
    (s : List Code) (hs : ∀ c ∈ s, c ∈ declared)
    (ρ : Density Path) (hρ : Classification.SeparableMatrix ρ.matrix) (σ : Density M) :
    ¬ FiniteGPTOperationalDictionary.FrameworkEntangled
      (HermitianGPTSeparability.system Qubit) (HermitianGPTSeparability.system Qubit)
      (HermitianGPTSeparability.system Path) (HermitianGPTSeparability.product Qubit Qubit)
      (HermitianGPTSeparability.ofDensity ((nativeState A s (ρ.tensor σ)).marginalRight)) := by
  intro he
  exact ((HermitianGPTSeparability.two_qubit_density_entangled_iff _).mp he)
    (native_separable_of_commutative_couplingAlgebra A D hD declared hcoeff s hs ρ hρ σ)

theorem phase_rejects_commutative_couplingAlgebra (D : StarSubalgebra ℂ (CMatrix Qubit Qubit))
    (hD : ∀ a b : D, a*b=b*a) (σ : Density Qubit) :
    ¬ (∀ c : Opcode, ∀ a b : Qubit, coefficient (qubitAlphabet.operation c) a b ∈ D) := by
  intro hc
  have hsep := native_separable_of_commutative_couplingAlgebra qubitAlphabet D hD Set.univ
    (fun c _ => hc c) phaseSchedule (fun _ _ => Set.mem_univ _)
    Classification.productInput Classification.productInput_separable σ
  exact phase_native_entangles σ hsep

end Native
end SixBirdsQGGR.Mediation.NativeMediatorBasisTransport

#print axioms SixBirdsQGGR.Mediation.NativeMediatorBasisTransport.unitary_right
#print axioms SixBirdsQGGR.Mediation.NativeMediatorBasisTransport.unitary_adjoint
#print axioms SixBirdsQGGR.Mediation.NativeMediatorBasisTransport.basisConjugate_one
#print axioms SixBirdsQGGR.Mediation.NativeMediatorBasisTransport.basisConjugate_mul
#print axioms SixBirdsQGGR.Mediation.NativeMediatorBasisTransport.basisConjugate_adjoint
#print axioms SixBirdsQGGR.Mediation.NativeMediatorBasisTransport.basisConjugate_conjugation
#print axioms SixBirdsQGGR.Mediation.NativeMediatorBasisTransport.basisConjugate_valid
#print axioms SixBirdsQGGR.Mediation.NativeMediatorBasisTransport.basisLift_adjoint
#print axioms SixBirdsQGGR.Mediation.NativeMediatorBasisTransport.basisLift_valid
#print axioms SixBirdsQGGR.Mediation.NativeMediatorBasisTransport.coefficient_basisLift_left
#print axioms SixBirdsQGGR.Mediation.NativeMediatorBasisTransport.coefficient_basisLift_right
#print axioms SixBirdsQGGR.Mediation.NativeMediatorBasisTransport.coefficient_basisConjugate
#print axioms SixBirdsQGGR.Mediation.NativeMediatorBasisTransport.partialTrace_basisConjugate
#print axioms SixBirdsQGGR.Mediation.NativeMediatorBasisTransport.basisConjugate_tensor
#print axioms SixBirdsQGGR.Mediation.NativeMediatorBasisTransport.basisDensity_matrix
#print axioms SixBirdsQGGR.Mediation.NativeMediatorBasisTransport.product_preparation_covariance
#print axioms SixBirdsQGGR.Mediation.NativeMediatorBasisTransport.basisLift_ag
#print axioms SixBirdsQGGR.Mediation.NativeMediatorBasisTransport.basisLift_bg
#print axioms SixBirdsQGGR.Mediation.NativeMediatorBasisTransport.reindex_basisConjugate
#print axioms SixBirdsQGGR.Mediation.NativeMediatorBasisTransport.basisAlphabet_lab
#print axioms SixBirdsQGGR.Mediation.NativeMediatorBasisTransport.basisAlphabet_coefficient
#print axioms SixBirdsQGGR.Mediation.NativeMediatorBasisTransport.globalOperation_covariance
#print axioms SixBirdsQGGR.Mediation.NativeMediatorBasisTransport.circuit_covariance
#print axioms SixBirdsQGGR.Mediation.NativeMediatorBasisTransport.nativeState_covariance
#print axioms SixBirdsQGGR.Mediation.NativeMediatorBasisTransport.native_reduced_covariance
#print axioms SixBirdsQGGR.Mediation.NativeMediatorBasisTransport.exists_atomic_basis_for_alphabet
#print axioms SixBirdsQGGR.Mediation.NativeMediatorBasisTransport.native_separable_of_commutative_couplingAlgebra
#print axioms SixBirdsQGGR.Mediation.NativeMediatorBasisTransport.native_no_entanglement_of_commutative_couplingAlgebra
#print axioms SixBirdsQGGR.Mediation.NativeMediatorBasisTransport.phase_rejects_commutative_couplingAlgebra
end
