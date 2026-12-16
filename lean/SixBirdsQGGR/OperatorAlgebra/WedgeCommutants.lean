import SixBirdsQGGR.OperatorAlgebra.NormalForm
import SixBirdsQGGR.OperatorAlgebra.FactorCommutants

noncomputable section
open scoped BigOperators Kronecker
namespace SixBirdsQGGR.NormalForm

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (A B : α → Type*) [∀ a, Fintype (A a)] [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]

def sectorProjector (a : α) : CMatrix (Carrier A B) (Carrier A B) :=
  Matrix.diagonal (fun i => if i.1=a then 1 else 0)

theorem leftHom_sector (a : α) :
    leftHom A B (fun g => if g=a then 1 else 0)=sectorProjector A B a := by
  rw [leftHom_apply]
  have hb : (fun g => (if g=a then (1 : CMatrix (A g) (A g)) else 0) ⊗ₖ
      (1 : CMatrix (B g) (B g)))=
      (fun g => Matrix.diagonal (fun _ : A g × B g => if g=a then (1 : ℂ) else 0)) := by
    funext g
    by_cases h : g=a <;> simp [h, Matrix.diagonal_zero]
  rw [hb, Matrix.blockDiagonal'_diagonal]
  rfl

theorem rightHom_sector (a : α) :
    rightHom A B (fun g => if g=a then 1 else 0)=sectorProjector A B a := by
  rw [rightHom_apply]
  have hb : (fun g => (1 : CMatrix (A g) (A g)) ⊗ₖ
      (if g=a then (1 : CMatrix (B g) (B g)) else 0))=
      (fun g => Matrix.diagonal (fun _ : A g × B g => if g=a then (1 : ℂ) else 0)) := by
    funext g
    by_cases h : g=a <;> simp [h, Matrix.diagonal_zero]
  rw [hb, Matrix.blockDiagonal'_diagonal]
  rfl

theorem blockDiagonal_of_commutes_sectors
    (H : CMatrix (Carrier A B) (Carrier A B))
    (hc : ∀ a, sectorProjector A B a*H=H*sectorProjector A B a) :
    Strictness.BlockDiagonal Sigma.fst H := by
  intro i j hij
  have he := congrArg (fun M : CMatrix (Carrier A B) (Carrier A B) => M i j) (hc i.1)
  dsimp only [sectorProjector] at he
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at he
  simpa [Ne.symm hij] using he

theorem commutant_leftHom_iff [∀ a, Nonempty (A a)]
    (H : CMatrix (Carrier A B) (Carrier A B)) :
    (∀ O, leftHom A B O*H=H*leftHom A B O) ↔ H ∈ rightAlgebra A B := by
  constructor
  · intro hc
    have hd := blockDiagonal_of_commutes_sectors A B H (fun a => by
      simpa only [leftHom_sector] using hc (fun g => if g=a then 1 else 0))
    obtain ⟨N,hN⟩ := (mem_native_range A B H).mpr hd
    change nativeHom A B N=H at hN
    have hf (a : α) : ∃ Q : CMatrix (B a) (B a), N a=(1 : CMatrix (A a) (A a)) ⊗ₖ Q := by
      apply (FactorCommutants.commutant_left_iff (N a)).mp
      intro O
      have he := hc (Pi.single a O)
      rw [← hN, nativeHom_apply, leftHom_apply,
        ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul] at he
      have he' := congrFun (Matrix.blockDiagonal'_injective he) a
      simpa using he'
    choose Q hQ using hf
    refine ⟨Q, ?_⟩
    change rightHom A B Q=H
    rw [rightHom_apply, ← hN, nativeHom_apply]
    congr 1
    funext a
    exact (hQ a).symm
  · rintro ⟨P,rfl⟩ O
    exact left_right_commute A B O P

theorem commutant_rightHom_iff [∀ a, Nonempty (B a)]
    (H : CMatrix (Carrier A B) (Carrier A B)) :
    (∀ O, rightHom A B O*H=H*rightHom A B O) ↔ H ∈ leftAlgebra A B := by
  constructor
  · intro hc
    have hd := blockDiagonal_of_commutes_sectors A B H (fun a => by
      simpa only [rightHom_sector] using hc (fun g => if g=a then 1 else 0))
    obtain ⟨N,hN⟩ := (mem_native_range A B H).mpr hd
    change nativeHom A B N=H at hN
    have hf (a : α) : ∃ Q : CMatrix (A a) (A a), N a=Q ⊗ₖ (1 : CMatrix (B a) (B a)) := by
      apply (FactorCommutants.commutant_right_iff (N a)).mp
      intro O
      have he := hc (Pi.single a O)
      rw [← hN, nativeHom_apply, rightHom_apply,
        ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul] at he
      have he' := congrFun (Matrix.blockDiagonal'_injective he) a
      simpa using he'
    choose Q hQ using hf
    refine ⟨Q, ?_⟩
    change leftHom A B Q=H
    rw [leftHom_apply, ← hN, nativeHom_apply]
    congr 1
    funext a
    exact (hQ a).symm
  · rintro ⟨P,rfl⟩ O
    exact (left_right_commute A B P O).symm

theorem centralizer_left [∀ a, Nonempty (A a)] :
    Subalgebra.centralizer ℂ (leftAlgebra A B : Set _)=rightAlgebra A B := by
  ext H
  rw [Subalgebra.mem_centralizer_iff, ← commutant_leftHom_iff]
  constructor
  · intro h O
    exact h _ ⟨O,rfl⟩
  · intro h M hM
    obtain ⟨O,rfl⟩ := hM
    exact h O

theorem centralizer_right [∀ a, Nonempty (B a)] :
    Subalgebra.centralizer ℂ (rightAlgebra A B : Set _)=leftAlgebra A B := by
  ext H
  rw [Subalgebra.mem_centralizer_iff, ← commutant_rightHom_iff]
  constructor
  · intro h O
    exact h _ ⟨O,rfl⟩
  · intro h M hM
    obtain ⟨O,rfl⟩ := hM
    exact h O

end SixBirdsQGGR.NormalForm
