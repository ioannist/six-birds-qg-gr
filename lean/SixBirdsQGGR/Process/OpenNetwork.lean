import SixBirdsQGGR.Process.ControllerSelectors

/-! Open sequential network data without completeness assumptions. Selected
controller reports are genuine subchannels, not normalized circuits. The raw
amplitude Gram and density/Choi contraction are proved equal entry by entry. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.OpenNetwork
open Comb
variable {R E D U V : Type*} [Fintype R] [Fintype E] [Fintype D]
  [Fintype U] [Fintype V] [DecidableEq E] [DecidableEq D]

structure Data (R E D U V : Type*) where
  source : R → (Qubit×E) → ℂ
  link : U → CMatrix (Qubit×D) (Qubit×E)
  last : V → CMatrix Final (Qubit×D)

variable (C : Data R E D U V)
def prefixAmplitude (r : R) (u : U) (x : Qubit×Qubit×Qubit) (d : D) : ℂ :=
  ∑ e,C.source r (x.1,e)*C.link u (x.2.2,d) (x.2.1,e)
def amplitude (r : R) (u : U) (v : V) (i : Wire) : ℂ :=
  ∑ d,prefixAmplitude C r u (i.1,i.2.1,i.2.2.1) d*C.last v (finalIndex i) (i.2.2.2.1,d)
def matrix : CMatrix Wire Wire := ∑ r,∑ u,∑ v,
  Matrix.vecMulVec (amplitude C r u v) (star (amplitude C r u v))
def sourceMatrix : CMatrix (Qubit×E) (Qubit×E) :=
  ∑ r,Matrix.vecMulVec (C.source r) (star (C.source r))

theorem matrix_entry (i j : Wire) : matrix C i j=∑ r,∑ u,∑ v,
    amplitude C r u v i*star (amplitude C r u v j) := by
  simp [matrix,Matrix.sum_apply,Matrix.vecMulVec]

theorem positive : (matrix C).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro r _
  apply Matrix.posSemidef_sum
  intro u _
  exact Matrix.posSemidef_sum _ (fun v _ => Matrix.posSemidef_vecMulVec_self_star (amplitude C r u v))

def contraction (ρ : CMatrix (Qubit×E) (Qubit×E))
    (M : CMatrix ((Qubit×E)×(Qubit×D)) ((Qubit×E)×(Qubit×D)))
    (L : CMatrix ((Qubit×D)×Final) ((Qubit×D)×Final)) : CMatrix Wire Wire :=
  fun i j => ∑ e,∑ f,∑ d,∑ h,ρ (i.1,e) (j.1,f)*
    M ((j.2.1,f),(j.2.2.1,h)) ((i.2.1,e),(i.2.2.1,d))*
    L ((j.2.2.2.1,h),finalIndex j) ((i.2.2.2.1,d),finalIndex i)

theorem density_choi_return : matrix C=contraction (sourceMatrix C) (sourceChoi C.link) (sourceChoi C.last) := by
  ext i j
  rw [matrix_entry]
  simp only [amplitude,prefixAmplitude,star_sum,star_mul,Finset.sum_mul,Finset.mul_sum]
  rw [sum_hidden_paths]
  simp only [contraction,sourceMatrix,Matrix.sum_apply,Matrix.vecMulVec,Matrix.of_apply,Pi.star_apply,
    sourceChoi_entry,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro h _
  conv_rhs => rw [sum_three_reverse]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

def ofCircuit (C : Circuit R E D U V) : Data R E D U V := ⟨C.source,C.link,C.last⟩
theorem of_circuit_return (C : Circuit R E D U V) : matrix (ofCircuit C)=Comb.process C := rfl

end SixBirdsQGGR.Process.OpenNetwork
