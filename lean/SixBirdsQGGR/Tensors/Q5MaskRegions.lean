import SixBirdsQGGR.Tensors.Q5Coordinates
import SixBirdsQGGR.Foundation.SparseGram
import SixBirdsQGGR.Entropy.Complementary

/-! Full physical regions indexed by arbitrary terminal subsets. Restriction
and its complement form a bijective change of all eight physical coordinates.
The original sparse ket is derived before any diagonal criterion is applied. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Q5

abbrev MaskIndex (S : Finset (Fin 8)) := {i : Fin 8 // i∈S}
abbrev MaskCoordinates (S : Finset (Fin 8)) := MaskIndex S → Fin 3

def coordinateSplit (S : Finset (Fin 8)) : (Fin 8 → Fin 3) ≃ MaskCoordinates S × MaskCoordinates Sᶜ where
  toFun x := (fun i => x i.val,fun i => x i.val)
  invFun x i := if hi : i∈S then x.1 ⟨i,hi⟩ else x.2 ⟨i,by simpa using hi⟩
  left_inv x := by funext i; by_cases hi : i∈S <;> simp [hi]
  right_inv x := by
    apply Prod.ext
    · funext i; simp [i.property]
    · funext i
      have hi : i.val∉S := Finset.mem_compl.mp i.property
      simp [hi]

def maskRegion (S : Finset (Fin 8)) :
    (HalfBoundary × HalfBoundary) ≃ MaskCoordinates S × MaskCoordinates Sᶜ :=
  physicalEquiv.trans (coordinateSplit S)

def maskProjection (S : Finset (Fin 8)) (u : Bridge) : MaskCoordinates S :=
  fun i => physicalCoordinates (placement u,placement u) i.val

theorem maskRegion_projections (S : Finset (Fin 8)) (b : HalfBoundary × HalfBoundary) :
    maskRegion S b=(fun i => physicalCoordinates b i.val,fun i => physicalCoordinates b i.val) := rfl

theorem maskRegion_placement (S : Finset (Fin 8)) (u : Bridge) :
    maskRegion S (placement u,placement u)=(maskProjection S u,maskProjection Sᶜ u) := rfl

theorem original_ket_sum (lam : Fin 3 → Fin 3 → ℂ) (b : HalfBoundary × HalfBoundary) :
    ket (diagonalBonds lam) b.1 b.2=
      ∑ u,if b=(placement u,placement u) then diagonalAmplitude lam u else 0 := by
  rcases b with ⟨⟨u,p⟩,v,q⟩
  rw [diagonal_ket_apply]
  by_cases huv : u=v
  · subst v
    simp [placement,Prod.mk.injEq,ite_and,eq_comm]
  · simp [placement,Prod.mk.injEq,ite_and,eq_comm,huv,Ne.symm huv]

theorem regional_sparse_synthesis {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (e : (HalfBoundary × HalfBoundary) ≃ A × B) (lam : Fin 3 → Fin 3 → ℂ) :
    regionalKet e lam=
      basisEncoding (fun u => (e (placement u,placement u)).1)*Matrix.diagonal (diagonalAmplitude lam)*
        (basisEncoding (fun u => (e (placement u,placement u)).2))ᵀ := by
  ext a b
  rw [sparse_synthesis_apply]
  change ket (diagonalBonds lam) (e.symm (a,b)).1 (e.symm (a,b)).2=_
  rw [original_ket_sum]
  apply Finset.sum_congr rfl
  intro u _
  simp only [Equiv.symm_apply_eq,Prod.ext_iff]

theorem mask_sparse_synthesis (S : Finset (Fin 8)) (lam : Fin 3 → Fin 3 → ℂ) :
    regionalKet (maskRegion S) lam=
      basisEncoding (maskProjection S)*Matrix.diagonal (diagonalAmplitude lam)*(basisEncoding (maskProjection Sᶜ))ᵀ :=
  regional_sparse_synthesis (maskRegion S) lam

theorem mask_reduction_diagonal (S : Finset (Fin 8)) (lam : Fin 3 → Fin 3 → ℂ)
    (hg : Function.Injective (maskProjection Sᶜ)) :
    regionalReduction (maskRegion S) lam=
      Matrix.diagonal (fiberSum (maskProjection S) (fun u => diagonalAmplitude lam u*star (diagonalAmplitude lam u))) := by
  rw [regional_reduction_return,mask_sparse_synthesis]
  exact sparse_reduction_diagonal _ _ hg _

theorem mask_projection_joint_injective (S : Finset (Fin 8)) :
    Function.Injective (fun u => (maskProjection S u,maskProjection Sᶜ u)) := by
  intro u v he
  have hp : (placement u,placement u)=(placement v,placement v) :=
    (maskRegion S).injective he
  exact placement_injective (congrArg (fun p => p.1) hp)

end SixBirdsQGGR.Q5
