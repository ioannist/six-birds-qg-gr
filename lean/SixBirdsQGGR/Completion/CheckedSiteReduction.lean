import SixBirdsQGGR.Completion.CheckedRayProduct

/-! Terminating column reduction. The induction parameter is the set of
basis columns still allowed to move. The construction leaves every previously
fixed column untouched, even when the new column needs a complex phase. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open scoped Matrix Kronecker ComplexOrder BigOperators
open Matrix
namespace SixBirdsQGGR.Completion.Gravity

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem preserves_pairing (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (v w : ι → ℂ) :
    star (U *ᵥ v) ⬝ᵥ (U *ᵥ w) = star v ⬝ᵥ w := by
  rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec,hU,one_mulVec]

def ket (i : ι) : ι → ℂ := Pi.single i 1

theorem col_induction (S : Finset (Pair ι)) (U : Matrix (Pair ι) (Pair ι) ℂ)
    (hu : Uᴴ * U = 1) (hfix : ∀ j ∉ S, U *ᵥ ket j = ket j) :
    Realizes U (3 * S.card) := by
  induction S using Finset.induction_on generalizing U with
  | empty =>
    have h : U = 1 := by
      ext i j
      have c := hfix j (Finset.notMem_empty j)
      rw [ket,mulVec_single_one] at c
      have t := congrFun c i
      simpa [Pi.single_apply,Matrix.one_apply] using t
    exact ⟨[],by simp,by simp [h]⟩
  | @insert i T hi ih =>
    let v := U *ᵥ ket i - ket i
    obtain ⟨a,ha,he⟩ := align _ _ (mass_unit U hu (ket i))
    let R := rot v a
    have hr : Rᴴ * R = 1 := rot_unit v ha
    have hur : (R*U)ᴴ * (R*U) = 1 := by
      rw [conjTranspose_mul,mul_assoc,← mul_assoc Rᴴ,hr,one_mul,hu]
    have hf : ∀ j ∉ T, (R*U) *ᵥ ket j = ket j := by
      intro j hj
      rw [← mulVec_mulVec]
      by_cases ji : j = i
      · subst j
        exact he
      have hh := hfix j (by simp [ji,hj])
      have eq := preserves_pairing U hu (ket i) (ket j)
      rw [hh] at eq
      rw [hh]
      apply rot_fix
      unfold v
      rw [star_sub,sub_dotProduct,eq,sub_self]
    have hr' : Realizes Rᴴ 3 := by
      unfold R
      rw [rot_adj]
      exact realizes_rot v (by rw [star_star,mul_comm,ha])
    have hd := realizes_mul hr' (ih _ hur hf)
    rw [← mul_assoc,hr,one_mul] at hd
    rw [Finset.card_insert_of_notMem hi, Nat.mul_add, Nat.mul_one,Nat.add_comm]
    exact hd

theorem all_sites (U : Matrix (Pair ι) (Pair ι) ℂ) (hu : Uᴴ * U = 1) :
    Realizes U (3 * Fintype.card (Pair ι)) :=
  col_induction Finset.univ U hu (by simp)

end SixBirdsQGGR.Completion.Gravity
