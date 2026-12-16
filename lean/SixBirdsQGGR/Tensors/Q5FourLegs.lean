import SixBirdsQGGR.Tensors.Q5Local

/-! Expand all four boundary legs instead of assuming their scalar transfer.
Together with the explicit middle/half-bond contractions this returns the
normalized fourteen-edge local tensor network to its original boundary ket. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Q5

def fourLegTransfer : CMatrix HalfBoundary HalfBoundary := fun b c =>
  (∏ e : Fin 3, flatHalf (b.1 e) (c.1 e))*flatHalf b.2 c.2

theorem fourLegTransfer_eq : fourLegTransfer=boundaryTransfer := by
  ext ⟨u,p⟩ ⟨v,q⟩
  by_cases huv : u=v
  · subst v
    by_cases hpq : p=q
    · subst q
      simp [fourLegTransfer,boundaryTransfer,flatHalf,Matrix.smul_apply,Matrix.one_apply,
        Fin.prod_univ_succ,Complex.real_smul]
      push_cast
      ring
    · simp [fourLegTransfer,boundaryTransfer,flatHalf,Matrix.smul_apply,Matrix.one_apply,hpq]
  · have hex : ∃ e, u e≠v e := by
      by_contra! h
      exact huv (funext h)
    obtain ⟨e,he⟩ := hex
    have hz : (∏ e : Fin 3, flatHalf (u e) (v e))=0 :=
      Finset.prod_eq_zero (Finset.mem_univ e) (by simp [flatHalf,Matrix.one_apply,he])
    simp [fourLegTransfer,hz,boundaryTransfer,Matrix.smul_apply,Matrix.one_apply,huv]

def localNetworkKet (bond : Fin 3 → CMatrix (Fin 3) (Fin 3)) : CMatrix HalfBoundary HalfBoundary :=
  (fourLegTransfer*((9 : ℝ) • wedge))*
    FiniteTensor.matrix (fun e => bond e*middle*flatHalf)*
    (fourLegTransfer*((9 : ℝ) • wedge))ᵀ

theorem localNetworkKet_return (bond : Fin 3 → CMatrix (Fin 3) (Fin 3)) :
    localNetworkKet bond=ket bond := by
  unfold localNetworkKet
  rw [fourLegTransfer_eq]
  exact expandedKet_return bond

end SixBirdsQGGR.Q5
