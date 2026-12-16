import SixBirdsQGGR.Tensors.Q5Regions

/-! Concrete coherent regional coefficient matrices of the original Q5 ket.
All four retained and all four traced physical coordinates remain present. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Q5

abbrev PairCopy := (Fin 3 × Fin 3) × (Fin 3 × Fin 3)

def regionPair : (HalfBoundary × HalfBoundary) ≃ PairCopy × PairCopy where
  toFun b := (((b.1.1 0,b.1.1 1),(b.2.1 0,b.2.1 1)),
    ((b.1.1 2,b.1.2),(b.2.1 2,b.2.2)))
  invFun b := ((![b.1.1.1,b.1.1.2,b.2.1.1],b.2.1.2),
    (![b.1.2.1,b.1.2.2,b.2.2.1],b.2.2.2))
  left_inv b := by
    rcases b with ⟨⟨u,p⟩,v,q⟩
    change ((![u 0,u 1,u 2],p),(![v 0,v 1,v 2],q))=((u,p),(v,q))
    apply Prod.ext
    · apply Prod.ext
      · funext i; fin_cases i <;> rfl
      · rfl
    · apply Prod.ext
      · funext i; fin_cases i <;> rfl
      · rfl
  right_inv b := by rcases b with ⟨⟨⟨i,j⟩,r,s⟩,⟨k,p⟩,m,q⟩; rfl

def pairColumns (lam : Fin 3 → Fin 3 → ℂ) : CMatrix PairCopy (Fin 3) :=
  fun a h => if a.1=a.2 ∧ a.1.1+a.1.2=h then lam 0 a.1.1*lam 1 a.1.2 else 0

def parityColumns (lam : Fin 3 → Fin 3 → ℂ) : CMatrix PairCopy (Fin 3) :=
  fun b h => if b.1=b.2 ∧ b.1.2=h+b.1.1 then lam 2 b.1.1 else 0

theorem pair_factor_coefficient (lam : Fin 3 → Fin 3 → ℂ) (a b : PairCopy) :
    (pairColumns lam*(parityColumns lam)ᵀ) a b=
      if a.1=a.2 ∧ b.1=b.2 ∧ b.1.2=a.1.1+a.1.2+b.1.1 then
        lam 0 a.1.1*lam 1 a.1.2*lam 2 b.1.1 else 0 := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (a.1.1+a.1.2)]
  · by_cases ha : a.1=a.2 <;> by_cases hb : b.1=b.2 <;>
      simp [pairColumns,parityColumns,Matrix.transpose_apply,ha,hb,mul_assoc]
  · intro h _ hh
    simp [pairColumns,Matrix.transpose_apply,Ne.symm hh]
  · simp

theorem regionPair_coefficient (lam : Fin 3 → Fin 3 → ℂ) (a b : PairCopy) :
    regionalKet regionPair lam a b=
      if a.1=a.2 ∧ b.1=b.2 ∧ b.1.2=a.1.1+a.1.2+b.1.1 then
        lam 0 a.1.1*lam 1 a.1.2*lam 2 b.1.1 else 0 := by
  rcases a with ⟨⟨i,j⟩,r,s⟩
  rcases b with ⟨⟨k,p⟩,m,q⟩
  have hu : ![i,j,k]=![r,s,m] ↔ i=r ∧ j=s ∧ k=m := by
    constructor
    · intro h; exact ⟨congrFun h 0,congrFun h 1,congrFun h 2⟩
    · rintro ⟨rfl,rfl,rfl⟩; rfl
  change ket (diagonalBonds lam) (![i,j,k],p) (![r,s,m],q)=_
  rw [diagonal_ket_apply]
  simp only [hu,Prod.mk.injEq]
  by_cases hir : i=r <;> by_cases hjs : j=s <;> by_cases hkm : k=m <;>
    simp [hir,hjs,hkm,parity,diagonalAmplitude,Fin.prod_univ_succ,mul_assoc]
  split_ifs <;> simp_all [eq_comm] <;> aesop

theorem regionPair_factorization (lam : Fin 3 → Fin 3 → ℂ) :
    regionalKet regionPair lam=pairColumns lam*(parityColumns lam)ᵀ := by
  ext a b
  rw [regionPair_coefficient,pair_factor_coefficient]

theorem parityColumns_isometry (lam : Fin 3 → Fin 3 → ℂ)
    (hn : ∑ i,star (lam 2 i)*lam 2 i=1) : IsEncoding (parityColumns lam) := by
  ext h g
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type]
  by_cases hhg : h=g
  · subst g
    simpa [parityColumns,ite_and,Matrix.one_apply,Prod.mk.injEq,eq_comm] using hn
  · simp [parityColumns,ite_and,Matrix.one_apply,Prod.mk.injEq,hhg,Ne.symm hhg]

def pairGramWeight (lam : Fin 3 → Fin 3 → ℂ) (h : Fin 3) : ℂ :=
  ∑ i, (star (lam 0 i)*lam 0 i)*(star (lam 1 (h-i))*lam 1 (h-i))

theorem pairColumns_gram (lam : Fin 3 → Fin 3 → ℂ) :
    (pairColumns lam)ᴴ*pairColumns lam=Matrix.diagonal (pairGramWeight lam) := by
  ext h g
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type]
  by_cases hhg : h=g
  · subst g
    simp [pairColumns,pairGramWeight,ite_and,Prod.mk.injEq,Matrix.diagonal_apply,
      ← eq_sub_iff_add_eq',star_mul,mul_assoc,mul_comm,mul_left_comm]
  · simp only [pairColumns,Prod.mk.injEq,ite_and]
    simp only [apply_ite,star_zero,ite_mul,mul_ite,zero_mul,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,if_true,Matrix.diagonal_apply_ne _ hhg]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    split_ifs <;> simp_all

theorem regionPair_reduction (lam : Fin 3 → Fin 3 → ℂ)
    (hn : ∑ i,star (lam 2 i)*lam 2 i=1) :
    regionalReduction regionPair lam=pairColumns lam*(pairColumns lam)ᴴ := by
  rw [regional_reduction_return,regionPair_factorization,
    row_synthesis_gram _ _ (parityColumns_isometry lam hn)]

theorem regionPair_charpoly (lam : Fin 3 → Fin 3 → ℂ)
    (hn : ∑ i,star (lam 2 i)*lam 2 i=1) :
    (regionalReduction regionPair lam).charpoly=Polynomial.X^78*
      ∏ h, (Polynomial.X-Polynomial.C (pairGramWeight lam h)) := by
  rw [regionPair_reduction lam hn,Matrix.charpoly_mul_comm_of_le _ _ (by decide),
    pairColumns_gram,Matrix.charpoly_diagonal]
  rfl

end SixBirdsQGGR.Q5
