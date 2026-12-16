import SixBirdsQGGR.Tensors.Q5Local
import SixBirdsQGGR.Foundation.States
import SixBirdsQGGR.Foundation.RowSynthesis

/-! Regional coordinate changes of the original eight physical qutrits.
Every region readout is an actual partial trace of the original pure matrix. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Q5

def tripleEquiv : Bridge ≃ Fin 3 × (Fin 3 × Fin 3) where
  toFun u := (u 0,(u 1,u 2))
  invFun p := ![p.1,p.2.1,p.2.2]
  left_inv u := by funext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨i,j,k⟩; rfl

theorem sum_bridge (f : Bridge → ℂ) :
    ∑ u, f u=∑ i,∑ j,∑ k, f ![i,j,k] := by
  simpa [Fintype.sum_prod_type,tripleEquiv] using (Equiv.sum_comp tripleEquiv.symm f).symm

abbrev L0Complement := (Fin 3 × (Fin 3 × Fin 3)) × HalfBoundary
def regionL0 : (HalfBoundary × HalfBoundary) ≃ Fin 3 × L0Complement where
  toFun b := (b.1.1 0,((b.1.1 1,(b.1.1 2,b.1.2)),b.2))
  invFun b := ((![b.1,b.2.1.1,b.2.1.2.1],b.2.1.2.2),b.2.2)
  left_inv b := by
    rcases b with ⟨⟨u,p⟩,v,q⟩
    change ((![u 0,u 1,u 2],p),(v,q))=((u,p),(v,q))
    apply Prod.ext
    · apply Prod.ext
      · funext i; fin_cases i <;> rfl
      · rfl
    · rfl
  right_inv b := by rcases b with ⟨a,⟨j,k,p⟩,v,q⟩; rfl

def regionalKet {A B : Type*} (e : (HalfBoundary × HalfBoundary) ≃ A × B)
    (lam : Fin 3 → Fin 3 → ℂ) : CMatrix A B :=
  fun a b => ket (diagonalBonds lam) (e.symm (a,b)).1 (e.symm (a,b)).2

def regionalReduction {A B : Type*} [Fintype A] [Fintype B]
    (e : (HalfBoundary × HalfBoundary) ≃ A × B) (lam : Fin 3 → Fin 3 → ℂ) : CMatrix A A :=
  partialTraceRight ((IsometricCut.pureMatrix (ket (diagonalBonds lam))).submatrix e.symm e.symm)

theorem regional_pure_return {A B : Type*} (e : (HalfBoundary × HalfBoundary) ≃ A × B)
    (lam : Fin 3 → Fin 3 → ℂ) :
    (IsometricCut.pureMatrix (ket (diagonalBonds lam))).submatrix e.symm e.symm=
      IsometricCut.pureMatrix (regionalKet e lam) := rfl

theorem regional_reduction_return {A B : Type*} [Fintype A] [Fintype B]
    (e : (HalfBoundary × HalfBoundary) ≃ A × B) (lam : Fin 3 → Fin 3 → ℂ) :
    regionalReduction e lam=regionalKet e lam*(regionalKet e lam)ᴴ :=
  IsometricCut.partialTrace_pureMatrix (regionalKet e lam)

def l0Opposite (lam : Fin 3 → Fin 3 → ℂ) : CMatrix L0Complement (Fin 3) :=
  fun b a => if b.2.1 0=a ∧ b.2.1 1=b.1.1 ∧ b.2.1 2=b.1.2.1 ∧
      b.1.2.2=parity b.2.1 ∧ b.2.2=parity b.2.1 then lam 1 b.1.1*lam 2 b.1.2.1 else 0

theorem l0_coefficient (lam : Fin 3 → Fin 3 → ℂ) (a : Fin 3) (b : L0Complement) :
    regionalKet regionL0 lam a b=lam 0 a*l0Opposite lam b a := by
  rcases b with ⟨⟨j,k,p⟩,v,q⟩
  have hv : ![a,j,k]=v ↔ v 0=a ∧ v 1=j ∧ v 2=k := by
    constructor
    · intro h; rw [← h]; simp
    · rintro ⟨h0,h1,h2⟩; funext i; fin_cases i <;> simp [← h0,← h1,← h2]
  change ket (diagonalBonds lam) (![a,j,k],p) (v,q)=_
  rw [diagonal_ket_apply]
  by_cases he : ![a,j,k]=v
  · subst v
    simp [l0Opposite,diagonalAmplitude,Fin.prod_univ_succ,mul_ite,ite_and,mul_assoc]
  · have hn : ¬(v 0=a ∧ v 1=j ∧ v 2=k ∧ p=parity v ∧ q=parity v) := by
      rintro ⟨h0,h1,h2,hp,hq⟩
      exact he (hv.mpr ⟨h0,h1,h2⟩)
    simp only [he,and_false,if_false]
    simp [l0Opposite,hn]

theorem l0_opposite_isometry (lam : Fin 3 → Fin 3 → ℂ)
    (hn : ∀ e, ∑ i, star (lam e i)*lam e i=1) : IsEncoding (l0Opposite lam) := by
  have hnorm : (∑ j,∑ k,star (lam 1 j*lam 2 k)*(lam 1 j*lam 2 k))=1 := by
    calc
      _ = (∑ j,star (lam 1 j)*lam 1 j)*(∑ k,star (lam 2 k)*lam 2 k) := by
        rw [Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        simp only [star_mul]
        ring
      _ = 1 := by rw [hn 1,hn 2,mul_one]
  ext a b
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,sum_bridge]
  by_cases hab : a=b
  · subst b
    simpa [l0Opposite,parity,ite_and,Matrix.one_apply] using hnorm
  · simp [l0Opposite,parity,ite_and,Matrix.one_apply,hab,Ne.symm hab]

theorem l0_factorization (lam : Fin 3 → Fin 3 → ℂ) :
    regionalKet regionL0 lam=Matrix.diagonal (lam 0)*(l0Opposite lam)ᵀ := by
  ext a b
  simpa [Matrix.diagonal_mul,Matrix.transpose_apply] using l0_coefficient lam a b

theorem l0_reduction (lam : Fin 3 → Fin 3 → ℂ) (hn : ∀ e, ∑ i, star (lam e i)*lam e i=1) :
    regionalReduction regionL0 lam=Matrix.diagonal (fun i => lam 0 i*star (lam 0 i)) := by
  rw [regional_reduction_return,l0_factorization,row_synthesis_gram _ _ (l0_opposite_isometry lam hn)]
  simp [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]

abbrev L01Complement := (Fin 3 × Fin 3) × HalfBoundary
def regionL01 : (HalfBoundary × HalfBoundary) ≃ (Fin 3 × Fin 3) × L01Complement where
  toFun b := ((b.1.1 0,b.1.1 1),((b.1.1 2,b.1.2),b.2))
  invFun b := ((![b.1.1,b.1.2,b.2.1.1],b.2.1.2),b.2.2)
  left_inv b := by
    rcases b with ⟨⟨u,p⟩,v,q⟩
    change ((![u 0,u 1,u 2],p),(v,q))=((u,p),(v,q))
    apply Prod.ext
    · apply Prod.ext
      · funext i; fin_cases i <;> rfl
      · rfl
    · rfl
  right_inv b := by rcases b with ⟨⟨a,b⟩,⟨k,p⟩,v,q⟩; rfl

def l01Opposite (lam : Fin 3 → Fin 3 → ℂ) : CMatrix L01Complement (Fin 3 × Fin 3) :=
  fun b a => if b.2.1 0=a.1 ∧ b.2.1 1=a.2 ∧ b.2.1 2=b.1.1 ∧
      b.1.2=parity b.2.1 ∧ b.2.2=parity b.2.1 then lam 2 b.1.1 else 0

theorem l01_coefficient (lam : Fin 3 → Fin 3 → ℂ) (a : Fin 3 × Fin 3) (b : L01Complement) :
    regionalKet regionL01 lam a b=(lam 0 a.1*lam 1 a.2)*l01Opposite lam b a := by
  rcases a with ⟨a0,a1⟩
  rcases b with ⟨⟨k,p⟩,v,q⟩
  have hv : ![a0,a1,k]=v ↔ v 0=a0 ∧ v 1=a1 ∧ v 2=k := by
    constructor
    · intro h; rw [← h]; simp
    · rintro ⟨h0,h1,h2⟩; funext i; fin_cases i <;> simp [← h0,← h1,← h2]
  change ket (diagonalBonds lam) (![a0,a1,k],p) (v,q)=_
  rw [diagonal_ket_apply]
  by_cases he : ![a0,a1,k]=v
  · subst v
    simp [l01Opposite,diagonalAmplitude,Fin.prod_univ_succ,mul_ite,ite_and,mul_assoc]
  · have hn : ¬(v 0=a0 ∧ v 1=a1 ∧ v 2=k ∧ p=parity v ∧ q=parity v) := by
      rintro ⟨h0,h1,h2,hp,hq⟩
      exact he (hv.mpr ⟨h0,h1,h2⟩)
    simp only [he,and_false,if_false]
    simp [l01Opposite,hn]

theorem l01_opposite_isometry (lam : Fin 3 → Fin 3 → ℂ)
    (hn : ∀ e, ∑ i, star (lam e i)*lam e i=1) : IsEncoding (l01Opposite lam) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,sum_bridge]
  by_cases hac : a=c <;> by_cases hbd : b=d
  · subst c; subst d
    simpa [l01Opposite,parity,ite_and,Matrix.one_apply] using hn 2
  · simp [l01Opposite,parity,ite_and,Matrix.one_apply,hbd,Ne.symm hbd]
  · simp [l01Opposite,parity,ite_and,Matrix.one_apply,hac,Ne.symm hac]
  · simp [l01Opposite,parity,ite_and,Matrix.one_apply,hac,Ne.symm hac]

theorem l01_factorization (lam : Fin 3 → Fin 3 → ℂ) :
    regionalKet regionL01 lam=Matrix.diagonal (fun a => lam 0 a.1*lam 1 a.2)*(l01Opposite lam)ᵀ := by
  ext a b
  simpa [Matrix.diagonal_mul,Matrix.transpose_apply] using l01_coefficient lam a b

theorem l01_reduction (lam : Fin 3 → Fin 3 → ℂ) (hn : ∀ e, ∑ i, star (lam e i)*lam e i=1) :
    regionalReduction regionL01 lam=Matrix.diagonal (fun a =>
      (lam 0 a.1*lam 1 a.2)*star (lam 0 a.1*lam 1 a.2)) := by
  rw [regional_reduction_return,l01_factorization,row_synthesis_gram _ _ (l01_opposite_isometry lam hn)]
  simp [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]

abbrev L0R0Complement := (Fin 3 × (Fin 3 × Fin 3)) × (Fin 3 × (Fin 3 × Fin 3))
def regionL0R0 : (HalfBoundary × HalfBoundary) ≃ (Fin 3 × Fin 3) × L0R0Complement where
  toFun b := ((b.1.1 0,b.2.1 0),((b.1.1 1,(b.1.1 2,b.1.2)),(b.2.1 1,(b.2.1 2,b.2.2))))
  invFun b := ((![b.1.1,b.2.1.1,b.2.1.2.1],b.2.1.2.2),(![b.1.2,b.2.2.1,b.2.2.2.1],b.2.2.2.2))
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
  right_inv b := by rcases b with ⟨⟨a,b⟩,⟨j,k,p⟩,r,s,q⟩; rfl

def l0r0Opposite (lam : Fin 3 → Fin 3 → ℂ) : CMatrix L0R0Complement (Fin 3) :=
  fun b a => if b.1.1=b.2.1 ∧ b.1.2.1=b.2.2.1 ∧
    b.1.2.2=parity ![a,b.1.1,b.1.2.1] ∧ b.2.2.2=b.1.2.2 then
      lam 1 b.1.1*lam 2 b.1.2.1 else 0

theorem l0r0_coefficient (lam : Fin 3 → Fin 3 → ℂ) (a b : Fin 3) (c : L0R0Complement) :
    regionalKet regionL0R0 lam (a,b) c=if a=b then lam 0 a*l0r0Opposite lam c a else 0 := by
  rcases c with ⟨⟨j,k,p⟩,r,s,q⟩
  have hu : ![a,j,k]=![b,r,s] ↔ a=b ∧ j=r ∧ k=s := by
    constructor
    · intro h
      exact ⟨congrFun h 0,congrFun h 1,congrFun h 2⟩
    · rintro ⟨rfl,rfl,rfl⟩; rfl
  change ket (diagonalBonds lam) (![a,j,k],p) (![b,r,s],q)=_
  rw [diagonal_ket_apply]
  by_cases hab : a=b <;> by_cases hjr : j=r <;> by_cases hks : k=s <;>
    simp [hu,hab,hjr,hks,l0r0Opposite,diagonalAmplitude,Fin.prod_univ_succ,
      parity,ite_and,mul_ite,mul_assoc,eq_comm]
  split_ifs <;> simp_all [eq_comm]

theorem l0r0_opposite_isometry (lam : Fin 3 → Fin 3 → ℂ)
    (hn : ∀ e, ∑ i, star (lam e i)*lam e i=1) : IsEncoding (l0r0Opposite lam) := by
  have hnorm : (∑ j,∑ k,star (lam 1 j*lam 2 k)*(lam 1 j*lam 2 k))=1 := by
    calc
      _ = (∑ j,star (lam 1 j)*lam 1 j)*(∑ k,star (lam 2 k)*lam 2 k) := by
        rw [Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        simp only [star_mul]
        ring
      _ = 1 := by rw [hn 1,hn 2,mul_one]
  ext a b
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type]
  by_cases hab : a=b
  · subst b
    simpa [l0r0Opposite,parity,ite_and,Matrix.one_apply] using hnorm
  · simp [l0r0Opposite,parity,ite_and,Matrix.one_apply,hab,Ne.symm hab]

def copyWedge : CMatrix (Fin 3 × Fin 3) (Fin 3) := basisEncoding (fun i => (i,i))
theorem copyWedge_isometry : IsEncoding copyWedge :=
  basisEncoding_isometry _ (fun a b h => congrArg Prod.fst h)

theorem copyWedge_left_mul {J : Type*} [Fintype J] (M : CMatrix (Fin 3) J)
    (a b : Fin 3) (j : J) : (copyWedge*M) (a,b) j=if a=b then M a j else 0 := by
  simp [copyWedge,basisEncoding,Matrix.mul_apply,Prod.mk.injEq,ite_and,ite_mul,eq_comm]

theorem l0r0_factorization (lam : Fin 3 → Fin 3 → ℂ) :
    regionalKet regionL0R0 lam=(copyWedge*Matrix.diagonal (lam 0))*(l0r0Opposite lam)ᵀ := by
  ext ⟨a,b⟩ c
  rw [Matrix.mul_assoc,copyWedge_left_mul]
  simpa [Matrix.diagonal_mul,Matrix.transpose_apply] using l0r0_coefficient lam a b c

theorem l0r0_reduction (lam : Fin 3 → Fin 3 → ℂ) (hn : ∀ e, ∑ i, star (lam e i)*lam e i=1) :
    regionalReduction regionL0R0 lam=
      copyWedge*Matrix.diagonal (fun i => lam 0 i*star (lam 0 i))*copyWedgeᴴ := by
  rw [regional_reduction_return,l0r0_factorization,row_synthesis_gram _ _ (l0r0_opposite_isometry lam hn)]
  calc
    _ = copyWedge*(Matrix.diagonal (lam 0)*(Matrix.diagonal (lam 0))ᴴ)*copyWedgeᴴ := by
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by simp [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]

end SixBirdsQGGR.Q5
