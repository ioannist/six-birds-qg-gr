import SixBirdsQGGR.Tensors.FiniteProduct
import SixBirdsQGGR.Entropy.DiagonalCalculus

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.FiniteTensor
variable {E : Type*} [Fintype E] [DecidableEq E]
variable {δ : E → Type*} [∀ e, Fintype (δ e)] [∀ e, DecidableEq (δ e)]

/-- Put one actual operator on its bond and identity on every other bond. -/
def place (e : E) (H : CMatrix (δ e) (δ e)) : CMatrix (∀ e, δ e) (∀ e, δ e) :=
  matrix (Function.update (fun k => (1 : CMatrix (δ k) (δ k))) e H)

theorem place_apply (e : E) (H : CMatrix (δ e) (δ e)) (p q : ∀ e, δ e) :
    place e H p q=H (p e) (q e)*
      ∏ k ∈ Finset.univ \ {e}, (1 : CMatrix (δ k) (δ k)) (p k) (q k) := by
  have h : (fun k => (Function.update (fun k => (1 : CMatrix (δ k) (δ k))) e H) k (p k) (q k))=
      Function.update (fun k => (1 : CMatrix (δ k) (δ k)) (p k) (q k)) e (H (p e) (q e)) := by
    funext k
    by_cases hk : k=e
    · subst k; simp
    · simp [hk]
  change (∏ k, (Function.update (fun k => (1 : CMatrix (δ k) (δ k))) e H) k (p k) (q k))=_
  rw [h,Finset.prod_update_of_mem (Finset.mem_univ e)]

theorem place_neg (e : E) (H : CMatrix (δ e) (δ e)) : place e (-H)=-place e H := by
  ext p q
  simp only [place_apply,Matrix.neg_apply,neg_mul]

theorem place_conjugation (U : ∀ e, CMatrix (δ e) (δ e))
    (hU : ∀ e, U e*(U e)ᴴ=1) (e : E) (D : CMatrix (δ e) (δ e)) :
    place e (U e*D*(U e)ᴴ)=matrix U*place e D*(matrix U)ᴴ := by
  have h : (fun k => U k*(Function.update (fun k => (1 : CMatrix (δ k) (δ k))) e D) k*(U k)ᴴ)=
      Function.update (fun k => (1 : CMatrix (δ k) (δ k))) e (U e*D*(U e)ᴴ) := by
    funext k
    by_cases hk : k=e
    · subst k; simp
    · simp [hk,hU]
  change matrix (Function.update (fun k => (1 : CMatrix (δ k) (δ k))) e (U e*D*(U e)ᴴ))=
    matrix U*matrix (Function.update (fun k => (1 : CMatrix (δ k) (δ k))) e D)*(matrix U)ᴴ
  rw [← matrix_conjTranspose,← matrix_mul,← matrix_mul]
  exact congrArg matrix h.symm

theorem place_diagonal (e : E) (d : δ e → ℂ) :
    place e (Matrix.diagonal d)=Matrix.diagonal (fun p => d (p e)) := by
  let f : ∀ k, δ k → ℂ := fun _ _ => 1
  have h : Function.update (fun k => (1 : CMatrix (δ k) (δ k))) e (Matrix.diagonal d)=
      fun k => Matrix.diagonal ((Function.update f e d) k) := by
    funext k
    by_cases hk : k=e
    · subst k; simp
    · simp [hk,f,Matrix.diagonal_one]
  unfold place
  rw [h,matrix_diagonal]
  congr 1
  funext p
  have hp : (fun k => (Function.update f e d) k (p k))=
      Function.update (fun _ : E => (1 : ℂ)) e (d (p e)) := by
    funext k
    by_cases hk : k=e
    · subst k; simp
    · simp [hk,f]
  rw [hp,Finset.prod_update_of_mem (Finset.mem_univ e)]
  simp

/-- Tensor logarithm on the declared positive support carriers. Ambient
kernels are handled later by the actual rectangular support isometry. -/
theorem supportedLog_matrix (A : ∀ e, CMatrix (δ e) (δ e))
    (hA : ∀ e, (A e).PosDef) :
    supportedLog (matrix A)=∑ e, place e (supportedLog (A e)) := by
  let U : ∀ e, CMatrix (δ e) (δ e) := fun e => (hA e).isHermitian.eigenvectorUnitary
  let d : ∀ e, δ e → ℝ := fun e => (hA e).isHermitian.eigenvalues
  have hU : ∀ e, IsEncoding (U e) := fun e => Unitary.coe_star_mul_self (hA e).isHermitian.eigenvectorUnitary
  have hUU : ∀ e, U e*(U e)ᴴ=1 := fun e => Unitary.coe_mul_star_self (hA e).isHermitian.eigenvectorUnitary
  have he : matrix A=matrix U*Matrix.diagonal (fun p => ((∏ e, d e (p e) : ℝ) : ℂ))*(matrix U)ᴴ := by
    have ha : A=fun e => U e*Matrix.diagonal (fun i => (d e i : ℂ))*(U e)ᴴ := by
      funext e
      simpa [U,d,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose] using (hA e).isHermitian.spectral_theorem
    conv_lhs => rw [ha]
    rw [matrix_mul,matrix_mul,matrix_conjTranspose,matrix_diagonal]
    simp only [Complex.ofReal_prod]
  have hl (e : E) : place e (supportedLog (A e))=
      matrix U*Matrix.diagonal (fun p => (Real.log (d e (p e)) : ℂ))*(matrix U)ᴴ := by
    rw [supportedLog_spectral (A e) (hA e).isHermitian]
    change place e (U e*Matrix.diagonal (fun i => (Real.log (d e i) : ℂ))*(U e)ᴴ)=_
    rw [place_conjugation U hUU,place_diagonal]
  rw [he,supportedLog_isometry (matrix U) (matrix_isometry U hU) _ (by simp [Matrix.IsHermitian]),
    supportedLog,cfc_real_diagonal]
  simp_rw [hl]
  rw [← Matrix.sum_mul,← Matrix.mul_sum]
  apply congrArg (fun D : CMatrix (∀ e, δ e) (∀ e, δ e) => matrix U*D*(matrix U)ᴴ)
  ext p q
  by_cases hp : p=q
  · subst q
    simp only [Matrix.diagonal_apply_eq,Matrix.sum_apply]
    rw [Real.log_prod (fun e _ => (posDef_eigenvalues_positive _ (hA e) (p e)).ne')]
    simp [d]
  · simp [Matrix.sum_apply,Matrix.diagonal_apply,hp]

/-- Ordinary-trace normalized marginal pairing for any placed operator. -/
theorem trace_density_place (ρ : ∀ e, Density (δ e)) (e : E) (H : CMatrix (δ e) (δ e)) :
    Matrix.trace ((density ρ).matrix*place e H)=Matrix.trace ((ρ e).matrix*H) := by
  have hm : (fun k => (ρ k).matrix*(Function.update (fun k => (1 : CMatrix (δ k) (δ k))) e H) k)=
      Function.update (fun k => (ρ k).matrix) e ((ρ e).matrix*H) := by
    funext k
    by_cases hk : k=e
    · subst k; simp
    · simp [hk]
  change Matrix.trace (matrix (fun k => (ρ k).matrix)*matrix _)=_
  rw [← matrix_mul,hm,trace_matrix]
  have ht : (fun k => Matrix.trace (Function.update (fun k => (ρ k).matrix) e ((ρ e).matrix*H) k))=
      Function.update (fun _ : E => (1 : ℂ)) e (Matrix.trace ((ρ e).matrix*H)) := by
    funext k
    by_cases hk : k=e
    · subst k; simp
    · simp [hk,(ρ k).trace_one]
  rw [ht,Finset.prod_update_of_mem (Finset.mem_univ e)]
  simp

theorem density_entropy (ρ : ∀ e, Density (δ e)) (hρ : ∀ e, (ρ e).matrix.PosDef) :
    vonNeumannEntropy (density ρ).matrix=∑ e, vonNeumannEntropy (ρ e).matrix := by
  rw [vonNeumannEntropy_supportedLog _ (density ρ).positive.isHermitian]
  change -(Matrix.trace (matrix (fun e => (ρ e).matrix)*supportedLog (matrix (fun e => (ρ e).matrix)))).re=_
  rw [supportedLog_matrix _ hρ,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [vonNeumannEntropy_supportedLog (ρ e).matrix (ρ e).positive.isHermitian]
  exact congrArg (fun z : ℂ => -z.re) (trace_density_place ρ e _)

end SixBirdsQGGR.FiniteTensor
