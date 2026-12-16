import SixBirdsQGGR.Routes.JensenWeights

noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker
namespace SixBirdsQGGR.Routes.Jensen
variable {I A K : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
 [Fintype K] [DecidableEq K]

theorem re_finite_sum {B : Type*} [Fintype B] (f : B → ℂ) :
 (∑ b, f b).re=∑ b, (f b).re := map_sum Complex.reAddGroupHom f Finset.univ

/-- The primitive controlled quantum operation is actual matrix data. -/
def controlledProbe (V : I → CMatrix K K) : CMatrix (I×K) (I×K) :=
 fun p q=>if p.1=q.1 then V p.1 p.2 q.2 else 0

theorem controlled_pullback (V : I → CMatrix K K) (O : CMatrix K K)
 (i j : I) (x y : K) :
 ((controlledProbe V)ᴴ*((1:CMatrix I I)⊗ₖ O)*controlledProbe V) (i,x) (j,y) =
 if i=j then ((V i)ᴴ*O*V i) x y else 0 := by
 by_cases h : i=j
 · subst j
   simp [controlledProbe,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply,Matrix.one_apply,ite_mul,mul_ite,apply_ite,eq_comm,
    Finset.sum_mul]
 · simp [controlledProbe,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply,Matrix.one_apply,ite_mul,mul_ite,apply_ite,h,Ne.symm h]

theorem controlled_isometry (V : I → CMatrix K K) (hV : ∀ i, IsEncoding (V i)) :
 IsEncoding (controlledProbe V) := by
 change (controlledProbe V)ᴴ*controlledProbe V=1
 have hp := controlled_pullback V (1:CMatrix K K)
 rw [Matrix.one_kronecker_one] at hp
 simp only [Matrix.mul_one] at hp
 ext ⟨i,x⟩ ⟨j,y⟩
 rw [hp]
 have hi := hV i
 change (V i)ᴴ*V i=1 at hi
 rw [hi]
 simp [Matrix.one_apply,ite_and]

/-- Actual output density of source+probe under the controlled primitive. -/
def probeOutput (ρ : Density I) (τ : Density K) (V : I → CMatrix K K)
 (hV : ∀ i, IsEncoding (V i)) : Density (I×K) :=
 (ρ.tensor τ).encode (controlledProbe V) (controlled_isometry V hV)

/-- This is the declared probe readout in Heisenberg form. -/
def response (τ : Density K) (U : ℝ → CMatrix K K) (O : CMatrix K K) (z : ℝ) : ℝ :=
 (Matrix.trace ((U z)ᴴ*O*U z*τ.matrix)).re

theorem response_actual (τ : Density K) (U : ℝ → CMatrix K K) (O : CMatrix K K) (z : ℝ) :
 response τ U O z = (Matrix.trace (O*(U z*τ.matrix*(U z)ᴴ))).re := by
 rw [trace_encoded_pairing]
 rfl

def actualReadout (ρ : Density I) (τ : Density K) (V : I → CMatrix K K)
 (O : CMatrix K K) : ℝ :=
 (Matrix.trace (((1:CMatrix I I)⊗ₖ O)*
  (controlledProbe V*(ρ.matrix⊗ₖ τ.matrix)*(controlledProbe V)ᴴ))).re

theorem controlled_trace (ρ : CMatrix I I) (τ : CMatrix K K)
 (V : I → CMatrix K K) (O : CMatrix K K) :
 Matrix.trace (((1:CMatrix I I)⊗ₖ O)*(controlledProbe V*(ρ⊗ₖ τ)*(controlledProbe V)ᴴ)) =
 ∑ i, ρ i i*Matrix.trace ((V i)ᴴ*O*V i*τ) := by
 rw [trace_encoded_pairing]
 change (∑ p:I×K,∑ q:I×K,
  ((controlledProbe V)ᴴ*((1:CMatrix I I)⊗ₖ O)*controlledProbe V) p q * (ρ⊗ₖ τ) q p)=_
 simp only [Fintype.sum_prod_type,controlled_pullback]
 simp only [Matrix.kroneckerMap_apply,ite_mul,zero_mul,Finset.sum_ite_eq,
   Finset.mem_univ,if_true]
 apply Finset.sum_congr rfl
 intro i _
 have he (x : K) :
  (∑ j:I,∑ y:K,if i=j then ((V i)ᴴ*O*V i) x y*(ρ j i*τ y x) else 0) =
  ∑ y:K,((V i)ᴴ*O*V i) x y*(ρ i i*τ y x) := by
   rw [Finset.sum_eq_single i]
   · simp
   · intro j _ hji
     simp [Ne.symm hji]
   · simp
 simp_rw [he]
 simp only [Finset.mul_sum,Matrix.mul_apply,Matrix.trace,Matrix.diag_apply]
 apply Finset.sum_congr rfl
 intro x _
 apply Finset.sum_congr rfl
 intro y _
 ring

theorem actual_sector_mixture (labels : I → A) (ρ : Density I) (τ : Density K)
 (s : A → ℝ) (U : ℝ → CMatrix K K) (O : CMatrix K K) :
 actualReadout ρ τ (fun i=>U (s (labels i))) O =
 ∑ a, (sectorLaw labels ρ).mass a*response τ U O (s a) := by
 unfold actualReadout
 rw [controlled_trace]
 have hi (i : I) : (ρ.matrix i i).im=0 :=
  (Complex.nonneg_iff.mp (ρ.positive.diag_nonneg (i:=i))).2.symm
 simp only [re_finite_sum,Complex.mul_re,hi,zero_mul,sub_zero]
 unfold sectorLaw sectorMass response
 simp only [Finset.sum_mul,ite_mul,zero_mul]
 rw [Finset.sum_comm]
 simp

/-- The only response premise is calibration at tested values and their mean.
The mixture law itself was derived from the actual quantum primitive. -/
theorem quantum_quadratic_defect (labels : I → A) (ρ : Density I) (τ : Density K)
 (s : A → ℝ) (U : ℝ → CMatrix K K) (O : CMatrix K K) (c₀ c₁ κ : ℝ)
 (hsector : ∀ a, response τ U O (s a)=quadratic c₀ c₁ κ (s a))
 (hmean : response τ U O (mean (sectorLaw labels ρ) s)=
  quadratic c₀ c₁ κ (mean (sectorLaw labels ρ) s)) :
 actualReadout ρ τ (fun i=>U (s (labels i))) O -
  response τ U O (mean (sectorLaw labels ρ) s) =
 (κ/2)*variance (sectorLaw labels ρ) s := by
 rw [actual_sector_mixture,hmean]
 simp_rw [hsector]
 exact quadratic_defect _ _ _ _ _

theorem variance_dephasing (labels : I → A) (ρ : Density I) (s : A → ℝ) :
 variance (sectorLaw labels (ρ.pinch labels)) s=variance (sectorLaw labels ρ) s := by
 rw [sectorLaw_dephasing]

theorem defect_dephasing (labels : I → A) (ρ : Density I) (s : A → ℝ) (f : ℝ → ℝ) :
 defect (sectorLaw labels (ρ.pinch labels)) s f=defect (sectorLaw labels ρ) s f := by
 rw [sectorLaw_dephasing]

theorem actual_readout_dephasing (labels : I → A) (ρ : Density I) (τ : Density K)
 (s : A → ℝ) (U : ℝ → CMatrix K K) (O : CMatrix K K) :
 actualReadout (ρ.pinch labels) τ (fun i=>U (s (labels i))) O =
 actualReadout ρ τ (fun i=>U (s (labels i))) O := by
 rw [actual_sector_mixture,actual_sector_mixture,sectorLaw_dephasing]

end SixBirdsQGGR.Routes.Jensen
