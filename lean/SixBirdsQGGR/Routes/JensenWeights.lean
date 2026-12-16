import SixBirdsQGGR.Routes.JensenFinite
import SixBirdsQGGR.OperatorAlgebra.SectorSections
import SixBirdsQGGR.Foundation.States

noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker
namespace SixBirdsQGGR.Routes.Jensen
variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

theorem law_ext (p q : Law A) (h : p.mass=q.mass) : p=q := by
 cases p
 cases q
 cases h
 rfl

/-- Original center projection for a declared sector label, including empty sectors. -/
def sectorProjector (labels : I → A) (a : A) : CMatrix I I :=
 Matrix.diagonal (fun i=>if labels i=a then 1 else 0)

theorem sectorProjector_resolution (labels : I → A) : ∑ a, sectorProjector labels a=1 := by
 ext i j
 by_cases hij : i=j
 · subst j
   simp [sectorProjector,Matrix.sum_apply,Matrix.one_apply]
 · simp [sectorProjector,Matrix.sum_apply,Matrix.one_apply,hij]

theorem sectorProjector_orthogonal (labels : I → A) (a b : A) :
 sectorProjector labels a*sectorProjector labels b = if a=b then sectorProjector labels a else 0 := by
 rw [sectorProjector,sectorProjector,Matrix.diagonal_mul_diagonal]
 ext i j
 by_cases hij : i=j
 · subst j
   by_cases ha : labels i=a <;> by_cases hb : labels i=b <;>
    by_cases hab : a=b <;> simp_all [sectorProjector,Matrix.diagonal_apply]
 · split_ifs <;> simp [sectorProjector,Matrix.diagonal_apply,hij]

theorem sectorProjector_hermitian (labels : I → A) (a : A) : (sectorProjector labels a).IsHermitian :=
 Sbtq.recordProjector_selfAdjoint labels a

theorem sectorProjector_central (labels : I → A) (a : A) :
 (⟨sectorProjector labels a,BlockCenter.scalarMatrix_mem labels (fun b=>if b.val=a then 1 else 0)⟩ :
  BlockCenter.blockAlgebra labels) ∈ BlockCenter.Center labels :=
 BlockCenter.scalarMatrix_central labels (fun b=>if b.val=a then 1 else 0)

def sectorMass (labels : I → A) (ρ : Density I) (a : A) : ℝ :=
 ∑ i, if labels i=a then (ρ.matrix i i).re else 0

theorem sectorMass_trace (labels : I → A) (ρ : Density I) (a : A) :
 sectorMass labels ρ a = (Matrix.trace (sectorProjector labels a*ρ.matrix)).re := by
 simp [sectorMass,sectorProjector,Matrix.trace,Matrix.diagonal_mul,ite_mul,apply_ite Complex.re]

theorem sector_probability_trace (labels : I → A) (ρ : Density I) (a : A) :
 (sectorMass labels ρ a : ℂ)=Matrix.trace (sectorProjector labels a*ρ.matrix) := by
 apply Complex.ext
 · exact sectorMass_trace labels ρ a
 · have hi (i : I) : (ρ.matrix i i).im=0 :=
    (Complex.nonneg_iff.mp (ρ.positive.diag_nonneg (i:=i))).2.symm
   simp [sectorProjector,Matrix.trace,Matrix.diagonal_mul,apply_ite Complex.im,hi]

theorem sectorMass_nonneg (labels : I → A) (ρ : Density I) (a : A) :
 0≤sectorMass labels ρ a := by
 apply Finset.sum_nonneg
 intro i _
 split_ifs
 · exact (Complex.nonneg_iff.mp (ρ.positive.diag_nonneg (i:=i))).1
 · exact le_rfl

theorem sectorMass_total (labels : I → A) (ρ : Density I) : ∑ a, sectorMass labels ρ a=1 := by
 simp only [sectorMass]
 rw [Finset.sum_comm]
 have ht := congrArg Complex.re ρ.trace_one
 simpa [Matrix.trace] using ht

def sectorLaw (labels : I → A) (ρ : Density I) : Law A :=
 ⟨sectorMass labels ρ,sectorMass_nonneg labels ρ,sectorMass_total labels ρ⟩

/-- The source is an actual member of the represented algebraic center. -/
def sourceObservable (labels : I → A) (s : A → ℝ) : CMatrix I I :=
 Matrix.diagonal (fun i=>(s (labels i):ℂ))

theorem source_central (labels : I → A) (s : A → ℝ) :
 (⟨sourceObservable labels s,BlockCenter.scalarMatrix_mem labels (fun a=>(s a.val:ℂ))⟩ :
  BlockCenter.blockAlgebra labels) ∈ BlockCenter.Center labels :=
 BlockCenter.scalarMatrix_central labels (fun a=>(s a.val:ℂ))

theorem source_hermitian (labels : I → A) (s : A → ℝ) : (sourceObservable labels s).IsHermitian := by
 change (sourceObservable labels s)ᴴ=sourceObservable labels s
 ext i j
 by_cases h : i=j
 · subst j
   simp [sourceObservable,Matrix.conjTranspose_apply]
 · simp [sourceObservable,Matrix.conjTranspose_apply,Matrix.diagonal_apply,h,Ne.symm h]

theorem source_observable_resolution (labels : I → A) (s : A → ℝ) :
 sourceObservable labels s=∑ a, (s a:ℂ) • sectorProjector labels a := by
 ext i j
 by_cases hij : i=j
 · subst j
   simp [sourceObservable,sectorProjector,Matrix.sum_apply,Matrix.smul_apply,mul_ite]
 · simp [sourceObservable,sectorProjector,Matrix.sum_apply,Matrix.smul_apply,hij]

theorem source_mean (labels : I → A) (ρ : Density I) (s : A → ℝ) :
 mean (sectorLaw labels ρ) s = (Matrix.trace (ρ.matrix*sourceObservable labels s)).re := by
 unfold mean sectorLaw sectorMass
 simp only [Finset.sum_mul,ite_mul,zero_mul]
 rw [Finset.sum_comm]
 simp [sourceObservable,Matrix.trace,Matrix.mul_diagonal,Complex.mul_re]

theorem source_mean_complex (labels : I → A) (ρ : Density I) (s : A → ℝ) :
 (mean (sectorLaw labels ρ) s : ℂ)=Matrix.trace (ρ.matrix*sourceObservable labels s) := by
 apply Complex.ext
 · exact source_mean labels ρ s
 · have hi (i : I) : (ρ.matrix i i).im=0 :=
    (Complex.nonneg_iff.mp (ρ.positive.diag_nonneg (i:=i))).2.symm
   simp [sourceObservable,Matrix.trace,Matrix.mul_diagonal,hi,Complex.mul_im]

theorem sectorMass_dephasing (labels : I → A) (ρ : Density I) :
 sectorMass labels (ρ.pinch labels)=sectorMass labels ρ := by
 funext a
 simp [sectorMass,Density.pinch,pinching,Sbtq.recordPinch]

theorem sectorLaw_dephasing (labels : I → A) (ρ : Density I) :
 sectorLaw labels (ρ.pinch labels)=sectorLaw labels ρ := by
 apply law_ext
 exact sectorMass_dephasing labels ρ

/-- The same probabilities as the owned dependent-block center weights. -/
theorem dependent_weight_return {B : Type*} [Fintype B] [DecidableEq B]
 (H : B → Type*) [∀ a,Fintype (H a)] [∀ a,DecidableEq (H a)]
 (ρ : Density (SectorExpectations.Space H)) (a : B) :
 sectorMass Sigma.fst ρ a = (SectorExpectations.weights H ρ.matrix a).re := by
 simp only [sectorMass,Fintype.sum_sigma]
 rw [Finset.sum_eq_single a]
 · simp [SectorExpectations.weights,SectorExpectations.observe,Matrix.trace]
 · intro b _ hba
   simp [hba]
 · simp

/-- Every finite probability law is actually realizable by a density with these
center weights; the abstract-law quantum adapter is not an empty interface. -/
def lawDensity (p : Law A) : Density A where
 matrix := Matrix.diagonal (fun a=>(p.mass a:ℂ))
 positive := by
  apply Matrix.posSemidef_diagonal_iff.mpr
  intro a
  exact Complex.nonneg_iff.mpr ⟨p.nonneg a,by simp⟩
 trace_one := by simpa only [Matrix.trace_diagonal,← Complex.ofReal_sum] using congrArg Complex.ofReal p.total

theorem lawDensity_return (p : Law A) : sectorLaw id (lawDensity p)=p := by
 apply law_ext
 funext a
 simp [sectorLaw,sectorMass,lawDensity]

end SixBirdsQGGR.Routes.Jensen
