import SixBirdsQGGR.Foundation.MatrixIntegral
import SixBirdsQGGR.Process.CombAbstractControls

/-! The original ordered process constraints are measurable closed linear
conditions and are preserved by all integrable Bochner averages. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.Elementwise
open scoped SixBirdsQGGR.MatrixIntegral
open MeasureTheory
namespace SixBirdsQGGR.Process.Comb.Selector

def replacementLinear (R : CMatrix Lab Lab → CMatrix Lab Lab)
    (h : ∀ (a b : ℂ) (M N : CMatrix Lab Lab),R (a • M+b • N)=a • R M+b • R N) :
    CMatrix Lab Lab →ₗ[ℂ] CMatrix Lab Lab where
  toFun := R
  map_add' M N := by simpa using h 1 1 M N
  map_smul' c M := by simpa using h c 0 M 0

def aoLinear := replacementLinear replaceAO replaceAO_linear
def boLinear := replacementLinear replaceBO replaceBO_linear
def aLinear := replacementLinear replaceA replaceA_linear
def bLinear := replacementLinear replaceB replaceB_linear

def discardLinear : CMatrix Wire Wire →ₗ[ℂ] CMatrix Lab Lab where
  toFun := discardFinal
  map_add' := discard_add
  map_smul' c W := by
    ext i j
    simp [discardFinal,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    ring

def abFirst := boLinear.comp discardLinear
def abBase := bLinear.comp discardLinear
def abSecond := aoLinear.comp abBase
def baFirst := aoLinear.comp discardLinear
def baBase := aLinear.comp discardLinear
def baSecond := boLinear.comp baBase

theorem ab_equations (W : CMatrix Wire Wire) :
    OrderedAB W ↔ abFirst W=discardLinear W ∧ abSecond W=abBase W := orderedAB_iff W

theorem ba_equations (W : CMatrix Wire Wire) :
    OrderedBA W ↔ baFirst W=discardLinear W ∧ baSecond W=baBase W := orderedBA_iff W

theorem closed_ab : IsClosed {W : CMatrix Wire Wire | OrderedAB W} := by
  simp only [ab_equations]
  exact (isClosed_eq abFirst.toContinuousLinearMap.continuous
    discardLinear.toContinuousLinearMap.continuous).inter
    (isClosed_eq abSecond.toContinuousLinearMap.continuous abBase.toContinuousLinearMap.continuous)

theorem closed_ba : IsClosed {W : CMatrix Wire Wire | OrderedBA W} := by
  simp only [ba_equations]
  exact (isClosed_eq baFirst.toContinuousLinearMap.continuous
    discardLinear.toContinuousLinearMap.continuous).inter
    (isClosed_eq baSecond.toContinuousLinearMap.continuous baBase.toContinuousLinearMap.continuous)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {W : X → CMatrix Wire Wire}

theorem measurable_ab (hm : Measurable W) : MeasurableSet {x | OrderedAB (W x)} :=
  closed_ab.measurableSet.preimage hm

theorem measurable_ba (hm : Measurable W) : MeasurableSet {x | OrderedBA (W x)} :=
  closed_ba.measurableSet.preimage hm

theorem integral_equation (L R : CMatrix Wire Wire →ₗ[ℂ] CMatrix Lab Lab)
    (hi : Integrable W μ) (he : ∀ᵐ x ∂μ,L (W x)=R (W x)) :
    L (∫ x,W x ∂μ)=R (∫ x,W x ∂μ) := by
  rw [MatrixIntegral.linear_return L hi,MatrixIntegral.linear_return R hi]
  exact integral_congr_ae he

theorem integral_ab (hi : Integrable W μ) (ho : ∀ᵐ x ∂μ,OrderedAB (W x)) :
    OrderedAB (∫ x,W x ∂μ) := by
  apply (ab_equations _).mpr
  constructor
  · exact integral_equation _ _ hi (ho.mono fun x hx => ((ab_equations _).mp hx).1)
  · exact integral_equation _ _ hi (ho.mono fun x hx => ((ab_equations _).mp hx).2)

theorem integral_ba (hi : Integrable W μ) (ho : ∀ᵐ x ∂μ,OrderedBA (W x)) :
    OrderedBA (∫ x,W x ∂μ) := by
  apply (ba_equations _).mpr
  constructor
  · exact integral_equation _ _ hi (ho.mono fun x hx => ((ba_equations _).mp hx).1)
  · exact integral_equation _ _ hi (ho.mono fun x hx => ((ba_equations _).mp hx).2)

end SixBirdsQGGR.Process.Comb.Selector
