import SixBirdsQGGR.Tensors.Q5RationalTangents

/-! Nineteen scalar readout classes: sixteen observed-form distributions and
three coherent convolution distributions. The shared 81-label carrier is only
for finite readout arithmetic and retains every unused zero label. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Q5

def formHalfEquiv : FormCoordinates ≃ HalfBoundary where
  toFun a := (![a 0,a 1,a 2],a 3)
  invFun a := ![a.1 0,a.1 1,a.1 2,a.2]
  left_inv a := by funext j; fin_cases j <;> rfl
  right_inv a := by
    rcases a with ⟨u,h⟩
    apply Prod.ext
    · funext j; fin_cases j <;> rfl
    · rfl

def formFlat : FormCoordinates ≃ Fin 81 := formHalfEquiv.trans halfFlat

theorem formFlat_val (a : FormCoordinates) :
    (formFlat a).val=27*(a 0).val+9*(a 1).val+3*(a 2).val+(a 3).val := by
  rw [formFlat,Equiv.trans_apply,halfFlat_val]
  simp only [formHalfEquiv,Equiv.coe_fn_mk,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]
  omega

def formClass (m : Fin 16) : Fin 19 := ⟨m.val,by omega⟩
def coherentClass (j : Fin 3) : Fin 19 := ⟨16+j.val,by omega⟩

def coherentSourceProjection (j : Fin 3) (u : Bridge) : Fin 3 :=
  u ((pairPermutation j) 0)+u ((pairPermutation j) 1)

def coherentReadoutLabel (h : Fin 3) : FormCoordinates := ![h,0,0,0]

theorem coherentReadoutLabel_injective : Function.Injective coherentReadoutLabel := by
  intro h k he
  exact congrFun he 0

def readoutProjection (c : Fin 19) (u : Bridge) : FormCoordinates :=
  if h : c.val<16 then formProjection (serialForms ⟨c.val,h⟩) u
  else coherentReadoutLabel (coherentSourceProjection ⟨c.val-16,by omega⟩ u)

theorem readoutProjection_form (m : Fin 16) :
    readoutProjection (formClass m)=formProjection (serialForms m) := by
  funext u
  simp only [readoutProjection,formClass,dif_pos m.isLt]

theorem readoutProjection_coherent (j : Fin 3) :
    readoutProjection (coherentClass j)=coherentReadoutLabel ∘ coherentSourceProjection j := by
  funext u
  simp [readoutProjection,coherentClass,Nat.not_lt.mpr (by omega : 16≤16+j.val)]

theorem readoutProjection_coherent_kernel (j : Fin 3) (u v : Bridge) :
    readoutProjection (coherentClass j) u=readoutProjection (coherentClass j) v ↔
      coherentSourceProjection j u=coherentSourceProjection j v := by
  rw [readoutProjection_coherent]
  exact coherentReadoutLabel_injective.eq_iff

def readoutProbability (c : Fin 19) (t : ℝ) : FormCoordinates → ℝ :=
  fiberSum (readoutProjection c) (productProbability t)
def readoutProbabilityDot (c : Fin 19) (t : ℝ) : FormCoordinates → ℝ :=
  fiberSum (readoutProjection c) (productProbabilityDot t)
def readoutEntropy (c : Fin 19) (t : ℝ) : ℝ :=
  ∑ a,Real.negMulLog (readoutProbability c t a)
def readoutEntropySlope (c : Fin 19) (t : ℝ) : ℝ :=
  -∑ a,readoutProbabilityDot c t a*Real.log (readoutProbability c t a)

def readoutMassNumerator (c : Fin 19) (a : Fin 81) : ℕ :=
  ∑ u : Bridge,if readoutProjection c u=formFlat.symm a then sourceWeight u else 0
def readoutTangentNumerator (c : Fin 19) (a : Fin 81) : ℤ :=
  ∑ u : Bridge,if readoutProjection c u=formFlat.symm a then sourceTangentNumerator u else 0

theorem readoutProbability_zero_rational (c : Fin 19) (a : Fin 81) :
    readoutProbability c 0 (formFlat.symm a)=(readoutMassNumerator c a:ℝ)/(sourceDenominator:ℝ) := by
  have hn : (readoutMassNumerator c a:ℝ)=∑ u : Bridge,
      if readoutProjection c u=formFlat.symm a then (sourceWeight u:ℝ) else 0 := by
    simp only [readoutMassNumerator,Nat.cast_sum,apply_ite,Nat.cast_zero]
  rw [hn,Finset.sum_div]
  simp only [readoutProbability,fiberSum,productProbability_zero_rational,ite_div,zero_div]

theorem readoutProbabilityDot_zero_rational (c : Fin 19) (a : Fin 81) :
    readoutProbabilityDot c 0 (formFlat.symm a)=
      (readoutTangentNumerator c a:ℝ)/(sourceTangentDenominator:ℝ) := by
  have hn : (readoutTangentNumerator c a:ℝ)=∑ u : Bridge,
      if readoutProjection c u=formFlat.symm a then (sourceTangentNumerator u:ℝ) else 0 := by
    simp only [readoutTangentNumerator,Int.cast_sum,apply_ite,Int.cast_zero]
  rw [hn,Finset.sum_div]
  simp only [readoutProbabilityDot,fiberSum,productProbabilityDot_zero_rational,ite_div,zero_div]

theorem readoutEntropy_form (m : Fin 16) (t : ℝ) :
    readoutEntropy (formClass m) t=formEntropy (serialForms m) t := by
  simp only [readoutEntropy,readoutProbability,readoutProjection_form,formEntropy,formProbability]

theorem readoutEntropySlope_form (m : Fin 16) (t : ℝ) :
    readoutEntropySlope (formClass m) t=formEntropySlope (serialForms m) t := by
  simp only [readoutEntropySlope,readoutProbability,readoutProbabilityDot,readoutProjection_form,
    formEntropySlope,formProbability,formProbabilityDot]

end SixBirdsQGGR.Q5
