import Lean.Util.CollectAxioms
import SixBirdsQGGR.Continuum.CommonHilbert
import SixBirdsQGGR.Continuum.KerrNativeCellQuantum
import SixBirdsQGGR.Mediation.NativeFullPreparationRecord
import Mathlib.Analysis.InnerProductSpace.Positive

/-! P6050 SOURCE ONLY / UNCOMPILED / UNACCEPTED.
Actual occupation Hilbert carrier lp(_,2), bounded full-space T⊕I,
and exact finite-code density/effect/Born return. The accepted generic
FiniteOperator laws are reused with a newly constructed occupation isometry.
The complete mediator includes the quantum field, even when its gravitational
observation is classical. No Aziz--Howl dynamics, source limit, full-M
classicality or universal trace-class representation is asserted.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function
open scoped Classical BigOperators Matrix Kronecker ComplexOrder InnerProductSpace
namespace SixBirdsQGGR.Mediation.QFTHilbertReturn
open ProcessEmbedding FixedMediatorWords
open SixBirdsQGGR.Continuum
open C2KerrNativeCellQuantum

/-! The only new ambient extension law: the accepted positive finite-rank
lift plus identity on its actual orthogonal complement. -/
section Extension
variable {I F : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def complement (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) : F →L[ℂ] F := 1-FiniteOperator.code J
def extend (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) (T : CMatrix I I) : F →L[ℂ] F :=
  FiniteOperator.lift J T + complement J

theorem complement_adjoint (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) :
    (complement J).adjoint = complement J := by
  simp (config := {congrConsts := false}) only [complement, map_sub, ContinuousLinearMap.one_def,
    ContinuousLinearMap.adjoint_id, FiniteOperator.code_adjoint]

theorem complement_square (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) :
    (complement J).comp (complement J) = complement J := by
  simp (config := {congrConsts := false}) only [complement, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id,
    FiniteOperator.code_square]
  abel

theorem complement_lift (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) (T : CMatrix I I) :
    (complement J).comp (FiniteOperator.lift J T) = 0 := by
  simp (config := {congrConsts := false}) only [complement, ContinuousLinearMap.sub_comp, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_comp, FiniteOperator.code_lift, sub_self]

theorem lift_complement (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) (T : CMatrix I I) :
    (FiniteOperator.lift J T).comp (complement J) = 0 := by
  simp (config := {congrConsts := false}) only [complement, ContinuousLinearMap.comp_sub, ContinuousLinearMap.one_def,
    ContinuousLinearMap.comp_id, FiniteOperator.lift_code, sub_self]

theorem extend_one (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) : extend J (1 : CMatrix I I) = 1 := by
  change FiniteOperator.code J + (1-FiniteOperator.code J) = 1
  abel

theorem extend_mul (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) (T S : CMatrix I I) :
    (extend J T).comp (extend J S) = extend J (T*S) := by
  simp (config := {congrConsts := false}) only [extend, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    FiniteOperator.lift_mul, complement_lift, lift_complement, complement_square,
    zero_add, add_zero]

theorem extend_adjoint (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) (T : CMatrix I I) :
    (extend J T).adjoint = extend J Tᴴ := by
  simp (config := {congrConsts := false}) only [extend, map_add, FiniteOperator.lift_adjoint, complement_adjoint]

/-- BOTH inverse equations on the entire Hilbert space, not just the code. -/
theorem extend_unitary (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) (T : CMatrix I I)
    (hT : IsEncoding T) :
    (extend J T).adjoint.comp (extend J T) = 1 ∧
      (extend J T).comp (extend J T).adjoint = 1 := by
  constructor
  · rw [extend_adjoint,extend_mul,show Tᴴ*T=1 from hT,extend_one]
  · rw [extend_adjoint,extend_mul,show T*Tᴴ=1 from mul_eq_one_comm.mp hT,extend_one]

theorem extend_norm (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) (T : CMatrix I I)
    (hT : IsEncoding T) (x : F) : ‖extend J T x‖ = ‖x‖ :=
  ((extend J T).norm_map_iff_adjoint_comp_self.mpr (extend_unitary J T hT).1) x

def unitaryEquiv (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) (T : CMatrix I I)
    (hT : IsEncoding T) : F ≃ₗᵢ[ℂ] F :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (extend J T).toLinearMap, norm_map' := extend_norm J T hT }
    (fun y => ⟨(extend J T).adjoint y, congrArg (fun A : F →L[ℂ] F => A y)
      (extend_unitary J T hT).2⟩)

theorem extend_intertwines (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F)
    (T : CMatrix I I) (v : EuclideanSpace ℂ I) :
    extend J T (J v) = J (FiniteOperator.matrixOperator T v) := by
  simp (config := {congrConsts := false}) only [extend, ContinuousLinearMap.add_apply, complement,
    FiniteOperator.complement_zero_on_code, FiniteOperator.lift_intertwines, add_zero]

theorem complement_positive (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) :
    (complement J).IsPositive := by
  have hp := ContinuousLinearMap.isPositive_adjoint_comp_self (complement J)
  rwa [complement_adjoint, complement_square] at hp

/-- Every finite legal effect is a legal BOUNDED full-Hilbert effect.
Its physical failure outcome retains the ENTIRE code complement. -/
theorem effect_legal (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) (E : CMatrix I I)
    (hE : E.PosSemidef) (hEc : (1-E).PosSemidef) :
    (FiniteOperator.lift J E).IsPositive ∧ (1-FiniteOperator.lift J E).IsPositive := by
  refine ⟨FiniteOperator.lift_positive J E hE,?_⟩
  have h := (FiniteOperator.lift_positive J (1-E) hEc).add (complement_positive J)
  have he : FiniteOperator.lift J (1-E) + complement J = 1-FiniteOperator.lift J E := by
    rw [FiniteOperator.lift_sub]
    change (FiniteOperator.code J-FiniteOperator.lift J E)+(1-FiniteOperator.code J)=_
    abel
  rwa [he] at h

/-- Actual density conjugation on the same ambient Hilbert space. -/
theorem density_update (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) (T X : CMatrix I I) :
    ((extend J T).comp (FiniteOperator.lift J X)).comp (extend J T).adjoint =
      FiniteOperator.lift J (T*X*Tᴴ) := by
  rw [extend_adjoint]
  simp (config := {congrConsts := false}) only [extend, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    complement_lift, lift_complement, FiniteOperator.lift_mul,
    ContinuousLinearMap.zero_comp, zero_add, add_zero]

/-- Matrix-rank-one/physical-rank-one dictionary. These short bodies expose
the existing accepted private KerrNativeMixedContinuum calculation for the
new code; there is no new series or trace-class API. -/
theorem matrixOperator_outer (v : EuclideanSpace ℂ I) :
    FiniteOperator.matrixOperator (Matrix.vecMulVec v (star v)) =
      InnerProductSpace.rankOne ℂ v v := by
  apply ContinuousLinearMap.ext
  intro x
  change Matrix.toEuclideanLin (Matrix.vecMulVec v (star v)) x = _
  have he := Matrix.toEuclideanLin.apply_symm_apply (InnerProductSpace.rankOne ℂ v v).toLinearMap
  rw [InnerProductSpace.symm_toEuclideanLin_rankOne] at he
  exact congrArg (fun A : EuclideanSpace ℂ I →ₗ[ℂ] EuclideanSpace ℂ I => A x) he

theorem lift_outer (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) (v : EuclideanSpace ℂ I) :
    FiniteOperator.lift J (Matrix.vecMulVec v (star v)) =
      InnerProductSpace.rankOne ℂ (J v) (J v) := by
  simp (config := {congrConsts := false}) only [FiniteOperator.lift, matrixOperator_outer, InnerProductSpace.comp_rankOne,
    InnerProductSpace.rankOne_comp, ContinuousLinearMap.adjoint_adjoint,
    LinearIsometry.coe_toContinuousLinearMap]

theorem readout_outer (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) (v : EuclideanSpace ℂ I)
    (A : F →L[ℂ] F) :
    FiniteOperator.readout J A (Matrix.vecMulVec v (star v)) = inner ℂ (J v) (A (J v)) := by
  have hv : v = ∑ i, v i • EuclideanSpace.single i (1 : ℂ) := by
    ext j
    simp (config := {congrConsts := false}) [EuclideanSpace.single_apply, Pi.single_apply]
  have hJ : J v = ∑ i, v i • J (EuclideanSpace.single i 1) := by
    conv_lhs => rw [hv]
    simp (config := {congrConsts := false}) only [map_sum,map_smul]
  simp (config := {congrConsts := false}) only [FiniteOperator.readout, Matrix.vecMulVec_apply, Pi.star_apply, hJ,
    map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    Finset.mul_sum, Finset.sum_mul, starRingEnd_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem readout_identity (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) (X : CMatrix I I) :
    FiniteOperator.readout J 1 X = Matrix.trace X := by
  have h : FiniteOperator.readout J (FiniteOperator.code J) X = FiniteOperator.readout J 1 X := by
    simp (config := {congrConsts := false}) only [FiniteOperator.readout, FiniteOperator.code_intertwines,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
  rw [←h, FiniteOperator.code, FiniteOperator.readout_return, Matrix.one_mul]

theorem readout_sum {S : Type} [Fintype S]
    (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) (A : F →L[ℂ] F) (X : S → CMatrix I I) :
    FiniteOperator.readout J A (∑ s, X s) = ∑ s, FiniteOperator.readout J A (X s) := by
  simp (config := {congrConsts := false}) only [FiniteOperator.readout,Matrix.sum_apply,Finset.sum_mul]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem outer_conjugation (T : CMatrix I I) (v : EuclideanSpace ℂ I) :
    T * Matrix.vecMulVec v (star v) * Tᴴ =
      Matrix.vecMulVec (FiniteOperator.matrixOperator T v) (star (FiniteOperator.matrixOperator T v)) := by
  apply Matrix.toEuclideanLin.injective
  have h : FiniteOperator.matrixOperator (T * Matrix.vecMulVec v (star v) * Tᴴ) =
      FiniteOperator.matrixOperator
        (Matrix.vecMulVec (FiniteOperator.matrixOperator T v) (star (FiniteOperator.matrixOperator T v))) := by
    rw [FiniteOperator.matrixOperator_mul,FiniteOperator.matrixOperator_mul,
      ←FiniteOperator.matrixOperator_adjoint,matrixOperator_outer,matrixOperator_outer]
    simp (config := {congrConsts := false}) only [InnerProductSpace.comp_rankOne,InnerProductSpace.rankOne_comp,
      ContinuousLinearMap.adjoint_adjoint]
  exact congrArg ContinuousLinearMap.toLinearMap h

/-- Every finite density consumed by the original code is an actual NORMAL
finite ensemble on the full Hilbert space, with scalar mass one. The full
Born functional for EVERY bounded A is the same finite ensemble pairing. -/
theorem finite_ensemble_return (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) (ρ : Density I) :
    ∃ (n : ℕ) (v : Fin n → EuclideanSpace ℂ I),
      ρ.matrix = ∑ k, Matrix.vecMulVec (v k) (star (v k)) ∧
      FiniteOperator.lift J ρ.matrix = ∑ k, InnerProductSpace.rankOne ℂ (J (v k)) (J (v k)) ∧
      (∑ k, ‖J (v k)‖^2) = 1 ∧
      ∀ A : F →L[ℂ] F,
        FiniteOperator.readout J A ρ.matrix = ∑ k, inner ℂ (J (v k)) (A (J (v k))) := by
  obtain ⟨n,w,hw⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp ρ.positive
  let v : Fin n → EuclideanSpace ℂ I := fun k => WithLp.toLp 2 (w k)
  have hρ : ρ.matrix = ∑ k, Matrix.vecMulVec (v k) (star (v k)) := hw
  have hlift : FiniteOperator.lift J ρ.matrix =
      ∑ k, InnerProductSpace.rankOne ℂ (J (v k)) (J (v k)) := by
    rw [hρ,FiniteOperator.lift_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact lift_outer J (v k)
  have hborn (A : F →L[ℂ] F) : FiniteOperator.readout J A ρ.matrix =
      ∑ k, inner ℂ (J (v k)) (A (J (v k))) := by
    rw [hρ,readout_sum]
    exact Finset.sum_congr rfl (fun k _ => readout_outer J (v k) A)
  have hmassC := (hborn (1 : F →L[ℂ] F)).symm
  rw [readout_identity,ρ.trace_one] at hmassC
  have hmass : (∑ k, ‖J (v k)‖^2) = 1 := by
    have hr := congrArg Complex.re hmassC
    have hinner (x : F) : (inner ℂ x x).re = ‖x‖^2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
    simpa (config := {congrConsts := false}) only [ContinuousLinearMap.one_def,ContinuousLinearMap.id_apply,
      Complex.re_sum,hinner,Complex.one_re] using hr
  exact ⟨n,v,hρ,hlift,hmass,hborn⟩

/-- Actual unitary evolution of the SAME normalized finite ensemble,
including every bounded ambient effect/observable. This ties the full-space
Born formula to the physical unitary, rather than defining a proxy readout. -/
theorem evolved_ensemble_born_return (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F)
    (ρ : Density I) (T : CMatrix I I) (hT : IsEncoding T) :
    ∃ (n : ℕ) (v : Fin n → EuclideanSpace ℂ I),
      FiniteOperator.lift J ρ.matrix = ∑ k, InnerProductSpace.rankOne ℂ (J (v k)) (J (v k)) ∧
      (∑ k, ‖J (v k)‖^2) = 1 ∧
      (∑ k, ‖extend J T (J (v k))‖^2) = 1 ∧
      ∀ A : F →L[ℂ] F, FiniteOperator.readout J A (ρ.encode T hT).matrix =
        ∑ k, inner ℂ (extend J T (J (v k))) (A (extend J T (J (v k)))) := by
  obtain ⟨n,v,hρ,hlift,hmass,hborn⟩ := finite_ensemble_return J ρ
  have hout : (ρ.encode T hT).matrix = ∑ k,
      Matrix.vecMulVec (FiniteOperator.matrixOperator T (v k))
        (star (FiniteOperator.matrixOperator T (v k))) := by
    change T * ρ.matrix * Tᴴ = _
    rw [hρ,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun k _ => outer_conjugation T (v k))
  have hmassOut : (∑ k, ‖extend J T (J (v k))‖^2) = 1 := by
    simp (config := {congrConsts := false}) only [extend_norm J T hT]
    exact hmass
  refine ⟨n,v,hlift,hmass,hmassOut,?_⟩
  intro A
  rw [hout,readout_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp (config := {congrConsts := false}) only [readout_outer,extend_intertwines]
end Extension

/-! Actual full occupation Hilbert space, not unrestricted coefficients. -/
abbrev Occupation := ℕ × ℕ
abbrev H (L : Type) := lp (fun _ : L × Occupation => ℂ) 2

section OccupationCode
variable {L M : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]
  (e : M → Occupation) (he : Injective e)

def column (i : L × M) : H L := lp.single 2 (i.1,e i.2) 1

theorem column_orthonormal (he : Injective e) : Orthonormal ℂ (column (L := L) e) := by
  have hi : Injective (fun i : L × M => (i.1,e i.2)) := by
    intro x y h
    exact Prod.ext (congrArg (fun z : L × Occupation => z.1) h)
      (he (congrArg (fun z : L × Occupation => z.2) h))
  rw [orthonormal_iff_ite]
  intro i j
  by_cases hij : i=j
  · subst j
    simp (config := {congrConsts := false}) [column,lp.inner_single_left,lp.single_apply]
  · have hne : (i.1,e i.2) ≠ (j.1,e j.2) := fun h => hij (hi h)
    simp (config := {congrConsts := false}) [column,lp.inner_single_left,lp.single_apply,hne,hne.symm,hij]

def J : EuclideanSpace ℂ (L × M) →ₗᵢ[ℂ] H L :=
  C2CommonHilbert.synthesisIsometry (column e) (column_orthonormal e he)

theorem J_single (i : L × M) : J e he (EuclideanSpace.single i 1) = column e i := by
  change (∑ j, (EuclideanSpace.single i (1 : ℂ)) j • column e j) = column e i
  simp (config := {congrConsts := false}) [EuclideanSpace.single_apply,Pi.single_apply]

theorem adjoint_coordinate (ψ : H L) (i : L × M) :
    ((J e he).toContinuousLinearMap.adjoint ψ) i = ψ (i.1,e i.2) := by
  calc
    _ = inner ℂ (EuclideanSpace.single i 1) ((J e he).toContinuousLinearMap.adjoint ψ) := by
      simp (config := {congrConsts := false}) [EuclideanSpace.inner_single_left]
    _ = inner ℂ (J e he (EuclideanSpace.single i 1)) ψ :=
      ContinuousLinearMap.adjoint_inner_right _ _ _
    _ = _ := by rw [J_single]; simp (config := {congrConsts := false}) [column,lp.inner_single_left]

theorem J_coordinate (v : EuclideanSpace ℂ (L × M)) (i : L × M) :
    J e he v (i.1,e i.2) = v i := by
  rw [←adjoint_coordinate e he]
  exact congrArg (fun A : EuclideanSpace ℂ (L × M) →L[ℂ] EuclideanSpace ℂ (L × M) => A v i)
    (FiniteOperator.adjoint_left_inverse (J e he))

theorem adjoint_outside_single (l : L) (n : Occupation) (hn : n ∉ Set.range e) :
    (J e he).toContinuousLinearMap.adjoint (lp.single 2 (l,n) 1) = 0 := by
  ext i
  rw [adjoint_coordinate]
  have hne : (i.1,e i.2) ≠ (l,n) := by
    intro h
    exact hn ⟨i.2,congrArg Prod.snd h⟩
  simp (config := {congrConsts := false}) [lp.single_apply,hne,hne.symm]

theorem J_outside (v : EuclideanSpace ℂ (L × M)) (l : L)
    (n : Occupation) (hn : n ∉ Set.range e) : J e he v (l,n) = 0 := by
  calc
    _ = inner ℂ (lp.single 2 (l,n) (1 : ℂ) : H L) (J e he v) := by simp (config := {congrConsts := false}) [lp.inner_single_left]
    _ = inner ℂ ((J e he).toContinuousLinearMap.adjoint (lp.single 2 (l,n) 1)) v :=
      (ContinuousLinearMap.adjoint_inner_left (J e he).toContinuousLinearMap v (lp.single 2 (l,n) (1 : ℂ) : H L)).symm
    _ = 0 := by rw [adjoint_outside_single e he l n hn]; simp (config := {congrConsts := false})

def operation (T : CMatrix (L × M) (L × M)) : H L →L[ℂ] H L := extend (J e he) T

theorem operation_code_coordinate (T : CMatrix (L × M) (L × M)) (ψ : H L) (i : L × M) :
    operation e he T ψ (i.1,e i.2) =
      (T *ᵥ fun j : L × M => ψ (j.1,e j.2)) i := by
  change ((FiniteOperator.lift (J e he) T) ψ + (ψ-FiniteOperator.code (J e he) ψ)) (i.1,e i.2) = _
  simp (config := {congrConsts := false}) only [lp.coeFn_add,Pi.add_apply,lp.coeFn_sub,Pi.sub_apply]
  change J e he (FiniteOperator.matrixOperator T ((J e he).toContinuousLinearMap.adjoint ψ)) (i.1,e i.2) +
    (ψ (i.1,e i.2) - J e he (FiniteOperator.matrixOperator 1
      ((J e he).toContinuousLinearMap.adjoint ψ)) (i.1,e i.2)) = _
  rw [J_coordinate,J_coordinate]
  have ha : ((J e he).toContinuousLinearMap.adjoint ψ).ofLp = (fun j : L × M => ψ (j.1,e j.2)) :=
    funext (fun j => adjoint_coordinate e he ψ j)
  simp (config := {congrConsts := false}) [FiniteOperator.matrixOperator,Matrix.toEuclideanLin_apply,ha]

theorem operation_outside (T : CMatrix (L × M) (L × M)) (ψ : H L) (l : L)
    (n : Occupation) (hn : n ∉ Set.range e) : operation e he T ψ (l,n) = ψ (l,n) := by
  change ((FiniteOperator.lift (J e he) T ψ + (ψ-FiniteOperator.code (J e he) ψ) : H L) : L × Occupation → ℂ) (l,n) = _
  simp (config := {congrConsts := false}) only [lp.coeFn_add,Pi.add_apply,lp.coeFn_sub,Pi.sub_apply]
  change J e he (FiniteOperator.matrixOperator T ((J e he).toContinuousLinearMap.adjoint ψ)) (l,n) +
    (ψ (l,n)-J e he (FiniteOperator.matrixOperator 1 ((J e he).toContinuousLinearMap.adjoint ψ)) (l,n)) = _
  have hout (v : EuclideanSpace ℂ (L × M)) := J_outside e he v l n hn
  simp (config := {congrConsts := false}) only [lp.coeFn_add,Pi.add_apply,lp.coeFn_sub,Pi.sub_apply,hout]
  ring
end OccupationCode

def dualRail (m : Qubit) : Occupation := if m=0 then (1,0) else (0,1)
theorem dualRail_injective : Injective dualRail := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all (config := {congrConsts := false}) [dualRail]

abbrev Field := H Path
def wholeCode : EuclideanSpace ℂ (Whole Qubit) →ₗᵢ[ℂ] Field := J dualRail dualRail_injective
def opcode (c : NativeFullPreparationRecord.Instruction) : Field →L[ℂ] Field :=
  extend wholeCode (globalOperation NativeFullPreparationRecord.alphabet c)

theorem opcode_unitary (c : NativeFullPreparationRecord.Instruction) :
    (opcode c).adjoint.comp (opcode c) = 1 ∧ (opcode c).comp (opcode c).adjoint = 1 :=
  extend_unitary wholeCode _ (globalOperation_valid _ c)

def run (w : List NativeFullPreparationRecord.Instruction) : Field →L[ℂ] Field :=
  w.foldr (fun c U => U.comp (opcode c)) 1

theorem whole_word_return (w : List NativeFullPreparationRecord.Instruction) :
    run w = extend wholeCode (circuit NativeFullPreparationRecord.alphabet w) := by
  induction w with
  | nil => exact (extend_one wholeCode).symm
  | cons c s ih =>
    change (run s).comp (opcode c) =
      extend wholeCode (circuit NativeFullPreparationRecord.alphabet s *
        globalOperation NativeFullPreparationRecord.alphabet c)
    rw [ih]
    exact extend_mul wholeCode _ _

theorem full_operator_return :
    run NativeFullPreparationRecord.fullSchedule =
      extend wholeCode (ControlledSchur.controlled Classification.onePairBranch) := by
  rw [whole_word_return,NativeFullPreparationRecord.circuit_dictionary]

/-- Full-H locality: an AG extension acts on A and FIELD and keeps the B
coordinate as a spectator for EVERY full Hilbert input, not only code states. -/
theorem AG_code_coordinate (T : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (ψ : Field) (a b m : Qubit) :
    extend wholeCode (((1 : CMatrix Qubit Qubit) ⊗ₖ T).submatrix agLayout agLayout)
      ψ ((a,b),dualRail m) =
      ∑ j : Qubit × Qubit, T (a,m) j * ψ ((j.1,b),dualRail j.2) := by
  change operation dualRail dualRail_injective
    (((1 : CMatrix Qubit Qubit) ⊗ₖ T).submatrix agLayout agLayout) ψ _ = _
  rw [operation_code_coordinate dualRail dualRail_injective _ ψ ((a,b),m)]
  fin_cases b <;> simp (config := {congrConsts := false}) [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,
    Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.one_apply,agLayout]

theorem BG_code_coordinate (T : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (ψ : Field) (a b m : Qubit) :
    extend wholeCode (((1 : CMatrix Qubit Qubit) ⊗ₖ T).submatrix bgLayout bgLayout)
      ψ ((a,b),dualRail m) =
      ∑ j : Qubit × Qubit, T (b,m) j * ψ ((a,j.1),dualRail j.2) := by
  change operation dualRail dualRail_injective
    (((1 : CMatrix Qubit Qubit) ⊗ₖ T).submatrix bgLayout bgLayout) ψ _ = _
  rw [operation_code_coordinate dualRail dualRail_injective _ ψ ((a,b),m)]
  fin_cases a <;> simp (config := {congrConsts := false}) [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,
    Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.one_apply,bgLayout]

theorem whole_complement_identity (T : CMatrix (Whole Qubit) (Whole Qubit))
    (ψ : Field) (x : Path) (n : Occupation) (hn : n ∉ Set.range dualRail) :
    extend wholeCode T ψ (x,n) = ψ (x,n) :=
  operation_outside dualRail dualRail_injective T ψ x n hn

def fieldDensity (ρ : Density (Whole Qubit)) : Field →L[ℂ] Field := FiniteOperator.lift wholeCode ρ.matrix
def fieldEffect (E : CMatrix (Whole Qubit) (Whole Qubit)) : Field →L[ℂ] Field :=
  FiniteOperator.lift wholeCode E

theorem field_density_positive (ρ : Density (Whole Qubit)) : (fieldDensity ρ).IsPositive :=
  FiniteOperator.lift_positive wholeCode _ ρ.positive

theorem full_density_return (ρ : Density (Whole Qubit)) :
    ((run NativeFullPreparationRecord.fullSchedule).comp (fieldDensity ρ)).comp
        (run NativeFullPreparationRecord.fullSchedule).adjoint =
      FiniteOperator.lift wholeCode
        (ControlledSchur.controlled Classification.onePairBranch * ρ.matrix *
          (ControlledSchur.controlled Classification.onePairBranch)ᴴ) := by
  simp (config := {congrConsts := false}) only [full_operator_return]
  exact density_update wholeCode _ _

theorem all_finite_preparations_are_actual_ensembles (ρ : Density (Whole Qubit)) :
    ∃ (n : ℕ) (v : Fin n → EuclideanSpace ℂ (Whole Qubit)),
      ρ.matrix = ∑ k, Matrix.vecMulVec (v k) (star (v k)) ∧
      fieldDensity ρ = ∑ k, InnerProductSpace.rankOne ℂ (wholeCode (v k)) (wholeCode (v k)) ∧
      (∑ k, ‖wholeCode (v k)‖^2) = 1 ∧
      ∀ A : Field →L[ℂ] Field, FiniteOperator.readout wholeCode A ρ.matrix =
        ∑ k, inner ℂ (wholeCode (v k)) (A (wholeCode (v k))) :=
  finite_ensemble_return wholeCode ρ

theorem every_code_effect_born_return (ρ : Density (Whole Qubit))
    (E : CMatrix (Whole Qubit) (Whole Qubit)) :
    FiniteOperator.readout wholeCode (fieldEffect E) ρ.matrix = Matrix.trace (E*ρ.matrix) :=
  FiniteOperator.readout_return wholeCode E ρ.matrix

theorem every_code_effect_legal (E : CMatrix (Whole Qubit) (Whole Qubit))
    (hE : E.PosSemidef) (hEc : (1-E).PosSemidef) :
    (fieldEffect E).IsPositive ∧ (1-fieldEffect E).IsPositive :=
  effect_legal wholeCode E hE hEc

/-- Same AB return for all initially separable/product inputs of the actual
finite code family. The input hypothesis is not an output SEP assumption. -/
theorem original_product_family_return (ρ : Density Path) (σ : Density Qubit) :
    ((nativeState NativeFullPreparationRecord.alphabet NativeFullPreparationRecord.fullSchedule
      (ρ.tensor σ)).marginalRight).matrix =
      (ControlledSchur.dilationDensity σ Classification.onePairBranch
        Classification.onePairBranch_isometry ρ).matrix :=
  NativeFullPreparationRecord.native_density_return ρ σ

/-- The actual full-H evolved density is the SAME embedded original native
joint density, for every original finite preparation. -/
theorem full_native_density_return (ρ : Density (Whole Qubit)) :
    ((run NativeFullPreparationRecord.fullSchedule).comp (fieldDensity ρ)).comp
      (run NativeFullPreparationRecord.fullSchedule).adjoint =
      fieldDensity (nativeState NativeFullPreparationRecord.alphabet
        NativeFullPreparationRecord.fullSchedule ρ) := by
  rw [full_density_return]
  change FiniteOperator.lift wholeCode _ = FiniteOperator.lift wholeCode
    (circuit NativeFullPreparationRecord.alphabet NativeFullPreparationRecord.fullSchedule *
      ρ.matrix * (circuit NativeFullPreparationRecord.alphabet NativeFullPreparationRecord.fullSchedule)ᴴ)
  rw [NativeFullPreparationRecord.circuit_dictionary]

/-- Full-Hilbert evolved Born pairing for all full complex code effects,
with no code projection or postselection after the bounded unitary word. -/
theorem full_native_born_return (ρ : Density (Whole Qubit))
    (E : CMatrix (Whole Qubit) (Whole Qubit)) :
    FiniteOperator.readout wholeCode (fieldEffect E)
      (nativeState NativeFullPreparationRecord.alphabet NativeFullPreparationRecord.fullSchedule ρ).matrix =
      Matrix.trace (E *
        (nativeState NativeFullPreparationRecord.alphabet NativeFullPreparationRecord.fullSchedule ρ).matrix) :=
  every_code_effect_born_return _ E

/-- The very SAME finite ensemble is evolved by the actual full-H unitary
word, and gives every bounded full-H output Born expectation. -/
theorem all_input_evolved_ensembles (ρ : Density (Whole Qubit)) :
    ∃ (n : ℕ) (v : Fin n → EuclideanSpace ℂ (Whole Qubit)),
      fieldDensity ρ = ∑ k, InnerProductSpace.rankOne ℂ (wholeCode (v k)) (wholeCode (v k)) ∧
      (∑ k, ‖wholeCode (v k)‖^2) = 1 ∧
      (∑ k, ‖run NativeFullPreparationRecord.fullSchedule (wholeCode (v k))‖^2) = 1 ∧
      ∀ A : Field →L[ℂ] Field, FiniteOperator.readout wholeCode A
        (nativeState NativeFullPreparationRecord.alphabet NativeFullPreparationRecord.fullSchedule ρ).matrix =
          ∑ k, inner ℂ (run NativeFullPreparationRecord.fullSchedule (wholeCode (v k)))
            (A (run NativeFullPreparationRecord.fullSchedule (wholeCode (v k)))) := by
  have h := evolved_ensemble_born_return wholeCode ρ
    (circuit NativeFullPreparationRecord.alphabet NativeFullPreparationRecord.fullSchedule)
    (circuit_valid _ _)
  simpa (config := {congrConsts := false}) only [whole_word_return] using h

/-- Exact finite partial-trace dictionary for the original AB readout. -/
theorem finite_matter_trace (E : CMatrix Path Path) (X : CMatrix (Whole Qubit) (Whole Qubit)) :
    Matrix.trace ((E ⊗ₖ (1 : CMatrix Qubit Qubit))*X) =
      Matrix.trace (E*partialTraceRight X) := by
  simp (config := {congrConsts := false}) [Matrix.trace,Matrix.mul_apply,Matrix.kroneckerMap_apply,Matrix.one_apply,
    partialTraceRight,Fintype.sum_prod_type,Fin.sum_univ_two] <;> ring

theorem original_matter_born_return (ρ : Density (Whole Qubit)) (E : CMatrix Path Path) :
    FiniteOperator.readout wholeCode (fieldEffect (E ⊗ₖ (1 : CMatrix Qubit Qubit)))
      (nativeState NativeFullPreparationRecord.alphabet NativeFullPreparationRecord.fullSchedule ρ).matrix =
      Matrix.trace (E *
        ((nativeState NativeFullPreparationRecord.alphabet NativeFullPreparationRecord.fullSchedule ρ).marginalRight).matrix) := by
  rw [full_native_born_return,finite_matter_trace]
  rfl

theorem full_word_unitary :
    (run NativeFullPreparationRecord.fullSchedule).adjoint.comp
      (run NativeFullPreparationRecord.fullSchedule) = 1 ∧
    (run NativeFullPreparationRecord.fullSchedule).comp
      (run NativeFullPreparationRecord.fullSchedule).adjoint = 1 := by
  simp (config := {congrConsts := false}) only [whole_word_return]
  exact extend_unitary wholeCode _ (circuit_valid _ _)

/-- The accepted full ambient three-outcome instrument is available on this
earned occupation frame, including its ENTIRE complement/reject outcome. -/
theorem actual_full_frame_instrument (s : C2D3OperationalTomography.Setting (Whole Qubit)) :
    (∑ o : Fin 3, (FiniteOperator.frameK wholeCode s o).adjoint.comp
      (FiniteOperator.frameK wholeCode s o)) = 1 :=
  FiniteOperator.frameK_complete wholeCode s

/-- Original witness readout, paid by full_native_density_return and the
full finite-ensemble/effect dictionary above. Classicality of G remains a
separate P6048 observation of this full quantum-field model. -/
theorem actual_output_not_separable : ¬ Classification.SeparableMatrix
    ((nativeState NativeFullPreparationRecord.alphabet NativeFullPreparationRecord.fullSchedule
      (Classification.productInput.tensor Classification.onePairEnvironment)).marginalRight).matrix :=
  NativeFullPreparationRecord.original_entangled_output

end SixBirdsQGGR.Mediation.QFTHilbertReturn
end
