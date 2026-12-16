import Lean.Util.CollectAxioms
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
P1484 mathematical SOURCE, not a checked Lean artifact.
Pointwise universal real algebra for the CFT branch of Jacobson (1505.04753),
Eqs. 22--27. The area/modular leading laws and stationarity below are supplied
scalar hypotheses; no curvature, CFT, small-ball, D3 or global adapter is built.
The variable `i` is the spatial index, possibly empty. Time is `none`.
-/
namespace SixBirdsQGGR.Continuum.P1484

open scoped BigOperators
open LinearMap (BilinForm)

universe u
abbrev Vector (i : Type u) := Option i → ℝ
abbrev Tensor (i : Type u) := BilinForm ℝ (Vector i)

section Reconstruction
variable {i : Type u} [Fintype i] [DecidableEq i]

def e (a : Option i) : Vector i := Pi.single a 1

def signature : Option i → ℝ
  | none => -1
  | some _ => 1

noncomputable def lorentz : Tensor i :=
  Matrix.toBilin' (Matrix.diagonal signature)

theorem lorentz_apply (v w : Vector i) :
    lorentz v w = -v none * w none + ∑ k, v (some k) * w (some k) := by
  simp [lorentz, Matrix.toBilin'_apply, Matrix.diagonal_apply,
    mul_ite, ite_mul, Fintype.sum_option, signature]

theorem lorentz_symmetric : (lorentz : Tensor i).IsSymm := by
  constructor
  intro v w
  rw [lorentz_apply, lorentz_apply]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro k _
    ring

/-- Signature (-,+,...,+), with the future time orientation fixed. -/
def FutureUnit (v : Vector i) : Prop :=
  0 < v none ∧ (v none)^2 - (∑ k, (v (some k))^2) = 1

theorem lorentz_future_unit {v : Vector i} (hv : FutureUnit v) :
    lorentz v v = -1 := by
  rw [lorentz_apply]
  have hs : (∑ k, v (some k) * v (some k)) = ∑ k, (v (some k))^2 := by
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hs]
  nlinarith [hv.2]

theorem rest_future : FutureUnit (e (none : Option i)) := by
  simp [FutureUnit, e, Pi.single_apply]

def axis (k : i) (t s : ℝ) : Vector i :=
  t • e none + s • e (some k)

theorem axis_future (k : i) (t s : ℝ) (ht : 0 < t)
    (hu : t^2 - s^2 = 1) : FutureUnit (axis k t s) := by
  have hnorm : (∑ a, ((axis k t s) (some a))^2) = s^2 := by
    have heach (a : i) : ((axis k t s) (some a))^2 =
        if k = a then s^2 else 0 := by
      by_cases hka : k = a <;> simp [axis, e, Pi.single_apply, hka]
    simp_rw [heach]
    simp
  constructor
  · simpa [axis, e, Pi.single_apply] using ht
  · rw [hnorm]
    simpa [axis, e, Pi.single_apply] using hu

def pairProbe (j k : i) : Vector i :=
  (3 : ℝ) • e none + (2 : ℝ) • e (some j) + (2 : ℝ) • e (some k)

theorem pair_future (j k : i) (hjk : j ≠ k) : FutureUnit (pairProbe j k) := by
  have hnorm : (∑ a, ((pairProbe j k) (some a))^2) = (8 : ℝ) := by
    have heach (a : i) : ((pairProbe j k) (some a))^2 =
        (if j = a then (4 : ℝ) else 0) + (if k = a then (4 : ℝ) else 0) := by
      by_cases hja : j = a
      · subst a
        norm_num [pairProbe, e, Pi.single_apply, hjk, Ne.symm hjk, Option.some_ne_none]
      · by_cases hka : k = a
        · subst a
          norm_num [pairProbe, e, Pi.single_apply, hjk, Ne.symm hjk, Option.some_ne_none]
        · simp [pairProbe, e, Pi.single_apply, hja, hka]
    simp_rw [heach]
    rw [Finset.sum_add_distrib]
    simp <;> norm_num
  constructor
  · norm_num [pairProbe, e, Pi.single_apply,
      Ne.symm (Option.some_ne_none j), Ne.symm (Option.some_ne_none k)]
  · rw [hnorm]
    norm_num [pairProbe, e, Pi.single_apply,
      Ne.symm (Option.some_ne_none j), Ne.symm (Option.some_ne_none k)]

theorem axis_contraction (B : Tensor i) (k : i) (t s : ℝ) :
    B (axis k t s) (axis k t s) =
      t*t*B (e none) (e none) + t*s*B (e none) (e (some k)) +
      s*t*B (e (some k)) (e none) + s*s*B (e (some k)) (e (some k)) := by
  simp only [axis, BilinForm.add_left, BilinForm.add_right,
    BilinForm.smul_left, BilinForm.smul_right]
  ring

/-- The finite probe family determines every coefficient of a symmetric form.
    Coefficients and quantified forms are real; rational probe coordinates do
    not replace the real carrier. No nonempty spatial hypothesis is used. -/
theorem coefficients_vanish (B : Tensor i) (hB : B.IsSymm)
    (h : ∀ v, FutureUnit v → B v v = 0) :
    ∀ a b, B (e a) (e b) = 0 := by
  have h00 : B (e none) (e none) = 0 := h _ rest_future
  have haxis (k : i) :
      B (e none) (e (some k)) = 0 ∧ B (e (some k)) (e (some k)) = 0 := by
    have hp := h (axis k (5/3) (4/3)) (axis_future k _ _ (by norm_num) (by norm_num))
    have hm := h (axis k (5/3) (-4/3)) (axis_future k _ _ (by norm_num) (by norm_num))
    rw [axis_contraction, h00, hB.eq (e (some k)) (e none)] at hp hm
    constructor <;> nlinarith [hp, hm]
  have hspatial (j k : i) : B (e (some j)) (e (some k)) = 0 := by
    by_cases hjk : j = k
    · subst k
      exact (haxis j).2
    · have hp := h (pairProbe j k) (pair_future j k hjk)
      simp only [pairProbe, BilinForm.add_left, BilinForm.add_right,
        BilinForm.smul_left, BilinForm.smul_right] at hp
      simp only [h00, hB.eq (e (some j)) (e none), hB.eq (e (some k)) (e none),
        hB.eq (e (some k)) (e (some j)),
        (haxis j).1, (haxis k).1, (haxis j).2, (haxis k).2] at hp
      nlinarith [hp]
  intro a b
  cases a with
  | none =>
      cases b with
      | none => exact h00
      | some k => exact (haxis k).1
  | some j =>
      cases b with
      | none => rw [hB.eq]; exact (haxis j).1
      | some k => exact hspatial j k

/-- The missing scalar-to-tensor return is derived, never a record premise. -/
theorem future_unit_separates (B : Tensor i) (hB : B.IsSymm)
    (h : ∀ v, FutureUnit v → B v v = 0) : B = 0 := by
  apply BilinForm.toMatrix'.injective
  ext a b
  simpa [BilinForm.toMatrix'_apply, e] using coefficients_vanish B hB h a b

theorem future_unit_ext (B C : Tensor i) (hB : B.IsSymm) (hC : C.IsSymm)
    (h : ∀ v, FutureUnit v → B v v = C v v) : B = C := by
  apply sub_eq_zero.mp
  apply future_unit_separates (B - C) (hB.sub hC)
  intro v hv
  change B v v - C v v = 0
  exact sub_eq_zero.mpr (h v hv)

end Reconstruction

section LocalCFT
variable {i : Type u} [Fintype i] [DecidableEq i]

/-- `area` and `modular` are leading first-variation coefficients, not finite
    radius identities. `c v` is nonzero for every tested direction and may
    depend on the chosen small ball. Physical construction of these scalar
    hypotheses is deliberately a separate analytic applicability obligation.
    `E` is the symmetric geometric tensor; `T` is the varied stress tensor.
    `lambda` is the local MSS reference parameter of Eq.22. -/
theorem cft_local_tensor
    (E T : Tensor i) (hE : E.IsSymm) (hT : T.IsSymm)
    (lambda eta hbar : ℝ) (heta : eta ≠ 0) (hhbar : hbar ≠ 0)
    (c area modular : Vector i → ℝ)
    (hc : ∀ v, FutureUnit v → c v ≠ 0)
    (harea : ∀ v, FutureUnit v →
      area v = -(c v) * (E v v + lambda * lorentz v v))
    (hmodular : ∀ v, FutureUnit v → modular v = c v * T v v)
    (hstationary : ∀ v, FutureUnit v →
      eta * area v + (2 * Real.pi / hbar) * modular v = 0) :
    E + lambda • lorentz = (2 * Real.pi / (hbar * eta)) • T := by
  let kappa : ℝ := 2 * Real.pi / (hbar * eta)
  have hkappa : eta * kappa = 2 * Real.pi / hbar := by
    dsimp [kappa]
    field_simp [heta, hhbar]
    <;> ring
  apply sub_eq_zero.mp
  apply future_unit_separates
    ((E + lambda • lorentz) - kappa • T)
    ((hE.add (lorentz_symmetric.smul lambda)).sub (hT.smul kappa))
  intro v hv
  change E v v + lambda * lorentz v v - kappa * T v v = 0
  have hs := hstationary v hv
  rw [harea v hv, hmodular v hv] at hs
  have hprod : c v * (-eta * (E v v + lambda * lorentz v v) +
      (2 * Real.pi / hbar) * T v v) = 0 := by
    calc
      _ = eta * (-(c v) * (E v v + lambda * lorentz v v)) +
          (2 * Real.pi / hbar) * (c v * T v v) := by ring
      _ = 0 := hs
  have hinner := (mul_eq_zero.mp hprod).resolve_left (hc v hv)
  have hscaled : eta * (E v v + lambda * lorentz v v - kappa * T v v) = 0 := by
    calc
      _ = eta * (E v v + lambda * lorentz v v) - (eta * kappa) * T v v := by ring
      _ = eta * (E v v + lambda * lorentz v v) -
          (2 * Real.pi / hbar) * T v v := by rw [hkappa]
      _ = 0 := by linarith [hinner]
  exact (mul_eq_zero.mp hscaled).resolve_left heta

theorem entropy_coefficient (GN hbar eta : ℝ)
    (hGN : GN ≠ 0) (hhbar : hbar ≠ 0)
    (heta : eta = 1 / (4 * GN * hbar)) :
    2 * Real.pi / (hbar * eta) = 8 * Real.pi * GN := by
  rw [heta]
  field_simp [hGN, hhbar]
  <;> ring

/-- Exact 8*pi*GN return at the given point, retaining the supplied reference
    parameter `Lambda`. It is not a proved spacetime-constant field here. -/
theorem cft_local_einstein
    (E T : Tensor i) (hE : E.IsSymm) (hT : T.IsSymm)
    (Lambda eta hbar GN : ℝ) (heta : eta ≠ 0) (hhbar : hbar ≠ 0)
    (hGN : GN ≠ 0) (hunits : eta = 1 / (4 * GN * hbar))
    (c area modular : Vector i → ℝ)
    (hc : ∀ v, FutureUnit v → c v ≠ 0)
    (harea : ∀ v, FutureUnit v → area v = -(c v) * (E v v + Lambda * lorentz v v))
    (hmodular : ∀ v, FutureUnit v → modular v = c v * T v v)
    (hstationary : ∀ v, FutureUnit v →
      eta * area v + (2 * Real.pi / hbar) * modular v = 0) :
    E + Lambda • lorentz = (8 * Real.pi * GN) • T := by
  rw [← entropy_coefficient GN hbar eta hGN hhbar hunits]
  exact cft_local_tensor E T hE hT Lambda eta hbar heta hhbar
    c area modular hc harea hmodular hstationary

end LocalCFT

section Controls
/- These are SOURCE control proofs, not executed control receipts. -/

noncomputable def skew : Tensor Unit := Matrix.toBilin' (fun a b =>
  if a = none ∧ b = some () then 1 else if a = some () ∧ b = none then -1 else 0)

theorem skew_apply (v w : Vector Unit) :
    skew v w = v none * w (some ()) - v (some ()) * w none := by
  simp [skew, Matrix.toBilin'_apply, Fintype.sum_option]
  <;> ring

theorem skew_invisible (v : Vector Unit) : skew v v = 0 := by
  rw [skew_apply]
  ring

theorem skew_not_zero : skew ≠ 0 := by
  intro h
  have hv := BilinForm.congr_fun h (e none) (e (some ()))
  norm_num [skew_apply, e, Pi.single_apply, Option.some_ne_none,
    Ne.symm (Option.some_ne_none ())] at hv

theorem skew_not_symmetric : ¬ skew.IsSymm := by
  intro h
  have hv := h.eq (e none) (e (some ()))
  norm_num [skew_apply, e, Pi.single_apply, Option.some_ne_none,
    Ne.symm (Option.some_ne_none ())] at hv

noncomputable def spatialOnly : Tensor Unit :=
  Matrix.toBilin' (Matrix.diagonal (fun a => if a = some () then 1 else 0))

theorem spatialOnly_apply (v w : Vector Unit) :
    spatialOnly v w = v (some ()) * w (some ()) := by
  simp [spatialOnly, Matrix.toBilin'_apply, Matrix.diagonal_apply,
    mul_ite, ite_mul, Fintype.sum_option]

theorem spatialOnly_symmetric : spatialOnly.IsSymm := by
  constructor
  intro v w
  rw [spatialOnly_apply, spatialOnly_apply]
  ring

theorem rest_test_insufficient :
    spatialOnly (e none) (e none) = 0 ∧ spatialOnly ≠ 0 := by
  constructor
  · simp [spatialOnly_apply, e, Pi.single_apply]
  · intro h
    have hv := BilinForm.congr_fun h (e (some ())) (e (some ()))
    norm_num [spatialOnly_apply, e, Pi.single_apply] at hv

noncomputable def timeOnly : Tensor Unit :=
  Matrix.toBilin' (Matrix.diagonal (fun a => if a = none then 1 else 0))

theorem timeOnly_apply (v w : Vector Unit) :
    timeOnly v w = v none * w none := by
  simp [timeOnly, Matrix.toBilin'_apply, Matrix.diagonal_apply,
    mul_ite, ite_mul, Fintype.sum_option]

theorem timeOnly_symmetric : timeOnly.IsSymm := by
  constructor
  intro v w
  rw [timeOnly_apply, timeOnly_apply]
  ring

/-- eta=hbar=c=1, lambda=0, E=2*pi*T: exact source laws give stationarity. -/
theorem coefficient_stationary_control (v : Vector Unit) :
    -((2 * Real.pi) * timeOnly v v) + (2 * Real.pi / 1) * timeOnly v v = 0 := by
  ring

/-- An inhabited algebraic instance of all three scalar hypotheses. -/
theorem constructed_scalar_control :
    (2 * Real.pi) • timeOnly + (0 : ℝ) • (lorentz : Tensor Unit) =
      (2 * Real.pi / (1 * 1)) • timeOnly := by
  apply cft_local_tensor ((2 * Real.pi) • timeOnly) timeOnly
    (timeOnly_symmetric.smul _) timeOnly_symmetric 0 1 1
    (by norm_num) (by norm_num) (fun _ => 1)
    (fun v => -((2 * Real.pi) * timeOnly v v)) (fun v => timeOnly v v)
  · intro v _
    norm_num
  · intro v _
    change -((2 * Real.pi) * timeOnly v v) =
      -1 * ((2 * Real.pi) * timeOnly v v + 0 * lorentz v v)
    ring
  · intro v _
    simp
  · intro v _
    simpa using coefficient_stationary_control v

theorem wrong_coefficient_control :
    (2 * Real.pi) • timeOnly ≠ Real.pi • timeOnly := by
  intro h
  have hv := BilinForm.congr_fun h (e none) (e none)
  change (2 * Real.pi) * timeOnly (e none) (e none) =
    Real.pi * timeOnly (e none) (e none) at hv
  norm_num [timeOnly_apply, e, Pi.single_apply] at hv

theorem wrong_sign_control :
    (2 * Real.pi) • timeOnly ≠ (-2 * Real.pi) • timeOnly := by
  intro h
  have hv := BilinForm.congr_fun h (e none) (e none)
  change (2 * Real.pi) * timeOnly (e none) (e none) =
    (-2 * Real.pi) * timeOnly (e none) (e none) at hv
  norm_num [timeOnly_apply, e, Pi.single_apply] at hv
  nlinarith [Real.pi_pos]

end Controls
end SixBirdsQGGR.Continuum.P1484
-- Unexecuted requests. The named import does not exist until Root stages SOURCE.

#check SixBirdsQGGR.Continuum.P1484.Vector
#check SixBirdsQGGR.Continuum.P1484.Tensor
#check SixBirdsQGGR.Continuum.P1484.e
#check SixBirdsQGGR.Continuum.P1484.signature
#check SixBirdsQGGR.Continuum.P1484.lorentz
#check SixBirdsQGGR.Continuum.P1484.lorentz_apply
#check SixBirdsQGGR.Continuum.P1484.lorentz_symmetric
#check SixBirdsQGGR.Continuum.P1484.FutureUnit
#check SixBirdsQGGR.Continuum.P1484.lorentz_future_unit
#check SixBirdsQGGR.Continuum.P1484.rest_future
#check SixBirdsQGGR.Continuum.P1484.axis
#check SixBirdsQGGR.Continuum.P1484.axis_future
#check SixBirdsQGGR.Continuum.P1484.pairProbe
#check SixBirdsQGGR.Continuum.P1484.pair_future
#check SixBirdsQGGR.Continuum.P1484.axis_contraction
#check SixBirdsQGGR.Continuum.P1484.coefficients_vanish
#check SixBirdsQGGR.Continuum.P1484.future_unit_separates
#check SixBirdsQGGR.Continuum.P1484.future_unit_ext
#check SixBirdsQGGR.Continuum.P1484.cft_local_tensor
#check SixBirdsQGGR.Continuum.P1484.entropy_coefficient
#check SixBirdsQGGR.Continuum.P1484.cft_local_einstein
#check SixBirdsQGGR.Continuum.P1484.skew
#check SixBirdsQGGR.Continuum.P1484.skew_apply
#check SixBirdsQGGR.Continuum.P1484.skew_invisible
#check SixBirdsQGGR.Continuum.P1484.skew_not_zero
#check SixBirdsQGGR.Continuum.P1484.skew_not_symmetric
#check SixBirdsQGGR.Continuum.P1484.spatialOnly
#check SixBirdsQGGR.Continuum.P1484.spatialOnly_apply
#check SixBirdsQGGR.Continuum.P1484.spatialOnly_symmetric
#check SixBirdsQGGR.Continuum.P1484.rest_test_insufficient
#check SixBirdsQGGR.Continuum.P1484.timeOnly
#check SixBirdsQGGR.Continuum.P1484.timeOnly_apply
#check SixBirdsQGGR.Continuum.P1484.timeOnly_symmetric
#check SixBirdsQGGR.Continuum.P1484.coefficient_stationary_control
#check SixBirdsQGGR.Continuum.P1484.constructed_scalar_control
#check SixBirdsQGGR.Continuum.P1484.wrong_coefficient_control
#check SixBirdsQGGR.Continuum.P1484.wrong_sign_control

#print axioms SixBirdsQGGR.Continuum.P1484.Vector
#print axioms SixBirdsQGGR.Continuum.P1484.Tensor
#print axioms SixBirdsQGGR.Continuum.P1484.e
#print axioms SixBirdsQGGR.Continuum.P1484.signature
#print axioms SixBirdsQGGR.Continuum.P1484.lorentz
#print axioms SixBirdsQGGR.Continuum.P1484.lorentz_apply
#print axioms SixBirdsQGGR.Continuum.P1484.lorentz_symmetric
#print axioms SixBirdsQGGR.Continuum.P1484.FutureUnit
#print axioms SixBirdsQGGR.Continuum.P1484.lorentz_future_unit
#print axioms SixBirdsQGGR.Continuum.P1484.rest_future
#print axioms SixBirdsQGGR.Continuum.P1484.axis
#print axioms SixBirdsQGGR.Continuum.P1484.axis_future
#print axioms SixBirdsQGGR.Continuum.P1484.pairProbe
#print axioms SixBirdsQGGR.Continuum.P1484.pair_future
#print axioms SixBirdsQGGR.Continuum.P1484.axis_contraction
#print axioms SixBirdsQGGR.Continuum.P1484.coefficients_vanish
#print axioms SixBirdsQGGR.Continuum.P1484.future_unit_separates
#print axioms SixBirdsQGGR.Continuum.P1484.future_unit_ext
#print axioms SixBirdsQGGR.Continuum.P1484.cft_local_tensor
#print axioms SixBirdsQGGR.Continuum.P1484.entropy_coefficient
#print axioms SixBirdsQGGR.Continuum.P1484.cft_local_einstein
#print axioms SixBirdsQGGR.Continuum.P1484.skew
#print axioms SixBirdsQGGR.Continuum.P1484.skew_apply
#print axioms SixBirdsQGGR.Continuum.P1484.skew_invisible
#print axioms SixBirdsQGGR.Continuum.P1484.skew_not_zero
#print axioms SixBirdsQGGR.Continuum.P1484.skew_not_symmetric
#print axioms SixBirdsQGGR.Continuum.P1484.spatialOnly
#print axioms SixBirdsQGGR.Continuum.P1484.spatialOnly_apply
#print axioms SixBirdsQGGR.Continuum.P1484.spatialOnly_symmetric
#print axioms SixBirdsQGGR.Continuum.P1484.rest_test_insufficient
#print axioms SixBirdsQGGR.Continuum.P1484.timeOnly
#print axioms SixBirdsQGGR.Continuum.P1484.timeOnly_apply
#print axioms SixBirdsQGGR.Continuum.P1484.timeOnly_symmetric
#print axioms SixBirdsQGGR.Continuum.P1484.coefficient_stationary_control
#print axioms SixBirdsQGGR.Continuum.P1484.constructed_scalar_control
#print axioms SixBirdsQGGR.Continuum.P1484.wrong_coefficient_control
#print axioms SixBirdsQGGR.Continuum.P1484.wrong_sign_control
set_option maxRecDepth 16384
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.funBinderTypes true
set_option pp.piBinderTypes true
set_option pp.proofs false
set_option pp.proofs.withType true
set_option pp.proofs.threshold 0
set_option pp.instances true

namespace SixBirdsQGGR.Review.StarReducibilityTypeEncoding
open Lean

private def node (tag : String) (fields : Array Json := #[]) : Json :=
  Json.arr (#[toJson tag] ++ fields)

private def nameJson : Name → Json
  | .anonymous => node "anonymous"
  | .str p s => node "str" #[nameJson p, toJson s]
  | .num p n => node "num" #[nameJson p, toJson n]

private def levelJson : Level → Json
  | .zero => node "zero"
  | .succ u => node "succ" #[levelJson u]
  | .max u v => node "max" #[levelJson u, levelJson v]
  | .imax u v => node "imax" #[levelJson u, levelJson v]
  | .param n => node "param" #[nameJson n]
  | .mvar n => node "mvar" #[nameJson n.name]

private def substringJson (s : Substring.Raw) : Json :=
  node "substring" #[toJson s.str, toJson s.startPos.byteIdx, toJson s.stopPos.byteIdx]

private def sourceInfoJson : SourceInfo → Json
  | .none => node "none"
  | .original leading pos trailing endPos =>
      node "original" #[substringJson leading, toJson pos.byteIdx,
        substringJson trailing, toJson endPos.byteIdx]
  | .synthetic pos endPos canonical =>
      node "synthetic" #[toJson pos.byteIdx, toJson endPos.byteIdx, toJson canonical]

private def preresolvedJson : Syntax.Preresolved → Json
  | .namespace n => node "namespace" #[nameJson n]
  | .decl n fields => node "decl" #[nameJson n, toJson fields]

-- Array children make this an instrumentation recursion, not a proof claim.
private partial def syntaxJson : Syntax → Json
  | .missing => node "missing"
  | .node info kind args =>
      node "node" #[sourceInfoJson info, nameJson kind, Json.arr (args.map syntaxJson)]
  | .atom info val => node "atom" #[sourceInfoJson info, toJson val]
  | .ident info raw val resolved =>
      node "ident" #[sourceInfoJson info, substringJson raw, nameJson val,
        Json.arr (resolved.toArray.map preresolvedJson)]

private def dataJson : DataValue → Json
  | .ofString v => node "ofString" #[toJson v]
  | .ofBool v => node "ofBool" #[toJson v]
  | .ofName v => node "ofName" #[nameJson v]
  | .ofNat v => node "ofNat" #[toJson v]
  | .ofInt v => node "ofInt" #[toJson v]
  | .ofSyntax v => node "ofSyntax" #[syntaxJson v]

private def metadataJson (m : MData) : Json :=
  Json.arr (m.entries.toArray.map fun (k, v) => Json.arr #[nameJson k, dataJson v])

private def binderJson : BinderInfo → Json
  | .default => toJson "default"
  | .implicit => toJson "implicit"
  | .strictImplicit => toJson "strictImplicit"
  | .instImplicit => toJson "instImplicit"

private structure RawState where
  -- Expr's ordinary BEq ignores binder names/annotations. ExprStructEq instead
  -- uses Expr.equal, which includes them; hash collisions still check equality.
  ids : Std.HashMap ExprStructEq Nat := {}
  nodes : Array Json := #[]
  deriving Inhabited

-- Node IDs refer only to earlier nodes. No term/proof/metadata child is skipped.
private partial def internExpr (e : Expr) : StateM RawState Nat := do
  let key : ExprStructEq := ⟨e⟩
  if let some id := (← get).ids[key]? then
    return id
  let value ← match e with
    | .bvar i => pure (node "bvar" #[toJson i])
    | .fvar i => pure (node "fvar" #[nameJson i.name])
    | .mvar i => pure (node "mvar" #[nameJson i.name])
    | .sort u => pure (node "sort" #[levelJson u])
    | .const n us => pure (node "const" #[nameJson n, Json.arr (us.toArray.map levelJson)])
    | .app f a => do
        let fi ← internExpr f
        let ai ← internExpr a
        pure (node "app" #[toJson fi, toJson ai])
    | .lam n t b bi => do
        let ti ← internExpr t
        let bid ← internExpr b
        pure (node "lam" #[nameJson n, toJson ti, toJson bid, binderJson bi])
    | .forallE n t b bi => do
        let ti ← internExpr t
        let bid ← internExpr b
        pure (node "forallE" #[nameJson n, toJson ti, toJson bid, binderJson bi])
    | .letE n t v b nondep => do
        let ti ← internExpr t
        let vi ← internExpr v
        let bid ← internExpr b
        pure (node "letE" #[nameJson n, toJson ti, toJson vi, toJson bid, toJson nondep])
    | .lit (.natVal n) => pure (node "litNat" #[toJson n])
    | .lit (.strVal s) => pure (node "litString" #[toJson s])
    | .mdata m b => do
        let bid ← internExpr b
        pure (node "mdata" #[metadataJson m, toJson bid])
    | .proj n i b => do
        let bid ← internExpr b
        pure (node "proj" #[nameJson n, toJson i, toJson bid])
  let s ← get
  let id := s.nodes.size
  set ({ ids := s.ids.insert key id, nodes := s.nodes.push value } : RawState)
  return id

private def rawType (e : Expr) : Json :=
  let (root, s) := (internExpr e).run {}
  Json.mkObj [("schema", toJson "P1108_ExprDAG_v1"), ("root", toJson root),
    ("nodes", Json.arr s.nodes), ("node_count", toJson s.nodes.size)]

end SixBirdsQGGR.Review.StarReducibilityTypeEncoding

-- P1500 SOURCE ONLY. Literal P1122 encoder precedes this generated census.
open Lean SixBirdsQGGR.Review.StarReducibilityTypeEncoding in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `SixBirdsQGGR.Continuum.EinsteinLocal do
    throwError "P1500 unexpected main module {env.mainModule}"
  let schema := "P1500_SCIENTIFIC_ALL_PUBLIC_STRICT_EXTERNAL_V1"
  let scientificPrefixes : Array String := #["SixBirdsQGGR.Continuum.P1484."]
  let instrumentationPrefix := "SixBirdsQGGR.Review.StarReducibilityTypeEncoding."
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.Continuum.P1484.Vector, "DEFINITION"),
    (`SixBirdsQGGR.Continuum.P1484.Tensor, "DEFINITION"),
    (`SixBirdsQGGR.Continuum.P1484.e, "DEFINITION"),
    (`SixBirdsQGGR.Continuum.P1484.signature, "DEFINITION"),
    (`SixBirdsQGGR.Continuum.P1484.lorentz, "DEFINITION"),
    (`SixBirdsQGGR.Continuum.P1484.lorentz_apply, "THEOREM"),
    (`SixBirdsQGGR.Continuum.P1484.lorentz_symmetric, "THEOREM"),
    (`SixBirdsQGGR.Continuum.P1484.FutureUnit, "DEFINITION"),
    (`SixBirdsQGGR.Continuum.P1484.lorentz_future_unit, "THEOREM"),
    (`SixBirdsQGGR.Continuum.P1484.rest_future, "THEOREM"),
    (`SixBirdsQGGR.Continuum.P1484.axis, "DEFINITION"),
    (`SixBirdsQGGR.Continuum.P1484.axis_future, "THEOREM"),
    (`SixBirdsQGGR.Continuum.P1484.pairProbe, "DEFINITION"),
    (`SixBirdsQGGR.Continuum.P1484.pair_future, "THEOREM"),
    (`SixBirdsQGGR.Continuum.P1484.axis_contraction, "THEOREM"),
    (`SixBirdsQGGR.Continuum.P1484.coefficients_vanish, "THEOREM"),
    (`SixBirdsQGGR.Continuum.P1484.future_unit_separates, "THEOREM"),
    (`SixBirdsQGGR.Continuum.P1484.future_unit_ext, "THEOREM"),
    (`SixBirdsQGGR.Continuum.P1484.cft_local_tensor, "THEOREM"),
    (`SixBirdsQGGR.Continuum.P1484.entropy_coefficient, "THEOREM"),
    (`SixBirdsQGGR.Continuum.P1484.cft_local_einstein, "THEOREM"),
    (`SixBirdsQGGR.Continuum.P1484.skew, "DEFINITION"),
    (`SixBirdsQGGR.Continuum.P1484.skew_apply, "THEOREM"),
    (`SixBirdsQGGR.Continuum.P1484.skew_invisible, "THEOREM"),
    (`SixBirdsQGGR.Continuum.P1484.skew_not_zero, "THEOREM"),
    (`SixBirdsQGGR.Continuum.P1484.skew_not_symmetric, "THEOREM"),
    (`SixBirdsQGGR.Continuum.P1484.spatialOnly, "DEFINITION"),
    (`SixBirdsQGGR.Continuum.P1484.spatialOnly_apply, "THEOREM"),
    (`SixBirdsQGGR.Continuum.P1484.spatialOnly_symmetric, "THEOREM"),
    (`SixBirdsQGGR.Continuum.P1484.rest_test_insufficient, "THEOREM"),
    (`SixBirdsQGGR.Continuum.P1484.timeOnly, "DEFINITION"),
    (`SixBirdsQGGR.Continuum.P1484.timeOnly_apply, "THEOREM"),
    (`SixBirdsQGGR.Continuum.P1484.timeOnly_symmetric, "THEOREM"),
    (`SixBirdsQGGR.Continuum.P1484.coefficient_stationary_control, "THEOREM"),
    (`SixBirdsQGGR.Continuum.P1484.constructed_scalar_control, "THEOREM"),
    (`SixBirdsQGGR.Continuum.P1484.wrong_coefficient_control, "THEOREM"),
    (`SixBirdsQGGR.Continuum.P1484.wrong_sign_control, "THEOREM")
]
  let kindOf : ConstantInfo → String := fun info => match info with
    | .thmInfo _ => "THEOREM" | .defnInfo _ => "DEFINITION"
    | .inductInfo _ => "INDUCTIVE" | .ctorInfo _ => "CONSTRUCTOR"
    | .recInfo _ => "RECURSOR" | .axiomInfo _ => "AXIOM"
    | .opaqueInfo _ => "OPAQUE" | .quotInfo _ => "QUOTIENT"
  let closed := fun (e : Expr) =>
    !(e.hasFVar || e.hasMVar || e.hasLooseBVars || e.hasLevelMVar)
  let render := fun (e : Expr) (explicit : Bool) => Lean.Elab.Command.liftTermElabM do
    withOptions (fun opts => opts.setBool `pp.explicit explicit) do
      let rendered ← Lean.PrettyPrinter.ppExprWithInfos e
      let mut omissions : Array String := #[]
      for (_, entry) in rendered.infos.toList do
        if let .ofDelabTermInfo item := entry then
          if !item.explicit then
            if let some reason := item.docString? then omissions := omissions.push reason
      pure (rendered.fmt.pretty, omissions)
  let fields := fun (observedEnv : Environment) (n : Name) (info : ConstantInfo) (includeValue strictOmissions : Bool) => do
    let (fullType, fullOmissions) ← render info.type true
    let (compactType, compactOmissions) ← render info.type false
    if strictOmissions then
      unless (fullOmissions ++ compactOmissions).all
          (· == "Proof omitted (see option `pp.proofs`).") do
        throwError "substantive printer omission {n}"
    let typeIsProp ← Lean.Elab.Command.liftTermElabM <| Lean.Meta.isProp info.type
    pure [
      ("name",toJson n.toString),("kind",toJson (kindOf info)),
      ("universe_parameters",toJson (info.levelParams.map Name.toString)),
      ("full_type",toJson fullType),("compact_type",toJson compactType),
      ("full_view_proof_omissions",toJson fullOmissions),
      ("compact_view_proof_omissions",toJson compactOmissions),
      ("raw_type",rawType info.type),
      ("raw_value",if includeValue then
        ((info.value? (allowOpaque := true)).map rawType).getD Json.null else Json.null),
      ("origin_module",toJson observedEnv.mainModule.toString),
      ("module_idx_none",toJson (observedEnv.getModuleIdxFor? n).isNone),
      ("checked_declaration",toJson (observedEnv.checked.get.find? n).isSome),
      ("type_is_prop",toJson typeIsProp),
      ("unsafe",toJson info.isUnsafe),("partial",toJson info.isPartial)]
  let snapshot := env.constants.toList
  let localNames := snapshot.filterMap fun (n, _) =>
    if (env.getModuleIdxFor? n).isNone then some n else none
  let mut scientific : Array Name := #[]
  let mut privateScientific : Array Name := #[]
  let mut external : Array (Name × ConstantInfo) := #[]
  for (n, info) in snapshot do
    if (env.getModuleIdxFor? n).isNone &&
        !((privateToUserName n).toString.startsWith instrumentationPrefix) then
      if scientificPrefixes.any (fun p => (privateToUserName n).toString.startsWith p) then
        if isPrivateName n then privateScientific := privateScientific.push n
        else scientific := scientific.push n
      else external := external.push (n, info)
  -- Announce ALL external names first. Never reject on the first unknown name.
  logInfo m!"P1500_EXTERNAL_LOCALS_BEGIN:{(toJson (external.toList.map (·.1.toString))).compress}"
  let mut errors : Array String := #[]
  for (n, info) in external do
    try
      logInfo m!"P1500_EXTERNAL_RAW:{(Json.mkObj [
        ("name",toJson n.toString),("universe_parameters",toJson (info.levelParams.map Name.toString)),
        ("raw_type",rawType info.type),
        ("raw_value",((info.value? (allowOpaque := true)).map rawType).getD Json.null)]).compress}"
    catch _ =>
      errors := errors.push s!"raw diagnostic failed for {n}"
      logInfo m!"P1500_EXTERNAL_RAW_ERROR:{(toJson n.toString).compress}"
    try
      logInfo m!"P1500_EXTERNAL_LOCAL:{(Json.mkObj (← fields env n info true false)).compress}"
    catch ex =>
      errors := errors.push s!"diagnostic failed for {n}"
      logInfo m!"P1500_EXTERNAL_DIAGNOSTIC_ERROR:{(toJson n.toString).compress}"
      logInfo m!"P1500 diagnostic detail for {n}: {ex.toMessageData}"
    try
      let diagnosticAction : Lean.CollectAxioms.M Unit := Lean.CollectAxioms.collect n
      let (_, diagnosticState) := (diagnosticAction.run env).run {}
      let missing := diagnosticState.visited.toList.filter
        (fun dep => (env.checked.get.find? dep).isNone)
      logInfo m!"P1500_EXTERNAL_DEPENDENCIES:{(Json.mkObj [
        ("root",toJson n.toString),("includes_type_and_value",toJson true),
        ("visited",toJson diagnosticState.visited.size),
        ("dependency_names",toJson (diagnosticState.visited.toList.map Name.toString)),
        ("missing_references",toJson missing.length),("missing_names",toJson (missing.map Name.toString)),
        ("axioms",toJson (diagnosticState.axioms.toList.map Name.toString))]).compress}"
    catch _ =>
      errors := errors.push s!"dependency diagnostic failed for {n}"
      logInfo m!"P1500_EXTERNAL_DEPENDENCY_ERROR:{(toJson n.toString).compress}"
  -- Every external name has now received raw/type/value/metadata/dependency attempts.
  for (n, _) in external do
    errors := errors.push s!"unreviewed external local {n}"
  for (n, wanted) in inventory do
    match env.checked.get.find? n with
    | none => errors := errors.push s!"missing explicit {n}"
    | some info =>
      unless kindOf info == wanted && scientific.contains n do
        errors := errors.push s!"wrong explicit kind/origin {n}"
  if !errors.isEmpty then
    throwError "P1500 complete external census retained; audit rejected:\n{String.intercalate "\n" errors.toList}"
  let roots := scientific
  for n in roots do
    let some info := env.checked.get.find? n | throwError "unchecked export {n}"
    unless !info.isUnsafe && !info.isPartial && closed info.type do
      throwError "unsafe/partial/open export {n}"
    let common ← fields env n info false true
    logInfo m!"P1500_EXPORT:{(Json.mkObj (common ++ [
      ("classification",toJson "SCIENTIFIC"),("provenance",Json.null)])).compress}"
  for n in privateScientific do
    let some info := env.checked.get.find? n | throwError "unchecked private scientific {n}"
    unless !info.isUnsafe && !info.isPartial && closed info.type do
      throwError "unsafe/partial/open private scientific {n}"
    let common ← fields env n info false true
    logInfo m!"P1500_PRIVATE:{(Json.mkObj (common ++ [
      ("user_name",toJson (privateToUserName n).toString)])).compress}"
  let action : Lean.CollectAxioms.M Unit := do
    roots.forM Lean.CollectAxioms.collect
    privateScientific.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "unexpected axiom {n}"
  let after ← getEnv
  let afterLocals := after.constants.toList.filterMap fun (n, _) =>
    if (after.getModuleIdxFor? n).isNone then some n else none
  unless localNames.length == afterLocals.length && localNames.all afterLocals.contains do
    logInfo m!"P1500_LATE_LOCALS_BEGIN:{(toJson ((afterLocals.filter (fun n => !(localNames.contains n))).map Name.toString)).compress}"
    for (n, info) in after.constants.toList do
      if (after.getModuleIdxFor? n).isNone && !localNames.contains n then
        try
          logInfo m!"P1500_LATE_RAW:{(Json.mkObj [
            ("name",toJson n.toString),("universe_parameters",toJson (info.levelParams.map Name.toString)),
            ("raw_type",rawType info.type),
            ("raw_value",((info.value? (allowOpaque := true)).map rawType).getD Json.null)]).compress}"
        catch _ =>
          logInfo m!"P1500_LATE_RAW_ERROR:{(toJson n.toString).compress}"
        try
          logInfo m!"P1500_LATE_LOCAL:{(Json.mkObj (← fields after n info true false)).compress}"
        catch _ =>
          logInfo m!"P1500_LATE_DIAGNOSTIC_ERROR:{(toJson n.toString).compress}"
        try
          let diagnosticAction : Lean.CollectAxioms.M Unit := Lean.CollectAxioms.collect n
          let (_, diagnosticState) := (diagnosticAction.run after).run {}
          let missing := diagnosticState.visited.toList.filter
            (fun dep => (after.checked.get.find? dep).isNone)
          logInfo m!"P1500_LATE_DEPENDENCIES:{(Json.mkObj [
            ("root",toJson n.toString),("includes_type_and_value",toJson true),
            ("visited",toJson diagnosticState.visited.size),
            ("dependency_names",toJson (diagnosticState.visited.toList.map Name.toString)),
            ("missing_references",toJson missing.length),("missing_names",toJson (missing.map Name.toString)),
            ("axioms",toJson (diagnosticState.axioms.toList.map Name.toString))]).compress}"
        catch _ =>
          logInfo m!"P1500_LATE_DEPENDENCY_ERROR:{(toJson n.toString).compress}"
    throwError "audit changed local census; all newly visible names reported, no acceptance"
  logInfo m!"P1500_MAIN_MODULE:{(toJson env.mainModule.toString).compress}"
  logInfo m!"P1500_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P1500_AUDIT:{(Json.mkObj [
    ("schema",toJson schema),("status",toJson "PASS"),("explicit_roots",toJson inventory.size),
    ("all_local_public_exports",toJson roots.size),("scientific_public_exports",toJson scientific.size),
    ("imported_generated_auxiliaries",toJson (0 : Nat)),
    ("export_names",toJson (roots.toList.map Name.toString)),
    ("scientific_export_names",toJson (scientific.toList.map Name.toString)),
    ("auxiliary_export_names",toJson (#[] : Array String)),
    ("external_local_census",toJson (external.toList.map (·.1.toString))),
    ("external_diagnostic_complete",toJson true),("census_stable",toJson true),
    ("scientific_prefixes",toJson scientificPrefixes),("instrumentation_exclusion_prefix",toJson instrumentationPrefix),
    ("public_exports_only",toJson true),("private_scientific_helpers",toJson (privateScientific.toList.map Name.toString)),
    ("main_module",toJson env.mainModule.toString),("raw_type_schema",toJson "P1108_ExprDAG_v1"),
    ("pp_deepTerms",toJson true),("pp_maxSteps",toJson (1000000 : Nat)),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"

