import Lean.Util.CollectAxioms
import SixBirdsQGGR.Process.TangentEnergy
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! SOURCE candidate. The accepted real HS valid-process DIFFERENCE SPAN is
identified with the homogeneous seven-constraint trace-zero space. A genuine
positive-definite trace-four center and two-sided small line perturbations are
constructed. No boundary tangent-cone or continuation-family theorem is claimed. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.ValidProcessSpan

def center : CMatrix Wire Wire := (1 / 16 : ℝ) • (1 : CMatrix Wire Wire)

theorem wireAO_identity : wireAO (1 : CMatrix Wire Wire) = 1 := by
  ext i j
  rcases i with ⟨ai,ao,bi,bo,ft,fc⟩
  rcases j with ⟨aj,ao',bj,bo',ft',fc'⟩
  simp [wireAO, Matrix.one_apply, Fin.sum_univ_two, Prod.mk.injEq] <;>
    (try split_ifs) <;> simp_all [and_assoc, and_left_comm, and_comm] <;> norm_num

theorem wireBO_identity : wireBO (1 : CMatrix Wire Wire) = 1 := by
  ext i j
  rcases i with ⟨ai,ao,bi,bo,ft,fc⟩
  rcases j with ⟨aj,ao',bj,bo',ft',fc'⟩
  simp [wireBO, Matrix.one_apply, Fin.sum_univ_two, Prod.mk.injEq] <;>
    (try split_ifs) <;> simp_all [and_assoc, and_left_comm, and_comm] <;> norm_num

theorem wireA_identity : wireA (1 : CMatrix Wire Wire) = 1 := by
  ext i j
  rcases i with ⟨ai,ao,bi,bo,ft,fc⟩
  rcases j with ⟨aj,ao',bj,bo',ft',fc'⟩
  simp [wireA, Matrix.one_apply, Fin.sum_univ_two, Prod.mk.injEq] <;>
    (try split_ifs) <;> simp_all [and_assoc, and_left_comm, and_comm] <;> norm_num

theorem wireB_identity : wireB (1 : CMatrix Wire Wire) = 1 := by
  ext i j
  rcases i with ⟨ai,ao,bi,bo,ft,fc⟩
  rcases j with ⟨aj,ao',bj,bo',ft',fc'⟩
  simp [wireB, Matrix.one_apply, Fin.sum_univ_two, Prod.mk.injEq] <;>
    (try split_ifs) <;> simp_all [and_assoc, and_left_comm, and_comm] <;> norm_num

theorem wireF_identity : wireF (1 : CMatrix Wire Wire) = 1 := by
  ext i j
  rcases i with ⟨ai,ao,bi,bo,ft,fc⟩
  rcases j with ⟨aj,ao',bj,bo',ft',fc'⟩
  simp [wireF, attach, labIndex, finalIndex, Matrix.one_apply,
    Fin.sum_univ_two, Prod.mk.injEq] <;>
    (try split_ifs) <;> simp_all [and_assoc, and_left_comm, and_comm] <;> norm_num

/-- This proves the actual seven equations, not composition-fixedness alone. -/
theorem identity_full_constraints : FullConstraints (1 : CMatrix Wire Wire) := by
  rcases final_output_projectors (1 : CMatrix Wire Wire) with ⟨hf,haf,hbf,habf⟩
  refine ⟨?_,?_,hf,?_,haf,hbf,habf⟩
  · simp [projectorA, removeAO, wireF_identity, wireB_identity, wireAO_identity]
  · simp [projectorB, removeBO, wireF_identity, wireA_identity, wireBO_identity]
  · simp [projectorAB, wireF_identity, removeBO, wireBO_identity, removeAO_zero]

theorem center_full_constraints : FullConstraints center := by
  simpa only [center, zero_smul, add_zero, TangentEnergy.complex_smul_real] using
    TangentEnergy.fullConstraints_linear ((1 / 16 : ℝ) : ℂ) 0
      (1 : CMatrix Wire Wire) 1 identity_full_constraints identity_full_constraints

theorem center_trace : Matrix.trace center = 4 := by
  norm_num [center, Matrix.trace_smul, Matrix.trace_one, Wire, Qubit, Complex.real_smul]

theorem center_posDef : center.PosDef := by
  exact (Matrix.PosDef.one : (1 : CMatrix Wire Wire).PosDef).smul
    (by norm_num : 0 < (1 / 16 : ℝ))

theorem center_projector_valid : ProjectorValid center :=
  ⟨center_posDef.posSemidef, center_trace, center_full_constraints⟩

/-! The Matrix L2-operator norm and matrix order are confined to this section.
No HS carrier/structure is replaced and no operator-vs-HS norm comparison occurs. -/
section OperatorPositivity
open scoped Matrix.Norms.L2Operator MatrixOrder

/-- Explicitly a MATRIX OPERATOR-norm radius, not a claimed HS-ball radius. -/
def opRadius (M : CMatrix Wire Wire) : ℝ := 1 / (32 * (1 + ‖M‖))

theorem opRadius_pos (M : CMatrix Wire Wire) : 0 < opRadius M := by
  unfold opRadius
  positivity

theorem scaled_operator_norm_lt (M : CMatrix Wire Wire) (t : ℝ) (ht : |t| ≤ opRadius M) :
    ‖t • M‖ < (1 / 16 : ℝ) := by
  have hd : 0 < 32 * (1 + ‖M‖) := by positivity
  have hb : opRadius M * ‖M‖ < (1 / 16 : ℝ) := by
    unfold opRadius
    rw [div_mul_eq_mul_div₀, one_mul]
    apply (div_lt_iff₀ hd).mpr
    nlinarith [norm_nonneg M]
  have hn : ‖t • M‖ = |t| * ‖M‖ := by
    rw [← TangentEnergy.complex_smul_real t M, norm_smul]
    simp only [Complex.norm_real, Real.norm_eq_abs]
  rw [hn]
  exact (mul_le_mul_of_nonneg_right ht (norm_nonneg M)).trans_lt hb

set_option diagnostics true in
/-- Index-generic Euclidean quadratic argument for the SAME matrix operator norm. -/
theorem matrix_identity_shift_posDef {n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℂ) (hK : K.IsHermitian) (hn : ‖K‖ < (1 / 16 : ℝ)) :
    ((1 / 16 : ℝ) • (1 : Matrix n n ℂ) + K).PosDef := by
  have hshift : ((1 / 16 : ℝ) • (1 : Matrix n n ℂ)).PosDef :=
    (Matrix.PosDef.one : (1 : Matrix n n ℂ).PosDef).smul
      (by norm_num : 0 < (1 / 16 : ℝ))
  have hs : ((1 / 16 : ℝ) • (1 : Matrix n n ℂ) + K).IsHermitian :=
    hshift.isHermitian.add hK
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hs
  intro x hx
  let v : EuclideanSpace ℂ n := WithLp.toLp 2 x
  let T : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) K
  have hv : v ≠ 0 := by
    intro hz
    apply hx
    funext i
    have hi := congrArg (fun z : EuclideanSpace ℂ n => z i) hz
    change x i = 0 at hi
    exact hi
  have hTnorm : ‖T‖ = ‖K‖ := Matrix.l2_opNorm_toEuclideanCLM (n := n) (𝕜 := ℂ) K
  have hquad : star x ⬝ᵥ (Matrix.mulVec K x) = inner ℂ v (T v) := by
    dsimp only [T]
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM]
    change star x ⬝ᵥ (Matrix.mulVec K x) = (Matrix.mulVec K x) ⬝ᵥ star x
    exact dotProduct_comm _ _
  have hself : (star x ⬝ᵥ x).re = ‖v‖ ^ 2 := by
    calc
      (star x ⬝ᵥ x).re = (x ⬝ᵥ star x).re := congrArg Complex.re (dotProduct_comm _ _)
      _ = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
  have hbound : |(inner ℂ v (T v)).re| ≤ ‖K‖ * ‖v‖ ^ 2 := by
    calc
      |(inner ℂ v (T v)).re| ≤ ‖inner ℂ v (T v)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖v‖ * ‖T v‖ := norm_inner_le_norm v (T v)
      _ ≤ ‖v‖ * (‖T‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (T.le_opNorm v) (norm_nonneg v)
      _ = ‖K‖ * ‖v‖ ^ 2 := by rw [hTnorm]; ring
  have hpositive : 0 < (1 / 16 : ℝ) * ‖v‖ ^ 2 + (inner ℂ v (T v)).re := by
    calc
      0 < ((1 / 16 : ℝ) - ‖K‖) * ‖v‖ ^ 2 :=
        mul_pos (sub_pos.mpr hn) (pow_pos (norm_pos_iff.mpr hv) 2)
      _ = (1 / 16 : ℝ) * ‖v‖ ^ 2 - ‖K‖ * ‖v‖ ^ 2 := sub_mul _ _ _
      _ ≤ (1 / 16 : ℝ) * ‖v‖ ^ 2 + (inner ℂ v (T v)).re := by
        simpa only [sub_eq_add_neg] using
          add_le_add (le_refl ((1 / 16 : ℝ) * ‖v‖ ^ 2)) (abs_le.mp hbound).1
  have hreal :
      (star x ⬝ᵥ (Matrix.mulVec ((1 / 16 : ℝ) • (1 : Matrix n n ℂ) + K) x)).re =
        (1 / 16 : ℝ) * ‖v‖ ^ 2 + (inner ℂ v (T v)).re := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, Complex.add_re, Complex.smul_re,
      smul_eq_mul, hself, hquad]
  apply RCLike.pos_iff.mpr
  refine ⟨?_, hs.im_star_dotProduct_mulVec_self x⟩
  change 0 < (star x ⬝ᵥ (Matrix.mulVec ((1 / 16 : ℝ) • (1 : Matrix n n ℂ) + K) x)).re
  rw [hreal]
  exact hpositive

theorem perturb_operator_posDef (M : CMatrix Wire Wire) (hM : M.IsHermitian)
    (t : ℝ) (ht : |t| ≤ opRadius M) : (center + t • M).PosDef := by
  let K : CMatrix Wire Wire := t • M
  have hK : K.IsHermitian := (IsSelfAdjoint.all t).smul hM
  have hn : ‖K‖ < (1 / 16 : ℝ) := scaled_operator_norm_lt M t ht
  change ((1 / 16 : ℝ) • (1 : CMatrix Wire Wire) + K).PosDef
  exact matrix_identity_shift_posDef K hK hn

end OperatorPositivity

/-- The accepted inherited HS carrier, with its actual matrix realization. -/
def perturb (x : TangentEnergy.H) (t : ℝ) : CMatrix Wire Wire :=
  center + t • HS.toMatrix x

theorem perturb_trace (x : TangentEnergy.H) (hx : Matrix.trace (HS.toMatrix x) = 0) (t : ℝ) :
    Matrix.trace (perturb x t) = 4 := by
  rw [perturb, Matrix.trace_add, Matrix.trace_smul, hx, smul_zero, add_zero, center_trace]

theorem perturb_full_constraints (x : TangentEnergy.H) (hx : FullConstraints (HS.toMatrix x))
    (t : ℝ) : FullConstraints (perturb x t) := by
  simpa only [perturb, one_smul, TangentEnergy.complex_smul_real] using
    TangentEnergy.fullConstraints_linear 1 (t : ℂ) center (HS.toMatrix x) center_full_constraints hx

theorem perturb_projector_valid (x : TangentEnergy.H)
    (ht : Matrix.trace (HS.toMatrix x) = 0) (hc : FullConstraints (HS.toMatrix x))
    (t : ℝ) (hsmall : |t| ≤ opRadius (HS.toMatrix x)) : ProjectorValid (perturb x t) := by
  refine ⟨?_,perturb_trace x ht t,perturb_full_constraints x hc t⟩
  exact (perturb_operator_posDef (HS.toMatrix x) (HS.toMatrix_hermitian x) t hsmall).posSemidef

/-- All directions, including zero, have an actual positive two-sided parameter interval. -/
theorem two_sided_valid_interval (x : TangentEnergy.H)
    (ht : Matrix.trace (HS.toMatrix x) = 0) (hc : FullConstraints (HS.toMatrix x)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| ≤ ε → ProjectorValid (perturb x t) := by
  exact ⟨opRadius (HS.toMatrix x), opRadius_pos _, fun t h => perturb_projector_valid x ht hc t h⟩

theorem constraints_mem_difference_span (x : TangentEnergy.H)
    (ht : Matrix.trace (HS.toMatrix x) = 0) (hc : FullConstraints (HS.toMatrix x)) :
    x ∈ TangentEnergy.validProcessDifferenceSpan := by
  let ε := opRadius (HS.toMatrix x)
  have hε : 0 < ε := opRadius_pos _
  have hv : ProjectorValid (perturb x ε) :=
    perturb_projector_valid x ht hc ε (by simpa only [abs_of_pos hε] using (le_rfl : ε ≤ ε))
  have hd := TangentEnergy.difference_mem (perturb x ε) center hv center_projector_valid
  have he : TangentEnergy.validPoint (perturb x ε) hv -
      TangentEnergy.validPoint center center_projector_valid = ε • x := by
    apply HS.toMatrix_injective
    change (center + ε • HS.toMatrix x) - center = ε • HS.toMatrix x
    abel
  rw [he] at hd
  have hs := TangentEnergy.validProcessDifferenceSpan.smul_mem (ε⁻¹) hd
  simpa only [smul_smul, inv_mul_cancel₀ (ne_of_gt hε), one_smul] using hs

/-- Exact characterization on the same inherited real-HS carrier. -/
theorem mem_difference_span_iff (x : TangentEnergy.H) :
    x ∈ TangentEnergy.validProcessDifferenceSpan ↔
      Matrix.trace (HS.toMatrix x) = 0 ∧ FullConstraints (HS.toMatrix x) := by
  constructor
  · intro hx
    exact ⟨TangentEnergy.trace_zero ⟨x,hx⟩, TangentEnergy.full_constraints ⟨x,hx⟩⟩
  · rintro ⟨ht,hc⟩
    exact constraints_mem_difference_span x ht hc

theorem difference_span_eq_constraint_directions :
    (TangentEnergy.validProcessDifferenceSpan : Set TangentEnergy.H) =
      {x | Matrix.trace (HS.toMatrix x) = 0 ∧ FullConstraints (HS.toMatrix x)} :=
  Set.ext mem_difference_span_iff

theorem zero_direction_control (t : ℝ) : perturb 0 t = center := by
  have hz : HS.toMatrix (0 : TangentEnergy.H) = 0 := by
    ext i j
    rfl
  rw [perturb, hz, smul_zero, add_zero]

theorem zero_direction_valid (t : ℝ) : ProjectorValid (perturb 0 t) := by
  rw [zero_direction_control]
  exact center_projector_valid

end SixBirdsQGGR.Process.ValidProcessSpan

#print axioms SixBirdsQGGR.Process.ValidProcessSpan.center_projector_valid
#print axioms SixBirdsQGGR.Process.ValidProcessSpan.matrix_identity_shift_posDef
#print axioms SixBirdsQGGR.Process.ValidProcessSpan.perturb_operator_posDef
#print axioms SixBirdsQGGR.Process.ValidProcessSpan.two_sided_valid_interval
#print axioms SixBirdsQGGR.Process.ValidProcessSpan.constraints_mem_difference_span
#print axioms SixBirdsQGGR.Process.ValidProcessSpan.mem_difference_span_iff
#print axioms SixBirdsQGGR.Process.ValidProcessSpan.difference_span_eq_constraint_directions

set_option maxRecDepth 16384
set_option pp.fullNames true
set_option pp.universes true
open Lean in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `SixBirdsQGGR.Process.ValidProcessSpan do throwError "P991 unexpected main module {env.mainModule}"
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.Process.ValidProcessSpan.center, "DEFINITION"),
    (`SixBirdsQGGR.Process.ValidProcessSpan.wireAO_identity, "THEOREM"),
    (`SixBirdsQGGR.Process.ValidProcessSpan.wireBO_identity, "THEOREM"),
    (`SixBirdsQGGR.Process.ValidProcessSpan.wireA_identity, "THEOREM"),
    (`SixBirdsQGGR.Process.ValidProcessSpan.wireB_identity, "THEOREM"),
    (`SixBirdsQGGR.Process.ValidProcessSpan.wireF_identity, "THEOREM"),
    (`SixBirdsQGGR.Process.ValidProcessSpan.identity_full_constraints, "THEOREM"),
    (`SixBirdsQGGR.Process.ValidProcessSpan.center_full_constraints, "THEOREM"),
    (`SixBirdsQGGR.Process.ValidProcessSpan.center_trace, "THEOREM"),
    (`SixBirdsQGGR.Process.ValidProcessSpan.center_posDef, "THEOREM"),
    (`SixBirdsQGGR.Process.ValidProcessSpan.center_projector_valid, "THEOREM"),
    (`SixBirdsQGGR.Process.ValidProcessSpan.opRadius, "DEFINITION"),
    (`SixBirdsQGGR.Process.ValidProcessSpan.opRadius_pos, "THEOREM"),
    (`SixBirdsQGGR.Process.ValidProcessSpan.scaled_operator_norm_lt, "THEOREM"),
    (`SixBirdsQGGR.Process.ValidProcessSpan.matrix_identity_shift_posDef, "THEOREM"),
    (`SixBirdsQGGR.Process.ValidProcessSpan.perturb_operator_posDef, "THEOREM"),
    (`SixBirdsQGGR.Process.ValidProcessSpan.perturb, "DEFINITION"),
    (`SixBirdsQGGR.Process.ValidProcessSpan.perturb_trace, "THEOREM"),
    (`SixBirdsQGGR.Process.ValidProcessSpan.perturb_full_constraints, "THEOREM"),
    (`SixBirdsQGGR.Process.ValidProcessSpan.perturb_projector_valid, "THEOREM"),
    (`SixBirdsQGGR.Process.ValidProcessSpan.two_sided_valid_interval, "THEOREM"),
    (`SixBirdsQGGR.Process.ValidProcessSpan.constraints_mem_difference_span, "THEOREM"),
    (`SixBirdsQGGR.Process.ValidProcessSpan.mem_difference_span_iff, "THEOREM"),
    (`SixBirdsQGGR.Process.ValidProcessSpan.difference_span_eq_constraint_directions, "THEOREM"),
    (`SixBirdsQGGR.Process.ValidProcessSpan.zero_direction_control, "THEOREM"),
    (`SixBirdsQGGR.Process.ValidProcessSpan.zero_direction_valid, "THEOREM")]
  for (n, wanted) in inventory do
    let some info := env.checked.get.find? n | throwError "P991 missing {n}"
    let actual : String := match info with
      | .thmInfo _ => "THEOREM"
      | .defnInfo _ => "DEFINITION"
      | .inductInfo _ => "INDUCTIVE"
      | .ctorInfo _ => "CONSTRUCTOR"
      | _ => "OTHER"
    unless actual == wanted do throwError "P991 wrong kind {n}: {actual}, wanted {wanted}"
    if (env.getModuleIdxFor? n).isSome then throwError "P991 root imported rather than locally constructed {n}"
    if info.isUnsafe || info.isPartial then throwError "P991 unsafe/partial {n}"
    logInfo m!"P991_CHECKED_{actual} {n} : {info.type}"
  let roots := inventory.map Prod.fst
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "P991 missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "P991 unexpected axiom {n}"
  logInfo m!"P991_MAIN_MODULE:{env.mainModule}"
  logInfo m!"P991_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P991_AUDIT:{(Json.mkObj [("status",toJson "PASS"),("roots",toJson roots.size),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"

