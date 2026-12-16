import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Close
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2
open SixBirdsQGGR.Verdict.HeadlineShadowGDecision
open SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumContext
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

/-- The two Case 1b output rows cannot both point along the same third axis
of an orthogonal frame unless the tested input vanishes. This implication
holds at purity as well as for mixed biases. -/
theorem caseC_case1b_depth3_transverse_vanish
    (a₀ a₁ sx sy cx cy : ℝ)
    (hx : cx ^ 2 + sx ^ 2 = 1) (hy : cy ^ 2 + sy ^ 2 = 1)
    (hsx : 0 < sx) (hsy : 0 < sy) (ha : a₀ ≠ 0 ∨ a₁ ≠ 0)
    (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : ∀ x y : Fin 3 → ℝ, dot3 (R.mulVec x) (R.mulVec y) = dot3 x y)
    (v : Fin 3 → ℝ)
    (hv : v 2 * sx * sy + a₀ * v 1 * cx * sy - a₁ * v 0 * sx * cy = 0)
    (hRows : ∀ i : Fin 2, ∀ j : Fin 2,
      (R.mulVec (caseC_transverseRows a₀ a₁ sx sy cx cy v i)) (Fin.castSucc j) = 0) :
    v = 0 := by
  let w : Fin 3 → ℝ := ![a₀ * sy, a₁ * sx, 0]
  let z : Fin 3 → ℝ := ![0, 0, 1]
  obtain ⟨t, u, htu, hOrth⟩ : ∃ t u : ℝ, (t ≠ 0 ∨ u ≠ 0) ∧
      R.mulVec (t • w + u • z) 2 = 0 := by
    by_cases hw : R.mulVec w 2 = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simpa using hw⟩
    · refine ⟨R.mulVec z 2, -R.mulVec w 2, Or.inr (neg_ne_zero.mpr hw), ?_⟩
      simp [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_neg, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  refine caseC_case1b_transverse_tests_separate a₀ a₁ sx sy cx cy t u hx hy hsx hsy ha htu v hv ?_
  intro i
  have hEq : t • w + u • z = ![t * a₀ * sy, t * a₁ * sx, u] := by
    ext k
    rcases fin3_cases k with rfl | rfl | rfl <;>
      simp [w, z, Pi.add_apply, smul_eq_mul, mul_assoc]
  rw [← hEq, ← hR]
  have hp := hRows i 0
  have hq := hRows i 1
  change (R.mulVec (caseC_transverseRows a₀ a₁ sx sy cx cy v i)) 0 = 0 at hp
  change (R.mulVec (caseC_transverseRows a₀ a₁ sx sy cx cy v i)) 1 = 0 at hq
  simp [dot3, hp, hq, hOrth]


private def cartanTrace (dx dy : ℝ) (X : CMatrix (Qubit × Qubit) (Qubit × Qubit)) :
    CMatrix Qubit Qubit :=
  partialTraceM2 (kakCore dx dy 0 * X * (kakCore dx dy 0)ᴴ)

private theorem cartanTrace_add (dx dy : ℝ) (X Z : CMatrix (Qubit × Qubit) (Qubit × Qubit)) :
    cartanTrace dx dy (X + Z) = cartanTrace dx dy X + cartanTrace dx dy Z := by
  simp [cartanTrace, Matrix.mul_add, Matrix.add_mul, partialTraceM2_add]

private theorem cartanTrace_affine (dx dy : ℝ) (p w : Fin 3 → ℝ) :
    cartanTrace dx dy (((1 : CMatrix Qubit Qubit) + pauliVec p) ⊗ₖ pauliVec w) =
      pauliVec ((4 : ℝ) • (coreMatM dx dy 0 p).mulVec w) := by
  have h := kakCore_partialTraceM_pauliVec dx dy 0 p w
  simp only [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, partialTraceM2_smul,
    smul_smul] at h
  have h' := congrArg (fun M : CMatrix Qubit Qubit => (4 : ℂ) • M) h
  change _ = pauliVec ((4 : ℝ) • (coreMatM dx dy 0 p).mulVec w)
  rw [pauliVec_smul]
  norm_num [smul_smul, cartanTrace] at h' ⊢
  exact h'

private theorem cartanTrace_identity (dx dy : ℝ) (w : Fin 3 → ℝ) :
    cartanTrace dx dy ((1 : CMatrix Qubit Qubit) ⊗ₖ pauliVec w) =
      pauliVec ((4 : ℝ) • (coreMatM dx dy 0 0).mulVec w) := by
  simpa [pauliVec] using cartanTrace_affine dx dy 0 w

private theorem cartanTrace_traceless (dx dy : ℝ) (p w : Fin 3 → ℝ) :
    cartanTrace dx dy (pauliVec p ⊗ₖ pauliVec w) =
      pauliVec ((4 : ℝ) • (coreMatM dx dy 0 p).mulVec w - (4 : ℝ) • (coreMatM dx dy 0 0).mulVec w) := by
  have ht := cartanTrace_affine dx dy p w
  rw [Matrix.add_kronecker, cartanTrace_add, cartanTrace_identity] at ht
  have hSub : ∀ u v : Fin 3 → ℝ, pauliVec (u - v) = pauliVec u - pauliVec v := by
    intro u v
    rw [sub_eq_add_neg, sub_eq_add_neg, pauliVec_add, ← neg_one_smul ℝ v, pauliVec_smul]
    simp
  rw [hSub, ← ht]
  abel

private theorem cartanTrace_three_terms_transverse
    (dx dy : ℝ) (hSx : Real.sin (2 * dx) ≠ 0) (hSy : Real.sin (2 * dy) ≠ 0)
    (p q w₀ w₁ w₂ : Fin 3 → ℝ)
    (hTrace : cartanTrace dx dy
      ((1 : CMatrix Qubit Qubit) ⊗ₖ pauliVec w₀ + pauliVec p ⊗ₖ pauliVec w₁ +
        pauliVec q ⊗ₖ pauliVec w₂) = 0) :
    (p 2 • w₁ + q 2 • w₂) 0 = 0 ∧ (p 2 • w₁ + q 2 • w₂) 1 = 0 := by
  simp only [cartanTrace_add, cartanTrace_identity, cartanTrace_traceless, ← pauliVec_add] at hTrace
  have hzero : pauliVec 0 = 0 := by simp [pauliVec]
  rw [← hzero] at hTrace
  have ht := pauliVec_injective hTrace
  have h0 := congrFun ht 0
  have h1 := congrFun ht 1
  simp only [coreMatM, Matrix.mulVec, dotProduct, Fin.sum_univ_three, zero_mul, mul_zero,
    neg_zero, Real.sin_zero, Real.cos_zero,
    mul_one, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
    Matrix.of_apply, fin3_vec_0, fin3_vec_1, fin3_vec_2] at h0 h1
  simp only [smul_eq_mul] at h0 h1
  constructor
  · apply (mul_eq_zero.mp (show Real.sin (2 * dx) * ((p 2 • w₁ + q 2 • w₂) 0) = 0 by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination h1 / 2)).resolve_left hSx
  · apply (mul_eq_zero.mp (show Real.sin (2 * dy) * ((p 2 • w₁ + q 2 • w₂) 1) = 0 by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -h0 / 2)).resolve_left hSy

/-- In the KAK frame the final trace of the sandwich eliminates the third
components of both transported matter directions. The vectors `v₁` and
`v₂` are the two independent mediator rows from the first gate, expressed
in the middle gate's input frame. The scalar row can be arbitrary. -/
theorem caseC_case1b_sandwich_forces_matter_plane
    (a₀ a₁ sx sy cx cy dx dy : ℝ)
    (hx : cx ^ 2 + sx ^ 2 = 1) (hy : cy ^ 2 + sy ^ 2 = 1)
    (hsx : 0 < sx) (hsy : 0 < sy) (ha : a₀ ≠ 0 ∨ a₁ ≠ 0)
    (hdx : Real.sin (2 * dx) ≠ 0) (hdy : Real.sin (2 * dy) ≠ 0)
    (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : ∀ x y : Fin 3 → ℝ, dot3 (R.mulVec x) (R.mulVec y) = dot3 x y)
    (p q v₁ v₂ : Fin 3 → ℝ) (w₀ : Fin 2 → Fin 3 → ℝ)
    (hv₁ : v₁ 2 * sx * sy + a₀ * v₁ 1 * cx * sy - a₁ * v₁ 0 * sx * cy = 0)
    (hv₂ : v₂ 2 * sx * sy + a₀ * v₂ 1 * cx * sy - a₁ * v₂ 0 * sx * cy = 0)
    (hInd : ∀ α β : ℝ, α • v₁ + β • v₂ = 0 → α = 0 ∧ β = 0)
    (hTrace : ∀ i : Fin 2, cartanTrace dx dy
      ((1 : CMatrix Qubit Qubit) ⊗ₖ pauliVec (w₀ i) +
        pauliVec p ⊗ₖ pauliVec (R.mulVec (caseC_transverseRows a₀ a₁ sx sy cx cy v₁ i)) +
        pauliVec q ⊗ₖ pauliVec (R.mulVec (caseC_transverseRows a₀ a₁ sx sy cx cy v₂ i))) = 0) :
    p 2 = 0 ∧ q 2 = 0 := by
  let v := p 2 • v₁ + q 2 • v₂
  have hv : v 2 * sx * sy + a₀ * v 1 * cx * sy - a₁ * v 0 * sx * cy = 0 := by
    simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination p 2 * hv₁ + q 2 * hv₂
  refine hInd _ _ (caseC_case1b_depth3_transverse_vanish _ _ _ _ _ _ hx hy hsx hsy ha R hR v hv ?_)
  intro i j
  have hlinear :
      caseC_transverseRows a₀ a₁ sx sy cx cy v i =
        p 2 • caseC_transverseRows a₀ a₁ sx sy cx cy v₁ i +
        q 2 • caseC_transverseRows a₀ a₁ sx sy cx cy v₂ i := by
    ext k
    rcases fin2_cases i with rfl | rfl <;> rcases fin3_cases k with rfl | rfl | rfl <;>
      simp only [caseC_transverseRows, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        fin2_vec_0, fin2_vec_1, fin3_vec_0, fin3_vec_1, fin3_vec_2] <;> ring
  rw [hlinear, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  have ht := cartanTrace_three_terms_transverse dx dy hdx hdy p q (w₀ i) _ _ (hTrace i)
  rcases fin2_cases j with rfl | rfl
  · exact ht.1
  · exact ht.2


private def scalarRow (cx cy : ℝ) (a v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![v 0 * Real.cos (2 * cy) - a 1 * v 2 * Real.sin (2 * cy),
    v 1 * Real.cos (2 * cx) + a 0 * v 2 * Real.sin (2 * cx),
    v 2 * Real.cos (2 * cx) * Real.cos (2 * cy) -
      a 0 * v 1 * Real.sin (2 * cx) * Real.cos (2 * cy) +
      a 1 * v 0 * Real.cos (2 * cx) * Real.sin (2 * cy)]

private def outputRow (cx cy : ℝ) (a v : Fin 3 → ℝ) (i : Fin 2) : Fin 3 → ℝ :=
  caseC_transverseRows (a 0) (a 1) (Real.sin (2 * cx)) (Real.sin (2 * cy))
    (Real.cos (2 * cx)) (Real.cos (2 * cy)) v i

private def traceKernelLaw (cx cy : ℝ) (a v : Fin 3 → ℝ) : Prop :=
  v 2 * Real.sin (2 * cx) * Real.sin (2 * cy) +
    a 0 * v 1 * Real.cos (2 * cx) * Real.sin (2 * cy) -
    a 1 * v 0 * Real.sin (2 * cx) * Real.cos (2 * cy) = 0

private def middleCore (cx cy : ℝ) (V : CMatrix Qubit Qubit) :
    CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
  ((1 : CMatrix Qubit Qubit) ⊗ₖ V) * kakCore cx cy 0

private theorem middleCore_conj (cx cy : ℝ) (V : CMatrix Qubit Qubit)
    (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1) (a v : Fin 3 → ℝ)
    (ha : a 2 = 0) (hv : traceKernelLaw cx cy a v) :
    middleCore cx cy V *
        (((1 : CMatrix Qubit Qubit) + pauliVec a) ⊗ₖ pauliVec v) * (middleCore cx cy V)ᴴ =
      (1 : CMatrix Qubit Qubit) ⊗ₖ pauliVec ((blochRot V).mulVec (scalarRow cx cy a v)) +
      pauliX ⊗ₖ pauliVec ((blochRot V).mulVec (outputRow cx cy a v 0)) +
      pauliY ⊗ₖ pauliVec ((blochRot V).mulVec (outputRow cx cy a v 1)) := by
  have h := kakCore_0_conj_rho_m cx cy a v ha hv
  change kakCore cx cy 0 *
      (((1 : CMatrix Qubit Qubit) + pauliVec a) ⊗ₖ pauliVec v) * (kakCore cx cy 0)ᴴ =
    (1 : CMatrix Qubit Qubit) ⊗ₖ pauliVec (scalarRow cx cy a v) +
      pauliX ⊗ₖ pauliVec (outputRow cx cy a v 0) +
      pauliY ⊗ₖ pauliVec (outputRow cx cy a v 1) at h
  calc
    _ = ((1 : CMatrix Qubit Qubit) ⊗ₖ V) *
        (kakCore cx cy 0 * ((1 + pauliVec a) ⊗ₖ pauliVec v) * (kakCore cx cy 0)ᴴ) *
        ((1 : CMatrix Qubit Qubit) ⊗ₖ V)ᴴ := by
      simp only [middleCore, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by
      rw [h]
      simp only [kronecker_conjTranspose, Matrix.conjTranspose_one, Matrix.mul_add, Matrix.add_mul,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, conj_pauliVec_eq_blochRot V hV]

private theorem trace_normalized_middle (cx cy dx dy : ℝ) (V : CMatrix Qubit Qubit)
    (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1) (a v : Fin 3 → ℝ)
    (ha : a 2 = 0) (hv : traceKernelLaw cx cy a v) (P : CMatrix Qubit Qubit) :
    let W := localLiftB (kakCore dx dy 0) * localLiftA (middleCore cx cy V)
    let R := blochRot V
    partialTraceRight (W * (((1 + pauliVec a) ⊗ₖ P) ⊗ₖ pauliVec v) * Wᴴ) =
      (1 : CMatrix Qubit Qubit) ⊗ₖ cartanTrace dx dy (P ⊗ₖ pauliVec (R.mulVec (scalarRow cx cy a v))) +
      pauliX ⊗ₖ cartanTrace dx dy (P ⊗ₖ pauliVec (R.mulVec (outputRow cx cy a v 0))) +
      pauliY ⊗ₖ cartanTrace dx dy (P ⊗ₖ pauliVec (R.mulVec (outputRow cx cy a v 1))) := by
  intro W R
  have hcon :
      localLiftA (middleCore cx cy V) * (((1 + pauliVec a) ⊗ₖ P) ⊗ₖ pauliVec v) *
          (localLiftA (middleCore cx cy V))ᴴ =
        embedAM P (middleCore cx cy V * ((1 + pauliVec a) ⊗ₖ pauliVec v) * (middleCore cx cy V)ᴴ) := by
    rw [← embedAM_kronecker, localLiftA_conj_embedAM]
  rw [middleCore_conj cx cy V hV a v ha hv] at hcon
  have he :
      W * (((1 + pauliVec a) ⊗ₖ P) ⊗ₖ pauliVec v) * Wᴴ =
        localLiftB (kakCore dx dy 0) *
          (localLiftA (middleCore cx cy V) * (((1 + pauliVec a) ⊗ₖ P) ⊗ₖ pauliVec v) *
            (localLiftA (middleCore cx cy V))ᴴ) * (localLiftB (kakCore dx dy 0))ᴴ := by
    simp only [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [he, hcon]
  simp only [embedAM_add, embedAM_kronecker, Matrix.mul_add, Matrix.add_mul, partialTraceRight_add_qubit,
    partialTraceRight_localLiftB_kron, cartanTrace, R]

private theorem transverseTensorCoeffs_eq_zero (R₀ R₁ R₂ : CMatrix Qubit Qubit)
    (h : (1 : CMatrix Qubit Qubit) ⊗ₖ R₀ + pauliX ⊗ₖ R₁ + pauliY ⊗ₖ R₂ = 0) :
    R₁ = 0 ∧ R₂ = 0 := by
  have hoff (x y : Qubit) : R₁ x y = 0 ∧ R₂ x y = 0 := by
    have hx := congrFun (congrFun h (0, x)) (1, y)
    have hy := congrFun (congrFun h (1, x)) (0, y)
    simp [pauliX, pauliY, Matrix.kroneckerMap_apply] at hx hy
    constructor
    · linear_combination (hx + hy) / 2
    · have hSub : (-2 * Complex.I) * R₂ x y = 0 := by linear_combination hx - hy
      exact (mul_eq_zero.mp hSub).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  exact ⟨by ext x y; exact (hoff x y).1, by ext x y; exact (hoff x y).2⟩

/-- For the normalized Case C sandwich, annihilation of the full partial trace
forces both final matter directions into the transverse plane. The hypothesis
on the two rows is the linear independence supplied by the first Case C gate. -/
theorem caseC_case1b_normalized_sandwich_lock
    (cx cy dx dy : ℝ)
    (hcy : 0 < cy) (hxy : cy ≤ cx) (hcx : cx ≤ Real.pi / 4)
    (hdx : Real.sin (2 * dx) ≠ 0) (hdy : Real.sin (2 * dy) ≠ 0)
    (V : CMatrix Qubit Qubit) (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1)
    (a p q v₀ v₁ v₂ : Fin 3 → ℝ)
    (ha₂ : a 2 = 0) (ha : a 0 ≠ 0 ∨ a 1 ≠ 0)
    (hv₀ : traceKernelLaw cx cy a v₀) (hv₁ : traceKernelLaw cx cy a v₁) (hv₂ : traceKernelLaw cx cy a v₂)
    (hInd : ∀ α β : ℝ, α • v₁ + β • v₂ = 0 → α = 0 ∧ β = 0)
    (hAnn :
      let W := localLiftB (kakCore dx dy 0) * localLiftA (middleCore cx cy V)
      let F : CMatrix Qubit Qubit := 1 + pauliVec a
      partialTraceRight (W * ((F ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ pauliVec v₀ +
        (F ⊗ₖ pauliVec p) ⊗ₖ pauliVec v₁ + (F ⊗ₖ pauliVec q) ⊗ₖ pauliVec v₂) * Wᴴ) = 0) :
    p 2 = 0 ∧ q 2 = 0 := by
  let R := blochRot V
  have hsx : 0 < Real.sin (2 * cx) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hsy : 0 < Real.sin (2 * cy) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  refine caseC_case1b_sandwich_forces_matter_plane _ _ _ _ _ _ dx dy
    (Real.cos_sq_add_sin_sq _) (Real.cos_sq_add_sin_sq _) hsx hsy ha hdx hdy R (blochRot_dot V hV)
    p q v₁ v₂ (fun i => R.mulVec (outputRow cx cy a v₀ i)) hv₁ hv₂ hInd ?_
  let F := fun (P : CMatrix Qubit Qubit) v => cartanTrace dx dy (P ⊗ₖ pauliVec (R.mulVec v))
  let A := fun i =>
    F 1 (outputRow cx cy a v₀ i) + F (pauliVec p) (outputRow cx cy a v₁ i) +
      F (pauliVec q) (outputRow cx cy a v₂ i)
  let A₀ := F 1 (scalarRow cx cy a v₀) + F (pauliVec p) (scalarRow cx cy a v₁) +
    F (pauliVec q) (scalarRow cx cy a v₂)
  dsimp only at hAnn
  simp only [Matrix.mul_add, Matrix.add_mul, partialTraceRight_add_qubit,
    trace_normalized_middle cx cy dx dy V hV a v₀ ha₂ hv₀,
    trace_normalized_middle cx cy dx dy V hV a v₁ ha₂ hv₁,
    trace_normalized_middle cx cy dx dy V hV a v₂ ha₂ hv₂] at hAnn
  have hSplit : (1 : CMatrix Qubit Qubit) ⊗ₖ A₀ + pauliX ⊗ₖ A 0 + pauliY ⊗ₖ A 1 = 0 := by
    dsimp only [A₀, A, F, R]
    simp only [Matrix.kronecker_add]
    convert hAnn using 1; abel
  obtain ⟨hx, hy⟩ := transverseTensorCoeffs_eq_zero _ _ _ hSplit
  intro i
  simp only [cartanTrace_add]
  change A i = 0
  rcases fin2_cases i with rfl | rfl
  · exact hx
  · exact hy


private theorem localCircuit_mem_quantumContext {B : Type}
    [Fintype B] [DecidableEq B] [Nonempty B] (ctx : QuantumContext B)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G) :
    localCircuit word ∈ ctx.G := by
  induction word with
  | nil => exact ctx.hG_one
  | cons l s ih =>
    exact ctx.hG_mul _ (ih fun k hk => hWord k (List.mem_cons_of_mem _ hk)) _ (hWord l List.mem_cons_self)

/-- Each legal component-permuting word inherits the literal shadow
annihilation equation on its two-dimensional input fiber. The same
embeddings give the equality of outputs for every supported input. -/
theorem localCircuit_pair_component_shadow_annihilation
    {B ι : Type} [Fintype B] [DecidableEq B] [Nonempty B] [DecidableEq ι]
    (ctx : QuantumContext B) (comp : Qubit × B → ι) (c : ι)
    (hPair : Fintype.card {i : Qubit × B // comp i = c} = 2)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hMono : ∀ l ∈ word, IsComponentMonomial comp l.toMatrix) :
    ∃ (d : ι) (eIn eOut : Qubit ↪ Qubit × B),
      (∀ j, j ∈ Set.range eIn ↔ comp j = c) ∧
      (∀ j, j ∈ Set.range eOut ↔ comp j = d) ∧
      let W₂ : CMatrix (Whole Qubit) (Whole Qubit) :=
        fun p q => localCircuit word (p.1, eOut p.2) (q.1, eIn q.2)
      (W₂ᴴ * W₂ = 1 ∧ W₂ * W₂ᴴ = 1) ∧
      ∀ X : CMatrix (Qubit × B) (Qubit × B),
        (∀ i j, comp i ≠ c ∨ comp j ≠ c → X i j = 0) →
        (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ X) * (localCircuit word)ᴴ) =
          partialTraceRight (W₂ * (ctx.ω.matrix ⊗ₖ X.submatrix eIn eIn) * W₂ᴴ)) ∧
        (InQuantumShadowKernel ctx.ω.matrix ctx.T X →
          partialTraceRight (W₂ * (ctx.ω.matrix ⊗ₖ X.submatrix eIn eIn) * W₂ᴴ) = 0) := by
  have hmem := localCircuit_mem_quantumContext ctx word hWord
  obtain ⟨d, eIn, eOut, hIn, hOut, _, hU, hret⟩ :=
    localCircuit_pair_component_return ctx comp c hPair word hWord hMono
  refine ⟨d, eIn, eOut, hIn, hOut, hU, fun X hSupp => ⟨hret X hSupp, ?_⟩⟩
  intro hX
  rw [← hret X hSupp]
  exact (ctx.hAnn _ hmem X hX).1


/-- The determinant of the two diagonal spectator coefficients in
`omegaDiag a b c` separates the identity and Pauli-Z trace tests. This
applies to both canonical cases 2a and 2b. -/
theorem caseC_diagonal_depth1_trace_tests
    (a b c : ℝ) (hc : c ≠ a * b)
    (g : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hAnn : partialTraceRight
      (localLiftA g * (omegaDiag a b c ⊗ₖ pauliY) * (localLiftA g)ᴴ) = 0) :
    partialTraceM2 (g * ((1 : CMatrix Qubit Qubit) ⊗ₖ pauliY) * gᴴ) = 0 ∧
      partialTraceM2 (g * (pauliZ ⊗ₖ pauliY) * gᴴ) = 0 := by
  let U := partialTraceM2 (g * ((1 : CMatrix Qubit Qubit) ⊗ₖ pauliY) * gᴴ)
  let V := partialTraceM2 (g * (pauliZ ⊗ₖ pauliY) * gᴴ)
  have hExpand : partialTraceRight
      (localLiftA g * (omegaDiag a b c ⊗ₖ pauliY) * (localLiftA g)ᴴ) =
      (4 : ℂ)⁻¹ • (U ⊗ₖ (1 : CMatrix Qubit Qubit) +
        (a : ℂ) • (V ⊗ₖ (1 : CMatrix Qubit Qubit)) +
        (b : ℂ) • (U ⊗ₖ pauliZ) + (c : ℂ) • (V ⊗ₖ pauliZ)) := by
    simp only [omegaDiag, Matrix.smul_kronecker, Matrix.add_kronecker, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, partialTraceRight_smul_qubit,
      partialTraceRight_add_qubit,
      ← embedAM_kronecker, localLiftA_conj_embedAM, partialTraceRight_embedAM, U, V]
  rw [hExpand] at hAnn
  have h := (smul_eq_zero.mp hAnn).resolve_left (by norm_num)
  have hCoeff : ∀ i j : Qubit, U i j = 0 ∧ V i j = 0 := by
    intro i j
    have h00 := congrFun (congrFun h (i, 0)) (j, 0)
    have h11 := congrFun (congrFun h (i, 1)) (j, 1)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
      Matrix.zero_apply] at h00 h11
    have hReal : (c : ℂ) - (a : ℂ) * (b : ℂ) ≠ 0 := by
      exact_mod_cast (sub_ne_zero.mpr hc)
    have hV : ((c : ℂ) - (a : ℂ) * (b : ℂ)) * V i j = 0 := by
      simp [pauliZ] at h00 h11
      linear_combination ((1 - (b : ℂ)) * h00 - (1 + (b : ℂ)) * h11) / 2
    have hVz := (mul_eq_zero.mp hV).resolve_left hReal
    refine ⟨?_, hVz⟩
    simp [hVz, pauliZ] at h00 h11
    linear_combination (h00 + h11) / 2
  exact ⟨by ext i j; exact (hCoeff i j).1, by ext i j; exact (hCoeff i j).2⟩


private def cartanGate (θ cx cy cz : ℝ) (UA UM VA VM : CMatrix Qubit Qubit) :
    CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
  Complex.exp (Complex.I * (θ : ℂ)) • ((UA ⊗ₖ UM) * kakCore cx cy cz * (VA ⊗ₖ VM))

private theorem diagonal_depth1_lock
    (a b c θ cx cy cz : ℝ) (hc : c ≠ a * b)
    (UA UM VA VM : CMatrix Qubit Qubit)
    (hUA : UAᴴ * UA = 1 ∧ UA * UAᴴ = 1) (hUM : UMᴴ * UM = 1 ∧ UM * UMᴴ = 1)
    (hVA : VAᴴ * VA = 1 ∧ VA * VAᴴ = 1) (hVM : VMᴴ * VM = 1 ∧ VM * VMᴴ = 1)
    (hzy : |cz| ≤ cy) (hy : 0 < cy) (hyx : cy ≤ cx) (hx : cx ≤ Real.pi / 4)
    (hAnn : let g := cartanGate θ cx cy cz UA UM VA VM
      partialTraceRight (localLiftA g * (omegaDiag a b c ⊗ₖ pauliY) * (localLiftA g)ᴴ) = 0) :
    let z := (blochRot VA).mulVec ![0, 0, 1]
    let m := (blochRot VM).mulVec ![0, 1, 0]
    cz = 0 ∧ z 2 = 0 ∧ m 2 = 0 ∧
      z 0 * Real.cos (2 * cx) * Real.sin (2 * cy) * m 1 =
        z 1 * Real.sin (2 * cx) * Real.cos (2 * cy) * m 0 := by
  let g := cartanGate θ cx cy cz UA UM VA VM
  obtain ⟨hI, hZ⟩ := caseC_diagonal_depth1_trace_tests a b c hc g hAnn
  have h0 : partialTraceM2 (g * ((((2 : ℂ)⁻¹) • (1 : CMatrix Qubit Qubit)) ⊗ₖ pauliY) * gᴴ) = 0 := by
    simp only [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, partialTraceM2_smul, hI, smul_zero]
  have h1 : partialTraceM2 (g * ((((2 : ℂ)⁻¹) • ((1 : CMatrix Qubit Qubit) + pauliZ)) ⊗ₖ pauliY) * gᴴ) = 0 := by
    simp only [Matrix.smul_kronecker, Matrix.add_kronecker, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_add, Matrix.add_mul, partialTraceM2_smul, partialTraceM2_add, hI, hZ, add_zero, smul_zero]
  have hY : pauliVec ![0, 1, 0] = pauliY := by simp [pauliVec]
  have hZ' : pauliVec ![0, 0, 1] = pauliZ := by simp [pauliVec]
  exact caseC_depth1_dual θ cx cy cz UA UM VA VM hUA hUM hVA hVM hzy hy hyx hx
    ![0, 0, 1] ![0, 1, 0] (by simp [normSq3, dot3])
    (by rwa [hY]) (by rwa [hY, hZ'])

/-- The two individual depth-two annihilations hold for the original
diagonal input in cases 2a and 2b, including zero bias on either site.
The direction from the correlation row is nonzero even at maximal angles. -/
theorem caseC_diagonal_depth2_trace_tests
    (a b c θ cx cy cz : ℝ) (hc : c ≠ a * b)
    (UA UM VA VM : CMatrix Qubit Qubit)
    (hUA : UAᴴ * UA = 1 ∧ UA * UAᴴ = 1) (hUM : UMᴴ * UM = 1 ∧ UM * UMᴴ = 1)
    (hVA : VAᴴ * VA = 1 ∧ VA * VAᴴ = 1) (hVM : VMᴴ * VM = 1 ∧ VM * VMᴴ = 1)
    (hzy : |cz| ≤ cy) (hy : 0 < cy) (hyx : cy ≤ cx) (hx : cx ≤ Real.pi / 4)
    (h : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hAnnG :
      let g := Complex.exp (Complex.I * (θ : ℂ)) • ((UA ⊗ₖ UM) * kakCore cx cy cz * (VA ⊗ₖ VM))
      partialTraceRight (localLiftA g * (omegaDiag a b c ⊗ₖ pauliY) * (localLiftA g)ᴴ) = 0)
    (hAnnHG :
      let g := Complex.exp (Complex.I * (θ : ℂ)) • ((UA ⊗ₖ UM) * kakCore cx cy cz * (VA ⊗ₖ VM))
      let W := localLiftB h * localLiftA g
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0) :
    let z := (blochRot VA).mulVec ![0, 0, 1]
    let u := (blochRot UM).mulVec ![0, 0, 1]
    let v := (blochRot UM).mulVec ![z 0 * Real.sin (2 * cy), z 1 * Real.sin (2 * cx), 0]
    cz = 0 ∧
    partialTraceM2 (h * (((1 : CMatrix Qubit Qubit) + (b : ℂ) • pauliZ) ⊗ₖ pauliVec u) * hᴴ) = 0 ∧
    partialTraceM2 (h * (((a : ℂ) • (1 : CMatrix Qubit Qubit) + (c : ℂ) • pauliZ) ⊗ₖ pauliVec v) * hᴴ) = 0 ∧
    Real.sin (2 * cy) ^ 2 ≤ normSq3 v ∧ dot3 v u = 0 := by
  obtain ⟨hcz, hz, hm, hl⟩ :=
    diagonal_depth1_lock a b c θ cx cy cz hc UA UM VA VM hUA hUM hVA hVM hzy hy hyx hx hAnnG
  subst cz
  let BI : CMatrix Qubit Qubit := 1 + (b : ℂ) • pauliZ
  let BZ : CMatrix Qubit Qubit := (a : ℂ) • (1 : CMatrix Qubit Qubit) + (c : ℂ) • pauliZ
  have hEq : omegaDiag a b c =
      (4 : ℂ)⁻¹ • ((1 : CMatrix Qubit Qubit) ⊗ₖ BI + pauliZ ⊗ₖ BZ) := by
    simp only [omegaDiag, BI, BZ, Matrix.kronecker_add, Matrix.kronecker_smul]
    congr 1
    abel
  dsimp only at hAnnHG
  rw [hEq, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, partialTraceRight_smul_qubit] at hAnnHG
  have hAnn := (smul_eq_zero.mp hAnnHG).resolve_left (by norm_num)
  have hY : pauliVec ![0, 1, 0] = pauliY := by simp [pauliVec]
  have hZ : pauliVec ![0, 0, 1] = pauliZ := by simp [pauliVec]
  obtain ⟨hu, hv, _, hnorm, horth⟩ :=
    caseC_extract_u3_and_wB θ cx cy UA UM VA VM hUA hUM hVA hVM hy hyx hx
      ![0, 0, 1] ![0, 1, 0] (by simp [normSq3, dot3]) (by simp [normSq3, dot3]) hz hm hl
      BI BZ h (by rwa [hY, hZ])
  exact ⟨rfl, hu, hv, hnorm, horth⟩


/-- The signed axial-core equations force all four Cartan cosines to
vanish. The argument uses positivity of the two biases and works at
the pure endpoint `a = b = 1`. -/
theorem caseC_case1b_axial_cosines_eq_zero
    (a b Sx Tx Cx Dx Cy Dy c s : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hSx : 0 < Sx) (hTx : 0 < Tx)
    (hCx : 0 ≤ Cx) (hDx : 0 ≤ Dx) (hcirc : c ^ 2 + s ^ 2 = 1)
    (hHG : Tx * s + b * Dx * c = 0) (hGH : Sx * s - a * Cx * c = 0)
    (hDepth3 : Cx = 0 → Dx = 0 → s = 0 →
      Dy * Sx * Tx * a * c = 0 ∧ Cy * Sx * Tx * b * c = 0) :
    Cx = 0 ∧ Dx = 0 ∧ s = 0 ∧ Dy = 0 ∧ Cy = 0 := by
  have hcn : c ≠ 0 := by
    intro he
    have hs : Tx * s = 0 := by simpa [he] using hHG
    have hsz := (mul_eq_zero.mp hs).resolve_left hTx.ne'
    rw [he, hsz] at hcirc
    norm_num at hcirc
  have hsum : (Sx * b * Dx + Tx * a * Cx) * c = 0 := by
    linear_combination Sx * hHG - Tx * hGH
  have heq := (mul_eq_zero.mp hsum).resolve_right hcn
  have hSxb : 0 < Sx * b := mul_pos hSx hb
  have hTxa : 0 < Tx * a := mul_pos hTx ha
  obtain ⟨hd, hg⟩ := (add_eq_zero_iff_of_nonneg
    (mul_nonneg hSxb.le hDx) (mul_nonneg hTxa.le hCx)).mp heq
  have hd0 := (mul_eq_zero.mp hd).resolve_left hSxb.ne'
  have hg0 := (mul_eq_zero.mp hg).resolve_left hTxa.ne'
  have hsz : s = 0 := (mul_eq_zero.mp (show Tx * s = 0 by simpa [hd0] using hHG)).resolve_left hTx.ne'
  obtain ⟨hh, hf⟩ := hDepth3 hg0 hd0 hsz
  have hqa : Sx * Tx * a * c ≠ 0 := mul_ne_zero (mul_pos (mul_pos hSx hTx) ha).ne' hcn
  have hqb : Sx * Tx * b * c ≠ 0 := mul_ne_zero (mul_pos (mul_pos hSx hTx) hb).ne' hcn
  exact ⟨hg0, hd0, hsz,
    (mul_eq_zero.mp (show Dy * (Sx * Tx * a * c) = 0 by simpa only [mul_assoc] using hh)).resolve_right hqa,
    (mul_eq_zero.mp (show Cy * (Sx * Tx * b * c) = 0 by simpa only [mul_assoc] using hf)).resolve_right hqb⟩


/-- A polynomial for testing the signed axial depth-four conditions. -/
def case1bSignedDepthFour (u v t : ℝ) : ℝ :=
  (u - 1) * ((4 * v ^ 3 - 2 * v ^ 2 - 3 * v + 1) * t + 4 * v ^ 3 - 2 * v ^ 2) +
    u * v - u + v

private theorem case1bSignedDepthFour_same
    (u t : ℝ) (hu : u < 1) (hu₀ : u ≠ 0)
    (ht : 0 < t) (htU : t * (1 - u ^ 2) ≤ u ^ 2)
    (hU : case1bSignedDepthFour u u t = 0) : False := by
  let q := 4 * u ^ 2 + 2 * u - 1
  let r := 4 * u ^ 2 - 6 * u + 3
  have hEq : t * (u - 1) ^ 2 * q + u ^ 2 * r = 0 := by
    dsimp [case1bSignedDepthFour] at hU
    dsimp only [q, r]
    linear_combination hU
  have hr : 0 < r := by
    dsimp only [r]
    nlinarith only [sq_nonneg (u - 3 / 4)]
  have hSq := sq_pos_of_ne_zero hu₀
  have hq : q < 0 := by
    by_contra! hq
    have h₂ := mul_nonneg (mul_nonneg ht.le (sq_nonneg (u - 1))) hq
    have h₃ := mul_pos hSq hr
    linarith
  have hR : (1 - u) * q * (t * (1 - u ^ 2) - u ^ 2) + 2 * u ^ 2 = 0 := by
    dsimp only [q, r] at hEq ⊢
    linear_combination (u + 1) * hEq
  have hPos := mul_nonneg_of_nonpos_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu.le) hq.le)
    (sub_nonpos.mpr htU)
  linarith

private theorem case1bSignedDepthFour_sum_equation (u v t : ℝ)
    (hSum : 2 * u + 2 * v + 1 = 0) (hU : case1bSignedDepthFour u v t = 0) :
    (2 * u + 3) * (4 * u ^ 2 + 2 * u - 1) * (t * (1 - u ^ 2) - u ^ 2) = -(2 * u + 1) ^ 2 := by
  have hv : v = -1 / 2 - u := by linarith
  rw [hv, case1bSignedDepthFour] at hU
  linear_combination 2 * (u + 1) * hU

private theorem case1bSignedDepthFour_sum_no_positive (u v t : ℝ)
    (hu : 0 < u) (hu' : u < 1 / 2)
    (ht : 0 < t) (htU : t * (1 - u ^ 2) ≤ u ^ 2)
    (hSum : 2 * u + 2 * v + 1 = 0) (hU : case1bSignedDepthFour u v t = 0) : False := by
  let q := 4 * u ^ 2 + 2 * u - 1
  let d := t * (1 - u ^ 2) - u ^ 2
  have hEq : (2 * u + 3) * q * d = -(2 * u + 1) ^ 2 :=
    case1bSignedDepthFour_sum_equation u v t hSum hU
  have hp : 0 < 2 * u + 3 := by positivity
  have hq : 0 < q := by
    by_contra! hq
    have he := mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hp.le hq)
      (sub_nonpos.mpr htU : d ≤ 0)
    have hf : 0 < (2 * u + 1) ^ 2 := sq_pos_of_pos (by positivity)
    linarith
  have huSq : u ^ 2 < 1 / 4 := by nlinarith only [mul_pos hu (sub_pos.mpr hu')]
  have hqLt : q < 1 := by dsimp only [q]; linarith
  have hUpper : (2 * u + 3) * q * u ^ 2 < 1 := by
    calc
      _ < 4 * q * u ^ 2 :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hq) (sq_pos_of_pos hu)
      _ < 4 * 1 * u ^ 2 :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hqLt (by norm_num)) (sq_pos_of_pos hu)
      _ < 1 := by linarith
  have hPos : 0 ≤ (2 * u + 3) * q * (t * (1 - u ^ 2)) :=
    mul_nonneg (mul_pos hp hq).le (mul_nonneg ht.le (by linarith))
  have hLower : -(1 : ℝ) < (2 * u + 3) * q * d := by
    dsimp only [d]
    rw [mul_sub]
    linarith
  have hNeg : -(2 * u + 1) ^ 2 < -(1 : ℝ) := by nlinarith only [hu, sq_nonneg u]
  linarith

/-- The two signed axial polynomial equations exclude simultaneous nonzero
primary cosines under the tilt bounds imposed by the biases. -/
theorem case1b_signed_axial_depth_four_no_survivor (u v t : ℝ)
    (hu : -1 < u) (hu' : u < 1 / 2) (hu₀ : u ≠ 0)
    (hv : -1 < v) (hv' : v < 1 / 2) (hv₀ : v ≠ 0)
    (ht : 0 < t) (htU : t * (1 - u ^ 2) ≤ u ^ 2) (htV : t * (1 - v ^ 2) ≤ v ^ 2)
    (hU : case1bSignedDepthFour u v t = 0) (hV : case1bSignedDepthFour v u t = 0) : False := by
  have hProd : -2 * (u - 1) * (2 * u - 1) * (v - 1) * (2 * v - 1) *
      ((u - v) * (2 * u + 2 * v + 1)) = 0 := by
    dsimp [case1bSignedDepthFour] at hU hV
    linear_combination (u - 1) * (4 * v ^ 3 - 2 * v ^ 2 - 3 * v + 1) * hV -
      (v - 1) * (4 * u ^ 3 - 2 * u ^ 2 - 3 * u + 1) * hU
  have hNonzero : -2 * (u - 1) * (2 * u - 1) * (v - 1) * (2 * v - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (by linarith)) (by linarith)) (by linarith)) (by linarith)
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_left hNonzero) with hEq | hSum
  · obtain rfl := sub_eq_zero.mp hEq
    exact case1bSignedDepthFour_same u t (by linarith) hu₀ ht htU hU
  · by_cases huPos : 0 < u
    · exact case1bSignedDepthFour_sum_no_positive u v t huPos hu' ht htU hSum hU
    by_cases hvPos : 0 < v
    · exact case1bSignedDepthFour_sum_no_positive v u t hvPos hv' ht htV (by linarith) hV
    have huLo : 0 ≤ u + 1 / 2 := by linarith
    have hq : 4 * u ^ 2 + 2 * u - 1 ≤ 0 := by
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg (not_lt.mp huPos) huLo]
    have hLeft := mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 2 * u + 3) hq) (sub_nonpos.mpr htU)
    have hRight : 0 < (2 * u + 1) ^ 2 := by
      apply sq_pos_of_ne_zero
      intro h
      exact hv₀ (by linarith)
    linarith [case1bSignedDepthFour_sum_equation u v t hSum hU]

private structure TwoAngleKak where
  θ : ℝ
  cx : ℝ
  cy : ℝ
  UA : CMatrix Qubit Qubit
  UM : CMatrix Qubit Qubit
  VA : CMatrix Qubit Qubit
  VM : CMatrix Qubit Qubit
  uA : UAᴴ * UA = 1 ∧ UA * UAᴴ = 1
  uM : UMᴴ * UM = 1 ∧ UM * UMᴴ = 1
  vA : VAᴴ * VA = 1 ∧ VA * VAᴴ = 1
  vM : VMᴴ * VM = 1 ∧ VM * VMᴴ = 1
  cy_pos : 0 < cy
  cy_le : cy ≤ cx
  cx_le : cx ≤ Real.pi / 4

private def TwoAngleKak.gate (F : TwoAngleKak) : CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
  cartanGate F.θ F.cx F.cy 0 F.UA F.UM F.VA F.VM

private theorem cartanGate_conj_0 (θ cx cy : ℝ)
    (UA UM VA VM A M : CMatrix Qubit Qubit) :
    cartanGate θ cx cy 0 UA UM VA VM * (A ⊗ₖ M) * (cartanGate θ cx cy 0 UA UM VA VM)ᴴ =
      (UA ⊗ₖ UM) *
        (kakCore cx cy 0 * ((VA * A * VAᴴ) ⊗ₖ (VM * M * VMᴴ)) *
          (kakCore cx cy 0)ᴴ) * (UAᴴ ⊗ₖ UMᴴ) := by
  simp only [cartanGate, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_comm (star _), exp_I_mul_star, one_smul, Matrix.conjTranspose_mul, kronecker_conjTranspose, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul]

private theorem TwoAngleKak.conj (F : TwoAngleKak)
    (A M : CMatrix Qubit Qubit) :
    F.gate * (A ⊗ₖ M) * F.gateᴴ =
      (F.UA ⊗ₖ F.UM) *
        (kakCore F.cx F.cy 0 * ((F.VA * A * F.VAᴴ) ⊗ₖ (F.VM * M * F.VMᴴ)) *
          (kakCore F.cx F.cy 0)ᴴ) * (F.UAᴴ ⊗ₖ F.UMᴴ) :=
  cartanGate_conj_0 F.θ F.cx F.cy F.UA F.UM F.VA F.VM A M

private theorem TwoAngleKak.trace_conj (F : TwoAngleKak)
    (B : CMatrix Qubit Qubit) (v : Fin 3 → ℝ) :
    partialTraceM2 (F.gate * (B ⊗ₖ pauliVec v) * F.gateᴴ) =
      F.UA * cartanTrace F.cx F.cy
        ((F.VA * B * F.VAᴴ) ⊗ₖ pauliVec ((blochRot F.VM).mulVec v)) * F.UAᴴ := by
  rw [F.conj, conj_pauliVec_eq_blochRot F.VM F.vM, partialTraceM2_conj_local _ _ F.uM.1]
  rfl

private theorem TwoAngleKak.product_row_expansion (F : TwoAngleKak)
    (a v : Fin 3 → ℝ)
    (ha : (blochRot F.VA).mulVec a 2 = 0)
    (hv : traceKernelLaw F.cx F.cy ((blochRot F.VA).mulVec a) ((blochRot F.VM).mulVec v)) :
    let a' := (blochRot F.VA).mulVec a
    let v' := (blochRot F.VM).mulVec v
    let R := blochRot F.UM
    F.gate * (((1 : CMatrix Qubit Qubit) + pauliVec a) ⊗ₖ pauliVec v) * F.gateᴴ =
      (1 : CMatrix Qubit Qubit) ⊗ₖ pauliVec (R.mulVec (scalarRow F.cx F.cy a' v')) +
      (F.UA * pauliX * F.UAᴴ) ⊗ₖ pauliVec (R.mulVec (outputRow F.cx F.cy a' v' 0)) +
      (F.UA * pauliY * F.UAᴴ) ⊗ₖ pauliVec (R.mulVec (outputRow F.cx F.cy a' v' 1)) := by
  intro a' v' R
  rw [F.conj, conj_pauliVec_eq_blochRot F.VM F.vM]
  have hA : F.VA * ((1 : CMatrix Qubit Qubit) + pauliVec a) * F.VAᴴ = 1 + pauliVec a' := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, F.vA.2,
      conj_pauliVec_eq_blochRot F.VA F.vA, a']
  rw [hA]
  have h := kakCore_0_conj_rho_m F.cx F.cy a' v' ha hv
  change _ =
    (1 : CMatrix Qubit Qubit) ⊗ₖ pauliVec (scalarRow F.cx F.cy a' v') +
      pauliX ⊗ₖ pauliVec (outputRow F.cx F.cy a' v' 0) +
      pauliY ⊗ₖ pauliVec (outputRow F.cx F.cy a' v' 1) at h
  rw [h]
  simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, F.uA.2,
    conj_pauliVec_eq_blochRot F.UM F.uM, R]

private theorem TwoAngleKak.kernel_law_of_trace_zero (F : TwoAngleKak) (a v : Fin 3 → ℝ)
    (ha : (blochRot F.VA).mulVec a 2 = 0)
    (h : partialTraceM2 (F.gate * (((1 : CMatrix Qubit Qubit) + pauliVec a) ⊗ₖ pauliVec v) * F.gateᴴ) = 0) :
    traceKernelLaw F.cx F.cy ((blochRot F.VA).mulVec a) ((blochRot F.VM).mulVec v) := by
  have hhalf : partialTraceM2 (F.gate * ((((2 : ℂ)⁻¹) • ((1 : CMatrix Qubit Qubit) + pauliVec a)) ⊗ₖ pauliVec v) *
      F.gateᴴ) = 0 := by
    simp only [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, partialTraceM2_smul, h, smul_zero]
  have hz := (caseC_partialTraceM2_eq_zero_iff F.θ F.cx F.cy F.UA F.UM F.VA F.VM
      F.uA F.uM F.vA F.vM a v ha).mp hhalf
  simp only [traceKernelLaw, dot3, fin3_vec_0, fin3_vec_1, fin3_vec_2] at hz ⊢
  linear_combination hz

private theorem cancel_matter_frames (G H : TwoAngleKak) (X : CMatrix Path Path)
    (h : (G.UA ⊗ₖ H.UA) * X * (G.UA ⊗ₖ H.UA)ᴴ = 0) : X = 0 := by
  have hU : (G.UA ⊗ₖ H.UA)ᴴ * (G.UA ⊗ₖ H.UA) = 1 := by
    rw [kronecker_conjTranspose, ← Matrix.mul_kronecker_mul, G.uA.1, H.uA.1, Matrix.one_kronecker_one]
  have h' := congrArg (fun W : CMatrix Path Path => (G.UA ⊗ₖ H.UA)ᴴ * W * (G.UA ⊗ₖ H.UA)) h
  dsimp only at h'
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.mul_assoc,
    hU, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul] at h'
  exact h'


open private sum_over_embedding_of_support from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2

/-- The restriction of an operator along the specified source and destination
mediator embeddings. -/
def pairRestriction {M : Type*} (eIn eOut : Qubit ↪ M)
    (W : CMatrix (Whole M) (Whole M)) : CMatrix (Whole Qubit) (Whole Qubit) :=
  fun p q => W (p.1, eOut p.2) (q.1, eIn q.2)

/-- Multiplication of restricted operators uses the same frame on the two
sides of the intermediate fiber. -/
theorem pairRestriction_mul {M : Type*} [Fintype M]
    (eIn eMid eOut : Qubit ↪ M) (V W : CMatrix (Whole M) (Whole M))
    (hW : ∀ (p q : Path) (j : M) (k : Qubit),
      j ∉ Set.range eMid → W (p, j) (q, eIn k) = 0) :
    pairRestriction eIn eOut (V * W) =
      pairRestriction eMid eOut V * pairRestriction eIn eMid W := by
  ext ⟨p, i⟩ ⟨q, j⟩
  simp only [pairRestriction, Matrix.mul_apply]
  rw [Fintype.sum_prod_type (f := fun x : Whole M => _),
    Fintype.sum_prod_type (f := fun x : Whole Qubit => _)]
  apply Finset.sum_congr rfl
  intro r _
  apply sum_over_embedding_of_support eMid
  intro k hk
  rw [hW r q k j hk, mul_zero]

private def extendPairProbe {M : Type*} (e : Qubit ↪ M)
    (X : CMatrix Qubit Qubit) : CMatrix M M :=
  fun i j => if i ∈ Set.range e ∧ j ∈ Set.range e then
    X (Function.invFun e i) (Function.invFun e j) else 0

private theorem extendPairProbe_submatrix {M : Type*} (e : Qubit ↪ M)
    (X : CMatrix Qubit Qubit) : (extendPairProbe e X).submatrix e e = X := by
  ext i j
  have hInv := Function.leftInverse_invFun e.injective
  simp [Matrix.submatrix_apply, extendPairProbe, hInv i, hInv j]

private theorem extendPairProbe_support {M : Type*} (e : Qubit ↪ M)
    (X : CMatrix Qubit Qubit) (i j : M)
    (h : i ∉ Set.range e ∨ j ∉ Set.range e) : extendPairProbe e X i j = 0 := by
  rcases h with hi | hj
  · simp [extendPairProbe, hi]
  · simp [extendPairProbe, hj]

private theorem trace_mul_extendPairProbe {M : Type*} [Fintype M]
    (e : Qubit ↪ M) (H : CMatrix M M) (X : CMatrix Qubit Qubit) :
    Matrix.trace (H * extendPairProbe e X) = Matrix.trace (H.submatrix e e * X) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [sum_over_embedding_of_support e]
  · apply Finset.sum_congr rfl
    intro j _
    rw [sum_over_embedding_of_support e]
    · apply Finset.sum_congr rfl
      intro i _
      rw [show extendPairProbe e X (e i) (e j) = X i j from
        congrFun (congrFun (extendPairProbe_submatrix e X) i) j]
      rfl
    · intro i hi
      rw [extendPairProbe_support e X _ _ (Or.inl hi), mul_zero]
  · intro j hj
    exact Finset.sum_eq_zero fun i _ => by
      rw [extendPairProbe_support e X _ _ (Or.inr hj), mul_zero]

private theorem pairRestriction_conj_entry {M : Type*} [Fintype M]
    (eIn eOut : Qubit ↪ M) (W : CMatrix (Whole M) (Whole M))
    (ω : CMatrix Path Path) (X : CMatrix M M)
    (hSupp : ∀ i j, i ∉ Set.range eIn ∨ j ∉ Set.range eIn → X i j = 0)
    (p q : Path) (i j : Qubit) :
    (W * (ω ⊗ₖ X) * Wᴴ) (p, eOut i) (q, eOut j) =
      (pairRestriction eIn eOut W * (ω ⊗ₖ X.submatrix eIn eIn) *
        (pairRestriction eIn eOut W)ᴴ) (p, i) (q, j) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, pairRestriction, Matrix.submatrix_apply]
  simp_rw [Fintype.sum_prod_type (f := fun y : Path × M => _),
    Fintype.sum_prod_type (f := fun y : Path × Qubit => _)]
  apply Finset.sum_congr rfl
  intro t _
  rw [sum_over_embedding_of_support eIn]
  · apply Finset.sum_congr rfl
    intro k _
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    rw [sum_over_embedding_of_support eIn]
    intro n hn
    rw [hSupp n _ (Or.inl hn), mul_zero, mul_zero]
  · intro k hk
    have hzero : (∑ r : Path, ∑ n : M,
        W (p, eOut i) (r, n) * (ω r t * X n k)) = 0 :=
      Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun n _ => by
        rw [hSupp n k (Or.inr hk), mul_zero, mul_zero]
    rw [hzero, zero_mul]

/-- Zero extension of a source-fiber probe gives both literal annihilation
laws for the directed restriction, including each destination population. -/
theorem pairRestriction_shadow_annihilation
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (eIn eOut : Qubit ↪ Qubit × B)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (hSupport : ∀ (p q : Path) (j : Qubit × B) (k : Qubit),
      j ∉ Set.range eOut → W (p, j) (q, eIn k) = 0)
    (X : CMatrix Qubit Qubit) (hDiag : ∀ i, X i i = 0)
    (hTr : Matrix.trace (H.submatrix eIn eIn * X) = 0) :
    let W₂ := pairRestriction eIn eOut W
    partialTraceRight (W₂ * (ctx.ω.matrix ⊗ₖ X) * W₂ᴴ) = 0 ∧
      ∀ k, Matrix.trace (compressedEffect ctx.ω.matrix W₂ k * X) = 0 := by
  intro W₂
  let X₀ := extendPairProbe eIn X
  have hsub : X₀.submatrix eIn eIn = X := extendPairProbe_submatrix eIn X
  have hsupp := extendPairProbe_support eIn X
  have hker : InQuantumShadowKernel ctx.ω.matrix ctx.T X₀ := by
    apply (hKern X₀).mpr
    refine ⟨?_, (trace_mul_extendPairProbe eIn H X).trans hTr⟩
    intro i
    by_cases hi : i ∈ Set.range eIn
    · obtain ⟨j, rfl⟩ := hi
      exact (congrFun (congrFun hsub j) j).trans (hDiag j)
    · exact hsupp i i (Or.inl hi)
  obtain ⟨hMatter, hPopulation⟩ := ctx.hAnn W hW X₀ hker
  constructor
  · have he := pair_component_partialTrace_eq eIn eOut W hSupport ctx.ω.matrix X₀ hsupp
    change _ = partialTraceRight (W₂ * (ctx.ω.matrix ⊗ₖ X₀.submatrix eIn eIn) * W₂ᴴ) at he
    rw [hMatter, hsub] at he
    exact he.symm
  · intro k
    have hp := hPopulation (eOut k)
    rw [compressedEffect_trace_eq_diag_sum] at hp ⊢
    convert hp using 1
    apply Finset.sum_congr rfl
    intro p _
    have he := pairRestriction_conj_entry eIn eOut W ctx.ω.matrix X₀ hsupp p p k k
    rw [hsub] at he
    exact he.symm


private theorem transverseRows_independent (F : TwoAngleKak) (a m : Fin 3 → ℝ)
    (ha : a 0 ≠ 0 ∨ a 1 ≠ 0) (hm : normSq3 m = 1)
    (hv : traceKernelLaw F.cx F.cy a m) :
    ∀ α β : ℝ,
      α • outputRow F.cx F.cy a m 0 + β • outputRow F.cx F.cy a m 1 = 0 →
      α = 0 ∧ β = 0 := by
  let sx := Real.sin (2 * F.cx)
  let sy := Real.sin (2 * F.cy)
  let w : Fin 3 → ℝ := ![a 0 * sy, a 1 * sx, 0]
  let n : Fin 3 → ℝ := ![-(a 1) * sx, a 0 * sy, 0]
  let z : Fin 3 → ℝ := ![0, 0, 1]
  let r := outputRow F.cx F.cy a m
  have hxy : 0 < a 0 ^ 2 + a 1 ^ 2 := by
    rcases ha with ha | ha <;> nlinarith [sq_pos_of_ne_zero ha]
  have hSpan : ∀ v, dot3 v n = 0 → ∃ x y : ℝ, v = x • r 0 + y • r 1 :=
    (caseC_r1r2_span_plane F.cx F.cy a m F.cy_pos F.cy_le F.cx_le hxy
      (by simpa only [normSq3, dot3, pow_two] using hm) hv).1
  have hsx : 0 < sx := Real.sin_pos_of_pos_of_lt_pi
    (by linarith [F.cy_pos, F.cy_le]) (by linarith [F.cx_le, Real.pi_pos])
  have hsy : 0 < sy := Real.sin_pos_of_pos_of_lt_pi
    (by linarith [F.cy_pos]) (by linarith [F.cy_le, F.cx_le, Real.pi_pos])
  obtain ⟨x, y, hw⟩ := hSpan w (by simp [dot3, w, n]; ring)
  obtain ⟨s, t, hz⟩ := hSpan z (by simp [dot3, z, n])
  have hDet : x * t - y * s ≠ 0 := by
    intro he
    have hEq (i : Fin 3) : t * w i - y * z i = 0 := by
      have hw' := congrFun hw i
      have hz' := congrFun hz i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hw' hz'
      linear_combination t * hw' - y * hz' + r 0 i * he
    have hy : y = 0 := by simpa [w, z] using hEq 2
    have ht : t = 0 := by
      rcases ha with ha | ha
      · have hp : t * (a 0 * sy) = 0 := by simpa [w, z] using hEq 0
        exact (mul_eq_zero.mp hp).resolve_right (mul_ne_zero ha hsy.ne')
      · have hp : t * (a 1 * sx) = 0 := by simpa [w, z] using hEq 1
        exact (mul_eq_zero.mp hp).resolve_right (mul_ne_zero ha hsx.ne')
    have hz' := congrFun hz 2
    simp [z, ht] at hz'
    have hr : s * r 0 2 = 1 := hz'.symm
    have hw' := congrFun hw 2
    simp [w, hy] at hw'
    have hx : x = 0 := hw'.resolve_right
      (fun h => by simp [h] at hr)
    have hw0 : w = 0 := by simpa [hx, hy] using hw
    rcases ha with ha | ha
    · have hh : a 0 * sy = 0 := congrFun hw0 0
      exact mul_ne_zero ha hsy.ne' hh
    · have hh : a 1 * sx = 0 := congrFun hw0 1
      exact mul_ne_zero ha hsx.ne' hh
  intro α β h
  have hEq (i : Fin 3) :
      (α * t - β * s) * w i + (β * x - α * y) * z i = 0 := by
    have hw' := congrFun hw i
    have hz' := congrFun hz i
    have h' := congrFun h i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hw' hz' h'
    linear_combination (α * t - β * s) * hw' + (β * x - α * y) * hz' +
      (x * t - y * s) * h'
  have h₁ : α * t - β * s = 0 := by
    rcases ha with ha | ha
    · have hp : (α * t - β * s) * (a 0 * sy) = 0 := by simpa [w, z] using hEq 0
      exact (mul_eq_zero.mp hp).resolve_right (mul_ne_zero ha hsy.ne')
    · have hp : (α * t - β * s) * (a 1 * sx) = 0 := by simpa [w, z] using hEq 1
      exact (mul_eq_zero.mp hp).resolve_right (mul_ne_zero ha hsx.ne')
  have h₂ : β * x - α * y = 0 := by simpa [w, z] using hEq 2
  constructor
  · apply (mul_eq_zero.mp (show α * (x * t - y * s) = 0 by
      linear_combination x * h₁ + s * h₂)).resolve_right hDet
  · apply (mul_eq_zero.mp (show β * (x * t - y * s) = 0 by
      linear_combination y * h₁ + t * h₂)).resolve_right hDet

private theorem kron_frames (U V P Q : CMatrix Qubit Qubit) :
    (U * P * Uᴴ) ⊗ₖ (V * Q * Vᴴ) = (U ⊗ₖ V) * (P ⊗ₖ Q) * (U ⊗ₖ V)ᴴ := by
  rw [kronecker_conjTranspose, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

private theorem TwoAngleKak.trace_middle_seed (G H : TwoAngleKak)
    (a v : Fin 3 → ℝ) (P : CMatrix Qubit Qubit)
    (ha : (blochRot G.VA).mulVec a 2 = 0)
    (hv : traceKernelLaw G.cx G.cy ((blochRot G.VA).mulVec a) ((blochRot G.VM).mulVec v)) :
    let W := localLiftB H.gate * localLiftA G.gate
    let a' := (blochRot G.VA).mulVec a
    let v' := (blochRot G.VM).mulVec v
    let tr := fun r => cartanTrace H.cx H.cy
      ((H.VA * P * H.VAᴴ) ⊗ₖ pauliVec ((blochRot (H.VM * G.UM)).mulVec r))
    let L := G.UA ⊗ₖ H.UA
    partialTraceRight (W * (((1 + pauliVec a) ⊗ₖ P) ⊗ₖ pauliVec v) * Wᴴ) =
      L * ((1 : CMatrix Qubit Qubit) ⊗ₖ tr (scalarRow G.cx G.cy a' v') +
        pauliX ⊗ₖ tr (outputRow G.cx G.cy a' v' 0) +
        pauliY ⊗ₖ tr (outputRow G.cx G.cy a' v' 1)) * Lᴴ := by
  intro W a' v' tr L
  have hcon :
      localLiftA G.gate * (((1 + pauliVec a) ⊗ₖ P) ⊗ₖ pauliVec v) *
          (localLiftA G.gate)ᴴ =
        embedAM P (G.gate * ((1 + pauliVec a) ⊗ₖ pauliVec v) * G.gateᴴ) := by
    rw [← embedAM_kronecker, localLiftA_conj_embedAM]
  rw [G.product_row_expansion a v ha hv] at hcon
  have he :
      W * (((1 + pauliVec a) ⊗ₖ P) ⊗ₖ pauliVec v) * Wᴴ =
        localLiftB H.gate *
          (localLiftA G.gate * (((1 + pauliVec a) ⊗ₖ P) ⊗ₖ pauliVec v) *
            (localLiftA G.gate)ᴴ) * (localLiftB H.gate)ᴴ := by
    simp only [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [he, hcon]
  simp only [embedAM_add, embedAM_kronecker, Matrix.mul_add, Matrix.add_mul, partialTraceRight_add_qubit,
    partialTraceRight_localLiftB_kron, H.trace_conj, tr, blochRot_mul _ _ H.vM G.uM,
    ← Matrix.mulVec_mulVec, a', v', L, ← kron_frames, Matrix.mul_one, G.uA.2]


private theorem traceCoeffs_rotated_right (F : TwoAngleKak) (S₀ S₁ S₂ : CMatrix Qubit Qubit)
    (h : S₀ ⊗ₖ (1 : CMatrix Qubit Qubit) + S₁ ⊗ₖ (F.UA * pauliX * F.UAᴴ) +
      S₂ ⊗ₖ (F.UA * pauliY * F.UAᴴ) = 0) :
    S₀ = 0 ∧ S₁ = 0 ∧ S₂ = 0 := by
  let L : CMatrix Path Path := (1 : CMatrix Qubit Qubit) ⊗ₖ F.UAᴴ
  have h' := congrArg (fun X : CMatrix Path Path => L * X * Lᴴ) h
  have hx : pauliX * F.UAᴴ * F.UA = pauliX := by rw [Matrix.mul_assoc, F.uA.1, Matrix.mul_one]
  have hy : pauliY * F.UAᴴ * F.UA = pauliY := by rw [Matrix.mul_assoc, F.uA.1, Matrix.mul_one]
  have he : S₀ ⊗ₖ (1 : CMatrix Qubit Qubit) + S₁ ⊗ₖ pauliX + S₂ ⊗ₖ pauliY = 0 := by
    simpa only [L, kronecker_conjTranspose, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_add, Matrix.add_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_assoc,
      F.uA.1, hx, hy, Matrix.mul_zero, Matrix.zero_mul] using h'
  have hSwap : (1 : CMatrix Qubit Qubit) ⊗ₖ S₀ + pauliX ⊗ₖ S₁ + pauliY ⊗ₖ S₂ = 0 := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simpa only [Matrix.add_apply, Matrix.zero_apply, Matrix.kroneckerMap_apply, mul_comm] using
      congrFun (congrFun he (j, i)) (l, k)
  obtain ⟨hx, hy⟩ := transverseTensorCoeffs_eq_zero _ _ _ hSwap
  refine ⟨?_, hx, hy⟩
  ext i j
  have h₀ := congrFun (congrFun hSwap (0, i)) (0, j)
  simpa [hx, hy, Matrix.kroneckerMap_apply] using h₀

private theorem traceKernelLaw_transported (G H : TwoAngleKak)
    (a v₀ v₁ v₂ : Fin 3 → ℝ)
    (ha : (blochRot G.VA).mulVec a 2 = 0)
    (hDepth2 :
      let A : CMatrix Qubit Qubit := 1 + pauliVec a
      partialTraceRight (localLiftA G.gate *
        ((A ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ pauliVec v₀ +
          (A ⊗ₖ (H.UA * pauliX * H.UAᴴ)) ⊗ₖ pauliVec v₁ +
          (A ⊗ₖ (H.UA * pauliY * H.UAᴴ)) ⊗ₖ pauliVec v₂) *
        (localLiftA G.gate)ᴴ) = 0) :
    let law v := traceKernelLaw G.cx G.cy ((blochRot G.VA).mulVec a) ((blochRot G.VM).mulVec v)
    law v₀ ∧ law v₁ ∧ law v₂ := by
  dsimp only at hDepth2
  simp only [Matrix.mul_add, Matrix.add_mul, partialTraceRight_add_qubit,
    partialTraceRight_localLiftA_kron] at hDepth2
  obtain ⟨h₀, h₁, h₂⟩ := traceCoeffs_rotated_right H _ _ _ hDepth2
  exact ⟨G.kernel_law_of_trace_zero a v₀ ha h₀, G.kernel_law_of_trace_zero a v₁ ha h₁,
    G.kernel_law_of_trace_zero a v₂ ha h₂⟩

private theorem TwoAngleKak.first_seed (H : TwoAngleKak)
    (a b y : Fin 3 → ℝ)
    (hb : (blochRot H.VA).mulVec b 2 = 0)
    (hy : traceKernelLaw H.cx H.cy ((blochRot H.VA).mulVec b) ((blochRot H.VM).mulVec y)) :
    let A : CMatrix Qubit Qubit := 1 + pauliVec a
    let B : CMatrix Qubit Qubit := 1 + pauliVec b
    let b' := (blochRot H.VA).mulVec b
    let y' := (blochRot H.VM).mulVec y
    let w r := (blochRot H.UM).mulVec r
    localLiftB H.gate * ((A ⊗ₖ B) ⊗ₖ pauliVec y) * (localLiftB H.gate)ᴴ =
      (A ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ pauliVec (w (scalarRow H.cx H.cy b' y')) +
      (A ⊗ₖ (H.UA * pauliX * H.UAᴴ)) ⊗ₖ pauliVec (w (outputRow H.cx H.cy b' y' 0)) +
      (A ⊗ₖ (H.UA * pauliY * H.UAᴴ)) ⊗ₖ pauliVec (w (outputRow H.cx H.cy b' y' 1)) := by
  intro A B b' y' w
  rw [← embedBM_kronecker, localLiftB_conj_embedBM, H.product_row_expansion b y hb hy]
  simp only [embedBM_add, embedBM_kronecker, w, b', y']

open private unit_mul from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2

private theorem TwoAngleKak.matter_plane (G H : TwoAngleKak) (a b y : Fin 3 → ℝ)
    (ha : (blochRot G.VA).mulVec a 2 = 0)
    (hb : (blochRot H.VA).mulVec b 2 = 0)
    (ha' : (blochRot G.VA).mulVec a 0 ≠ 0 ∨ (blochRot G.VA).mulVec a 1 ≠ 0)
    (hb' : (blochRot H.VA).mulVec b 0 ≠ 0 ∨ (blochRot H.VA).mulVec b 1 ≠ 0)
    (hUnitY : normSq3 y = 1)
    (hy : traceKernelLaw H.cx H.cy ((blochRot H.VA).mulVec b) ((blochRot H.VM).mulVec y))
    (hDepth2 :
      let W := localLiftA G.gate * localLiftB H.gate
      partialTraceRight (W * (((1 + pauliVec a) ⊗ₖ (1 + pauliVec b)) ⊗ₖ pauliVec y) * Wᴴ) = 0)
    (hDepth3 :
      let W := localLiftB H.gate * localLiftA G.gate * localLiftB H.gate
      partialTraceRight (W * (((1 + pauliVec a) ⊗ₖ (1 + pauliVec b)) ⊗ₖ pauliVec y) * Wᴴ) = 0) :
    let S := blochRot (H.VA * H.UA)
    S.mulVec ![1, 0, 0] 2 = 0 ∧ S.mulVec ![0, 1, 0] 2 = 0 := by
  intro S
  let a' := (blochRot G.VA).mulVec a
  let b' := (blochRot H.VA).mulVec b
  let y' := (blochRot H.VM).mulVec y
  let v₀ := (blochRot H.UM).mulVec (scalarRow H.cx H.cy b' y')
  let v₁ := (blochRot H.UM).mulVec (outputRow H.cx H.cy b' y' 0)
  let v₂ := (blochRot H.UM).mulVec (outputRow H.cx H.cy b' y' 1)
  let v' := fun v => (blochRot G.VM).mulVec v
  let A : CMatrix Qubit Qubit := 1 + pauliVec a
  let P := H.UA * pauliX * H.UAᴴ
  let Q := H.UA * pauliY * H.UAᴴ
  let X := (A ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ pauliVec v₀ +
    (A ⊗ₖ P) ⊗ₖ pauliVec v₁ + (A ⊗ₖ Q) ⊗ₖ pauliVec v₂
  have hFirst : localLiftB H.gate * (((1 + pauliVec a) ⊗ₖ (1 + pauliVec b)) ⊗ₖ pauliVec y) *
      (localLiftB H.gate)ᴴ = X := H.first_seed a b y hb hy
  have hNest (W : CMatrix (Whole Qubit) (Whole Qubit)) :
      (W * localLiftB H.gate) * (((1 + pauliVec a) ⊗ₖ (1 + pauliVec b)) ⊗ₖ pauliVec y) *
        (W * localLiftB H.gate)ᴴ = W * X * Wᴴ := by
    rw [← hFirst]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  dsimp only at hDepth2 hDepth3
  rw [hNest] at hDepth2 hDepth3
  obtain ⟨h₀, h₁, h₂⟩ := traceKernelLaw_transported G H a v₀ v₁ v₂ ha hDepth2
  have hyNorm : normSq3 y' = 1 := (blochRot_dot H.VM H.vM y y).trans hUnitY
  have hRows := transverseRows_independent H b' y' hb' hyNorm hy
  have hInd : ∀ α β : ℝ, α • v' v₁ + β • v' v₂ = 0 → α = 0 ∧ β = 0 := by
    intro α β h
    let r := α • outputRow H.cx H.cy b' y' 0 + β • outputRow H.cx H.cy b' y' 1
    have he : (blochRot G.VM).mulVec ((blochRot H.UM).mulVec r) = 0 := by
      simpa only [r, Matrix.mulVec_add, Matrix.mulVec_smul, v', v₁, v₂] using h
    have hn : normSq3 r = 0 := by
      simpa only [normSq3, he, dot3, Pi.zero_apply, mul_zero, add_zero] using
        ((blochRot_dot G.VM G.vM _ _).trans (blochRot_dot H.UM H.uM r r)).symm
    exact hRows α β (normSq3_eq_zero_imp_eq_zero r hn)
  let p := S.mulVec ![1, 0, 0]
  let q := S.mulVec ![0, 1, 0]
  have transform (v : Fin 3 → ℝ) :
      H.VA * (H.UA * pauliVec v * H.UAᴴ) * H.VAᴴ = pauliVec (S.mulVec v) := by
    rw [← conj_pauliVec_eq_blochRot _ (unit_mul H.vA H.uA)]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hP : H.VA * P * H.VAᴴ = pauliVec p := by
    simpa [P, p, pauliVec] using transform ![1, 0, 0]
  have hQ : H.VA * Q * H.VAᴴ = pauliVec q := by
    simpa [Q, q, pauliVec] using transform ![0, 1, 0]
  let V := H.VM * G.UM
  let R := blochRot V
  let F := fun (U : CMatrix Qubit Qubit) r =>
    cartanTrace H.cx H.cy (U ⊗ₖ pauliVec (R.mulVec r))
  let T := fun i => F 1 (outputRow G.cx G.cy a' (v' v₀) i) +
    F (pauliVec p) (outputRow G.cx G.cy a' (v' v₁) i) +
    F (pauliVec q) (outputRow G.cx G.cy a' (v' v₂) i)
  let T₀ := F 1 (scalarRow G.cx G.cy a' (v' v₀)) +
    F (pauliVec p) (scalarRow G.cx G.cy a' (v' v₁)) +
    F (pauliVec q) (scalarRow G.cx G.cy a' (v' v₂))
  let L := G.UA ⊗ₖ H.UA
  have hSplit : L *
      ((1 : CMatrix Qubit Qubit) ⊗ₖ T₀ + pauliX ⊗ₖ T 0 + pauliY ⊗ₖ T 1) * Lᴴ = 0 := by
    dsimp only [T₀, T, F, R, V, L, a', v', X, A] at hDepth3 ⊢
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.kronecker_add, partialTraceRight_add_qubit,
      G.trace_middle_seed H a v₀ 1 ha h₀, G.trace_middle_seed H a v₁ P ha h₁,
      G.trace_middle_seed H a v₂ Q ha h₂, hP, hQ, Matrix.mul_one, H.vA.2] at hDepth3 ⊢
    convert hDepth3 using 1
    abel
  obtain ⟨hX, hY⟩ := transverseTensorCoeffs_eq_zero _ _ _
    (cancel_matter_frames G H _ hSplit)
  have sin_pos (x : ℝ) (hx : 0 < x) (hx' : x ≤ Real.pi / 4) : 0 < Real.sin (2 * x) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  refine caseC_case1b_sandwich_forces_matter_plane _ _ _ _ _ _ H.cx H.cy
    (Real.cos_sq_add_sin_sq _) (Real.cos_sq_add_sin_sq _)
    (sin_pos G.cx (G.cy_pos.trans_le G.cy_le) G.cx_le)
    (sin_pos G.cy G.cy_pos (G.cy_le.trans G.cx_le)) ha'
    (sin_pos H.cx (H.cy_pos.trans_le H.cy_le) H.cx_le).ne'
    (sin_pos H.cy H.cy_pos (H.cy_le.trans H.cx_le)).ne'
    R (blochRot_dot V (unit_mul H.vM G.uM)) p q (v' v₁) (v' v₂)
    (fun i => R.mulVec (outputRow G.cx G.cy a' (v' v₀) i)) h₁ h₂ hInd ?_
  intro i
  simp only [cartanTrace_add]
  change T i = 0
  rcases fin2_cases i with rfl | rfl
  · exact hX
  · exact hY



private theorem TwoAngleKak.mixed_probe_transverse (G H : TwoAngleKak) (a b y : Fin 3 → ℝ)
    (ha : (blochRot G.VA).mulVec a 2 = 0)
    (hb : (blochRot H.VA).mulVec b 2 = 0)
    (hb' : (blochRot H.VA).mulVec b 0 ≠ 0 ∨ (blochRot H.VA).mulVec b 1 ≠ 0)
    (hUnitY : normSq3 y = 1)
    (hy : traceKernelLaw H.cx H.cy ((blochRot H.VA).mulVec b) ((blochRot H.VM).mulVec y))
    (hDepth2 :
      let W := localLiftA G.gate * localLiftB H.gate
      partialTraceRight (W * (((1 + pauliVec a) ⊗ₖ (1 + pauliVec b)) ⊗ₖ pauliVec y) * Wᴴ) = 0)
    (hMixed : normSq3 b < 1) : (blochRot H.VM).mulVec y 2 = 0 := by
  let a' := (blochRot G.VA).mulVec a
  let b' := (blochRot H.VA).mulVec b
  let y' := (blochRot H.VM).mulVec y
  let V := G.VM * H.UM
  let R := blochRot V
  let sx := Real.sin (2 * H.cx)
  let sy := Real.sin (2 * H.cy)
  let nx := Real.sin (2 * G.cx)
  let ny := Real.sin (2 * G.cy)
  let n : Fin 3 → ℝ := ![-(b' 1) * sx, b' 0 * sy, 0]
  let f : Fin 3 → ℝ := ![-(a' 1) * nx * Real.cos (2 * G.cy),
     a' 0 * Real.cos (2 * G.cx) * ny, nx * ny]
  let r₀ := scalarRow H.cx H.cy b' y'
  let r₁ := outputRow H.cx H.cy b' y' 0
  let r₂ := outputRow H.cx H.cy b' y' 1
  have hCore (v : Fin 3 → ℝ) :
      traceKernelLaw G.cx G.cy a' ((blochRot G.VM).mulVec ((blochRot H.UM).mulVec v)) →
      dot3 (R.mulVec v) f = 0 := by
    intro h
    simp only [R, V, blochRot_mul _ _ G.vM H.uM, ← Matrix.mulVec_mulVec, dot3, f,
      fin3_vec_0, fin3_vec_1, fin3_vec_2, nx, ny]
    unfold traceKernelLaw at h
    linear_combination h
  dsimp only at hDepth2
  have hNest :
      (localLiftA G.gate * localLiftB H.gate) *
          (((1 + pauliVec a) ⊗ₖ (1 + pauliVec b)) ⊗ₖ pauliVec y) *
          (localLiftA G.gate * localLiftB H.gate)ᴴ =
        localLiftA G.gate * (localLiftB H.gate *
          (((1 + pauliVec a) ⊗ₖ (1 + pauliVec b)) ⊗ₖ pauliVec y) *
          (localLiftB H.gate)ᴴ) * (localLiftA G.gate)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hNest, H.first_seed a b y hb hy] at hDepth2
  obtain ⟨h₀, h₁, h₂⟩ := traceKernelLaw_transported G H a
    ((blochRot H.UM).mulVec r₀) ((blochRot H.UM).mulVec r₁) ((blochRot H.UM).mulVec r₂) ha hDepth2
  have hxy : 0 < b' 0 ^ 2 + b' 1 ^ 2 := by
    rcases hb' with hp | hq
    · nlinarith [sq_pos_of_ne_zero hp, sq_nonneg (b' 1)]
    · nlinarith [sq_pos_of_ne_zero hq, sq_nonneg (b' 0)]
  have hym : normSq3 y' = 1 := (blochRot_dot H.VM H.vM y y).trans hUnitY
  have hSpan : ∀ v, dot3 v n = 0 → ∃ α β : ℝ, v = α • r₁ + β • r₂ :=
    (caseC_r1r2_span_plane H.cx H.cy b' y' H.cy_pos H.cy_le H.cx_le hxy
      (by simpa only [normSq3, dot3, pow_two] using hym) hy).1
  have hV := unit_mul G.vM H.uM
  have hOrth := blochRot_orthogonal V hV
  have hDot := blochRot_dot V hV
  have hLin (u v w : Fin 3 → ℝ) (α β : ℝ) :
      dot3 (α • u + β • v) w = α * dot3 u w + β * dot3 v w := by
    simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hRight (u v : Fin 3 → ℝ) (α : ℝ) : dot3 u (α • v) = α * dot3 u v := by
    simp only [dot3, Pi.smul_apply, smul_eq_mul]
    ring
  have sin_pos (x : ℝ) (hx : 0 < x) (hx' : x ≤ Real.pi / 4) : 0 < Real.sin (2 * x) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hsx : 0 < sx := sin_pos H.cx (H.cy_pos.trans_le H.cy_le) H.cx_le
  have hsy : 0 < sy := sin_pos H.cy H.cy_pos (H.cy_le.trans H.cx_le)
  have hnx : 0 < nx := sin_pos G.cx (G.cy_pos.trans_le G.cy_le) G.cx_le
  have hny : 0 < ny := sin_pos G.cy G.cy_pos (G.cy_le.trans G.cx_le)
  have hn : 0 < normSq3 (R.mulVec n) := by
    rw [normSq3, hDot]
    simp only [n, dot3, fin3_vec_0, fin3_vec_1, fin3_vec_2, mul_zero, add_zero]
    rcases hb' with hp | hq
    · nlinarith [sq_pos_of_ne_zero (mul_ne_zero hp hsy.ne'),
        mul_self_nonneg (-(b' 1) * sx)]
    · nlinarith [sq_pos_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr hq) hsx.ne'),
        mul_self_nonneg (b' 0 * sy)]
  have hf : 0 < normSq3 f := by
    simp only [f, normSq3, dot3, fin3_vec_0, fin3_vec_1, fin3_vec_2]
    nlinarith [sq_pos_of_ne_zero (mul_ne_zero hnx.ne' hny.ne'),
      mul_self_nonneg (-(a' 1) * nx * Real.cos (2 * G.cy)),
      mul_self_nonneg (a' 0 * Real.cos (2 * G.cx) * ny)]
  obtain ⟨k, hk, hf_eq⟩ := parallel_of_orth_imp_orth (R.mulVec n) f hn hf (by
    intro w hw
    let v := R.transpose.mulVec w
    have he : R.mulVec v = w := by
      rw [Matrix.mulVec_mulVec, hOrth.2, Matrix.one_mulVec]
    have hv : dot3 v n = 0 := by
      rw [← hDot v n, he]
      exact hw
    obtain ⟨α, β, hv'⟩ := hSpan v hv
    rw [← he, hv', Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hLin, hCore r₁ h₁, hCore r₂ h₂]
    ring)
  have hd := hCore r₀ h₀
  rw [hf_eq, hRight, hDot] at hd
  have hZero := (mul_eq_zero.mp hd).resolve_left hk
  have hScalar := caseC_case1b_scalar_row_dot_normal (b' 0) (b' 1) (y' 0) (y' 1) (y' 2)
    sx sy (Real.cos (2 * H.cx)) (Real.cos (2 * H.cy)) hy
  change dot3 r₀ n = _ at hScalar
  rw [hZero] at hScalar
  have hnBias : b' 0 ^ 2 + b' 1 ^ 2 < 1 := by
    have hbNorm := blochRot_dot H.VA H.vA b b
    change normSq3 b' = normSq3 b at hbNorm
    rw [← hbNorm] at hMixed
    change b' 2 = 0 at hb
    simp only [normSq3, dot3, hb, mul_zero, add_zero] at hMixed
    nlinarith
  exact (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hScalar.symm).resolve_right hsy.ne')).resolve_right
    hsx.ne')).resolve_left (sub_ne_zero.mpr hnBias.ne)

private theorem TwoAngleKak.exists_of_annihilation
    (g : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hU : gᴴ * g = 1 ∧ g * gᴴ = 1) (hC : ¬ IsCaseAB g)
    (a y : Fin 3 → ℝ) (hy : normSq3 y = 1)
    (hAnn : partialTraceM2 (g * (((1 : CMatrix Qubit Qubit) + pauliVec a) ⊗ₖ pauliVec y) * gᴴ) = 0) :
    ∃ F : TwoAngleKak, g = F.gate ∧ (blochRot F.VA).mulVec a 2 = 0 ∧
      traceKernelLaw F.cx F.cy ((blochRot F.VA).mulVec a) ((blochRot F.VM).mulVec y) := by
  have hHalf : partialTraceM2 (g * ((((2 : ℂ)⁻¹) • ((1 : CMatrix Qubit Qubit) + pauliVec a)) ⊗ₖ
      pauliVec y) * gᴴ) = 0 := by
    simp only [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, partialTraceM2_smul, hAnn, smul_zero]
  obtain ⟨θ, cx, cy, UA, UM, VA, VM, hUA, hUM, hVA, hVM, hcy, hxy, hcx, hg, ha, hLaw⟩ :=
    caseC_extract_cz_and_a2_zero g hU hC a y hy hHalf
  exact ⟨⟨θ, cx, cy, UA, UM, VA, VM, hUA, hUM, hVA, hVM, hcy, hxy, hcx⟩, hg, ha, hLaw⟩

private theorem TwoAngleKak.transverse_bias_nonzero
    (F : TwoAngleKak) (a : Fin 3 → ℝ) (ha : normSq3 a ≠ 0)
    (ha₂ : (blochRot F.VA).mulVec a 2 = 0) :
    (blochRot F.VA).mulVec a 0 ≠ 0 ∨ (blochRot F.VA).mulVec a 1 ≠ 0 := by
  by_contra h
  push_neg at h
  apply ha
  have hRot := blochRot_dot F.VA F.vA a a
  simpa only [dot3, h.1, h.2, ha₂, mul_zero, add_zero, normSq3] using hRot.symm

/-- The Case 1b sandwich lock applies to the actual Case C gates. The input
biases can be mixed or pure. The two axes in the conclusion are coordinates
of the relative matter frame of the repeated gate. -/
theorem caseC_case1b_hgh_forces_matter_plane
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (g h : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hg : g ∈ GA) (hh : h ∈ GB)
    (hgU : gᴴ * g = 1 ∧ g * gᴴ = 1) (hhU : hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hgC : ¬ IsCaseAB g) (hhC : ¬ IsCaseAB h)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b (a * b) ⊗ₖ pauliY) * Wᴴ) = 0) :
    ∃ (θ cx cy : ℝ) (UA UM VA VM : CMatrix Qubit Qubit),
      (UAᴴ * UA = 1 ∧ UA * UAᴴ = 1) ∧ (UMᴴ * UM = 1 ∧ UM * UMᴴ = 1) ∧
      (VAᴴ * VA = 1 ∧ VA * VAᴴ = 1) ∧ (VMᴴ * VM = 1 ∧ VM * VMᴴ = 1) ∧
      0 < cy ∧ cy ≤ cx ∧ cx ≤ Real.pi / 4 ∧
      h = Complex.exp (Complex.I * (θ : ℂ)) •
        ((UA ⊗ₖ UM) * kakCore cx cy 0 * (VA ⊗ₖ VM)) ∧
      (blochRot (VA * UA)).mulVec ![1, 0, 0] 2 = 0 ∧
      (blochRot (VA * UA)).mulVec ![0, 1, 0] 2 = 0 ∧
      (b < 1 → (blochRot VM).mulVec ![0, 1, 0] 2 = 0) := by
  let x : Fin 3 → ℝ := ![0, 0, a]
  let z : Fin 3 → ℝ := ![0, 0, b]
  let y : Fin 3 → ℝ := ![0, 1, 0]
  let A : CMatrix Qubit Qubit := 1 + pauliVec x
  let B : CMatrix Qubit Qubit := 1 + pauliVec z
  have hY : pauliVec y = pauliY := by simp [y, pauliVec]
  have hYnorm : normSq3 y = 1 := by norm_num [normSq3, dot3, y, fin3_vec_2]
  have hω : omegaDiag a b (a * b) = (4 : ℂ)⁻¹ • (A ⊗ₖ B) := by
    simp only [A, B, x, z, pauliVec, fin3_vec_0, fin3_vec_1, fin3_vec_2, Complex.ofReal_zero,
      zero_smul, zero_add, Matrix.add_kronecker, Matrix.kronecker_add, Matrix.smul_kronecker,
      Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_add, smul_smul, mul_comm (b : ℂ),
      ← Complex.ofReal_mul, omegaDiag]
    abel
  have hUnscaled (W : CMatrix (Whole Qubit) (Whole Qubit)) (hW : GenByLocal GA GB W) :
      partialTraceRight (W * ((A ⊗ₖ B) ⊗ₖ pauliVec y) * Wᴴ) = 0 := by
    have hw := hAnn W hW
    rw [hω, ← hY] at hw
    simp only [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul,
      partialTraceRight_smul_qubit] at hw
    exact (smul_eq_zero.mp hw).resolve_left (by norm_num)
  have h₁g := hUnscaled _ (genByLocal_siteA hg)
  rw [partialTraceRight_localLiftA_kron] at h₁g
  have h₁h := hUnscaled _ (genByLocal_siteB hh)
  rw [partialTraceRight_localLiftB_kron] at h₁h
  have hA : A 0 0 ≠ 0 := by
    simpa [A, x, pauliVec, pauliZ] using
      (Complex.ofReal_ne_zero.mpr (show 1 + a ≠ 0 by linarith))
  have hB : B 0 0 ≠ 0 := by
    simpa [B, z, pauliVec, pauliZ] using
      (Complex.ofReal_ne_zero.mpr (show 1 + b ≠ 0 by linarith))
  have hgAnn : partialTraceM2 (g * (A ⊗ₖ pauliVec y) * gᴴ) = 0 := by
    ext i j
    have he := congrFun (congrFun h₁g (i, 0)) (j, 0)
    exact (mul_eq_zero.mp he).resolve_right hB
  have hhAnn : partialTraceM2 (h * (B ⊗ₖ pauliVec y) * hᴴ) = 0 := by
    ext i j
    have he := congrFun (congrFun h₁h (0, i)) (0, j)
    exact (mul_eq_zero.mp he).resolve_left hA
  obtain ⟨G, rfl, hg₂, _⟩ := TwoAngleKak.exists_of_annihilation g hgU hgC x y hYnorm hgAnn
  obtain ⟨H, rfl, hh₂, hLaw⟩ := TwoAngleKak.exists_of_annihilation h hhU hhC z y hYnorm hhAnn
  have hxn : normSq3 x ≠ 0 := by simp [normSq3, dot3, x, ha.ne']
  have hzn : normSq3 z ≠ 0 := by simp [normSq3, dot3, z, hb.ne']
  have hGen₂ := genByLocal_mul (genByLocal_siteA (GB := GB) hg) (genByLocal_siteB hh)
  have hGen₃ := genByLocal_mul (genByLocal_siteB hh) hGen₂
  rw [← Matrix.mul_assoc] at hGen₃
  obtain ⟨hX, hY'⟩ := G.matter_plane H x z y hg₂ hh₂
    (G.transverse_bias_nonzero x hxn hg₂) (H.transverse_bias_nonzero z hzn hh₂)
    hYnorm hLaw (hUnscaled _ hGen₂) (hUnscaled _ hGen₃)
  refine ⟨H.θ, H.cx, H.cy, H.UA, H.UM, H.VA, H.VM, H.uA, H.uM, H.vA, H.vM, H.cy_pos,
    H.cy_le, H.cx_le, rfl, hX, hY', ?_⟩
  intro hMixed
  apply G.mixed_probe_transverse H x z y hg₂ hh₂ (H.transverse_bias_nonzero z hzn hh₂)
    hYnorm hLaw (hUnscaled _ hGen₂)
  have hb2 : b ^ 2 < 1 := by nlinarith [mul_pos hb (sub_pos.mpr hMixed)]
  simpa [normSq3, dot3, z, pow_two] using hb2


theorem pairRestriction_localLiftA {M : Type*} (eIn eOut : Qubit ↪ M)
    (g : CMatrix (Qubit × M) (Qubit × M)) :
    pairRestriction eIn eOut (localLiftA g) =
      localLiftA (fun p q => g (p.1, eOut p.2) (q.1, eIn q.2)) := by
  ext ⟨⟨a, b⟩, i⟩ ⟨⟨c, d⟩, j⟩
  simp only [pairRestriction, localLiftA_apply]

theorem pairRestriction_localLiftB {M : Type*} (eIn eOut : Qubit ↪ M)
    (g : CMatrix (Qubit × M) (Qubit × M)) :
    pairRestriction eIn eOut (localLiftB g) =
      localLiftB (fun p q => g (p.1, eOut p.2) (q.1, eIn q.2)) := by
  ext ⟨⟨a, b⟩, i⟩ ⟨⟨c, d⟩, j⟩
  simp only [pairRestriction, localLiftB_apply]

open private pairBasis pairBasis_unit from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2

private theorem pair_phase_exists (H : CMatrix Qubit Qubit) (hH : H.IsHermitian) :
    ∃ v : ℂ, star v * v = 1 ∧
      let X := (pairBasis v)ᴴ * pauliY * pairBasis v
      (∀ j, X j j = 0) ∧ Matrix.trace (H * X) = 0 := by
  let z := H 0 1
  have hzStar : H 1 0 = star z := by
    simpa only [z, Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq 1) 0).symm
  let v : ℂ := if z = 0 then 1 else star z / (‖z‖ : ℂ)
  have hstar : star v = if z = 0 then 1 else z / (‖z‖ : ℂ) := by
    by_cases hz : z = 0 <;> simp [v, hz]
  have hV : star v * v = 1 := by
    rw [hstar]
    by_cases hz : z = 0
    · simp [v, hz]
    · have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      have hnorm : z * star z = (‖z‖ : ℂ) ^ 2 := by
        change z * (starRingEnd ℂ) z = _
        rw [Complex.mul_conj]
        exact_mod_cast (Complex.sq_norm z).symm
      simp only [v, if_neg hz]
      rw [div_mul_div_comm, hnorm, pow_two]
      exact div_self (mul_ne_zero hn hn)
  have hphase : z * v = star z * star v := by
    rw [hstar]
    by_cases hz : z = 0
    · simp [hz]
    · simp only [v, if_neg hz]
      ring
  refine ⟨v, hV, ?_⟩
  let X := (pairBasis v)ᴴ * pauliY * pairBasis v
  change (∀ j, X j j = 0) ∧ Matrix.trace (H * X) = 0
  have h₀ : X 0 0 = 0 := by simp [X, pairBasis, Matrix.mul_apply, Matrix.diagonal_apply, pauliY, Matrix.of_apply]
  have h₁ : X 1 1 = 0 := by simp [X, pairBasis, Matrix.mul_apply, Matrix.diagonal_apply, pauliY, Matrix.of_apply]
  have hx : X 0 1 = star v * -Complex.I := by
    simp [X, pairBasis, Matrix.mul_apply, Matrix.diagonal_apply, pauliY, Matrix.of_apply]
  have hy : X 1 0 = Complex.I * v := by
    simp [X, pairBasis, Matrix.mul_apply, Matrix.diagonal_apply, pauliY, Matrix.of_apply]
  constructor
  · intro j
    rcases fin2_cases j with rfl | rfl
    · exact h₀
    · exact h₁
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, h₀, h₁, hx, hy,
      mul_zero, zero_add, add_zero, hzStar]
    change z * (Complex.I * v) + star z * (star v * -Complex.I) = 0
    linear_combination Complex.I * hphase

private def wholePairPhase (v : ℂ) : CMatrix (Whole Qubit) (Whole Qubit) :=
  (1 : CMatrix Path Path) ⊗ₖ pairBasis v

private theorem wholePairPhase_unit (v : ℂ) (hv : star v * v = 1) :
    (wholePairPhase v)ᴴ * wholePairPhase v = 1 ∧ wholePairPhase v * (wholePairPhase v)ᴴ = 1 := by
  have h := pairBasis_unit v hv
  constructor <;> simp only [wholePairPhase, kronecker_conjTranspose, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, h.1, h.2, Matrix.one_kronecker_one]

/-- A phase change at the destination and the inverse phase change at the
source, with both frame choices explicit in the restriction. -/
def transportedPairRestriction {M : Type*} (eIn eOut : Qubit ↪ M) (vIn vOut : ℂ)
    (W : CMatrix (Whole M) (Whole M)) : CMatrix (Whole Qubit) (Whole Qubit) :=
  wholePairPhase vOut * pairRestriction eIn eOut W * (wholePairPhase vIn)ᴴ

/-- The intermediate component and its phase cancel only when both legs of
the product use that same frame. -/
theorem transportedPairRestriction_mul {M : Type*} [Fintype M]
    (eIn eMid eOut : Qubit ↪ M) (vIn vMid vOut : ℂ)
    (hv : star vMid * vMid = 1)
    (V W : CMatrix (Whole M) (Whole M))
    (hW : ∀ (p q : Path) (j : M) (k : Qubit),
      j ∉ Set.range eMid → W (p, j) (q, eIn k) = 0) :
    transportedPairRestriction eIn eOut vIn vOut (V * W) =
      transportedPairRestriction eMid eOut vMid vOut V *
        transportedPairRestriction eIn eMid vIn vMid W := by
  simp only [transportedPairRestriction, pairRestriction_mul eIn eMid eOut V W hW, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (wholePairPhase vMid)ᴴ, (wholePairPhase_unit vMid hv).1, Matrix.one_mul]

private theorem wholePairPhase_trace (v : ℂ) (hv : star v * v = 1)
    (X : CMatrix (Whole Qubit) (Whole Qubit)) :
    partialTraceRight (wholePairPhase v * X * (wholePairPhase v)ᴴ) = partialTraceRight X := by
  simpa only [wholePairPhase, Matrix.one_kronecker_one, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one] using
    partialTraceRight_conj_localWhole 1 1 (pairBasis v) (pairBasis_unit v hv).1 X

private theorem wholePairPhase_diagonal (v : ℂ) :
    wholePairPhase v = Matrix.diagonal (fun p : Whole Qubit => (![v, 1] : Qubit → ℂ) p.2) := by
  ext ⟨p, i⟩ ⟨q, j⟩
  by_cases hp : p = q <;> by_cases hi : i = j <;>
    simp [wholePairPhase, pairBasis, Matrix.kroneckerMap_apply, hp, hi]

private theorem wholePairPhase_diagonal_conj (v : ℂ) (hv : star v * v = 1)
    (X : CMatrix (Whole Qubit) (Whole Qubit)) (p : Whole Qubit) :
    (wholePairPhase v * X * (wholePairPhase v)ᴴ) p p = X p p := by
  rw [wholePairPhase_diagonal]
  simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.star_apply]
  rcases p with ⟨p, i⟩
  rcases fin2_cases i with rfl | rfl
  · simp only [fin2_vec_0]
    linear_combination X (p, 0) (p, 0) * hv
  · simp only [fin2_vec_1, star_one, one_mul, mul_one]

/-- For a fixed pair embedding, a Hermitian shadow generator admits a
unit-modulus phase making the input probe exactly Pauli Y. -/
theorem pairRestriction_canonical_phase {M : Type*} (H : CMatrix M M)
    (hH : H.IsHermitian) (e : Qubit ↪ M) :
    ∃ v : ℂ, star v * v = 1 ∧
      let D := Matrix.diagonal (![v, 1] : Qubit → ℂ)
      let X := Dᴴ * pauliY * D
      (∀ i, X i i = 0) ∧ Matrix.trace (H.submatrix e e * X) = 0 :=
  pair_phase_exists _ (hH.submatrix e)

/-- In compatible vertex phase frames, the canonical Pauli-Y probe is
annihilated along each admissible full-space path, in both matter and
population. -/
theorem transportedPairRestriction_annihilation
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (eIn eOut : Qubit ↪ Qubit × B) (vIn vOut : ℂ)
    (hvOut : star vOut * vOut = 1)
    (hProbe : let D := Matrix.diagonal (![vIn, 1] : Qubit → ℂ)
      let X := Dᴴ * pauliY * D
      (∀ i, X i i = 0) ∧ Matrix.trace (H.submatrix eIn eIn * X) = 0)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (hSupport : ∀ (p q : Path) (j : Qubit × B) (k : Qubit),
      j ∉ Set.range eOut → W (p, j) (q, eIn k) = 0) :
    let W₂ := transportedPairRestriction eIn eOut vIn vOut W
    partialTraceRight (W₂ * (ctx.ω.matrix ⊗ₖ pauliY) * W₂ᴴ) = 0 ∧
      ∀ k, Matrix.trace (compressedEffect ctx.ω.matrix W₂ k * pauliY) = 0 := by
  intro W₂
  let W₀ := pairRestriction eIn eOut W
  let X := (pairBasis vIn)ᴴ * pauliY * pairBasis vIn
  change (∀ i, X i i = 0) ∧ Matrix.trace (H.submatrix eIn eIn * X) = 0 at hProbe
  obtain ⟨hm, hp⟩ := pairRestriction_shadow_annihilation ctx H hKern eIn eOut W hW hSupport
    X hProbe.1 hProbe.2
  have hInput : (wholePairPhase vIn)ᴴ * (ctx.ω.matrix ⊗ₖ pauliY) * wholePairPhase vIn =
      ctx.ω.matrix ⊗ₖ X := by
    simp only [X, wholePairPhase, kronecker_conjTranspose, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hReturn : W₂ * (ctx.ω.matrix ⊗ₖ pauliY) * W₂ᴴ =
      wholePairPhase vOut * (W₀ * (ctx.ω.matrix ⊗ₖ X) * W₀ᴴ) * (wholePairPhase vOut)ᴴ := by
    rw [← hInput]
    simp only [W₂, W₀, transportedPairRestriction, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  constructor
  · rw [hReturn, wholePairPhase_trace vOut hvOut, hm]
  · intro k
    have hk := hp k
    rw [compressedEffect_trace_eq_diag_sum] at hk ⊢
    rw [hReturn]
    simpa only [wholePairPhase_diagonal_conj vOut hvOut] using hk


private theorem transportedPairRestriction_trace_return {M : Type*} [Fintype M] [DecidableEq M]
    (eIn eOut : Qubit ↪ M) (vIn vOut : ℂ)
    (hvIn : star vIn * vIn = 1) (hvOut : star vOut * vOut = 1)
    (W : CMatrix (Whole M) (Whole M))
    (hW : ∀ (p q : Path) (j : M) (k : Qubit),
      j ∉ Set.range eOut → W (p, j) (q, eIn k) = 0)
    (ω : CMatrix Path Path) (ρ : CMatrix M M)
    (hρ : ∀ i j, i ∉ Set.range eIn ∨ j ∉ Set.range eIn → ρ i j = 0) :
    let W₂ := transportedPairRestriction eIn eOut vIn vOut W
    let ρ₂ := pairBasis vIn * ρ.submatrix eIn eIn * (pairBasis vIn)ᴴ
    partialTraceRight (W * (ω ⊗ₖ ρ) * Wᴴ) = partialTraceRight (W₂ * (ω ⊗ₖ ρ₂) * W₂ᴴ) := by
  intro W₂ ρ₂
  let W₀ := pairRestriction eIn eOut W
  let L := wholePairPhase vIn
  let R := wholePairPhase vOut
  have hL : Lᴴ * L = 1 := (wholePairPhase_unit vIn hvIn).1
  have hInput : ω ⊗ₖ ρ₂ = L * (ω ⊗ₖ ρ.submatrix eIn eIn) * Lᴴ := by
    simp only [ρ₂, L, wholePairPhase, kronecker_conjTranspose, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hConj : W₂ * (ω ⊗ₖ ρ₂) * W₂ᴴ =
      R * (W₀ * (ω ⊗ₖ ρ.submatrix eIn eIn) * W₀ᴴ) * Rᴴ := by
    change (R * W₀ * Lᴴ) * _ * (R * W₀ * Lᴴ)ᴴ = _
    rw [hInput]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc Lᴴ, hL, Matrix.one_mul]
  rw [hConj, wholePairPhase_trace vOut hvOut]
  exact pair_component_partialTrace_eq eIn eOut W hW ω ρ hρ

/-- The original full-space word has PPT output on singleton-supported PSD
inputs, including when the word moves that singleton. -/
theorem strict_b2_singleton_component_quantumContext_ppt
    {B ι : Type} [Fintype B] [DecidableEq B] [Nonempty B] [DecidableEq ι]
    (ctx : QuantumContext B) (comp : Qubit × B → ι) (c : ι)
    (hSingleton : Fintype.card {i : Qubit × B // comp i = c} = 1)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hMono : ∀ l ∈ word, IsComponentMonomial comp l.toMatrix)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef)
    (hSupp : ∀ j k, comp j ≠ c ∨ comp k ≠ c → ρM j k = 0) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef :=
  isPSDProductSum_ppt
    (strict_b2_singleton_component_quantumContext_sep ctx comp c hSingleton word hWord hMono
      ρM hρM hSupp)

/-- A legal full-space word has a directed two-dimensional return for each
pair input component. The same frames give the canonical probe laws and
the equality of matter outputs on supported inputs. -/
theorem localCircuit_pair_component_canonical_return
    {B ι : Type} [Fintype B] [DecidableEq B] [Nonempty B] [DecidableEq ι]
    (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (comp : Qubit × B → ι) (c : ι)
    (hPair : Fintype.card {i : Qubit × B // comp i = c} = 2)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hMono : ∀ l ∈ word, IsComponentMonomial comp l.toMatrix) :
    ∃ (d : ι) (eIn eOut : Qubit ↪ Qubit × B) (vIn vOut : ℂ),
      (∀ i, i ∈ Set.range eIn ↔ comp i = c) ∧ (∀ i, i ∈ Set.range eOut ↔ comp i = d) ∧
      star vIn * vIn = 1 ∧ star vOut * vOut = 1 ∧
      let W₂ := transportedPairRestriction eIn eOut vIn vOut (localCircuit word)
      (W₂ᴴ * W₂ = 1 ∧ W₂ * W₂ᴴ = 1) ∧
      partialTraceRight (W₂ * (ctx.ω.matrix ⊗ₖ pauliY) * W₂ᴴ) = 0 ∧
      (∀ j, Matrix.trace (compressedEffect ctx.ω.matrix W₂ j * pauliY) = 0) ∧
      ∀ ρ : CMatrix (Qubit × B) (Qubit × B),
        (∀ i j, comp i ≠ c ∨ comp j ≠ c → ρ i j = 0) →
        let D := Matrix.diagonal (![vIn, 1] : Qubit → ℂ)
        let ρ₂ := D * ρ.submatrix eIn eIn * Dᴴ
        (ρ.PosSemidef → ρ₂.PosSemidef) ∧
        partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ) =
          partialTraceRight (W₂ * (ctx.ω.matrix ⊗ₖ ρ₂) * W₂ᴴ) := by
  obtain ⟨d, eIn, eOut, hIn, hOut, hSupport, hU, _⟩ :=
    localCircuit_pair_component_return ctx comp c hPair word hWord hMono
  obtain ⟨vIn, hvIn, hProbe⟩ := pairRestriction_canonical_phase H hH eIn
  obtain ⟨vOut, hvOut, _⟩ := pairRestriction_canonical_phase H hH eOut
  have hMem := localCircuit_mem_quantumContext ctx word hWord
  have hSupp (p q : Path) (j : Qubit × B) (k : Qubit)
      (hj : j ∉ Set.range eOut) : localCircuit word (p, j) (q, eIn k) = 0 :=
    hSupport p q j (eIn k) ((hIn _).mp ⟨k, rfl⟩) (fun he => hj ((hOut j).mpr he))
  obtain ⟨hMatter, hPop⟩ :=
    transportedPairRestriction_annihilation ctx H hKern eIn eOut vIn vOut hvOut hProbe _ hMem hSupp
  refine ⟨d, eIn, eOut, vIn, vOut, hIn, hOut, hvIn, hvOut, ?_, hMatter, hPop, ?_⟩
  · have hInU := wholePairPhase_unit vIn hvIn
    have hOutU := wholePairPhase_unit vOut hvOut
    exact unit_mul (unit_mul hOutU hU) (by simpa using ⟨hInU.2, hInU.1⟩)
  · intro ρ hρ
    refine ⟨fun hPSD => (hPSD.submatrix eIn).mul_mul_conjTranspose_same (pairBasis vIn), ?_⟩
    apply transportedPairRestriction_trace_return eIn eOut vIn vOut hvIn hvOut _ hSupp
    intro i j h
    exact hρ i j (h.imp (fun hi he => hi ((hIn i).mpr he)) (fun hj he => hj ((hIn j).mpr he)))


private def axisY : Fin 3 → ℝ := ![0, 1, 0]
private def axisZ : Fin 3 → ℝ := ![0, 0, 1]

private theorem axisZ_norm : normSq3 axisZ = 1 := by
  norm_num [axisZ, normSq3, dot3, fin3_vec_2]

private theorem TwoAngleKak.identity_axis_test (F : TwoAngleKak) (v : Fin 3 → ℝ)
    (h : partialTraceM2 (F.gate * ((1 : CMatrix Qubit Qubit) ⊗ₖ pauliVec v) * F.gateᴴ) = 0) :
    dot3 v ((blochRot F.VMᴴ).mulVec axisZ) = 0 := by
  have h0 : pauliVec (0 : Fin 3 → ℝ) = 0 := by simp [pauliVec]
  have hTest := F.kernel_law_of_trace_zero 0 v
    (by simp only [Matrix.mulVec_zero, Pi.zero_apply]) (by simpa only [h0, add_zero] using h)
  have hsx : 0 < Real.sin (2 * F.cx) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [F.cy_pos, F.cy_le])
      (by linarith [F.cx_le, Real.pi_pos])
  have hsy : 0 < Real.sin (2 * F.cy) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [F.cy_pos]) (by linarith [F.cy_le, F.cx_le, Real.pi_pos])
  simp only [traceKernelLaw, Matrix.mulVec_zero, Pi.zero_apply, zero_mul, add_zero, sub_zero] at hTest
  have hv := (mul_eq_zero.mp ((mul_eq_zero.mp hTest).resolve_right hsy.ne')).resolve_right hsx.ne'
  have hBack : (blochRot F.VM).mulVec ((blochRot F.VMᴴ).mulVec axisZ) = axisZ := by
    rw [blochRot_conjTranspose, Matrix.mulVec_mulVec, (blochRot_orthogonal F.VM F.vM).2,
      Matrix.one_mulVec]
  rw [← blochRot_dot F.VM F.vM, hBack]
  simp [dot3, axisZ, fin3_vec_2, hv]

open private pauliZ_unitary_closure3 from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2

private def TwoAngleKak.adj (F : TwoAngleKak) : TwoAngleKak where
  θ := -F.θ
  cx := F.cx
  cy := F.cy
  UA := F.VAᴴ * pauliZ
  UM := F.VMᴴ
  VA := pauliZ * F.UAᴴ
  VM := F.UMᴴ
  uA := unit_mul (by simpa using ⟨F.vA.2, F.vA.1⟩) pauliZ_unitary_closure3
  uM := by simpa using ⟨F.vM.2, F.vM.1⟩
  vA := unit_mul pauliZ_unitary_closure3 (by simpa using ⟨F.uA.2, F.uA.1⟩)
  vM := by simpa using ⟨F.uM.2, F.uM.1⟩
  cy_pos := F.cy_pos
  cy_le := F.cy_le
  cx_le := F.cx_le

private theorem TwoAngleKak.adj_gate (F : TwoAngleKak) : F.adj.gate = F.gateᴴ :=
  (caseC_adj_kak F.θ F.cx F.cy F.UA F.UM F.VA F.VM).symm

private theorem TwoAngleKak.diagonal_frames_for (g : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hU : gᴴ * g = 1 ∧ g * gᴴ = 1) (hC : ¬ IsCaseAB g)
    (a b c : ℝ) (hc : c ≠ a * b)
    (hAnn : partialTraceRight (localLiftA g * (omegaDiag a b c ⊗ₖ pauliY) * (localLiftA g)ᴴ) = 0) :
    ∃ F : TwoAngleKak, g = F.gate := by
  obtain ⟨hI, hZ⟩ := caseC_diagonal_depth1_trace_tests a b c hc g hAnn
  have hY : pauliVec axisY = pauliY := by simp [axisY, pauliVec]
  have hZ' : pauliVec axisZ = pauliZ := by simp [axisZ, pauliVec]
  have hn : normSq3 axisY = 1 := by norm_num [axisY, normSq3, dot3, fin3_vec_2]
  have ht : partialTraceM2
      (g * (((1 : CMatrix Qubit Qubit) + pauliVec axisZ) ⊗ₖ pauliVec axisY) * gᴴ) = 0 := by
    simp only [hY, hZ', Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul, partialTraceM2_add,
      hI, hZ, add_zero]
  obtain ⟨F, he, _, _⟩ := TwoAngleKak.exists_of_annihilation g hU hC axisZ axisY hn ht
  exact ⟨F, he⟩

private theorem swapPathMatrix_omegaDiag (a b c : ℝ) :
    swapPathMatrix (omegaDiag a b c) = omegaDiag b a c := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [swapPathMatrix, omegaDiag, Matrix.submatrix_apply, Equiv.prodComm_apply,
    Matrix.smul_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, smul_eq_mul, Prod.swap_prod_mk]
  ring

private theorem swap_genByLocal_annihilation
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit))) (ω : CMatrix Path Path)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (ω ⊗ₖ pauliY) * Wᴴ) = 0)
    (X : CMatrix (Whole Qubit) (Whole Qubit)) (hX : GenByLocal GB GA X) :
    partialTraceRight (X * (swapPathMatrix ω ⊗ₖ pauliY) * Xᴴ) = 0 := by
  have h := congrArg swapPathMatrix (hAnn _ (genByLocal_swap hX))
  have hPT (M : CMatrix (Whole Qubit) (Whole Qubit)) :
      swapPathMatrix (partialTraceRight M) = partialTraceRight (swapWholeMatrix M) := by
    ext ⟨a, b⟩ ⟨d, e⟩
    simp [partialTraceRight, swapPathMatrix, swapWholeMatrix, swapWholeEquiv]
  have hKr : swapWholeMatrix (ω ⊗ₖ pauliY) = swapPathMatrix ω ⊗ₖ pauliY := rfl
  rw [hPT, swapWholeMatrix_mul, swapWholeMatrix_mul, swapWholeMatrix_conjTranspose,
    swapWholeMatrix_involutive, hKr] at h
  simpa [swapPathMatrix] using h

private theorem swap_ann_2a (c : ℝ)
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag 0 0 c ⊗ₖ pauliY) * Wᴴ) = 0)
    (W : CMatrix (Whole Qubit) (Whole Qubit)) (hW : GenByLocal GB GA W) :
    partialTraceRight (W * (omegaDiag 0 0 c ⊗ₖ pauliY) * Wᴴ) = 0 := by
  have h := swap_genByLocal_annihilation GA GB (omegaDiag 0 0 c) hAnn W hW
  rwa [swapPathMatrix_omegaDiag] at h

private theorem TwoAngleKak.opposite_axis_test (G H : TwoAngleKak) (c : ℝ) (hc : c ≠ 0)
    (hG : partialTraceRight
      (localLiftA G.gate * (omegaDiag 0 0 c ⊗ₖ pauliY) * (localLiftA G.gate)ᴴ) = 0)
    (hHG : let W := localLiftB H.gate * localLiftA G.gate
      partialTraceRight (W * (omegaDiag 0 0 c ⊗ₖ pauliY) * Wᴴ) = 0) :
    dot3 ((blochRot G.UM).mulVec axisZ) ((blochRot H.VMᴴ).mulVec axisZ) = 0 := by
  have hc' : c ≠ (0 : ℝ) * 0 := by simpa using hc
  obtain ⟨_, hu, _⟩ := caseC_diagonal_depth2_trace_tests 0 0 c G.θ G.cx G.cy 0 hc'
    G.UA G.UM G.VA G.VM G.uA G.uM G.vA G.vM
    (by simpa using G.cy_pos.le) G.cy_pos G.cy_le G.cx_le H.gate hG hHG
  apply H.identity_axis_test
  simpa only [axisZ, Complex.ofReal_zero, zero_smul, add_zero] using hu

private theorem unit_axes_of_common_perp (u v w : Fin 3 → ℝ)
    (hu : normSq3 u = 1) (hv : normSq3 v = 1) (hw : normSq3 w ≠ 0)
    (huY : dot3 axisY u = 0) (hvY : dot3 axisY v = 0) (hwY : dot3 axisY w = 0)
    (huw : dot3 w u = 0) (hvw : dot3 w v = 0) : v = u ∨ v = -u := by
  have hu₁ : u 1 = 0 := by simpa [dot3, axisY, fin3_vec_2] using huY
  have hv₁ : v 1 = 0 := by simpa [dot3, axisY, fin3_vec_2] using hvY
  have hw₁ : w 1 = 0 := by simpa [dot3, axisY, fin3_vec_2] using hwY
  have hd : dot3 u v ^ 2 = 1 := by
    simp only [normSq3, dot3, hu₁, hv₁, hw₁, mul_zero, add_zero] at hu hv hw huw hvw ⊢
    have hDet : u 0 * v 2 - u 2 * v 0 = 0 := by
      apply (mul_eq_zero.mp (show (u 0 * v 2 - u 2 * v 0) * (w 0 * w 0 + w 2 * w 2) = 0 by
        linear_combination (w 0 * v 2 - w 2 * v 0) * huw -
          (w 0 * u 2 - w 2 * u 0) * hvw)).resolve_right hw
    linear_combination (v 0 * v 0 + v 2 * v 2) * hu + hv -
      (u 0 * v 2 - u 2 * v 0) * hDet
  have hPar := unit_parallel_of_dot_sq_eq_one u v hu hv hd
  have hFact : (dot3 u v - 1) * (dot3 u v + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hFact with h | h
  · left
    rw [show dot3 u v = 1 by linarith, one_smul] at hPar
    exact hPar
  · right
    rw [show dot3 u v = -1 by linarith, neg_one_smul] at hPar
    exact hPar


/-- In Case 2a, opposite Case C gates have perpendicular mediator axes.
On each gate the transported Cartan third axis agrees with its input axis
up to sign. These conclusions include maximal Cartan angles. -/
theorem caseC_case2a_opposite_axes
    (c : ℝ) (hc : c ≠ 0)
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (hGA : ∀ g ∈ GA, gᴴ ∈ GA) (hGB : ∀ h ∈ GB, hᴴ ∈ GB)
    (g h : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hg : g ∈ GA) (hh : h ∈ GB)
    (hgU : gᴴ * g = 1 ∧ g * gᴴ = 1) (hhU : hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hgC : ¬ IsCaseAB g) (hhC : ¬ IsCaseAB h)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag 0 0 c ⊗ₖ pauliY) * Wᴴ) = 0) :
    ∃ (θg xg yg θh xh yh : ℝ)
      (Ag Mg Bg Ng Ah Mh Bh Nh : CMatrix Qubit Qubit),
      0 < yg ∧ yg ≤ xg ∧ xg ≤ Real.pi / 4 ∧
      0 < yh ∧ yh ≤ xh ∧ xh ≤ Real.pi / 4 ∧
      g = Complex.exp (Complex.I * (θg : ℂ)) •
        ((Ag ⊗ₖ Mg) * kakCore xg yg 0 * (Bg ⊗ₖ Ng)) ∧
      h = Complex.exp (Complex.I * (θh : ℂ)) •
        ((Ah ⊗ₖ Mh) * kakCore xh yh 0 * (Bh ⊗ₖ Nh)) ∧
      (∀ U ∈ ({Ag, Mg, Bg, Ng, Ah, Mh, Bh, Nh} : Set (CMatrix Qubit Qubit)),
        Uᴴ * U = 1 ∧ U * Uᴴ = 1) ∧
      let u := (blochRot Mg).mulVec ![0, 0, 1]
      let v := (blochRot Mh).mulVec ![0, 0, 1]
      let u' := (blochRot Ngᴴ).mulVec ![0, 0, 1]
      let v' := (blochRot Nhᴴ).mulVec ![0, 0, 1]
      dot3 ![0, 1, 0] u = 0 ∧ dot3 ![0, 1, 0] v = 0 ∧ dot3 u v = 0 ∧
      (u' = u ∨ u' = -u) ∧ (v' = v ∨ v' = -v) := by
  have hs := swap_ann_2a c GA GB hAnn
  obtain ⟨G, rfl⟩ :=
    TwoAngleKak.diagonal_frames_for g hgU hgC 0 0 c (by simpa using hc) (hAnn _ (genByLocal_siteA hg))
  obtain ⟨H, rfl⟩ :=
    TwoAngleKak.diagonal_frames_for h hhU hhC 0 0 c (by simpa using hc) (hs _ (genByLocal_siteA hh))
  have hGAdj : G.adj.gate ∈ GA := by rw [G.adj_gate]; exact hGA _ hg
  have hHAdj : H.adj.gate ∈ GB := by rw [H.adj_gate]; exact hGB _ hh
  have hgH := G.opposite_axis_test H c hc (hAnn _ (genByLocal_siteA hg))
    (hAnn _ (GenByLocal.mul_siteB hh (genByLocal_siteA hg)))
  have hgHAdj := G.opposite_axis_test H.adj c hc (hAnn _ (genByLocal_siteA hg))
    (hAnn _ (GenByLocal.mul_siteB hHAdj (genByLocal_siteA hg)))
  have hhG := H.opposite_axis_test G c hc (hs _ (genByLocal_siteA hh))
    (hs _ (GenByLocal.mul_siteB hg (genByLocal_siteA hh)))
  have hhGAdj := H.opposite_axis_test G.adj c hc (hs _ (genByLocal_siteA hh))
    (hs _ (GenByLocal.mul_siteB hGAdj (genByLocal_siteA hh)))
  have hP (F : TwoAngleKak)
      (h : partialTraceRight
        (localLiftA F.gate * (omegaDiag 0 0 c ⊗ₖ pauliY) * (localLiftA F.gate)ᴴ) = 0) :
      dot3 axisY ((blochRot F.VMᴴ).mulVec axisZ) = 0 := by
    apply F.identity_axis_test
    simpa [axisY, pauliVec] using
      (caseC_diagonal_depth1_trace_tests 0 0 c (by simpa using hc) F.gate h).1
  let u := (blochRot G.UM).mulVec axisZ
  let v := (blochRot H.UM).mulVec axisZ
  let u' := (blochRot G.VMᴴ).mulVec axisZ
  let v' := (blochRot H.VMᴴ).mulVec axisZ
  have hu : normSq3 u = 1 := (blochRot_dot G.UM G.uM _ _).trans axisZ_norm
  have hv : normSq3 v = 1 := (blochRot_dot H.UM H.uM _ _).trans axisZ_norm
  have hu' : normSq3 u' = 1 :=
    (blochRot_dot G.VMᴴ G.adj.uM _ _).trans axisZ_norm
  have hv' : normSq3 v' = 1 :=
    (blochRot_dot H.VMᴴ H.adj.uM _ _).trans axisZ_norm
  have huY : dot3 axisY u = 0 := by
    simpa only [u, TwoAngleKak.adj, Matrix.conjTranspose_conjTranspose] using
      hP G.adj (hAnn _ (genByLocal_siteA hGAdj))
  have hvY : dot3 axisY v = 0 := by
    simpa only [v, TwoAngleKak.adj, Matrix.conjTranspose_conjTranspose] using
      hP H.adj (hs _ (genByLocal_siteA hHAdj))
  have hu'Y : dot3 axisY u' = 0 := hP G (hAnn _ (genByLocal_siteA hg))
  have hv'Y : dot3 axisY v' = 0 := hP H (hs _ (genByLocal_siteA hh))
  have huv : dot3 u v = 0 := by
    simpa only [u, v, TwoAngleKak.adj, Matrix.conjTranspose_conjTranspose] using hgHAdj
  have hvu : dot3 v u = 0 := by
    simpa only [u, v, TwoAngleKak.adj, Matrix.conjTranspose_conjTranspose] using hhGAdj
  refine ⟨G.θ, G.cx, G.cy, H.θ, H.cx, H.cy, G.UA, G.UM, G.VA, G.VM, H.UA, H.UM, H.VA, H.VM,
    G.cy_pos, G.cy_le, G.cx_le, H.cy_pos, H.cy_le, H.cx_le, rfl, rfl, ?_, huY, hvY, huv,
    unit_axes_of_common_perp u u' v hu hu' (by simp [hv]) huY hu'Y hvY hvu hhG,
    unit_axes_of_common_perp v v' u hv hv' (by simp [hu]) hvY hv'Y huY huv hgH⟩
  intro U hU
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hU
  rcases hU with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact G.uA
  · exact G.uM
  · exact G.vA
  · exact G.vM
  · exact H.uA
  · exact H.uM
  · exact H.vA
  · exact H.vM


private theorem omegaDiag_product (a b : ℝ) :
    omegaDiag a b (a * b) =
      ((1 / 2 : ℂ) • (1 + (a : ℂ) • pauliZ)) ⊗ₖ ((1 / 2 : ℂ) • (1 + (b : ℂ) • pauliZ)) := by
  simp only [omegaDiag, Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.add_kronecker,
    Matrix.kronecker_add, smul_smul, smul_add]
  norm_num
  module

/-- Applies the existing Case 1b barriers once the angle classification
has identified the Case C pairs. -/
theorem caseC_case1b_ppt_of_pair_iswap
    (a b : ℝ) (ha : 0 < a ∧ a ≤ 1) (hb : 0 < b ∧ b ≤ 1)
    (hPSD : (omegaDiag a b (a * b)).PosSemidef)
    (hSep : IsPSDProductSum (omegaDiag a b (a * b)))
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (hGAu : ∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hGAm : ∀ g ∈ GA, ∀ g' ∈ GA, g * g' ∈ GA)
    (hGAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (hGBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hGBm : ∀ h ∈ GB, ∀ h' ∈ GB, h * h' ∈ GB)
    (hGBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (hClassify : ∀ g ∈ GA, ∀ h ∈ GB, ¬ IsCaseAB g → ¬ IsCaseAB h → IsIswapU g ∧ IsIswapU h)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b (a * b) ⊗ₖ pauliY) * Wᴴ) = 0)
    (W : CMatrix (Whole Qubit) (Whole Qubit)) (hW : GenByLocal GA GB W)
    (ρ : CMatrix Qubit Qubit) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (W * (omegaDiag a b (a * b) ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  have hDiag (x y : ℝ) : omegaDiag x y (x * y) = (1 / 4 : ℂ) •
      ((1 : CMatrix Path Path) + (x : ℂ) • (pauliZ ⊗ₖ (1 : CMatrix Qubit Qubit)) +
       (y : ℂ) • ((1 : CMatrix Qubit Qubit) ⊗ₖ pauliZ) + ((x * y : ℝ) : ℂ) • (pauliZ ⊗ₖ pauliZ)) := by
    simp only [omegaDiag, Matrix.one_kronecker_one, one_div]
  by_cases hA : ∀ g ∈ GA, IsCaseAB g
  · by_cases hB : ∀ h ∈ GB, IsCaseAB h
    · exact caseAB_case1b_ppt GA GB hGAu hGAm hGAa hA hGBu hGBm hGBa hB
        a b ha hb _ hPSD hSep (omegaDiag_product a b) hAnn W hW ρ hρ
    · push_neg at hB
      obtain ⟨g, hg, hgC⟩ := hB
      apply ppt_of_swap_sites GA GB (omegaDiag a b (a * b)) _ W hW ρ hρ
      intro W' hW' ρ' hρ'
      have hSwap : swapPathMatrix (omegaDiag a b (a * b)) = omegaDiag b a (b * a) := by
        rw [swapPathMatrix_omegaDiag, mul_comm a b]
      rw [hSwap]
      have hPSD' : (omegaDiag b a (b * a)).PosSemidef := by
        rw [← hSwap]
        exact hPSD.submatrix (Equiv.prodComm Qubit Qubit)
      have hSep' : IsPSDProductSum (omegaDiag b a (b * a)) := by
        rw [← hSwap]
        exact isPSDProductSum_swap hSep
      have hAnn' := swap_genByLocal_annihilation GA GB (omegaDiag a b (a * b)) hAnn
      rw [hSwap] at hAnn'
      exact caseC_case1b_caseAB_ppt GB GA hGBu hGBa hGAu hGAm hGAa hA b a hb.1 ha.1 _ hPSD' hSep'
        (hDiag b a) hAnn' g hg hgC W' hW' ρ' hρ'
  · push_neg at hA
    obtain ⟨g, hg, hgC⟩ := hA
    by_cases hB : ∀ h ∈ GB, IsCaseAB h
    · exact caseC_case1b_caseAB_ppt GA GB hGAu hGAa hGBu hGBm hGBa hB a b ha.1 hb.1 _ hPSD hSep
        (hDiag a b) hAnn g hg hgC W hW ρ hρ
    · push_neg at hB
      obtain ⟨h, hh, hhC⟩ := hB
      have hIsoA (u) (hu : u ∈ GA) (hC : ¬ IsCaseAB u) := (hClassify u hu h hh hC hhC).1
      have hIsoB (u) (hu : u ∈ GB) (hC : ¬ IsCaseAB u) := (hClassify g hg u hu hgC hC).2
      exact iswap_pair_forces_real_ppt a b (a * b) (Or.inl ha.1.ne') (Or.inl ha.1.ne')
        (Or.inl hb.1.ne') hPSD GA GB hGAu hGBu hGAm hGAa hGBm hGBa hIsoA hIsoB
        g h hg hh (hIsoA g hg hgC) (hIsoB h hh hhC) hAnn W hW ρ hρ


/-- The rank-at-most-two PPT statement in the canonical two-level mediator
frame, with Pauli Y in the matter kernel for every generated word. -/
def D2RankLe2Ppt : Prop :=
  ∀ (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit))),
    (∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1) →
    (∀ g ∈ GA, ∀ g' ∈ GA, g * g' ∈ GA) →
    (∀ g ∈ GA, gᴴ ∈ GA) →
    (∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1) →
    (∀ h ∈ GB, ∀ h' ∈ GB, h * h' ∈ GB) →
    (∀ h ∈ GB, hᴴ ∈ GB) →
    ∀ (ω : CMatrix Path Path), IsRankLe2Sep ω → IsNonDegenSep ω →
    (∀ W, GenByLocal GA GB W → partialTraceRight (W * (ω ⊗ₖ pauliY) * Wᴴ) = 0) →
    ∀ W, GenByLocal GA GB W → ∀ ρ : CMatrix Qubit Qubit, ρ.PosSemidef →
      (Classification.partialTranspose (partialTraceRight (W * (ω ⊗ₖ ρ) * Wᴴ))).PosSemidef

/-- A gate preserves the pair subspace and its orthogonal complement. -/
def PreservesPair {M : Type*} (e : Qubit ↪ M)
    (W : CMatrix (Whole M) (Whole M)) : Prop :=
  ∀ (p q : Path) (i j : M), ((i ∈ Set.range e) ↔ (j ∈ Set.range e)) ∨ W (p, i) (q, j) = 0

private theorem preservesPair_one {M : Type*} [DecidableEq M] (e : Qubit ↪ M) :
    PreservesPair e 1 := by
  intro p q i j
  by_cases hj : i = j
  · subst j
    exact Or.inl Iff.rfl
  · right
    rw [Matrix.one_apply_ne]
    exact fun h => hj (congrArg Prod.snd h)

private theorem PreservesPair.mul {M : Type*} [Fintype M] {e : Qubit ↪ M}
    {V W : CMatrix (Whole M) (Whole M)} (hV : PreservesPair e V) (hW : PreservesPair e W) :
    PreservesPair e (V * W) := by
  intro p q i j
  by_cases hij : (i ∈ Set.range e) ↔ (j ∈ Set.range e)
  · exact Or.inl hij
  · right
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun ⟨r, k⟩ _ => ?_
    rcases hV p r i k with hk | hv
    · rcases hW r q k j with hk' | hw
      · exact (hij (hk.trans hk')).elim
      · simp only [hw, mul_zero]
    · simp only [hv, zero_mul]

private theorem PreservesPair.adj {M : Type*} {e : Qubit ↪ M}
    {W : CMatrix (Whole M) (Whole M)} (hW : PreservesPair e W) : PreservesPair e Wᴴ := by
  intro p q i j
  rcases hW q p j i with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by simp only [Matrix.conjTranspose_apply, h, star_zero])

private theorem PreservesPair.support {M : Type*} {e : Qubit ↪ M}
    {W : CMatrix (Whole M) (Whole M)} (hW : PreservesPair e W)
    (p q : Path) (i : M) (j : Qubit) (hi : i ∉ Set.range e) : W (p, i) (q, e j) = 0 :=
  (hW p q i (e j)).resolve_left fun h => hi (h.mpr ⟨j, rfl⟩)

open private pair_component_restrict_unitary singlePair_ppt_of_canonical from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2

private theorem transportedPairRestriction_one {M : Type*} [DecidableEq M]
    (e : Qubit ↪ M) (v : ℂ) (hv : star v * v = 1) :
    transportedPairRestriction e e v v 1 = 1 := by
  have h : pairRestriction e e (1 : CMatrix (Whole M) (Whole M)) = 1 := by
    ext ⟨p, i⟩ ⟨q, j⟩
    simp only [pairRestriction, Matrix.one_apply, Prod.mk.injEq, e.injective.eq_iff]
  rw [transportedPairRestriction, h, Matrix.mul_one, (wholePairPhase_unit v hv).2]

private theorem transportedPairRestriction_adj {M : Type*} [Fintype M]
    (e : Qubit ↪ M) (v : ℂ) (W : CMatrix (Whole M) (Whole M)) :
    transportedPairRestriction e e v v Wᴴ = (transportedPairRestriction e e v v W)ᴴ := by
  have h : pairRestriction e e Wᴴ = (pairRestriction e e W)ᴴ := rfl
  simp only [transportedPairRestriction, h, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

private theorem transportedPairRestriction_siteA {M : Type*} (e : Qubit ↪ M)
    (v : ℂ) (U : CMatrix (Qubit × M) (Qubit × M)) :
    ∃ g, transportedPairRestriction e e v v (localLiftA U) = localLiftA g := by
  let V := (1 : CMatrix Qubit Qubit) ⊗ₖ pairBasis v
  have hV : wholePairPhase v = localLiftA V := by
    ext ⟨⟨a, b⟩, i⟩ ⟨⟨c, d⟩, j⟩
    simp only [wholePairPhase, V, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Prod.mk.injEq, localLiftA_apply]
    by_cases ha : a = c <;> by_cases hb : b = d <;> simp [ha, hb]
  rw [transportedPairRestriction, hV, pairRestriction_localLiftA,
    localLiftA_conjTranspose, localLiftA_mul, localLiftA_mul]
  exact ⟨_, rfl⟩

private theorem transportedPairRestriction_siteB {M : Type*} (e : Qubit ↪ M)
    (v : ℂ) (U : CMatrix (Qubit × M) (Qubit × M)) :
    ∃ g, transportedPairRestriction e e v v (localLiftB U) = localLiftB g := by
  let V := (1 : CMatrix Qubit Qubit) ⊗ₖ pairBasis v
  have hV : wholePairPhase v = localLiftB V := by
    ext ⟨⟨a, b⟩, i⟩ ⟨⟨c, d⟩, j⟩
    simp only [wholePairPhase, V, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Prod.mk.injEq, localLiftB_apply]
    by_cases ha : a = c <;> by_cases hb : b = d <;> simp [ha, hb]
  rw [transportedPairRestriction, hV, pairRestriction_localLiftB,
    localLiftB_conjTranspose, localLiftB_mul, localLiftB_mul]
  exact ⟨_, rfl⟩

/-- A literal word whose letters fix an embedded pair reduces to closed
two-dimensional local alphabets. The hypotheses on the probe follow from
the literal kernel law. -/
theorem quantumContext_fixed_pair_ppt_of_d2
    (canonical : D2RankLe2Ppt) {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hRank : IsRankLe2Sep ctx.ω.matrix)
    (e : Qubit ↪ Qubit × B) (word : List (LocalLetter B))
    (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hFix : ∀ l ∈ word, PreservesPair e l.toMatrix)
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef)
    (hSupport : ∀ i j, i ∉ Set.range e ∨ j ∉ Set.range e → ρ i j = 0) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef := by
  obtain ⟨v, hv, hProbe⟩ := pairRestriction_canonical_phase H hH e
  let restrict := transportedPairRestriction e e v v
  let K : Set (CMatrix (Whole Qubit) (Whole Qubit)) :=
    { U | ∃ W ∈ ctx.G, PreservesPair e W ∧ restrict W = U }
  have hOne : (1 : CMatrix (Whole Qubit) (Whole Qubit)) ∈ K :=
    ⟨1, ctx.hG_one, preservesPair_one e, transportedPairRestriction_one e v hv⟩
  have hResMul {X Y : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))}
      (hY : PreservesPair e Y) : restrict (X * Y) = restrict X * restrict Y :=
    transportedPairRestriction_mul e e e v v v hv X Y hY.support
  have hMul (X Y) (hX : X ∈ K) (hY : Y ∈ K) : X * Y ∈ K := by
    obtain ⟨U, hU, hu, rfl⟩ := hX
    obtain ⟨V, hV, hv', rfl⟩ := hY
    exact ⟨U * V, ctx.hG_mul U hU V hV, hu.mul hv', hResMul hv'⟩
  have hAdj (X) (hX : X ∈ K) : Xᴴ ∈ K := by
    obtain ⟨W, hW, hw, rfl⟩ := hX
    exact ⟨Wᴴ, ctx.hG_adj W hW, hw.adj, transportedPairRestriction_adj e v W⟩
  have hUnit (X) (hX : X ∈ K) : Xᴴ * X = 1 ∧ X * Xᴴ = 1 := by
    obtain ⟨W, hW, hw, rfl⟩ := hX
    have hU := (ctx.hG_unit W hW).1
    have hu := pair_component_restrict_unitary e e W hU hw.support
    have hPhase := wholePairPhase_unit v hv
    change (wholePairPhase v * pairRestriction e e W * (wholePairPhase v)ᴴ)ᴴ *
          (wholePairPhase v * pairRestriction e e W * (wholePairPhase v)ᴴ) = 1 ∧ _
    exact unit_mul (unit_mul hPhase hu) (by simpa using ⟨hPhase.2, hPhase.1⟩)
  let GA := {g | localLiftA g ∈ K}
  let GB := {g | localLiftB g ∈ K}
  have hGenK (X) (hX : GenByLocal GA GB X) : X ∈ K := by
    induction hX with
    | one => exact hOne
    | mul_siteA hg _ ih => exact hMul _ _ hg ih
    | mul_siteB hg _ ih => exact hMul _ _ hg ih
  have hAnn (X) (hX : GenByLocal GA GB X) :
      partialTraceRight (X * (ctx.ω.matrix ⊗ₖ pauliY) * Xᴴ) = 0 := by
    obtain ⟨W, hW, hw, rfl⟩ := hGenK X hX
    exact (transportedPairRestriction_annihilation ctx H hKern e e v v hv hProbe W hW hw.support).1
  have hGen : GenByLocal GA GB (restrict (localCircuit word)) := by
    clear hSupport
    have go (s : List (LocalLetter B)) (hm : ∀ l ∈ s, l.toMatrix ∈ ctx.G)
        (hf : ∀ l ∈ s, PreservesPair e l.toMatrix) : GenByLocal GA GB (restrict (localCircuit s)) := by
      induction s with
      | nil =>
        rw [localCircuit, show restrict 1 = 1 from transportedPairRestriction_one e v hv]
        exact GenByLocal.one
      | cons l s ih =>
        have hp := hf l List.mem_cons_self
        have hK : restrict l.toMatrix ∈ K := ⟨l.toMatrix, hm l List.mem_cons_self, hp, rfl⟩
        have hs := ih (fun k hk => hm k (List.mem_cons_of_mem _ hk))
          (fun k hk => hf k (List.mem_cons_of_mem _ hk))
        rw [localCircuit, hResMul hp]
        cases l with
        | siteA U =>
          obtain ⟨g, hg⟩ := transportedPairRestriction_siteA e v U
          change restrict (localLiftA U) = _ at hg
          rw [LocalLetter.toMatrix, hg] at hK ⊢
          exact genByLocal_mul hs (genByLocal_siteA hK)
        | siteB U =>
          obtain ⟨g, hg⟩ := transportedPairRestriction_siteB e v U
          change restrict (localLiftB U) = _ at hg
          rw [LocalLetter.toMatrix, hg] at hK ⊢
          exact genByLocal_mul hs (genByLocal_siteB hK)
    exact go word hWord hFix
  have hWordFix : PreservesPair e (localCircuit word) := by
    have go (s : List (LocalLetter B)) (hf : ∀ l ∈ s, PreservesPair e l.toMatrix) :
        PreservesPair e (localCircuit s) := by
      induction s with
      | nil => exact preservesPair_one e
      | cons l s ih =>
        rw [localCircuit]
        exact PreservesPair.mul
          (ih fun k hk => hf k (List.mem_cons_of_mem _ hk)) (hf l List.mem_cons_self)
    exact go word hFix
  rw [transportedPairRestriction_trace_return e e v v hv hv _ hWordFix.support _ _ hSupport]
  apply canonical GA GB ?_ ?_ ?_ ?_ ?_ ?_ ctx.ω.matrix hRank (quantumContext_nonDegen_of_hTO ctx)
    hAnn _ hGen _ ((hρ.submatrix e).mul_mul_conjTranspose_same (pairBasis v))
  · intro g hg
    obtain ⟨hl, hr⟩ := hUnit (localLiftA g) hg
    have hL (x : CMatrix (Qubit × Qubit) (Qubit × Qubit)) :
        (fun p q : Qubit × Qubit => localLiftA x ((p.1, 0), p.2) ((q.1, 0), q.2)) = x := by
      ext p q
      simp
    simp only [localLiftA_conjTranspose, localLiftA_mul, ← localLiftA_one] at hl hr
    exact ⟨by simpa only [hL] using congrArg (fun X : CMatrix (Whole Qubit) (Whole Qubit) =>
          fun p q : Qubit × Qubit => X ((p.1, 0), p.2) ((q.1, 0), q.2)) hl,
      by simpa only [hL] using congrArg (fun X : CMatrix (Whole Qubit) (Whole Qubit) =>
          fun p q : Qubit × Qubit => X ((p.1, 0), p.2) ((q.1, 0), q.2)) hr⟩
  · intro g hg g' hg'
    change localLiftA (g * g') ∈ K
    rw [← localLiftA_mul]
    exact hMul _ _ hg hg'
  · intro g hg
    change localLiftA gᴴ ∈ K
    rw [← localLiftA_conjTranspose]
    exact hAdj _ hg
  · intro g hg
    obtain ⟨hl, hr⟩ := hUnit (localLiftB g) hg
    have hL (x : CMatrix (Qubit × Qubit) (Qubit × Qubit)) :
        (fun p q : Qubit × Qubit => localLiftB x ((0, p.1), p.2) ((0, q.1), q.2)) = x := by
      ext p q
      simp
    simp only [localLiftB_conjTranspose, localLiftB_mul, ← localLiftB_one] at hl hr
    exact ⟨by simpa only [hL] using congrArg (fun X : CMatrix (Whole Qubit) (Whole Qubit) =>
          fun p q : Qubit × Qubit => X ((0, p.1), p.2) ((0, q.1), q.2)) hl,
      by simpa only [hL] using congrArg (fun X : CMatrix (Whole Qubit) (Whole Qubit) =>
          fun p q : Qubit × Qubit => X ((0, p.1), p.2) ((0, q.1), q.2)) hr⟩
  · intro g hg g' hg'
    change localLiftB (g * g') ∈ K
    rw [← localLiftB_mul]
    exact hMul _ _ hg hg'
  · intro g hg
    change localLiftB gᴴ ∈ K
    rw [← localLiftB_conjTranspose]
    exact hAdj _ hg

/-- The literal one-pair reduction, parameterized by the canonical theorem. -/
theorem quantumContext_single_pair_ppt_of_d2
    (canonical : D2RankLe2Ppt) {B : Type} [Fintype B] [DecidableEq B] [Unique B]
    (ctx : QuantumContext B) (hRank : IsRankLe2Sep ctx.ω.matrix) (hNotB1 : ¬ IsDiagonalB1 ctx)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρ : Density (Qubit × B)) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ.matrix) * (localCircuit word)ᴴ))).PosSemidef :=
  singlePair_ppt_of_canonical canonical ctx hRank hNotB1 word hWord ρ


private theorem TwoAngleKak.sin_x_pos (F : TwoAngleKak) : 0 < Real.sin (2 * F.cx) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [F.cy_pos, F.cy_le])
    (by linarith [F.cx_le, Real.pi_pos])

private theorem TwoAngleKak.sin_y_pos (F : TwoAngleKak) : 0 < Real.sin (2 * F.cy) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [F.cy_pos])
    (by linarith [F.cy_le, F.cx_le, Real.pi_pos])

private theorem TwoAngleKak.diagonal_bias_data (F : TwoAngleKak) (a b c : ℝ) (hc : c ≠ a * b)
    (h : partialTraceRight
      (localLiftA F.gate * (omegaDiag a b c ⊗ₖ pauliY) * (localLiftA F.gate)ᴴ) = 0) :
    let z := (blochRot F.VA).mulVec axisZ
    let m := (blochRot F.VM).mulVec axisY
    z 2 = 0 ∧ m 2 = 0 ∧
    z 0 * Real.cos (2 * F.cx) * Real.sin (2 * F.cy) * m 1 =
      z 1 * Real.sin (2 * F.cx) * Real.cos (2 * F.cy) * m 0 :=
  (diagonal_depth1_lock a b c F.θ F.cx F.cy 0 hc F.UA F.UM F.VA F.VM
    F.uA F.uM F.vA F.vM (by simpa using F.cy_pos.le) F.cy_pos F.cy_le F.cx_le h).2

private theorem TwoAngleKak.weighted_axis_trace (F : TwoAngleKak) (b : ℝ)
    (hz : (blochRot F.VA).mulVec axisZ 2 = 0) (v : Fin 3 → ℝ)
    (h : partialTraceM2 (F.gate * (((1 : CMatrix Qubit Qubit) + (b : ℂ) • pauliZ) ⊗ₖ pauliVec v) *
      F.gateᴴ) = 0) :
    traceKernelLaw F.cx F.cy (b • (blochRot F.VA).mulVec axisZ) ((blochRot F.VM).mulVec v) := by
  have hPauli : pauliVec axisZ = pauliZ := by simp [axisZ, pauliVec]
  simpa only [Matrix.mulVec_smul] using F.kernel_law_of_trace_zero (b • axisZ) v
    (by simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hz, mul_zero])
    (by simpa only [pauliVec_smul, hPauli] using h)

private theorem dot_axisZ_eq (F : TwoAngleKak) (v : Fin 3 → ℝ) :
    dot3 v ((blochRot F.VMᴴ).mulVec axisZ) = (blochRot F.VM).mulVec v 2 := by
  rw [← blochRot_dot F.VM F.vM, blochRot_conjTranspose, Matrix.mulVec_mulVec,
    (blochRot_orthogonal F.VM F.vM).2, Matrix.one_mulVec]
  simp [dot3, axisZ, fin3_vec_2]

private theorem TwoAngleKak.biased_max_angle (F : TwoAngleKak) (b : ℝ) (hb : b ≠ 0)
    (hz : (blochRot F.VA).mulVec axisZ 2 = 0)
    (hm : (blochRot F.VM).mulVec axisY 2 = 0)
    (hDual :
      ((blochRot F.VA).mulVec axisZ) 0 * Real.cos (2 * F.cx) * Real.sin (2 * F.cy) *
        ((blochRot F.VM).mulVec axisY) 1 =
      ((blochRot F.VA).mulVec axisZ) 1 * Real.sin (2 * F.cx) * Real.cos (2 * F.cy) *
        ((blochRot F.VM).mulVec axisY) 0)
    (u : Fin 3 → ℝ) (hu : normSq3 u = 1) (huY : dot3 u axisY = 0)
    (huZ : dot3 u ((blochRot F.VMᴴ).mulVec axisZ) = 0)
    (hAnn : partialTraceM2 (F.gate * (((1 : CMatrix Qubit Qubit) + (b : ℂ) • pauliZ) ⊗ₖ
      pauliVec u) * F.gateᴴ) = 0) :
    F.cx = Real.pi / 4 := by
  let z := (blochRot F.VA).mulVec axisZ
  let m := (blochRot F.VM).mulVec axisY
  let w := (blochRot F.VM).mulVec u
  let p := z 0 * Real.cos (2 * F.cx) * Real.sin (2 * F.cy)
  let q := z 1 * Real.sin (2 * F.cx) * Real.cos (2 * F.cy)
  have hw₂ : w 2 = 0 := (dot_axisZ_eq F u).symm.trans huZ
  have hwm : dot3 w m = 0 := (blochRot_dot F.VM F.vM u axisY).trans huY
  have hwu : normSq3 w = 1 := (blochRot_dot F.VM F.vM u u).trans hu
  have hmNorm : normSq3 m = 1 := (blochRot_dot F.VM F.vM axisY axisY).trans
    (by norm_num [normSq3, dot3, axisY, fin3_vec_2])
  have hzNorm : normSq3 z = 1 := (blochRot_dot F.VA F.vA axisZ axisZ).trans axisZ_norm
  have hEqM : p * m 1 - q * m 0 = 0 := sub_eq_zero.mpr hDual
  have hEqW : p * w 1 - q * w 0 = 0 := by
    have ht := F.weighted_axis_trace b hz u hAnn
    change traceKernelLaw F.cx F.cy (b • z) w at ht
    simp only [traceKernelLaw, hw₂, zero_mul, zero_add, Pi.smul_apply, smul_eq_mul] at ht
    apply (mul_eq_zero.mp (show b * (p * w 1 - q * w 0) = 0 by
      dsimp only [p, q]; linear_combination ht)).resolve_left hb
  have hp : p = 0 := by
    change m 2 = 0 at hm
    simp only [normSq3, dot3, hw₂, hm, mul_zero, add_zero] at hwm hwu hmNorm
    have hDet : (w 0 * m 1 - w 1 * m 0) ^ 2 = 1 := by
      linear_combination (m 0 * m 0 + m 1 * m 1) * hwu + hmNorm -
        (w 0 * m 0 + w 1 * m 1) * hwm
    have hNe : w 0 * m 1 - w 1 * m 0 ≠ 0 := by
      intro he
      rw [he] at hDet
      norm_num at hDet
    apply (mul_eq_zero.mp (show p * (w 0 * m 1 - w 1 * m 0) = 0 by
      linear_combination w 0 * hEqM - m 0 * hEqW)).resolve_right hNe
  by_contra hlt
  have hcx_lt : F.cx < Real.pi / 4 := lt_of_le_of_ne F.cx_le hlt
  have hcX : 0 < Real.cos (2 * F.cx) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [F.cy_pos, F.cy_le, Real.pi_pos], by linarith⟩
  have hcY : 0 < Real.cos (2 * F.cy) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [F.cy_pos, Real.pi_pos], by linarith [F.cy_le]⟩
  have hp0 : z 0 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right F.sin_y_pos.ne')).resolve_right hcX.ne'
  have hq : q = 0 := by
    rw [hp, zero_mul, zero_sub, neg_eq_zero] at hEqM hEqW
    by_contra hq
    have hm₀ := (mul_eq_zero.mp hEqM).resolve_left hq
    have hw₀ := (mul_eq_zero.mp hEqW).resolve_left hq
    change m 2 = 0 at hm
    simp only [normSq3, dot3, hm₀, hw₀, hm, hw₂, mul_zero, zero_add, add_zero] at hmNorm hwu hwm
    exact mul_ne_zero (by intro h; simp [h] at hwu) (by intro h; simp [h] at hmNorm) hwm
  have hp1 : z 1 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hq).resolve_right hcY.ne')).resolve_right F.sin_x_pos.ne'
  change z 2 = 0 at hz
  simp only [normSq3, dot3, hp0, hp1, hz, mul_zero, add_zero, zero_ne_one] at hzNorm

/-- If exactly the second site has a bias, an opposite Case C pair
forces the biased gate's larger Cartan angle to reach the Weyl boundary. -/
theorem caseC_case2b_biased_angle_pi_div_four
    (b c : ℝ) (hb : b ≠ 0) (hc : c ≠ 0)
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (hGAa : ∀ g ∈ GA, gᴴ ∈ GA) (hGBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (g h : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hg : g ∈ GA) (hh : h ∈ GB)
    (hgU : gᴴ * g = 1 ∧ g * gᴴ = 1) (hhU : hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hgC : ¬ IsCaseAB g) (hhC : ¬ IsCaseAB h)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag 0 b c ⊗ₖ pauliY) * Wᴴ) = 0) :
    ∃ (θ cy : ℝ) (UA UM VA VM : CMatrix Qubit Qubit),
      (UAᴴ * UA = 1 ∧ UA * UAᴴ = 1) ∧ (UMᴴ * UM = 1 ∧ UM * UMᴴ = 1) ∧
      (VAᴴ * VA = 1 ∧ VA * VAᴴ = 1) ∧ (VMᴴ * VM = 1 ∧ VM * VMᴴ = 1) ∧
      0 < cy ∧ cy ≤ Real.pi / 4 ∧
      h = Complex.exp (Complex.I * (θ : ℂ)) •
        ((UA ⊗ₖ UM) * kakCore (Real.pi / 4) cy 0 * (VA ⊗ₖ VM)) := by
  have hSAnn := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hSAnn
  have hc₀ : c ≠ (0 : ℝ) * b := by simpa using hc
  have hc₁ : c ≠ b * 0 := by simpa using hc
  obtain ⟨G, rfl⟩ :=
    TwoAngleKak.diagonal_frames_for g hgU hgC 0 b c hc₀ (hAnn _ (genByLocal_siteA hg))
  obtain ⟨H, rfl⟩ :=
    TwoAngleKak.diagonal_frames_for h hhU hhC b 0 c hc₁ (hSAnn _ (genByLocal_siteA hh))
  have hgA : G.adj.gate ∈ GA := by rw [G.adj_gate]; exact hGAa _ hg
  have hhA : H.adj.gate ∈ GB := by rw [H.adj_gate]; exact hGBa _ hh
  let u := (blochRot G.UM).mulVec axisZ
  have hNorm : normSq3 u = 1 := (blochRot_dot G.UM G.uM axisZ axisZ).trans axisZ_norm
  have hY : dot3 u axisY = 0 := by
    have hY' := (G.adj.diagonal_bias_data 0 b c hc₀ (hAnn _ (genByLocal_siteA hgA))).2.1
    have hx := (dot_axisZ_eq G.adj axisY).trans hY'
    change dot3 axisY ((blochRot G.UMᴴᴴ).mulVec axisZ) = 0 at hx
    rw [Matrix.conjTranspose_conjTranspose] at hx
    simp only [u, dot3, mul_comm] at hx ⊢
    exact hx
  have hZero : dot3 u ((blochRot H.VMᴴ).mulVec axisZ) = 0 := by
    obtain ⟨_, hu, _⟩ := caseC_diagonal_depth2_trace_tests b 0 c H.adj.θ H.adj.cx H.adj.cy 0 hc₁
      H.adj.UA H.adj.UM H.adj.VA H.adj.VM H.adj.uA H.adj.uM H.adj.vA H.adj.vM
      (by simpa using H.adj.cy_pos.le) H.adj.cy_pos H.adj.cy_le H.adj.cx_le G.adj.gate
      (hSAnn _ (genByLocal_siteA hhA))
      (hSAnn _ (GenByLocal.mul_siteB hgA (genByLocal_siteA hhA)))
    have hOrth := G.adj.identity_axis_test ((blochRot H.adj.UM).mulVec axisZ)
      (by simpa only [axisZ, Complex.ofReal_zero, zero_smul, add_zero] using hu)
    change dot3 ((blochRot H.VMᴴ).mulVec axisZ) ((blochRot G.UMᴴᴴ).mulVec axisZ) = 0 at hOrth
    rw [Matrix.conjTranspose_conjTranspose] at hOrth
    simp only [u, dot3, mul_comm] at hOrth ⊢
    exact hOrth
  obtain ⟨_, hWeighted, _⟩ := caseC_diagonal_depth2_trace_tests 0 b c G.θ G.cx G.cy 0 hc₀
    G.UA G.UM G.VA G.VM G.uA G.uM G.vA G.vM
    (by simpa using G.cy_pos.le) G.cy_pos G.cy_le G.cx_le H.gate
    (hAnn _ (genByLocal_siteA hg))
    (hAnn _ (GenByLocal.mul_siteB hh (genByLocal_siteA hg)))
  obtain ⟨hz, hm, hDual⟩ := H.diagonal_bias_data b 0 c hc₁ (hSAnn _ (genByLocal_siteA hh))
  have hMax := H.biased_max_angle b hb hz hm hDual u hNorm hY hZero hWeighted
  refine ⟨H.θ, H.cy, H.UA, H.UM, H.VA, H.VM, H.uA, H.uM, H.vA, H.vM,
    H.cy_pos, H.cy_le.trans H.cx_le, ?_⟩
  simp only [TwoAngleKak.gate, cartanGate, hMax]


private def TwoAngleKak.weightedTraceAxis (F : TwoAngleKak) (b : ℝ) : Fin 3 → ℝ :=
  let z := (blochRot F.VA).mulVec axisZ
  let sx := Real.sin (2 * F.cx)
  let sy := Real.sin (2 * F.cy)
  (blochRot F.VMᴴ).mulVec
    ![-b * z 1 * sx * Real.cos (2 * F.cy), b * z 0 * Real.cos (2 * F.cx) * sy, sx * sy]

private theorem TwoAngleKak.weighted_axis_orth (F : TwoAngleKak) (b : ℝ)
    (hz : (blochRot F.VA).mulVec axisZ 2 = 0)
    (v : Fin 3 → ℝ)
    (h : partialTraceM2 (F.gate * (((1 : CMatrix Qubit Qubit) + (b : ℂ) • pauliZ) ⊗ₖ
      pauliVec v) * F.gateᴴ) = 0) :
    dot3 (F.weightedTraceAxis b) v = 0 := by
  have he := F.weighted_axis_trace b hz v h
  unfold TwoAngleKak.weightedTraceAxis
  rw [← blochRot_dot F.VM F.vM, blochRot_conjTranspose, Matrix.mulVec_mulVec,
    (blochRot_orthogonal F.VM F.vM).2, Matrix.one_mulVec]
  simp only [dot3, fin3_vec_0, fin3_vec_1, fin3_vec_2]
  simp only [traceKernelLaw, Pi.smul_apply, smul_eq_mul] at he
  linear_combination he

private theorem TwoAngleKak.weighted_axis_nonzero (F : TwoAngleKak) (b : ℝ) :
    normSq3 (F.weightedTraceAxis b) ≠ 0 := by
  dsimp only [TwoAngleKak.weightedTraceAxis, normSq3]
  rw [blochRot_dot F.VMᴴ F.adj.uM]
  simp only [dot3, fin3_vec_0, fin3_vec_1, fin3_vec_2]
  intro h
  have hPos := mul_pos F.sin_x_pos F.sin_y_pos
  nlinarith only [h, sq_pos_of_pos hPos,
    sq_nonneg (-b * (blochRot F.VA).mulVec axisZ 1 * Real.sin (2 * F.cx) * Real.cos (2 * F.cy)),
    sq_nonneg (b * (blochRot F.VA).mulVec axisZ 0 * Real.cos (2 * F.cx) * Real.sin (2 * F.cy))]

private theorem TwoAngleKak.output_axis_orth_shadow (F : TwoAngleKak)
    (a b c : ℝ) (hc : c ≠ a * b)
    (h : partialTraceRight
      (localLiftA F.adj.gate * (omegaDiag a b c ⊗ₖ pauliY) * (localLiftA F.adj.gate)ᴴ) = 0) :
    dot3 axisY ((blochRot F.UM).mulVec axisZ) = 0 := by
  have hP : pauliVec axisY = pauliY := by simp [axisY, pauliVec]
  have hI := (caseC_diagonal_depth1_trace_tests a b c hc F.adj.gate h).1
  rw [← hP] at hI
  simpa only [TwoAngleKak.adj, Matrix.conjTranspose_conjTranspose] using
    F.adj.identity_axis_test axisY hI

/-- For a rank-two diagonal input, one opposing Case C gate fixes a single
mediator axis for all Case C gates on the first arm. Each such gate has
both its input and output third Cartan axes on this line. -/
theorem caseC_case2b_common_mediator_axis
    (a b c : ℝ) (hc : c ≠ a * b)
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (hGAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (hGAu : ∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (g₀ h₀ : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hg₀ : g₀ ∈ GA) (hh₀ : h₀ ∈ GB)
    (hh₀u : h₀ᴴ * h₀ = 1 ∧ h₀ * h₀ᴴ = 1)
    (hg₀c : ¬ IsCaseAB g₀) (hh₀c : ¬ IsCaseAB h₀)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0) :
    ∃ n : Fin 3 → ℝ, normSq3 n = 1 ∧ dot3 ![0, 1, 0] n = 0 ∧
      ∀ g ∈ GA, ¬ IsCaseAB g →
        ∃ (θ cx cy : ℝ) (UA UM VA VM : CMatrix Qubit Qubit),
          0 < cy ∧ cy ≤ cx ∧ cx ≤ Real.pi / 4 ∧
          (∀ U ∈ ({UA, UM, VA, VM} : Set (CMatrix Qubit Qubit)), Uᴴ * U = 1 ∧ U * Uᴴ = 1) ∧
          g = Complex.exp (Complex.I * (θ : ℂ)) • ((UA ⊗ₖ UM) * kakCore cx cy 0 * (VA ⊗ₖ VM)) ∧
          ((blochRot UM).mulVec ![0, 0, 1] = n ∨ (blochRot UM).mulVec ![0, 0, 1] = -n) ∧
          ((blochRot VMᴴ).mulVec ![0, 0, 1] = n ∨ (blochRot VMᴴ).mulVec ![0, 0, 1] = -n) := by
  have hSAnn := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hSAnn
  have hc' : c ≠ b * a := by simpa only [mul_comm b a] using hc
  obtain ⟨H, rfl⟩ :=
    TwoAngleKak.diagonal_frames_for h₀ hh₀u hh₀c b a c hc' (hSAnn _ (genByLocal_siteA hh₀))
  obtain ⟨G₀, rfl⟩ :=
    TwoAngleKak.diagonal_frames_for g₀ (hGAu g₀ hg₀) hg₀c a b c hc (hAnn _ (genByLocal_siteA hg₀))
  have hHz := (H.diagonal_bias_data b a c hc' (hSAnn _ (genByLocal_siteA hh₀))).1
  let f := H.weightedTraceAxis b
  have hf : normSq3 f ≠ 0 := H.weighted_axis_nonzero b
  have hfY : dot3 axisY f = 0 := by
    have hP : pauliVec axisY = pauliY := by simp [pauliVec, axisY]
    obtain ⟨hI, hZ⟩ := caseC_diagonal_depth1_trace_tests b a c hc' H.gate
      (hSAnn _ (genByLocal_siteA hh₀))
    have hV : partialTraceM2
        (H.gate * (((1 : CMatrix Qubit Qubit) + (b : ℂ) • pauliZ) ⊗ₖ pauliVec axisY) *
          H.gateᴴ) = 0 := by
      simp only [hP, Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, partialTraceM2_add, partialTraceM2_smul, hI, hZ, smul_zero, add_zero]
    simpa only [dot3, mul_comm, f] using H.weighted_axis_orth b hHz axisY hV
  have hOpp (G : TwoAngleKak) (hG : G.gate ∈ GA) :
      dot3 f ((blochRot G.UM).mulVec axisZ) = 0 := by
    obtain ⟨_, hTest, _⟩ := caseC_diagonal_depth2_trace_tests a b c G.θ G.cx G.cy 0 hc
      G.UA G.UM G.VA G.VM G.uA G.uM G.vA G.vM (by simpa using G.cy_pos.le) G.cy_pos G.cy_le G.cx_le H.gate
      (hAnn _ (genByLocal_siteA hG)) (hAnn _ (GenByLocal.mul_siteB hh₀ (genByLocal_siteA hG)))
    exact H.weighted_axis_orth b hHz _ hTest
  have hAdj (G : TwoAngleKak) (hG : G.gate ∈ GA) : G.adj.gate ∈ GA := by
    rw [G.adj_gate]
    exact hGAa _ hG
  let n := (blochRot G₀.UM).mulVec axisZ
  have hn : normSq3 n = 1 := (blochRot_dot G₀.UM G₀.uM _ _).trans axisZ_norm
  have hnY : dot3 axisY n = 0 :=
    G₀.output_axis_orth_shadow a b c hc (hAnn _ (genByLocal_siteA (hAdj _ hg₀)))
  have hOut (G : TwoAngleKak) (hG : G.gate ∈ GA) :
      (blochRot G.UM).mulVec axisZ = n ∨ (blochRot G.UM).mulVec axisZ = -n :=
    unit_axes_of_common_perp n _ f hn ((blochRot_dot G.UM G.uM _ _).trans axisZ_norm)
      hf hnY (G.output_axis_orth_shadow a b c hc (hAnn _ (genByLocal_siteA (hAdj _ hG)))) hfY
      (hOpp _ hg₀) (hOpp _ hG)
  refine ⟨n, hn, hnY, ?_⟩
  intro g hg hgC
  obtain ⟨G, rfl⟩ :=
    TwoAngleKak.diagonal_frames_for g (hGAu g hg) hgC a b c hc (hAnn _ (genByLocal_siteA hg))
  have hIn : (blochRot G.VMᴴ).mulVec axisZ = n ∨ (blochRot G.VMᴴ).mulVec axisZ = -n :=
    hOut G.adj (hAdj G hg)
  have hOutG : (blochRot G.UM).mulVec axisZ = n ∨ (blochRot G.UM).mulVec axisZ = -n :=
    hOut G hg
  refine ⟨G.θ, G.cx, G.cy, G.UA, G.UM, G.VA, G.VM, G.cy_pos, G.cy_le, G.cx_le,
    ?_, rfl, hOutG, hIn⟩
  intro U hU
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hU
  rcases hU with rfl | rfl | rfl | rfl
  · exact G.uA
  · exact G.uM
  · exact G.vA
  · exact G.vM

private theorem omegaDiag_product_probe (a b : ℝ) :
    omegaDiag a b (a * b) =
      (4 : ℂ)⁻¹ • (((1 : CMatrix Qubit Qubit) + pauliVec (a • axisZ)) ⊗ₖ
        ((1 : CMatrix Qubit Qubit) + pauliVec (b • axisZ))) := by
  rw [omegaDiag_product]
  simp only [pauliVec_smul, show pauliVec axisZ = pauliZ by simp [axisZ, pauliVec],
    Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  norm_num

private theorem case1b_unscaled_ann
    (a b : ℝ) (W : CMatrix (Whole Qubit) (Whole Qubit))
    (h : partialTraceRight (W * (omegaDiag a b (a * b) ⊗ₖ pauliY) * Wᴴ) = 0) :
    partialTraceRight (W * (((1 + pauliVec (a • axisZ)) ⊗ₖ (1 + pauliVec (b • axisZ))) ⊗ₖ
      pauliVec axisY) * Wᴴ) = 0 := by
  rw [omegaDiag_product_probe] at h
  simp only [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, partialTraceRight_smul_qubit] at h
  simpa only [show pauliVec axisY = pauliY by simp [axisY, pauliVec]] using
    (smul_eq_zero.mp h).resolve_left (by norm_num)

private theorem case1b_probe_at_siteA (a b : ℝ) (hb : 0 < b)
    (g : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (h : partialTraceRight
      (localLiftA g * (omegaDiag a b (a * b) ⊗ₖ pauliY) * (localLiftA g)ᴴ) = 0) :
    partialTraceM2 (g * ((1 + pauliVec (a • axisZ)) ⊗ₖ pauliVec axisY) * gᴴ) = 0 := by
  have hr := case1b_unscaled_ann _ _ _ h
  rw [partialTraceRight_localLiftA_kron] at hr
  have hB : ((1 : CMatrix Qubit Qubit) + pauliVec (b • axisZ)) 0 0 ≠ 0 := by
    simpa [pauliVec_smul, axisZ, pauliVec, pauliZ] using
      (Complex.ofReal_ne_zero.mpr (show 1 + b ≠ 0 by linarith))
  ext i j
  exact (mul_eq_zero.mp (congrFun (congrFun hr (i, 0)) (j, 0))).resolve_right hB

private theorem TwoAngleKak.case1b_data (F : TwoAngleKak) (a : ℝ)
    (h : partialTraceM2 (F.gate * ((1 + pauliVec (a • axisZ)) ⊗ₖ pauliVec axisY) * F.gateᴴ) = 0) :
    ((blochRot F.VA).mulVec (a • axisZ)) 2 = 0 ∧
      traceKernelLaw F.cx F.cy ((blochRot F.VA).mulVec (a • axisZ)) ((blochRot F.VM).mulVec axisY) := by
  have hhalf : partialTraceM2
      (F.gate * ((((2 : ℂ)⁻¹) • (1 + pauliVec (a • axisZ))) ⊗ₖ pauliVec axisY) * F.gateᴴ) = 0 := by
    simp only [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, partialTraceM2_smul, h, smul_zero]
  have hY : normSq3 axisY = 1 := by norm_num [normSq3, dot3, axisY, fin3_vec_2]
  obtain ⟨_, hz, _⟩ := caseC_depth1_cz_zero F.θ F.cx F.cy 0
    F.UA F.UM F.VA F.VM F.uA F.uM F.vA F.vM
    (by simpa using F.cy_pos.le) F.cy_pos F.cy_le F.cx_le _ _ hY hhalf
  exact ⟨hz, F.kernel_law_of_trace_zero _ _ hz h⟩

private theorem parallel_shadow_of_two_axis_tests (u f w : Fin 3 → ℝ)
    (hu : normSq3 u = 1) (hf : normSq3 f ≠ 0)
    (huY : dot3 axisY u = 0) (hfY : dot3 axisY f = 0)
    (huf : dot3 f u = 0) (huw : dot3 w u = 0) (hfw : dot3 f w = 0) :
    w = w 1 • axisY := by
  have hu₁ : u 1 = 0 := by simpa [dot3, axisY, fin3_vec_2] using huY
  have hf₁ : f 1 = 0 := by simpa [dot3, axisY, fin3_vec_2] using hfY
  simp only [normSq3, dot3, hu₁, hf₁, mul_zero, zero_mul, add_zero] at hu hf huf huw hfw
  let d := u 0 * f 2 - u 2 * f 0
  have hDet : d ^ 2 = f 0 * f 0 + f 2 * f 2 := by
    dsimp only [d]
    linear_combination (f 0 * f 0 + f 2 * f 2) * hu - (f 0 * u 0 + f 2 * u 2) * huf
  have hd : d ≠ 0 := by
    intro h
    rw [h] at hDet
    simp only [zero_pow (show (2 : ℕ) ≠ 0 by decide)] at hDet
    exact hf hDet.symm
  have hw₀ : w 0 = 0 := (mul_eq_zero.mp (show d * w 0 = 0 by
    dsimp only [d]; linear_combination f 2 * huw - u 2 * hfw)).resolve_left hd
  have hw₂ : w 2 = 0 := (mul_eq_zero.mp (show d * w 2 = 0 by
    dsimp only [d]; linear_combination u 0 * hfw - f 0 * huw)).resolve_left hd
  ext i
  rcases fin3_cases i with rfl | rfl | rfl <;> simp [axisY, hw₀, hw₂, fin3_vec_2]

private theorem TwoAngleKak.case1b_mixed_corr_direction (G H : TwoAngleKak)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hG : partialTraceM2 (G.gate * ((1 + pauliVec (a • axisZ)) ⊗ₖ pauliVec axisY) * G.gateᴴ) = 0)
    (hH : partialTraceM2 (H.gate * ((1 + pauliVec (b • axisZ)) ⊗ₖ pauliVec axisY) * H.gateᴴ) = 0)
    (hGm : (blochRot G.VM).mulVec axisY 2 = 0)
    (hGma : (blochRot G.adj.VM).mulVec axisY 2 = 0)
    (hHG : let W := localLiftB H.gate * localLiftA G.gate
      partialTraceRight (W * (omegaDiag a b (a * b) ⊗ₖ pauliY) * Wᴴ) = 0) :
    let z := (blochRot G.VA).mulVec axisZ
    let w := (blochRot G.UM).mulVec ![z 0 * Real.sin (2 * G.cy), z 1 * Real.sin (2 * G.cx), 0]
    w = w 1 • axisY ∧
      dot3 (H.weightedTraceAxis b) ((blochRot G.UM).mulVec axisZ) = 0 ∧
      dot3 axisY (H.weightedTraceAxis b) = 0 := by
  intro z w
  let u := (blochRot G.UM).mulVec axisZ
  let f := H.weightedTraceAxis b
  have hGdata := G.case1b_data a hG
  have hz : z 2 = 0 := by
    have he := hGdata.1
    simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left ha.ne'
  have hLaw : z 0 * Real.cos (2 * G.cx) * Real.sin (2 * G.cy) * ((blochRot G.VM).mulVec axisY) 1 =
      z 1 * Real.sin (2 * G.cx) * Real.cos (2 * G.cy) * ((blochRot G.VM).mulVec axisY) 0 := by
    have he := hGdata.2
    simp only [traceKernelLaw, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hGm, zero_mul] at he
    apply mul_left_cancel₀ ha.ne'
    dsimp only [z]
    linear_combination he
  let BI : CMatrix Qubit Qubit := 1 + (b : ℂ) • pauliZ
  have hInput : (1 : CMatrix Qubit Qubit) ⊗ₖ BI + pauliVec axisZ ⊗ₖ ((a : ℂ) • BI) =
      (1 + pauliVec (a • axisZ)) ⊗ₖ (1 + pauliVec (b • axisZ)) := by
    simp only [pauliVec_smul, show pauliVec axisZ = pauliZ by simp [axisZ, pauliVec],
      BI, Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.kronecker_smul]
  obtain ⟨hU, hW, _, _, hwu⟩ := caseC_extract_u3_and_wB G.θ G.cx G.cy G.UA G.UM G.VA G.VM
    G.uA G.uM G.vA G.vM G.cy_pos G.cy_le G.cx_le axisZ axisY axisZ_norm
    (by norm_num [normSq3, dot3, axisY, fin3_vec_2]) hz hGm hLaw BI ((a : ℂ) • BI)
    H.gate (by rw [hInput]; exact case1b_unscaled_ann _ _ _ hHG)
  have hHz : (blochRot H.VA).mulVec axisZ 2 = 0 := by
    have he := (H.case1b_data b hH).1
    simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left hb.ne'
  have hfY : dot3 axisY f = 0 := by
    have he := (H.case1b_data b hH).2
    have he' : dot3 f axisY = 0 := by
      unfold f TwoAngleKak.weightedTraceAxis
      rw [← blochRot_dot H.VM H.vM, blochRot_conjTranspose, Matrix.mulVec_mulVec,
        (blochRot_orthogonal H.VM H.vM).2, Matrix.one_mulVec]
      simp only [dot3, fin3_vec_0, fin3_vec_1, fin3_vec_2]
      simp only [traceKernelLaw, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at he
      linear_combination he
    simpa only [dot3, mul_comm] using he'
  have hwTrace : partialTraceM2 (H.gate * (BI ⊗ₖ pauliVec w) * H.gateᴴ) = 0 := by
    simp only [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, partialTraceM2_smul] at hW
    exact (smul_eq_zero.mp hW).resolve_left (Complex.ofReal_ne_zero.mpr ha.ne')
  have hTest (x : Fin 3 → ℝ) (ht : partialTraceM2 (H.gate * (BI ⊗ₖ pauliVec x) * H.gateᴴ) = 0) :
      dot3 f x = 0 := by
    exact H.weighted_axis_orth b hHz x ht
  have huY : dot3 axisY u = 0 := by
    have h := (dot_axisZ_eq G.adj axisY).trans hGma
    simpa only [u, TwoAngleKak.adj, Matrix.conjTranspose_conjTranspose] using h
  exact ⟨parallel_shadow_of_two_axis_tests u f w
    ((blochRot_dot G.UM G.uM _ _).trans axisZ_norm) (H.weighted_axis_nonzero b)
    huY hfY (hTest u hU) hwu (hTest w hwTrace), hTest u hU, hfY⟩

/-- In Case 1b, a mixed arm opposite a Case C gate has transverse input
and output mediator frames. In both frames its transported correlation
direction is parallel to the physical Pauli-Y direction. -/
theorem caseC_case1b_mixed_correlation_axis
    (a b : ℝ) (ha : 0 < a) (ha' : a < 1) (hb : 0 < b)
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (hGAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (g h : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hg : g ∈ GA) (hh : h ∈ GB)
    (hgU : gᴴ * g = 1 ∧ g * gᴴ = 1) (hhU : hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hgC : ¬ IsCaseAB g) (hhC : ¬ IsCaseAB h)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b (a * b) ⊗ₖ pauliY) * Wᴴ) = 0) :
    ∃ (θ cx cy : ℝ) (UA UM VA VM : CMatrix Qubit Qubit),
      0 < cy ∧ cy ≤ cx ∧ cx ≤ Real.pi / 4 ∧
      (∀ U ∈ ({UA, UM, VA, VM} : Set (CMatrix Qubit Qubit)), Uᴴ * U = 1 ∧ U * Uᴴ = 1) ∧
      g = Complex.exp (Complex.I * (θ : ℂ)) • ((UA ⊗ₖ UM) * kakCore cx cy 0 * (VA ⊗ₖ VM)) ∧
      let y : Fin 3 → ℝ := ![0, 1, 0]
      let z : Fin 3 → ℝ := ![0, 0, 1]
      let p := (blochRot VA).mulVec z
      let q := (blochRot UAᴴ).mulVec z
      let w := (blochRot UM).mulVec ![p 0 * Real.sin (2 * cy), p 1 * Real.sin (2 * cx), 0]
      let v := (blochRot VMᴴ).mulVec ![q 0 * Real.sin (2 * cy), q 1 * Real.sin (2 * cx), 0]
      (blochRot VM).mulVec y 2 = 0 ∧ (blochRot UMᴴ).mulVec y 2 = 0 ∧
      w = w 1 • y ∧ v = v 1 • y ∧
      let n := (blochRot UM).mulVec z
      let n' := (blochRot VMᴴ).mulVec z
      n' = n ∨ n' = -n := by
  have hSwap := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag, mul_comm a b] at hSwap
  have hSiteA (x) (hx : x ∈ GA) :=
    case1b_probe_at_siteA a b hb x (hAnn _ (genByLocal_siteA hx))
  have hSiteB := case1b_probe_at_siteA b a ha h (hSwap _ (genByLocal_siteA hh))
  have hYn : normSq3 axisY = 1 := by norm_num [normSq3, dot3, axisY, fin3_vec_2]
  obtain ⟨G, rfl, _, _⟩ := TwoAngleKak.exists_of_annihilation g hgU hgC _ _ hYn (hSiteA g hg)
  obtain ⟨H, rfl, hH₂, _⟩ := TwoAngleKak.exists_of_annihilation h hhU hhC _ _ hYn hSiteB
  have hAdj (F : TwoAngleKak) (hF : F.gate ∈ GA) : F.adj.gate ∈ GA := by
    rw [F.adj_gate]
    exact hGAa _ hF
  have hA₁ : normSq3 (a • axisZ) < 1 := by
    have hs := mul_pos ha (sub_pos.mpr ha')
    simp only [normSq3, dot3, axisZ, Pi.smul_apply, smul_eq_mul, fin3_vec_0, fin3_vec_1, fin3_vec_2,
      mul_zero, mul_one, zero_add]
    nlinarith
  have hM (F : TwoAngleKak) (hf : F.gate ∈ GA) : (blochRot F.VM).mulVec axisY 2 = 0 := by
    obtain ⟨hz, hl⟩ := F.case1b_data a (hSiteA _ hf)
    have hzNorm : normSq3 (a • axisZ) ≠ 0 := by
      simp [normSq3, dot3, axisZ, ha.ne', fin3_vec_2]
    exact H.mixed_probe_transverse F (b • axisZ) (a • axisZ) axisY hH₂ hz
      (F.transverse_bias_nonzero _ hzNorm hz) hYn hl
      (case1b_unscaled_ann _ _ _ (hSwap _ (GenByLocal.mul_siteA hh (genByLocal_siteB hf)))) hA₁
  have hAdjG := hAdj G hg
  have hCorr (F : TwoAngleKak) (hf : F.gate ∈ GA) :=
    F.case1b_mixed_corr_direction H a b ha hb (hSiteA _ hf) hSiteB (hM F hf) (hM F.adj (hAdj F hf))
      (hAnn _ (GenByLocal.mul_siteB hh (genByLocal_siteA hf)))
  obtain ⟨hCorrG, hGAxis, hFY⟩ := hCorr G hg
  obtain ⟨hCorrAdj, hGAdjAxis, _⟩ := hCorr G.adj hAdjG
  let q := (blochRot G.UAᴴ).mulVec axisZ
  let v := (blochRot G.VMᴴ).mulVec ![q 0 * Real.sin (2 * G.cy), q 1 * Real.sin (2 * G.cx), 0]
  have hVec (i : Fin 3) :
      (blochRot G.adj.VA).mulVec axisZ i = ![-q 0, -q 1, q 2] i := by
    have hUA : G.UAᴴᴴ * G.UAᴴ = 1 ∧ G.UAᴴ * G.UAᴴᴴ = 1 := by
      simpa using ⟨G.uA.2, G.uA.1⟩
    simp only [TwoAngleKak.adj, blochRot_mul _ _ pauliZ_unitary_closure3 hUA,
      ← Matrix.mulVec_mulVec, blochRot_pauliZ_mulVec, q]
  have hRot : (blochRot G.adj.UM).mulVec
        ![(blochRot G.adj.VA).mulVec axisZ 0 * Real.sin (2 * G.adj.cy),
          (blochRot G.adj.VA).mulVec axisZ 1 * Real.sin (2 * G.adj.cx), 0] = -v := by
    rw [hVec, hVec]
    have hNeg : ![-q 0 * Real.sin (2 * G.cy), -q 1 * Real.sin (2 * G.cx), 0] =
        -![q 0 * Real.sin (2 * G.cy), q 1 * Real.sin (2 * G.cx), 0] := by
      ext i
      rcases fin3_cases i with rfl | rfl | rfl <;> simp [fin3_vec_2]
    change (blochRot G.VMᴴ).mulVec ![-q 0 * Real.sin (2 * G.cy), -q 1 * Real.sin (2 * G.cx), 0] = _
    rw [hNeg, Matrix.mulVec_neg]
  rw [hRot] at hCorrAdj
  have hv : v = v 1 • axisY := by
    simpa only [Pi.neg_apply, neg_smul, neg_inj] using hCorrAdj
  have hm := hM G hg
  have hm' : (blochRot G.UMᴴ).mulVec axisY 2 = 0 := hM G.adj hAdjG
  let n := (blochRot G.UM).mulVec axisZ
  let n' := (blochRot G.VMᴴ).mulVec axisZ
  have hn : dot3 axisY n = 0 := by
    have he := (dot_axisZ_eq G.adj axisY).trans (hM G.adj hAdjG)
    simpa only [n, TwoAngleKak.adj, Matrix.conjTranspose_conjTranspose] using he
  have hn' : dot3 axisY n' = 0 := (dot_axisZ_eq G axisY).trans hm
  have hAlign : n' = n ∨ n' = -n := unit_axes_of_common_perp n n' (H.weightedTraceAxis b)
    ((blochRot_dot G.UM G.uM _ _).trans axisZ_norm)
    ((blochRot_dot G.VMᴴ G.adj.uM _ _).trans axisZ_norm)
    (H.weighted_axis_nonzero b) hn hn' hFY hGAxis hGAdjAxis
  refine ⟨G.θ, G.cx, G.cy, G.UA, G.UM, G.VA, G.VM, G.cy_pos, G.cy_le, G.cx_le,
    ?_, rfl, hm, hm', hCorrG, hv, hAlign⟩
  intro U hU
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hU
  rcases hU with rfl | rfl | rfl | rfl
  · exact G.uA
  · exact G.uM
  · exact G.vA
  · exact G.vM

private theorem partialTraceRight_linear_sub {M : Type*} [Fintype M]
    (U V : CMatrix (Whole M) (Whole M)) :
    partialTraceRight (U - V) = partialTraceRight U - partialTraceRight V := by
  ext i j
  simp only [partialTraceRight, Matrix.sub_apply, Finset.sum_sub_distrib]

private theorem partialTraceRight_linear_sum {M ι : Type*} [Fintype M] [Fintype ι]
    (U : ι → CMatrix (Whole M) (Whole M)) :
    partialTraceRight (∑ i, U i) = ∑ i, partialTraceRight (U i) := by
  ext i j
  simp only [partialTraceRight, Matrix.sum_apply]
  exact Finset.sum_comm

/-- Sum the PPT returns of fixed pairs and size-one components in the
original literal word. The input may have arbitrary cross-component
coherence. The canonical two-dimensional statement is the only PPT
premise for the pair blocks. -/
theorem quantumContext_pair_decoupled_ppt_of_d2
    (canonical : D2RankLe2Ppt)
    {B ι : Type} [Fintype B] [DecidableEq B] [Nonempty B] [Fintype ι] [DecidableEq ι]
    (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hRank : IsRankLe2Sep ctx.ω.matrix)
    (comp : Qubit × B → ι) (hCross : ∀ i j, comp i ≠ comp j → H i j = 0)
    (hSize : ∀ c, Fintype.card {j : Qubit × B // comp j = c} = 1 ∨
      Fintype.card {j : Qubit × B // comp j = c} = 2)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hMono : ∀ l ∈ word, IsComponentMonomial comp l.toMatrix)
    (hFix : ∀ c, Fintype.card {j : Qubit × B // comp j = c} = 2 →
      ∀ l ∈ word, ∀ (p q : Path) (i j : Qubit × B),
        (comp i = c ↔ comp j = c) ∨ l.toMatrix (p, i) (q, j) = 0)
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef := by
  let M := Qubit × B
  let W := localCircuit word
  let E (c : ι) : CMatrix M M := Matrix.diagonal (fun i => if comp i = c then 1 else 0)
  let ρc (c : ι) := E c * ρ * (E c)ᴴ
  have hρc (c : ι) : (ρc c).PosSemidef := hρ.mul_mul_conjTranspose_same (E c)
  have hEntry (c : ι) (i j : M) : ρc c i j = if comp i = c ∧ comp j = c then ρ i j else 0 := by
    simp only [ρc, E, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.star_apply]
    by_cases hi : comp i = c <;> by_cases hj : comp j = c <;> simp [hi, hj]
  have hSupport (c : ι) (i j : M) (h : comp i ≠ c ∨ comp j ≠ c) : ρc c i j = 0 := by
    rw [hEntry]
    rcases h with h | h <;> simp [h]
  let Ξ := ρ - ∑ c, ρc c
  have hΞ (i j : M) (h : comp i = comp j) : Ξ i j = 0 := by
    have hsum : (∑ c, ρc c i j) = ρ i j := by
      simp [hEntry, h]
    simp only [Ξ, Matrix.sub_apply, Matrix.sum_apply, hsum, sub_self]
  have hK : InQuantumShadowKernel ctx.ω.matrix ctx.T Ξ := by
    apply (hKern Ξ).mpr
    refine ⟨fun i => hΞ i i rfl, ?_⟩
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hij : comp i = comp j
    · rw [hΞ j i hij.symm, mul_zero]
    · rw [hCross i j hij, zero_mul]
  have hAnn := (ctx.hAnn W (localCircuit_mem_quantumContext ctx word hWord) Ξ hK).1
  have hSum : partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ) =
      ∑ c, partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρc c) * Wᴴ) := by
    have he : ctx.ω.matrix ⊗ₖ Ξ =
        ctx.ω.matrix ⊗ₖ ρ - ctx.ω.matrix ⊗ₖ (∑ c, ρc c) := by
      ext ⟨p, i⟩ ⟨q, j⟩
      simp only [Ξ, Matrix.sub_apply, Matrix.kroneckerMap_apply, mul_sub]
    simp only [he, Matrix.mul_sub, Matrix.sub_mul, partialTraceRight_linear_sub, sub_eq_zero] at hAnn
    rw [hAnn]
    have hKrn : ctx.ω.matrix ⊗ₖ (∑ c, ρc c) = ∑ c, ctx.ω.matrix ⊗ₖ ρc c := by
      ext ⟨p, i⟩ ⟨q, j⟩
      simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
    rw [hKrn, Matrix.mul_sum, Matrix.sum_mul, partialTraceRight_linear_sum]
  change (Classification.partialTranspose (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ))).PosSemidef
  rw [hSum, Classification.partialTranspose_sum]
  refine Matrix.posSemidef_sum _ fun c _ => ?_
  rcases hSize c with hSingle | hPair
  · exact strict_b2_singleton_component_quantumContext_ppt ctx comp c hSingle word hWord hMono
      (ρc c) (hρc c) (hSupport c)
  · let L : Qubit ≃ {j : M // comp j = c} := (Fintype.equivFinOfCardEq hPair).symm
    let e : Qubit ↪ Qubit × B := L.toEmbedding.trans (Function.Embedding.subtype _)
    have he (j : Qubit × B) : j ∈ Set.range e ↔ comp j = c := by
      constructor
      · rintro ⟨i, rfl⟩
        exact (L i).2
      · intro hj
        obtain ⟨i, hi⟩ := L.surjective ⟨j, hj⟩
        exact ⟨i, congrArg Subtype.val hi⟩
    apply quantumContext_fixed_pair_ppt_of_d2 canonical ctx H hH hKern hRank e word hWord
      (fun l hl p q i j => by simpa only [he] using hFix c hPair l hl p q i j)
      (ρc c) (hρc c)
    intro i j hij
    apply hSupport c i j
    simpa only [he] using hij


private theorem right_pauli_coefficients_rotated (U : CMatrix Qubit Qubit)
    (hU : Uᴴ * U = 1) (S₀ S₁ S₂ S₃ : CMatrix Qubit Qubit)
    (h : S₀ ⊗ₖ (1 : CMatrix Qubit Qubit) +
      S₁ ⊗ₖ (U * pauliX * Uᴴ) + S₂ ⊗ₖ (U * pauliY * Uᴴ) + S₃ ⊗ₖ (U * pauliZ * Uᴴ) = 0) :
    S₁ = 0 ∧ S₂ = 0 ∧ S₃ = 0 := by
  let L : CMatrix Path Path := (1 : CMatrix Qubit Qubit) ⊗ₖ Uᴴ
  have h' := congrArg (fun X : CMatrix Path Path => L * X * Lᴴ) h
  have hc (P : CMatrix Qubit Qubit) : P * Uᴴ * U = P := by
    rw [Matrix.mul_assoc, hU, Matrix.mul_one]
  have he : S₀ ⊗ₖ (1 : CMatrix Qubit Qubit) + S₁ ⊗ₖ pauliX +
      S₂ ⊗ₖ pauliY + S₃ ⊗ₖ pauliZ = 0 := by
    simpa only [L, kronecker_conjTranspose, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_add, Matrix.add_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_assoc,
      hU, hc, Matrix.mul_zero, Matrix.zero_mul] using h'
  have coefficients (i j : Qubit) : S₁ i j = 0 ∧ S₂ i j = 0 ∧ S₃ i j = 0 := by
    have h01 := congrFun (congrFun he (i, 0)) (j, 1)
    have h10 := congrFun (congrFun he (i, 1)) (j, 0)
    have h00 := congrFun (congrFun he (i, 0)) (j, 0)
    have h11 := congrFun (congrFun he (i, 1)) (j, 1)
    simp [Matrix.kroneckerMap_apply, pauliX, pauliY, pauliZ] at h01 h10 h00 h11
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (h01 + h10) / 2
    · have hS : (2 * Complex.I) * S₂ i j = 0 := by linear_combination h10 - h01
      exact (mul_eq_zero.mp hS).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    · linear_combination (h00 - h11) / 2
  exact ⟨by ext i j; exact (coefficients i j).1,
    by ext i j; exact (coefficients i j).2.1, by ext i j; exact (coefficients i j).2.2⟩

private theorem caseB_diagonal_cross_tests
    (a b c θ β : ℝ) (hβ : 0 < β) (hβ' : β ≤ Real.pi / 4)
    (UB UM VB VM : CMatrix Qubit Qubit)
    (hUB : UBᴴ * UB = 1 ∧ UB * UBᴴ = 1) (hUM : UMᴴ * UM = 1 ∧ UM * UMᴴ = 1)
    (hVB : VBᴴ * VB = 1 ∧ VB * VBᴴ = 1) (hVM : VMᴴ * VM = 1 ∧ VM * VMᴴ = 1)
    (g : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (h₀ : (blochRot VM).mulVec axisY 0 = 0)
    (hz : (blochRot VB).mulVec axisZ 1 ≠ 0 ∨ (blochRot VB).mulVec axisZ 2 ≠ 0)
    (hAnn : let h := cartanGate θ β 0 0 UB UM VB VM
      let W := localLiftA g * localLiftB h
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0) :
    let m := (blochRot VM).mulVec axisY
    let v := (blochRot UM).mulVec m
    let w := (blochRot UM).mulVec ![0, m 2, -m 1]
    partialTraceM2 (g * (((b : ℂ) • (1 : CMatrix Qubit Qubit) + (c : ℂ) • pauliZ) ⊗ₖ
      pauliVec v) * gᴴ) = 0 ∧
    partialTraceM2 (g * (((1 : CMatrix Qubit Qubit) + (a : ℂ) • pauliZ) ⊗ₖ
      pauliVec w) * gᴴ) = 0 := by
  intro m v w
  let h := cartanGate θ β 0 0 UB UM VB VM
  let z := (blochRot VB).mulVec axisZ
  let s := Real.sin (2 * β)
  let k := Real.cos (2 * β)
  let A : CMatrix Qubit Qubit := 1 + (a : ℂ) • pauliZ
  let B : CMatrix Qubit Qubit := (b : ℂ) • (1 : CMatrix Qubit Qubit) + (c : ℂ) • pauliZ
  let X' := UB * pauliX * UBᴴ
  let Y' := UB * pauliY * UBᴴ
  let Z' := UB * pauliZ * UBᴴ
  let M := pauliVec v
  let N := pauliVec w
  have hY : pauliVec axisY = pauliY := by simp [pauliVec, axisY]
  have hZ : pauliVec axisZ = pauliZ := by simp [pauliVec, axisZ]
  have hm : ![0, m 1, m 2] = m := by
    ext i
    rcases fin3_cases i with rfl | rfl | rfl
    · rw [← h₀]
      rfl
    · rfl
    · rfl
  have hRotate (P : CMatrix Qubit Qubit) (x : Fin 3 → ℝ) :
      (UB ⊗ₖ UM) * (P ⊗ₖ pauliVec x) * (UBᴴ ⊗ₖ UMᴴ) =
        (UB * P * UBᴴ) ⊗ₖ pauliVec ((blochRot UM).mulVec x) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, conj_pauliVec_eq_blochRot UM hUM]
  have hCore (u : Fin 3 → ℝ) := kakCore_B_conj_rho_m β u m h₀
  have hI : h * ((1 : CMatrix Qubit Qubit) ⊗ₖ pauliY) * hᴴ =
      (k : ℂ) • ((1 : CMatrix Qubit Qubit) ⊗ₖ M) + (s : ℂ) • (X' ⊗ₖ N) := by
    have hv₀ : pauliVec (0 : Fin 3 → ℝ) = 0 := by simp [pauliVec]
    have hr := hCore 0
    dsimp only at hr
    rw [hm] at hr
    simp only [hv₀, add_zero, Pi.zero_apply, zero_mul, zero_smul, Matrix.kronecker_zero] at hr
    dsimp only [h]
    rw [cartanGate_conj_0, Matrix.mul_one, hVB.2, ← hY, conj_pauliVec_eq_blochRot VM hVM, hr]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hRotate, Matrix.mul_one, hUB.2,
      pauliVec_smul, Matrix.kronecker_smul, k, s, X', M, N, v, w]
  have hAff : h * (((1 : CMatrix Qubit Qubit) + pauliZ) ⊗ₖ pauliY) * hᴴ =
      (k : ℂ) • ((1 : CMatrix Qubit Qubit) ⊗ₖ M) + (s : ℂ) • (X' ⊗ₖ N) +
      ((z 0 * s : ℝ) : ℂ) • ((1 : CMatrix Qubit Qubit) ⊗ₖ N) +
      ((z 0 * k : ℝ) : ℂ) • (X' ⊗ₖ M) +
      (z 1 : ℂ) • (Y' ⊗ₖ M) + (z 2 : ℂ) • (Z' ⊗ₖ M) := by
    have hr := hCore z
    dsimp only at hr
    rw [hm] at hr
    dsimp only [h]
    rw [cartanGate_conj_0, ← hY, conj_pauliVec_eq_blochRot VM hVM, ← hZ,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hVB.2, conj_pauliVec_eq_blochRot VB hVB]
    change _ * (kakCore β 0 0 * ((1 + pauliVec z) ⊗ₖ pauliVec m) * (kakCore β 0 0)ᴴ) * _ = _
    rw [hr]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hRotate, Matrix.mul_one, hUB.2,
      pauliVec_add, pauliVec_smul, Matrix.kronecker_add, Matrix.kronecker_smul,
      k, s, X', Y', Z', M, N, v, w]
    abel
  have hZtrace : h * (pauliZ ⊗ₖ pauliY) * hᴴ =
      ((z 0 * s : ℝ) : ℂ) • ((1 : CMatrix Qubit Qubit) ⊗ₖ N) +
      ((z 0 * k : ℝ) : ℂ) • (X' ⊗ₖ M) +
      (z 1 : ℂ) • (Y' ⊗ₖ M) + (z 2 : ℂ) • (Z' ⊗ₖ M) := by
    simp only [Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul, hI] at hAff
    exact add_left_cancel (hAff.trans (by abel))
  have hω : omegaDiag a b c = (4 : ℂ)⁻¹ • (A ⊗ₖ (1 : CMatrix Qubit Qubit) + B ⊗ₖ pauliZ) := by
    simp only [omegaDiag, A, B, Matrix.add_kronecker, Matrix.smul_kronecker]
    congr 1
    abel
  let T := fun U R => partialTraceM2 (g * (U ⊗ₖ R) * gᴴ)
  have hNext : (k : ℂ) • (T A M ⊗ₖ (1 : CMatrix Qubit Qubit)) +
      (s : ℂ) • (T A N ⊗ₖ X') +
      ((z 0 * s : ℝ) : ℂ) • (T B N ⊗ₖ (1 : CMatrix Qubit Qubit)) +
      ((z 0 * k : ℝ) : ℂ) • (T B M ⊗ₖ X') +
      (z 1 : ℂ) • (T B M ⊗ₖ Y') + (z 2 : ℂ) • (T B M ⊗ₖ Z') = 0 := by
    let W := localLiftA g * localLiftB h
    change partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0 at hAnn
    rw [hω] at hAnn
    simp only [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, partialTraceRight_smul_qubit] at hAnn
    have ht := (smul_eq_zero.mp hAnn).resolve_left (by norm_num)
    have hCompose (U V : CMatrix Qubit Qubit) :
        W * ((U ⊗ₖ V) ⊗ₖ pauliY) * Wᴴ =
          localLiftA g * embedBM U (h * (V ⊗ₖ pauliY) * hᴴ) * (localLiftA g)ᴴ := by
      rw [← localLiftB_conj_embedBM, embedBM_kronecker]
      simp only [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    simp only [Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul, partialTraceRight_add_qubit,
      hCompose, hI, hZtrace, embedBM_add, embedBM_smul, embedBM_kronecker,
      Matrix.mul_smul, Matrix.smul_mul, partialTraceRight_smul_qubit,
      partialTraceRight_localLiftA_kron, T] at ht ⊢
    convert ht using 1
    abel
  have hNext' : ((k : ℂ) • T A M + ((z 0 * s : ℝ) : ℂ) • T B N) ⊗ₖ (1 : CMatrix Qubit Qubit) +
      ((s : ℂ) • T A N + ((z 0 * k : ℝ) : ℂ) • T B M) ⊗ₖ X' +
      ((z 1 : ℂ) • T B M) ⊗ₖ Y' + ((z 2 : ℂ) • T B M) ⊗ₖ Z' = 0 := by
    simp only [Matrix.add_kronecker, Matrix.smul_kronecker]
    convert hNext using 1
    abel
  obtain ⟨hx, hy, hz'⟩ := right_pauli_coefficients_rotated UB hUB.1 _ _ _ _ hNext'
  have hB : T B M = 0 := by
    rcases hz with hp | hp
    · exact (smul_eq_zero.mp hy).resolve_left (Complex.ofReal_ne_zero.mpr hp)
    · exact (smul_eq_zero.mp hz').resolve_left (Complex.ofReal_ne_zero.mpr hp)
  rw [hB, smul_zero, add_zero] at hx
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  exact ⟨hB, (smul_eq_zero.mp hx).resolve_left (Complex.ofReal_ne_zero.mpr hs.ne')⟩


private theorem dot_xy_eq_zero_of_orthogonal (m t w v : Fin 3 → ℝ)
    (hm : m 2 = 0) (ht : t 2 = 0) (hv : v 2 = 0)
    (hmN : normSq3 m = 1) (htN : normSq3 t = 1)
    (hmt : dot3 m t = 0) (hwt : dot3 w t = 0) (hvm : dot3 v m = 0) :
    dot3 w v = 0 := by
  simp only [normSq3, dot3, hm, ht, hv, mul_zero, add_zero] at hmN htN hmt hwt hvm ⊢
  let d := t 0 * m 1 - t 1 * m 0
  have hd : d ^ 2 = 1 := by
    dsimp only [d]
    linear_combination (m 0 * m 0 + m 1 * m 1) * htN + hmN - (m 0 * t 0 + m 1 * t 1) * hmt
  have hdne : d ≠ 0 := by
    intro h
    rw [h] at hd
    norm_num at hd
  apply (mul_eq_zero.mp (show d * (w 0 * v 0 + w 1 * v 1) = 0 by
    dsimp only [d]
    linear_combination (v 0 * m 1 - v 1 * m 0) * hwt -
      (w 0 * t 1 - w 1 * t 0) * hvm + (w 0 * v 1 - w 1 * v 0) * hmt)).resolve_left hdne

private theorem TwoAngleKak.weighted_plane_axis (G : TwoAngleKak)
    (z m t : Fin 3 → ℝ) (hz : z = (blochRot G.VA).mulVec axisZ)
    (hm : m = (blochRot G.VM).mulVec axisY)
    (hZ₂ : z 2 = 0) (hM₂ : m 2 = 0) (hT₂ : t 2 = 0)
    (hTnorm : normSq3 t = 1) (hMT : dot3 m t = 0)
    (hDual : z 0 * Real.cos (2 * G.cx) * Real.sin (2 * G.cy) * m 1 =
      z 1 * Real.sin (2 * G.cx) * Real.cos (2 * G.cy) * m 0)
    (a : ℝ) (v : Fin 3 → ℝ) (horth : dot3 ((blochRot G.VM).mulVec v) t = 0)
    (hTrace : partialTraceM2 (G.gate * (((1 : CMatrix Qubit Qubit) + (a : ℂ) • pauliZ) ⊗ₖ
      pauliVec v) * G.gateᴴ) = 0) :
    (blochRot G.VM).mulVec v 2 = 0 := by
  let q := z 1 * Real.sin (2 * G.cx) * Real.cos (2 * G.cy)
  let p := z 0 * Real.cos (2 * G.cx) * Real.sin (2 * G.cy)
  let n : Fin 3 → ℝ := ![-q, p, 0]
  let w := (blochRot G.VM).mulVec v
  have hMnorm : normSq3 m = 1 := by
    rw [hm]
    exact (blochRot_dot G.VM G.vM axisY axisY).trans
      (by norm_num [normSq3, dot3, axisY, fin3_vec_2])
  have hnm : dot3 n m = 0 := by
    simp only [dot3, n, fin3_vec_0, fin3_vec_1, fin3_vec_2, zero_mul, add_zero, p, q]
    linear_combination hDual
  have hn : dot3 w n = 0 := dot_xy_eq_zero_of_orthogonal m t w n hM₂ hT₂ rfl hMnorm hTnorm hMT horth hnm
  simp only [dot3, n, fin3_vec_0, fin3_vec_1, fin3_vec_2, mul_zero, add_zero, p, q] at hn
  have hl := G.weighted_axis_trace a (hz ▸ hZ₂) v hTrace
  rw [← hz] at hl
  have hz' : w 2 * Real.sin (2 * G.cx) * Real.sin (2 * G.cy) = 0 := by
    simp only [traceKernelLaw, Pi.smul_apply, smul_eq_mul] at hl
    dsimp only [w] at hn ⊢
    linear_combination hl - a * hn
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz').resolve_right G.sin_y_pos.ne')).resolve_right G.sin_x_pos.ne'

private def axisX : Fin 3 → ℝ := ![1, 0, 0]

private theorem axisX_norm : normSq3 axisX = 1 := by
  norm_num [normSq3, dot3, axisX, fin3_vec_2]

private theorem cross_trace_prevents_parallel_mediator_axes (G : TwoAngleKak)
    (a b c : ℝ) (hb : 0 < b)
    (hG : partialTraceRight (localLiftA G.gate * (omegaDiag a b c ⊗ₖ pauliY) *
      (localLiftA G.gate)ᴴ) = 0) (hc : c ≠ a * b)
    (UM VM : CMatrix Qubit Qubit)
    (hUM : UMᴴ * UM = 1 ∧ UM * UMᴴ = 1) (hVM : VMᴴ * VM = 1 ∧ VM * VMᴴ = 1)
    (hm₀ : (blochRot VM).mulVec axisY 0 = 0)
    (hYu : dot3 axisY ((blochRot VMᴴ).mulVec axisX) = 0)
    (hZu : dot3 ((blochRot VMᴴ).mulVec axisX) ((blochRot G.VMᴴ).mulVec axisZ) = 0)
    (hCross : let m := (blochRot VM).mulVec axisY
      let v := (blochRot UM).mulVec m
      let w := (blochRot UM).mulVec ![0, m 2, -m 1]
      partialTraceM2 (G.gate * (((b : ℂ) • (1 : CMatrix Qubit Qubit) + (c : ℂ) • pauliZ) ⊗ₖ
          pauliVec v) * G.gateᴴ) = 0 ∧
      partialTraceM2 (G.gate * (((1 : CMatrix Qubit Qubit) + (a : ℂ) • pauliZ) ⊗ₖ
          pauliVec w) * G.gateᴴ) = 0) :
    ¬ ((blochRot VMᴴ).mulVec axisX = (blochRot UM).mulVec axisX ∨
       (blochRot VMᴴ).mulVec axisX = -((blochRot UM).mulVec axisX)) := by
  intro hPar
  let u := (blochRot VMᴴ).mulVec axisX
  let u' := (blochRot UM).mulVec axisX
  let t := (blochRot G.VM).mulVec u
  let m := (blochRot VM).mulVec axisY
  let p : Fin 3 → ℝ := ![0, m 2, -m 1]
  let v := (blochRot UM).mulVec m
  let w := (blochRot UM).mulVec p
  let v' := (blochRot G.VM).mulVec v
  let w' := (blochRot G.VM).mulVec w
  let z := (blochRot G.VA).mulVec axisZ
  let n := (blochRot G.VM).mulVec axisY
  have hUP : ∀ x, dot3 x u' = 0 → dot3 x u = 0 := by
    intro x hx
    change u = u' ∨ u = -u' at hPar
    rcases hPar with h | h
    · rwa [h]
    · rw [h]
      simp only [dot3, Pi.neg_apply] at hx ⊢
      linear_combination -hx
  have hT : t 2 = 0 := (dot_axisZ_eq G u).symm.trans hZu
  have hN : normSq3 t = 1 := (blochRot_dot G.VM G.vM u u).trans
    ((blochRot_dot VMᴴ (by simpa using ⟨hVM.2, hVM.1⟩) axisX axisX).trans axisX_norm)
  have hnt : dot3 n t = 0 := (blochRot_dot G.VM G.vM axisY u).trans hYu
  have hv : dot3 v' t = 0 := by
    rw [blochRot_dot G.VM G.vM]
    apply hUP
    rw [blochRot_dot UM hUM]
    simp [axisX, dot3, fin3_vec_2, m, hm₀]
  have hw : dot3 w' t = 0 := by
    rw [blochRot_dot G.VM G.vM]
    apply hUP
    rw [blochRot_dot UM hUM]
    simp [axisX, p, dot3, fin3_vec_2]
  obtain ⟨hz₂, hn₂, hDual⟩ := G.diagonal_bias_data a b c hc hG
  have h₁ : partialTraceM2 (G.gate *
        (((1 : CMatrix Qubit Qubit) + ((c / b : ℝ) : ℂ) • pauliZ) ⊗ₖ pauliVec v) * G.gateᴴ) = 0 := by
    have hRewrite : (b : ℂ) • ((1 : CMatrix Qubit Qubit) +
        ((c / b : ℝ) : ℂ) • pauliZ) = (b : ℂ) • (1 : CMatrix Qubit Qubit) + (c : ℂ) • pauliZ := by
      simp only [smul_add, smul_smul, Complex.ofReal_div]
      rw [show (b : ℂ) * ((c : ℂ) / (b : ℂ)) = c by
        field_simp [Complex.ofReal_ne_zero.mpr hb.ne']]
    have he := hCross.1
    rw [← hRewrite] at he
    simp only [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, partialTraceM2_smul] at he
    exact (smul_eq_zero.mp he).resolve_left (Complex.ofReal_ne_zero.mpr hb.ne')
  have hv₂ : v' 2 = 0 := G.weighted_plane_axis z n t rfl rfl hz₂ hn₂ hT hN hnt hDual _ v hv h₁
  have hw₂ : w' 2 = 0 := G.weighted_plane_axis z n t rfl rfl hz₂ hn₂ hT hN hnt hDual _ w hw hCross.2
  have hmv : normSq3 m = 1 := (blochRot_dot VM hVM axisY axisY).trans
    (by norm_num [axisY, normSq3, dot3, fin3_vec_2])
  have hpn : normSq3 p = 1 := by
    change m 0 = 0 at hm₀
    simp only [normSq3, dot3, hm₀, mul_zero, zero_add, p, fin3_vec_0, fin3_vec_1, fin3_vec_2] at hmv ⊢
    linear_combination hmv
  have hvN : normSq3 v' = 1 := (blochRot_dot G.VM G.vM v v).trans ((blochRot_dot UM hUM m m).trans hmv)
  have hwN : normSq3 w' = 1 := (blochRot_dot G.VM G.vM w w).trans ((blochRot_dot UM hUM p p).trans hpn)
  have hvw : dot3 v' w' = 0 := by
    rw [blochRot_dot G.VM G.vM, blochRot_dot UM hUM]
    simp [dot3, p, fin3_vec_2]
    ring
  have htv : dot3 t v' = 0 := by
    simp only [dot3, mul_comm] at hv ⊢
    exact hv
  have he : dot3 t t = 0 :=
    dot_xy_eq_zero_of_orthogonal v' w' t t hv₂ hw₂ hT hvN hwN hvw
      (by simpa only [dot3, mul_comm] using hw) htv
  linarith [show dot3 t t = 1 from hN]


private structure OneAngleKak where
  θ : ℝ
  β : ℝ
  UA : CMatrix Qubit Qubit
  UM : CMatrix Qubit Qubit
  VA : CMatrix Qubit Qubit
  VM : CMatrix Qubit Qubit
  uA : UAᴴ * UA = 1 ∧ UA * UAᴴ = 1
  uM : UMᴴ * UM = 1 ∧ UM * UMᴴ = 1
  vA : VAᴴ * VA = 1 ∧ VA * VAᴴ = 1
  vM : VMᴴ * VM = 1 ∧ VM * VMᴴ = 1
  pos : 0 < β
  le_pi : β ≤ Real.pi / 4

private def OneAngleKak.gate (F : OneAngleKak) :=
  cartanGate F.θ F.β 0 0 F.UA F.UM F.VA F.VM

private def OneAngleKak.adj (F : OneAngleKak) : OneAngleKak where
  θ := -F.θ
  β := F.β
  UA := F.VAᴴ * pauliZ
  UM := F.VMᴴ
  VA := pauliZ * F.UAᴴ
  VM := F.UMᴴ
  uA := unit_mul (by simpa using ⟨F.vA.2, F.vA.1⟩) pauliZ_unitary_closure3
  uM := by simpa using ⟨F.vM.2, F.vM.1⟩
  vA := unit_mul pauliZ_unitary_closure3 (by simpa using ⟨F.uA.2, F.uA.1⟩)
  vM := by simpa using ⟨F.uM.2, F.uM.1⟩
  pos := F.pos
  le_pi := F.le_pi

private theorem OneAngleKak.adj_gate (F : OneAngleKak) : F.adj.gate = F.gateᴴ :=
  (caseC_adj_kak F.θ F.β 0 F.UA F.UM F.VA F.VM).symm

private def OneAngleKak.transverse (F : OneAngleKak) : Prop :=
  ((blochRot F.VA).mulVec axisZ) 1 ≠ 0 ∨ ((blochRot F.VA).mulVec axisZ) 2 ≠ 0

private theorem dot_axisX_eq (V : CMatrix Qubit Qubit) (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1)
    (w : Fin 3 → ℝ) : dot3 w ((blochRot Vᴴ).mulVec axisX) = (blochRot V).mulVec w 0 := by
  rw [← blochRot_dot V hV, blochRot_conjTranspose, Matrix.mulVec_mulVec,
    (blochRot_orthogonal V hV).2, Matrix.one_mulVec]
  simp [dot3, axisX, fin3_vec_2]

private theorem OneAngleKak.square_axes (F : OneAngleKak) (hAB : IsCaseAB (F.gate * F.gate)) :
    let i := (blochRot F.VAᴴ).mulVec axisX
    let o := (blochRot F.UA).mulVec axisX
    let u := (blochRot F.VMᴴ).mulVec axisX
    let v := (blochRot F.UM).mulVec axisX
    (i = o ∨ i = -o) ∨ (u = v ∨ u = -v) := by
  intro i o u v
  let A := F.UA * F.VA
  let M := F.UM * F.VM
  let L := A ⊗ₖ M
  have huA := unit_mul F.uA F.vA
  have huM := unit_mul F.uM F.vM
  let E := expCaseB F.β i u
  let E' := expCaseB F.β o v
  have p := caseB_polar_form F.β F.UA F.UM F.VA F.VM F.uA F.uM F.vA F.vM
  simp only [← blochRot_conjTranspose] at p
  have hi : F.gate = Complex.exp (Complex.I * (F.θ : ℂ)) • (L * E) := congrArg _ p.1
  have ho : F.gate = Complex.exp (Complex.I * (F.θ : ℂ)) • (E' * L) := congrArg _ p.2.1
  have hprod : F.gate * F.gate = Complex.exp (Complex.I * ((F.θ + F.θ : ℝ) : ℂ)) •
      (L * (E * E') * L) := by
    -- Rewrite the second occurrence using the output polar form.
    have hL : F.gate * F.gate = (Complex.exp (Complex.I * (F.θ : ℂ)) • (L * E)) *
        (Complex.exp (Complex.I * (F.θ : ℂ)) • (E' * L)) := by
      nth_rw 1 [hi]
      rw [ho]
    rw [hL]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.exp_add, Matrix.mul_assoc,
      Complex.ofReal_add, mul_add]
  rw [hprod] at hAB
  have h := isCaseAB_conj_local_right A M huA huM (isCaseAB_smul hAB)
  exact caseB_product_axes_aligned F.β F.β i u o v ⟨F.pos, F.le_pi⟩ ⟨F.pos, F.le_pi⟩
    ((blochRot_dot F.VAᴴ (by simpa using ⟨F.vA.2, F.vA.1⟩) _ _).trans axisX_norm)
    ((blochRot_dot F.VMᴴ F.adj.uM _ _).trans axisX_norm)
    ((blochRot_dot F.UA F.uA _ _).trans axisX_norm)
    ((blochRot_dot F.UM F.uM _ _).trans axisX_norm)
    (isCaseAB_conj_local_left A M huA huM h)

private theorem OneAngleKak.adj_transverse (F : OneAngleKak) (hF : F.transverse)
    (hPar : (blochRot F.VAᴴ).mulVec axisX = (blochRot F.UA).mulVec axisX ∨
      (blochRot F.VAᴴ).mulVec axisX = -((blochRot F.UA).mulVec axisX)) : F.adj.transverse := by
  by_contra h
  simp only [OneAngleKak.transverse, not_or, not_ne_iff] at h
  let vi := (blochRot F.VA).mulVec axisZ
  let vo := (blochRot F.UAᴴ).mulVec axisZ
  have hvA : F.UAᴴᴴ * F.UAᴴ = 1 ∧ F.UAᴴ * F.UAᴴᴴ = 1 := by simpa using ⟨F.uA.2, F.uA.1⟩
  simp only [OneAngleKak.adj, blochRot_mul pauliZ _ pauliZ_unitary_closure3 hvA,
    ← Matrix.mulVec_mulVec, blochRot_pauliZ_mulVec, fin3_vec_1, fin3_vec_2, neg_eq_zero] at h
  have hDot := dot_axisX_eq F.VA F.vA axisZ
  have hDot' := dot_axisX_eq F.UAᴴ hvA axisZ
  rw [Matrix.conjTranspose_conjTranspose] at hDot'
  have hEq : vi 0 ^ 2 = vo 0 ^ 2 := by
    change dot3 axisZ _ = vi 0 at hDot
    change dot3 axisZ _ = vo 0 at hDot'
    rw [← hDot, ← hDot']
    rcases hPar with he | he
    · rw [he]
    · rw [he]
      simp [dot3]
      ring
  have hi : normSq3 vi = 1 := (blochRot_dot F.VA F.vA axisZ axisZ).trans axisZ_norm
  have ho : normSq3 vo = 1 := (blochRot_dot F.UAᴴ hvA axisZ axisZ).trans axisZ_norm
  change vo 1 = 0 ∧ vo 2 = 0 at h
  simp only [normSq3, dot3, h.1, h.2, mul_zero, add_zero] at ho
  simp only [normSq3, dot3] at hi
  have hZero : vi 1 ^ 2 + vi 2 ^ 2 = 0 := by nlinarith only [hi, ho, hEq]
  rcases hF with he | he
  · nlinarith [sq_pos_of_ne_zero (show vi 1 ≠ 0 from he), sq_nonneg (vi 2)]
  · nlinarith [sq_pos_of_ne_zero (show vi 2 ≠ 0 from he), sq_nonneg (vi 1)]

open private caseB_ann_implies_orth_uIn from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2

private theorem OneAngleKak.ann_orth_mediator (F : OneAngleKak) (b : ℝ) (hb : 0 < b)
    (hTrans : F.transverse) (v : Fin 3 → ℝ)
    (h : partialTraceM2 (F.gate * (((1 : CMatrix Qubit Qubit) + (b : ℂ) • pauliZ) ⊗ₖ pauliVec v) *
      F.gateᴴ) = 0) : dot3 v ((blochRot F.VMᴴ).mulVec axisX) = 0 := by
  rw [blochRot_conjTranspose]
  apply caseB_ann_implies_orth_uIn F.θ F.β b hb F.pos F.le_pi F.UA F.UM F.VA F.VM
    F.uA F.uM F.vA F.vM hTrans v
  have hp : pauliVec ![0, 0, b] = (b : ℂ) • pauliZ := by simp [pauliVec]
  rw [hp]
  change partialTraceM2 (F.gate *
      ((((2 : ℂ)⁻¹) • ((1 : CMatrix Qubit Qubit) + (b : ℂ) • pauliZ)) ⊗ₖ pauliVec v) *
      F.gateᴴ) = 0
  rw [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, partialTraceM2_smul, h, smul_zero]

private theorem case2b_no_transverse_opposite_caseB
    (a b c : ℝ) (hb : 0 < b) (hc : c ≠ a * b)
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (hGAa : ∀ g ∈ GA, gᴴ ∈ GA) (hGBa : ∀ h ∈ GB, hᴴ ∈ GB)
    (g : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hg : g ∈ GA) (hgU : gᴴ * g = 1 ∧ g * gᴴ = 1) (hgC : ¬ IsCaseAB g)
    (F : OneAngleKak) (hF : F.gate ∈ GB) (hSqAB : IsCaseAB (F.gate * F.gate))
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0) :
    ¬ F.transverse := by
  intro hTrans
  obtain ⟨G, rfl⟩ :=
    TwoAngleKak.diagonal_frames_for g hgU hgC a b c hc (hAnn _ (genByLocal_siteA hg))
  have hGA' : G.adj.gate ∈ GA := by rw [G.adj_gate]; exact hGAa _ hg
  have hFA' : F.adj.gate ∈ GB := by rw [F.adj_gate]; exact hGBa _ hF
  have hAnn' := swap_genByLocal_annihilation GA GB _ hAnn
  rw [swapPathMatrix_omegaDiag] at hAnn'
  have hc' : c ≠ b * a := by simpa only [mul_comm b a] using hc
  have hY (K : OneAngleKak) (hK : K.gate ∈ GB) (hKT : K.transverse) :
      dot3 axisY ((blochRot K.VMᴴ).mulVec axisX) = 0 := by
    obtain ⟨hI, hZ⟩ := caseC_diagonal_depth1_trace_tests b a c hc' K.gate
      (hAnn' _ (genByLocal_siteA hK))
    apply K.ann_orth_mediator b hb hKT
    have hp : pauliVec axisY = pauliY := by simp [axisY, pauliVec]
    simp only [hp, Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, partialTraceM2_add, partialTraceM2_smul,
      hI, hZ, smul_zero, add_zero]
  have hGZ (J : TwoAngleKak) (hJ : J.gate ∈ GA)
      (K : OneAngleKak) (hK : K.gate ∈ GB) (hKT : K.transverse) :
      dot3 ((blochRot J.UM).mulVec axisZ) ((blochRot K.VMᴴ).mulVec axisX) = 0 := by
    obtain ⟨_, hu, _⟩ := caseC_diagonal_depth2_trace_tests a b c J.θ J.cx J.cy 0 hc
      J.UA J.UM J.VA J.VM J.uA J.uM J.vA J.vM (by simpa using J.cy_pos.le) J.cy_pos J.cy_le J.cx_le
      K.gate (hAnn _ (genByLocal_siteA hJ)) (hAnn _ (GenByLocal.mul_siteB hK (genByLocal_siteA hJ)))
    exact K.ann_orth_mediator b hb hKT _ hu
  have hGZ' := hGZ G.adj hGA' F hF hTrans
  change dot3 ((blochRot G.VMᴴ).mulVec axisZ) _ = 0 at hGZ'
  have hNoPar := cross_trace_prevents_parallel_mediator_axes G a b c hb
    (hAnn _ (genByLocal_siteA hg)) hc F.UM F.VM F.uM F.vM
    ((dot_axisX_eq F.VM F.vM axisY).symm.trans (hY F hF hTrans)) (hY F hF hTrans)
    (by simpa only [dot3, mul_comm] using hGZ')
    (caseB_diagonal_cross_tests a b c F.θ F.β F.pos F.le_pi F.UA F.UM F.VA F.VM
      F.uA F.uM F.vA F.vM G.gate ((dot_axisX_eq F.VM F.vM axisY).symm.trans (hY F hF hTrans)) hTrans
      (hAnn _ (GenByLocal.mul_siteA hg (genByLocal_siteB hF))))
  have hA := (F.square_axes hSqAB).resolve_right hNoPar
  have hT' := F.adj_transverse hTrans hA
  let u := (blochRot F.VMᴴ).mulVec axisX
  let v := (blochRot F.UM).mulVec axisX
  let w := (blochRot G.UM).mulVec axisZ
  have hu := (blochRot_dot F.VMᴴ F.adj.uM axisX axisX).trans axisX_norm
  have hv := (blochRot_dot F.UM F.uM axisX axisX).trans axisX_norm
  have hw := (blochRot_dot G.UM G.uM axisZ axisZ).trans axisZ_norm
  have hvY : dot3 axisY v = 0 := by
    simpa only [v, OneAngleKak.adj, Matrix.conjTranspose_conjTranspose] using hY F.adj hFA' hT'
  have hwY : dot3 axisY w = 0 := by
    have hz := (G.adj.diagonal_bias_data a b c hc (hAnn _ (genByLocal_siteA hGA'))).2.1
    have h := (dot_axisZ_eq G.adj axisY).trans hz
    simpa only [w, TwoAngleKak.adj, Matrix.conjTranspose_conjTranspose] using h
  have hwv : dot3 w v = 0 := by
    simpa only [v, w, OneAngleKak.adj, Matrix.conjTranspose_conjTranspose] using hGZ G hg F.adj hFA' hT'
  rcases unit_axes_of_common_perp u v w hu hv (fun he => one_ne_zero (hw.symm.trans he)) (hY F hF hTrans) hvY hwY (hGZ G hg F hF hTrans) hwv with h | h
  · exact hNoPar (Or.inl h.symm)
  · exact hNoPar (Or.inr (show u = -v by rw [h, neg_neg]))


/-- Case 2b with a Case C gate at A, a Case A/B subgroup at B, and
positive bias at B. Both the correlated and the zero-correlation inputs
are covered whenever the diagonal state has Schmidt rank two. -/
theorem caseC_case2b_caseAB_biased_ppt
    (a b c : ℝ) (hb : 0 < b) (hc : c ≠ a * b)
    (hPSD : (omegaDiag a b c).PosSemidef)
    (hSep : IsPSDProductSum (omegaDiag a b c))
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (hGAa : ∀ g ∈ GA, gᴴ ∈ GA)
    (hGBu : ∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1)
    (hGBm : ∀ h ∈ GB, ∀ h' ∈ GB, h * h' ∈ GB)
    (hGBa : ∀ h ∈ GB, hᴴ ∈ GB) (hGBAB : ∀ h ∈ GB, IsCaseAB h)
    (g : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hg : g ∈ GA) (hgU : gᴴ * g = 1 ∧ g * gᴴ = 1) (hgC : ¬ IsCaseAB g)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag a b c ⊗ₖ pauliY) * Wᴴ) = 0)
    (W : CMatrix (Whole Qubit) (Whole Qubit)) (hW : GenByLocal GA GB W)
    (ρ : CMatrix Qubit Qubit) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (W * (omegaDiag a b c ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  by_cases hLoc : ∀ h ∈ GB, IsLocalProduct h
  · exact purelyLocal_B_genByLocal_ppt GA GB hLoc _ hSep W hW ρ hρ
  push_neg at hLoc
  obtain ⟨h₀, hh₀, hh₀_nl⟩ := hLoc
  have hNonLoc_pres (h : CMatrix (Qubit × Qubit) (Qubit × Qubit))
      (hh : h ∈ GB) (hNl : ¬ IsLocalProduct h) : PreservesAxisA ![0, 0, 1] h := by
    obtain ⟨θ, β, UA, UM, VA, VM, hUA, hUM, hVA, hVM, hβ, hβ', hEq⟩ :=
      caseB_extract_kak h (hGBu h hh) (hGBAB h hh) hNl
    let F : OneAngleKak := ⟨θ, β, UA, UM, VA, VM, hUA, hUM, hVA, hVM, hβ, hβ'⟩
    have he : h = F.gate := hEq
    have hF : F.gate ∈ GB := he ▸ hh
    have hF' : F.adj.gate ∈ GB := by rw [F.adj_gate]; exact hGBa _ hF
    have hi := case2b_no_transverse_opposite_caseB a b c hb hc GA GB hGAa hGBa g hg hgU hgC
      F hF (hGBAB _ (hGBm _ hF _ hF)) hAnn
    have ho := case2b_no_transverse_opposite_caseB a b c hb hc GA GB hGAa hGBa g hg hgU hgC
      F.adj hF' (hGBAB _ (hGBm _ hF' _ hF')) hAnn
    simp only [OneAngleKak.transverse, not_or, not_ne_iff] at hi ho
    have hUAh : UAᴴᴴ * UAᴴ = 1 ∧ UAᴴ * UAᴴᴴ = 1 := by simpa using ⟨hUA.2, hUA.1⟩
    simp only [F, OneAngleKak.adj, blochRot_mul pauliZ _ pauliZ_unitary_closure3 hUAh,
      ← Matrix.mulVec_mulVec, blochRot_pauliZ_mulVec, fin3_vec_1, fin3_vec_2, neg_eq_zero,
      blochRot_conjTranspose] at ho
    rw [hEq]
    exact caseB_preservesAxisZ_of_bIn_bOut_x θ β UA UM VA VM hUA hUM hVA hVM hi.1 hi.2 ho.1 ho.2
  have hPres : ∀ h ∈ GB, PreservesAxisA ![0, 0, 1] h := by
    intro h hh
    by_cases hLocal : IsLocalProduct h
    · have hMul_nl : ¬ IsLocalProduct (h * h₀) := by
        intro ⟨U, V, hU, hV, heq⟩
        obtain ⟨Uh, Vh, hUh, hVh, hh_l⟩ := hLocal
        apply hh₀_nl
        refine ⟨Uhᴴ * U, Vhᴴ * V,
          unit_mul (by simpa using ⟨hUh.2, hUh.1⟩) hU,
          unit_mul (by simpa using ⟨hVh.2, hVh.1⟩) hV, ?_⟩
        calc h₀ = hᴴ * (h * h₀) := by rw [← Matrix.mul_assoc, (hGBu h hh).1, Matrix.one_mul]
          _ = (Uh ⊗ₖ Vh)ᴴ * (U ⊗ₖ V) := by rw [heq, hh_l]
          _ = (Uhᴴ * U) ⊗ₖ (Vhᴴ * V) := by rw [kronecker_conjTranspose, ← Matrix.mul_kronecker_mul]
      have hP1 := hNonLoc_pres (h * h₀) (hGBm h hh h₀ hh₀) hMul_nl
      have hP0_inv := preservesAxisA_conjTranspose (hGBu h₀ hh₀) (hNonLoc_pres h₀ hh₀ hh₀_nl)
      have hEq : h = (h * h₀) * h₀ᴴ := by rw [Matrix.mul_assoc, (hGBu h₀ hh₀).2, Matrix.mul_one]
      let P := pauliVec ![0, 0, 1] ⊗ₖ (1 : CMatrix Qubit Qubit)
      have hStep : h * P * hᴴ = (h * h₀) * (h₀ᴴ * P * h₀) * (h * h₀)ᴴ := by
        conv_lhs => rw [hEq]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [PreservesAxisA]
      change h * P * hᴴ = P ∨ h * P * hᴴ = -P
      rw [hStep]
      rw [PreservesAxisA, Matrix.conjTranspose_conjTranspose] at hP0_inv
      rcases hP0_inv with hp | hp
      · rw [hp]
        exact hP1
      · rw [hp, Matrix.mul_neg, Matrix.neg_mul]
        rcases hP1 with hp' | hp'
        · exact Or.inr (by rw [hp'])
        · exact Or.inl (by rw [hp', neg_neg])
    · exact hNonLoc_pres h hh hLocal
  have hDiag (i j k l : Qubit) (hl : k ≠ l) : omegaDiag a b c (i, k) (j, l) = 0 := by
    rcases fin2_cases k with rfl | rfl <;> rcases fin2_cases l with rfl | rfl
    · exact (hl rfl).elim
    · simp [omegaDiag, Matrix.kroneckerMap_apply, Matrix.one_apply, pauliZ]
    · simp [omegaDiag, Matrix.kroneckerMap_apply, Matrix.one_apply, pauliZ]
    · exact (hl rfl).elim
  exact oneSite_z_genByLocal_ppt_B GA GB hGBu hPres _ hPSD hDiag W hW ρ hρ


/-- Pair-only form of the literal block reduction. The blockwise letter
hypothesis supplies component monomiality with the identity permutation. -/
theorem quantumContext_pair_decoupled_noIdle_ppt_of_d2
    (canonical : D2RankLe2Ppt)
    {B ι : Type} [Fintype B] [DecidableEq B] [Nonempty B] [Fintype ι] [DecidableEq ι]
    (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hRank : IsRankLe2Sep ctx.ω.matrix)
    (comp : Qubit × B → ι) (hCross : ∀ i j, comp i ≠ comp j → H i j = 0)
    (hSize : ∀ c, Fintype.card {j : Qubit × B // comp j = c} = 2)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hBlock : ∀ l ∈ word, ∀ (p q : Path) (i j : Qubit × B),
      comp i ≠ comp j → l.toMatrix (p, i) (q, j) = 0)
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef := by
  refine quantumContext_pair_decoupled_ppt_of_d2 canonical ctx H hH hKern hRank comp hCross
    (fun c => Or.inr (hSize c)) word hWord ?_ ?_ ρ hρ
  · intro l hl
    refine ⟨Equiv.refl _, ?_⟩
    exact hBlock l hl
  · intro c _ l hl p q i j
    by_cases he : comp i = comp j
    · exact Or.inl (by rw [he])
    · exact Or.inr (hBlock l hl p q i j he)

/-- PPT on a specified matter state for two adjoint-closed multiplicative
local alphabets, with the Pauli-Y test on the full generated protocol. -/
def D2MatterPpt (ω : CMatrix Path Path) : Prop :=
  ∀ (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit))),
    (∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1) →
    (∀ g ∈ GA, ∀ g' ∈ GA, g * g' ∈ GA) →
    (∀ g ∈ GA, gᴴ ∈ GA) →
    (∀ h ∈ GB, hᴴ * h = 1 ∧ h * hᴴ = 1) →
    (∀ h ∈ GB, ∀ h' ∈ GB, h * h' ∈ GB) →
    (∀ h ∈ GB, hᴴ ∈ GB) →
    (∀ W, GenByLocal GA GB W → partialTraceRight (W * (ω ⊗ₖ pauliY) * Wᴴ) = 0) →
    ∀ W, GenByLocal GA GB W → ∀ ρ : CMatrix Qubit Qubit, ρ.PosSemidef →
      (Classification.partialTranspose (partialTraceRight (W * (ω ⊗ₖ ρ) * Wᴴ))).PosSemidef

private theorem rank_one_of_det_zero (X : CMatrix Qubit Qubit) (h : X.det = 0) :
    ∃ u v : Qubit → ℂ, X = Matrix.vecMulVec u v := by
  rw [Matrix.det_fin_two] at h
  by_cases h₀ : X 0 0 ≠ 0
  · refine ⟨fun i => X i 0, ![1, X 0 1 / X 0 0], ?_⟩
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [Matrix.vecMulVec_apply]
    · field_simp
    · field_simp
      linear_combination h
  by_cases h₁ : X 0 1 ≠ 0
  · have h₁₀ : X 1 0 = 0 := by
      push_neg at h₀
      rw [h₀, zero_mul, zero_sub, neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left h₁
    refine ⟨fun i => X i 1, ![0, 1], ?_⟩
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp_all [Matrix.vecMulVec_apply]
  · push_neg at h₀ h₁
    refine ⟨![0, 1], fun j => X 1 j, ?_⟩
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [Matrix.vecMulVec_apply, h₀, h₁]

private theorem vecMulVec_fst_ne_zero {α β : Type*} {x : α → ℂ} {y : β → ℂ}
    (h : Matrix.vecMulVec x y ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact h (by ext; simp [Matrix.vecMulVec_apply])

private theorem vecMulVec_snd_ne_zero {α β : Type*} {x : α → ℂ} {y : β → ℂ}
    (h : Matrix.vecMulVec x y ≠ 0) : y ≠ 0 := by
  rintro rfl
  exact h (by ext; simp [Matrix.vecMulVec_apply])

private theorem exists_nonzero_entry {α : Type*} (x : α → ℂ) (hx : x ≠ 0) :
    ∃ i, x i ≠ 0 := by
  by_contra! h
  exact hx (funext h)

private theorem vecMulVec_hermitian_trace_zero {P : Type*} [Fintype P]
    (x y : P → ℂ) (hx : x ≠ 0)
    (hH : (Matrix.vecMulVec x (star y)).IsHermitian)
    (hTr : Matrix.trace (Matrix.vecMulVec x (star y)) = 0) :
    y = 0 := by
  obtain ⟨i, hi⟩ := exists_nonzero_entry x hx
  have hHerm (j : P) : x i * star (y j) = y i * star (x j) := by
    have h := congrFun (congrFun hH i) j
    simpa [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, star_mul, mul_comm] using h.symm
  have hTrace : x i * Matrix.trace (Matrix.vecMulVec x (star y)) =
      y i * ∑ j, ((Complex.normSq (x j) : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_left_comm, hHerm, mul_left_comm, ← Complex.mul_conj]
    rfl
  have hNorm : (0 : ℝ) < ∑ j, Complex.normSq (x j) :=
    Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  rw [hTr, mul_zero, ← Complex.ofReal_sum] at hTrace
  have hy : y i = 0 := (mul_eq_zero.mp hTrace.symm).resolve_right
    (Complex.ofReal_ne_zero.mpr hNorm.ne')
  ext j
  simp only [hy, zero_mul] at hHerm
  exact star_eq_zero.mp ((mul_eq_zero.mp (hHerm j)).resolve_left hi)

private theorem rank_one_cross_zero {P : Type*} [Fintype P] (u : P → ℂ) (v : Qubit → ℂ)
    (Y : CMatrix P Qubit) (hu : u ≠ 0)
    (hH : (Matrix.vecMulVec u v * Yᴴ).IsHermitian)
    (hTr : Matrix.trace (Matrix.vecMulVec u v * Yᴴ) = 0) :
    Matrix.vecMulVec u v * Yᴴ = 0 := by
  let w := Y.mulVec (star v)
  have he : Matrix.vecMulVec u v * Yᴴ = Matrix.vecMulVec u (star w) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, Matrix.mulVec,
      dotProduct, Pi.star_apply, w, star_sum, star_mul, star_star, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [he] at hH hTr ⊢
  rw [vecMulVec_hermitian_trace_zero u w hu hH hTr]
  ext
  simp [Matrix.vecMulVec_apply]

private theorem rank_one_of_cross_zero {P Q : Type*} (u : P → ℂ) (v : Qubit → ℂ)
    (Y : CMatrix Q Qubit) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : Matrix.vecMulVec u v * Yᴴ = 0) :
    ∃ r : Q → ℂ, ∃ s : Qubit → ℂ, Y = Matrix.vecMulVec r s ∧
      (∑ k, v k * star (s k)) = 0 := by
  obtain ⟨i, hi⟩ := exists_nonzero_entry u hu
  have hRow (j : Q) : v 0 * star (Y j 0) + v 1 * star (Y j 1) = 0 := by
    have h' := congrFun (congrFun h i) j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, Matrix.zero_apply,
      Fin.sum_univ_two, mul_assoc, ← mul_add] at h'
    exact (mul_eq_zero.mp h').resolve_left hi
  let s : Qubit → ℂ := ![-star (v 1), star (v 0)]
  refine ⟨fun j => if v 0 = 0 then Y j 0 / s 0 else Y j 1 / s 1, s, ?_, ?_⟩
  · ext j k
    simp only [Matrix.vecMulVec_apply]
    by_cases h₀ : v 0 = 0
    · have h₁ : v 1 ≠ 0 := by
        intro h₁
        apply hv
        funext k
        rcases fin2_cases k with rfl | rfl <;> assumption
      have hY : Y j 1 = 0 := by
        specialize hRow j
        rw [h₀, zero_mul, zero_add] at hRow
        exact star_eq_zero.mp ((mul_eq_zero.mp hRow).resolve_left h₁)
      have hs₀ : s 0 ≠ 0 := neg_ne_zero.mpr (by simpa using h₁)
      rcases fin2_cases k with rfl | rfl
      · simp [h₀, hs₀]
      · simp [s, h₀, hY]
    · have hs₁ : s 1 ≠ 0 := by simpa [s] using h₀
      rcases fin2_cases k with rfl | rfl
      · simp only [h₀, if_false]
        field_simp
        have he := congrArg star (hRow j)
        simp only [star_add, star_mul, star_star, star_zero, s, Matrix.cons_val_zero, Matrix.cons_val_one] at he ⊢
        linear_combination he
      · simp [h₀, hs₁]
  · simp [s, Fin.sum_univ_two]
    ring

private def pureRotation (a b : ℝ) : CMatrix Qubit Qubit :=
  !![(a : ℂ), -(b : ℂ); (b : ℂ), (a : ℂ)]

private theorem pureRotation_unit (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    (pureRotation a b)ᴴ * pureRotation a b = 1 ∧
      pureRotation a b * (pureRotation a b)ᴴ = 1 := by
  constructor <;> ext i j <;> rcases fin2_cases i with rfl | rfl <;>
    rcases fin2_cases j with rfl | rfl <;>
    apply Complex.ext <;>
    simp [pureRotation, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im] <;> nlinarith only [hab]

private theorem pureRotation_pauliY (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    pureRotation a b * pauliY * (pureRotation a b)ᴴ = pauliY := by
  ext i j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    apply Complex.ext <;>
    simp [pureRotation, pauliY, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im] <;> nlinarith only [hab]

private def pureColumn {P : Type*} (V : CMatrix (P × Qubit) Qubit) (j : Qubit) :
    CMatrix P Qubit := fun p m => V (p, m) j

private theorem pureColumn_rotate {P : Type*} (V : CMatrix (P × Qubit) Qubit) (a b : ℝ) :
    pureColumn (V * pureRotation a b) 0 = (a : ℂ) • pureColumn V 0 + (b : ℂ) • pureColumn V 1 := by
  ext i j
  simp [pureColumn, pureRotation, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private theorem pureColumn_seed (X Y : CMatrix Qubit Qubit)
    (hXY : X * Yᴴ = Y * Xᴴ) :
    ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
      ((a : ℂ) • X + (b : ℂ) • Y).det = 0 := by
  by_cases hX : X.det = 0
  · exact ⟨1, 0, by norm_num, by simpa using hX⟩
  let S := X⁻¹ * Y
  have hInv := Matrix.nonsing_inv_mul X (isUnit_iff_ne_zero.mpr hX)
  have hS : S.IsHermitian := by
    have hx := congrArg (fun M => X⁻¹ * M * X⁻¹ᴴ) hXY
    have hInv' : Xᴴ * X⁻¹ᴴ = 1 := by
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] using
        congrArg Matrix.conjTranspose hInv
    simp only [← Matrix.mul_assoc, hInv, Matrix.one_mul] at hx
    simp only [Matrix.mul_assoc, hInv', Matrix.mul_one] at hx
    simpa only [S, Matrix.IsHermitian, Matrix.conjTranspose_mul] using hx
  let t := hS.eigenvalues 0
  have ht : (t : ℂ) ∈ spectrum ℂ S := by
    exact spectrum.algebraMap_mem ℂ (hS.eigenvalues_mem_spectrum_real 0)
  have hdet : (((t : ℂ) • (1 : CMatrix Qubit Qubit)) - S).det = 0 := by
    have h := (Matrix.mem_spectrum_iff_isRoot_charpoly.mp ht)
    simpa [Polynomial.IsRoot, Matrix.eval_charpoly, Matrix.smul_one_eq_diagonal] using h
  have hXS : X * S = Y := Matrix.mul_nonsing_inv_cancel_left X Y (isUnit_iff_ne_zero.mpr hX)
  have hFactor : (t : ℂ) • X - Y = X * ((t : ℂ) • 1 - S) := by
    simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, hXS]
  have hD : ((t : ℂ) • X - Y).det = 0 := by
    rw [hFactor, Matrix.det_mul, hdet, mul_zero]
  let n := Real.sqrt (t ^ 2 + 1)
  have hn : 0 < n := Real.sqrt_pos.2 (by positivity)
  have hn2 : n ^ 2 = t ^ 2 + 1 := Real.sq_sqrt (by positivity)
  refine ⟨t / n, -1 / n, ?_, ?_⟩
  · field_simp
    simp [hn2]
  · have he : ((t / n : ℝ) : ℂ) • X + ((-1 / n : ℝ) : ℂ) • Y =
        ((n : ℂ)⁻¹) • ((t : ℂ) • X - Y) := by
      push_cast
      simp only [smul_sub, smul_smul, div_eq_mul_inv, neg_mul, one_mul]
      rw [mul_comm (t : ℂ), neg_smul]
      abel
    rw [he, Matrix.det_smul, hD, mul_zero]

private theorem pureColumn_nonzero {P : Type*} [Fintype P]
    (V : CMatrix (P × Qubit) Qubit) {s : ℂ} (hs : s ≠ 0)
    (hV : Vᴴ * V = s • (1 : CMatrix Qubit Qubit)) (j : Qubit) :
    pureColumn V j ≠ 0 := by
  intro h
  have hv : ∀ p : P × Qubit, V p j = 0 := by
    rintro ⟨p, m⟩
    exact congrFun (congrFun h p) m
  have he := congrFun (congrFun hV j) j
  exact hs (by simpa [Matrix.mul_apply, hv] using he.symm)

private theorem pureColumn_cross_trace {P : Type*} [Fintype P]
    (V : CMatrix (P × Qubit) Qubit) {s : ℂ}
    (hV : Vᴴ * V = s • (1 : CMatrix Qubit Qubit)) :
    Matrix.trace (pureColumn V 0 * (pureColumn V 1)ᴴ) = 0 := by
  have he := congrFun (congrFun hV 1) 0
  simpa [Matrix.mul_apply, Matrix.trace, Matrix.diag, Fintype.sum_prod_type, pureColumn,
    Matrix.conjTranspose_apply, mul_comm] using he

private theorem pureColumn_pauliY {P : Type*}
    (V : CMatrix (P × Qubit) Qubit) :
    partialTraceRight (V * pauliY * Vᴴ) =
      Complex.I • (pureColumn V 1 * (pureColumn V 0)ᴴ - pureColumn V 0 * (pureColumn V 1)ᴴ) := by
  ext i j
  simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.sub_apply, pureColumn, Fin.sum_univ_two, pauliY]
  simp
  ring

private theorem pureColumn_cross_hermitian {P : Type*}
    (V : CMatrix (P × Qubit) Qubit) (h : partialTraceRight (V * pauliY * Vᴴ) = 0) :
    (pureColumn V 0 * (pureColumn V 1)ᴴ).IsHermitian := by
  rw [pureColumn_pauliY] at h
  have he := sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left Complex.I_ne_zero)
  simpa only [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using he

private theorem column_pair_product (V : CMatrix (Qubit × Qubit) Qubit)
    {s : ℂ} (hs : s ≠ 0) (hV : Vᴴ * V = s • (1 : CMatrix Qubit Qubit))
    (hAnn : partialTraceRight (V * pauliY * Vᴴ) = 0) :
    ∃ R : CMatrix Qubit Qubit, (Rᴴ * R = 1 ∧ R * Rᴴ = 1) ∧ R * pauliY * Rᴴ = pauliY ∧
      ∃ u v : Qubit → Qubit → ℂ,
        (∀ j, pureColumn (V * R) j = Matrix.vecMulVec (u j) (v j)) ∧
        ∑ m, v 0 m * star (v 1 m) = 0 := by
  have hCross : pureColumn V 0 * (pureColumn V 1)ᴴ = pureColumn V 1 * (pureColumn V 0)ᴴ := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using
      (pureColumn_cross_hermitian V hAnn).symm
  obtain ⟨a, b, hab, hD⟩ := pureColumn_seed _ _ hCross
  let R := pureRotation a b
  have hR : Rᴴ * R = 1 ∧ R * Rᴴ = 1 := pureRotation_unit a b hab
  have hRY : R * pauliY * Rᴴ = pauliY := pureRotation_pauliY a b hab
  let Z := V * R
  have hZu : Zᴴ * Z = s • (1 : CMatrix Qubit Qubit) := by
    calc
      Zᴴ * Z = Rᴴ * (Vᴴ * V) * R := by simp only [Z, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = s • (1 : CMatrix Qubit Qubit) := by
        rw [hV, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hR.1]
  have hZa : partialTraceRight (Z * pauliY * Zᴴ) = 0 := by
    have he : Z * pauliY * Zᴴ = V * (R * pauliY * Rᴴ) * Vᴴ := by
      simp only [Z, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rwa [he, hRY]
  have hD' : (pureColumn Z 0).det = 0 := by
    simpa only [Z, R, pureColumn_rotate] using hD
  obtain ⟨u₀, v₀, h₀⟩ := rank_one_of_det_zero (pureColumn Z 0) hD'
  have hn : Matrix.vecMulVec u₀ v₀ ≠ 0 := h₀ ▸ pureColumn_nonzero Z hs hZu 0
  have hC := rank_one_cross_zero u₀ v₀ (pureColumn Z 1) (vecMulVec_fst_ne_zero hn)
    (h₀ ▸ pureColumn_cross_hermitian Z hZa) (h₀ ▸ pureColumn_cross_trace Z hZu)
  obtain ⟨u₁, v₁, h₁, hv⟩ := rank_one_of_cross_zero u₀ v₀ (pureColumn Z 1)
    (vecMulVec_fst_ne_zero hn) (vecMulVec_snd_ne_zero hn) hC
  refine ⟨R, hR, hRY, ![u₀, u₁], ![v₀, v₁], ?_, hv⟩
  intro j
  rcases fin2_cases j with rfl | rfl
  · exact h₀
  · exact h₁

private def PureProductColumns (V : CMatrix (Whole Qubit) Qubit) : Prop :=
  ∃ R : CMatrix Qubit Qubit, (Rᴴ * R = 1 ∧ R * Rᴴ = 1) ∧ R * pauliY * Rᴴ = pauliY ∧
    ∃ α β γ : Qubit → Qubit → ℂ,
      (∀ a b m j, (V * R) ((a, b), m) j = α j a * β j b * γ j m) ∧
      ∑ m, γ 0 m * star (γ 1 m) = 0

private theorem pure_product_columns_of_spectator
    (V : CMatrix (Whole Qubit) Qubit)
    (hV : Vᴴ * V = 1) (hAnn : partialTraceRight (V * pauliY * Vᴴ) = 0)
    (F : CMatrix (Qubit × Qubit) Qubit) (β : Qubit → Qubit → ℂ)
    (hVeq : ∀ a b m j, V ((a, b), m) j = F (a, m) j * β j b) :
    PureProductColumns V := by
  let B : CMatrix Qubit Qubit := fun b j => β j b
  have hCross : pureColumn V 0 * (pureColumn V 1)ᴴ = pureColumn V 1 * (pureColumn V 0)ᴴ := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using
      (pureColumn_cross_hermitian V hAnn).symm
  have hVGram : Vᴴ * V = (1 : ℂ) • (1 : CMatrix Qubit Qubit) := by simpa only [one_smul] using hV
  by_cases hB : B.det = 0
  · obtain ⟨β₀, k, hβ⟩ := rank_one_of_det_zero B hB
    let X : CMatrix (Qubit × Qubit) Qubit := fun p j => F p j * k j
    have hX (a b m j : Qubit) : V ((a, b), m) j = X (a, m) j * β₀ b := by
      have he : β j b = β₀ b * k j := congrFun (congrFun hβ b) j
      rw [hVeq, he]
      simp only [X]
      ring
    have hβnz : β₀ ≠ 0 := by
      rintro rfl
      apply pureColumn_nonzero V one_ne_zero hVGram 0
      ext ⟨a, b⟩ m
      simp [pureColumn, hX]
    obtain ⟨b₀, hb₀⟩ := exists_nonzero_entry β₀ hβnz
    let s : ℂ := ∑ b, star (β₀ b) * β₀ b
    have hs : s ≠ 0 := by
      have hNorm : (0 : ℝ) < ∑ b, Complex.normSq (β₀ b) :=
        Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
          ⟨b₀, Finset.mem_univ _, Complex.normSq_pos.mpr hb₀⟩
      have hEq : s = ((∑ b, Complex.normSq (β₀ b) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl (fun b _ => by
          rw [mul_comm, ← Complex.mul_conj]
          rfl)
      rw [hEq]
      exact Complex.ofReal_ne_zero.mpr hNorm.ne'
    have hGram : Vᴴ * V = s • (Xᴴ * X) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, hX,
        Fintype.sum_prod_type, Fin.sum_univ_two, s, star_mul, smul_eq_mul]
      ring
    have hXU : Xᴴ * X = s⁻¹ • (1 : CMatrix Qubit Qubit) := by
      rw [hV] at hGram
      calc
        Xᴴ * X = s⁻¹ • (s • (Xᴴ * X)) := by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
        _ = s⁻¹ • (1 : CMatrix Qubit Qubit) := by rw [← hGram]
    have hXCross : pureColumn X 0 * (pureColumn X 1)ᴴ = pureColumn X 1 * (pureColumn X 0)ᴴ := by
      ext a a'
      have h := congrFun (congrFun hCross (a, b₀)) (a', b₀)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureColumn, hX, star_mul] at h ⊢
      have he (j k : Qubit) :
          (∑ m, X (a, m) j * β₀ b₀ * (star (β₀ b₀) * star (X (a', m) k))) =
          (β₀ b₀ * star (β₀ b₀)) * (∑ m, X (a, m) j * star (X (a', m) k)) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        ring
      rw [he, he] at h
      exact mul_left_cancel₀ (mul_ne_zero hb₀ (by simpa using hb₀)) h
    have hXAnn : partialTraceRight (X * pauliY * Xᴴ) = 0 := by
      rw [pureColumn_pauliY, hXCross, sub_self, smul_zero]
    obtain ⟨R, hR, hRY, α, γ, hShape, hγ⟩ := column_pair_product X (inv_ne_zero hs) hXU hXAnn
    refine ⟨R, hR, hRY, α, fun _ => β₀, γ, ?_, hγ⟩
    intro a b m j
    have hEntry : (V * R) ((a, b), m) j = (X * R) (a, m) j * β₀ b := by
      simp only [Matrix.mul_apply, hX, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have he : (X * R) (a, m) j = α j a * γ j m := congrFun (congrFun (hShape j) a) m
    rw [hEntry, he]
    ring
  · have hFCross : pureColumn F 0 * (pureColumn F 1)ᴴ = 0 := by
      ext a a'
      let C : CMatrix Qubit Qubit :=
        !![0, (pureColumn F 0 * (pureColumn F 1)ᴴ) a a';
           -(pureColumn F 1 * (pureColumn F 0)ᴴ) a a', 0]
      have hEq : B * C * Bᴴ = 0 := by
        ext b b'
        have h := congrFun (congrFun hCross (a, b)) (a', b')
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureColumn, hVeq, star_mul,
          Fin.sum_univ_two] at h
        simp [B, C, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, pureColumn]
        simp only [starRingEnd_apply]
        linear_combination h
      have hUnit := isUnit_iff_ne_zero.mpr hB
      have hInv := B.nonsing_inv_mul hUnit
      have hInv' : Bᴴ * B⁻¹ᴴ = 1 := by
        simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] using
          congrArg Matrix.conjTranspose hInv
      have hZero : C = 0 := calc
        C = B⁻¹ * (B * C * Bᴴ) * B⁻¹ᴴ := by
          simp only [← Matrix.mul_assoc, hInv, Matrix.one_mul]
          rw [Matrix.mul_assoc, hInv', Matrix.mul_one]
        _ = 0 := by rw [hEq, Matrix.mul_zero, Matrix.zero_mul]
      exact congrFun (congrFun hZero 0) 1
    have hF (j : Qubit) : pureColumn F j ≠ 0 := by
      intro h
      apply pureColumn_nonzero V one_ne_zero hVGram j
      ext ⟨a, b⟩ m
      have he : F (a, m) j = 0 := congrFun (congrFun h a) m
      simp [pureColumn, hVeq, he]
    have hFF : (pureColumn F 0).det = 0 := by
      by_contra hdet
      have hInv := (pureColumn F 0).nonsing_inv_mul (isUnit_iff_ne_zero.mpr hdet)
      have ht : (pureColumn F 1)ᴴ = 0 := by
        have he := congrArg (fun M => (pureColumn F 0)⁻¹ * M) hFCross
        simpa only [← Matrix.mul_assoc, hInv, Matrix.one_mul, Matrix.mul_zero] using he
      exact hF 1 (Matrix.conjTranspose_eq_zero.mp ht)
    obtain ⟨u₀, v₀, h₀⟩ := rank_one_of_det_zero (pureColumn F 0) hFF
    have hn : Matrix.vecMulVec u₀ v₀ ≠ 0 := h₀ ▸ hF 0
    rw [h₀] at hFCross
    obtain ⟨u₁, v₁, h₁, hv⟩ := rank_one_of_cross_zero u₀ v₀ (pureColumn F 1)
      (vecMulVec_fst_ne_zero hn) (vecMulVec_snd_ne_zero hn) hFCross
    refine ⟨1, by simp, by simp, ![u₀, u₁], β, ![v₀, v₁], ?_, hv⟩
    intro a b m j
    simp only [Matrix.mul_one, hVeq]
    rcases fin2_cases j with rfl | rfl
    · have he : F (a, m) 0 = u₀ a * v₀ m := congrFun (congrFun h₀ a) m
      rw [he]
      simp only [Matrix.cons_val_zero]
      ring
    · have he : F (a, m) 1 = u₁ a * v₁ m := congrFun (congrFun h₁ a) m
      rw [he]
      simp
      ring

private theorem pure_product_columns_mul_A
    (g : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (V : CMatrix (Whole Qubit) Qubit)
    (hGram : (localLiftA g * V)ᴴ * (localLiftA g * V) = 1)
    (hAnn : partialTraceRight ((localLiftA g * V) * pauliY * (localLiftA g * V)ᴴ) = 0)
    (h : PureProductColumns V) :
    PureProductColumns (localLiftA g * V) := by
  obtain ⟨R, hR, hRY, α, β, γ, hV, _⟩ := h
  let V' := localLiftA g * V
  let F : CMatrix (Qubit × Qubit) Qubit := fun p j =>
    g.mulVec (fun q => α j q.1 * γ j q.2) p
  have hV' (a b m j : Qubit) : (V' * R) ((a, b), m) j = F (a, m) j * β j b := by
    rw [show V' * R = localLiftA g * (V * R) by simp only [V', Matrix.mul_assoc]]
    rcases fin2_cases b with rfl | rfl <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, hV, F, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two] <;> ring
  have hGram' : (V' * R)ᴴ * (V' * R) = 1 := calc
    _ = Rᴴ * (V'ᴴ * V') * R := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hGram, Matrix.mul_one, hR.1]
  have hAnn' : partialTraceRight ((V' * R) * pauliY * (V' * R)ᴴ) = 0 := by
    have he : (V' * R) * pauliY * (V' * R)ᴴ = V' * (R * pauliY * Rᴴ) * V'ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rwa [he, hRY]
  obtain ⟨S, hS, hSY, a, b, m, hShape, hm⟩ :=
    pure_product_columns_of_spectator (V' * R) hGram' hAnn' F β hV'
  refine ⟨R * S, ?_, ?_, a, b, m, ?_, hm⟩
  · constructor
    · calc
        _ = Sᴴ * (Rᴴ * R) * S := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hR.1, Matrix.mul_one, hS.1]
    · calc
        _ = R * (S * Sᴴ) * Rᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hS.2, Matrix.mul_one, hR.2]
  · calc
      _ = R * (S * pauliY * Sᴴ) * Rᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = pauliY := by rw [hSY, hRY]
  · simpa only [V', Matrix.mul_assoc] using hShape

private def pureColumnsSwap (V : CMatrix (Whole Qubit) Qubit) : CMatrix (Whole Qubit) Qubit :=
  V.submatrix (swapWholeEquiv Qubit) id

private theorem pureColumnsSwap_involutive (V : CMatrix (Whole Qubit) Qubit) :
    pureColumnsSwap (pureColumnsSwap V) = V := by
  ext ⟨⟨a, b⟩, m⟩ j
  rfl

private theorem pureColumnsSwap_pure_product_columns (V : CMatrix (Whole Qubit) Qubit)
    (h : PureProductColumns V) : PureProductColumns (pureColumnsSwap V) := by
  obtain ⟨R, hR, hRY, α, β, γ, hV, hγ⟩ := h
  refine ⟨R, hR, hRY, β, α, γ, ?_, hγ⟩
  intro a b m j
  change (V * R) ((b, a), m) j = _
  rw [hV, mul_comm (α j b)]

private theorem pureColumnsSwap_gram (V : CMatrix (Whole Qubit) Qubit) :
    (pureColumnsSwap V)ᴴ * pureColumnsSwap V = Vᴴ * V := by
  unfold pureColumnsSwap
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  rfl

private theorem pureColumnsSwap_ann (V : CMatrix (Whole Qubit) Qubit)
    (h : partialTraceRight (V * pauliY * Vᴴ) = 0) :
    partialTraceRight (pureColumnsSwap V * pauliY * (pureColumnsSwap V)ᴴ) = 0 := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  exact congrFun (congrFun h (b, a)) (b', a')

private theorem pureColumnsSwap_mul_B
    (g : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (V : CMatrix (Whole Qubit) Qubit) :
    pureColumnsSwap (localLiftB g * V) = localLiftA g * pureColumnsSwap V := by
  have hSw : swapWholeMatrix (localLiftB g) = localLiftA g := rfl
  rw [← hSw]
  exact (Matrix.submatrix_mul_equiv _ _ _ (swapWholeEquiv Qubit) _).symm

private theorem pure_product_columns_mul_B
    (g : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (V : CMatrix (Whole Qubit) Qubit)
    (hGram : (localLiftB g * V)ᴴ * (localLiftB g * V) = 1)
    (hAnn : partialTraceRight ((localLiftB g * V) * pauliY * (localLiftB g * V)ᴴ) = 0)
    (h : PureProductColumns V) :
    PureProductColumns (localLiftB g * V) := by
  have hGram' := (pureColumnsSwap_gram _).trans hGram
  have hAnn' := pureColumnsSwap_ann _ hAnn
  rw [pureColumnsSwap_mul_B] at hGram' hAnn'
  have h' := pure_product_columns_mul_A g (pureColumnsSwap V) hGram' hAnn'
    (pureColumnsSwap_pure_product_columns _ h)
  rw [← pureColumnsSwap_mul_B] at h'
  simpa only [pureColumnsSwap_involutive] using pureColumnsSwap_pure_product_columns _ h'

private def pureInputEmbedding : CMatrix (Whole Qubit) Qubit := fun p j =>
  (if p.1 = (0, 0) then 1 else 0) * (if p.2 = j then 1 else 0)

private theorem pureInputEmbedding_gram : pureInputEmbeddingᴴ * pureInputEmbedding = 1 := by
  ext i j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    norm_num [pureInputEmbedding, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem pureInputEmbedding_initial :
    PureProductColumns pureInputEmbedding := by
  let e : Qubit → ℂ := fun i => if i = 0 then 1 else 0
  let f : Qubit → Qubit → ℂ := fun j m => if m = j then 1 else 0
  refine ⟨1, by simp, by simp, fun _ => e, fun _ => e, f, ?_, ?_⟩
  · intro a b m j
    rw [Matrix.mul_one]
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
      simp [e, f, pureInputEmbedding, ha, hb]
  · norm_num [f, Fin.sum_univ_two]

private theorem pureInputEmbedding_input (ρ : CMatrix Qubit Qubit) :
    pureInputEmbedding * ρ * pureInputEmbeddingᴴ = omegaDiag 1 1 1 ⊗ₖ ρ := by
  have hω : omegaDiag 1 1 1 = matUnit ((0, 0) : Path) (0, 0) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
      rcases fin2_cases a' with rfl | rfl <;> rcases fin2_cases b' with rfl | rfl <;>
      norm_num [omegaDiag, matUnit, Matrix.kroneckerMap_apply, pauliZ]
  rw [hω]
  ext ⟨p, m⟩ ⟨q, n⟩
  by_cases hp : p = (0, 0) <;> by_cases hq : q = (0, 0) <;>
    simp [pureInputEmbedding, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, matUnit, hp, hq]

private theorem pureInputEmbedding_conj (W : CMatrix (Whole Qubit) (Whole Qubit))
    (ρ : CMatrix Qubit Qubit) :
    (W * pureInputEmbedding) * ρ * (W * pureInputEmbedding)ᴴ =
      W * (omegaDiag 1 1 1 ⊗ₖ ρ) * Wᴴ := by
  rw [← pureInputEmbedding_input]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem pureProductColumns_output_sep (V : CMatrix (Whole Qubit) Qubit)
    (h : PureProductColumns V) (ρ : CMatrix Qubit Qubit) (hρ : ρ.PosSemidef) :
    IsPSDProductSum (partialTraceRight (V * ρ * Vᴴ)) := by
  obtain ⟨R, hR, _, α, β, γ, hV, hγ⟩ := h
  let S := Rᴴ * ρ * R
  let Z := V * R
  let A (j : Qubit) := Matrix.vecMulVec (α j) (star (α j))
  let B (j : Qubit) := Matrix.vecMulVec (β j) (star (β j))
  let w (j : Qubit) := S j j * ∑ m, γ j m * star (γ j m)
  have hZ : Z * S * Zᴴ = V * ρ * Vᴴ := by
    simp only [Z, S, Matrix.conjTranspose_mul, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc V R Rᴴ, hR.2, Matrix.mul_one,
      Matrix.mul_assoc (V * ρ) R Rᴴ, hR.2, Matrix.mul_one]
  have hS : S.PosSemidef := hρ.conjTranspose_mul_mul_same R
  have hw (j : Qubit) : 0 ≤ w j := by
    apply mul_nonneg (hS.diag_nonneg (i := j))
    apply Finset.sum_nonneg
    intro m _
    rw [Complex.star_def, Complex.mul_conj]
    exact Complex.nonneg_iff.mpr ⟨Complex.normSq_nonneg _, by simp⟩
  refine ⟨Qubit, inferInstance, fun j => w j • A j, B,
    fun j => (Matrix.posSemidef_vecMulVec_self_star _).smul (hw j),
    fun _ => Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  rw [← hZ]
  have hγ' : ∑ m, γ 1 m * star (γ 0 m) = 0 := by
    simpa [star_sum, star_mul] using congrArg star hγ
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply, Z,
    Matrix.sum_apply, Fin.sum_univ_two, hV, star_mul, A, B, w, Matrix.kroneckerMap_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]
  rw [Fin.sum_univ_two] at hγ hγ'
  linear_combination
    (α 0 a * β 0 b * S 0 1 * star (α 1 a') * star (β 1 b')) * hγ +
    (α 1 a * β 1 b * S 1 0 * star (α 0 a') * star (β 0 b')) * hγ'

/-- The pure product endpoint of Case 1b for every generated word.
Pauli-Y annihilation at each prefix allows its two input columns to be
rotated to product columns with orthogonal mediator factors. -/
theorem case1b_pure_pure_genByLocal_ppt
    (GA GB : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (hAu : ∀ g ∈ GA, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hBu : ∀ g ∈ GB, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hAnn : ∀ W, GenByLocal GA GB W →
      partialTraceRight (W * (omegaDiag 1 1 1 ⊗ₖ pauliY) * Wᴴ) = 0)
    (W : CMatrix (Whole Qubit) (Whole Qubit)) (hW : GenByLocal GA GB W)
    (ρ : CMatrix Qubit Qubit) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (W * (omegaDiag 1 1 1 ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  have hGram (U : CMatrix (Whole Qubit) (Whole Qubit)) (hU : GenByLocal GA GB U) :
      (U * pureInputEmbedding)ᴴ * (U * pureInputEmbedding) = 1 := by
    calc
      _ = pureInputEmbeddingᴴ * (Uᴴ * U) * pureInputEmbedding := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [(genByLocal_unitary hAu hBu hU).1, Matrix.mul_one, pureInputEmbedding_gram]
  have hStepAnn (U : CMatrix (Whole Qubit) (Whole Qubit)) (hU : GenByLocal GA GB U) :
      partialTraceRight ((U * pureInputEmbedding) * pauliY * (U * pureInputEmbedding)ᴴ) = 0 := by
    rw [pureInputEmbedding_conj]
    exact hAnn _ hU
  have hColumns : PureProductColumns (W * pureInputEmbedding) := by
    induction hW with
    | one => simpa only [Matrix.one_mul] using pureInputEmbedding_initial
    | mul_siteA hg hw ih =>
      have hMem := GenByLocal.mul_siteA hg hw
      rw [Matrix.mul_assoc]
      exact pure_product_columns_mul_A _ _ (by simpa only [Matrix.mul_assoc] using hGram _ hMem)
        (by simpa only [Matrix.mul_assoc] using hStepAnn _ hMem) ih
    | mul_siteB hg hw ih =>
      have hMem := GenByLocal.mul_siteB hg hw
      rw [Matrix.mul_assoc]
      exact pure_product_columns_mul_B _ _ (by simpa only [Matrix.mul_assoc] using hGram _ hMem)
        (by simpa only [Matrix.mul_assoc] using hStepAnn _ hMem) ih
  rw [← pureInputEmbedding_conj]
  exact isPSDProductSum_ppt (pureProductColumns_output_sep _ hColumns ρ hρ)

private theorem conjugate_alphabet (L : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hL : Lᴴ * L = 1 ∧ L * Lᴴ = 1)
    (G : Set (CMatrix (Qubit × Qubit) (Qubit × Qubit)))
    (hU : ∀ g ∈ G, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hM : ∀ g ∈ G, ∀ g' ∈ G, g * g' ∈ G)
    (hA : ∀ g ∈ G, gᴴ ∈ G) :
    let S := {x | ∃ g ∈ G, x = L * g * Lᴴ}
    (∀ g ∈ S, gᴴ * g = 1 ∧ g * gᴴ = 1) ∧
    (∀ g ∈ S, ∀ g' ∈ S, g * g' ∈ S) ∧ (∀ g ∈ S, gᴴ ∈ S) := by
  intro S
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    exact unit_mul (unit_mul hL (hU g hg)) (by simpa using ⟨hL.2, hL.1⟩)
  · rintro _ ⟨g, hg, rfl⟩ _ ⟨g', hg', rfl⟩
    refine ⟨g * g', hM g hg g' hg', ?_⟩
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Lᴴ L, hL.1, Matrix.one_mul]
  · rintro _ ⟨g, hg, rfl⟩
    exact ⟨gᴴ, hA g hg, by simp only [Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]⟩

/-- Return the canonical-state theorem to the original nondegenerate
Schmidt-rank-at-most-two state using its local normal-form frames. -/
theorem d2RankLe2Ppt_of_canonical
    (canonical : ∀ ω : CMatrix Path Path, CanonicalRankLe2 ω →
      ω.PosSemidef → IsPSDProductSum ω → D2MatterPpt ω) :
    D2RankLe2Ppt := by
  intro GA GB hGAu hGAm hGAa hGBu hGBm hGBa ω hRank hND hAnn W hW ρ hρ
  by_cases hCases : (∀ g ∈ GA, IsCaseAB g) ∧ (∀ h ∈ GB, IsCaseAB h)
  · exact caseAB_caseAB_d2_r12_ppt GA GB hGAu hGAm hGAa hCases.1 hGBu hGBm hGBa hCases.2
      ω hRank hND hAnn W hW ρ hρ
  · obtain ⟨A, B, hA, hB, hN⟩ := rankLe2_canonical_normal_form ω hRank hND
    apply ppt_of_local_frame_change A B 1 hA hB ⟨by simp, by simp⟩ (by simp) GA GB ω hAnn _ W hW ρ hρ
    intro AA BB Ω hAnn' W' hW' ρ' hρ'
    have unitKron (U : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) :
        (U ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ * (U ⊗ₖ (1 : CMatrix Qubit Qubit)) = 1 ∧
        (U ⊗ₖ (1 : CMatrix Qubit Qubit)) * (U ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ = 1 := by
      constructor <;> simp only [kronecker_conjTranspose, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, hU.1, hU.2, Matrix.one_kronecker_one]
    obtain ⟨hAu, hAm, hAa⟩ := conjugate_alphabet (A ⊗ₖ 1) (unitKron A hA) GA hGAu hGAm hGAa
    obtain ⟨hBu, hBm, hBa⟩ := conjugate_alphabet (B ⊗ₖ 1) (unitKron B hB) GB hGBu hGBm hGBa
    exact canonical Ω hN (hRank.1.mul_mul_conjTranspose_same _)
      (isPSDProductSum_conj_local A B hRank.2.2.1)
      AA BB hAu hAm hAa hBu hBm hBa hAnn' W' hW' ρ' hρ'


/-- The Type-II state in the rank-two normal form. -/
def omegaTypeII (a b ux uz vx vz : ℝ) : CMatrix Path Path :=
  (1 / 4 : ℂ) • ((1 : CMatrix Path Path) +
    (a : ℂ) • (pauliZ ⊗ₖ (1 : CMatrix Qubit Qubit)) +
    (b : ℂ) • ((1 : CMatrix Qubit Qubit) ⊗ₖ pauliZ) +
    ((a * b : ℝ) : ℂ) • (pauliZ ⊗ₖ pauliZ) +
    ((ux : ℂ) • pauliX + (uz : ℂ) • pauliZ) ⊗ₖ ((vx : ℂ) • pauliX + (vz : ℂ) • pauliZ))

private theorem swap_omegaTypeII (a b ux uz vx vz : ℝ) :
    swapPathMatrix (omegaTypeII a b ux uz vx vz) = omegaTypeII b a vx vz ux uz := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [swapPathMatrix, omegaTypeII, Matrix.submatrix_apply, Equiv.prodComm_apply,
    Matrix.smul_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, smul_eq_mul, Prod.swap_prod_mk,
    Matrix.one_apply, Prod.mk.injEq, and_comm, Complex.ofReal_mul]
  ring

private theorem d2MatterPpt_of_swap (ω : CMatrix Path Path)
    (h : D2MatterPpt (swapPathMatrix ω)) : D2MatterPpt ω := by
  intro GA GB hAu hAm hAa hBu hBm hBa hAnn W hW ρ hρ
  apply ppt_of_swap_sites GA GB ω _ W hW ρ hρ
  exact h GB GA hBu hBm hBa hAu hAm hAa (swap_genByLocal_annihilation GA GB ω hAnn)

/-- Assemble the four distinct canonical-state conclusions. Type II on
the second site uses the first-site law by swapping the two matter sites. -/
theorem d2RankLe2Ppt_of_four_cases
    (case1b : ∀ a b : ℝ, 0 < a ∧ a ≤ 1 → 0 < b ∧ b ≤ 1 →
      (omegaDiag a b (a * b)).PosSemidef → IsPSDProductSum (omegaDiag a b (a * b)) →
      D2MatterPpt (omegaDiag a b (a * b)))
    (case2a : ∀ c : ℝ, 0 < c ∧ c ≤ 1 →
      (omegaDiag 0 0 c).PosSemidef → IsPSDProductSum (omegaDiag 0 0 c) → D2MatterPpt (omegaDiag 0 0 c))
    (case2b : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → (0 < a ∨ 0 < b) → c ≠ a * b →
      (omegaDiag a b c).PosSemidef → IsPSDProductSum (omegaDiag a b c) → D2MatterPpt (omegaDiag a b c))
    (case2cA : ∀ a b ux uz vx vz : ℝ, 0 < a → 0 < ux → (vx ≠ 0 ∨ vz ≠ 0) →
      (omegaTypeII a b ux uz vx vz).PosSemidef → IsPSDProductSum (omegaTypeII a b ux uz vx vz) →
      D2MatterPpt (omegaTypeII a b ux uz vx vz)) :
    D2RankLe2Ppt := by
  apply d2RankLe2Ppt_of_canonical
  intro ω hCan hPSD hSep
  rcases hCan with ⟨a, b, ha, hb, hω⟩ | ⟨c, hc, hω⟩ |
    ⟨a, b, c, ha, hb, hab, hcorr, hω⟩ | ⟨a, b, ux, uz, vx, vz, ha, hux, hv, hω⟩ |
    ⟨a, b, ux, uz, vx, vz, hb, hvx, hu, hω⟩
  · rw [← omegaDiag_product] at hω
    subst ω
    exact case1b a b ha hb hPSD hSep
  · have hEq : ω = omegaDiag 0 0 c := by
      rw [hω]
      simp only [omegaDiag, Matrix.one_kronecker_one, Complex.ofReal_zero, zero_smul, add_zero, one_div]
    rw [hEq] at hPSD hSep ⊢
    exact case2a c hc hPSD hSep
  · have hEq : ω = omegaDiag a b c := by
      rw [hω]
      simp only [omegaDiag, Matrix.one_kronecker_one, one_div]
    rw [hEq] at hPSD hSep ⊢
    exact case2b a b c ha hb hab hcorr hPSD hSep
  · have hEq : ω = omegaTypeII a b ux uz vx vz := hω
    rw [hEq] at hPSD hSep ⊢
    exact case2cA a b ux uz vx vz ha hux hv hPSD hSep
  · have hEq : ω = omegaTypeII a b ux uz vx vz := hω
    rw [hEq] at hPSD hSep ⊢
    apply d2MatterPpt_of_swap
    rw [swap_omegaTypeII]
    refine case2cA b a vx vz ux uz hb hvx hu ?_ ?_
    · rw [← swap_omegaTypeII]
      exact hPSD.submatrix (Equiv.prodComm Qubit Qubit)
    · rw [← swap_omegaTypeII]
      exact isPSDProductSum_swap hSep

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Close
