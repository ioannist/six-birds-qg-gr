import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Finish

/-! Signed diagonal shadows and singleton collision obstructions for strict G16. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Complete

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full
open HeadlineShadowGQuantumB2R3G16AndLe2 HeadlineShadowGQuantumB2R3G16Close
open HeadlineShadowGQuantumB2R3G16CloseAll

open private r3_gate_obs_in_L_complex from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Full
open private weightedBusEffect weightedBusEffect_mul_left weightedBusEffect_mul_right
  trace_weighted_word_observable diag_pauliZ_tensor_one liftA_mem_swap_iff from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private trace_annihilator_equatorial whole_projector_diagonal from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16CloseAll
open private g16_image_rows_half_gram from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Uncond
open private whole_siteA_transport component_projection_eq from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Master
open private g16_pauli_offdiag_blocks kronecker_support_diagonal component_inside_closed_set
  signed_probe_zero_of_opposite_fixed_columns SignedProbePacket
  SignedProbePacket.wire SignedProbePacket.inputs SignedProbePacket.outputs
  SignedProbePacket.selects SignedProbePacket.hits_wire probe_packet_of_split_or_local
  probe_packets_disjoint probe_packet_contraction from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Close

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "M" => Qubit × B
local notation "QMat" => CMatrix Qubit Qubit
local notation "Gate" => CMatrix (Qubit × M) (Qubit × M)
local notation "WMat" => CMatrix (Whole M) (Whole M)
local notation "PMat" => CMatrix Path Path
local notation:max "Qproj " S:arg => ((1 : QMat) ⊗ₖ mediatorSupportProj S)
local notation:max "Wproj " S:arg => ((1 : PMat) ⊗ₖ mediatorSupportProj S)

private def wireSign (a : Qubit) : ℂ := if a = 0 then 1 else -1

private theorem wireSign_injective : Function.Injective wireSign := by
  intro a b
  fin_cases a <;> fin_cases b <;> norm_num [wireSign]

omit [Fintype B] [Nonempty B] in
private theorem offdiag_of_phase_line (H Y : CMatrix M M)
    (hY : InStrictB2L H Y) (x y : M) (hxy : x ≠ y)
    (he : H x y ≠ 0) (hz : Y x y = 0) :
    ∀ i j, i ≠ j → Y i j = 0 := by
  obtain ⟨d, t, rfl⟩ := hY
  have ht : t = 0 := by
    simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hxy, zero_add,
      Matrix.smul_apply, smul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_right he
  intro i j hij
  simp [ht, Matrix.diagonal_apply_ne _ hij]

section DiagonalShadow

variable (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
variable (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X : CMatrix (Qubit × B) (Qubit × B), InQuantumShadowKernel (B := B) ctx.ω.matrix ctx.T X ↔
  (∀ i, X i i = 0) ∧ Matrix.trace (H * X : CMatrix (Qubit × B) (Qubit × B)) = 0)

include hH hDiag hNe hKern in
/-- If the split Bob columns have a proper input coloring, conjugating any
admitted Alice letter by Bob gives zero matter and population readouts on
every off-diagonal mediator unit. The column condition is exactly the fixed
outgoing Bob bit of a fully split column. -/
theorem r3_bob_sandwich_diagonal_shadow
    (a b : Gate) (ha : localLiftA a ∈ ctx.G) (hb : localLiftB b ∈ ctx.G)
    (color : M → Qubit)
    (hColumn : ∀ r k s i, r ≠ color i → b (r, k) (s, i) = 0)
    (hProper : ∀ i j, H i j ≠ 0 → color i ≠ color j) :
    let W := (localLiftB b)ᴴ * localLiftA a * localLiftB b
    ∀ i j, i ≠ j →
      partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * Wᴴ) = 0 ∧
      ∀ k, (compressedEffect ctx.ω.matrix W k * Matrix.single i j 1).trace = 0 := by
  let A := localLiftA a
  let U := localLiftB b
  let W := Uᴴ * A * U
  let C : WMat := Matrix.diagonal (fun p : Whole M => wireSign (color p.2))
  let Z : WMat := Matrix.diagonal (fun p : Whole M => wireSign p.1.2)
  have hUZ : Z * U = U * C := by
    ext ⟨⟨r, s⟩, k⟩ ⟨⟨p, q⟩, i⟩
    simp only [Z, C, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hs : s = color i
    · rw [hs, mul_comm]
    · simp [U, HeadlineShadowGQFTExclusion.localLiftB_apply, hColumn s k q i hs]
  have hUadj : C * Uᴴ = Uᴴ * Z := by
    ext ⟨⟨p, q⟩, i⟩ ⟨⟨r, s⟩, k⟩
    simp only [Z, C, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hs : s = color i
    · rw [hs, mul_comm]
    · simp [U, Matrix.conjTranspose_apply, HeadlineShadowGQFTExclusion.localLiftB_apply,
        hColumn s k q i hs]
  have hAZ : Z * A = A * Z := by
    ext ⟨⟨r, s⟩, k⟩ ⟨⟨p, q⟩, i⟩
    simp only [Z, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hs : s = q
    · rw [hs, mul_comm]
    · simp [A, HeadlineShadowGQFTExclusion.localLiftA_apply, hs]
  have hWC : C * W = W * C := by
    simp only [W, ← Matrix.mul_assoc, hUadj]
    rw [Matrix.mul_assoc Uᴴ Z A, hAZ, ← Matrix.mul_assoc Uᴴ A Z,
      Matrix.mul_assoc (Uᴴ * A) Z U, hUZ, ← Matrix.mul_assoc]
  have hCself : Cᴴ = C := by
    ext p q
    by_cases h : p = q
    · subst q
      by_cases hc : color p.2 = 0 <;> simp [C, wireSign, Matrix.conjTranspose_apply, hc]
    · simp [C, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ h,
        Matrix.diagonal_apply_ne _ (Ne.symm h)]
  have hAdjC : C * Wᴴ = Wᴴ * C := by
    simpa only [Matrix.conjTranspose_mul, hCself] using congrArg Matrix.conjTranspose hWC.symm
  obtain ⟨x, y, hxy⟩ : ∃ x y, H x y ≠ 0 := by
    by_contra! hn
    exact hNe (Matrix.ext hn)
  have hxy' : x ≠ y := fun e => hProper x y hxy (congrArg color e)
  have hCoeff (Y : WMat) (hY : C * Y = Y * C) :
      weightedBusEffect ctx.ω.matrix (Wᴴ * Y * W) x y = 0 := by
    have hComm : C * (Wᴴ * Y * W) = (Wᴴ * Y * W) * C := by
      simp only [← Matrix.mul_assoc, hAdjC]
      rw [Matrix.mul_assoc Wᴴ C Y, hY, ← Matrix.mul_assoc Wᴴ Y C,
        Matrix.mul_assoc (Wᴴ * Y) C W, hWC, ← Matrix.mul_assoc]
    have hZero (p q : Path) : (Wᴴ * Y * W) (q, x) (p, y) = 0 := by
      have he := congrFun (congrFun hComm (q, x)) (p, y)
      simp only [C, Matrix.diagonal_mul, Matrix.mul_diagonal] at he
      have hs : wireSign (color x) ≠ wireSign (color y) :=
        fun h => hProper x y hxy (wireSign_injective h)
      have hz : (wireSign (color x) - wireSign (color y)) *
          (Wᴴ * Y * W) (q, x) (p, y) = 0 := by linear_combination he
      exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hs)
    simp [weightedBusEffect, hZero]
  have hW : W ∈ ctx.G := ctx.hG_mul _ (ctx.hG_mul _ (ctx.hG_adj _ hb) _ ha) _ hb
  dsimp only
  intro i j hij
  constructor
  · ext r s
    let O : PMat := Matrix.single s r 1
    let V := weightedBusEffect ctx.ω.matrix (Wᴴ * (O ⊗ₖ (1 : CMatrix M M)) * W)
    have hComm : C * (O ⊗ₖ (1 : CMatrix M M)) = (O ⊗ₖ (1 : CMatrix M M)) * C := by
      ext ⟨p, k⟩ ⟨q, l⟩
      by_cases h : k = l
      · subst l
        simp only [C, Matrix.diagonal_mul, Matrix.mul_diagonal]
        exact mul_comm _ _
      · simp [C, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.kroneckerMap_apply,
          Matrix.one_apply_ne h]
    have hOff := offdiag_of_phase_line H V
      (r3_gate_obs_in_L_complex ctx H hDiag hNe hKern W hW O) x y hxy' hxy
      (hCoeff _ hComm) j i hij.symm
    have he := trace_weighted_word_observable ctx.ω.matrix W O (Matrix.single i j 1)
    change (V * Matrix.single i j 1).trace = _ at he
    change partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * Wᴴ) r s = 0
    simpa only [O, Matrix.trace_mul_single, hOff, smul_zero, Matrix.trace_single_mul, one_smul]
      using he.symm
  · intro k
    let E : WMat := (1 : PMat) ⊗ₖ Matrix.single k k 1
    have hComm : C * E = E * C := by
      ext ⟨p, l⟩ ⟨q, m⟩
      by_cases h : l = m
      · subst m
        simp only [C, Matrix.diagonal_mul, Matrix.mul_diagonal]
        exact mul_comm _ _
      · have hn : ¬ (k = l ∧ k = m) := fun he => h (he.1.symm.trans he.2)
        simp [C, E, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.kroneckerMap_apply,
          hn]
    obtain ⟨d, t, ht⟩ := compressedEffect_in_L_real ctx H hH hDiag hNe hKern W hW k
    have hOff := offdiag_of_phase_line H (compressedEffect ctx.ω.matrix W k)
      ⟨_, (t : ℂ), ht⟩ x y hxy' hxy (hCoeff E hComm) j i hij.symm
    simpa [Matrix.trace_mul_single, hOff]

end DiagonalShadow

/-- Contraction of a Bob block before applying the two Alice row matrices. -/
def bobContraction (ω : PMat) (L : QMat) : QMat :=
  (sliceA_r3 ω L)ᵀ

/-- Recover the contracted Bob block by applying the two half-Gram inverses. -/
theorem half_gram_extract {m n : Type*} [Fintype m] [Fintype n]
    (R : CMatrix Qubit m) (Q : CMatrix Qubit n) (D : QMat)
    (hR : R * Rᴴ = (1 / 2 : ℂ) • (1 : QMat))
    (hQ : Q * Qᴴ = (1 / 2 : ℂ) • (1 : QMat)) :
    (4 : ℂ) • (R * (Rᴴ * D * Q) * Qᴴ) = D := by
  calc
    _ = (4 : ℂ) • ((R * Rᴴ) * D * (Q * Qᴴ)) := by simp only [Matrix.mul_assoc]
    _ = D := by
      rw [hR, hQ]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
      norm_num

private theorem swap_trace_contraction (ω : PMat) (L E : QMat) :
    (swapPathMatrix ω * (L ⊗ₖ E)).trace = ((bobContraction ω L)ᵀ * E).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, swapPathMatrix, Matrix.submatrix_apply, Equiv.prodComm_apply,
    Prod.swap_prod_mk, bobContraction, Matrix.transpose_transpose, sliceA_r3, Fin.sum_univ_two]
  ring

/-- The exact Equatorial-B slice detects every nonzero off-diagonal Bob block. -/
theorem equatorial_bob_contraction_offdiag
    (ω : PMat) (hSliceB : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 (swapPathMatrix ω) ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (L : QMat) (hDiag : ∀ b, L b b = 0) (h : bobContraction ω L = 0) :
    L = 0 := by
  have hL := trace_annihilator_equatorial (swapPathMatrix ω) hSliceB L (fun E => by
    rw [swap_trace_contraction, h, Matrix.transpose_zero, Matrix.zero_mul, Matrix.trace_zero])
  simpa [hDiag] using hL

/-- Jacobian of the off-diagonal Alice coefficients with respect to the two
off-diagonal Bob matrix entries. -/
def bobOffdiagJacobian (ω : PMat) : QMat :=
  fun a u => ω (1 - a, 1 - u) (a, u)

/-- Both exact equatorial slices and the G16 Alice marginal make the
off-diagonal contraction Jacobian nonsingular. -/
theorem equatorial_bob_offdiag_jacobian_ne_zero
    (ω : PMat)
    (hSliceA : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ω ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hSliceB : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 (swapPathMatrix ω) ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hMarg : reducedA_r3 ω = (1 / 2 : ℂ) • (1 : QMat)) :
    (bobOffdiagJacobian ω).det ≠ 0 := by
  have hEq (a d : Qubit) : ω (a, 0) (d, 0) = ω (a, 1) (d, 1) := by
    let E : QMat := Matrix.single d a 1
    have h := (hSliceB (sliceA_r3 (swapPathMatrix ω) E)).mp ⟨E, rfl⟩
    apply sub_eq_zero.mp
    fin_cases a <;> fin_cases d <;>
      simpa [E, sliceA_r3, swapPathMatrix, Matrix.single_apply, Fin.sum_univ_two,
        ← sub_eq_add_neg] using h
  have hZero (a d : Qubit) (h : a ≠ d) (b : Qubit) : ω (a, b) (d, b) = 0 := by
    have he := congrFun (congrFun hMarg a) d
    simp only [reducedA_r3, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply_ne h,
      smul_zero, ← hEq] at he
    have hz : ω (a, 0) (d, 0) = 0 := by linear_combination he / 2
    fin_cases b
    · exact hz
    · exact (hEq a d).symm.trans hz
  have hSurj : Function.Surjective (bobOffdiagJacobian ω).mulVec := by
    intro v
    let S : QMat := fun i j => if i = j then 0 else v j
    have hS : S ∈ sliceSubspaceA_r3 ω := (hSliceA S).mpr (by simp [S])
    obtain ⟨L, hL⟩ := hS
    change sliceA_r3 ω L = S at hL
    refine ⟨fun u => L u (1-u), ?_⟩
    funext a
    have he := congrFun (congrFun hL (1-a)) a
    fin_cases a <;>
      simp [bobOffdiagJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        sliceA_r3, S, hZero, mul_comm, add_comm] at he ⊢ <;> exact he
  exact isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_surjective_iff_isUnit.mp hSurj))

/-- In the Pauli chart the determinant is the signed, normalized planar
correlation determinant. The four Pauli coordinates are complex scalars,
so the polynomial identity also applies before imposing Hermiticity. -/
theorem bob_offdiag_jacobian_pauli (bx by_ txx txy tyx tyy : ℂ) :
    let ω : PMat := (1 / 4 : ℂ) •
      (1 + bx • ((1 : QMat) ⊗ₖ pauliX) + by_ • ((1 : QMat) ⊗ₖ pauliY) +
        txx • (pauliX ⊗ₖ pauliX) + txy • (pauliX ⊗ₖ pauliY) +
        tyx • (pauliY ⊗ₖ pauliX) + tyy • (pauliY ⊗ₖ pauliY))
    (bobOffdiagJacobian ω).det = -(txx * tyy - txy * tyx) / 4 := by
  dsimp only
  rw [Matrix.det_fin_two]
  simp [bobOffdiagJacobian, pauliX, pauliY, Matrix.kroneckerMap_apply,
    Matrix.smul_apply]
  ring_nf
  simp [Complex.I_sq]
  ring

private def bobObservable (O : QMat) : WMat :=
  ((1 : QMat) ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)

omit [Nonempty B] in
private theorem bobObservable_mul_liftA_apply (O : QMat) (V : Gate)
    (a b u v : Qubit) (i j : M) :
    (bobObservable O * localLiftA V : WMat) ((a,u),i) ((b,v),j) = O u v * V (a,i) (b,j) := by
  simp [bobObservable, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, HeadlineShadowGQFTExclusion.localLiftA_apply, mul_ite, ite_mul]

omit [Nonempty B] in
private theorem liftA_pullback_bobObservable (g V : Gate) (O : QMat) :
    (localLiftA g)ᴴ * (bobObservable O * localLiftA V) * localLiftA g =
      bobObservable O * localLiftA (gᴴ * V * g) := by
  have hComm : (localLiftA g)ᴴ * bobObservable O = bobObservable O * (localLiftA g)ᴴ := by
    rw [HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact localLiftA_comm_siteB gᴴ O
  simp only [← Matrix.mul_assoc, hComm, ← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
    ← HeadlineShadowGQFTExclusion.localLiftA_mul]

omit [Nonempty B] in
private theorem bobObservable_mul_liftA_kronecker (P O : QMat) (K : CMatrix M M) :
    bobObservable O * localLiftA (P ⊗ₖ K) = (P ⊗ₖ O) ⊗ₖ K := by
  simp only [bobObservable, localLiftA_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]

private def aliceRows (g : Gate) (a : Qubit) (x : M) : CMatrix Qubit M :=
  fun b i => g (a, x) (b, i)

omit [Nonempty B] in
private theorem weighted_singleton_pullback (ω : PMat) (g : Gate) (x y : M) (L : QMat) :
    weightedBusEffect ω ((localLiftA g)ᴴ *
      (((1 : QMat) ⊗ₖ L) ⊗ₖ Matrix.single x y (1 : ℂ)) * localLiftA g) =
      (aliceRows g 0 x)ᴴ * bobContraction ω L * aliceRows g 0 y +
        (aliceRows g 1 x)ᴴ * bobContraction ω L * aliceRows g 1 y := by
  rw [← bobObservable_mul_liftA_kronecker, liftA_pullback_bobObservable]
  have hOne : (1 : QMat) ⊗ₖ Matrix.single x y (1 : ℂ) =
      Matrix.single (0,x) (0,y) 1 + Matrix.single (1,x) (1,y) 1 := by
    ext ⟨a,i⟩ ⟨b,j⟩
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.single_apply, Matrix.kroneckerMap_apply]
  have hEntry (a d : Qubit) (i j : M) :
      (gᴴ * ((1 : QMat) ⊗ₖ Matrix.single x y 1) * g : Gate) (a,i) (d,j) =
        star (g (0,x) (a,i)) * g (0,y) (d,j) + star (g (1,x) (a,i)) * g (1,y) (d,j) := by
    rw [hOne, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.single_apply, mul_ite, ite_mul, ite_and]
  ext i j
  simp only [weightedBusEffect, Fintype.sum_prod_type, bobObservable_mul_liftA_apply, hEntry]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, bobContraction,
    Matrix.transpose_apply, sliceA_r3, aliceRows, Fin.sum_univ_two]
  ring

/-- A full split is described by the same packets on input and output, with
two labels per packet. The output Bob bit is the input label's color and the
output label's color is the input Bob bit. -/
structure SplitPacketChart (b : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (Packet : Type) where
  input : Packet × Qubit ≃ Qubit × B
  output : Packet × Qubit ≃ Qubit × B
  weight : Packet → Qubit → Qubit → ℂ
  weight_ne : ∀ p a r, weight p a r ≠ 0
  column : ∀ p a r v j, b (v,j) (r,input (p,a)) =
    if v = a ∧ j = output (p,r) then weight p a r else 0

private theorem monomial_pull_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U Y : CMatrix ι ι) (dest : ι → ι) (weight : ι → ℂ)
    (hU : ∀ x y, U x y = if x = dest y then weight y else 0) (i j : ι) :
    (Uᴴ * Y * U : CMatrix ι ι) i j =
      star (weight i) * (Y (dest i) (dest j) * weight j) := by
  have hRight (x : ι) : (Y * U : CMatrix ι ι) x j = Y x (dest j) * weight j := by
    simp [Matrix.mul_apply, hU, mul_ite]
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp [Matrix.conjTranspose_apply, hU, apply_ite star, ite_mul, hRight]

omit [Nonempty B] in
/-- The literal full split predicate yields a packet chart. The chart
records both label bijections of the same Bob gate. -/
theorem split_packet_chart_of_full_split (b : Gate) (hUnit : bᴴ * b = 1)
    (hSplit : IsR3SplitOrLocal b Set.univ) :
    ∃ Packet : Type, Nonempty (SplitPacketChart b Packet) := by
  have hEach (i : M) := hSplit.2 i (Set.mem_univ i)
  choose mate color m₀ m₁ f₀ f₁ p₀ p₁ h using hEach
  let route (r : Qubit) (i : M) := if r = 0 then m₀ i else m₁ i
  let phase (r : Qubit) (i : M) := if r = 0 then f₀ i else f₁ i
  have hCols (r v : Qubit) (i j : M) :
      b (v,j) (r,i) = if v = color i ∧ j = route r i then phase r i else 0 := by
    obtain ⟨_, _, _, _, _, _, _, _, h₀, h₁, _, _⟩ := h i
    fin_cases r
    · simpa [route, phase] using h₀ v j
    · simpa [route, phase] using h₁ v j
  have hPhase (r : Qubit) (i : M) : phase r i ≠ 0 := by
    obtain ⟨_, _, _, h₀, h₁, _, _⟩ := h i
    intro hz
    fin_cases r
    · have h0 : f₀ i = 0 := by simpa [phase] using hz
      simp [h0] at h₀
    · have h1 : f₁ i = 0 := by simpa [phase] using hz
      simp [h1] at h₁
  have hMate (i : M) (r : Qubit) :
      color (mate i) = 1 - color i ∧ route r (mate i) = route r i := by
    have hNZ : b (1 - color i, route r i) (r,mate i) ≠ 0 := by
      obtain ⟨_, _, _, _, _, hp₀, hp₁, _, _, _, h₀, h₁⟩ := h i
      fin_cases r
      · have hp : p₀ i ≠ 0 := by intro hp; simp [hp] at hp₀
        simpa [route, h₀] using hp
      · have hp : p₁ i ≠ 0 := by intro hp; simp [hp] at hp₁
        simpa [route, h₁] using hp
    have hs : 1 - color i = color (mate i) ∧ route r i = route r (mate i) := by
      by_contra hn
      exact hNZ (by rw [hCols, if_neg hn])
    exact ⟨hs.1.symm, hs.2.symm⟩
  let μ (t : Qubit × M) := (color t.2, route t.1 t.2)
  have hMon (x y : Qubit × M) : b x y = if x = μ y then phase y.1 y.2 else 0 := by
    rcases x with ⟨v,j⟩
    rcases y with ⟨r,i⟩
    simpa only [μ, Prod.mk.injEq] using hCols r v i j
  have hInj : Function.Injective μ := by
    intro i j hh
    by_contra hn
    have he := congrFun (congrFun hUnit i) j
    rw [Matrix.mul_apply, Matrix.one_apply_ne hn] at he
    simp [Matrix.conjTranspose_apply, hMon, hh, apply_ite star, ite_mul] at he
    exact he.elim (hPhase i.1 i.2) (hPhase j.1 j.2)
  let Packet := {i : M // color i = 0}
  let source (t : Packet × Qubit) := if t.2 = 0 then t.1.1 else mate t.1.1
  let target (t : Packet × Qubit) := route t.2 t.1.1
  have hInput (p : Packet) (a : Qubit) : color (source (p,a)) = a := by
    fin_cases a
    · simpa [source] using p.2
    · simp [source, (hMate p.1 0).1, p.2]
  have hRoute (p : Packet) (a r : Qubit) : route r (source (p,a)) = route r p.1 := by
    fin_cases a <;> simp [source, (hMate p.1 r).2]
  have hSrcInj : Function.Injective source := by
    rintro ⟨p,a⟩ ⟨q,d⟩ he
    have ha : a = d := by rw [← hInput p a, ← hInput q d, he]
    subst d
    have hDest : route 0 p.1 = route 0 q.1 := by rw [← hRoute p a, ← hRoute q a, he]
    have hz : μ (0,p.1) = μ (0,q.1) := Prod.ext (p.2.trans q.2.symm) hDest
    exact Prod.ext (Subtype.ext (congrArg Prod.snd (hInj hz))) rfl
  have hSrcSurj : Function.Surjective source := by
    intro i
    by_cases h0 : color i = 0
    · exact ⟨(⟨i,h0⟩,0), by simp [source]⟩
    · have h1 : color i = 1 := by
        rcases Fin.eq_zero_or_eq_succ (color i) with he | ⟨n, hn⟩
        · exact (h0 he).elim
        · rw [Fin.eq_zero n] at hn
          exact hn
      have hm : color (mate i) = 0 := by rw [(hMate i 0).1, h1]; decide
      let p : Packet := ⟨mate i, hm⟩
      have hDest : μ (0,source (p,1)) = μ (0,i) :=
        Prod.ext ((hInput p 1).trans h1.symm)
          ((hRoute p 1 0).trans (hMate i 0).2)
      exact ⟨(p,1), congrArg Prod.snd (hInj hDest)⟩
  have hDstInj : Function.Injective target := by
    rintro ⟨p,r⟩ ⟨q,s⟩ he
    have hd : μ (r,p.1) = μ (s,q.1) := Prod.ext (p.2.trans q.2.symm) he
    have hh := hInj hd
    exact Prod.ext (Subtype.ext (congrArg Prod.snd hh)) (congrArg Prod.fst hh)
  have hDstSurj : Function.Surjective target := by
    intro j
    obtain ⟨⟨r,i⟩,hij⟩ := (Finite.injective_iff_surjective.mp hInj) (0,j)
    exact ⟨(⟨i,congrArg Prod.fst hij⟩,r), congrArg Prod.snd hij⟩
  let input := Equiv.ofBijective source ⟨hSrcInj,hSrcSurj⟩
  let output := Equiv.ofBijective target ⟨hDstInj,hDstSurj⟩
  refine ⟨Packet, ⟨⟨input,output,(fun p a r => phase r (source (p,a))),
    (fun p a r => hPhase r (source (p,a))), ?_⟩⟩⟩
  intro p a r v j
  change b (v,j) (r,source (p,a)) =
    if v = a ∧ j = route r p.1 then phase r (source (p,a)) else 0
  rw [hCols, hInput p a, hRoute p a r]

section G16

variable (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
variable (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X : CMatrix (Qubit × B) (Qubit × B), InQuantumShadowKernel (B := B) ctx.ω.matrix ctx.T X ↔
  (∀ i, X i i = 0) ∧ Matrix.trace (H * X : CMatrix (Qubit × B) (Qubit × B)) = 0)
variable (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
variable (hLarge : ∀ c : GraphComp H hH, 3 ≤ (compSet H hH c).card)
variable (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
variable (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)

include hDiag hNe hKern hSlice hr hLarge hg hG in
private theorem g16_alice_rows_orthogonal (x y : M) :
    aliceRows g 0 x * (aliceRows g 1 y)ᴴ = 0 := by
  let Z : Gate := pauliZ ⊗ₖ (1 : CMatrix M M)
  let C := gᴴ * Z * g
  let J : CMatrix M M := fun i j => C (0,i) (0,j)
  have hZ : Zᴴ = Z := by
    ext ⟨a,i⟩ ⟨b,j⟩
    fin_cases a <;> fin_cases b <;>
      by_cases hij : i = j <;> simp [Z, pauliZ, Matrix.conjTranspose_apply,
        Matrix.kroneckerMap_apply, hij, Ne.symm]
  have hC : Cᴴ = C := by
    simp only [C, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hZ, Matrix.mul_assoc]
  have hJ : Jᴴ = J := by
    ext i j
    exact congrFun (congrFun hC (0,i)) (0,j)
  have hFac : C = (1 : QMat) ⊗ₖ J := by
    ext ⟨a,i⟩ ⟨b,j⟩
    let d := compOf H hH j
    obtain ⟨_, _, t, _, e, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hRight, _⟩ :=
      r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice d (hLarge d) g hg hG
    let K : CMatrix M M := fun k l => if compOf H hH k = d ∧ compOf H hH l = d
      then ((t / 2 : ℝ) : ℂ) * H k l else 0
    rw [component_projection_eq H hH d] at hRight
    change C * Qproj (compSet H hH d) = (e : ℂ) • ((1 : QMat) ⊗ₖ K) at hRight
    have hEntry (u v : Qubit) :
        C (u,i) (v,j) = (1 : QMat) u v * ((e : ℂ) * K i j) := by
      have he := congrFun (congrFun hRight (u,i)) (v,j)
      rw [kronecker_support_diagonal, Matrix.mul_diagonal] at he
      have hj : j ∈ compSet H hH d := by simp [compSet, d]
      simp only [if_pos hj, mul_one, Matrix.smul_apply, smul_eq_mul,
        Matrix.kroneckerMap_apply] at he
      rw [he]
      ring
    rw [Matrix.kroneckerMap_apply, show J i j = C (0,i) (0,j) from rfl, hEntry a b, hEntry 0 0]
    simp
  have hInter : g * ((1 : QMat) ⊗ₖ J) = Z * g := by
    rw [← hFac]
    simp only [C, ← Matrix.mul_assoc, localLiftA_unitary_right g (ctx.hG_unit _ hg).2, Matrix.one_mul]
  have row (a : Qubit) (k : M) : aliceRows g a k * J = pauliZ a a • aliceRows g a k := by
    ext b i
    have he := congrFun (congrFun hInter (a,k)) (b,i)
    change (g * ((1 : QMat) ⊗ₖ J) : Gate) (a,k) (b,i) = (Z * g : Gate) (a,k) (b,i) at he
    rw [show Z = Matrix.diagonal (fun p : Qubit × M => pauliZ p.1 p.1) from
      diag_pauliZ_tensor_one, Matrix.diagonal_mul, Matrix.mul_apply, Fintype.sum_prod_type] at he
    fin_cases b <;>
      simpa [aliceRows, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
        Matrix.kroneckerMap_apply] using he
  have hRow0 : aliceRows g 0 x * J = aliceRows g 0 x := by simpa [pauliZ] using row 0 x
  have hRow1 : aliceRows g 1 y * J = -(aliceRows g 1 y) := by simpa [pauliZ] using row 1 y
  have he :
      aliceRows g 0 x * (aliceRows g 1 y)ᴴ = -(aliceRows g 0 x * (aliceRows g 1 y)ᴴ) := by
    calc
      _ = (aliceRows g 0 x * J) * (aliceRows g 1 y)ᴴ := by rw [hRow0]
      _ = aliceRows g 0 x * (aliceRows g 1 y * J)ᴴ := by
        rw [Matrix.conjTranspose_mul, hJ, Matrix.mul_assoc]
      _ = _ := by rw [hRow1, Matrix.conjTranspose_neg, Matrix.mul_neg]
  ext b d
  have he' := congrFun (congrFun he b) d
  simp only [Matrix.neg_apply, Matrix.zero_apply] at he' ⊢
  linear_combination he' / 2

omit [Nonempty B] in
private theorem comp_projector_injective :
    Function.Injective (fun c : GraphComp H hH => Qproj (compSet H hH c)) := by
  intro c d h
  obtain ⟨i, hi⟩ := compSet_nonempty H hH c
  have he := congrFun (congrFun h (0,i)) (0,i)
  change (Qproj (compSet H hH c) : Gate) (0,i) (0,i) =
    (Qproj (compSet H hH d) : Gate) (0,i) (0,i) at he
  rw [kronecker_support_diagonal, kronecker_support_diagonal,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, if_pos hi] at he
  have hd : i ∈ compSet H hH d := by
    by_contra hn
    simp [hn] at he
  exact ((Finset.mem_filter.mp hi).2).symm.trans (Finset.mem_filter.mp hd).2

include hDiag hNe hKern hSlice hr hLarge hg hG in
/-- A singleton middle block with an off-diagonal Bob coefficient cannot
occur between distinct components in an admitted Alice sandwich. -/
theorem r3_g16_no_isolated_sandwich_block
    (hSliceB : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 (swapPathMatrix ctx.ω.matrix) ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (b : Gate) (hb : localLiftB b ∈ ctx.G) (c d : GraphComp H hH) (hcd : c ≠ d)
    (x y : M) (hx : x ∈ compSet H hH c) (hy : y ∈ compSet H hH d)
    (P O L : QMat) (hLdiag : ∀ i, L i i = 0) (hL : L ≠ 0)
    (hBlock : Wproj (compSet H hH c) *
        ((localLiftB b)ᴴ *
          (localLiftA g * ((P ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)) * (localLiftA g)ᴴ) *
            localLiftB b) * Wproj (compSet H hH d) =
        ((1 : QMat) ⊗ₖ L) ⊗ₖ Matrix.single x y 1) : False := by
  let G := localLiftA g
  let U := localLiftB b
  let W := Gᴴ * U * G
  let E : WMat := (P ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)
  let Y := Uᴴ * (G * E * Gᴴ) * U
  let QP (k : GraphComp H hH) := Qproj (compSet H hH k)
  let WP (k : GraphComp H hH) := Wproj (compSet H hH k)
  have hga : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  have hW : W ∈ ctx.G := ctx.hG_mul _ (ctx.hG_mul _ (ctx.hG_adj _ hg) _ hb) _ hg
  have hUnit : G * Gᴴ = 1 := (ctx.hG_unit _ hg).2
  have hUnitLocal := localLiftA_unitary_right g hUnit
  obtain ⟨c', hc'⟩ := r3_ge3_g16A_component_transport_of_all_large ctx H hH hDiag hNe
    hKern hSlice hr hLarge g hg hG gᴴ hga c
  obtain ⟨d', hd'⟩ := r3_ge3_g16A_component_transport_of_all_large ctx H hH hDiag hNe
    hKern hSlice hr hLarge g hg hG gᴴ hga d
  have hForward (k k' : GraphComp H hH) (hk : gᴴ * QP k * gᴴᴴ = QP k') :
      g * QP k' * gᴴ = QP k := by
    rw [← hk, Matrix.conjTranspose_conjTranspose]
    calc
      _ = (g * gᴴ) * QP k * (g * gᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by simp [hUnitLocal]
  have hMoveC := hForward c c' hc'
  have hMoveD := hForward d d' hd'
  have hcd' : c' ≠ d' := by
    intro h
    rw [h, hMoveD] at hMoveC
    exact hcd ((comp_projector_injective H hH hMoveC).symm)
  have hcW : Gᴴ * WP c * G = WP c' := by
    simpa [G, WP, ← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose] using
      whole_siteA_transport gᴴ _ _ hc'
  have hdW : Gᴴ * WP d * G = WP d' := by
    simpa [G, WP, ← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose] using
      whole_siteA_transport gᴴ _ _ hd'
  have hLeft : WP c' * Gᴴ = Gᴴ * WP c := by
    rw [← hcW, Matrix.mul_assoc (Gᴴ * WP c), hUnit, Matrix.mul_one]
  have hRight : G * WP d' = WP d * G := by
    rw [← hdW]
    simp only [← Matrix.mul_assoc, hUnit, Matrix.one_mul]
  have hObs : Wᴴ * E * W = Gᴴ * Y * G := by
    simp only [W, Y, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hRest : WP c' * (Wᴴ * E * W) * WP d' =
      Gᴴ * (((1 : QMat) ⊗ₖ L) ⊗ₖ Matrix.single x y 1) * G := by
    rw [hObs]
    calc
      _ = (WP c' * Gᴴ) * Y * (G * WP d') := by simp only [Matrix.mul_assoc]
      _ = Gᴴ * (WP c * Y * WP d) * G := by rw [hLeft, hRight]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [show WP c * Y * WP d = _ from hBlock]
  obtain ⟨δ, k, hk⟩ := r3_gate_obs_in_L_complex ctx H hDiag hNe hKern W hW (P ⊗ₖ O)
  change weightedBusEffect ctx.ω.matrix (Wᴴ * E * W) = Matrix.diagonal δ + k • H at hk
  have hF : weightedBusEffect ctx.ω.matrix
      (Gᴴ * (((1 : QMat) ⊗ₖ L) ⊗ₖ Matrix.single x y 1) * G) = 0 := by
    rw [← hRest]
    change weightedBusEffect ctx.ω.matrix
      (Wproj (compSet H hH c') * (Wᴴ * E * W) * Wproj (compSet H hH d')) = 0
    rw [weightedBusEffect_mul_right, weightedBusEffect_mul_left, hk]
    ext i j
    simp only [mediatorSupportProj, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.zero_apply]
    by_cases hi : i ∈ compSet H hH c' <;> by_cases hj : j ∈ compSet H hH d'
    · have hic := (Finset.mem_filter.mp hi).2
      have hjd := (Finset.mem_filter.mp hj).2
      have hij : i ≠ j := fun he => hcd' (hic.symm.trans ((congrArg (compOf H hH) he).trans hjd))
      have hz : H i j = 0 := by
        by_contra hn
        exact hcd' (hic.symm.trans
          (((compOf_eq_iff H hH i j).mpr (Relation.ReflTransGen.single ⟨hij, hn⟩)).trans hjd))
      simp [compSet, hic, hjd, Matrix.diagonal_apply_ne _ hij, hz]
    · rw [if_neg hj, mul_zero]
    · rw [if_neg hi, zero_mul, zero_mul]
    · rw [if_neg hj, mul_zero]
  change weightedBusEffect ctx.ω.matrix
    ((localLiftA g)ᴴ * (((1 : QMat) ⊗ₖ L) ⊗ₖ Matrix.single x y 1) * localLiftA g) = 0 at hF
  rw [weighted_singleton_pullback] at hF
  let R := aliceRows g 0 x
  let Q := aliceRows g 0 y
  let R' := aliceRows g 1 x
  let Q' := aliceRows g 1 y
  let D := bobContraction ctx.ω.matrix L
  have hR : R * Rᴴ = (1 / 2 : ℂ) • (1 : QMat) :=
    g16_image_rows_half_gram ctx H hH hDiag hNe hKern hSlice hr c' (hLarge c')
      g hg hG _ hMoveC 0 x hx
  have hQ : Q * Qᴴ = (1 / 2 : ℂ) • (1 : QMat) :=
    g16_image_rows_half_gram ctx H hH hDiag hNe hKern hSlice hr d' (hLarge d')
      g hg hG _ hMoveD 0 y hy
  have hPerp : R * R'ᴴ = 0 :=
    g16_alice_rows_orthogonal ctx H hH hDiag hNe hKern hSlice hr hLarge g hg hG x x
  change Rᴴ * D * Q + R'ᴴ * D * Q' = 0 at hF
  have he := congrArg (fun X : CMatrix M M => (4 : ℂ) • (R * X * Qᴴ)) hF
  have hz : R * (R'ᴴ * D * Q') * Qᴴ = 0 := by
    simp only [← Matrix.mul_assoc, hPerp, Matrix.zero_mul]
  have hGamma : D = 0 := by
    simpa only [Matrix.mul_add, Matrix.add_mul, hz, add_zero, Matrix.mul_zero,
      Matrix.zero_mul, smul_zero, half_gram_extract R Q D hR hQ] using he
  exact hL (equatorial_bob_contraction_offdiag ctx.ω.matrix hSliceB L hLdiag hGamma)

omit [DecidableEq B] [Nonempty B] in
include hLarge in
private theorem g16_label_has_neighbor (i : M) : ∃ j, H i j ≠ 0 := by
  by_contra! h
  have hSub := component_inside_closed_set H hH {i}
    (by simpa using fun j (_ : j ≠ i) => h j) i (by simp)
  have hCard := Finset.card_le_card hSub
  simp only [Finset.card_singleton] at hCard
  have hL := hLarge (compOf H hH i)
  omega

include hDiag hNe hKern hSlice hr hLarge hg hG in
/-- The outgoing packet slots of an admitted full split give a proper
coloring, using the signed two-letter probe and the actual split phases. -/
theorem r3_g16_full_split_output_proper
    (b : Gate) (hb : localLiftB b ∈ ctx.G) (hSp : IsR3SplitOrLocal b Set.univ)
    {Packet : Type} (chart : SplitPacketChart b Packet) :
    ∀ i j, H i j ≠ 0 → (chart.output.symm i).2 ≠ (chart.output.symm j).2 := by
  obtain ⟨⟨p,_⟩, _⟩ := chart.input.surjective (0, Classical.choice ‹Nonempty B›)
  let x := chart.input (p,0)
  let y := chart.input (p,1)
  obtain ⟨x',hx'⟩ := g16_label_has_neighbor H hH hLarge x
  obtain ⟨y',hy'⟩ := g16_label_has_neighbor H hH hLarge y
  have hxCol (a l : Qubit) (k : M) (hl : l ≠ 0) : b (l,k) (a,x) = 0 :=
    (chart.column p 0 a l k).trans (if_neg (fun e => hl e.1))
  have hyCol (a l : Qubit) (k : M) (hl : l ≠ 1 - (0 : Qubit)) : b (l,k) (a,y) = 0 :=
    (chart.column p 1 a l k).trans (if_neg (fun e => hl e.1))
  have hZero := signed_probe_zero_of_opposite_fixed_columns ctx H hDiag hNe hKern
    g b hg hb x x' y y' hx' hy' 0 hxCol hyCol
  obtain ⟨P,k,hk,hPauli⟩ :=
    g16_pauli_offdiag_blocks ctx H hH hDiag hNe hKern hSlice g hg hG
  have hUnit := localLiftA_unitary_right b (ctx.swap.hG_unit _
    ((liftA_mem_swap_iff ctx b).mpr hb)).2
  let packet (m : M) : SignedProbePacket b m :=
    (probe_packet_of_split_or_local b Set.univ hSp hUnit m).some
  have wire (m : M) : SignedProbePacket.wire (packet m) = (chart.output.symm m).2 := by
    let E := packet m
    have hNE : (SignedProbePacket.inputs E).Nonempty := by
      by_contra! h
      have hs := SignedProbePacket.selects E (SignedProbePacket.wire E) m
      simp [h] at hs
    obtain ⟨i,hi⟩ := hNE
    obtain ⟨l,hl⟩ := SignedProbePacket.hits_wire E i hi
    obtain ⟨⟨q,a⟩,rfl⟩ := chart.input.surjective i
    have he : l = a ∧ m = chart.output (q,SignedProbePacket.wire E) := by
      by_contra hn
      exact hl ((chart.column q a (SignedProbePacket.wire E) l m).trans (if_neg hn))
    change SignedProbePacket.wire E = (chart.output.symm m).2
    simpa only [Equiv.symm_apply_apply] using
      (congrArg (fun i => (chart.output.symm i).2) he.2).symm
  have hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix) := by
    change 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 (swapPathMatrix ctx.ω.matrix))
    rwa [finrank_sliceSubspaceA_r3_swap]
  let σ := reducedA_r3 ctx.swap.ω.matrix
  have hDiagPos (a : Qubit) : σ a a ≠ 0 := by
    let v : Qubit → ℂ := fun i => if i = a then 1 else 0
    have hv : v ≠ 0 := by
      intro he
      have h := congrFun he a
      simp [v] at h
    have hp := reducedA_r3_posDef_of_finrank_ge2 ctx.swap.ω hrB v hv
    intro hZ
    change 0 < (star v ⬝ᵥ σ.mulVec v).re at hp
    simp [v, dotProduct, Matrix.mulVec, mul_ite, ite_mul, hZ] at hp
  intro m n he hSame
  have hmn : m ≠ n := fun eq => he (eq ▸ hDiag m)
  let A := packet m
  let C := packet n
  have hW : SignedProbePacket.wire A = SignedProbePacket.wire C := (wire m).trans (hSame.trans (wire n).symm)
  obtain ⟨hI,hO⟩ := probe_packets_disjoint b hUnit m n A C (.inl ⟨hmn,hW⟩)
  have hAt (i : M) (hi : i ∈ SignedProbePacket.outputs A) (j : M) (hj : j ∈ SignedProbePacket.outputs C) :
      ∀ a b, (gᴴ * (P ⊗ₖ (1 : CMatrix M M)) * g : Gate) (a,i) (b,j) =
        (1 : QMat) a b * (k * H i j) :=
    hPauli i j (g16_label_has_neighbor H hH hLarge i)
      (fun eq => Finset.disjoint_left.mp hO hi (eq ▸ hj))
  have h := probe_packet_contraction ctx g b H P k m n A C hI hAt (hZero P)
  change (k * H m n) * σ (SignedProbePacket.wire C) (SignedProbePacket.wire A) = 0 at h
  rw [hW] at h
  exact mul_ne_zero (mul_ne_zero hk he) (hDiagPos _) h

include hDiag hNe hKern hSlice hr hLarge hg hG in
/-- In a properly two-colored all-large G16 graph, every opposite-color
pair in the same component is an edge. -/
theorem r3_g16_opposite_colors_edge
    (color : M → Qubit) (hColor : ∀ i j, H i j ≠ 0 → color i ≠ color j)
    (i j : M) (hComp : compOf H hH i = compOf H hH j)
    (hOpp : color i ≠ color j) : H i j ≠ 0 := by
  have neighbors := g16_label_has_neighbor H hH hLarge
  have twoNeighbors (u : M) : ∃ v w, v ≠ w ∧ H u v ≠ 0 ∧ H u w ≠ 0 := by
    obtain ⟨v, hv⟩ := neighbors u
    by_contra! h
    have hOnly (z : M) (hz : z ≠ v) : H u z = 0 :=
      h v z (Ne.symm hz) hv
    have huv : u ≠ v := fun e => hv (e ▸ hDiag u)
    let c := compOf H hH u
    have hvc : compOf H hH v = c :=
      ((compOf_eq_iff H hH u v).mpr (Relation.ReflTransGen.single ⟨huv,hv⟩)).symm
    obtain ⟨_, _, t, _, _, _, _, _, ht, _, _, _, _, _, _, _, hSq, _⟩ :=
      r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c (hLarge c) g hg hG
    let K : CMatrix M M := fun i j => if compOf H hH i = c ∧ compOf H hH j = c
      then ((t / 2 : ℝ) : ℂ) * H i j else 0
    let P : CMatrix M M := Matrix.diagonal (fun i => if compOf H hH i = c then 1 else 0)
    change K * K = P at hSq
    have ht' : ((t / 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_ne_zero ht two_ne_zero)
    have hClosed (a : M) (ha : a ∈ ({u,v} : Finset M)) (b : M)
        (hb : b ∉ ({u,v} : Finset M)) : H a b = 0 := by
      have hbu : b ≠ u := fun e => hb (by simp [e])
      have hbv : b ≠ v := fun e => hb (by simp [e])
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hOnly b hbv
      · rw [Finset.mem_singleton.mp ha]
        by_cases hbc : compOf H hH b = c
        · have he := congrFun (congrFun hSq u) b
          change (K * K : CMatrix M M) u b = P u b at he
          rw [Matrix.mul_apply, Finset.sum_eq_single v] at he
          · have hProd : (((t / 2 : ℝ) : ℂ) * H u v) * (((t / 2 : ℝ) : ℂ) * H v b) = 0 := by
              simpa [K, P, c, hvc, hbc, Matrix.diagonal_apply_ne _ (Ne.symm hbu)] using he
            exact (mul_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_left
              (mul_ne_zero ht' hv))).resolve_left ht'
          · intro z _ hz
            simp [K, hOnly z hz]
          · simp
        · exact H_eq_zero_across_comp H hH (fun e => hbc (e.symm.trans hvc))
    have hBound := Finset.card_le_card
      (component_inside_closed_set H hH {u,v} hClosed u (by simp))
    rw [Finset.card_pair huv] at hBound
    have hL := hLarge c
    change (compSet H hH c).card ≤ 2 at hBound
    omega
  intro hMissing
  obtain ⟨x, y, hxy, hx, hy⟩ := twoNeighbors i
  obtain ⟨z, hz⟩ := neighbors j
  have hColor₂ (a b c : Qubit) (h₁ : a ≠ b) (h₂ : a ≠ c) : b = c := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  have hcx : color x = color j := hColor₂ _ _ _ (hColor _ _ hx) hOpp
  have hcy : color y = color j := hColor₂ _ _ _ (hColor _ _ hy) hOpp
  have hcz : color z = color i := hColor₂ _ _ _ (hColor _ _ hz) hOpp.symm
  have hzi : z ≠ i := by
    intro e
    subst z
    have he := congrFun (congrFun hH.eq j) i
    simp [Matrix.conjTranspose_apply, hMissing] at he
    exact hz he.symm
  have hxj : x ≠ j := fun e => hx (e ▸ hMissing)
  have hyj : y ≠ j := fun e => hy (e ▸ hMissing)
  have hix : i ≠ x := fun e => hOpp ((congrArg color e).trans hcx)
  have hiy : i ≠ y := fun e => hOpp ((congrArg color e).trans hcy)
  have hij : i ≠ j := fun e => hOpp (congrArg color e)
  have hzx : z ≠ x := fun e => hOpp (hcz.symm.trans ((congrArg color e).trans hcx))
  have hzy : z ≠ y := fun e => hOpp (hcz.symm.trans ((congrArg color e).trans hcy))
  have hzj : z ≠ j := fun e => hOpp (hcz.symm.trans (congrArg color e))
  let c := compOf H hH i
  have hm (a b : M) (he : H a b ≠ 0) : compOf H hH a = compOf H hH b :=
    (compOf_eq_iff H hH a b).mpr
      (Relation.ReflTransGen.single ⟨fun en => he (en ▸ hDiag a), he⟩)
  have hSub : ({i,z,x,y,j} : Finset M) ⊆ compSet H hH c := by
    simp [Finset.insert_subset_iff, compSet, c, hComp.symm, (hm _ _ hx).symm,
      (hm _ _ hy).symm, (hm _ _ hz).symm.trans hComp.symm]
  have hFive : ({i,z,x,y,j} : Finset M).card = 5 := by
    simp [Finset.card_insert_of_notMem, Ne.symm hzi, hix, hiy, hij, hzx, hzy, hzj, hxy, hxj, hyj]
  have h := Finset.card_le_card hSub
  rw [hFive, (r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c
    (hLarge c) g hg hG).1] at h
  omega

omit [Nonempty B] in
private theorem packet_source_exhausted {Packet : Type} (b : Gate)
    (chart : SplitPacketChart b Packet) (src : Packet → GraphComp H hH)
    (hSrc : ∀ p a, compOf H hH (chart.input (p,a)) = src p)
    (c : GraphComp H hH) (hc : (compSet H hH c).card = 4)
    (p q : Packet) (hpq : p ≠ q) (hp : src p = c) (hq : src q = c) :
    ∀ t, src t = c → t = p ∨ t = q := by
  intro t ht
  by_contra! h
  let packets : Finset Packet := {p,q,t}
  let labels := (packets ×ˢ (Finset.univ : Finset Qubit)).map chart.input.toEmbedding
  have hSub : labels ⊆ compSet H hH c := by
    intro i hi
    obtain ⟨⟨v,a⟩, hv, rfl⟩ := Finset.mem_map.mp hi
    have hvc : src v = c := by
      have hv' := (Finset.mem_product.mp hv).1
      simp only [packets, Finset.mem_insert, Finset.mem_singleton] at hv'
      rcases hv' with rfl | rfl | rfl
      · exact hp
      · exact hq
      · exact ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hSrc v a).trans hvc⟩
  have hLabels : labels.card = 6 := by
    simp [labels, packets, Finset.card_insert_of_notMem, hpq, Ne.symm h.1, Ne.symm h.2]
  have hBound := Finset.card_le_card hSub
  rw [hLabels, hc] at hBound
  omega

include hDiag hNe hKern hSlice hr hLarge hg hG in
/-- Distinct within-component packet sources cannot share just one pair of
packets reaching the same target component. Packet phases are unrestricted
apart from the nonzero entries of the split columns. -/
theorem r3_g16_no_isolated_packet_collision
    (hSliceB : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 (swapPathMatrix ctx.ω.matrix) ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (b : Gate) (hb : localLiftB b ∈ ctx.G) {Packet : Type}
    (chart : SplitPacketChart b Packet)
    (src dst : Packet → GraphComp H hH)
    (hSrc : ∀ p a, compOf H hH (chart.input (p,a)) = src p)
    (hDst : ∀ p r, compOf H hH (chart.output (p,r)) = dst p)
    (hSplit : IsR3SplitOrLocal b Set.univ)
    (p q : Packet) (hDistinct : src p ≠ src q) (hShare : dst p = dst q)
    (hUnique : ∀ p' q', src p' = src p → src q' = src q → dst p' = dst q' →
      p' = p ∧ q' = q) :
    False := by
  have hProper := r3_g16_full_split_output_proper ctx H hH hDiag hNe hKern hSlice
    hr hLarge g hg hG b hb hSplit chart
  let c := src p
  let d := src q
  let x := chart.input (p,0)
  let y := chart.input (q,0)
  have hx : x ∈ compSet H hH c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSrc _ _⟩
  have hy : y ∈ compSet H hH d := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSrc _ _⟩
  have hgAdj : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  have hInv := r3_g16_adj ctx hr H hH hDiag hNe hKern hSlice c (hLarge c) g hg hG
  obtain ⟨P, k, hk, hPauli⟩ :=
    g16_pauli_offdiag_blocks ctx H hH hDiag hNe hKern hSlice gᴴ hgAdj hInv
  have hNZ := g16_label_has_neighbor H hH hLarge
  let O : QMat := Matrix.single 0 0 1
  let L : QMat := fun u v =>
    star (chart.weight p 0 u) * (k * H (chart.output (p,u)) (chart.output (q,v))) *
      chart.weight q 0 v
  have hColor (p' : Packet) (r : Qubit) : (chart.output.symm (chart.output (p',r))).2 = r := by
    simp
  have hLDiag (r : Qubit) : L r r = 0 := by
    have hH0 : H (chart.output (p,r)) (chart.output (q,r)) = 0 := by
      by_contra hn
      exact hProper _ _ hn ((hColor _ _).trans (hColor _ _).symm)
    simp [L, hH0]
  have hL : L ≠ 0 := by
    have he := r3_g16_opposite_colors_edge ctx H hH hDiag hNe hKern hSlice hr hLarge g hg hG
      (fun i => (chart.output.symm i).2) hProper (chart.output (p,0)) (chart.output (q,1))
      ((hDst _ _).trans (hShare.trans (hDst _ _).symm)) (by simp)
    have h01 : L 0 1 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by simpa using chart.weight_ne p 0 0) (mul_ne_zero hk he))
        (chart.weight_ne q 0 1)
    exact fun hz => h01 (congrFun (congrFun hz 0) 1)
  apply r3_g16_no_isolated_sandwich_block ctx H hH hDiag hNe hKern hSlice hr hLarge
    g hg hG hSliceB b hb c d hDistinct x y hx hy P O L hLDiag hL
  let G := localLiftA g
  let U := localLiftB b
  let Y : WMat := G * ((P ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)) * Gᴴ
  let dest : Whole M → Whole M := fun t =>
    ((t.1.1, (chart.input.symm t.2).2), chart.output ((chart.input.symm t.2).1,t.1.2))
  let weight : Whole M → ℂ := fun t =>
    chart.weight (chart.input.symm t.2).1 (chart.input.symm t.2).2 t.1.2
  have hU (u v : Whole M) : U u v = if u = dest v then weight v else 0 := by
    rcases u with ⟨⟨a,s⟩,j⟩
    rcases v with ⟨⟨d,r⟩,i⟩
    obtain ⟨⟨t,e⟩,rfl⟩ := chart.input.surjective i
    simp only [U, HeadlineShadowGQFTExclusion.localLiftB_apply, chart.column, dest, weight,
      Equiv.symm_apply_apply, Prod.mk.injEq]
    by_cases ha : a = d <;> simp [ha]
  have hY : Y = bobObservable O * localLiftA (g * (P ⊗ₖ (1 : CMatrix M M)) * gᴴ) := by
    dsimp only [Y, G]
    rw [← bobObservable_mul_liftA_kronecker]
    simpa only [HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
      Matrix.conjTranspose_conjTranspose] using
      liftA_pullback_bobObservable gᴴ (P ⊗ₖ (1 : CMatrix M M)) O
  change Wproj (compSet H hH c) * (Uᴴ * Y * U) * Wproj (compSet H hH d) = _
  ext ⟨⟨a,u⟩,i⟩ ⟨⟨b',v⟩,j⟩
  obtain ⟨⟨p',e⟩,rfl⟩ := chart.input.surjective i
  obtain ⟨⟨q',f⟩,rfl⟩ := chart.input.surjective j
  have hProj (S : Finset M) : Wproj S =
      Matrix.diagonal (fun t : Whole M => if t.2 ∈ S then (1 : ℂ) else 0) :=
    whole_projector_diagonal S
  rw [hProj, hProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hMem (t : Packet) (r : Qubit) (s : GraphComp H hH) :
      chart.input (t,r) ∈ compSet H hH s ↔ src t = s := by
    simp [compSet, hSrc]
  simp only [hMem]
  by_cases hp : src p' = c <;> by_cases hq : src q' = d
  · have hpd : p' ≠ q' := fun he => hDistinct (hp.symm.trans (he ▸ hq))
    have hSep : chart.output (p',u) ≠ chart.output (q',v) :=
      fun he => hpd (congrArg Prod.fst (chart.output.injective he))
    rw [if_pos hp, if_pos hq, one_mul, mul_one, monomial_pull_entry U Y dest weight hU]
    simp only [dest, weight, Equiv.symm_apply_apply, hY, bobObservable_mul_liftA_apply]
    have hP := hPauli (chart.output (p',u)) (chart.output (q',v))
      (hNZ _) hSep a b'
    simp only [Matrix.conjTranspose_conjTranspose] at hP
    rw [hP]
    by_cases he : e = 0 <;> by_cases hf : f = 0
    · subst e
      subst f
      by_cases hSame : dst p' = dst q'
      · obtain ⟨rfl,rfl⟩ := hUnique p' q' hp hq hSame
        simp only [O, Matrix.single_apply, Matrix.kroneckerMap_apply, x, y, L,
          and_self, ite_true, one_mul, mul_one]
        ring
      · have hz := H_eq_zero_across_comp H hH (i := chart.output (p',u))
          (j := chart.output (q',v)) (fun he => hSame ((hDst _ _).symm.trans (he.trans (hDst _ _))))
        have hn : ¬ (p = p' ∧ q = q') := by
          rintro ⟨rfl,rfl⟩
          exact hSame hShare
        simp [hz, O, x, y, Matrix.kroneckerMap_apply, hn]
    · simp [O, x, y, Matrix.kroneckerMap_apply, Ne.symm hf]
    · simp [O, x, y, Matrix.kroneckerMap_apply, Ne.symm he]
    · simp [O, x, y, Matrix.kroneckerMap_apply, Ne.symm he]
  · have hn : q ≠ q' := fun he => hq (he ▸ rfl)
    simp [hq, x, y, Matrix.kroneckerMap_apply, hn]
  · have hn : p ≠ p' := fun he => hp (he ▸ rfl)
    simp [hp, x, y, Matrix.kroneckerMap_apply, hn]
  · have hn : p ≠ p' := fun he => hp (he ▸ rfl)
    simp [hp, x, y, Matrix.kroneckerMap_apply, hn]

include hDiag hNe hKern hSlice hr hLarge hg hG in
/-- Two consecutive source vertices in a simple incidence cycle with at
least three distinct target vertices give an isolated collision. The two
packets at each source exhaust its edges by the G16 four-label law. -/
theorem r3_g16_no_long_incidence_cycle
    (hSliceB : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 (swapPathMatrix ctx.ω.matrix) ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (b : Gate) (hb : localLiftB b ∈ ctx.G) {Packet : Type}
    (chart : SplitPacketChart b Packet)
    (src dst : Packet → GraphComp H hH)
    (hSrc : ∀ p a, compOf H hH (chart.input (p,a)) = src p)
    (hDst : ∀ p r, compOf H hH (chart.output (p,r)) = dst p)
    (hSplit : IsR3SplitOrLocal b Set.univ)
    (p₀ p₁ q₀ q₁ : Packet) (hDistinct : src p₁ ≠ src q₀)
    (hLeftSource : src p₀ = src p₁) (hRightSource : src q₁ = src q₀)
    (hShare : dst p₁ = dst q₀) (h₀ : dst p₀ ≠ dst q₀)
    (h₁ : dst p₀ ≠ dst q₁) (h₂ : dst p₁ ≠ dst q₁) :
    False := by
  have hFour (c : GraphComp H hH) : (compSet H hH c).card = 4 :=
    (r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c (hLarge c) g hg hG).1
  have hLeft := packet_source_exhausted H hH b chart src hSrc (src p₁) (hFour _)
    p₀ p₁ (fun e => h₀ ((congrArg dst e).trans hShare)) hLeftSource rfl
  have hRight := packet_source_exhausted H hH b chart src hSrc (src q₀) (hFour _)
    q₀ q₁ (fun e => h₂ (hShare.trans (congrArg dst e))) rfl hRightSource
  apply r3_g16_no_isolated_packet_collision ctx H hH hDiag hNe hKern hSlice hr hLarge
    g hg hG hSliceB b hb chart src dst hSrc hDst hSplit p₁ q₀ hDistinct hShare
  intro p q hp hq h
  rcases hLeft p hp with rfl | rfl <;> rcases hRight q hq with rfl | rfl
  · exact (h₀ h).elim
  · exact (h₁ h).elim
  · exact ⟨rfl,rfl⟩
  · exact (h₂ h).elim

include hDiag hNe hKern hSlice hr hLarge hg hG in
/-- A simple alternating incidence cycle with at least six edges would
contain three distinct consecutive target vertices. The closing edge of
the cycle is unnecessary for the contradiction. -/
theorem r3_g16_no_incidence_cycle_ge_six
    (hSliceB : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 (swapPathMatrix ctx.ω.matrix) ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (b : Gate) (hb : localLiftB b ∈ ctx.G) {Packet : Type}
    (chart : SplitPacketChart b Packet)
    (src dst : Packet → GraphComp H hH)
    (hSrc : ∀ p a, compOf H hH (chart.input (p,a)) = src p)
    (hDst : ∀ p r, compOf H hH (chart.output (p,r)) = dst p)
    (hSplit : IsR3SplitOrLocal b Set.univ)
    (n : ℕ) (sources targets : Fin (n + 3) → GraphComp H hH)
    (hSources : Function.Injective sources) (hTargets : Function.Injective targets)
    (incoming outgoing : Fin (n + 3) → Packet)
    (hIncoming : ∀ i, src (incoming i) = sources i)
    (hOutgoing : ∀ i, src (outgoing i) = sources i)
    (hInDst : ∀ i : Fin (n + 2), dst (incoming i.succ) = targets i.castSucc)
    (hOutDst : ∀ i, dst (outgoing i) = targets i) :
    False := by
  have hInOne : dst (incoming 1) = targets 0 := hInDst 0
  have hInTwo : dst (incoming 2) = targets 1 := hInDst 1
  apply r3_g16_no_long_incidence_cycle ctx H hH hDiag hNe hKern hSlice hr hLarge g hg hG
    hSliceB b hb chart src dst hSrc hDst hSplit
    (incoming 1) (outgoing 1) (incoming 2) (outgoing 2)
  · rw [hOutgoing, hIncoming]
    intro he
    have h : (1 : ℕ) = 2 := congrArg Fin.val (hSources he)
    omega
  · rw [hIncoming, hOutgoing]
  · rw [hIncoming, hOutgoing]
  · rw [hOutDst, hInTwo]
  · rw [hInOne, hInTwo]
    intro he
    have h : (0 : ℕ) = 1 := congrArg Fin.val (hTargets he)
    omega
  · rw [hInOne, hOutDst]
    intro he
    have h : (0 : ℕ) = 2 := congrArg Fin.val (hTargets he)
    omega
  · rw [hOutDst, hOutDst]
    intro he
    have h : (1 : ℕ) = 2 := congrArg Fin.val (hTargets he)
    omega

end G16

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Complete
