import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossUniformPPT
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedNonSemi

/-! Sign-sector pinching, skew-Hermitian block-Gram congruence law, and all-bus /
two-bus native `not_gie_of_ppt` returns for Strict-B2 `R1.1C` (`V2.V.ROWS.Q.1C`).

Reuses `HeadlineShadowGQuantumB2NativeR2NoCrossUniformPPT` (Module #92) directly:
1. Unconditional all-bus sign-sector pinching `Φ(F X F) = Φ(X)` and
   `Φ(X) = Φ(P_+ X P_+) + Φ(P_- X P_-)` directly from `ctx_reached_comparison_matter_sign_all_bus`
   (works for arbitrary finite nonempty `B`, without assuming `ω` invertible).
2. All-bus sign-sector mediator-matrix PSD return (`ctx_strict_terminal_full_cone_ppt_of_sign_sector_My_psd`
   and `quantum_strict_b2_r1_1c_all_bus_not_gie_of_sign_sector_My_psd`).
3. Independent skew-Hermitian block-Gram congruence law (`pencil_posSemidef_of_skewGram`,
   `twoLabel_mediatorMatrix_posSemidef_of_skewGram`) and two-bus (`Fin 2`) native return
   (`quantum_strict_b2_r1_1c_two_bus_not_gie_of_skewGram`). -/

noncomputable section
set_option autoImplicit false
open scoped BigOperators Classical Kronecker Matrix MatrixOrder ComplexOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedSignGram

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2NativeComponents
open HeadlineShadowGQuantumB2NativeComponentsClose HeadlineShadowGQuantumB2NativeR12ActiveClose
open HeadlineShadowGQuantumB2NativeR1MixedClose HeadlineShadowGQuantumB2NativeR1MixedNonSemi
open HeadlineShadowGQuantumB2NativeR2NoCrossUniformPPT
open Matrix

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev Matter := CMatrix Path Path

section PinchingAndSignSectors

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Orthogonal projector onto the `+1` (`s = true`) or `-1` (`s = false`) sign sector of `f`. -/
def signSectorProj (f : Label B → ℂ) (s : Bool) : BusMat B :=
  Matrix.diagonal (fun i => if f i = (if s then (1 : ℂ) else -1) then 1 else 0)

omit [Nonempty B] in
private theorem partialTraceRight_conj_outputOrderSign (Y : Gate B) :
    partialTraceRight (outputOrderSign (M := Label B) Prod.fst * Y *
      outputOrderSign (M := Label B) Prod.fst) = partialTraceRight Y := by
  ext p q
  simp only [partialTraceRight, outputOrderSign, Matrix.diagonal_mul, Matrix.mul_diagonal]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k.1 = 0 <;> simp [hk]

omit [Fintype B] [Nonempty B] in
private theorem outputOrderSign_isHermitian :
    (outputOrderSign (M := Label B) Prod.fst).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext ⟨p1, k1⟩ ⟨p2, k2⟩
  simp only [outputOrderSign, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : (p2, k2) = (p1, k1)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    by_cases hk : k2.1 = 0 <;> simp [hk]
  · simp [h, Ne.symm h]

omit [Fintype B] [Nonempty B] in
private theorem sign_diag_isHermitian (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1) :
    (Matrix.diagonal f).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : j = i
  · subst h
    rcases hf j with hj | hj <;> simp [hj]
  · simp [h, Ne.symm h]

/-- Unconditional sign-sector conjugation invariance of `terminalMatter`:
from the weighted reached comparison `T† J T (ω ⊗ I) = (K ω) ⊗ F` with `Kᴴ = K`,
`Commute K ω`, and `K^2 ω = ω` (no invertibility of `ω` required!),
conjugating any mediator matrix `X` by `F = diag(f)` leaves `terminalMatter` unchanged. -/
theorem ctx_terminalMatter_conj_sign_eq (ctx : QuantumContext B)
    (K : Matter) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (X : BusMat B) :
    terminalMatter ctx (Matrix.diagonal f * X * Matrix.diagonal f) = terminalMatter ctx X := by
  let J : Gate B := outputOrderSign (M := Label B) Prod.fst
  let R : Gate B := reachedOrderReflection ctx
  let F : BusMat B := Matrix.diagonal f
  have hU := ctx.hG_unit _ ctx.hT_mem
  have hJherm : J.IsHermitian := outputOrderSign_isHermitian
  have hRherm : R.IsHermitian := by
    rw [Matrix.IsHermitian]
    dsimp only [R, reachedOrderReflection]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      show (outputOrderSign (M := Label B) Prod.fst)ᴴ = outputOrderSign Prod.fst from hJherm.eq,
      mul_assoc]
  have hFherm : F.IsHermitian := sign_diag_isHermitian f hf
  have hωherm : ctx.ω.matrix.IsHermitian := ctx.ω.positive.isHermitian
  have hCompareRight : (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) * R =
      (K * ctx.ω.matrix) ⊗ₖ F := by
    have hAdj := congrArg Matrix.conjTranspose hCompare
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_one,
      show (reachedOrderReflection ctx)ᴴ = R from hRherm.eq,
      hωherm.eq, hK.eq,
      show (Matrix.diagonal f)ᴴ = F from hFherm.eq] at hAdj
    simpa only [hComm.eq] using hAdj
  have hMid : R * (ctx.ω.matrix ⊗ₖ X) * R = ctx.ω.matrix ⊗ₖ (F * X * F) := by
    calc
      R * (ctx.ω.matrix ⊗ₖ X) * R
          = R * ((ctx.ω.matrix ⊗ₖ (1 : BusMat B)) * ((1 : Matter) ⊗ₖ X)) * R := by
            rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      _ = (R * (ctx.ω.matrix ⊗ₖ (1 : BusMat B))) * ((1 : Matter) ⊗ₖ X) * R := by
            simp only [mul_assoc]
      _ = ((K * ctx.ω.matrix) ⊗ₖ F) * ((1 : Matter) ⊗ₖ X) * R := by
            rw [hCompare]
      _ = ((K * ctx.ω.matrix) ⊗ₖ (F * X)) * R := by
            rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
      _ = ((K ⊗ₖ (F * X)) * (ctx.ω.matrix ⊗ₖ (1 : BusMat B))) * R := by
            rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
      _ = (K ⊗ₖ (F * X)) * ((ctx.ω.matrix ⊗ₖ (1 : BusMat B)) * R) := by
            simp only [mul_assoc]
      _ = (K ⊗ₖ (F * X)) * ((K * ctx.ω.matrix) ⊗ₖ F) := by
            rw [hCompareRight]
      _ = (K * (K * ctx.ω.matrix)) ⊗ₖ (F * X * F) := by
            rw [← Matrix.mul_kronecker_mul]
      _ = ctx.ω.matrix ⊗ₖ (F * X * F) := by
            rw [← Matrix.mul_assoc, hSq]
  have hPull : J * (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) * J =
      ctx.T * (R * (ctx.ω.matrix ⊗ₖ X) * R) * ctx.Tᴴ := by
    dsimp only [R, reachedOrderReflection]
    calc
      J * (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) * J
          = (1 : Gate B) * J * (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) * J * (1 : Gate B) := by
            simp only [Matrix.one_mul, Matrix.mul_one]
      _ = (ctx.T * ctx.Tᴴ) * J * (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) * J * (ctx.T * ctx.Tᴴ) := by
            rw [hU.2]
      _ = ctx.T * ((ctx.Tᴴ * J * ctx.T) * (ctx.ω.matrix ⊗ₖ X) * (ctx.Tᴴ * J * ctx.T)) * ctx.Tᴴ := by
            simp only [mul_assoc]
  calc
    terminalMatter ctx (F * X * F)
        = partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ (F * X * F)) * ctx.Tᴴ) := rfl
    _ = partialTraceRight (ctx.T * (R * (ctx.ω.matrix ⊗ₖ X) * R) * ctx.Tᴴ) := by rw [hMid]
    _ = partialTraceRight (J * (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) * J) := by rw [← hPull]
    _ = partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) :=
          partialTraceRight_conj_outputOrderSign _
    _ = terminalMatter ctx X := rfl

/-- Unconditional sign-sector conjugation invariance of `terminalPT`. -/
theorem ctx_terminalPT_conj_sign_eq (ctx : QuantumContext B)
    (K : Matter) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (X : BusMat B) :
    terminalPT ctx (Matrix.diagonal f * X * Matrix.diagonal f) = terminalPT ctx X := by
  unfold terminalPT
  rw [ctx_terminalMatter_conj_sign_eq ctx K f hf hK hComm hSq hCompare X]

omit [Nonempty B] in
private theorem sign_pinch_matrix_identity (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (X : BusMat B) :
    X + Matrix.diagonal f * X * Matrix.diagonal f =
      (2 : ℂ) • (signSectorProj f true * X * signSectorProj f true +
        signSectorProj f false * X * signSectorProj f false) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, signSectorProj,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hNe : (1 : ℂ) ≠ -1 := by norm_num
  rcases hf i with hi | hi <;> rcases hf j with hj | hj <;>
    simp [hi, hj, hNe, hNe.symm] <;> ring

private theorem terminalPT_add' (ctx : QuantumContext B) (X Y : BusMat B) :
    terminalPT ctx (X + Y) = terminalPT ctx X + terminalPT ctx Y := by
  unfold terminalPT terminalMatter
  rw [Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul]
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Classification.partialTranspose, partialTraceRight, Finset.sum_add_distrib]

private theorem terminalPT_smul' (ctx : QuantumContext B) (z : ℂ) (X : BusMat B) :
    terminalPT ctx (z • X) = z • terminalPT ctx X := by
  unfold terminalPT terminalMatter
  rw [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Classification.partialTranspose, partialTraceRight, Matrix.smul_apply, Finset.mul_sum]

private theorem terminalPT_sum' {ι : Type*} (s : Finset ι)
    (ctx : QuantumContext B) (g : ι → BusMat B) :
    terminalPT ctx (∑ k ∈ s, g k) = ∑ k ∈ s, terminalPT ctx (g k) := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    simpa using terminalPT_smul' ctx 0 0
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, terminalPT_add', ih]

private theorem terminalPT_isHermitian' (ctx : QuantumContext B)
    {X : BusMat B} (hX : X.IsHermitian) :
    (terminalPT ctx X).IsHermitian := by
  have hK : (ctx.ω.matrix ⊗ₖ X).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, ctx.ω.positive.isHermitian.eq, hX.eq]
  have hConj : (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hK.eq, Matrix.mul_assoc]
  have hTM : (terminalMatter ctx X).IsHermitian := by
    rw [Matrix.IsHermitian]
    ext p q
    simp only [terminalMatter, partialTraceRight, Matrix.conjTranspose_apply, star_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact congrFun (congrFun hConj.eq (p, k)) (q, k)
  ext ⟨a, b⟩ ⟨c, d⟩
  exact congrFun (congrFun hTM.eq (a, d)) (c, b)

/-- Unconditional sign-sector pinching of `terminalPT`:
`Φ(X) = Φ(P_+ X P_+) + Φ(P_- X P_-)` for every `X`, every finite bus `B`, and every `ω`. -/
theorem ctx_terminalPT_pinch_sign_sectors (ctx : QuantumContext B)
    (K : Matter) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (X : BusMat B) :
    terminalPT ctx X =
      terminalPT ctx (signSectorProj f true * X * signSectorProj f true) +
      terminalPT ctx (signSectorProj f false * X * signSectorProj f false) := by
  have hPinch := congrArg (terminalPT ctx) (sign_pinch_matrix_identity f hf X)
  rw [terminalPT_add', ctx_terminalPT_conj_sign_eq ctx K f hf hK hComm hSq hCompare X,
    terminalPT_smul', terminalPT_add'] at hPinch
  have hTwo : (2 : ℂ) ≠ 0 := by norm_num
  have hScale : (2 : ℂ) • terminalPT ctx X =
      (2 : ℂ) • (terminalPT ctx (signSectorProj f true * X * signSectorProj f true) +
        terminalPT ctx (signSectorProj f false * X * signSectorProj f false)) := by
    rw [two_smul]
    exact hPinch
  exact smul_right_injective Matter hTwo hScale

/-- Restriction of the mediator matrix `M_z` to the `+1` (`s = true`) or `-1` (`s = false`)
sign sector of `f`. -/
def mediatorMatrixSignSector (ctx : QuantumContext B) (H : BusMat B)
    (f : Label B → ℂ) (s : Bool) (z : Path → ℂ) :
    CMatrix {i : Label B // f i = if s then (1 : ℂ) else -1}
      {i : Label B // f i = if s then (1 : ℂ) else -1} :=
  (mediatorMatrix ctx H z).submatrix Subtype.val Subtype.val

/-- If `M_z` restricted to sign sector `s` is PSD for every matter vector `z`, then
`Φ(P_s ρ P_s) ⪰ 0` for every PSD mediator density `ρ ⪰ 0`. -/
theorem ctx_strict_terminal_ppt_on_sign_sector (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (s : Bool)
    (hMyS : ∀ z : Path → ℂ, (mediatorMatrixSignSector ctx H f s z).PosSemidef)
    (ρ : BusMat B) (hρ : ρ.PosSemidef) :
    (terminalPT ctx (signSectorProj f s * ρ * signSectorProj f s)).PosSemidef := by
  let P : BusMat B := signSectorProj f s
  let U : BusMat B := hρ.isHermitian.eigenvectorUnitary
  let ev : Label B → ℝ := hρ.isHermitian.eigenvalues
  have hPherm : P.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    simp only [P, signSectorProj, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : j = i
    · subst h
      by_cases hf : f j = if s then (1 : ℂ) else -1 <;> simp [hf]
    · simp [h, Ne.symm h]
  have hSpec0 : ρ = ∑ k : Label B,
      ((ev k : ℝ) : ℂ) • Matrix.vecMulVec (fun i => U i k) (star (fun i => U i k)) := by
    have hS : ρ = U * Matrix.diagonal (fun k => (ev k : ℂ)) * Uᴴ := by
      simpa only [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hρ.isHermitian.spectral_theorem
    ext i j
    rw [hS, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hConjRank1 (u : Label B → ℂ) :
      P * Matrix.vecMulVec u (star u) * P =
        Matrix.vecMulVec (P.mulVec u) (star (P.mulVec u)) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mulVec, dotProduct,
      star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hPaj : P a j = star (P j a) := (congrFun (congrFun hPherm.eq a) j).symm
    rw [hPaj]
    ring
  have hSpec : P * ρ * P = ∑ k : Label B,
      ((ev k : ℝ) : ℂ) •
        Matrix.vecMulVec (P.mulVec (fun i => U i k)) (star (P.mulVec (fun i => U i k))) := by
    rw [hSpec0, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, hConjRank1]
  rw [show signSectorProj f s * ρ * signSectorProj f s = P * ρ * P from rfl,
    hSpec, terminalPT_sum']
  refine Matrix.posSemidef_sum Finset.univ fun k _ => ?_
  rw [terminalPT_smul']
  let v : Label B → ℂ := P.mulVec (fun i => U i k)
  have hRank1 : (terminalPT ctx (Matrix.vecMulVec v (star v))).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    have hVV : (Matrix.vecMulVec v (star v)).IsHermitian :=
      (Matrix.posSemidef_vecMulVec_self_star v).isHermitian
    refine ⟨terminalPT_isHermitian' ctx hVV, fun z => ?_⟩
    rw [ctx_strict_quadForm_terminalPT_rankOne ctx H hH hd hn hk v z]
    have hSupp : ∀ i : Label B, f i ≠ (if s then (1 : ℂ) else -1) → v i = 0 := by
      intro i hi
      simp [v, P, signSectorProj, Matrix.mulVec_diagonal, hi]
    let vS : {i : Label B // f i = if s then (1 : ℂ) else -1} → ℂ := fun i => v i.1
    have hQuadEq : star v ⬝ᵥ (mediatorMatrix ctx H z).mulVec v =
        star vS ⬝ᵥ (mediatorMatrixSignSector ctx H f s z).mulVec vS := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, mediatorMatrixSignSector,
        Matrix.submatrix_apply, vS]
      have hOuter : ∑ i : Label B, star (v i) * ∑ j : Label B, mediatorMatrix ctx H z i j * v j =
          ∑ i ∈ (Finset.univ : Finset (Label B)).filter
            (fun i => f i = if s then (1 : ℂ) else -1),
            star (v i) * ∑ j : Label B, mediatorMatrix ctx H z i j * v j := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Label B))
          (fun i => f i = if s then (1 : ℂ) else -1)]
        have hZ : ∑ i ∈ (Finset.univ : Finset (Label B)).filter
            (fun i => ¬ f i = if s then (1 : ℂ) else -1),
            star (v i) * ∑ j : Label B, mediatorMatrix ctx H z i j * v j = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [hSupp i (Finset.mem_filter.mp hi).2, star_zero, zero_mul]
        rw [hZ, add_zero]
      rw [hOuter]
      have hSub (g : Label B → ℂ) :
          ∑ a ∈ (Finset.univ : Finset (Label B)).filter
            (fun a => f a = if s then (1 : ℂ) else -1), g a =
          ∑ a : {a : Label B // f a = if s then (1 : ℂ) else -1}, g a.1 := by
        exact Finset.sum_subtype _
          (fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) g
      have hInner : ∀ i : Label B,
          ∑ j : Label B, mediatorMatrix ctx H z i j * v j =
          ∑ j : {j : Label B // f j = if s then (1 : ℂ) else -1},
            mediatorMatrix ctx H z i j.1 * v j.1 := by
        intro i
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Label B))
          (fun j => f j = if s then (1 : ℂ) else -1)]
        have hZ : ∑ j ∈ (Finset.univ : Finset (Label B)).filter
            (fun j => ¬ f j = if s then (1 : ℂ) else -1),
            mediatorMatrix ctx H z i j * v j = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [hSupp j (Finset.mem_filter.mp hj).2, mul_zero]
        rw [hZ, add_zero]
        exact hSub (fun j => mediatorMatrix ctx H z i j * v j)
      simp_rw [hInner]
      exact hSub (fun i => star (v i) * ∑ j : {j : Label B // f j = if s then (1 : ℂ) else -1},
        mediatorMatrix ctx H z i j.1 * v j.1)
    rw [hQuadEq]
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hMyS z)).2 vS
  have hEvNN : 0 ≤ ev k := hρ.eigenvalues_nonneg k
  have hCast : ((ev k : ℝ) : ℂ) • terminalPT ctx (Matrix.vecMulVec v (star v)) =
      (ev k : ℝ) • terminalPT ctx (Matrix.vecMulVec v (star v)) := rfl
  rw [hCast]
  exact hRank1.smul hEvNN

/-- All-bus sign-sector PPT return: if `M_z` restricted to both `+1` and `-1` sign sectors
of the reached comparison `f` is PSD for every `z : Path → ℂ`, then `Φ(ρ) ⪰ 0` for every
PSD mediator density `ρ ⪰ 0`. -/
theorem ctx_strict_terminal_full_cone_ppt_of_sign_sector_My_psd (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hMySign : ∀ (s : Bool) (z : Path → ℂ),
      (mediatorMatrixSignSector ctx H f s z).PosSemidef)
    (ρ : BusMat B) (hρ : ρ.PosSemidef) :
    (terminalPT ctx ρ).PosSemidef := by
  rw [ctx_terminalPT_pinch_sign_sectors ctx K f hf hK hComm hSq hCompare ρ]
  exact (ctx_strict_terminal_ppt_on_sign_sector ctx H hH hd hn hk f true (hMySign true) ρ hρ).add
    (ctx_strict_terminal_ppt_on_sign_sector ctx H hH hd hn hk f false (hMySign false) ρ hρ)

end PinchingAndSignSectors

/-! ### Section 2: Skew-Hermitian Block-Matrix Gram Congruence Law -/

section SkewGramLaw

/-- `8 × 8` skew-Hermitian block-Gram matrix
`[[A_i, C + Z], [C - Z, A_j]]` on `Path ⊕ Path`. -/
def skewGramBlock (A_i A_j C Z : Matter) : CMatrix (Path ⊕ Path) (Path ⊕ Path) :=
  Matrix.fromBlocks A_i (C + Z) (C - Z) A_j

theorem skewGramBlock_isHermitian {A_i A_j C Z : Matter}
    (hAi : A_i.IsHermitian) (hAj : A_j.IsHermitian) (hC : C.IsHermitian)
    (hZ : Zᴴ = -Z) : (skewGramBlock A_i A_j C Z).IsHermitian := by
  rw [Matrix.IsHermitian]
  dsimp only [skewGramBlock]
  rw [Matrix.fromBlocks_conjTranspose, hAi.eq, hAj.eq, Matrix.conjTranspose_add,
    Matrix.conjTranspose_sub, hC.eq, hZ]
  simp only [sub_eq_add_neg, neg_neg]

/-- Independent congruence law: if the skew-Hermitian block-Gram matrix
`[[A_i, C + Z], [C - Z, A_j]]` is PSD, then `A_j ⪰ 0` and
the real quadratic pencil `A_i + 2 t C + t^2 A_j ⪰ 0` for EVERY `t : ℝ`. -/
theorem pencil_posSemidef_of_skewGram {A_i A_j C Z : Matter}
    (hAi : A_i.IsHermitian) (hAj : A_j.IsHermitian) (hC : C.IsHermitian)
    (hGram : (skewGramBlock A_i A_j C Z).PosSemidef) :
    A_j.PosSemidef ∧
      ∀ t : ℝ, (A_i + ((2 * t : ℝ) : ℂ) • C + ((t ^ 2 : ℝ) : ℂ) • A_j).PosSemidef := by
  have hQ := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hGram).2
  have hBlockEval (u v : Path → ℂ) :
      star (Sum.elim u v) ⬝ᵥ (skewGramBlock A_i A_j C Z).mulVec (Sum.elim u v) =
        star u ⬝ᵥ A_i.mulVec u + star u ⬝ᵥ (C + Z).mulVec v +
        star v ⬝ᵥ (C - Z).mulVec u + star v ⬝ᵥ A_j.mulVec v := by
    simp only [skewGramBlock, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Pi.star_apply,
      mul_add, Finset.sum_add_distrib]
    ring
  refine ⟨?_, fun t => ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hAj, fun z => ?_⟩
    have h0 := hQ (Sum.elim 0 z)
    rw [hBlockEval] at h0
    simpa using h0
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    have hPherm : (A_i + ((2 * t : ℝ) : ℂ) • C + ((t ^ 2 : ℝ) : ℂ) • A_j).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_add,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hAi.eq, hC.eq, hAj.eq]
      simp
    refine ⟨hPherm, fun z => ?_⟩
    have ht := hQ (Sum.elim z ((t : ℂ) • z))
    rw [hBlockEval] at ht
    have hEq : star z ⬝ᵥ A_i.mulVec z + star z ⬝ᵥ (C + Z).mulVec ((t : ℂ) • z) +
        star ((t : ℂ) • z) ⬝ᵥ (C - Z).mulVec z + star ((t : ℂ) • z) ⬝ᵥ A_j.mulVec ((t : ℂ) • z) =
        star z ⬝ᵥ (A_i + ((2 * t : ℝ) : ℂ) • C + ((t ^ 2 : ℝ) : ℂ) • A_j).mulVec z := by
      have hStarT : star ((t : ℂ) • z) = (t : ℂ) • star z := by
        ext p; simp
      rw [hStarT, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.sub_mulVec,
        dotProduct_smul, smul_eq_mul, dotProduct_add, smul_dotProduct, smul_eq_mul,
        dotProduct_sub, smul_dotProduct, smul_eq_mul, dotProduct_smul, smul_eq_mul,
        Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
        Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul]
      push_cast
      ring
    rw [hEq] at ht
    exact ht

private theorem hermitian_quadForm_eq_re {ι : Type*} [Fintype ι] {M : CMatrix ι ι}
    (hM : M.IsHermitian) (z : ι → ℂ) :
    star z ⬝ᵥ M.mulVec z = ((star z ⬝ᵥ M.mulVec z).re : ℂ) := by
  have hStar : star (star z ⬝ᵥ M.mulVec z) = star z ⬝ᵥ M.mulVec z := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : star (M j i) = M i j := congrFun (congrFun hM.eq i) j
    rw [hij]
    ring
  have hIm : (star z ⬝ᵥ M.mulVec z).im = 0 := by
    have hConj := congrArg Complex.im hStar
    simp only [Complex.star_def, Complex.conj_im] at hConj
    linarith
  exact Complex.ext rfl (by simp [hIm])

private theorem real_quadForm_ge_of_pencil {A_i A_j C : Matter}
    (hAi : A_i.IsHermitian) (hAj : A_j.IsHermitian) (hC : C.IsHermitian)
    (hAjPsd : A_j.PosSemidef)
    (hPen : ∀ t : ℝ, (A_i + ((2 * t : ℝ) : ℂ) • C + ((t ^ 2 : ℝ) : ℂ) • A_j).PosSemidef)
    (z : Path → ℂ) (u v : ℂ) (hVal : ℂ) (b : ℝ)
    (hb : (star z ⬝ᵥ C.mulVec z).re = ‖hVal‖ * b) :
    0 ≤ ‖u‖ ^ 2 * (star z ⬝ᵥ A_i.mulVec z).re +
      2 * (star u * v * hVal).re * b +
      ‖v‖ ^ 2 * (star z ⬝ᵥ A_j.mulVec z).re := by
  set di : ℝ := (star z ⬝ᵥ A_i.mulVec z).re
  set dj : ℝ := (star z ⬝ᵥ A_j.mulVec z).re
  set cRe : ℝ := (star z ⬝ᵥ C.mulVec z).re
  have hdj_nn : 0 ≤ dj := by
    have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hAjPsd).2 z
    rw [hermitian_quadForm_eq_re hAj z, Complex.zero_le_real] at h0
    exact h0
  have hPenRe (t : ℝ) : 0 ≤ di + 2 * t * cRe + t ^ 2 * dj := by
    have ht := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hPen t)).2 z
    have hExpand : star z ⬝ᵥ (A_i + ((2 * t : ℝ) : ℂ) • C + ((t ^ 2 : ℝ) : ℂ) • A_j).mulVec z =
        ((di + 2 * t * cRe + t ^ 2 * dj : ℝ) : ℂ) := by
      rw [Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
        Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul,
        hermitian_quadForm_eq_re hAi z, hermitian_quadForm_eq_re hC z,
        hermitian_quadForm_eq_re hAj z]
      push_cast
      ring
    rw [hExpand, Complex.zero_le_real] at ht
    exact ht
  have hReBound : -(‖u‖ * ‖v‖ * ‖hVal‖ * |b|) ≤ (star u * v * hVal).re * b := by
    have h1 : |(star u * v * hVal).re| ≤ ‖star u * v * hVal‖ := Complex.abs_re_le_norm _
    have h2 : ‖star u * v * hVal‖ = ‖u‖ * ‖v‖ * ‖hVal‖ := by
      simp
    rw [h2] at h1
    have h3 : |(star u * v * hVal).re * b| ≤ ‖u‖ * ‖v‖ * ‖hVal‖ * |b| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg b)
    exact neg_le_of_abs_le h3
  by_cases hu : ‖u‖ = 0
  · have hu0 : u = 0 := norm_eq_zero.mp hu
    subst hu0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      star_zero, Complex.zero_re, mul_zero, add_zero, zero_add]
    exact mul_nonneg (sq_nonneg _) hdj_nn
  · have huPos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
    let s : ℝ := if 0 ≤ b then -1 else 1
    have hs_mul : s * b = -|b| := by
      dsimp only [s]
      split_ifs with hbp
      · rw [abs_of_nonneg hbp]; ring
      · rw [abs_of_neg (lt_of_not_ge hbp)]; ring
    have hs_sq : s ^ 2 = 1 := by
      dsimp only [s]
      split_ifs <;> norm_num
    let t : ℝ := s * (‖v‖ / ‖u‖)
    have hEval := mul_nonneg (sq_nonneg ‖u‖) (hPenRe t)
    have hLHS : ‖u‖ ^ 2 * (di + 2 * t * cRe + t ^ 2 * dj) =
        ‖u‖ ^ 2 * di - 2 * (‖u‖ * ‖v‖ * ‖hVal‖ * |b|) + ‖v‖ ^ 2 * dj := by
      have huNe : ‖u‖ ≠ 0 := ne_of_gt huPos
      rw [hb]
      calc
        ‖u‖ ^ 2 * (di + 2 * (s * (‖v‖ / ‖u‖)) * (‖hVal‖ * b) + (s * (‖v‖ / ‖u‖)) ^ 2 * dj)
            = ‖u‖ ^ 2 * di + 2 * ‖u‖ * ‖v‖ * ‖hVal‖ * (s * b) + s ^ 2 * ‖v‖ ^ 2 * dj := by
              field_simp [huNe]
        _ = ‖u‖ ^ 2 * di - 2 * (‖u‖ * ‖v‖ * ‖hVal‖ * |b|) + ‖v‖ ^ 2 * dj := by
              rw [hs_mul, hs_sq]; ring
    linarith

/-- On any two-label sign sector `{i, j}` (`i ≠ j`), an `8 × 8` skew-Hermitian block-Gram
PSD certificate `[[A_i, C_{ij} + Z], [C_{ij} - Z, A_j]] ⪰ 0` implies PSD of the
sign-sector restriction `mediatorMatrixSignSector ctx H f s z` for EVERY `z : Path → ℂ`,
handling arbitrary complex phases of `H i j`. -/
theorem twoLabel_mediatorMatrix_posSemidef_of_skewGram {B : Type} [Fintype B] [DecidableEq B]
    [Nonempty B] (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ k, H k k = 0)
    (f : Label B → ℂ) (s : Bool) (i j : Label B) (hij : i ≠ j)
    (hSector : ∀ k : Label B, f k = (if s then (1 : ℂ) else -1) ↔ k = i ∨ k = j)
    (Z : Matter)
    (hGram : (skewGramBlock
      (terminalPT ctx (Matrix.single i i 1))
      (terminalPT ctx (Matrix.single j j 1))
      ((‖H i j‖ : ℝ) • terminalPT ctx ((H * H).trace⁻¹ • H))
      Z).PosSemidef)
    (z : Path → ℂ) :
    (mediatorMatrixSignSector ctx H f s z).PosSemidef := by
  let Ai : Matter := terminalPT ctx (Matrix.single i i 1)
  let Aj : Matter := terminalPT ctx (Matrix.single j j 1)
  let Bmat : Matter := terminalPT ctx ((H * H).trace⁻¹ • H)
  let C : Matter := (‖H i j‖ : ℝ) • Bmat
  have hSingleHerm (k : Label B) : (Matrix.single k k (1 : ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian]
    ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
    by_cases h : k = b ∧ k = a
    · simp [h.1]
    · have h' : ¬ (k = a ∧ k = b) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
      simp [h, h']
  have hTrReal : star (H * H).trace = (H * H).trace := by
    have hMul : (H * H).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hH.eq]
    rw [← Matrix.trace_conjTranspose, hMul.eq]
  have hInvReal : star (H * H).trace⁻¹ = (H * H).trace⁻¹ := by
    rw [star_inv₀, hTrReal]
  have hBmatHerm : Bmat.IsHermitian := by
    apply terminalPT_isHermitian' ctx
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hInvReal, hH.eq]
  have hAiHerm : Ai.IsHermitian := terminalPT_isHermitian' ctx (hSingleHerm i)
  have hAjHerm : Aj.IsHermitian := terminalPT_isHermitian' ctx (hSingleHerm j)
  have hCHerm : C.IsHermitian := by
    rw [Matrix.IsHermitian]
    change (((‖H i j‖ : ℝ) : ℂ) • Bmat)ᴴ = ((‖H i j‖ : ℝ) : ℂ) • Bmat
    rw [Matrix.conjTranspose_smul, hBmatHerm.eq]
    simp
  obtain ⟨hAjPsd, hPen⟩ := pencil_posSemidef_of_skewGram hAiHerm hAjHerm hCHerm hGram
  have hMzherm : (mediatorMatrixSignSector ctx H f s z).IsHermitian := by
    have hM := mediatorMatrix_isHermitian ctx H hH z
    rw [Matrix.IsHermitian]
    ext a b
    exact congrFun (congrFun hM.eq a.1) b.1
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hMzherm, fun x => ?_⟩
  have hiS : f i = if s then (1 : ℂ) else -1 := (hSector i).mpr (Or.inl rfl)
  have hjS : f j = if s then (1 : ℂ) else -1 := (hSector j).mpr (Or.inr rfl)
  let si : {k : Label B // f k = if s then (1 : ℂ) else -1} := ⟨i, hiS⟩
  let sj : {k : Label B // f k = if s then (1 : ℂ) else -1} := ⟨j, hjS⟩
  have hsij : si ≠ sj := fun h => hij (congrArg Subtype.val h)
  have hUnivPair : (Finset.univ : Finset {k : Label B // f k = if s then (1 : ℂ) else -1}) =
      {si, sj} := by
    ext ⟨k, hk⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, si, sj,
      Subtype.mk.injEq]
    exact (hSector k).mp hk
  have hQuadExpand :
      star x ⬝ᵥ (mediatorMatrixSignSector ctx H f s z).mulVec x =
        (((‖x si‖ ^ 2 * (star z ⬝ᵥ Ai.mulVec z).re +
          2 * (star (x si) * x sj * H i j).re * (star z ⬝ᵥ Bmat.mulVec z).re +
          ‖x sj‖ ^ 2 * (star z ⬝ᵥ Aj.mulVec z).re : ℝ) : ℂ)) := by
    have hLHS : star x ⬝ᵥ (mediatorMatrixSignSector ctx H f s z).mulVec x =
        star (x si) * (mediatorMatrixSignSector ctx H f s z si si * x si +
          mediatorMatrixSignSector ctx H f s z si sj * x sj) +
        star (x sj) * (mediatorMatrixSignSector ctx H f s z sj si * x si +
          mediatorMatrixSignSector ctx H f s z sj sj * x sj) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, hUnivPair]
      rw [Finset.sum_pair hsij, Finset.sum_pair hsij, Finset.sum_pair hsij]
    rw [hLHS]
    have hMii : mediatorMatrixSignSector ctx H f s z si si = star z ⬝ᵥ Ai.mulVec z := by
      simp [mediatorMatrixSignSector, mediatorMatrix, si, Ai, hd i]
    have hMjj : mediatorMatrixSignSector ctx H f s z sj sj = star z ⬝ᵥ Aj.mulVec z := by
      simp [mediatorMatrixSignSector, mediatorMatrix, sj, Aj, hd j]
    have hMij : mediatorMatrixSignSector ctx H f s z si sj =
        (star z ⬝ᵥ Bmat.mulVec z) * H i j := by
      simp [mediatorMatrixSignSector, mediatorMatrix, si, sj, Bmat, hij]
    have hMji : mediatorMatrixSignSector ctx H f s z sj si =
        (star z ⬝ᵥ Bmat.mulVec z) * star (H i j) := by
      have hHji : H j i = star (H i j) := (congrFun (congrFun hH.eq j) i).symm
      simp [mediatorMatrixSignSector, mediatorMatrix, si, sj, Bmat, Ne.symm hij, hHji]
    rw [hMii, hMjj, hMij, hMji,
      hermitian_quadForm_eq_re hAiHerm z, hermitian_quadForm_eq_re hAjHerm z,
      hermitian_quadForm_eq_re hBmatHerm z]
    have hNormSq (w : ℂ) : star w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hTwoRe (w : ℂ) : w + star w = ((2 * w.re : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.add_conj]
    have hCross : star (x si) * (x sj * H i j) + star (x sj) * (x si * star (H i j)) =
        ((2 * (star (x si) * x sj * H i j).re : ℝ) : ℂ) := by
      have hConj : star (star (x si) * x sj * H i j) = star (x sj) * (x si * star (H i j)) := by
        simp only [star_mul', star_star]; ring
      rw [← hConj, show star (x si) * (x sj * H i j) = star (x si) * x sj * H i j by ring]
      exact hTwoRe _
    calc
      star (x si) * (((star z ⬝ᵥ Ai.mulVec z).re : ℂ) * x si +
          ((star z ⬝ᵥ Bmat.mulVec z).re : ℂ) * H i j * x sj) +
        star (x sj) * (((star z ⬝ᵥ Bmat.mulVec z).re : ℂ) * star (H i j) * x si +
          ((star z ⬝ᵥ Aj.mulVec z).re : ℂ) * x sj)
          = (star (x si) * x si) * ((star z ⬝ᵥ Ai.mulVec z).re : ℂ) +
            (star (x si) * (x sj * H i j) + star (x sj) * (x si * star (H i j))) *
              ((star z ⬝ᵥ Bmat.mulVec z).re : ℂ) +
            (star (x sj) * x sj) * ((star z ⬝ᵥ Aj.mulVec z).re : ℂ) := by ring
      _ = ((‖x si‖ ^ 2 : ℝ) : ℂ) * ((star z ⬝ᵥ Ai.mulVec z).re : ℂ) +
            ((2 * (star (x si) * x sj * H i j).re : ℝ) : ℂ) * ((star z ⬝ᵥ Bmat.mulVec z).re : ℂ) +
            ((‖x sj‖ ^ 2 : ℝ) : ℂ) * ((star z ⬝ᵥ Aj.mulVec z).re : ℂ) := by
            rw [hNormSq, hNormSq, hCross]
      _ = _ := by push_cast; simp only [Complex.ofReal_re]
  rw [hQuadExpand, Complex.zero_le_real]
  have hbEq : (star z ⬝ᵥ C.mulVec z).re = ‖H i j‖ * (star z ⬝ᵥ Bmat.mulVec z).re := by
    have hCmul : star z ⬝ᵥ C.mulVec z = ((‖H i j‖ : ℝ) : ℂ) * (star z ⬝ᵥ Bmat.mulVec z) := by
      change star z ⬝ᵥ (((‖H i j‖ : ℝ) : ℂ) • Bmat).mulVec z = _
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hCmul, Complex.re_ofReal_mul]
  exact real_quadForm_ge_of_pencil hAiHerm hAjHerm hCHerm hAjPsd hPen z (x si) (x sj)
    (H i j) (star z ⬝ᵥ Bmat.mulVec z).re hbEq

end SkewGramLaw

/-! ### Section 3: Native All-Bus & Two-Bus Threshold Returns -/

section NativeReturns

private theorem native_terminalMatter_eq_of_shared
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest)
    (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest))
    (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word) :
    terminalMatter ctx (m.point.mediator.reindex e).matrix =
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix := by
  obtain ⟨rest', hrest', e', ctx', _, hOrder', hω', _, _, hT', hOut'⟩ :=
    quantum_model_to_context_with_native_layout kappa m hB hG hBg
  letI : Nonempty (Fin rest') := shared_nonempty_fin hrest'
  have hSharedEq := hOrder.symm.trans hOrder'
  cases hSharedEq
  have hωEq : ctx.ω = ctx'.ω := hω.trans hω'.symm
  have hTEq : ctx.T = ctx'.T := hT.trans hT'.symm
  show partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx.Tᴴ) = _
  rw [hωEq, hTEq]
  exact hOut'

/-- All-bus (`Fin rest`) native threshold return via sign-sector-pinched mediator matrices:
for any finite nonempty `Fin rest`, if `M_z` restricted to both `+1` and `-1` sign sectors
of the reached comparison `f` is PSD for every `z : Path → ℂ`, then the literal native model
cannot pass the GIE threshold. -/
theorem quantum_strict_b2_r1_1c_all_bus_not_gie_of_sign_sector_My_psd
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest)
    (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest))
    (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : BusMat (Fin rest)) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hMySign : ∀ (K : Matter) (f : Label (Fin rest) → ℂ),
      (∀ i, f i = 1 ∨ f i = -1) → (∀ b, f (0, b) = -f (1, b)) →
      K.IsHermitian → Commute K ctx.ω.matrix → K * K * ctx.ω.matrix = ctx.ω.matrix →
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
        (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
      ∀ (s : Bool) (z : Path → ℂ), (mediatorMatrixSignSector ctx H f s z).PosSemidef) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨K, f, hf, hOpp, hK, hComm, hSq, hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hB hG hBg e hOrder ctx hω hT
  have hOut := native_terminalMatter_eq_of_shared kappa m hB hG hBg e hOrder ctx hω hT
  apply HeadlineShadowGDecision.not_gie_of_ppt m
  rw [← hOut]
  exact ctx_strict_terminal_full_cone_ppt_of_sign_sector_My_psd ctx H hH hd hn hk
    K f hf hK hComm hSq hCompare (hMySign K f hf hOpp hK hComm hSq hCompare)
    (m.point.mediator.reindex e).matrix (m.point.mediator.reindex e).positive

/-- On `Fin 2`, every sign function `f : Qubit × Fin 2 → ℂ` taking values in `{1, -1}`
with `f (0, b) = -f (1, b)` splits the 4 mediator labels into two exact 2-label sectors. -/
theorem two_bus_sign_sector_pair (f : Label (Fin 2) → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b : Fin 2, f (0, b) = -f (1, b)) (s : Bool) :
    ∃ (i j : Label (Fin 2)), i ≠ j ∧
      ∀ k : Label (Fin 2), f k = (if s then (1 : ℂ) else -1) ↔ k = i ∨ k = j := by
  have hOpp0 := hOpp 0
  have hOpp1 := hOpp 1
  have h10 : f (1, 0) = -f (0, 0) := by rw [hOpp0, neg_neg]
  have h11 : f (1, 1) = -f (0, 1) := by rw [hOpp1, neg_neg]
  have hNe : (1 : ℂ) ≠ -1 := by norm_num
  rcases hf (0, 0) with h00 | h00 <;> rcases hf (0, 1) with h01 | h01 <;> cases s
  · refine ⟨(1, 0), (1, 1), by decide, fun ⟨a, b⟩ => ?_⟩
    fin_cases a <;> fin_cases b <;> simp [h00, h01, h10, h11, hNe]
  · refine ⟨(0, 0), (0, 1), by decide, fun ⟨a, b⟩ => ?_⟩
    fin_cases a <;> fin_cases b <;> simp [h00, h01, h10, h11, hNe.symm]
  · refine ⟨(1, 0), (0, 1), by decide, fun ⟨a, b⟩ => ?_⟩
    fin_cases a <;> fin_cases b <;> simp [h00, h01, h10, h11, hNe]
  · refine ⟨(0, 0), (1, 1), by decide, fun ⟨a, b⟩ => ?_⟩
    fin_cases a <;> fin_cases b <;> simp [h00, h01, h10, h11, hNe.symm]
  · refine ⟨(0, 0), (1, 1), by decide, fun ⟨a, b⟩ => ?_⟩
    fin_cases a <;> fin_cases b <;> simp [h00, h01, h10, h11, hNe]
  · refine ⟨(1, 0), (0, 1), by decide, fun ⟨a, b⟩ => ?_⟩
    fin_cases a <;> fin_cases b <;> simp [h00, h01, h10, h11, hNe.symm]
  · refine ⟨(0, 0), (0, 1), by decide, fun ⟨a, b⟩ => ?_⟩
    fin_cases a <;> fin_cases b <;> simp [h00, h01, h10, h11, hNe]
  · refine ⟨(1, 0), (1, 1), by decide, fun ⟨a, b⟩ => ?_⟩
    fin_cases a <;> fin_cases b <;> simp [h00, h01, h10, h11, hNe.symm]

/-- Two-bus (`Fin 2`) native threshold return via skew-Hermitian block-Gram certificates:
with no spectral, alphabet, or reflection restriction, if each of the two reached
sign-sector pairs `{i, j}` admits a skew-Hermitian `Z_{ij}` making
`[[A_i, C_{ij} + Z_{ij}], [C_{ij} - Z_{ij}, A_j]] ⪰ 0`, then the literal two-bus
native quantum model cannot pass the GIE threshold. -/
theorem quantum_strict_b2_r1_1c_two_bus_not_gie_of_skewGram
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin 2)
    (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext (Fin 2))
    (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : BusMat (Fin 2)) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSkewGram : ∀ (K : Matter) (f : Label (Fin 2) → ℂ),
      (∀ i, f i = 1 ∨ f i = -1) → (∀ b, f (0, b) = -f (1, b)) →
      K.IsHermitian → Commute K ctx.ω.matrix → K * K * ctx.ω.matrix = ctx.ω.matrix →
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin 2))) =
        (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
      ∀ (i j : Label (Fin 2)), i ≠ j → f i = f j →
        ∃ Z : Matter, Zᴴ = -Z ∧
          (skewGramBlock
            (terminalPT ctx (Matrix.single i i 1))
            (terminalPT ctx (Matrix.single j j 1))
            ((‖H i j‖ : ℝ) • terminalPT ctx ((H * H).trace⁻¹ • H))
            Z).PosSemidef) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine quantum_strict_b2_r1_1c_all_bus_not_gie_of_sign_sector_My_psd
    kappa m hB hG hBg e hOrder ctx hω hT H hH hd hn hk ?_
  intro K f hf hOpp hK hComm hSq hCompare s z
  obtain ⟨i, j, hij, hSector⟩ := two_bus_sign_sector_pair f hf hOpp s
  have hfij : f i = f j := by
    rw [(hSector i).mpr (Or.inl rfl), (hSector j).mpr (Or.inr rfl)]
  obtain ⟨Z, _, hGram⟩ := hSkewGram K f hf hOpp hK hComm hSq hCompare i j hij hfij
  exact twoLabel_mediatorMatrix_posSemidef_of_skewGram ctx H hH hd f s i j hij hSector Z hGram z

end NativeReturns

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedSignGram

-- Single-pass shared-state CollectAxioms audit
open Lean in
run_cmd do
  let env ← getEnv
  let prefixStr := "SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedSignGram."
  let mut checked : Nat := 0
  let mut state : CollectAxioms.State := {}
  for (n, _) in env.constants.map₂.toList do
    let s := n.toString
    if s.startsWith prefixStr && !s.containsSubstr "._" then
      let (_, st') := (CollectAxioms.collect n).run env state
      state := st'
      checked := checked + 1
  let allowed : List Name := [`propext, `Quot.sound, `Classical.choice]
  let axs := state.axioms.toList
  let extra := axs.filter (fun a => !allowed.contains a)
  IO.println s!"CHECKED={checked} AXIOMS={axs} EXTRA={extra}"
  if !extra.isEmpty then
    throwError s!"Unexpected axioms {extra}"
