import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents

/-!
Pure component frames and their return through the native local word.

A common null matter probe produces a basis of orthogonal mediator rows.
In that basis each normalized matter slice differs from a multiple of one
matrix by a diagonal. The Gram equations make the diagonal differences
constant along the component and make a scalar shift of the reference
matrix normal. Its Hermitian part gives a common eigenbasis. At each
local step, projection onto a new mediator ray recovers a matter factor
with the unchanged spectator from a previous product column.

Exact fixed-prefix controls use the matter coordinates `|00⟩, |11⟩` and
component row matrices `(e_i, S_i) / sqrt(1 + k)`, with `S² = k I`.
For the triangle take `S = J - (3/2) I` and for the signed four-cycle take
edge weights `1, 1, 1, -1` and zero diagonal. The reference matter
matrix has rank two in both cases. The eigenvectors of `S` give
matter rays proportional to `|00⟩ + λ |11⟩` with nonzero `λ`.
The local-prefix argument supplies the additional productness invariant.
-/


noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical InnerProductSpace

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGQuantumContext HeadlineShadowGDecision HeadlineShadowGQFTExclusion
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2Ge3Closure HeadlineShadowGQuantumB2Ge3ZeroWrapper
open HeadlineShadowGQuantumB2NativeComponents

open private pureInputColumn pureOutputRows_ne_zero pureOutputRows_gram pureMatUnit_conjugation
  pureOutputRows_gram_phase null_gram_rows rowCoordinate_dotProduct
  vecMulVec_ne_zero_of_density nativeProductVector liftA_product_action liftB_product_action
  nativeMatterReadoutLinear nativeMatterReadout_mix pure_component_rowSpace_finrank
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private localCircuit_mem_ctx from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Closure

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private theorem normal_of_diagonal_gram {C : Type*} [Fintype C] [DecidableEq C]
    (A : CMatrix C C) (hAbs : ∀ i j, i ≠ j → A i j = star (A j i))
    (hGram : ∀ i j, i ≠ j → (A * Aᴴ) i j = 0) :
    A * Aᴴ = Aᴴ * A := by
  let P := A * Aᴴ
  let Q := Aᴴ * A
  have hP : P.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self _
  have hQ : Q.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self _
  have hd (i : C) : P i i = Q i i := by
    simp only [P, Q, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst j
      ring
    · rw [hAbs i j h, star_star]
  have hpq : (P * Q).trace = (P * P).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst j
      rw [hd]
    · rw [show P i j = 0 from hGram i j h, zero_mul, zero_mul]
  have hsq : (P * P).trace = (Q * Q).trace := by
    change (A * Aᴴ * (A * Aᴴ)).trace = (Aᴴ * A * (Aᴴ * A)).trace
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm A]
    simp only [Matrix.mul_assoc]
  have he : ((P - Q)ᴴ * (P - Q)).trace = 0 := by
    rw [Matrix.conjTranspose_sub, hP.eq, hQ.eq, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_mul_comm Q P, ← hsq, hpq]
    simp
  exact sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp he)

private theorem diagonalization_of_normal_rows {C : Type*} [Fintype C] [DecidableEq C]
    (K : CMatrix C C) (hK : K.IsHermitian)
    (hConn : ∀ d : C → ℂ, (∀ i j, i ≠ j → K i j ≠ 0 → d i = d j) → ∀ i j, d i = d j)
    (S : Path → CMatrix C C) (G : CMatrix Path Path) (hG : G.IsHermitian)
    (g : Path → ℂ)
    (hS : ∀ p i j, i ≠ j → S p i j = g p * K i j)
    (hGram : ∀ p q i j, i ≠ j → (S p * (S q)ᴴ) i j = G p q * K i j) :
    ∃ U : CMatrix C C, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∃ u : C → Path → ℂ, ∀ p, S p = U * Matrix.diagonal (fun j => u j p) * Uᴴ := by
  by_cases hg : g = 0
  · refine ⟨1, by simp, by simp, fun i p => S p i i, ?_⟩
    intro p
    simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · rw [Matrix.diagonal_apply_ne _ hij, hS p i j hij, hg, Pi.zero_apply, zero_mul]
  obtain ⟨t, ht⟩ : ∃ p, g p ≠ 0 := by
    by_contra! h
    exact hg (funext h)
  let A := (g t)⁻¹ • S t
  have ha (i j : C) (hij : i ≠ j) : A i j = K i j := by
    simp [A, Matrix.smul_apply, hS t i j hij, ht]
  have hkk (i j : C) : star (K j i) = K i j := congrFun (congrFun hK.eq i) j
  let z : ℂ := ((g t * star (g t))⁻¹) * G t t
  have hz : star z = z := by
    have he : star (G t t) = G t t := congrFun (congrFun hG.eq t) t
    simp [z, star_mul', he, mul_comm]
  have hAA (i j : C) (hij : i ≠ j) : (A * Aᴴ) i j = z * K i j := by
    simp [A, Matrix.conjTranspose_smul, Matrix.smul_apply,
      smul_eq_mul, hGram t t i j hij, z, mul_assoc, mul_left_comm]
  let A₀ := A - (z / 2) • (1 : CMatrix C C)
  have ha₀ (i j : C) (hij : i ≠ j) : A₀ i j = K i j := by
    simp [A₀, ha i j hij, Matrix.one_apply_ne hij]
  have hg₀ (i j : C) (hij : i ≠ j) : (A₀ * A₀ᴴ) i j = 0 := by
    simp only [A₀, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_ne hij, mul_zero, sub_zero, Matrix.conjTranspose_apply,
      hAA i j hij, ha i j hij, ha j i hij.symm, hkk, star_div₀, hz, show star (2 : ℂ) = 2 by norm_num]
    ring
  have hn := normal_of_diagonal_gram A₀
    (fun i j hij => by rw [ha₀ i j hij, ha₀ j i hij.symm, hkk]) hg₀
  let d (i : C) := A₀ i i - star (A₀ i i)
  have hd : A₀ - A₀ᴴ = Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [d]
    · simp [ha₀ i j hij, ha₀ j i (Ne.symm hij), hkk, hij]
  have hdc : ∀ i j, d i = d j := by
    apply hConn
    intro i j hij hne
    have h : (Matrix.diagonal d) * A₀ = A₀ * Matrix.diagonal d := by
      rw [← hd]
      simp only [Matrix.sub_mul, Matrix.mul_sub, hn]
    have he := congrFun (congrFun h i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, ha₀ i j hij] at he
    exact mul_right_cancel₀ hne (he.trans (mul_comm _ _))
  let L := (2 : ℂ)⁻¹ • (A₀ + A₀ᴴ)
  have hL : L.IsHermitian := by
    show Lᴴ = L
    simp [L, add_comm]
  let U : CMatrix C C := hL.eigenvectorUnitary
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self hL.eigenvectorUnitary
  have hu' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hL.eigenvectorUnitary
  have hspec : L = U * Matrix.diagonal (fun i => (hL.eigenvalues i : ℂ)) * Uᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
      using hL.spectral_theorem
  let δ (p : Path) (i : C) := S p i i - g p * A i i
  have hδ (p : Path) : S p - g p • A = Matrix.diagonal (δ p) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [δ]
    · simp [hS p i j hij, ha i j hij, hij]
  have hδedge (p : Path) (i j : C) (hij : i ≠ j) (hne : K i j ≠ 0) :
      δ p i = star (g t)⁻¹ * G p t - g p * z := by
    have he := congrFun (congrFun (congrArg (fun Z : CMatrix C C => Z * Aᴴ) (hδ p)) i) j
    have hs : star (A j i) = K i j := by rw [ha j i hij.symm, hkk]
    have hsa : (S p * Aᴴ) i j = star (g t)⁻¹ * (G p t * K i j) := by
      simp [A, Matrix.conjTranspose_smul, hGram p t i j hij]
    simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.diagonal_mul, Matrix.conjTranspose_apply, hs, hsa, hAA i j hij] at he
    apply mul_right_cancel₀ hne
    linear_combination -he
  have hδc (p : Path) : ∀ i j, δ p i = δ p j := by
    apply hConn
    intro i j hij hne
    have hrev : K j i ≠ 0 := fun h => hne ((hkk i j).symm.trans (by rw [h, star_zero]))
    exact (hδedge p i j hij hne).trans (hδedge p j i hij.symm hrev).symm
  have hA : A = L + (2 : ℂ)⁻¹ • Matrix.diagonal d + (z / 2) • (1 : CMatrix C C) := by
    rw [← hd]
    ext i j
    simp only [L, A₀, Matrix.conjTranspose_sub, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  by_cases hC : Nonempty C
  · let j₀ : C := Classical.choice hC
    have hds : Matrix.diagonal d = d j₀ • (1 : CMatrix C C) := by
      rw [Matrix.smul_one_eq_diagonal]
      congr 1
      exact funext fun i => hdc i j₀
    have hδs (p : Path) : Matrix.diagonal (δ p) = δ p j₀ • (1 : CMatrix C C) := by
      rw [Matrix.smul_one_eq_diagonal]
      congr 1
      exact funext fun i => hδc p i j₀
    let w (p : Path) := g p * ((2 : ℂ)⁻¹ * d j₀ + z / 2) + δ p j₀
    refine ⟨U, hu, hu', fun j p => g p * (hL.eigenvalues j : ℂ) + w p, ?_⟩
    intro p
    have he : S p = g p • L + w p • (1 : CMatrix C C) := by
      have hs := sub_eq_iff_eq_add.mp (hδ p)
      rw [hA, hds, hδs p, smul_add, smul_add, smul_smul, smul_smul, smul_smul] at hs
      rw [hs]
      dsimp only [w]
      rw [mul_add, add_smul, add_smul]
      simp only [L, smul_smul, mul_assoc]
      abel
    rw [he]
    conv_lhs => rw [hspec]
    have hdiag : Matrix.diagonal (fun j => g p * (hL.eigenvalues j : ℂ) + w p) =
        g p • Matrix.diagonal (fun j => (hL.eigenvalues j : ℂ)) +
          w p • (1 : CMatrix C C) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp
      · simp [hij, Matrix.one_apply_ne hij]
    rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hu']
  · exact ⟨1, by simp, by simp, fun _ _ => 0, fun _ =>
      Matrix.ext fun i _ => (hC ⟨i⟩).elim⟩

private theorem component_row_normal_form {C : Type*} [Fintype C] [DecidableEq C]
    (H : CMatrix C C) (hH : H.IsHermitian)
    (hConn : ∀ d : C → ℂ, (∀ i j, i ≠ j → H j i ≠ 0 → d i = d j) → ∀ i j, d i = d j)
    (A : C → CMatrix Path C) (hA : ∀ i, A i ≠ 0)
    (G : CMatrix Path Path) (hG : G.IsHermitian) (hTr : G.trace = 0)
    (hGram : ∀ i j, i ≠ j → A i * (A j)ᴴ = H j i • G) :
    ∃ T L : CMatrix C C, L * T = 1 ∧ ∃ E : CMatrix C C, E * Eᴴ = 1 ∧
      ∃ u : C → Path → ℂ, ∀ p i k, A i p k = ∑ j, T i j * u j p * E j k := by
  obtain ⟨r, hr, hOrth⟩ := null_gram_rows A hA G hG hTr
    (fun i j hij => ⟨_, hGram i j hij⟩)
  let Q : CMatrix C C := fun i => r ᵥ* A i
  let n (i : C) : ℂ := ‖(WithLp.toLp 2 (Q i) : EuclideanSpace ℂ C)‖
  have hn (i : C) : n i ≠ 0 := by
    simp only [n, ne_eq, Complex.ofReal_eq_zero, norm_eq_zero]
    exact fun he => hr i (congrArg WithLp.ofLp he)
  have hnStar (i : C) : star (n i) = n i := by simp [n]
  have hSq (i : C) : Q i ⬝ᵥ star (Q i) = n i ^ 2 := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 (Q i) : EuclideanSpace ℂ C)
    simpa only [n, EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp,
      dotProduct_comm] using h
  let D := Matrix.diagonal n
  let N := Matrix.diagonal fun i => (n i)⁻¹
  have hDN : D * N = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    exact funext fun i => mul_inv_cancel₀ (hn i)
  have hND := mul_eq_one_comm.mp hDN
  have hNh : Nᴴ = N := by simp [N, Matrix.diagonal_conjTranspose, hnStar]
  let R := N * Q
  have hR : R * Rᴴ = 1 := by
    have he : Q * Qᴴ = Matrix.diagonal fun i => n i ^ 2 := by
      ext i j
      change Q i ⬝ᵥ star (Q j) = _
      by_cases hij : i = j
      · subst j
        simpa using hSq i
      · rw [Matrix.diagonal_apply_ne _ hij]
        exact hOrth (Ne.symm hij)
    have hd : Matrix.diagonal (fun i => n i ^ 2) = D * D := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      exact funext fun i => pow_two (n i)
    simp only [R, Matrix.conjTranspose_mul, hNh, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q, he, hd, Matrix.mul_assoc D, hDN, Matrix.mul_one, hND]
  have hR' := mul_eq_one_comm.mp hR
  let M (p : Path) : CMatrix C C := fun i k => A i p k
  let S (p : Path) := N * M p * Rᴴ
  let K : CMatrix C C := fun i j => (n i)⁻¹ * H j i * (n j)⁻¹
  have hK : K.IsHermitian := by
    have he (i j : C) : star (H i j) = H j i := congrFun (congrFun hH.eq j) i
    ext i j
    simp only [Matrix.conjTranspose_apply, K, star_mul', star_inv₀, hnStar, he]
    ring
  let g := G *ᵥ star r
  have hMp (p q : Path) (i j : C) : (M p * (M q)ᴴ) i j = (A i * (A j)ᴴ) p q := rfl
  have hS (p : Path) (i j : C) (hij : i ≠ j) : S p i j = g p * K i j := by
    have he : (M p * Qᴴ) i j = ((A i * (A j)ᴴ) *ᵥ star r) p := by
      rw [← Matrix.mulVec_mulVec]
      change (A i *ᵥ star (r ᵥ* A j)) p = _
      rw [Matrix.star_vecMul]
    have hform : S p = N * (M p * Qᴴ) * N := by
      simp only [S, R, Matrix.conjTranspose_mul, hNh, Matrix.mul_assoc]
    simp only [hform, N, Matrix.mul_diagonal, Matrix.diagonal_mul, he, hGram i j hij,
      Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, g, K]
    ring
  have hSGram (p q : Path) (i j : C) (hij : i ≠ j) :
      (S p * (S q)ᴴ) i j = G p q * K i j := by
    have he : S p * (S q)ᴴ = N * (M p * (M q)ᴴ) * N := by
      simp only [S, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hNh,
        Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Rᴴ, hR', Matrix.one_mul]
    simp only [he, N, Matrix.mul_diagonal, Matrix.diagonal_mul, hMp, hGram i j hij,
      Matrix.smul_apply, smul_eq_mul, K]
    ring
  obtain ⟨U, hU, hU', u, hu⟩ := diagonalization_of_normal_rows K hK
    (fun d hd => hConn d fun i j hij hnz =>
      hd i j hij (mul_ne_zero (mul_ne_zero (inv_ne_zero (hn i)) hnz) (inv_ne_zero (hn j))))
    S G hG g hS hSGram
  let T := D * U
  let L := Uᴴ * N
  let E := Uᴴ * R
  have hL : L * T = 1 := by
    simp only [L, T, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc N, hND, Matrix.one_mul, hU]
  have hE : E * Eᴴ = 1 := by
    simp only [E, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R, hR, Matrix.one_mul, hU]
  refine ⟨T, L, hL, E, hE, u, fun p i k => ?_⟩
  have he : M p = T * Matrix.diagonal (fun j => u j p) * E := by
    have hh : D * S p * R = M p := by
      change D * (N * M p * Rᴴ) * R = M p
      calc
        _ = (D * N) * M p * (Rᴴ * R) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hDN, hR', Matrix.one_mul, Matrix.mul_one]
    conv_lhs => rw [← hh]
    rw [hu]
    simp only [T, E, Matrix.mul_assoc]
  change M p i k = _
  rw [he, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]

private def factoredColumns {C M : Type*} (u : C → Path → ℂ) (E : CMatrix C M) :
    CMatrix (Whole M) C :=
  fun x j => u j x.1 * E j x.2

private def componentColumns (ψ : Path → ℂ)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (c : GraphComp H hH) :
    CMatrix (Whole (Qubit × B)) {i // compOf H hH i = c} :=
  fun x i => pureOutputRows ψ W i.val x.1 x.2

private theorem component_frame_at_word (ctx : QuantumContext B)
    (ψ : Path → ℂ) (hψ : ψ ≠ 0)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (hAnn : ∀ X, (∀ i, X i i = 0) → (H * X).trace = 0 →
      nativeMatterReadout W (Matrix.vecMulVec ψ (star ψ)) X = 0)
    (c : GraphComp H hH) :
    let C := {i // compOf H hH i = c}
    ∃ T L : CMatrix C C, T * L = 1 ∧ ∃ E : CMatrix C (Qubit × B), E * Eᴴ = 1 ∧
      ∃ u : C → Path → ℂ, componentColumns ψ W H hH c = factoredColumns u E * T := by
  intro C
  let R := pureComponentRowSpace ψ W H hH c
  have hr : Module.finrank ℂ R = Fintype.card C :=
    (pure_component_rowSpace_finrank ψ hψ H hH hDiag W (ctx.hG_unit W hW).1 hAnn).1 c
  let ec := (finCongr hr).trans (Fintype.equivFin C).symm
  let e := ((stdOrthonormalBasis ℂ R).reindex ec).repr.symm
  let row (i : C) (p : Path) : pureComponentRowSpace ψ W H hH c :=
    ⟨WithLp.toLp 2 (pureOutputRows ψ W i.val p), Submodule.subset_span ⟨i.val,p,i.property,rfl⟩⟩
  let A (i : C) : CMatrix Path C := fun p => (e.symm (row i p)).ofLp
  have hA (i : C) : A i ≠ 0 := by
    intro h
    apply pureOutputRows_ne_zero ψ hψ W (ctx.hG_unit W hW).1 i.val
    ext p k
    have hp : e.symm (row i p) = 0 := by
      apply WithLp.ofLp_injective 2
      exact congrFun h p
    have hz : row i p = 0 := by
      apply e.symm.injective
      simpa only [map_zero] using hp
    exact congrFun (congrArg (fun x : pureComponentRowSpace ψ W H hH c => x.val.ofLp) hz) k
  obtain ⟨G,hG,hTr,hGram⟩ := pureOutputRows_gram_phase ψ H hH hDiag W (ctx.hG_unit W hW).1 hAnn
  let HC : CMatrix C C := H.submatrix Subtype.val Subtype.val
  have hHC : HC.IsHermitian := hH.submatrix _
  have hAG (i j : C) (hij : i ≠ j) : A i * (A j)ᴴ = HC j i • G := by
    ext p q
    have he := rowCoordinate_dotProduct (pureComponentRowSpace ψ W H hH c) e.symm
      (row j q) (row i p)
    have hf := congrFun (congrFun (hGram i.val j.val (fun h => hij (Subtype.ext h))) p) q
    exact he.trans hf
  have hConn (d : C → ℂ) (hd : ∀ i j, i ≠ j → HC j i ≠ 0 → d i = d j) (i j : C) :
      d i = d j := by
    let f (k : Qubit × B) : ℂ := if hk : compOf H hH k = c then d ⟨k,hk⟩ else 0
    have hStep (x y : Qubit × B) (hxy : graphAdj H x y) : f x = f y := by
      have hComp := (compOf_eq_iff H hH x y).mpr (Relation.ReflTransGen.single hxy)
      by_cases hx : compOf H hH x = c
      · have hy := hComp.symm.trans hx
        simp only [f, dif_pos hx, dif_pos hy]
        exact hd ⟨x,hx⟩ ⟨y,hy⟩
          (fun h => hxy.1 (congrArg Subtype.val h)) (graphAdj_symm H hH hxy).2
      · have hy : compOf H hH y ≠ c := fun he => hx (hComp.trans he)
        simp only [f, dif_neg hx, dif_neg hy]
    have hReachConst : ∀ x y, graphReach H x y → f x = f y := by
      intro x y hReach
      induction hReach with
      | refl => rfl
      | tail _ he ih => exact ih.trans (hStep _ _ he)
    have hReach := (compOf_eq_iff H hH i.val j.val).mp (i.property.trans j.property.symm)
    simpa only [f, dif_pos i.property, dif_pos j.property] using hReachConst _ _ hReach
  obtain ⟨T,L,hL,E,hE,u,hu⟩ := component_row_normal_form HC hHC hConn A hA G hG hTr hAG
  let F : CMatrix C (Qubit × B) := fun j => (e (WithLp.toLp 2 (E j))).val.ofLp
  have hF : F * Fᴴ = 1 := by
    ext i j
    have he := rowCoordinate_dotProduct _ e.symm
      (e (WithLp.toLp 2 (E j))) (e (WithLp.toLp 2 (E i)))
    simp only [LinearIsometryEquiv.symm_apply_apply, WithLp.ofLp_toLp] at he
    exact he.symm.trans (congrFun (congrFun hE i) j)
  refine ⟨Tᵀ,Lᵀ,?_,F,hF,u,?_⟩
  · rw [← Matrix.transpose_mul, hL, Matrix.transpose_one]
  · ext ⟨p,k⟩ i
    have hCoords : e.symm (row i p) = ∑ j : C, (T i j * u j p) • WithLp.toLp 2 (E j) := by
      apply WithLp.ofLp_injective 2
      funext l
      simpa only [A, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, WithLp.ofLp_toLp] using hu p i l
    have hh := congrArg e hCoords
    simp only [LinearIsometryEquiv.apply_symm_apply, map_sum, map_smul] at hh
    have hv := congrFun (congrArg (fun x : pureComponentRowSpace ψ W H hH c => x.val.ofLp) hh) k
    simp only [row, Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hv
    rw [componentColumns, hv, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    change T i j * u j p * F j k = u j p * F j k * T i j
    ring

private theorem project_factoredColumns {C M : Type*} [Fintype C] [DecidableEq C] [Fintype M]
    (u : C → Path → ℂ) (E : CMatrix C M) (hE : E * Eᴴ = 1)
    (R : CMatrix C C) (p : Path) (j i : C) :
    (∑ k, (factoredColumns u E * R) (p,k) i * star (E j k)) = u j p * R j i := by
  have he (l : C) : (∑ k, E l k * star (E j k)) = (1 : CMatrix C C) l j :=
    congrFun (congrFun hE l) j
  simp only [Matrix.mul_apply, Finset.sum_mul, factoredColumns]
  rw [Finset.sum_comm]
  calc
    _ = ∑ l, (u l p * R l i) * ∑ k, E l k * star (E j k) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    _ = _ := by simp only [he, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]

omit [Nonempty B] in
private theorem native_letter_product_step {C : Type*} [Fintype C] [DecidableEq C]
    (l : LocalLetter B) (a b : C → Qubit → ℂ) (E F : CMatrix C (Qubit × B))
    (u : C → Path → ℂ) (hF : F * Fᴴ = 1)
    (R S : CMatrix C C) (hRS : R * S = 1)
    (hStep : l.toMatrix * factoredColumns (fun i p => a i p.1 * b i p.2) E =
      factoredColumns u F * R) :
    ∀ j, ∃ α β : Qubit → ℂ, u j = fun p => α p.1 * β p.2 := by
  intro j
  obtain ⟨i,hi⟩ : ∃ i, R j i ≠ 0 := by
    by_contra! hn
    have h := congrFun (congrFun hRS j) j
    simp [Matrix.mul_apply, hn] at h
  have h (p : Path) :
      (∑ k, (l.toMatrix *ᵥ nativeProductVector (a i) (b i) (E i)) (p,k) * star (F j k)) =
        u j p * R j i := by
    rw [← project_factoredColumns u F hF R p j i, ← hStep]
    rfl
  cases l with
  | siteA V =>
    let χ := V *ᵥ (fun x : Qubit × (Qubit × B) => a i x.1 * E i x.2)
    refine ⟨fun x => (∑ k, χ (x,k) * star (F j k)) / R j i, b i, ?_⟩
    funext ⟨x,y⟩
    have he := h (x,y)
    change (∑ k, (localLiftA V *ᵥ nativeProductVector (a i) (b i) (E i)) ((x,y),k) *
      star (F j k)) = _ at he
    simp only [liftA_product_action] at he
    have hsum : (∑ k, χ (x,k) * star (F j k)) * b i y = u j (x,y) * R j i := by
      rw [Finset.sum_mul, ← he]
      exact Finset.sum_congr rfl fun k _ => by dsimp [χ]; ring
    field_simp [hi]
    linear_combination -hsum
  | siteB V =>
    let χ := V *ᵥ (fun x : Qubit × (Qubit × B) => b i x.1 * E i x.2)
    refine ⟨a i, fun y => (∑ k, χ (y,k) * star (F j k)) / R j i, ?_⟩
    funext ⟨x,y⟩
    have he := h (x,y)
    change (∑ k, (localLiftB V *ᵥ nativeProductVector (a i) (b i) (E i)) ((x,y),k) *
      star (F j k)) = _ at he
    simp only [liftB_product_action] at he
    have hsum : a i x * (∑ k, χ (y,k) * star (F j k)) = u j (x,y) * R j i := by
      rw [Finset.mul_sum, ← he]
      exact Finset.sum_congr rfl fun k _ => by dsimp [χ]; ring
    field_simp [hi]
    linear_combination -hsum

private theorem product_component_prefix (ctx : QuantumContext B)
    (α β : Qubit → ℂ)
    (ψ : Path → ℂ) (hProd : ψ = fun p => α p.1 * β p.2) (hψ : ψ ≠ 0)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hAnn : ∀ W ∈ ctx.G, ∀ X, (∀ i, X i i = 0) → (H * X).trace = 0 →
      nativeMatterReadout W (Matrix.vecMulVec ψ (star ψ)) X = 0)
    (c : GraphComp H hH) (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G) :
    let C := {i // compOf H hH i = c}
    ∃ T L : CMatrix C C, T * L = 1 ∧ ∃ E : CMatrix C (Qubit × B), E * Eᴴ = 1 ∧
      ∃ a b : C → Qubit → ℂ, componentColumns ψ (localCircuit word) H hH c =
        factoredColumns (fun j p => a j p.1 * b j p.2) E * T := by
  intro C
  induction word using List.reverseRecOn with
  | nil =>
    let E : CMatrix C (Qubit × B) := fun i k => if k = i.val then 1 else 0
    refine ⟨1, 1, by simp, E, ?_, fun _ => α, fun _ => β, ?_⟩
    · ext i j
      have hEq : j.val = i.val ↔ i = j := ⟨fun h => (Subtype.ext h).symm,
        fun h => congrArg Subtype.val h.symm⟩
      simp [E, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hEq]
    · rw [Matrix.mul_one]
      ext ⟨p,k⟩ i
      by_cases hk : k = i.val <;>
        simp [componentColumns, factoredColumns, hProd, pureOutputRows, E,
          pureInputColumn, localCircuit, hk]
  | append_singleton pre l ih =>
    obtain ⟨T₀,L₀,h₀,E,_,a,b,hpre⟩ := ih fun k hk => hMem k (List.mem_append_left _ hk)
    let W := localCircuit (pre ++ [l])
    have hLegal : W ∈ ctx.G := localCircuit_mem_ctx ctx _ hMem
    obtain ⟨T,L,hTL,F,hF,u,hW⟩ := component_frame_at_word ctx ψ hψ H hH hDiag W
      hLegal (hAnn W hLegal) c
    have hCols : componentColumns ψ W H hH c =
        l.toMatrix * componentColumns ψ (localCircuit pre) H hH c := by
      ext ⟨p,k⟩ i
      change (W *ᵥ pureInputColumn ψ i.val) (p,k) =
        (l.toMatrix *ᵥ (localCircuit pre *ᵥ pureInputColumn ψ i.val)) (p,k)
      simp only [W, localCircuit_append, localCircuit, Matrix.one_mul, Matrix.mulVec_mulVec]
    let R := T * L₀
    let S := T₀ * L
    have hRS : R * S = 1 := by
      calc
        _ = T * (L₀ * T₀) * L := by simp only [R, S, Matrix.mul_assoc]
        _ = _ := by rw [mul_eq_one_comm.mp h₀, Matrix.mul_one, hTL]
    have hStep : l.toMatrix * factoredColumns (fun i p => a i p.1 * b i p.2) E =
        factoredColumns u F * R := by
      have he := congrArg (fun A : CMatrix (Whole (Qubit × B)) C => A * L₀) (hCols.symm.trans hW)
      rw [hpre] at he
      simpa only [R, Matrix.mul_assoc, h₀, Matrix.mul_one] using he
    choose α' β' hab using native_letter_product_step l a b E F u hF R S hRS hStep
    refine ⟨T,L,hTL,F,hF,α',β',?_⟩
    rw [hW]
    congr 2
    exact funext hab


omit [Nonempty B] in
private theorem component_readout_eq_columns
    (ψ : Path → ℂ)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (c : GraphComp H hH)
    (ρ : CMatrix (Qubit × B) (Qubit × B)) :
    let C := {i // compOf H hH i = c}
    let V := componentColumns ψ W H hH c
    nativeMatterReadout W (Matrix.vecMulVec ψ (star ψ)) (componentBlock (compOf H hH) c ρ) =
      partialTraceRight (V * (ρ.submatrix (Subtype.val : C → _) Subtype.val) * Vᴴ) := by
  intro C V
  let ρC : CMatrix C C := ρ.submatrix Subtype.val Subtype.val
  have hBlock : componentBlock (compOf H hH) c ρ =
      ∑ i : C, ∑ j : C, ρC i j • matUnit i.val j.val := by
    ext x y
    simp only [componentBlock_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matUnit]
    by_cases hx : compOf H hH x = c
    · let i : C := ⟨x,hx⟩
      rw [Finset.sum_eq_single i]
      · by_cases hy : compOf H hH y = c
        · let j : C := ⟨y,hy⟩
          rw [Finset.sum_eq_single j]
          · simp [i,j,ρC,hx,hy]
          · intro k _ hk
            have he : y ≠ k.val := fun he => hk (Subtype.ext he.symm)
            simp [he]
          · simp
        · rw [if_neg (fun h => hy h.2)]
          symm
          refine Finset.sum_eq_zero fun j _ => ?_
          have he : y ≠ j.val := fun he => hy (he ▸ j.property)
          simp [he]
      · intro k _ hk
        apply Finset.sum_eq_zero
        intro j _
        have he : x ≠ k.val := fun he => hk (Subtype.ext he.symm)
        simp [he]
      · simp
    · rw [if_neg (fun h => hx h.1)]
      symm
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      have he : x ≠ i.val := fun he => hx (he ▸ i.property)
      simp [he]
  have hρ : ρC = ∑ i : C, ∑ j : C, ρC i j • matUnit i j := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single ρC]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ext k l
    simp [Matrix.single_apply, matUnit, Matrix.smul_apply, eq_comm]
  let read := nativeMatterReadoutLinear W (Matrix.vecMulVec ψ (star ψ))
  change read _ = partialTraceRightLinear (Qubit × B) (V * ρC * Vᴴ)
  rw [hBlock]
  conv_rhs => rw [hρ]
  simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  change partialTraceRight (W * (Matrix.vecMulVec ψ (star ψ) ⊗ₖ matUnit i.val j.val) * Wᴴ) =
    partialTraceRight (V * matUnit i j * Vᴴ)
  apply congrArg partialTraceRight
  rw [pureMatUnit_conjugation]
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    matUnit]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp [V, componentColumns, pureOutputRows]
    · intro k _ hk; simp [hk]
    · simp
  · intro k _ hk
    simp [hk]
  · simp

private theorem readout_of_factored_product {C : Type} {M : Type*}
    [Fintype C] [DecidableEq C] [Fintype M]
    (a b : C → Qubit → ℂ) (E : CMatrix C M) (hE : E * Eᴴ = 1)
    (X : CMatrix C C) (hX : X.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (factoredColumns (fun j p => a j p.1 * b j p.2) E * X *
        (factoredColumns (fun j p => a j p.1 * b j p.2) E)ᴴ))).PosSemidef := by
  let u (j : C) (p : Path) := a j p.1 * b j p.2
  let V := factoredColumns u E
  change (Classification.partialTranspose (partialTraceRight (V * X * Vᴴ))).PosSemidef
  apply isPSDProductSum_ppt
  refine ⟨C, inferInstance, fun j => X j j • Matrix.vecMulVec (a j) (star (a j)),
    fun j => Matrix.vecMulVec (b j) (star (b j)),
    fun j => (Matrix.posSemidef_vecMulVec_self_star _).smul (hX.diag_nonneg (i := j)),
    fun j => Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  have he (i j : C) : (∑ k, E i k * star (E j k)) = (1 : CMatrix C C) i j :=
    congrFun (congrFun hE i) j
  ext p q
  have hsum : (partialTraceRight (V * X * Vᴴ)) p q =
      ∑ j : C, ∑ i : C, (u i p * X i j * star (u j q)) *
        ∑ k, E i k * star (E j k) := by
    simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply, V, factoredColumns,
      Finset.sum_mul, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsum]
  simp only [he, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
    Matrix.smul_apply, smul_eq_mul, Pi.star_apply, u, star_mul']
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem native_pure_slice_component_ppt (ctx : QuantumContext B) (α β : Qubit → ℂ)
    (ψ : Path → ℂ) (hProd : ψ = fun p => α p.1 * β p.2) (hψ : ψ ≠ 0)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hAnn : ∀ W ∈ ctx.G, ∀ X, (∀ i, X i i = 0) → (H * X).trace = 0 →
      nativeMatterReadout W (Matrix.vecMulVec ψ (star ψ)) X = 0)
    (c : GraphComp H hH) (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose
      (nativeMatterReadout (localCircuit word) (Matrix.vecMulVec ψ (star ψ))
        (componentBlock (compOf H hH) c ρ))).PosSemidef := by
  obtain ⟨T,_,_,E,hE,a,b,hV⟩ :=
    product_component_prefix ctx α β ψ hProd hψ H hH hDiag hAnn c word hMem
  rw [component_readout_eq_columns ψ _ H hH c ρ, hV]
  let C := {i // compOf H hH i = c}
  let X : CMatrix C C := ρ.submatrix Subtype.val Subtype.val
  have hX : X.PosSemidef := hρ.submatrix _
  have h := readout_of_factored_product a b E hE (T * X * Tᴴ) (hX.mul_mul_conjTranspose_same T)
  simpa only [X, Matrix.conjTranspose_mul, Matrix.mul_assoc] using h

/-- Every source component, including a singleton, gives PPT on its part of
the actual input. The word may mix mediator coordinates at every prefix. -/
theorem ctx_native_pure_component_ppt (ctx : QuantumContext B) (α β : Qubit → ℂ)
    (hPure : ctx.ω.matrix = Matrix.vecMulVec (fun p : Path => α p.1 * β p.2)
      (star (fun p : Path => α p.1 * β p.2)))
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (c : GraphComp H hH) (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (terminalMatter ctx (componentBlock (compOf H hH) c ρ))).PosSemidef := by
  let ψ (p : Path) := α p.1 * β p.2
  unfold terminalMatter
  rw [← hT, hPure]
  exact native_pure_slice_component_ppt ctx α β ψ rfl (vecMulVec_ne_zero_of_density hPure)
    H hH hDiag (fun W hW X hd ht => by
      rw [← hPure]
      exact (ctx.hAnn W hW X ((hKern X).mpr ⟨hd,ht⟩)).1) c word hMem ρ hρ

private theorem diagonalB1_zero_kernel (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (X : CMatrix (Qubit × B) (Qubit × B)) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔ ∀ i, X i i = 0 := by
  constructor
  · exact diag_eq_zero_of_inQuantumShadowKernel ctx X
  · intro hD
    refine ⟨fun k => ?_, fun c => ?_⟩
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      by_cases hij : i = j
      · subst j
        rw [hD, mul_zero]
      · rw [(isDiagonalB1_iff_effects_diag ctx).mp hB1 k i j hij, zero_mul]
    · simp [orderProj, Matrix.diagonal_mul, Matrix.trace, Matrix.diag_apply, hD]

/-- Pure product matter gives PPT for the admitted terminal word at every
finite bus size, under the diagonal B1 or strict B2 shadow dichotomy. -/
theorem ctx_native_pure_all_bus_ppt (ctx : QuantumContext B) (α β : Qubit → ℂ)
    (hPure : ctx.ω.matrix = Matrix.vecMulVec (fun p : Path => α p.1 * β p.2)
      (star (fun p : Path => α p.1 * β p.2)))
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) (ρ : Density (Qubit × B)) :
    (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef := by
  suffices he : ∃ (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian),
      (∀ i, H i i = 0) ∧ (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0) by
    obtain ⟨H,hH,hD,hKern⟩ := he
    rw [(ctx_terminalMatter_componentPinch ctx H hH hKern ρ).2,
      classification_partialTranspose_sum]
    exact Matrix.posSemidef_sum _ fun c _ =>
      ctx_native_pure_component_ppt ctx α β hPure H hH hD hKern c word hMem hT ρ.matrix ρ.positive
  rcases quantum_shadow_dichotomy ctx with hB1 | ⟨H,hH,hD,_,_,hKern,_⟩
  · exact ⟨0, Matrix.isHermitian_zero, fun _ => rfl, fun X => by
      simpa only [Matrix.zero_mul, Matrix.trace_zero, and_true] using diagonalB1_zero_kernel ctx hB1 X⟩
  · exact ⟨H,hH,hD,hKern⟩

/-- Pure product matter gives PPT at the literal native output of any
quantum headline model at the original disjoint-control row. -/
theorem quantum_model_pure_all_bus_ppt (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (α β : Qubit → ℂ)
    (hPure : m.point.matter.matrix =
      Matrix.vecMulVec (fun p : Path => α p.1 * β p.2) (star (fun p : Path => α p.1 * β p.2))) :
    (Classification.partialTranspose
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix).PosSemidef := by
  obtain ⟨rest,hrest,e,ctx,word,_,hω,hMem,hWord,_,hOut⟩ :=
    quantum_model_to_context_with_native_layout kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  rw [← hOut]
  exact ctx_native_pure_all_bus_ppt ctx α β (by rw [hω,hPure]) word hMem hWord
    (m.point.mediator.reindex e)

/-- The pure product quantum branch excludes positive GIE at the original
threshold for every mediator size. -/
theorem quantum_model_pure_all_bus_not_gie (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (α β : Qubit → ℂ)
    (hPure : m.point.matter.matrix =
      Matrix.vecMulVec (fun p : Path => α p.1 * β p.2) (star (fun p : Path => α p.1 * β p.2))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  not_gie_of_ppt m (quantum_model_pure_all_bus_ppt kappa m hB hG hBg α β hPure)


open private matterBlock matterBlock_mul matterBlock_kronecker temporal_pow_block
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents

/-- The unnormalized output matter matrix in one physical order sector. -/
def outputOrderMatter (ctx : QuantumContext B)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (X : CMatrix (Qubit × B) (Qubit × B)) (c : Qubit) : CMatrix Path Path :=
  ∑ b : B, matterBlock (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ) (c,b) (c,b)

/-- Population annihilation makes each output-order residual traceless. -/
theorem ctx_output_order_residual_trace_zero (ctx : QuantumContext B)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (X : CMatrix (Qubit × B) (Qubit × B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (c : Qubit) : (outputOrderMatter ctx W X c).trace = 0 := by
  rw [outputOrderMatter, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  have h := (ctx.hAnn W hW X hX).2 (c,b)
  rw [compressedEffect_trace_eq_diag_sum] at h
  exact h

private theorem temporal_branch_unitary (ctx : QuantumContext B) (c : Qubit) (n : ℕ) :
    let L := (ctx.LA c ⊗ₖ ctx.LB c) ^ n
    Lᴴ * L = 1 ∧ L * Lᴴ = 1 := by
  intro L
  have h : (ctx.LA c ⊗ₖ ctx.LB c)ᴴ * (ctx.LA c ⊗ₖ ctx.LB c) =
      (1 : CMatrix Path Path) := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      (ctx.hLA_unit c).1, (ctx.hLB_unit c).1, Matrix.one_kronecker_one]
  have hL : Lᴴ * L = 1 := by
    change ((ctx.LA c ⊗ₖ ctx.LB c) ^ n)ᴴ * (ctx.LA c ⊗ₖ ctx.LB c) ^ n = 1
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [pow_succ, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc ((ctx.LA c ⊗ₖ ctx.LB c) ^ n)ᴴ, ih, Matrix.one_mul, h]
  exact ⟨hL, mul_eq_one_comm.mp hL⟩

private theorem temporal_conj_block (ctx : QuantumContext B) (n : ℕ)
    (Y : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (i j : Qubit × B) :
    let D : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) := sharedTemporalOp ctx.LA ctx.LB ^ n
    let L (c : Qubit) := (ctx.LA c ⊗ₖ ctx.LB c) ^ n
    matterBlock (D * Y * Dᴴ) i j = L i.1 * matterBlock Y i j * (L j.1)ᴴ := by
  intro D L
  have hd (a b : Qubit × B) : matterBlock D a b = if a = b then L a.1 else 0 :=
    temporal_pow_block ctx n a b
  have ha (a b : Qubit × B) : matterBlock Dᴴ a b = (matterBlock D b a)ᴴ := rfl
  rw [matterBlock_mul]
  simp_rw [ha, hd]
  rw [Finset.sum_eq_single j]
  · rw [if_pos rfl, matterBlock_mul]
    simp_rw [hd]
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl]
    · intro k _ hk
      rw [if_neg (Ne.symm hk), Matrix.zero_mul]
    · simp
  · intro k _ hk
    rw [if_neg (Ne.symm hk), Matrix.conjTranspose_zero, Matrix.mul_zero]
  · simp

private theorem temporal_power_mem (ctx : QuantumContext B) (n : ℕ) :
    (sharedTemporalOp (B := B) ctx.LA ctx.LB ^ n) ∈ ctx.G := by
  induction n with
  | zero => exact ctx.hG_one
  | succ n ih =>
    rw [pow_succ]
    exact ctx.hG_mul _ ih _ ctx.hD_mem

/-- The sector residual from any shadow-kernel probe commutes with the
relative temporal branch at every power of the admitted shared clock. -/
theorem ctx_output_order_residual_commutes (ctx : QuantumContext B)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (X : CMatrix (Qubit × B) (Qubit × B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (n : ℕ) :
    let L (c : Qubit) := (ctx.LA c ⊗ₖ ctx.LB c) ^ n
    Commute ((L 1)ᴴ * L 0) (outputOrderMatter ctx W X 0) := by
  intro L
  let D : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) := sharedTemporalOp ctx.LA ctx.LB ^ n
  have hSum (U : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hU : U ∈ ctx.G) :
      outputOrderMatter ctx U X 0 + outputOrderMatter ctx U X 1 = 0 := by
    have h := (ctx.hAnn U hU X hX).1
    rw [← h]
    ext p q
    simp only [outputOrderMatter, Matrix.add_apply, Matrix.sum_apply, partialTraceRight,
      Fintype.sum_prod_type, Fin.sum_univ_two, matterBlock, Matrix.submatrix_apply]
  have hAct (c : Qubit) :
      outputOrderMatter ctx (D * W) X c =
        L c * outputOrderMatter ctx W X c * (L c)ᴴ := by
    have hconj : D * W * (ctx.ω.matrix ⊗ₖ X) * (D * W)ᴴ =
        D * (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ) * Dᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    simp only [outputOrderMatter, hconj, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact temporal_conj_block ctx n _ (c,b) (c,b)
  have hNeg : outputOrderMatter ctx W X 1 = -outputOrderMatter ctx W X 0 :=
    eq_neg_of_add_eq_zero_right (hSum W hW)
  have h := hSum (D * W) (ctx.hG_mul _ (temporal_power_mem ctx n) _ hW)
  rw [hAct, hAct, hNeg, Matrix.mul_neg, Matrix.neg_mul, ← sub_eq_add_neg] at h
  have he := congrArg (fun Y : CMatrix Path Path => (L 1)ᴴ * Y * L 0) (sub_eq_zero.mp h)
  have h0 : (L 0)ᴴ * L 0 = 1 := (temporal_branch_unitary ctx 0 n).1
  have h1 : (L 1)ᴴ * L 1 = 1 := (temporal_branch_unitary ctx 1 n).1
  show ((L 1)ᴴ * L 0) * outputOrderMatter ctx W X 0 =
    outputOrderMatter ctx W X 0 * ((L 1)ᴴ * L 0)
  calc
    _ = (L 1)ᴴ * (L 0 * outputOrderMatter ctx W X 0 * (L 0)ᴴ) * L 0 := by
      simp only [Matrix.mul_assoc, h0, Matrix.mul_one]
    _ = (L 1)ᴴ * (L 1 * outputOrderMatter ctx W X 0 * (L 1)ᴴ) * L 0 := he
    _ = _ := by
      calc
        _ = ((L 1)ᴴ * L 1) * (outputOrderMatter ctx W X 0 * ((L 1)ᴴ * L 0)) := by
          simp only [Matrix.mul_assoc]
        _ = _ := by rw [h1, Matrix.one_mul]

/-- Right insertion of any clock power acts by the two source-order
branches, independently of the output order. -/
theorem ctx_temporal_right_matUnit (ctx : QuantumContext B)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (i j : Qubit × B) (n : ℕ) :
    let D : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) := sharedTemporalOp ctx.LA ctx.LB ^ n
    let L (c : Qubit) := (ctx.LA c ⊗ₖ ctx.LB c) ^ n
    nativeMatterReadout (W * D) ctx.ω.matrix (matUnit i j) =
      nativeMatterReadout W (L i.1 * ctx.ω.matrix * (L j.1)ᴴ) (matUnit i j) := by
  intro D L
  have he : D * (ctx.ω.matrix ⊗ₖ matUnit i j) * Dᴴ =
      (L i.1 * ctx.ω.matrix * (L j.1)ᴴ) ⊗ₖ matUnit i j := by
    ext ⟨p,a⟩ ⟨q,b⟩
    have hh := temporal_conj_block ctx n (ctx.ω.matrix ⊗ₖ matUnit i j) a b
    change matterBlock (D * (ctx.ω.matrix ⊗ₖ matUnit i j) * Dᴴ) a b =
      L a.1 * matterBlock (ctx.ω.matrix ⊗ₖ matUnit i j) a b * (L b.1)ᴴ at hh
    rw [matterBlock_kronecker, Matrix.mul_smul, Matrix.smul_mul] at hh
    change matterBlock (D * (ctx.ω.matrix ⊗ₖ matUnit i j) * Dᴴ) a b p q =
      matterBlock ((L i.1 * ctx.ω.matrix * (L j.1)ᴴ) ⊗ₖ matUnit i j) a b p q
    rw [hh, matterBlock_kronecker]
    by_cases hab : a = i ∧ b = j
    · rcases hab with ⟨rfl,rfl⟩
      rfl
    · simp [matUnit, hab]
  unfold nativeMatterReadout
  rw [← he]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]


private theorem native_two_product_split_ppt (ctx : QuantumContext B)
    (α β γ δ : Qubit → ℂ)
    (ψ χ : Path → ℂ) (hψ : ψ = fun a => α a.1 * β a.2)
    (hχ : χ = fun a => γ a.1 * δ a.2) (hψNe : ψ ≠ 0) (hχNe : χ ≠ 0)
    (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hω : ctx.ω.matrix = p • Matrix.vecMulVec ψ (star ψ) +
      (1 - p) • Matrix.vecMulVec χ (star χ))
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSplit : ∀ W ∈ ctx.G, ∀ X, (∀ i, X i i = 0) → (H * X).trace = 0 →
      nativeMatterReadout W (Matrix.vecMulVec ψ (star ψ)) X = 0 ∧
      nativeMatterReadout W (Matrix.vecMulVec χ (star χ)) X = 0)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) (ρ : Density (Qubit × B)) :
    (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef := by
  rw [(ctx_terminalMatter_componentPinch ctx H hH hKern ρ).2, classification_partialTranspose_sum]
  apply Matrix.posSemidef_sum
  intro c _
  have hA := native_pure_slice_component_ppt ctx α β ψ hψ hψNe H hH hDiag
    (fun W hW X hD hTr => (hSplit W hW X hD hTr).1) c word hMem ρ.matrix ρ.positive
  have hD := native_pure_slice_component_ppt ctx γ δ χ hχ hχNe H hH hDiag
    (fun W hW X hD hTr => (hSplit W hW X hD hTr).2) c word hMem ρ.matrix ρ.positive
  change (Classification.partialTranspose (nativeMatterReadout ctx.T ctx.ω.matrix
    (componentBlock (compOf H hH) c ρ.matrix))).PosSemidef
  rw [← hT, hω, nativeMatterReadout_mix]
  have hadd (A D : CMatrix Path Path) : Classification.partialTranspose (A + D) =
      Classification.partialTranspose A + Classification.partialTranspose D := rfl
  rw [hadd, Classification.partialTranspose_smul, Classification.partialTranspose_smul]
  exact (hA.smul hp₀).add (hD.smul (sub_nonneg.mpr hp₁))

/-- A biased, kernel-preserving temporal exchange gives PPT for every
component of a two-product preparation. The reference edge can have a
nonzero matter response. The component dimensions and bus size are arbitrary. -/
theorem ctx_native_rank_two_exchange_all_bus_ppt (ctx : QuantumContext B)
    (α β γ δ : Qubit → ℂ)
    (ψ χ : Path → ℂ) (hψ : ψ = fun a => α a.1 * β a.2)
    (hχ : χ = fun a => γ a.1 * δ a.2) (hψNe : ψ ≠ 0) (hχNe : χ ≠ 0)
    (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hp : p ≠ 1 / 2)
    (hω : ctx.ω.matrix = p • Matrix.vecMulVec ψ (star ψ) +
      (1 - p) • Matrix.vecMulVec χ (star χ))
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (n : ℕ) (z : Qubit → ℂ) (hNorm : ∀ c, star (z c) * z c = 1)
    (hSwap : ∀ c, ((ctx.LA c ⊗ₖ ctx.LB c) ^ n) *ᵥ ψ = z c • χ ∧
      ((ctx.LA c ⊗ₖ ctx.LB c) ^ n) *ᵥ χ = z c • ψ)
    (η : ℂ) (hPhase : Matrix.diagonal (fun i : Qubit × B => z i.1) * H *
      (Matrix.diagonal (fun i : Qubit × B => z i.1))ᴴ = η • H)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) (ρ : Density (Qubit × B)) :
    (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef := by
  have hSplit := ctx_temporal_exchange_split_annihilation ctx ψ χ p hp hω H hKern n z
    hNorm hSwap η hPhase
  exact native_two_product_split_ppt ctx α β γ δ ψ χ hψ hχ hψNe hχNe p hp₀ hp₁ hω H hH hDiag
    hKern hSplit word hMem hT ρ


/-- The linear span of the joint source kernel probes available by inserting
the admitted clock on the input side. -/
def temporalKernelOrbit (ctx : QuantumContext B) :
    Submodule ℂ (CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) :=
  Submodule.span ℂ {Y | ∃ (n : ℕ) (X : CMatrix (Qubit × B) (Qubit × B)),
    InQuantumShadowKernel ctx.ω.matrix ctx.T X ∧
      Y = sharedTemporalOp ctx.LA ctx.LB ^ n * (ctx.ω.matrix ⊗ₖ X) *
        (sharedTemporalOp ctx.LA ctx.LB ^ n)ᴴ}

/-- Clock orbit span inclusion splits the kernel without a weight gap or
an exact exchange. The inclusion is a condition on joint inputs and
depends on the clock and source kernel alone. -/
theorem ctx_native_rank_two_temporal_span_all_bus_ppt (ctx : QuantumContext B)
    (α β γ δ : Qubit → ℂ)
    (ψ χ : Path → ℂ) (hψ : ψ = fun a => α a.1 * β a.2)
    (hχ : χ = fun a => γ a.1 * δ a.2) (hψNe : ψ ≠ 0) (hχNe : χ ≠ 0)
    (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hω : ctx.ω.matrix = p • Matrix.vecMulVec ψ (star ψ) +
      (1 - p) • Matrix.vecMulVec χ (star χ))
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hOrbit : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X →
      Matrix.vecMulVec ψ (star ψ) ⊗ₖ X ∈ temporalKernelOrbit ctx ∧
      Matrix.vecMulVec χ (star χ) ⊗ₖ X ∈ temporalKernelOrbit ctx)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) (ρ : Density (Qubit × B)) :
    (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef := by
  apply native_two_product_split_ppt ctx α β γ δ ψ χ hψ hχ hψNe hχNe p hp₀ hp₁ hω H hH hDiag
    hKern _ word hMem hT ρ
  intro W hW X hD hTr
  let F : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) →ₗ[ℂ] CMatrix Path Path :=
    { toFun := fun Y => partialTraceRightLinear (Qubit × B) (W * Y * Wᴴ)
      map_add' := fun Y Z => by rw [Matrix.mul_add, Matrix.add_mul, map_add]
      map_smul' := fun k Y => by rw [Matrix.mul_smul, Matrix.smul_mul, map_smul]; rfl }
  have hF : temporalKernelOrbit ctx ≤ LinearMap.ker F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, Y, hY, rfl⟩
    apply LinearMap.mem_ker.mpr
    let D : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) := sharedTemporalOp ctx.LA ctx.LB ^ n
    have h := (ctx.hAnn (W * D) (ctx.hG_mul _ hW _ (temporal_power_mem ctx n)) Y hY).1
    change partialTraceRight (W * (D * (ctx.ω.matrix ⊗ₖ Y) * Dᴴ) * Wᴴ) = 0
    simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using h
  obtain ⟨hA,hC⟩ := hOrbit X ((hKern X).mpr ⟨hD,hTr⟩)
  exact ⟨LinearMap.mem_ker.mp (hF hA), LinearMap.mem_ker.mp (hF hC)⟩


private theorem temporalKernelOrbit_of_order_interpolation (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hPair : ∀ i j, H i j ≠ 0 → i.1 = j.1)
    (τ : CMatrix Path Path) {N : Type} [Fintype N]
    (n : N → ℕ) (k : Bool → N → ℂ)
    (hInterpolate : ∀ a b : Qubit, (∑ t : N, k (decide (a = b)) t •
      ((ctx.LA a ⊗ₖ ctx.LB a) ^ n t * ctx.ω.matrix * ((ctx.LA b ⊗ₖ ctx.LB b) ^ n t)ᴴ)) = τ)
    (X : CMatrix (Qubit × B) (Qubit × B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    τ ⊗ₖ X ∈ temporalKernelOrbit ctx := by
  let V (s : Bool) : CMatrix (Qubit × B) (Qubit × B) :=
    fun i j => if decide (i.1 = j.1) = s then X i j else 0
  obtain ⟨hD,hTr⟩ := (hKern X).mp hX
  have hV (s : Bool) : InQuantumShadowKernel ctx.ω.matrix ctx.T (V s) := by
    apply (hKern _).mpr
    refine ⟨fun i => by simp [V, hD], ?_⟩
    have h : (H * V s).trace = if s then (H * X).trace else 0 := by
      cases s <;>
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Bool.false_eq_true,
          if_false, if_true]
      · apply Finset.sum_eq_zero
        intro i _
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hij : H i j = 0
        · rw [hij, zero_mul]
        · simp [V, (hPair i j hij).symm]
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : H i j = 0
        · rw [hij, zero_mul, zero_mul]
        · simp [V, (hPair i j hij).symm]
    rw [h, hTr, ite_self]
  have hSplit : X = V false + V true := by
    ext i j
    by_cases he : i.1 = j.1 <;> simp [V, he]
  have hEach (s : Bool) : τ ⊗ₖ V s ∈ temporalKernelOrbit ctx := by
    let D (t : N) : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) :=
      sharedTemporalOp ctx.LA ctx.LB ^ n t
    have he : τ ⊗ₖ V s = ∑ t : N, k s t • (D t * (ctx.ω.matrix ⊗ₖ V s) * (D t)ᴴ) := by
      ext ⟨p,i⟩ ⟨q,j⟩
      have hBlock (t : N) := temporal_conj_block ctx (n t) (ctx.ω.matrix ⊗ₖ V s) i j
      dsimp only at hBlock
      simp_rw [matterBlock_kronecker, Matrix.mul_smul, Matrix.smul_mul] at hBlock
      have hEntry (t : N) := congrFun (congrFun (hBlock t) p) q
      simp only [matterBlock, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul] at hEntry
      simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, D]
      simp_rw [hEntry]
      by_cases hv : decide (i.1 = j.1) = s
      · have hh := congrFun (congrFun (hInterpolate i.1 j.1) p) q
        simp only [hv, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hh
        rw [← hh, Finset.sum_mul]
        exact Finset.sum_congr rfl fun t _ => by ring
      · have hv0 : V s i j = 0 := if_neg hv
        simp [hv0]
    rw [he]
    refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨n t,V s,hV s,rfl⟩
  rw [hSplit, Matrix.kronecker_add]
  exact Submodule.add_mem _ (hEach false) (hEach true)


private def typeIIClockA (c : Qubit) : CMatrix Qubit Qubit :=
  if c = 0 then !![1, 0; 0, -1] else !![0, 1; 1, 0]

private def typeIIClockB (c : Qubit) : CMatrix Qubit Qubit :=
  if c = 0 then !![3 / 5, 4 / 5; -4 / 5, 3 / 5] else !![3 / 5, -4 / 5; 4 / 5, 3 / 5]

private def qubitBasisKet (r : Qubit) (x : Qubit) : ℂ := if x = r then 1 else 0

private def qubitBasisProjector (r : Qubit) : CMatrix Qubit Qubit :=
  Matrix.vecMulVec (qubitBasisKet r) (star (qubitBasisKet r))

private def typeIIBias : CMatrix Qubit Qubit := !![3 / 4, 0; 0, 1 / 4]

private def typeIICoefficients (r : Qubit) (same : Bool) : Fin 3 → ℂ :=
  if same then
    if r = 0 then ![3983 / 2304, -527 / 1152, -625 / 2304]
    else ![-911 / 768, 527 / 384, 625 / 768]
  else
    if r = 0 then ![2929 / 2304, 527 / 1152, 625 / 2304]
    else ![143 / 768, -527 / 384, -625 / 768]

private theorem typeII_clock_A_square (a : Qubit) : (typeIIClockA a) ^ 2 = 1 := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [typeIIClockA, pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private theorem two_qubit_kronecker_pow (A D : CMatrix Qubit Qubit) (n : ℕ) :
    (A ⊗ₖ D) ^ n = (A ^ n) ⊗ₖ (D ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, Matrix.one_kronecker_one]
  | succ n ih => rw [pow_succ, ih, pow_succ, pow_succ, Matrix.mul_kronecker_mul]

private theorem typeII_clock_interpolation (r a b : Qubit) :
    (∑ t : Fin 3, typeIICoefficients r (decide (a = b)) t •
      ((typeIIClockA a ⊗ₖ typeIIClockB a) ^ (2 * t.val) *
        (qubitBasisProjector 0 ⊗ₖ typeIIBias) *
        ((typeIIClockA b ⊗ₖ typeIIClockB b) ^ (2 * t.val))ᴴ)) =
      qubitBasisProjector 0 ⊗ₖ qubitBasisProjector r := by
  have hp (c : Qubit) (n : ℕ) : (typeIIClockA c ⊗ₖ typeIIClockB c) ^ (2 * n) =
      (1 : CMatrix Qubit Qubit) ⊗ₖ ((typeIIClockB c) ^ (2 * n)) := by
    rw [two_qubit_kronecker_pow, pow_mul (typeIIClockA c), typeII_clock_A_square, one_pow]
  simp_rw [hp, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← Matrix.kronecker_smul]
  rw [Fin.sum_univ_three, ← Matrix.kronecker_add, ← Matrix.kronecker_add]
  congr 1
  have h20 : typeIIClockB 0 ^ 2 = !![-7 / 25, 24 / 25; -24 / 25, -7 / 25] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [typeIIClockB, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  have h21 : typeIIClockB 1 ^ 2 = !![-7 / 25, -24 / 25; 24 / 25, -7 / 25] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [typeIIClockB, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  have h40 : typeIIClockB 0 ^ 4 = !![-527 / 625, -336 / 625; 336 / 625, -527 / 625] := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h20]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  have h41 : typeIIClockB 1 ^ 4 = !![-527 / 625, 336 / 625; -336 / 625, -527 / 625] := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h21]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases r <;> fin_cases a <;> fin_cases b <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [typeIICoefficients, typeIIBias, qubitBasisProjector, qubitBasisKet,
      Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail] <;>
    simp only [← Matrix.conjTranspose_pow, h20, h21, h40, h41] <;>
    norm_num [Matrix.conjTranspose_apply]

/-- For the displayed Type II preparation and clock, powers zero, two and
four split all shadow-kernel probes when H has only same-order entries.
The terminal matter marginal is PPT at every finite bus size. -/
theorem ctx_native_typeII_rotation_ppt (ctx : QuantumContext B)
    (hA0 : ctx.LA 0 = !![1, 0; 0, -1]) (hA1 : ctx.LA 1 = !![0, 1; 1, 0])
    (hB0 : ctx.LB 0 = !![3 / 5, 4 / 5; -4 / 5, 3 / 5])
    (hB1 : ctx.LB 1 = !![3 / 5, -4 / 5; 4 / 5, 3 / 5])
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p : Path =>
      if p = (0,0) then (3 / 4 : ℂ) else if p = (0,1) then 1 / 4 else 0))
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hPair : ∀ i j, H i j ≠ 0 → i.1 = j.1)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) (ρ : Density (Qubit × B)) :
    (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef := by
  let ψ (r : Qubit) (p : Path) := qubitBasisKet 0 p.1 * qubitBasisKet r p.2
  have hψ (r : Qubit) : ψ r ≠ 0 := by
    intro h
    have he := congrFun h (0,r)
    simp [ψ,qubitBasisKet] at he
  have hproj (r : Qubit) : Matrix.vecMulVec (ψ r) (star (ψ r)) =
      qubitBasisProjector 0 ⊗ₖ qubitBasisProjector r := by
    ext p q
    simp only [ψ, qubitBasisProjector, Matrix.vecMulVec_apply, Pi.star_apply, star_mul',
      Matrix.kroneckerMap_apply]
    ring
  have hMix₂ : typeIIBias =
      (3 / 4 : ℝ) • qubitBasisProjector 0 + (1 - 3 / 4 : ℝ) • qubitBasisProjector 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [typeIIBias, qubitBasisProjector, qubitBasisKet, Matrix.vecMulVec_apply,
        Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
  have hωK : ctx.ω.matrix = qubitBasisProjector 0 ⊗ₖ typeIIBias := by
    rw [hω]
    ext ⟨i,k⟩ ⟨j,l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, qubitBasisProjector,
        Matrix.vecMulVec_apply, qubitBasisKet, typeIIBias]
  have hm : ctx.ω.matrix = (3 / 4 : ℝ) • Matrix.vecMulVec (ψ 0) (star (ψ 0)) +
      (1 - 3 / 4 : ℝ) • Matrix.vecMulVec (ψ 1) (star (ψ 1)) := by
    rw [hproj, hproj, hωK, hMix₂, Matrix.kronecker_add, Matrix.kronecker_smul,
      Matrix.kronecker_smul]
  have hA : ctx.LA = typeIIClockA := by funext c; fin_cases c <;> assumption
  have hB : ctx.LB = typeIIClockB := by funext c; fin_cases c <;> assumption
  apply ctx_native_rank_two_temporal_span_all_bus_ppt ctx (qubitBasisKet 0) (qubitBasisKet 0)
    (qubitBasisKet 0) (qubitBasisKet 1) (ψ 0) (ψ 1) rfl rfl (hψ 0) (hψ 1) (3 / 4)
    (by norm_num) (by norm_num) hm H hH hDiag hKern _ word hMem hT ρ
  intro X hX
  have hR (r : Qubit) : Matrix.vecMulVec (ψ r) (star (ψ r)) ⊗ₖ X ∈ temporalKernelOrbit ctx := by
    rw [hproj]
    exact temporalKernelOrbit_of_order_interpolation ctx H hKern hPair _
      (fun t : Fin 3 => 2 * t.val) (typeIICoefficients r)
      (fun a b => by rw [hA, hB, hωK]; exact typeII_clock_interpolation r a b) X hX
  exact ⟨hR 0,hR 1⟩


/-- The rank-one literal-model return extracts the product factors from separability. -/
theorem quantum_model_rank_one_all_bus_ppt (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (ψ : Path → ℂ) (hPure : m.point.matter.matrix = Matrix.vecMulVec ψ (star ψ)) :
    (Classification.partialTranspose
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix).PosSemidef := by
  obtain ⟨rest,hrest,_,ctx,_,_,hω,_,_,_,_⟩ :=
    quantum_model_to_context_with_native_layout kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨α,β,hProd⟩ := ctx_pure_matter_ket_factors ctx ψ (by rw [hω,hPure])
  exact quantum_model_pure_all_bus_ppt kappa m hB hG hBg α β (hPure.trans (by rw [hProd]))

/-- The threshold exclusion in rank-one input coordinates. -/
theorem quantum_model_rank_one_all_bus_not_gie (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (ψ : Path → ℂ) (hPure : m.point.matter.matrix = Matrix.vecMulVec ψ (star ψ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  not_gie_of_ppt m (quantum_model_rank_one_all_bus_ppt kappa m hB hG hBg ψ hPure)

open private partialTraceRight_localLiftA_kron_prod from
  SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion

/-- The active qubit marginal of a one-site operator with a mediator probe. -/
def activeMatterReadout {M : Type*} [Fintype M] (g : CMatrix (Qubit × M) (Qubit × M))
    (σ : CMatrix Qubit Qubit) (X : CMatrix M M) : CMatrix Qubit Qubit :=
  partialTraceRight (g * (σ ⊗ₖ X) * gᴴ)

private theorem siteA_product_readout {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (σ τ : CMatrix Qubit Qubit) (X : CMatrix M M) :
    nativeMatterReadout (localLiftA g) (σ ⊗ₖ τ) X = activeMatterReadout g σ X ⊗ₖ τ :=
  partialTraceRight_localLiftA_kron_prod g σ τ X

private theorem swap_nativeMatterReadout {M : Type*} [Fintype M] [DecidableEq M]
    (W : CMatrix (Whole M) (Whole M)) (σ : CMatrix Path Path) (X : CMatrix M M) :
    swapPathMatrix (nativeMatterReadout W σ X) =
      nativeMatterReadout (swapWholeMatrix W) (swapPathMatrix σ) X := by
  have h₁ : swapWholeMatrix (σ ⊗ₖ X) = (swapPathMatrix σ) ⊗ₖ X := rfl
  have h₂ (Y : CMatrix (Whole M) (Whole M)) :
      swapPathMatrix (partialTraceRight Y) = partialTraceRight (swapWholeMatrix Y) := rfl
  simp only [nativeMatterReadout, h₂, swapWholeMatrix_mul, swapWholeMatrix_conjTranspose, h₁]

private theorem siteB_product_readout {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (σ τ : CMatrix Qubit Qubit) (X : CMatrix M M) :
    nativeMatterReadout (localLiftB g) (σ ⊗ₖ τ) X = σ ⊗ₖ activeMatterReadout g τ X := by
  have h := swap_nativeMatterReadout (localLiftA g) (τ ⊗ₖ σ) X
  rw [localLiftA_swap, swapPathMatrix_kronecker, siteA_product_readout, swapPathMatrix_kronecker] at h
  exact h.symm

private theorem eq_zero_of_kronecker_left {A D : CMatrix Qubit Qubit}
    (hD : D ≠ 0) (h : A ⊗ₖ D = (0 : CMatrix Path Path)) : A = 0 := by
  obtain ⟨i,j,hij⟩ : ∃ i j, D i j ≠ 0 := by
    by_contra! hn
    exact hD (Matrix.ext hn)
  ext a b
  have he : A a b * D i j = 0 := congrFun (congrFun h (a,i)) (b,j)
  exact (mul_eq_zero.mp he).resolve_right hij

private theorem eq_zero_of_kronecker_right {A D : CMatrix Qubit Qubit}
    (hD : D ≠ 0) (h : D ⊗ₖ A = (0 : CMatrix Path Path)) : A = 0 := by
  apply eq_zero_of_kronecker_left hD
  simpa only [swapPathMatrix_kronecker] using congrArg swapPathMatrix h

private theorem independent_pair_coefficients {V : Type*} [AddCommGroup V] [Module ℂ V]
    {u v : V} (h : LinearIndependent ℂ (![u,v] : Qubit → V)) {x y : ℂ}
    (hZero : x • u + y • v = 0) : x = 0 ∧ y = 0 := by
  have hLin : ∀ g : Qubit → ℂ, (∑ i, g i • (![u,v] : Qubit → V) i) = 0 →
      ∀ i, g i = 0 := Fintype.linearIndependent_iff.mp h
  have he := hLin ![x,y]
    (by simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hZero)
  exact ⟨he 0, he 1⟩

private theorem tensor_pair_split_left {A D P Q : CMatrix Qubit Qubit}
    (hPQ : LinearIndependent ℂ (![P,Q] : Qubit → CMatrix Qubit Qubit))
    {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (h : p • (A ⊗ₖ P) + (1 - p) • (D ⊗ₖ Q) = (0 : CMatrix Path Path)) :
    A = 0 ∧ D = 0 := by
  have he (i j : Qubit) : ((p : ℂ) * A i j) • P + (((1 - p : ℝ) : ℂ) * D i j) • Q = 0 := by
    ext k l
    have hh := congrFun (congrFun h (i,k)) (j,l)
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, Matrix.kroneckerMap_apply,
      Matrix.zero_apply, smul_eq_mul] at hh ⊢
    simpa only [mul_assoc] using hh
  have h0 : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have h1 : ((1 - p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hp').ne'
  exact ⟨Matrix.ext fun i j => (mul_eq_zero.mp (independent_pair_coefficients hPQ (he i j)).1).resolve_left h0,
    Matrix.ext fun i j => (mul_eq_zero.mp (independent_pair_coefficients hPQ (he i j)).2).resolve_left h1⟩

private theorem tensor_pair_split_right {A D P Q : CMatrix Qubit Qubit}
    (hPQ : LinearIndependent ℂ (![P,Q] : Qubit → CMatrix Qubit Qubit))
    {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (h : p • (P ⊗ₖ A) + (1 - p) • (Q ⊗ₖ D) = (0 : CMatrix Path Path)) :
    A = 0 ∧ D = 0 := by
  apply tensor_pair_split_left hPQ hp hp'
  have he := congrArg swapPathMatrix h
  change swapPathMatrix (p • (P ⊗ₖ A)) + swapPathMatrix ((1 - p) • (Q ⊗ₖ D)) = 0 at he
  have hs (r : ℝ) (V : CMatrix Path Path) : swapPathMatrix (r • V) = r • swapPathMatrix V := rfl
  simpa only [hs, swapPathMatrix_kronecker] using he

/-- Rank-one densities on two independent qubit vectors are independent. -/
theorem independent_pair_projectors {u v : Qubit → ℂ}
    (h : LinearIndependent ℂ (![u,v] : Qubit → Qubit → ℂ)) :
    LinearIndependent ℂ
      (![Matrix.vecMulVec u (star u), Matrix.vecMulVec v (star v)] : Qubit → CMatrix Qubit Qubit) := by
  apply Fintype.linearIndependent_iff.mpr
  intro w hw
  have hh (j : Qubit) : (w 0 * star (u j)) • u + (w 1 * star (v j)) • v = 0 := by
    funext i
    have he := congrFun (congrFun hw i) j
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.add_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, Matrix.zero_apply] at he
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_left_comm,
      mul_assoc, mul_comm] using he
  have hu : u ≠ 0 := by simpa only [Matrix.cons_val_zero] using h.ne_zero (i := (0 : Qubit))
  have hv : v ≠ 0 := by simpa only [Matrix.cons_val_one] using h.ne_zero (i := (1 : Qubit))
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! hz
    exact hu (funext hz)
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! hz
    exact hv (funext hz)
  have h₀ := (mul_eq_zero.mp (independent_pair_coefficients h (hh i)).1).resolve_right (star_ne_zero.mpr hi)
  have h₁ := (mul_eq_zero.mp (independent_pair_coefficients h (hh j)).2).resolve_right (star_ne_zero.mpr hj)
  intro k
  fin_cases k
  · exact h₀
  · exact h₁

/-- On a two-product preparation, a Site-A operation separates both active
slices by the independent Site-B spectator matrices. The operation may
be any admitted same-site product, including a letter's adjoint. -/
theorem ctx_siteA_two_product_split (ctx : QuantumContext B)
    (A C P Q : CMatrix Qubit Qubit) (p : ℝ) (hp : 0 < p) (hp' : p < 1)
    (hPQ : LinearIndependent ℂ (![P,Q] : Qubit → CMatrix Qubit Qubit))
    (hω : ctx.ω.matrix = p • (A ⊗ₖ P) + (1 - p) • (C ⊗ₖ Q))
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (X : CMatrix (Qubit × B) (Qubit × B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    activeMatterReadout g A X = 0 ∧ activeMatterReadout g C X = 0 := by
  have he : nativeMatterReadout (localLiftA g) ctx.ω.matrix X = 0 := (ctx.hAnn _ hg X hX).1
  rw [hω, nativeMatterReadout_mix, siteA_product_readout, siteA_product_readout] at he
  exact tensor_pair_split_left hPQ hp hp' he

/-- The Site-B counterpart, with the two Site-A spectator matrices supplying
the independent blocks. -/
theorem ctx_siteB_two_product_split (ctx : QuantumContext B)
    (A C P Q : CMatrix Qubit Qubit) (p : ℝ) (hp : 0 < p) (hp' : p < 1)
    (hPQ : LinearIndependent ℂ (![P,Q] : Qubit → CMatrix Qubit Qubit))
    (hω : ctx.ω.matrix = p • (P ⊗ₖ A) + (1 - p) • (Q ⊗ₖ C))
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftB g ∈ ctx.G)
    (X : CMatrix (Qubit × B) (Qubit × B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    activeMatterReadout g A X = 0 ∧ activeMatterReadout g C X = 0 := by
  have he : nativeMatterReadout (localLiftB g) ctx.ω.matrix X = 0 := (ctx.hAnn _ hg X hX).1
  rw [hω, nativeMatterReadout_mix, siteB_product_readout, siteB_product_readout] at he
  exact tensor_pair_split_right hPQ hp hp' he

/-- For a product preparation, either one-site operation annihilates
the kernel on its active factor. The spectator needs only to be nonzero. -/
theorem ctx_product_site_splits (ctx : QuantumContext B)
    (A C : CMatrix Qubit Qubit) (hA : A ≠ 0) (hC : C ≠ 0)
    (hω : ctx.ω.matrix = A ⊗ₖ C)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (X : CMatrix (Qubit × B) (Qubit × B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    (localLiftA g ∈ ctx.G → activeMatterReadout g A X = 0) ∧
      (localLiftB g ∈ ctx.G → activeMatterReadout g C X = 0) := by
  constructor
  · intro hg
    have he : nativeMatterReadout (localLiftA g) ctx.ω.matrix X = 0 := (ctx.hAnn _ hg X hX).1
    rw [hω, siteA_product_readout] at he
    exact eq_zero_of_kronecker_left hC he
  · intro hg
    have he : nativeMatterReadout (localLiftB g) ctx.ω.matrix X = 0 := (ctx.hAnn _ hg X hX).1
    rw [hω, siteB_product_readout] at he
    exact eq_zero_of_kronecker_right hA he


private theorem temporal_right_supported_readout (ctx : QuantumContext B) (n : ℕ)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (S : CMatrix Path Path) (X : CMatrix (Qubit × B) (Qubit × B)) (a b : Qubit)
    (hs : ∀ i j, X i j ≠ 0 → i.1 = a ∧ j.1 = b) :
    let D : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) := sharedTemporalOp ctx.LA ctx.LB ^ n
    let L (c : Qubit) := (ctx.LA c ⊗ₖ ctx.LB c) ^ n
    nativeMatterReadout (W * D) S X = nativeMatterReadout W (L a * S * (L b)ᴴ) X := by
  intro D L
  have he : D * (S ⊗ₖ X) * Dᴴ = (L a * S * (L b)ᴴ) ⊗ₖ X := by
    ext ⟨p,i⟩ ⟨q,j⟩
    have hh := temporal_conj_block ctx n (S ⊗ₖ X) i j
    change matterBlock (D * (S ⊗ₖ X) * Dᴴ) i j =
      L i.1 * matterBlock (S ⊗ₖ X) i j * (L j.1)ᴴ at hh
    rw [matterBlock_kronecker, Matrix.mul_smul, Matrix.smul_mul] at hh
    change matterBlock (D * (S ⊗ₖ X) * Dᴴ) i j p q =
      matterBlock ((L a * S * (L b)ᴴ) ⊗ₖ X) i j p q
    rw [hh, matterBlock_kronecker]
    by_cases h : X i j = 0
    · simp only [h, zero_smul, Matrix.zero_apply]
    · obtain ⟨hi,hj⟩ := hs i j h
      rw [hi,hj]
  unfold nativeMatterReadout
  rw [← he]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem local_power_adjoint_mul {M : Type*} [Fintype M] [DecidableEq M]
    (U : CMatrix M M) (hU : Uᴴ * U = 1) (n : ℕ) : (U ^ n)ᴴ * U ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U ^ n)ᴴ, ih, Matrix.one_mul, hU]

private theorem independence_of_two_sided_transport {P Q : CMatrix Qubit Qubit}
    (h : LinearIndependent ℂ (![P,Q] : Qubit → CMatrix Qubit Qubit))
    (U V : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    LinearIndependent ℂ (![U * P * Vᴴ, U * Q * Vᴴ] : Qubit → CMatrix Qubit Qubit) := by
  apply Fintype.linearIndependent_iff.mpr
  intro w hw i
  have he : U * (w 0 • P + w 1 • Q) * Vᴴ = 0 := by
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul] using hw
  have hzero : w 0 • P + w 1 • Q = 0 := by
    calc
      _ = Uᴴ * (U * (w 0 • P + w 1 • Q) * Vᴴ) * V := by
        conv_rhs =>
          calc
            _ = (Uᴴ * U) * (w 0 • P + w 1 • Q) * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [hU,hV,Matrix.one_mul,Matrix.mul_one]
      _ = _ := by rw [he,Matrix.mul_zero,Matrix.zero_mul]
  obtain ⟨h0,h1⟩ := independent_pair_coefficients h hzero
  fin_cases i
  · exact h0
  · exact h1

/-- Right clock insertion separates the pure active responses of a
same-site operation on a kernel probe supported on one source order pair.
The branches may be different on the two sides of a cross-order probe. -/
theorem ctx_two_product_clock_right_order_split (ctx : QuantumContext B)
    (A C P Q : CMatrix Qubit Qubit) (p : ℝ) (hp : 0 < p) (hp' : p < 1)
    (hAC : LinearIndependent ℂ (![A,C] : Qubit → CMatrix Qubit Qubit))
    (hPQ : LinearIndependent ℂ (![P,Q] : Qubit → CMatrix Qubit Qubit))
    (hω : ctx.ω.matrix = p • (A ⊗ₖ P) + (1 - p) • (C ⊗ₖ Q))
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (X : CMatrix (Qubit × B) (Qubit × B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (a b : Qubit) (hs : ∀ i j, X i j ≠ 0 → i.1 = a ∧ j.1 = b) (n : ℕ) :
    let DA (S : CMatrix Qubit Qubit) := (ctx.LA a ^ n) * S * (ctx.LA b ^ n)ᴴ
    let DB (S : CMatrix Qubit Qubit) := (ctx.LB a ^ n) * S * (ctx.LB b ^ n)ᴴ
    (localLiftA g ∈ ctx.G → activeMatterReadout g (DA A) X = 0 ∧ activeMatterReadout g (DA C) X = 0) ∧
      (localLiftB g ∈ ctx.G → activeMatterReadout g (DB P) X = 0 ∧ activeMatterReadout g (DB Q) X = 0) := by
  intro DA DB
  let D : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) := sharedTemporalOp ctx.LA ctx.LB ^ n
  let L (c : Qubit) := (ctx.LA c ⊗ₖ ctx.LB c) ^ n
  have ht (U V : CMatrix Qubit Qubit) : L a * (U ⊗ₖ V) * (L b)ᴴ = DA U ⊗ₖ DB V := by
    dsimp only [L, DA, DB]
    rw [two_qubit_kronecker_pow, two_qubit_kronecker_pow, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  have hω' : L a * ctx.ω.matrix * (L b)ᴴ =
      p • (DA A ⊗ₖ DB P) + (1 - p) • (DA C ⊗ₖ DB Q) := by
    rw [hω, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul, ht, ht]
  have hFor (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G) :
      nativeMatterReadout W (p • (DA A ⊗ₖ DB P) + (1 - p) • (DA C ⊗ₖ DB Q)) X = 0 := by
    have he := (ctx.hAnn (W * D) (ctx.hG_mul _ hW _ (temporal_power_mem ctx n)) X hX).1
    change nativeMatterReadout (W * D) ctx.ω.matrix X = 0 at he
    have htw : nativeMatterReadout (W * D) ctx.ω.matrix X =
        nativeMatterReadout W (L a * ctx.ω.matrix * (L b)ᴴ) X :=
      temporal_right_supported_readout ctx n W ctx.ω.matrix X a b hs
    rwa [htw,hω'] at he
  have hA' : LinearIndependent ℂ (![DA A,DA C] : Qubit → CMatrix Qubit Qubit) :=
    independence_of_two_sided_transport hAC _ _ (local_power_adjoint_mul _ (ctx.hLA_unit a).1 n)
      (local_power_adjoint_mul _ (ctx.hLA_unit b).1 n)
  have hB' : LinearIndependent ℂ (![DB P,DB Q] : Qubit → CMatrix Qubit Qubit) :=
    independence_of_two_sided_transport hPQ _ _ (local_power_adjoint_mul _ (ctx.hLB_unit a).1 n)
      (local_power_adjoint_mul _ (ctx.hLB_unit b).1 n)
  constructor
  · intro hg
    have he := hFor (localLiftA g) hg
    rw [nativeMatterReadout_mix, siteA_product_readout, siteA_product_readout] at he
    exact tensor_pair_split_left hB' hp hp' he
  · intro hg
    have he := hFor (localLiftB g) hg
    rw [nativeMatterReadout_mix, siteB_product_readout, siteB_product_readout] at he
    exact tensor_pair_split_right hA' hp hp' he


/-!
Exact six- and eight-label controls for the scope of the splitting law.

The active-controlled mediator permutations (0 3) and (1 n-1), for n native
labels, give different output row spaces on the two active basis inputs.
Both directions annihilate all off-diagonal probes on each of those inputs.
For the full-rank control, use a mediator permutation and the local
blocks I, (3 I + 4 i X)/5, (3 I + 4 i Z)/5, with remaining blocks I.
Each of the last two displayed blocks has nonzero trace and they do not
commute. A two-dimensional unitary that swaps basis rays has trace zero,
so these blocks cannot permute any common orthonormal pair of rays.

For a balanced preparation on 00 and 11, take an active Site-A operator
on the label pair ((0,0),(1,1)) whose four columns on the ordered
site-by-pair basis are
(e0+e1), (e2-e3), -(e2+e3), (e0-e1), divided by sqrt(2).
Use the clock branches Z⊗Z and X⊗X. The exact signed orbit of
the mixed preparation tensored with Eij-Eji has 96 elements on the pair
under the site letter, its adjoint and the two local clock letters.
Matter and populations vanish throughout this orbit, but the two pure
responses to the left clock insertion are nonzero and opposite.
The adjoint terminal letter has strict kernel on the six- and eight-label
embeddings. Its pulled order sign exchanges the pair on the occupied
matter support, which fails the literal diagonal source sign condition.
-/

/-- Mediator rows generated by one active input ket on one source component. -/
def activeComponentRowSpace (u : Qubit → ℂ)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (c : GraphComp H hH) :
    Submodule ℂ (EuclideanSpace ℂ (Qubit × B)) :=
  Submodule.span ℂ {v | ∃ i a, compOf H hH i = c ∧
    v = WithLp.toLp 2 (fun k =>
      (g *ᵥ (fun x : Qubit × (Qubit × B) => if x.2 = i then u x.1 else 0)) (a,k))}

private theorem activeUnitary_of_admitted_lift (ctx : QuantumContext B)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G ∨ localLiftB g ∈ ctx.G) : gᴴ * g = 1 := by
  rcases hg with hg | hg
  · have h := (ctx.hG_unit _ hg).1
    rw [HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
      HeadlineShadowGQFTExclusion.localLiftA_mul,
      ← HeadlineShadowGQFTExclusion.localLiftA_one] at h
    ext ⟨a,i⟩ ⟨b,j⟩
    have he := congrFun (congrFun h ((a,0),i)) ((b,0),j)
    simpa using he
  · have h := (ctx.hG_unit _ hg).1
    rw [HeadlineShadowGQFTExclusion.localLiftB_conjTranspose,
      HeadlineShadowGQFTExclusion.localLiftB_mul,
      ← HeadlineShadowGQFTExclusion.localLiftB_one] at h
    ext ⟨a,i⟩ ⟨b,j⟩
    have he := congrFun (congrFun h (((0 : Qubit),a),i)) ((0,b),j)
    simpa using he

/-- A split pure active slice has the full component dimension and
orthogonal row spaces across distinct source components. -/
theorem ctx_active_component_row_dimensions (ctx : QuantumContext B)
    (u : Qubit → ℂ) (hu : u ≠ 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G ∨ localLiftB g ∈ ctx.G)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (hK : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hAnn : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X →
      activeMatterReadout g (Matrix.vecMulVec u (star u)) X = 0) :
    (∀ c : GraphComp H hH, Module.finrank ℂ (activeComponentRowSpace u g H hH c) =
      Fintype.card {i // compOf H hH i = c}) ∧
      Pairwise fun c d => activeComponentRowSpace u g H hH c ⟂ activeComponentRowSpace u g H hH d := by
  let β := qubitBasisKet 0
  let ψ (p : Path) := u p.1 * β p.2
  have hn : ψ ≠ 0 := by
    intro h
    apply hu
    funext a
    have he := congrFun h (a,0)
    simpa [ψ, β, qubitBasisKet] using he
  have hψ : Matrix.vecMulVec ψ (star ψ) =
      Matrix.vecMulVec u (star u) ⊗ₖ Matrix.vecMulVec β (star β) := by
    ext p q
    simp only [ψ, Matrix.vecMulVec_apply, Pi.star_apply, star_mul', Matrix.kroneckerMap_apply]
    ring
  have hUnit : (localLiftA g)ᴴ * localLiftA g = 1 := by
    rw [HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
      HeadlineShadowGQFTExclusion.localLiftA_mul, activeUnitary_of_admitted_lift ctx g hg,
      HeadlineShadowGQFTExclusion.localLiftA_one]
  have hPure (X : CMatrix (Qubit × B) (Qubit × B)) (hD : ∀ i, X i i = 0) (hTr : (H * X).trace = 0) :
      nativeMatterReadout (localLiftA g) (Matrix.vecMulVec ψ (star ψ)) X = 0 := by
    rw [hψ, siteA_product_readout, hAnn X ((hK X).mpr ⟨hD,hTr⟩), Matrix.zero_kronecker]
  have hrows (c : GraphComp H hH) :
      pureComponentRowSpace ψ (localLiftA g) H hH c = activeComponentRowSpace u g H hH c := by
    have hEntry (i : Qubit × B) (a b : Qubit) (k : Qubit × B) :
        pureOutputRows ψ (localLiftA g) i (a,b) k =
          (g *ᵥ (fun x : Qubit × (Qubit × B) => if x.2 = i then u x.1 else 0)) (a,k) * β b := by
      have hi : pureInputColumn ψ i =
          nativeProductVector u β (fun l : Qubit × B => if l = i then 1 else 0) := by
        ext ⟨⟨r,s⟩,l⟩
        by_cases hl : l = i <;> simp [ψ,pureInputColumn,nativeProductVector,hl]
      unfold pureOutputRows
      rw [hi, liftA_product_action]
      congr 2
      funext x
      by_cases hx : x.2 = i <;> simp [hx]
    apply le_antisymm <;> apply Submodule.span_le.mpr
    · rintro _ ⟨i,⟨a,b⟩,hi,rfl⟩
      have hm : WithLp.toLp 2 (fun k =>
          (g *ᵥ (fun x : Qubit × (Qubit × B) => if x.2 = i then u x.1 else 0)) (a,k)) ∈
          activeComponentRowSpace u g H hH c := Submodule.subset_span ⟨i,a,hi,rfl⟩
      convert (activeComponentRowSpace u g H hH c).smul_mem (β b) hm using 1
      apply WithLp.ofLp_injective 2
      funext k
      rw [WithLp.ofLp_toLp, WithLp.ofLp_smul, WithLp.ofLp_toLp, Pi.smul_apply, smul_eq_mul, hEntry, mul_comm]
    · rintro _ ⟨i,a,hi,rfl⟩
      have he : (fun k =>
          (g *ᵥ (fun x : Qubit × (Qubit × B) => if x.2 = i then u x.1 else 0)) (a,k)) =
          pureOutputRows ψ (localLiftA g) i (a,0) := by
        funext k
        rw [hEntry, show β 0 = 1 by simp [β,qubitBasisKet],mul_one]
      rw [he]
      exact Submodule.subset_span ⟨i,(a,0),hi,rfl⟩
  obtain ⟨hdim,hOrth⟩ := pure_component_rowSpace_finrank ψ hn H hH hd (localLiftA g) hUnit hPure
  refine ⟨fun c => ?_, ?_⟩
  · rw [← hrows c]
    exact hdim c
  · simpa only [hrows] using hOrth

private theorem siteBlockPermutation_mul {M : Type*} [Fintype M]
    (F : M → Qubit) (U V : CMatrix M M) (π σ : Equiv.Perm Qubit)
    (hU : ∀ i j, F i ≠ π (F j) → U i j = 0)
    (hV : ∀ i j, F i ≠ σ (F j) → V i j = 0) :
    ∀ i j, F i ≠ (σ.trans π) (F j) → (U * V) i j = 0 := by
  intro i j h
  apply Finset.sum_eq_zero
  intro k _
  change U i k * V k j = 0
  by_cases e : F k = σ (F j)
  · rw [hU i k (by simpa only [e] using h), zero_mul]
  · rw [hV k j e, mul_zero]

private theorem siteB_basis_permutation_word_sep (ctx : QuantumContext B)
    (hω : ∀ a b c d : Qubit, b ≠ d → ctx.ω.matrix (a,b) (c,d) = 0)
    (word : List (LocalLetter B))
    (hB : ∀ g, LocalLetter.siteB g ∈ word → ∃ π : Equiv.Perm Qubit,
      ∀ i j, i.1 ≠ π j.1 → g i j = 0)
    (hT : localCircuit word = ctx.T) (ρ : Density (Qubit × B)) :
    IsPSDProductSum (terminalMatter ctx ρ.matrix) := by
  let M := Qubit × B
  let F (i : Whole M) : Qubit := i.1.2
  have hWord : ∃ π : Equiv.Perm Qubit,
      ∀ i j : Whole M, F i ≠ π (F j) → localCircuit word i j = 0 := by
    clear hT
    induction word with
    | nil =>
      refine ⟨Equiv.refl _, fun i j h => Matrix.one_apply_ne ?_⟩
      exact fun e => h (congrArg F e)
    | cons l w ih =>
      obtain ⟨π,hπ⟩ := ih (fun g hg => hB g (List.mem_cons_of_mem _ hg))
      have hl : ∃ σ : Equiv.Perm Qubit, ∀ i j : Whole M, F i ≠ σ (F j) → l.toMatrix i j = 0 := by
        cases l with
        | siteA g =>
          refine ⟨Equiv.refl _, ?_⟩
          rintro ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩ h
          have hbd : b ≠ d := h
          rw [LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftA_apply, if_neg hbd, zero_mul]
        | siteB g =>
          obtain ⟨σ,hσ⟩ := hB g (List.mem_cons_self ..)
          refine ⟨σ, ?_⟩
          rintro ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩ h
          rw [LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftB_apply,
            hσ (b,i) (d,j) h, mul_zero]
      obtain ⟨σ,hσ⟩ := hl
      exact ⟨σ.trans π, siteBlockPermutation_mul F _ _ π σ hπ hσ⟩
  obtain ⟨π,hπ⟩ := hWord
  rw [hT] at hπ
  let E := ctx.ω.matrix ⊗ₖ ρ.matrix
  have hE (i j : Whole M) (h : F i ≠ F j) : E i j = 0 := by
    change ctx.ω.matrix i.1 j.1 * ρ.matrix i.2 j.2 = 0
    rw [hω _ _ _ _ h, zero_mul]
  have hOut (i j : Whole M) (h : F i ≠ F j) :
      (ctx.T * E * ctx.Tᴴ) i j = 0 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
    by_cases h₁ : F i = π (F l)
    · by_cases h₂ : F j = π (F k)
      · have hkl : F l ≠ F k := fun he => h (h₁.trans (he ▸ h₂).symm)
        rw [hE _ _ hkl, mul_zero, zero_mul]
      · rw [hπ _ _ h₂, star_zero, mul_zero]
    · rw [hπ _ _ h₁, zero_mul, zero_mul]
  have hM (a b c d : Qubit) (h : b ≠ d) : terminalMatter ctx ρ.matrix (a,b) (c,d) = 0 :=
    Finset.sum_eq_zero fun k _ => hOut ((a,b),k) ((c,d),k) h
  have hPSD : (terminalMatter ctx ρ.matrix).PosSemidef :=
    partialTraceRight_positive _ ((ctx.ω.positive.kronecker ρ.positive).mul_mul_conjTranspose_same _)
  let A (b : Qubit) := (terminalMatter ctx ρ.matrix).submatrix (fun a => (a,b)) (fun a => (a,b))
  refine ⟨Qubit, inferInstance, A, qubitBasisProjector,
    (fun b => hPSD.submatrix _), (fun b => Matrix.posSemidef_vecMulVec_self_star _), ?_⟩
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, qubitBasisProjector,
    Matrix.vecMulVec_apply, Pi.star_apply, qubitBasisKet]
  rw [Finset.sum_eq_single b]
  · by_cases h : b = d
    · subst d
      simp [A]
    · simp [Ne.symm h,hM a b c d h]
  · intro k _ hk
    simp [Ne.symm hk]
  · simp


/-- Arbitrary-depth PPT for an initially classical Site B when each of its
letters permutes the same two basis sectors independently of the mediator. -/
theorem ctx_siteB_basis_permutation_word_ppt (ctx : QuantumContext B)
    (hω : ∀ a b c d : Qubit, b ≠ d → ctx.ω.matrix (a,b) (c,d) = 0)
    (word : List (LocalLetter B))
    (hB : ∀ g, LocalLetter.siteB g ∈ word → ∃ π : Equiv.Perm Qubit,
      ∀ i j, i.1 ≠ π j.1 → g i j = 0)
    (hT : localCircuit word = ctx.T) (ρ : Density (Qubit × B)) :
    (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef :=
  isPSDProductSum_ppt (siteB_basis_permutation_word_sep ctx hω word hB hT ρ)

/-- The same arbitrary-depth criterion for classical Site A. -/
theorem ctx_siteA_basis_permutation_word_ppt (ctx : QuantumContext B)
    (hω : ∀ a b c d : Qubit, a ≠ c → ctx.ω.matrix (a,b) (c,d) = 0)
    (word : List (LocalLetter B))
    (hA : ∀ g, LocalLetter.siteA g ∈ word → ∃ π : Equiv.Perm Qubit,
      ∀ i j, i.1 ≠ π j.1 → g i j = 0)
    (hT : localCircuit word = ctx.T) (ρ : Density (Qubit × B)) :
    (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef := by
  have hω' (a b c d : Qubit) (h : b ≠ d) : ctx.swap.ω.matrix (a,b) (c,d) = 0 :=
    hω b a d c h
  have hB' (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
      (hg : LocalLetter.siteB g ∈ word.map LocalLetter.swap) :
      ∃ π : Equiv.Perm Qubit, ∀ i j, i.1 ≠ π j.1 → g i j = 0 := by
    obtain ⟨l,hl,he⟩ := List.mem_map.mp hg
    cases l with
    | siteA u =>
      change LocalLetter.siteB u = LocalLetter.siteB g at he
      cases he
      exact hA _ hl
    | siteB u => cases he
  have hT' : localCircuit (word.map LocalLetter.swap) = ctx.swap.T := by
    rw [← localCircuit_swap,hT]
    rfl
  have hSep := siteB_basis_permutation_word_sep ctx.swap hω' _ hB' hT' ρ
  have he : swapPathMatrix (terminalMatter ctx ρ.matrix) = terminalMatter ctx.swap ρ.matrix :=
    swap_nativeMatterReadout ctx.T ctx.ω.matrix ρ.matrix
  have hs := isPSDProductSum_swap hSep
  rw [← he, swapPathMatrix_involutive] at hs
  exact isPSDProductSum_ppt hs


/-- A label-controlled local unitary may apply different active-qubit
rotations on different mediator labels. The label permutation alone
annihilates all off-diagonal probes on every output-label block, in both
directions and for every active preparation. -/
theorem active_label_permutation_annihilates_offdiag
    {M : Type*} [Fintype M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (π : Equiv.Perm M)
    (hg : ∀ i j, i.2 ≠ π j.2 → g i j = 0)
    (τ : CMatrix Qubit Qubit) (X : CMatrix M M) (hd : ∀ i, X i i = 0) :
    ∀ (a b : Qubit) (k : M),
      (g * (τ ⊗ₖ X) * gᴴ) (a,k) (b,k) = 0 ∧
      (gᴴ * (τ ⊗ₖ X) * g) (a,k) (b,k) = 0 := by
  have h (U : CMatrix (Qubit × M) (Qubit × M)) (σ : Equiv.Perm M)
      (hU : ∀ i j, i.2 ≠ σ j.2 → U i j = 0) (a b : Qubit) (k : M) :
      (U * (τ ⊗ₖ X) * Uᴴ) (a,k) (b,k) = 0 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Matrix.kroneckerMap_apply]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hi : k = σ i.2
    · by_cases hj : k = σ j.2
      · rw [show j.2 = i.2 from σ.injective (hj.symm.trans hi), hd, mul_zero, mul_zero, zero_mul]
      · rw [hU (a,k) j hj, zero_mul, zero_mul]
    · rw [hU (b,k) i hi, star_zero, mul_zero]
  have ha (i j : Qubit × M) (hh : i.2 ≠ π.symm j.2) : gᴴ i j = 0 := by
    have he : j.2 ≠ π i.2 := fun e => hh (π.symm_apply_eq.mpr e).symm
    rw [Matrix.conjTranspose_apply, hg j i he, star_zero]
  intro a b k
  exact ⟨h g π hg a b k, by simpa only [Matrix.conjTranspose_conjTranspose] using h gᴴ π.symm ha a b k⟩


/-!
The mixture arguments below use the weighted comparison on the preparation
support. The flat-state projection argument comes from the four-label
comparison proof in `HeadlineShadowGQuantumB2NativePairsMixed`. The Type I
flat exclusion uses the relative-clock eigenbasis obstruction in
`HeadlineShadowGQuantumB2R12PairsD2`.

Exact six- and eight-label Type I controls take the spectator |0⟩, active
state diag(3/4, 1/4), and clock branches Z⊗Z and X⊗X. A mediator rotation
on labels (0,1) and a disjoint cross-order transposition pass both shadow
readouts on a basis of the proposed one-phase kernel for the letter, its
adjoint, all three one-clock insertions, and the three tested two-site
products. The test with that terminal letter has population-plus-order
shadow rank equal to the label count. Moving the rotation to the
cross-order pair (0,|B|) raises that rank by one. The sandwich word has
matter entry -18/25 and zero populations on E₀,|B| - E|B|,₀. The weighted
comparison also has entry -18/25 between those source labels.

The Type II signed-orbit control above reaches the strict rank. Its
weighted comparison has nonzero off-diagonal source blocks, with entry
1/2 on each occupied matter basis ray. A separate controlled-flip
relay reaches a Bell output but has a shorter product with matter
entry 1/2 on the antisymmetric probe and zero populations.
-/

open private comparisonReflection comparisonReflection_hermitian comparisonReflection_sq
  comparison_sign_factor reached_comparison_on_positive_orders
  shadow_edges_same_sign_of_single_matter_sign sign_card diagonal_commute_entry
  compressedEffect_commutes_of_reflection
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents

/-- The output order reflection pulled back through the terminal circuit. -/
def reachedOrderReflection (ctx : QuantumContext B) :
    CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) :=
  ctx.Tᴴ * outputOrderSign Prod.fst * ctx.T

omit [Nonempty B] in
private theorem twice_sign_diagonal (f : Qubit × B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1) :
    Matrix.diagonal f * Matrix.diagonal f = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  exact funext fun i => mul_self_eq_one_iff.mpr (hf i)

omit [Nonempty B] in
private theorem comparison_block_right_diag
    (J : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (Q : CMatrix Path Path) (f : Qubit × B → ℂ) (i : Qubit × B) :
    matterBlock (J * (Q ⊗ₖ Matrix.diagonal f)) i i = f i • (matterBlock J i i * Q) := by
  rw [matterBlock_mul]
  simp_rw [matterBlock_kronecker, Matrix.mul_smul]
  rw [Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq]
  · intro j _ hj
    rw [Matrix.diagonal_apply_ne _ hj, zero_smul]
  · simp

omit [Nonempty B] in
private theorem comparison_block_left_unit
    (J : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (Q : CMatrix Path Path) (i : Qubit × B) :
    matterBlock ((Q ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * J) i i = Q * matterBlock J i i := by
  rw [matterBlock_mul]
  simp_rw [matterBlock_kronecker, Matrix.smul_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Matrix.one_apply_ne (Ne.symm hj), zero_smul]
  · simp

private theorem comparison_matter_sign_from_weighted (ctx : QuantumContext B)
    (f : Qubit × B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1) (A : CMatrix Path Path)
    (hWeighted : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) =
      A ⊗ₖ Matrix.diagonal f)
    (hFix : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) *
      reachedOrderReflection ctx = ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) :
    ∃ K : CMatrix Path Path, K.IsHermitian ∧ Commute K ctx.ω.matrix ∧
      K * ctx.ω.matrix = A ∧ K * K * ctx.ω.matrix = ctx.ω.matrix := by
  let J := reachedOrderReflection ctx
  let i : Qubit × B := (0, Classical.choice inferInstance)
  let K := f i • matterBlock J i i
  let S := ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))
  have hJ : J * J = 1 := comparisonReflection_sq ctx
  have hJh : Jᴴ = J := (comparisonReflection_hermitian ctx).eq
  have hFSq : f i * f i = 1 := mul_self_eq_one_iff.mpr (hf i)
  have hFStar : star (f i) = f i := by rcases hf i with h|h <;> simp [h]
  have hJS : J * S = S * J := by
    calc
      _ = (J * S * J) * J := by rw [Matrix.mul_assoc (J * S), hJ, Matrix.mul_one]
      _ = _ := by rw [show J * S * J = S from hFix]
  have hKω : K * ctx.ω.matrix = A := by
    have h := congrArg (fun Z => matterBlock Z i i) hWeighted
    change matterBlock (J * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B)))) i i =
      matterBlock (A ⊗ₖ Matrix.diagonal f) i i at h
    rw [← Matrix.diagonal_one, comparison_block_right_diag, matterBlock_kronecker,
      Matrix.diagonal_apply_eq, one_smul] at h
    rw [show K = _ from rfl, Matrix.smul_mul, h, smul_smul, hFSq, one_smul]
  refine ⟨K,?_,?_,hKω,?_⟩
  · have h : (matterBlock J i i)ᴴ = matterBlock Jᴴ i i := rfl
    show Kᴴ = K
    simp only [K, Matrix.conjTranspose_smul, hFStar, h, hJh]
  · have h := congrArg (fun Z => matterBlock Z i i) hJS
    change matterBlock (J * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B)))) i i =
      matterBlock ((ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * J) i i at h
    rw [comparison_block_left_unit] at h
    rw [← Matrix.diagonal_one, comparison_block_right_diag, one_smul] at h
    show K * ctx.ω.matrix = ctx.ω.matrix * K
    rw [show K = _ from rfl, Matrix.smul_mul, Matrix.mul_smul, h]
  · have h : J * (A ⊗ₖ Matrix.diagonal f) = S := by
      rw [← hWeighted]
      change J * (J * S) = S
      rw [← Matrix.mul_assoc, hJ, Matrix.one_mul]
    have he := congrArg (fun Z => matterBlock Z i i) h
    change matterBlock (J * (A ⊗ₖ Matrix.diagonal f)) i i = matterBlock S i i at he
    rw [comparison_block_right_diag, show S = _ from rfl, matterBlock_kronecker,
      Matrix.one_apply_eq, one_smul] at he
    rw [Matrix.mul_assoc,hKω]
    exact (Matrix.smul_mul _ _ _).trans he

/-- The literal reached comparison has a single matter sign operator and
a diagonal mediator sign with one label of each sign at every bus value. -/
theorem ctx_reached_comparison_matter_sign_all_bus (kappa : Comparator)
    (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word) :
    ∃ (K : CMatrix Path Path) (f : Qubit × Fin rest → ℂ),
      (∀ i, f i = 1 ∨ f i = -1) ∧ (∀ b, f (0,b) = -f (1,b)) ∧
      K.IsHermitian ∧ Commute K ctx.ω.matrix ∧ K * K * ctx.ω.matrix = ctx.ω.matrix ∧
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) =
        (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f := by
  obtain ⟨f,hf,hOpp,hFact,A,hWeighted,_⟩ := comparison_sign_factor ctx
    (reached_comparison_on_positive_orders kappa m hB hG hBg e hOrder ctx hω hT)
  have hFix := hFact (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))
  rw [Matrix.mul_one, twice_sign_diagonal f hf] at hFix
  obtain ⟨K,hK,hComm,hKω,hSq⟩ := comparison_matter_sign_from_weighted ctx f hf A hWeighted hFix
  exact ⟨K,f,hf,hOpp,hK,hComm,hSq, by rw [hKω]; exact hWeighted⟩

private theorem terminal_population_contrast (ctx : QuantumContext B)
    (A : CMatrix Path Path) (f : Qubit × B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) =
      A ⊗ₖ Matrix.diagonal f)
    (X : CMatrix (Qubit × B) (Qubit × B)) :
    (∑ k : Qubit × B, (if k.1 = 0 then (1 : ℂ) else -1) *
      (compressedEffect ctx.ω.matrix ctx.T k * X).trace) =
      A.trace * (Matrix.diagonal f * X).trace := by
  let Z := outputOrderSign (M := Qubit × B) Prod.fst
  have h : (∑ k : Qubit × B, (if k.1 = 0 then (1 : ℂ) else -1) *
      (compressedEffect ctx.ω.matrix ctx.T k * X).trace) =
      (Z * (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ)).trace := by
    simp_rw [compressedEffect_trace_eq_diag_sum, Finset.mul_sum]
    simp only [Matrix.trace, Matrix.diag_apply, Z, outputOrderSign, Matrix.diagonal_mul]
    change _ = ∑ x : Path × (Qubit × B), (if x.2.1 = 0 then (1 : ℂ) else -1) *
      (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) x x
    rw [Fintype.sum_prod_type (f := fun x : Path × (Qubit × B) =>
      (if x.2.1 = 0 then (1 : ℂ) else -1) * (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) x x)]
    exact Finset.sum_comm
  rw [h]
  calc
    _ = (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ X)).trace := by
      unfold reachedOrderReflection
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Z, Matrix.mul_assoc]
    _ = ((reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ 1)) *
        ((1 : CMatrix Path Path) ⊗ₖ X)).trace := by
      rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    _ = _ := by rw [hCompare, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.trace_kronecker]

/-- A zero weighted matter sign forces population dependence and hence
Diagonal B1 on any finite bus. -/
theorem ctx_zero_weighted_comparison_bias_isDiagonalB1 (ctx : QuantumContext B)
    (A : CMatrix Path Path) (f : Qubit × B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) =
      A ⊗ₖ Matrix.diagonal f) (hBias : A.trace = 0) : IsDiagonalB1 ctx := by
  rcases quantum_shadow_dichotomy ctx with hd | ⟨_,_,_,_,_,_,hInd⟩
  · exact hd
  have hLI := hInd.comp Option.some (Option.some_injective _)
  let s (i : Qubit × B) : ℝ := if i.1 = 0 then 1 else -1
  have hs : (∑ i, s i • compressedEffect ctx.ω.matrix ctx.T i) = 0 := by
    ext a b
    have h := terminal_population_contrast ctx A f hCompare (matUnit b a)
    simp only [trace_mul_matUnit, hBias, zero_mul] at h
    simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, Matrix.zero_apply]
    convert h using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.1 = 0 <;> simp [s,hi]
  have h0 := (Fintype.linearIndependent_iff.mp hLI) s hs ((0 : Qubit), Classical.choice inferInstance)
  simp [s] at h0

private theorem reached_projector_trace {P : CMatrix Path Path}
    (hP : P.IsHermitian) (hIdem : P * P = P) :
    ∃ r : ℕ, P.trace = (r : ℂ) ∧ (r = 0 → P = 0) := by
  let V := Unitary.conjStarAlgAut ℂ _ (star hP.eigenvectorUnitary)
  let g (i : Path) := (hP.eigenvalues i : ℂ)
  have hDiag : V P = Matrix.diagonal g := hP.conjStarAlgAut_star_eigenvectorUnitary
  have hg (i : Path) : g i = 0 ∨ g i = 1 := by
    have h := congrArg V hIdem
    rw [map_mul, hDiag, Matrix.diagonal_mul_diagonal] at h
    have hi : g i * g i = g i := by
      simpa only [Matrix.diagonal_apply_eq] using congrFun (congrFun h i) i
    have hz : g i * (g i - 1) = 0 := by linear_combination hi
    exact (mul_eq_zero.mp hz).imp id sub_eq_zero.mp
  classical
  let r := (Finset.univ.filter fun i : Path => g i = 1).card
  refine ⟨r, ?_, ?_⟩
  · rw [hP.trace_eq_sum_eigenvalues]
    change ∑ i, g i = (r : ℂ)
    have he (i : Path) : g i = if g i = 1 then 1 else 0 := by
      rcases hg i with h | h <;> simp [h]
    calc
      _ = ∑ i : Path, (if g i = 1 then (1 : ℂ) else 0) :=
        Finset.sum_congr rfl fun i _ => he i
      _ = _ := by rw [← Finset.sum_filter]; simp [r]
  · intro hr
    have hNo (i : Path) : g i ≠ 1 := by
      intro hi
      have mem : i ∈ Finset.univ.filter (fun j : Path => g j = 1) := by simp [hi]
      exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨i, mem⟩)) hr
    apply V.injective
    change V P = V 0
    rw [map_zero, hDiag]
    have he : g = 0 := funext fun i => (hg i).resolve_right (hNo i)
    simp [he]

private theorem reached_matter_sign_of_flat (ω K : CMatrix Path Path)
    (hω : ω.IsHermitian) (hTr : ω.trace = 1) (hFlat : ω * ω = (1 / 2 : ℂ) • ω)
    (hK : K.IsHermitian) (hComm : Commute K ω) (hSq : K * K * ω = ω) :
    K * ω = ω ∨ K * ω = -ω ∨ (K * ω).trace = 0 := by
  let A := K * ω
  have hAH : A.IsHermitian := by
    show (K * ω)ᴴ = K * ω
    rw [Matrix.conjTranspose_mul, hK.eq, hω.eq, hComm.eq]
  have hL : ω * A = (1 / 2 : ℂ) • A := by
    change ω * (K * ω) = _
    rw [← Matrix.mul_assoc, ← hComm.eq, Matrix.mul_assoc, hFlat, Matrix.mul_smul]
  have hR : A * ω = (1 / 2 : ℂ) • A := by
    change (K * ω) * ω = _
    rw [Matrix.mul_assoc, hFlat, Matrix.mul_smul]
  have hA : A * A = (1 / 2 : ℂ) • ω := by
    calc
      _ = (K * K * ω) * ω := by
        dsimp only [A]
        rw [← Matrix.mul_assoc (K * ω), Matrix.mul_assoc K ω K, ← hComm.eq, ← Matrix.mul_assoc]
      _ = _ := by rw [hSq, hFlat]
  have hPlus : (ω + A) * (ω + A) = ω + A := by
    simp only [Matrix.mul_add, Matrix.add_mul, hFlat, hL, hR, hA]
    module
  have hMinus : (ω - A) * (ω - A) = ω - A := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, hFlat, hL, hR, hA]
    module
  obtain ⟨p, hp, hpz⟩ := reached_projector_trace (hω.add hAH) hPlus
  obtain ⟨q, hq, hqz⟩ := reached_projector_trace (hω.sub hAH) hMinus
  rw [Matrix.trace_add, hTr] at hp
  rw [Matrix.trace_sub, hTr] at hq
  have hTotal : (p + q : ℕ) = 2 := by
    exact_mod_cast (show (p : ℂ) + (q : ℂ) = 2 by linear_combination -hp - hq)
  by_cases hP : p = 0
  · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_right (hpz hP)))
  by_cases hQ : q = 0
  · exact Or.inl (sub_eq_zero.mp (hqz hQ)).symm
  have hp1 : p = 1 := by omega
  right; right
  rw [hp1, Nat.cast_one] at hp
  exact add_left_cancel (hp.trans (add_zero (1 : ℂ)).symm)

/-- With equal nonzero matter eigenvalues at rank two, strict B2 excludes
a nonuniform reached matter sign. The normalization of the density and
`ω² = ω/2` encode the two equal eigenvalues. -/
theorem ctx_flat_rank_two_comparison_uniform_all_bus (ctx : QuantumContext B)
    (hFlat : ctx.ω.matrix * ctx.ω.matrix = (1 / 2 : ℂ) • ctx.ω.matrix)
    (K : CMatrix Path Path) (F : Qubit × B → ℂ)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal F)
    (hStrict : ¬ IsDiagonalB1 ctx) :
    K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix := by
  rcases reached_matter_sign_of_flat ctx.ω.matrix K ctx.ω.positive.isHermitian
    ctx.ω.trace_one hFlat hK hComm hSq with hp | hm | hzero
  · exact Or.inl hp
  · exact Or.inr hm
  · exact (hStrict (ctx_zero_weighted_comparison_bias_isDiagonalB1 ctx (K * ctx.ω.matrix) F hCompare hzero)).elim


/-- Uniform matter sign confines all edges to one source sign sector.
Every label in the opposite sector is isolated. -/
theorem ctx_uniform_comparison_single_sign_edges (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : CMatrix Path Path) (f : Qubit × B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b, f (0,b) = -f (1,b))
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hUniform : K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      (∀ i j, H i j ≠ 0 → f i = s ∧ f j = s) ∧
      Fintype.card {i // f i = -s} = Fintype.card B ∧
      ∀ i, f i = -s → ∀ j, compOf H hH j = compOf H hH i → j = i := by
  let Z := outputOrderSign (M := Qubit × B) Prod.fst
  have ht : Z * ctx.T * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) =
      ctx.T * ((K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) := by
    rw [← hCompare]
    unfold reachedOrderReflection
    calc
      _ = (ctx.T * ctx.Tᴴ) * (Z * ctx.T) * (ctx.ω.matrix ⊗ₖ 1) := by
        rw [(ctx.hG_unit _ ctx.hT_mem).2, Matrix.one_mul]
      _ = _ := by simp only [Z, Matrix.mul_assoc]
  have he (a b u v : Qubit × B) (hab : H a b ≠ 0) (huv : H u v ≠ 0) : f a = f u := by
    rcases hUniform with hh | hh
    · exact shadow_edges_same_sign_of_single_matter_sign ctx H hH hDiag hKern f 1 one_ne_zero
        (by simpa only [hh,one_smul] using ht) a b u v hab huv
    · exact shadow_edges_same_sign_of_single_matter_sign ctx H hH hDiag hKern f (-1) (by norm_num)
        (by simpa only [hh,neg_one_smul] using ht) a b u v hab huv
  obtain ⟨a,b,hab⟩ : ∃ a b, H a b ≠ 0 := by
    by_contra! h
    exact hNe (Matrix.ext h)
  have hs : -f a = 1 ∨ -f a = -1 := by rcases hf a with h|h <;> simp [h]
  have hEdge (i j : Qubit × B) (hij : H i j ≠ 0) : f i = f a ∧ f j = f a := by
    have hji : H j i ≠ 0 := by
      intro hz
      have h := congrFun (congrFun hH.eq i) j
      exact hij (by simpa [Matrix.conjTranspose_apply,hz] using h.symm)
    exact ⟨he i j a b hij hab,he j i a b hji hab⟩
  refine ⟨f a,hf a,hEdge,sign_card f hf hOpp _ hs,?_⟩
  intro i hi j hj
  have hne : f i ≠ f a := by rw [hi]; rcases hf a with hz|hz <;> norm_num [hz]
  have h : ∀ k, graphReach H i k → k = i := by
    intro k hk
    induction hk with
    | refl => rfl
    | tail _ ha ih =>
      subst ih
      exact (hne (hEdge _ _ ha.2).1).elim
  exact h j ((compOf_eq_iff H hH i j).mp hj.symm)

/-- In the literal flat rank-two context, every nonzero shadow edge is in
a single source sign sector and the other half of the labels are isolated. -/
theorem ctx_reached_flat_rank_two_single_sign_edges (kappa : Comparator)
    (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (hFlat : ctx.ω.matrix * ctx.ω.matrix = (1 / 2 : ℂ) • ctx.ω.matrix)
    (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ∃ (K : CMatrix Path Path) (f : Qubit × Fin rest → ℂ) (s : ℂ),
      (∀ i, f i = 1 ∨ f i = -1) ∧ (∀ b, f (0,b) = -f (1,b)) ∧
      (K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix) ∧
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) =
        (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f ∧
      (s = 1 ∨ s = -1) ∧ (∀ i j, H i j ≠ 0 → f i = s ∧ f j = s) ∧
      Fintype.card {i // f i = -s} = rest ∧
      ∀ i, f i = -s → ∀ j, compOf H hH j = compOf H hH i → j = i := by
  have hStrict : ¬ IsDiagonalB1 ctx := by
    intro hB1
    apply hNe
    ext i j
    by_cases h : i = j
    · subst j
      exact hDiag i
    · have he := ((hKern _).mp (hB1 j i (Ne.symm h))).2
      rwa [trace_mul_matUnit] at he
  obtain ⟨K,f,hf,hOpp,hK,hComm,hSq,hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hB hG hBg e hOrder ctx hω hT
  have hU := ctx_flat_rank_two_comparison_uniform_all_bus ctx hFlat K f hK hComm hSq hCompare hStrict
  obtain ⟨s,hs,hEdges,hCard,hIso⟩ :=
    ctx_uniform_comparison_single_sign_edges ctx H hH hDiag hNe hKern K f hf hOpp hCompare hU
  exact ⟨K,f,s,hf,hOpp,hU,hCompare,hs,hEdges,hCard.trans (Fintype.card_fin rest),hIso⟩

/-- The transported comparison identity on any admitted word. The left
operator is the terminal reflection transported to that word's output. -/
theorem ctx_comparison_transport_on_probe (ctx : QuantumContext B)
    (A : CMatrix Path Path) (f : Qubit × B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) =
      A ⊗ₖ Matrix.diagonal f)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (X : CMatrix (Qubit × B) (Qubit × B)) :
    (W * reachedOrderReflection ctx * Wᴴ) * (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ) =
      W * (A ⊗ₖ (Matrix.diagonal f * X)) * Wᴴ := by
  let F := Matrix.diagonal f
  let J := reachedOrderReflection ctx
  have hJX : J * (ctx.ω.matrix ⊗ₖ X) = A ⊗ₖ (F * X) := by
    calc
      _ = (J * (ctx.ω.matrix ⊗ₖ 1)) * ((1 : CMatrix Path Path) ⊗ₖ X) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      _ = _ := by rw [hCompare, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  calc
    _ = W * (J * (Wᴴ * W) * (ctx.ω.matrix ⊗ₖ X)) * Wᴴ := by simp only [J, Matrix.mul_assoc]
    _ = _ := by rw [(ctx.hG_unit _ hW).1, Matrix.mul_one, hJX]

/-- The literal reached comparison has zero weighted off-diagonal mediator
blocks. On each diagonal block it acts by the same matter operator, up to
the source sign. The identities hold on the support of the preparation. -/
theorem ctx_reached_comparison_weighted_blocks (ctx : QuantumContext B)
    (K : CMatrix Path Path) (f : Qubit × B → ℂ)
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (i j : Qubit × B) :
    (reachedOrderReflection ctx).submatrix (fun p : Path => (p,i)) (fun q : Path => (q,j)) *
      ctx.ω.matrix = if i = j then f i • (K * ctx.ω.matrix) else 0 := by
  let J := reachedOrderReflection ctx
  have hLeft : matterBlock (J * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B)))) i j =
      matterBlock J i j * ctx.ω.matrix := by
    rw [matterBlock_mul]
    simp_rw [matterBlock_kronecker, Matrix.mul_smul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      rw [Matrix.one_apply_ne hk,zero_smul]
    · simp
  have h := congrArg (fun Y => matterBlock Y i j) hCompare
  change matterBlock (J * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B)))) i j =
    matterBlock ((K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) i j at h
  rw [hLeft,matterBlock_kronecker] at h
  change matterBlock J i j * ctx.ω.matrix = _
  rw [h]
  by_cases hij : i = j <;> simp [hij]

/-- With a uniform edge sign, every rectangular pair of source-sign
blocks of a kernel probe is again in the kernel. -/
theorem ctx_single_sign_kernel_block (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Qubit × B → ℂ) (s : ℂ)
    (hEdge : ∀ i j, H i j ≠ 0 → f i = s ∧ f j = s)
    (X : CMatrix (Qubit × B) (Qubit × B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (a b : ℂ) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T
      (fun i j => if f i = a ∧ f j = b then X i j else 0) := by
  obtain ⟨hd,ht⟩ := (hKern X).mp hX
  let Y : CMatrix (Qubit × B) (Qubit × B) := fun i j => if f i = a ∧ f j = b then X i j else 0
  apply (hKern Y).mpr
  refine ⟨fun i => by simp [Y,hd],?_⟩
  have he : (H * Y).trace = if s = a ∧ s = b then (H * X).trace else 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    split_ifs with hs
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h : H i j = 0
      · rw [h,zero_mul,zero_mul]
      · obtain ⟨he,hf⟩ := hEdge i j h
        rw [show Y j i = X j i by exact if_pos ⟨hf.trans hs.1, he.trans hs.2⟩]
    · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases h : H i j = 0
      · rw [h,zero_mul]
      · obtain ⟨he,hf⟩ := hEdge i j h
        rw [show Y j i = 0 by exact if_neg (fun e => hs ⟨hf.symm.trans e.1, he.symm.trans e.2⟩), mul_zero]
  rw [he,ht,ite_self]


/-- The Site-A branch images of the common pure spectator in Type I form
a basis. The literal temporal same-ray guard supplies the independence. -/
theorem ctx_typeI_clock_spectator_independent (ctx : QuantumContext B)
    (α : Qubit → ℂ) (τ : CMatrix Qubit Qubit) (hτ : τ.PosSemidef)
    (hω : ctx.ω.matrix = Matrix.vecMulVec α (star α) ⊗ₖ τ) :
    LinearIndependent ℂ
      (![(ctx.LA 0) *ᵥ α, (ctx.LA 1) *ᵥ α] : Qubit → Qubit → ℂ) := by
  let u := (ctx.LA 0) *ᵥ α
  let v := (ctx.LA 1) *ᵥ α
  have hNo (z : ℂ) : u ≠ z • v := by
    intro hz
    apply ctx.hTO_not_same_ray_A (fun _ => α) (fun i => if i = 0 then τ else 0)
    · intro i
      by_cases hi : i = 0 <;> simp [hi,hτ,Matrix.PosSemidef.zero]
    · rw [hω,Fin.sum_univ_two]
      simp
    · exact fun _ => ⟨z,hz⟩
  have hv : v ≠ 0 := by
    intro h
    have hz := congrArg (fun w => (ctx.LA 1)ᴴ *ᵥ w) h
    change (ctx.LA 1)ᴴ *ᵥ ((ctx.LA 1) *ᵥ α) = (ctx.LA 1)ᴴ *ᵥ 0 at hz
    rw [Matrix.mulVec_mulVec,(ctx.hLA_unit 1).1,Matrix.one_mulVec,Matrix.mulVec_zero] at hz
    exact hNo 0 (by simp [u,hz])
  change LinearIndependent ℂ (![u,v] : Qubit → Qubit → ℂ)
  apply Fintype.linearIndependent_iff.mpr
  intro w hw i
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at hw
  have h0 : w 0 = 0 := by
    by_contra hn
    apply hNo ((w 0)⁻¹ * (-w 1))
    have he := congrArg (fun x : Qubit → ℂ => (w 0)⁻¹ • x)
      (eq_neg_of_add_eq_zero_left hw)
    change (w 0)⁻¹ • (w 0 • u) = (w 0)⁻¹ • -(w 1 • v) at he
    rwa [smul_smul,inv_mul_cancel₀ hn,one_smul,← neg_smul,smul_smul] at he
  have h1 : w 1 = 0 := by
    rw [h0,zero_smul,zero_add] at hw
    exact (smul_eq_zero.mp hw).resolve_right hv
  fin_cases i
  · exact h0
  · exact h1

/-- The active qubit matter readout resolved by physical output order. -/
def activeOutputOrderMatter
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (τ : CMatrix Qubit Qubit) (X : CMatrix (Qubit × B) (Qubit × B))
    (c : Qubit) : CMatrix Qubit Qubit :=
  fun p q => ∑ b : B, (g * (τ ⊗ₖ X) * gᴴ) (p,c,b) (q,c,b)

omit [Nonempty B] [DecidableEq B] in
private theorem siteB_conj_tensor (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (A τ : CMatrix Qubit Qubit) (X : CMatrix (Qubit × B) (Qubit × B)) :
    localLiftB g * ((A ⊗ₖ τ) ⊗ₖ X) * (localLiftB g)ᴴ =
      (A ⊗ₖ (g * (τ ⊗ₖ X) * gᴴ)).submatrix bgLayout bgLayout := by
  have he : (A ⊗ₖ τ) ⊗ₖ X = (A ⊗ₖ (τ ⊗ₖ X)).submatrix bgLayout bgLayout := by
    ext x y
    simp only [Matrix.kroneckerMap_apply,Matrix.submatrix_apply,bgLayout,Equiv.coe_fn_mk]
    ring
  unfold localLiftB
  rw [he,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

private theorem siteB_left_clock_output_formula (ctx : QuantumContext B)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (A τ : CMatrix Qubit Qubit) (X : CMatrix (Qubit × B) (Qubit × B)) :
    nativeMatterReadout (sharedTemporalOp ctx.LA ctx.LB * localLiftB g) (A ⊗ₖ τ) X =
      ∑ c : Qubit, (ctx.LA c * A * (ctx.LA c)ᴴ) ⊗ₖ
        (ctx.LB c * activeOutputOrderMatter g τ X c * (ctx.LB c)ᴴ) := by
  let D : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) := sharedTemporalOp ctx.LA ctx.LB
  let Y := localLiftB g * ((A ⊗ₖ τ) ⊗ₖ X) * (localLiftB g)ᴴ
  have he : D * localLiftB g * ((A ⊗ₖ τ) ⊗ₖ X) * (D * localLiftB g)ᴴ =
      D * Y * Dᴴ := by simp only [Y,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  unfold nativeMatterReadout
  rw [show sharedTemporalOp ctx.LA ctx.LB = D from rfl,he]
  ext p q
  simp only [partialTraceRight, Fintype.sum_prod_type,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hb (b : B) :
      matterBlock Y (c,b) (c,b) =
        A ⊗ₖ (fun i j => (g * (τ ⊗ₖ X) * gᴴ) (i,c,b) (j,c,b)) := by
    dsimp only [Y]
    rw [siteB_conj_tensor]
    rfl
  have ht (b : B) :
      (D * Y * Dᴴ) (p,c,b) (q,c,b) =
      ((ctx.LA c * A * (ctx.LA c)ᴴ) ⊗ₖ (ctx.LB c *
        (show CMatrix Qubit Qubit from fun i j => (g * (τ ⊗ₖ X) * gᴴ) (i,c,b) (j,c,b)) *
        (ctx.LB c)ᴴ)) p q := by
    have hh := temporal_conj_block ctx 1 Y (c,b) (c,b)
    simp only [pow_one] at hh
    change matterBlock (D * Y * Dᴴ) (c,b) (c,b) = _ at hh
    rw [hb, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul] at hh
    exact congrFun (congrFun hh p) q
  simp_rw [ht, Matrix.kroneckerMap_apply,← Finset.mul_sum]
  have hv : (∑ b : B, (fun i j : Qubit => (g * (τ ⊗ₖ X) * gᴴ) (i,c,b) (j,c,b))) =
      activeOutputOrderMatter g τ X c := by ext i j; rw [Matrix.sum_apply]; rfl
  rw [← hv,Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_apply]

private theorem siteB_left_clock_extract (ctx : QuantumContext B)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (A τ : CMatrix Qubit Qubit) (X : CMatrix (Qubit × B) (Qubit × B))
    (hInd : LinearIndependent ℂ
      (![(ctx.LA 0) * A * (ctx.LA 0)ᴴ, (ctx.LA 1) * A * (ctx.LA 1)ᴴ] : Qubit → CMatrix Qubit Qubit))
    (hRead : nativeMatterReadout (sharedTemporalOp ctx.LA ctx.LB * localLiftB g) (A ⊗ₖ τ) X = 0) :
    ∀ c, activeOutputOrderMatter g τ X c = 0 := by
  rw [siteB_left_clock_output_formula,Fin.sum_univ_two] at hRead
  obtain ⟨h0,h1⟩ := tensor_pair_split_right hInd (p := 1 / 2) (by norm_num) (by norm_num)
    (by rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,← smul_add,hRead,smul_zero])
  have he (c : Qubit) :
      ctx.LB c * activeOutputOrderMatter g τ X c * (ctx.LB c)ᴴ = 0 := by
    fin_cases c
    · exact h0
    · exact h1
  intro c
  have hU := (ctx.hLB_unit c).1
  calc
    _ = (ctx.LB c)ᴴ * (ctx.LB c * activeOutputOrderMatter g τ X c * (ctx.LB c)ᴴ) * ctx.LB c := by
      conv_rhs =>
        calc
          _ = ((ctx.LB c)ᴴ * ctx.LB c) * activeOutputOrderMatter g τ X c *
            ((ctx.LB c)ᴴ * ctx.LB c) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hU, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by rw [he, Matrix.mul_zero, Matrix.zero_mul]

open private conj_vecMulVec_eq from SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion

/-- Left clock insertion forces every physical output-order residual of
a Type I Site-B operation to vanish separately. -/
theorem ctx_typeI_siteB_clock_left_split (ctx : QuantumContext B)
    (α : Qubit → ℂ) (τ : CMatrix Qubit Qubit) (hτ : τ.PosSemidef)
    (hω : ctx.ω.matrix = Matrix.vecMulVec α (star α) ⊗ₖ τ)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftB g ∈ ctx.G)
    (X : CMatrix (Qubit × B) (Qubit × B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    ∀ c, activeOutputOrderMatter g τ X c = 0 := by
  apply siteB_left_clock_extract ctx g (Matrix.vecMulVec α (star α)) τ X
  · rw [conj_vecMulVec_eq,conj_vecMulVec_eq]
    exact independent_pair_projectors (ctx_typeI_clock_spectator_independent ctx α τ hτ hω)
  · rw [← hω]
    exact (ctx.hAnn _ (ctx.hG_mul _ ctx.hD_mem _ hg) X hX).1

/-- Restrict a probe to a single ordered pair of physical source orders. -/
def sourceOrderBlock (X : CMatrix (Qubit × B) (Qubit × B)) (a b : Qubit) :
    CMatrix (Qubit × B) (Qubit × B) :=
  fun i j => if i.1 = a ∧ j.1 = b then X i j else 0

omit [Nonempty B] [Fintype B] [DecidableEq B] in
private theorem sourceOrderBlock_sum (X : CMatrix (Qubit × B) (Qubit × B)) :
    ∑ a : Qubit, ∑ b : Qubit, sourceOrderBlock X a b = X := by
  ext i j
  simp only [Matrix.sum_apply, sourceOrderBlock]
  rw [Finset.sum_eq_single i.1]
  · rw [Finset.sum_eq_single j.1]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

private theorem spectator_outer_expansion_faithful
    (u : Qubit → Qubit → ℂ) (hu : LinearIndependent ℂ u)
    (R : Qubit → Qubit → CMatrix Qubit Qubit)
    (h : (∑ a : Qubit, ∑ b : Qubit, Matrix.vecMulVec (u a) (star (u b)) ⊗ₖ R a b) =
      (0 : CMatrix Path Path)) :
    ∀ a b, R a b = 0 := by
  intro a b
  ext p q
  have hh (y : Qubit) : (∑ i : Qubit, (∑ j : Qubit, R i j p q * star (u j y)) • u i) = 0 := by
    funext x
    have he := congrFun (congrFun h (x,p)) (y,q)
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,Pi.star_apply,
      Matrix.zero_apply] at he
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Finset.sum_mul]
    convert he using 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have he : (∑ j : Qubit, star (R a j p q) • u j) = 0 := by
    funext y
    have hf := (Fintype.linearIndependent_iff.mp hu) _ (hh y) a
    have ht := congrArg star hf
    simpa only [star_sum,star_mul',star_star,star_zero,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,Pi.zero_apply,mul_comm] using ht
  exact star_eq_zero.mp ((Fintype.linearIndependent_iff.mp hu) _ he b)

/-- Right clock insertion splits all four source-order pairs on every
Type I kernel probe. The four cuts need no separate kernel hypotheses. -/
theorem ctx_typeI_siteB_clock_right_split (ctx : QuantumContext B)
    (α : Qubit → ℂ) (τ : CMatrix Qubit Qubit) (hτ : τ.PosSemidef)
    (hω : ctx.ω.matrix = Matrix.vecMulVec α (star α) ⊗ₖ τ)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftB g ∈ ctx.G)
    (X : CMatrix (Qubit × B) (Qubit × B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (a b : Qubit) :
    activeMatterReadout g (ctx.LB a * τ * (ctx.LB b)ᴴ) (sourceOrderBlock X a b) = 0 := by
  let D : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) := sharedTemporalOp ctx.LA ctx.LB
  let u (c : Qubit) := ctx.LA c *ᵥ α
  have hu : LinearIndependent ℂ u := by
    have he : u = ![u 0,u 1] := by funext c; fin_cases c <;> rfl
    rw [he]
    exact ctx_typeI_clock_spectator_independent ctx α τ hτ hω
  let R (a b : Qubit) := activeMatterReadout g (ctx.LB a * τ * (ctx.LB b)ᴴ) (sourceOrderBlock X a b)
  let F := nativeMatterReadoutLinear (localLiftB g * D) ctx.ω.matrix
  have hZero : F X = 0 := (ctx.hAnn _ (ctx.hG_mul _ hg _ ctx.hD_mem) X hX).1
  have hBlock (a b : Qubit) :
      F (sourceOrderBlock X a b) = Matrix.vecMulVec (u a) (star (u b)) ⊗ₖ R a b := by
    have hs (i j : Qubit × B) (h : sourceOrderBlock X a b i j ≠ 0) : i.1 = a ∧ j.1 = b := by
      by_contra hn
      exact h (if_neg hn)
    have ht := temporal_right_supported_readout ctx 1 (localLiftB g) ctx.ω.matrix
      (sourceOrderBlock X a b) a b hs
    simp only [pow_one] at ht
    change nativeMatterReadout (localLiftB g * D) ctx.ω.matrix (sourceOrderBlock X a b) = _
    rw [ht,hω,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul,conj_vecMulVec_eq,siteB_product_readout]
  conv_lhs at hZero => rw [← sourceOrderBlock_sum X]
  simp only [map_sum,hBlock] at hZero
  exact spectator_outer_expansion_faithful u hu R hZero a b

/-- A clock on each side splits the output orders on a fixed input-order
pair whenever the two transported spectator operators are independent. -/
theorem ctx_typeI_siteB_clock_sandwich_split (ctx : QuantumContext B)
    (α : Qubit → ℂ) (τ : CMatrix Qubit Qubit)
    (hω : ctx.ω.matrix = Matrix.vecMulVec α (star α) ⊗ₖ τ)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftB g ∈ ctx.G)
    (X : CMatrix (Qubit × B) (Qubit × B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (a b : Qubit) (hs : ∀ i j, X i j ≠ 0 → i.1 = a ∧ j.1 = b)
    (hInd : let A := Matrix.vecMulVec (ctx.LA a *ᵥ α) (star (ctx.LA b *ᵥ α))
      LinearIndependent ℂ
      (![(ctx.LA 0) * A * (ctx.LA 0)ᴴ, (ctx.LA 1) * A * (ctx.LA 1)ᴴ] : Qubit → CMatrix Qubit Qubit)) :
    ∀ c, activeOutputOrderMatter g (ctx.LB a * τ * (ctx.LB b)ᴴ) X c = 0 := by
  let D : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) := sharedTemporalOp ctx.LA ctx.LB
  let A := Matrix.vecMulVec (ctx.LA a *ᵥ α) (star (ctx.LA b *ᵥ α))
  apply siteB_left_clock_extract ctx g A _ X hInd
  have ht := temporal_right_supported_readout ctx 1 (D * localLiftB g) ctx.ω.matrix X a b hs
  simp only [pow_one] at ht
  have hRead := (ctx.hAnn _ (ctx.hG_mul _ (ctx.hG_mul _ ctx.hD_mem _ hg) _ ctx.hD_mem) X hX).1
  change nativeMatterReadout ((D * localLiftB g) * D) ctx.ω.matrix X = 0 at hRead
  rw [ht,hω,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul,conj_vecMulVec_eq] at hRead
  exact hRead

/-- A cross-order matrix unit has zero right-twisted active response even
when the matrix unit itself is visible to the one-phase shadow. -/
theorem ctx_typeI_siteB_clock_cross_order_unit (ctx : QuantumContext B)
    (α : Qubit → ℂ) (τ : CMatrix Qubit Qubit) (hτ : τ.PosSemidef)
    (hω : ctx.ω.matrix = Matrix.vecMulVec α (star α) ⊗ₖ τ)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftB g ∈ ctx.G)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ k, X k k = 0) ∧ (H * X).trace = 0)
    (i j : Qubit × B) (hij : i.1 ≠ j.1) :
    activeMatterReadout g (ctx.LB i.1 * τ * (ctx.LB j.1)ᴴ) (matUnit i j) = 0 := by
  let z := H j i
  let w := H i j
  let Y := matUnit i j - (z / w) • matUnit j i
  have hne : i ≠ j := fun h => hij (congrArg Prod.fst h)
  have hY : InQuantumShadowKernel ctx.ω.matrix ctx.T Y := by
    apply (hKern Y).mpr
    constructor
    · intro k
      simp [Y, matUnit, show ¬ (k = i ∧ k = j) from fun h => hne (h.1.symm.trans h.2),
        show ¬ (k = j ∧ k = i) from fun h => hne (h.2.symm.trans h.1)]
    · simp only [Y,Matrix.mul_sub,Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_smul,
        trace_mul_matUnit,smul_eq_mul]
      change z - z / w * w = 0
      by_cases hw : w = 0
      · have hZ : z = 0 := by
          have he := congrFun (congrFun hH.eq j) i
          simpa [Matrix.conjTranspose_apply, show H i j = 0 from hw] using he.symm
        simp [hw,hZ]
      · rw [div_mul_cancel₀ _ hw,sub_self]
  have hCut : sourceOrderBlock Y i.1 j.1 = matUnit i j := by
    ext k l
    by_cases hi : k = i ∧ l = j
    · obtain ⟨rfl,rfl⟩ := hi
      simp [sourceOrderBlock,Y,matUnit,hne]
    · by_cases hr : k = j ∧ l = i
      · obtain ⟨rfl,rfl⟩ := hr
        simp [sourceOrderBlock,matUnit,Ne.symm hij,hne]
      · simp [sourceOrderBlock,Y,matUnit,hi,hr]
  simpa only [hCut] using ctx_typeI_siteB_clock_right_split ctx α τ hτ hω g hg Y hY i.1 j.1

private theorem qubit_commuting_hermitian_eigenbasis (U A : CMatrix Qubit Qubit)
    (hA : A.IsHermitian) (hComm : Commute A U)
    (hNon : ∀ s : ℂ, A ≠ s • (1 : CMatrix Qubit Qubit)) :
    ∃ (u : Qubit → Qubit → ℂ) (μ : Qubit → ℂ),
      (∑ i : Qubit, Matrix.vecMulVec (u i) (star (u i)) = 1) ∧
      ∀ i, U *ᵥ u i = μ i • u i := by
  let V : CMatrix Qubit Qubit := hA.eigenvectorUnitary
  let F := Unitary.conjStarAlgAut ℂ _ (star hA.eigenvectorUnitary)
  let d (i : Qubit) := (hA.eigenvalues i : ℂ)
  have hD : F A = Matrix.diagonal d := hA.conjStarAlgAut_star_eigenvectorUnitary
  have hV : V * Vᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hDistinct : d 0 ≠ d 1 := by
    intro h
    apply hNon (d 0)
    apply F.injective
    change F A = F (d 0 • 1)
    rw [hD,map_smul,map_one,← Matrix.diagonal_one,← Matrix.diagonal_smul]
    congr 1
    funext i
    fin_cases i
    · simp
    · simpa using h.symm
  have hFComm := congrArg F hComm.eq
  rw [map_mul,map_mul,hD] at hFComm
  let μ (i : Qubit) := F U i i
  have hDiag : F U = Matrix.diagonal μ := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [μ]
    · have h : d i ≠ d j := by
        have hs (k : Qubit) : k = 0 ∨ k = 1 := by fin_cases k <;> decide
        rcases hs i with rfl | rfl <;> rcases hs j with rfl | rfl
        · exact (hij rfl).elim
        · exact hDistinct
        · exact fun he => hDistinct he.symm
        · exact (hij rfl).elim
      have he := congrFun (congrFun hFComm i) j
      simp only [Matrix.diagonal_mul,Matrix.mul_diagonal] at he
      have hz : (d i - d j) * F U i j = 0 := by linear_combination he
      simpa only [Matrix.diagonal_apply_ne _ hij] using (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h)
  let u (i : Qubit) : Qubit → ℂ := Matrix.col V i
  have hUV : U * V = V * Matrix.diagonal μ := by
    have h : Vᴴ * U * V = Matrix.diagonal μ := by
      simpa only [F,Unitary.conjStarAlgAut_apply,Unitary.coe_star,star_star,
        Matrix.star_eq_conjTranspose,Matrix.conjTranspose_conjTranspose] using hDiag
    rw [← h,← Matrix.mul_assoc,← Matrix.mul_assoc,hV,Matrix.one_mul]
  refine ⟨u,μ,?_,?_⟩
  · ext p q
    have he := congrFun (congrFun hV p) q
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.sum_apply,
      Matrix.vecMulVec_apply,Matrix.col,Pi.star_apply,u] using he
  · intro i
    funext p
    have he := congrFun (congrFun hUV p) i
    change (U * V) p i = (V * Matrix.diagonal μ) p i at he
    rw [Matrix.mul_diagonal] at he
    simpa only [Matrix.mul_apply,Matrix.mulVec,dotProduct,Matrix.col,Matrix.transpose_apply,
      Pi.smul_apply,smul_eq_mul,mul_comm,u] using he

private theorem qubit_nonscalar_unitary_eigenbasis (U : CMatrix Qubit Qubit)
    (hU : Uᴴ * U = 1) (hNon : ∀ s : ℂ, U ≠ s • (1 : CMatrix Qubit Qubit)) :
    ∃ (u : Qubit → Qubit → ℂ) (μ : Qubit → ℂ),
      (∑ i : Qubit, Matrix.vecMulVec (u i) (star (u i)) = 1) ∧
      ∀ i, U *ᵥ u i = μ i • u i := by
  let A := U + Uᴴ
  let C := Complex.I • (U - Uᴴ)
  have hU' := mul_eq_one_comm.mp hU
  have ha : A.IsHermitian := by
    show Aᴴ = A
    simp [A,add_comm]
  have hc : C.IsHermitian := by
    show Cᴴ = C
    simp only [C,Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose,Complex.star_def,Complex.conj_I]
    module
  have hab : Commute A U := by
    show A * U = U * A
    simp only [A,Matrix.add_mul,Matrix.mul_add,hU,hU']
  have hcb : Commute C U := by
    show C * U = U * C
    simp only [C,Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_sub,hU,hU']
  by_cases hna : ∀ s : ℂ, A ≠ s • (1 : CMatrix Qubit Qubit)
  · exact qubit_commuting_hermitian_eigenbasis U A ha hab hna
  · push_neg at hna
    obtain ⟨a,ha'⟩ := hna
    apply qubit_commuting_hermitian_eigenbasis U C hc hcb
    intro c hc'
    apply hNon ((a - Complex.I * c) / 2)
    have hEq : U = (1 / 2 : ℂ) • A - (Complex.I / 2 : ℂ) • C := by
      rw [show C = Complex.I • (U - Uᴴ) from rfl,smul_smul,
        show (Complex.I / 2 : ℂ) * Complex.I = -(1 / 2 : ℂ) by
          rw [div_mul_eq_mul_div,Complex.I_mul_I]; ring]
      dsimp only [A]
      module
    rw [hEq,ha',hc',smul_smul,smul_smul,← sub_smul]
    congr 1
    ring

/-- The literal temporal guard excludes a pure Site-A spectator tensored
with a scalar Site-B state. -/
theorem ctx_typeI_scalar_siteB_excluded (ctx : QuantumContext B)
    (σ : CMatrix Qubit Qubit) (hσ : σ.PosSemidef) :
    ctx.ω.matrix ≠ σ ⊗ₖ (1 : CMatrix Qubit Qubit) := by
  intro hω
  let U := (ctx.LB 1)ᴴ * ctx.LB 0
  have hU : Uᴴ * U = 1 := by
    dsimp only [U]
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc ((ctx.LB 0)ᴴ),← Matrix.mul_assoc (ctx.LB 1),
      (ctx.hLB_unit 1).2,Matrix.one_mul,(ctx.hLB_unit 0).1]
  have hNon (s : ℂ) : U ≠ s • (1 : CMatrix Qubit Qubit) := by
    intro h
    apply ctx.hTO_not_prop.2 s
    have he := congrArg (fun V : CMatrix Qubit Qubit => ctx.LB 1 * V) h
    change ctx.LB 1 * ((ctx.LB 1)ᴴ * ctx.LB 0) = ctx.LB 1 * (s • 1) at he
    rwa [← Matrix.mul_assoc,(ctx.hLB_unit 1).2,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one] at he
  obtain ⟨u,μ,hSum,hEig⟩ := qubit_nonscalar_unitary_eigenbasis U hU hNon
  apply ctx.hTO_not_same_ray_B (fun _ => σ) u (fun _ => hσ)
  · rw [hω,← hSum,Fin.sum_univ_two,Fin.sum_univ_two,Matrix.kronecker_add]
  · intro i
    refine ⟨μ i,?_⟩
    have he := congrArg (fun v => ctx.LB 1 *ᵥ v) (hEig i)
    change ctx.LB 1 *ᵥ (U *ᵥ u i) = ctx.LB 1 *ᵥ (μ i • u i) at he
    dsimp only [U] at he
    rwa [Matrix.mulVec_mulVec,← Matrix.mul_assoc,(ctx.hLB_unit 1).2,
      Matrix.one_mul,Matrix.mulVec_smul] at he

/-- A Type I product with an invertible active factor cannot be flat in a
literal context. Equal global eigenvalues would make the active factor scalar. -/
theorem ctx_typeI_flat_siteB_excluded (ctx : QuantumContext B)
    (α : Qubit → ℂ) (τ : CMatrix Qubit Qubit) (hτ : IsUnit τ)
    (hω : ctx.ω.matrix = Matrix.vecMulVec α (star α) ⊗ₖ τ) :
    ctx.ω.matrix * ctx.ω.matrix ≠ (1 / 2 : ℂ) • ctx.ω.matrix := by
  intro hFlat
  let P := Matrix.vecMulVec α (star α)
  let c := star α ⬝ᵥ α
  have hp : P * P = c • P := by
    rw [Matrix.vecMulVec_mul_vecMulVec,Matrix.vecMulVec_smul]
  have hpNe : P ≠ 0 := by
    intro h
    rw [show Matrix.vecMulVec α (star α) = P from rfl,h,Matrix.zero_kronecker] at hω
    have he := congrArg Matrix.trace hω
    rw [ctx.ω.trace_one,Matrix.trace_zero] at he
    exact one_ne_zero he
  rw [hω,← Matrix.mul_kronecker_mul,show Matrix.vecMulVec α (star α) = P from rfl,
    hp,Matrix.smul_kronecker,← Matrix.kronecker_smul,← Matrix.kronecker_smul] at hFlat
  obtain ⟨i,j,hij⟩ : ∃ i j, P i j ≠ 0 := by
    by_contra! h
    exact hpNe (Matrix.ext h)
  have he : c • (τ * τ) = (1 / 2 : ℂ) • τ := by
    ext a b
    have hh := congrFun (congrFun hFlat (i,a)) (j,b)
    apply mul_left_cancel₀ hij
    exact hh
  rw [← Matrix.smul_mul,show (1 / 2 : ℂ) • τ = ((1 / 2 : ℂ) • (1 : CMatrix Qubit Qubit)) * τ
    by rw [Matrix.smul_mul,Matrix.one_mul]] at he
  have hScale := hτ.mul_right_cancel he
  have hc : c ≠ 0 := by
    intro hz
    have h := congrFun (congrFun hScale 0) 0
    norm_num [hz,Matrix.one_apply] at h
  have hτScale : τ = (1 / 2 / c : ℂ) • (1 : CMatrix Qubit Qubit) := by
    have h := congrArg (fun X : CMatrix Qubit Qubit => c⁻¹ • X) hScale
    change c⁻¹ • (c • τ) = c⁻¹ • ((1 / 2 : ℂ) • (1 : CMatrix Qubit Qubit)) at h
    rw [smul_smul,smul_smul,inv_mul_cancel₀ hc,one_smul,div_eq_mul_inv,mul_comm (1 / 2 : ℂ)] at *
    exact h
  let σ := (1 / 2 / c : ℂ) • P
  have hσEq : ctx.ω.matrix = σ ⊗ₖ (1 : CMatrix Qubit Qubit) := by
    rw [hω,hτScale,Matrix.kronecker_smul,Matrix.smul_kronecker]
  have hσ : σ.PosSemidef := by
    have h := ctx.ω.positive.submatrix (fun i : Qubit => (i,0))
    rw [hσEq] at h
    convert h using 1
    ext i j
    simp [Matrix.submatrix_apply,Matrix.kroneckerMap_apply]
  exact ctx_typeI_scalar_siteB_excluded ctx σ hσ hσEq

/-- The symmetric flat Type I preparation with a pure Site-B spectator
is also excluded by the literal temporal guard. -/
theorem ctx_typeI_flat_siteA_excluded (ctx : QuantumContext B)
    (β : Qubit → ℂ) (τ : CMatrix Qubit Qubit) (hτ : IsUnit τ)
    (hω : ctx.ω.matrix = τ ⊗ₖ Matrix.vecMulVec β (star β)) :
    ctx.ω.matrix * ctx.ω.matrix ≠ (1 / 2 : ℂ) • ctx.ω.matrix := by
  intro hFlat
  have hω' : ctx.swap.ω.matrix = Matrix.vecMulVec β (star β) ⊗ₖ τ := by
    change swapPathMatrix ctx.ω.matrix = _
    rw [hω,swapPathMatrix_kronecker]
  apply ctx_typeI_flat_siteB_excluded ctx.swap β τ hτ hω'
  change swapPathMatrix ctx.ω.matrix * swapPathMatrix ctx.ω.matrix =
    (1 / 2 : ℂ) • swapPathMatrix ctx.ω.matrix
  have h := congrArg swapPathMatrix hFlat
  change (ctx.ω.matrix * ctx.ω.matrix).submatrix (Equiv.prodComm Qubit Qubit)
    (Equiv.prodComm Qubit Qubit) = _ at h
  let e := Equiv.prodComm Qubit Qubit
  rw [← Matrix.submatrix_mul_equiv ctx.ω.matrix ctx.ω.matrix e e e] at h
  exact h

section LabelPermutation

private def labelMatrix {P M : Type*} [DecidableEq M] (π : Equiv.Perm M)
    (L : M → CMatrix P P) : CMatrix (P × M) (P × M) :=
  fun i j => if i.2 = π j.2 then L j.2 i.1 j.1 else 0

private theorem labelMatrix_mul {P M : Type*} [Fintype P] [Fintype M] [DecidableEq M]
    (π σ : Equiv.Perm M) (L R : M → CMatrix P P) :
    labelMatrix π L * labelMatrix σ R =
      labelMatrix (σ.trans π) (fun j => L (σ j) * R j) := by
  ext ⟨p,i⟩ ⟨q,j⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [labelMatrix,Equiv.trans_apply]
  by_cases hi : i = π (σ j)
  · rw [if_pos hi,Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single (σ j)]
    · simp [hi]
    · intro m _ hm
      simp [hm]
    · simp
  · rw [if_neg hi]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun m _ => ?_
    by_cases hm : m = σ j
    · simp [hm,hi]
    · simp [hm]

private theorem labelMatrix_adjoint {P M : Type*} [DecidableEq M] (π : Equiv.Perm M)
    (L : M → CMatrix P P) :
    (labelMatrix π L)ᴴ = labelMatrix π.symm (fun j => (L (π.symm j))ᴴ) := by
  ext ⟨p,i⟩ ⟨q,j⟩
  by_cases h : i = π.symm j
  · simp [Matrix.conjTranspose_apply,labelMatrix,h]
  · have hj : j ≠ π i := fun he => h ((π.symm_apply_eq.mpr he).symm)
    simp [Matrix.conjTranspose_apply,labelMatrix,h,hj]

private theorem labelMatrix_one {P M : Type*} [DecidableEq P] [DecidableEq M] :
    labelMatrix (Equiv.refl M) (fun _ => (1 : CMatrix P P)) = 1 := by
  ext ⟨p,i⟩ ⟨q,j⟩
  by_cases hi : i = j <;> simp [labelMatrix,Matrix.one_apply,Prod.ext_iff,hi]

private theorem labelMatrix_conj_readout_block {P M : Type*}
    [Fintype P] [Fintype M] [DecidableEq M] (π : Equiv.Perm M) (L : M → CMatrix P P)
    (ω : CMatrix P P) (X : CMatrix M M) (p q : P) (i : M) :
    (labelMatrix π L * (ω ⊗ₖ X) * (labelMatrix π L)ᴴ) (p,π i) (q,π i) =
      X i i * (L i * ω * (L i)ᴴ) p q := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, labelMatrix]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single i]
  · simp only [ite_true]
    have he (l : P) :
        (∑ j : M, (if π i = π j then L j p l else 0) * (ω l k * X j i)) =
          L i p l * (ω l k * X i i) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [π.injective.ne (Ne.symm hji)]
      · simp
    simp only [he, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  · intro j _ hji
    simp [π.injective.ne (Ne.symm hji)]
  · simp

omit [Nonempty B] in
private theorem labelMatrix_active_slice
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (π : Equiv.Perm (Qubit × B))
    (h : ∀ i j, i.2 ≠ π j.2 → g i j = 0) (hU : gᴴ * g = 1) :
    ∃ L : (Qubit × B) → CMatrix Qubit Qubit, g = labelMatrix π L ∧
      ∀ j, (L j)ᴴ * L j = 1 := by
  let L (j : Qubit × B) : CMatrix Qubit Qubit := fun a b => g (a,π j) (b,j)
  have hForm : g = labelMatrix π L := by
    ext i j
    by_cases he : i.2 = π j.2
    · cases i
      cases j
      simp only [labelMatrix] at *
      subst_vars
      rw [if_pos rfl]
    · rw [h _ _ he]
      exact (if_neg he).symm
  refine ⟨L,hForm,fun j => ?_⟩
  rw [hForm,labelMatrix_adjoint,labelMatrix_mul,← labelMatrix_one (P := Qubit)] at hU
  ext a b
  have he := congrFun (congrFun hU (a,j)) (b,j)
  simpa [labelMatrix] using he

omit [Nonempty B] [Fintype B] in
private theorem labelMatrix_liftA (π : Equiv.Perm (Qubit × B))
    (L : (Qubit × B) → CMatrix Qubit Qubit) :
    localLiftA (labelMatrix π L) =
      labelMatrix π (fun j => L j ⊗ₖ (1 : CMatrix Qubit Qubit)) := by
  ext ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
  by_cases hi : i = π j <;> by_cases hb : b = d <;>
    simp [HeadlineShadowGQFTExclusion.localLiftA_apply,labelMatrix,hi,hb]

omit [Nonempty B] [Fintype B] in
private theorem labelMatrix_liftB (π : Equiv.Perm (Qubit × B))
    (L : (Qubit × B) → CMatrix Qubit Qubit) :
    localLiftB (labelMatrix π L) =
      labelMatrix π (fun j => (1 : CMatrix Qubit Qubit) ⊗ₖ L j) := by
  ext ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
  by_cases hi : i = π j <;> by_cases ha : a = c <;>
    simp [HeadlineShadowGQFTExclusion.localLiftB_apply,labelMatrix,hi,ha]

private theorem qubit_unitary_mul {U V : CMatrix Qubit Qubit}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) : (U * V)ᴴ * (U * V) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Vᴴ, ← Matrix.mul_assoc Uᴴ,
    hU, Matrix.one_mul, hV]

/-- A local letter permits one mediator permutation shared by both active
qubit inputs. Unitarity of its occupied blocks follows from admission. -/
def HasLabelPermutation (l : LocalLetter B) : Prop :=
  match l with
  | .siteA g | .siteB g =>
    ∃ π : Equiv.Perm (Qubit × B), ∀ i j, i.2 ≠ π j.2 → g i j = 0

private theorem localCircuit_labelMatrix (ctx : QuantumContext B) (word : List (LocalLetter B))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hLabel : ∀ l ∈ word, HasLabelPermutation l) :
    ∃ (π : Equiv.Perm (Qubit × B)) (U V : (Qubit × B) → CMatrix Qubit Qubit),
      (∀ i, (U i)ᴴ * U i = 1) ∧ (∀ i, (V i)ᴴ * V i = 1) ∧
      localCircuit word = labelMatrix π (fun i => U i ⊗ₖ V i) := by
  induction word with
  | nil =>
    refine ⟨Equiv.refl _, fun _ => 1, fun _ => 1, by simp, by simp, ?_⟩
    simpa only [Matrix.one_kronecker_one,localCircuit] using
      (labelMatrix_one (P := Path) (M := Qubit × B)).symm
  | cons l word ih =>
    obtain ⟨π,U,V,hU,hV,hWord⟩ := ih
      (fun k hk => hMem k (List.mem_cons_of_mem _ hk))
      (fun k hk => hLabel k (List.mem_cons_of_mem _ hk))
    have hAdmit := hMem l (List.mem_cons_self ..)
    have hSupp := hLabel l (List.mem_cons_self ..)
    cases l with
    | siteA g =>
      obtain ⟨σ,hσ⟩ := hSupp
      obtain ⟨L,hg,hL⟩ := labelMatrix_active_slice g σ hσ
        (activeUnitary_of_admitted_lift ctx g (Or.inl hAdmit))
      refine ⟨σ.trans π, (fun j => U (σ j) * L j), (fun j => V (σ j)),
        (fun j => qubit_unitary_mul (hU (σ j)) (hL j)), (fun j => hV (σ j)),?_⟩
      rw [localCircuit,hWord,LocalLetter.toMatrix,hg,labelMatrix_liftA,labelMatrix_mul]
      simp only [← Matrix.mul_kronecker_mul,Matrix.mul_one]
    | siteB g =>
      obtain ⟨σ,hσ⟩ := hSupp
      obtain ⟨L,hg,hL⟩ := labelMatrix_active_slice g σ hσ
        (activeUnitary_of_admitted_lift ctx g (Or.inr hAdmit))
      refine ⟨σ.trans π, (fun j => U (σ j)), (fun j => V (σ j) * L j),
        (fun j => hU (σ j)), (fun j => qubit_unitary_mul (hV (σ j)) (hL j)),?_⟩
      rw [localCircuit,hWord,LocalLetter.toMatrix,hg,labelMatrix_liftB,labelMatrix_mul]
      simp only [← Matrix.mul_kronecker_mul,Matrix.mul_one]

/-- A word of label-permuting local letters gives one local-unitary
conjugate per input label, with weights given by the input populations. -/
theorem ctx_label_permutation_word_convex (ctx : QuantumContext B) (word : List (LocalLetter B))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G) (hLabel : ∀ l ∈ word, HasLabelPermutation l)
    (hT : localCircuit word = ctx.T) :
    ∃ (U V : (Qubit × B) → CMatrix Qubit Qubit),
      (∀ i, (U i)ᴴ * U i = 1) ∧ (∀ i, (V i)ᴴ * V i = 1) ∧
      ∀ ρ : Density (Qubit × B),
        (∀ i, 0 ≤ (ρ.matrix i i).re) ∧ (∑ i, (ρ.matrix i i).re) = 1 ∧
        terminalMatter ctx ρ.matrix =
          ∑ i, (ρ.matrix i i).re • ((U i ⊗ₖ V i) * ctx.ω.matrix * (U i ⊗ₖ V i)ᴴ) := by
  obtain ⟨π,U,V,hU,hV,hWord⟩ := localCircuit_labelMatrix ctx word hMem hLabel
  rw [hT] at hWord
  refine ⟨U,V,hU,hV,fun ρ => ⟨fun i => (Complex.nonneg_iff.mp (ρ.positive.diag_nonneg (i := i))).1,?_,?_⟩⟩
  · have h := congrArg Complex.re ρ.trace_one
    simpa only [Matrix.trace,Matrix.diag_apply,Complex.re_sum,Complex.one_re] using h
  · ext p q
    change (∑ j, (ctx.T * (ctx.ω.matrix ⊗ₖ ρ.matrix) * ctx.Tᴴ) (p,j) (q,j)) = _
    rw [← Equiv.sum_comp π]
    simp only [hWord,labelMatrix_conj_readout_block, Matrix.sum_apply, Matrix.smul_apply,
      Complex.real_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : ρ.matrix j j = ((ρ.matrix j j).re : ℂ) := by
      apply Complex.ext
      · simp
      · simpa using (Complex.nonneg_iff.mp (ρ.positive.diag_nonneg (i := j))).2.symm
    congr 1

/-- Label-permuting words give Diagonal B1 and preserve separability and
PPT at arbitrary depth on the literal input matter state. -/
theorem ctx_label_permutation_word_diagonal_sep_ppt (ctx : QuantumContext B)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hLabel : ∀ l ∈ word, HasLabelPermutation l) (hT : localCircuit word = ctx.T) :
    IsDiagonalB1 ctx ∧ ∀ ρ : Density (Qubit × B),
      IsPSDProductSum (terminalMatter ctx ρ.matrix) ∧
      (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef := by
  obtain ⟨π,U,V,_,_,hWord⟩ := localCircuit_labelMatrix ctx word hMem hLabel
  rw [hT] at hWord
  constructor
  · intro i j hij
    have hd (k : Qubit × B) : matUnit i j k k = 0 := by
      simp [matUnit, show ¬ (k = i ∧ k = j) from fun h => hij (h.1.symm.trans h.2)]
    constructor
    · intro k
      have hk : π (π.symm k) = k := π.apply_symm_apply k
      rw [compressedEffect_trace_eq_diag_sum, ← hk]
      simp only [hWord, labelMatrix_conj_readout_block, hd, zero_mul, Finset.sum_const_zero]
    · intro c
      rw [trace_orderProj_mul]
      simp only [hd,Finset.sum_const_zero]
  · obtain ⟨A,C,_,_,hConvex⟩ := ctx_label_permutation_word_convex ctx word hMem hLabel hT
    intro ρ
    have hs : IsPSDProductSum (terminalMatter ctx ρ.matrix) := by
      obtain ⟨hNonneg,_,hSum⟩ := hConvex ρ
      rw [hSum]
      refine Finset.sum_induction _ IsPSDProductSum
        (fun _ _ hx hy => isPSDProductSum_add hx hy) isPSDProductSum_zero fun i _ => ?_
      exact isPSDProductSum_smul (hNonneg i) (isPSDProductSum_conj_local (A i) (C i)
        (isPSDProductSum_of_separable ctx.hSep))
    exact ⟨hs,isPSDProductSum_ppt hs⟩

end LabelPermutation

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose
