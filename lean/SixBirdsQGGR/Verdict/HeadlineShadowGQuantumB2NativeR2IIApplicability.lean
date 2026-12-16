import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IIFinal
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIOrderSpan

/-! Preparation-preserving terminals in the strict rank-two II branch. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators Classical ComplexOrder Kronecker Matrix

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IIApplicability

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Full
open HeadlineShadowGQuantumB2NativeR2IIFinish
open Unitary

open private population_projector_eq_diagonal from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IIFinal

private abbrev Matter := CMatrix Path Path
private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private def orderWeight (k : Label B) : ℂ := if k.1 = 0 then 1 else -1

omit [Fintype B] [Nonempty B] in
private theorem outputOrderSign_tensor :
    (outputOrderSign Prod.fst : Gate B) = (1 : Matter) ⊗ₖ Matrix.diagonal orderWeight := by
  ext ⟨p,i⟩ ⟨q,j⟩
  by_cases hp : p = q <;> by_cases hi : i = j <;>
    simp [orderWeight, outputOrderSign, hp, hi]

omit [Nonempty B] in
private theorem weighted_population_effects (ω : Matter) (T : Gate B) (d : Label B → ℂ)
    (i j : Label B) :
    (∑ k, d k • compressedEffect ω T k) i j =
      ∑ p : Path, ((ω ⊗ₖ (1 : BusMat B)) *
        (Tᴴ * ((1 : Matter) ⊗ₖ Matrix.diagonal d) * T)) (p,i) (p,j) := by
  have hD : ((1 : Matter) ⊗ₖ Matrix.diagonal d : Gate B) =
      ∑ k : Label B, d k • ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) := by
    ext ⟨p,a⟩ ⟨q,b⟩
    by_cases hp : p = q
    · subst q
      by_cases ha : a = b
      · subst b
        simp [population_projector_eq_diagonal, Matrix.kroneckerMap_apply, Matrix.sum_apply,
          Matrix.smul_apply, smul_eq_mul]
      · simp [population_projector_eq_diagonal, Matrix.kroneckerMap_apply, Matrix.sum_apply,
          Matrix.smul_apply, smul_eq_mul, ha]
    · simp [population_projector_eq_diagonal, Matrix.kroneckerMap_apply, Matrix.sum_apply,
        Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, hp]
  let P (k : Label B) : Gate B := Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single k k 1) * T
  have hEffect (k : Label B) :
      compressedEffect ω T k i j =
        ∑ p : Path, ((ω ⊗ₖ (1 : BusMat B)) * P k) (p,i) (p,j) := by
    unfold compressedEffect
    apply Finset.sum_congr rfl
    intro p _
    conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.sum_eq_single i]
    · simp [P]
    · intro l _ hl
      simp [Ne.symm hl]
    · simp
  have hPull : Tᴴ * ((1 : Matter) ⊗ₖ Matrix.diagonal d) * T =
      ∑ k : Label B, d k • P k := by
    rw [hD, Matrix.mul_sum, Matrix.sum_mul]
    simp only [P, Matrix.mul_smul, Matrix.smul_mul]
  rw [hPull, Matrix.mul_sum]
  simp only [Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hEffect,
    Finset.mul_sum]
  exact Finset.sum_comm

private theorem strict_order_independent (ctx : QuantumContext B)
    (hStrict : ¬ IsDiagonalB1 ctx) (d : Label B → ℝ)
    (hEq : orderProj (B := B) 0 = ∑ k, d k • compressedEffect ctx.ω.matrix ctx.T k) :
    False := by
  rcases quantum_shadow_dichotomy ctx with hDiag | ⟨_,_,_,_,_,_,hInd⟩
  · exact hStrict hDiag
  let c : Option (Label B) → ℝ := Option.elim' 1 (fun k => -d k)
  have hz : (∑ k : Option (Label B), c k •
      Option.elim' (orderProj (B := B) 0) (compressedEffect ctx.ω.matrix ctx.T) k) = 0 := by
    rw [Fintype.sum_option]
    simpa [c, Finset.sum_neg_distrib, sub_eq_add_neg] using sub_eq_zero.mpr hEq
  have h := (Fintype.linearIndependent_iff.mp hInd) c hz none
  simp [c] at h

/-- In the single-sign branch, a preparation-preserving terminal whose
square preserves physical order makes the input order measurement redundant.
The terminal may mix the occupied matter directions at each label. -/
private theorem single_sign_order_square_isDiagonalB1 (ctx : QuantumContext B)
    (hPrepare : Commute ctx.T (ctx.ω.matrix ⊗ₖ (1 : BusMat B)))
    (hSquare : Commute (ctx.T ^ 2) (outputOrderSign (M := Label B) Prod.fst))
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (e : ℝ) (he : e = 1 ∨ e = -1)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (e : ℂ) • (ctx.ω.matrix ⊗ₖ Matrix.diagonal f)) : IsDiagonalB1 ctx := by
  by_contra hStrict
  let Ω : Gate B := ctx.ω.matrix ⊗ₖ (1 : BusMat B)
  let Z : Gate B := outputOrderSign Prod.fst
  let F : Gate B := (1 : Matter) ⊗ₖ Matrix.diagonal f
  let T := ctx.T
  obtain ⟨hU, hV⟩ := ctx.hG_unit _ ctx.hT_mem
  change Tᴴ * T = 1 at hU
  change T * Tᴴ = 1 at hV
  have hCompare' : (Tᴴ * Z * T) * Ω = (e : ℂ) • (Ω * F) := by
    simpa [reachedOrderReflection, T, Ω, Z, F, ← Matrix.mul_kronecker_mul] using hCompare
  have hSquare' : (T * T) * Z = Z * (T * T) := by
    simpa [T, Z, pow_two] using hSquare.eq
  have hReverse : T * Z * Tᴴ = Tᴴ * Z * T := by
    calc
      _ = Tᴴ * ((T * T) * Z) * Tᴴ := by
        simp only [← Matrix.mul_assoc, hU, Matrix.one_mul]
      _ = Tᴴ * (Z * (T * T)) * Tᴴ := by rw [hSquare']
      _ = Tᴴ * Z * (T * (T * Tᴴ)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV, Matrix.mul_one]
  have hPreserve : T * Ω = Ω * T := hPrepare.eq
  have hPull : Ω * (Tᴴ * F * T) = (e : ℂ) • (Z * Ω) := by
    have h := congrArg (fun A : Gate B => Tᴴ * A * T) hCompare'
    dsimp only at h
    have hL : Tᴴ * ((Tᴴ * Z * T) * Ω) * T = Z * Ω := by
      rw [← hReverse]
      calc
        _ = (Tᴴ * T) * Z * (Tᴴ * (Ω * T)) := by simp only [Matrix.mul_assoc]
        _ = Z * ((Tᴴ * T) * Ω) := by rw [← hPreserve, ← Matrix.mul_assoc Tᴴ T, hU, Matrix.one_mul]
        _ = _ := by rw [hU, Matrix.one_mul]
    have hC : Tᴴ * Ω = Ω * Tᴴ := by
      have h := congrArg (fun A : Gate B => Tᴴ * A * Tᴴ) hPreserve
      simpa only [Matrix.mul_assoc, hV, Matrix.mul_one, ← Matrix.mul_assoc Tᴴ T,
        hU, Matrix.one_mul] using h.symm
    have hR : Tᴴ * ((e : ℂ) • (Ω * F)) * T =
        (e : ℂ) • (Ω * (Tᴴ * F * T)) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc Tᴴ Ω F, hC]
      simp only [Matrix.mul_assoc]
    rw [hL, hR] at h
    have he2 : (e : ℂ) * (e : ℂ) = 1 := by rcases he with rfl | rfl <;> norm_num
    simpa only [smul_smul, he2, one_smul] using (congrArg ((e : ℂ) • ·) h).symm
  have hSign : ∑ k : Label B, (f k).re • compressedEffect ctx.ω.matrix T k =
      e • Matrix.diagonal orderWeight := by
    have hfR (k : Label B) : ((f k).re : ℂ) = f k := by
      rcases hf k with h | h <;> simp [h]
    have hCast : (∑ k : Label B, (f k).re • compressedEffect ctx.ω.matrix T k) =
        ∑ k : Label B, f k • compressedEffect ctx.ω.matrix T k := by
      apply Finset.sum_congr rfl
      intro k _
      change ((f k).re : ℂ) • compressedEffect ctx.ω.matrix T k = _
      rw [hfR]
    rw [hCast]
    ext i j
    rw [weighted_population_effects]
    change (∑ p : Path, (Ω * (Tᴴ * F * T)) (p,i) (p,j)) = _
    rw [hPull, show Z = _ from outputOrderSign_tensor, show Ω = _ from rfl,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    change (∑ p : Path, ((e : ℂ) • (ctx.ω.matrix ⊗ₖ Matrix.diagonal orderWeight))
      (p,i) (p,j)) = ((e : ℂ) • Matrix.diagonal orderWeight) i j
    simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul, ← Finset.mul_sum,
      ← Finset.sum_mul]
    change (e : ℂ) * (ctx.ω.matrix.trace * Matrix.diagonal orderWeight i j) = _
    rw [ctx.ω.trace_one, one_mul]
  have hP : (orderProj (B := B) 0) =
      (1 / 2 : ℝ) • ((1 : BusMat B) + e • (e • Matrix.diagonal orderWeight)) := by
    have he2 : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
    rw [smul_smul, he2, one_smul]
    ext i j
    by_cases hi : i = j
    · subst j
      by_cases ho : i.1 = 0 <;> norm_num [orderProj, orderWeight, Matrix.diagonal_apply,
        Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, ho]
    · simp [orderProj, hi]
  exact strict_order_independent ctx hStrict (fun k => (1 / 2 : ℝ) * (1 + e * (f k).re)) (by
    rw [hP, ← hSign, ← sum_compressedEffect_univ ctx.ω.matrix ctx.ω.trace_one T hU,
      Finset.smul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [smul_smul]
    conv_lhs => arg 2; arg 1; rw [← one_smul ℝ (compressedEffect ctx.ω.matrix T k)]
    rw [← add_smul, smul_smul])

/-- Flat rank two forces the single matter sign. A preparation-preserving
terminal with an order-preserving square therefore has the diagonal kernel. -/
theorem strict_b2_r2_ii_flat_order_square_false (ctx : QuantumContext B)
    (hStrict : ¬ IsDiagonalB1 ctx)
    (hFlat : ctx.ω.matrix * ctx.ω.matrix = (1 / 2 : ℂ) • ctx.ω.matrix)
    (hPrepare : Commute ctx.T (ctx.ω.matrix ⊗ₖ (1 : BusMat B)))
    (hSquare : Commute (ctx.T ^ 2) (outputOrderSign (M := Label B) Prod.fst))
    (K : Matter) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) : False := by
  rcases ctx_flat_rank_two_comparison_uniform_all_bus ctx hFlat K f hK hComm hSq
    hCompare hStrict with hPlus | hMinus
  · exact hStrict (single_sign_order_square_isDiagonalB1 ctx hPrepare hSquare f hf 1
      (Or.inl rfl) (by simpa [hPlus] using hCompare))
  · exact hStrict (single_sign_order_square_isDiagonalB1 ctx hPrepare hSquare f hf (-1)
      (Or.inr rfl) (by
        rw [hCompare, hMinus]
        ext i j
        simp [Matrix.kroneckerMap_apply]))

set_option maxHeartbeats 600000 in
/-- A preparation-preserving terminal acts separately on the two occupied
spectral rays when the eigenvalues differ. This determines the matter
marginal for every mediator density and every finite nonempty bus. -/
theorem terminalMatter_eq_of_nonflat_rank_two_preparation_preserving (ctx : QuantumContext B)
    (hRank : ctx.ω.matrix.rank = 2)
    (hNonflat : ctx.ω.matrix * ctx.ω.matrix ≠ (1 / 2 : ℂ) • ctx.ω.matrix)
    (hPrepare : Commute ctx.T (ctx.ω.matrix ⊗ₖ (1 : BusMat B)))
    (ρ : Density (Label B)) : terminalMatter ctx ρ.matrix = ctx.ω.matrix := by
  let ω := ctx.ω.matrix
  let hω := ctx.ω.positive.isHermitian
  let ev : Path → ℝ := hω.eigenvalues
  let U : Matrix.unitaryGroup Path ℂ := hω.eigenvectorUnitary
  let Φ := conjStarAlgAut ℂ _ U
  let D : Matter := Matrix.diagonal (fun p => (ev p : ℂ))
  have hSpec : ω = Φ D := hω.spectral_theorem
  have hUU : (U : Matter)ᴴ * (U : Matter) = 1 :=
    Unitary.coe_star_mul_self U
  have hUU' : (U : Matter) * (U : Matter)ᴴ = 1 := Unitary.coe_mul_star_self U
  have hSpec' : ω = (U : Matter) * D * (U : Matter)ᴴ := hSpec
  have hRank' : (Finset.univ.filter (fun p : Path => ev p ≠ 0)).card = 2 := by
    rw [← Fintype.card_subtype]
    exact hω.rank_eq_card_non_zero_eigs.symm.trans hRank
  obtain ⟨p,q,hpq,hSupports⟩ := Finset.card_eq_two.mp hRank'
  have hOcc (i : Path) : ev i ≠ 0 ↔ i = p ∨ i = q := by
    have h := Finset.ext_iff.mp hSupports i
    simpa using h
  let idx : Qubit → Path := ![p,q]
  have hOccIdx (a : Qubit) : ev (idx a) ≠ 0 := by
    fin_cases a
    · exact (hOcc p).mpr (Or.inl rfl)
    · exact (hOcc q).mpr (Or.inr rfl)
  let E (a : Qubit) : Matter := Matrix.single (idx a) (idx a) 1
  have hDecomp : D = ∑ a : Qubit, (ev (idx a) : ℂ) • E a := by
    rw [Fin.sum_univ_two]
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hip : i = p
      · subst i; simp [D, E, idx, Ne.symm hpq]
      · by_cases hiq : i = q
        · subst i; simp [D, E, idx, hpq]
        · have hz : ev i = 0 := by simpa [hip, hiq] using hOcc i
          simp [D, E, idx, Ne.symm hip, Ne.symm hiq, hz]
    · have hnot (r : Path) : ¬ (r = i ∧ r = j) :=
        fun h => hij (h.1.symm.trans h.2)
      simp [D, E, hij, hnot]
  have hTrace : ev p + ev q = 1 := by
    have h' : D.trace = 1 := by
      rw [← ctx.ω.trace_one]
      change D.trace = ω.trace
      rw [hSpec', Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
    rw [hDecomp, Fin.sum_univ_two] at h'
    have hh := congrArg Complex.re h'
    simpa [E, idx, Matrix.trace_add, Matrix.trace_smul] using hh
  have hDistinct : ev p ≠ ev q := by
    intro he
    have hp : ev p = 1 / 2 := by linarith
    have hq : ev q = 1 / 2 := by linarith
    have hD : D * D = (1 / 2 : ℂ) • D := by
      rw [show D = Matrix.diagonal (fun i => (ev i : ℂ)) from rfl, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst j
        by_cases hip : i = p
        · subst i; norm_num [hp]
        · by_cases hiq : i = q
          · subst i; norm_num [hq]
          · have hz : ev i = 0 := by simpa [hip, hiq] using hOcc i
            simp [hz]
      · simp [Matrix.diagonal_apply_ne _ hij]
    apply hNonflat
    change ω * ω = (1 / 2 : ℂ) • ω
    rw [hSpec, ← map_mul, hD, map_smul]
  have hSimple (a : Qubit) (i : Path) (hi : ev i = ev (idx a)) : i = idx a := by
    rcases (hOcc i).mp (hi.symm ▸ hOccIdx a) with rfl | rfl <;>
      fin_cases a <;> simp_all [idx]
  let V : Gate B := (U : Matter) ⊗ₖ (1 : BusMat B)
  let L : Gate B := D ⊗ₖ (1 : BusMat B)
  let S : Gate B := Vᴴ * ctx.T * V
  have hV : Vᴴ * V = 1 := by
    rw [show V = _ from rfl, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hUU, Matrix.one_mul, Matrix.one_kronecker_one]
  have hV' : V * Vᴴ = 1 := by
    rw [show V = _ from rfl, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hUU', Matrix.one_mul, Matrix.one_kronecker_one]
  have hΩ : (ω ⊗ₖ (1 : BusMat B)) = V * L * Vᴴ := by
    change ω ⊗ₖ (1 : BusMat B) =
      ((U : Matter) ⊗ₖ (1 : BusMat B)) * (D ⊗ₖ (1 : BusMat B)) *
        ((U : Matter) ⊗ₖ (1 : BusMat B))ᴴ
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
    rw [hSpec]; rfl
  have hVS : V * S = ctx.T * V := by
    unfold S
    rw [← Matrix.mul_assoc V, ← Matrix.mul_assoc V, hV', Matrix.one_mul]
  have hSL : Commute S L := by
    show S * L = L * S
    have ha : V * L = (ω ⊗ₖ (1 : BusMat B)) * V := by
      rw [hΩ, Matrix.mul_assoc (V * L), hV, Matrix.mul_one]
    have hb : Vᴴ * (ω ⊗ₖ (1 : BusMat B)) = L * Vᴴ := by
      rw [hΩ, ← Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]
    calc
      _ = Vᴴ * (ctx.T * (V * L)) := by simp only [S, Matrix.mul_assoc]
      _ = Vᴴ * ((ω ⊗ₖ (1 : BusMat B)) * (ctx.T * V)) := by
        rw [ha, ← Matrix.mul_assoc ctx.T, hPrepare.eq, Matrix.mul_assoc]
      _ = _ := by simp only [S, ← Matrix.mul_assoc, hb]
  have hDiagL : L = Matrix.diagonal (fun x : Whole (Label B) => (ev x.1 : ℂ)) := by
    ext ⟨i,r⟩ ⟨j,s⟩
    by_cases hp : i = j <;> by_cases hm : r = s <;>
      simp [L, D, Matrix.kroneckerMap_apply, hp, hm]
  have hZero (a : Qubit) (i : Path) (hi : i ≠ idx a) (r s : Label B) :
      S (i,r) (idx a,s) = 0 := by
    have he := hSL.eq
    rw [hDiagL] at he
    have h := congrFun (congrFun he (i,r)) (idx a,s)
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm] at h
    by_contra hn
    exact hi (hSimple a i (Complex.ofReal_injective (mul_right_cancel₀ hn h.symm)))
  let R (a : Qubit) : BusMat B := fun i j => S (idx a,i) (idx a,j)
  have hSU : Sᴴ * S = 1 := by
    have hT := (ctx.hG_unit _ ctx.hT_mem).1
    calc
      _ = Vᴴ * (ctx.Tᴴ * ((V * Vᴴ) * ctx.T)) * V := by
        simp only [S, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      _ = _ := by rw [hV', Matrix.one_mul, hT, Matrix.mul_one, hV]
  have hRU (a : Qubit) : (R a)ᴴ * R a = 1 := by
    ext i j
    have he := congrFun (congrFun hSU (idx a,i)) (idx a,j)
    change (∑ x : Whole (Label B), star (S x (idx a,i)) * S x (idx a,j)) =
      (1 : Gate B) (idx a,i) (idx a,j) at he
    rw [Fintype.sum_prod_type] at he
    rw [Finset.sum_eq_single (idx a)] at he
    · simpa [R, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using he
    · intro r _ hr
      exact Finset.sum_eq_zero fun k _ => by rw [hZero a r hr k j, mul_zero]
    · simp
  have hSE (a : Qubit) : S * (E a ⊗ₖ (1 : BusMat B)) = E a ⊗ₖ R a := by
    ext ⟨i,r⟩ ⟨j,s⟩
    have hPic : (E a ⊗ₖ (1 : BusMat B) : Gate B) =
        Matrix.diagonal (fun x : Whole (Label B) => if x.1 = idx a then 1 else 0) := by
      ext ⟨b,k⟩ ⟨c,l⟩
      by_cases hbc : b = c
      · subst c
        by_cases hbk : b = idx a <;> by_cases hkl : k = l <;>
          simp [E, Matrix.kroneckerMap_apply, hbk, Ne.symm, hkl]
      · have hb : ¬ (idx a = b ∧ idx a = c) := fun h => hbc (h.1.symm.trans h.2)
        rw [Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (fun h => hbc (congrArg Prod.fst h))]
        simp [E, hb]
    rw [hPic, Matrix.mul_diagonal, Matrix.kroneckerMap_apply]
    by_cases hj : j = idx a
    · subst j
      by_cases hi : i = idx a
      · subst i; simp [E, R]
      · simp [E, Ne.symm hi, hZero a i hi]
    · simp [E, hj, Ne.symm hj]
  let P (a : Qubit) : Matter := Φ (E a)
  have hP (a : Qubit) : (P a).IsHermitian := by
    change star (Φ (E a)) = Φ (E a)
    rw [← map_star]; congr 1
    simp [E, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single]
  have hPP (a : Qubit) : P a * P a = P a := by
    rw [show P a = Φ (E a) from rfl, ← map_mul]
    congr 1
    simp [E]
  have hωP : ω = ∑ a, (ev (idx a) : ℂ) • P a := by
    rw [hSpec, hDecomp, map_sum]
    exact Finset.sum_congr rfl fun a _ => map_smul Φ (ev (idx a) : ℂ) (E a)
  have hPact (a : Qubit) : ctx.T * (P a ⊗ₖ (1 : BusMat B)) = P a ⊗ₖ R a := by
    have hTensor (W : BusMat B) :
        P a ⊗ₖ W = V * (E a ⊗ₖ W) * Vᴴ := by
      unfold V
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one]
      rfl
    rw [hTensor, hTensor, ← Matrix.mul_assoc ctx.T, ← Matrix.mul_assoc ctx.T V, ← hVS,
      Matrix.mul_assoc V, hSE a]
  exact terminalMatter_eq_of_reached_projection_actions ctx P hP hPP _ hωP R hRU hPact ρ

/-- In the nonflat preparation-preserving rank-two subbranch the unchanged
matter marginal is PPT and excludes the literal positive GIE threshold. -/
theorem quantum_strict_b2_r2_ii_not_gie_of_nonflat_preparation_preserving
    (m : Model) (ctx : QuantumContext B) (ρ : Density (Label B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (hRank : ctx.ω.matrix.rank = 2)
    (hNonflat : ctx.ω.matrix * ctx.ω.matrix ≠ (1 / 2 : ℂ) • ctx.ω.matrix)
    (hPrepare : Commute ctx.T (ctx.ω.matrix ⊗ₖ (1 : BusMat B))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut, terminalMatter_eq_of_nonflat_rank_two_preparation_preserving ctx hRank hNonflat
    hPrepare ρ]
  exact separableMatrix_partialTranspose_posSemidef _ ctx.hSep

/-- The literal native comparison supplies the single sign in the flat
case. The square-order condition is needed only for a flat preparation. -/
theorem quantum_model_strict_b2_r2_ii_not_gie_of_preparation_preserving
    (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word) (hRank : ctx.ω.matrix.rank = 2)
    (hStrict : ¬ IsDiagonalB1 ctx) (ρ : Density (Label (Fin rest)))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (hPrepare : Commute ctx.T (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))))
    (hFlatSquare : ctx.ω.matrix * ctx.ω.matrix = (1 / 2 : ℂ) • ctx.ω.matrix →
      Commute (ctx.T ^ 2) (outputOrderSign (M := Label (Fin rest)) Prod.fst)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  by_cases hFlat : ctx.ω.matrix * ctx.ω.matrix = (1 / 2 : ℂ) • ctx.ω.matrix
  · obtain ⟨K,f,hf,_,hK,hComm,hSq,hCompare⟩ :=
      ctx_reached_comparison_matter_sign_all_bus kappa m hB hG hBg e hOrder ctx hω hT
    exact (strict_b2_r2_ii_flat_order_square_false ctx hStrict hFlat hPrepare
      (hFlatSquare hFlat) K f hf hK hComm hSq hCompare).elim
  · exact quantum_strict_b2_r2_ii_not_gie_of_nonflat_preparation_preserving m ctx ρ hOut
      hRank hFlat hPrepare

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IIApplicability
