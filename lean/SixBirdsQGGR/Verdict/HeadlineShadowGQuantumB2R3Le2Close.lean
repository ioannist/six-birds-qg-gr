import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2

/-! Full-word PPT returns for strict B2 matching components. -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close

open SixBirdsQGGR.Verdict.HeadlineShadowGDecision
open SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumContext
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12ClockedGraphs
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2GraphDispatch
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Repair
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3PureChoi
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Full
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private r3_classD_Sminus_proj_aux from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Full
open private trace_diagonal_pauli_block_zero compressedEffect_of_liftA_proj
  swap_kernel liftA_mem_swap_iff trace_single_input_blocks swapped_word_ppt mem_swapped_word
  equal_diagonal_blocks_of_equatorial from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private abbrev Bus (B : Type) := Qubit × B

private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)

/-- The qubit Heisenberg orbit is diagonal in the mediator label. -/
def HasDiagonalMediatorOrbit (g : SiteGate B) : Prop :=
  ∀ (O : CMatrix Qubit Qubit) (a b : Qubit) (i j : Bus B), i ≠ j →
    (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a, i) (b, j) = 0

/-- Two edges in different components rule out the phase coefficient of a
rank-one matrix in the strict shadow operator system. -/
theorem matching_rank_one_offdiag_zero
    {M : Type*} [DecidableEq M] {H : CMatrix M M}
    (i j k l : M) (hij : i ≠ j) (hkl : k ≠ l) (hik : i ≠ k)
    (he₁ : H i j ≠ 0) (he₂ : H k l ≠ 0) (hcross : H i k = 0)
    (u : M → ℂ) (hu : InStrictB2LReal H (Matrix.vecMulVec u (star u))) :
    ∀ a b, a ≠ b → u a * star (u b) = 0 := by
  obtain ⟨d, t, h⟩ := hu
  have hOff (a b : M) (hab : a ≠ b) : u a * star (u b) = (t : ℂ) * H a b := by
    simpa [Matrix.vecMulVec_apply, Matrix.diagonal_apply_ne _ hab, Matrix.smul_apply,
      smul_eq_mul] using congrFun (congrFun h a) b
  have ht : (t : ℂ) = 0 := by
    by_contra ht
    have hi : u i ≠ 0 := left_ne_zero_of_mul ((hOff i j hij).symm ▸ mul_ne_zero ht he₁)
    have hk : u k ≠ 0 := left_ne_zero_of_mul ((hOff k l hkl).symm ▸ mul_ne_zero ht he₂)
    exact mul_ne_zero hi (star_ne_zero.mpr hk) (by rw [hOff i k hik, hcross, mul_zero])
  intro a b hab
  rw [hOff a b hab, ht, zero_mul]

private theorem siteA_ray_columns_of_diagonal_orbit
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hOff : HasDiagonalMediatorOrbit g) :
    ∀ r : Bus B, ∃ (u : Bus B → ℂ) (U : CMatrix Qubit Qubit),
      (∑ m, star (u m) * u m) = 1 ∧
      InStrictB2LReal H (Matrix.vecMulVec u (star u)) ∧
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ b m a, g (b, m) (a, r) = U b a * u m := by
  let M := Bus B
  have hU := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hUr := mul_eq_one_comm.mp hU
  have hPC : IsPureChoiA H g := by
    intro O a b
    refine ⟨fun i => (gᴴ * (O ⊗ₖ (1 : CMatrix M M)) * g) (a, i) (b, i), 0, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij, hOff _ _ _ _ _ hij]
  let Fp := r3BlockFamily_of_isPureChoiA H hH hDiag hNe g hU hUr hPC
  let F := Fp.1
  obtain ⟨i, j, hij⟩ : ∃ i j, H i j ≠ 0 := by
    by_contra! hn
    exact hNe (Matrix.ext hn)
  have hne : i ≠ j := fun h => hij (h ▸ hDiag i)
  have hc (v : Fin 3 → ℝ) : F.cK v = 0 := by
    have h := congrFun (congrFun (Fp.1.hK v) i) j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply, hne,
      ite_false, zero_add, smul_eq_mul, Fp.2.1, Fp.2.2.2, hOff _ _ _ i j hne, mul_zero, sub_zero] at h
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right hij)
  have hb (v : Fin 3 → ℝ) : F.b v = 0 := by
    have h := congrFun (congrFun (Fp.1.hB v) i) j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply, hne,
      ite_false, zero_add, smul_eq_mul, Fp.2.2.1, hOff _ _ _ i j hne] at h
    exact (mul_eq_zero.mp h.symm).resolve_right hij
  have hDK (v : Fin 3 → ℝ) (r : M) : F.DK v r = 0 := by
    have h := congrFun (congrFun (Fp.1.hK v) r) r
    have hTr := trace_diagonal_pauli_block_zero g hUr hOff r v
    simp only [Fin.sum_univ_two] at hTr
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply_eq,
      hDiag, mul_zero, add_zero, smul_eq_mul, Fp.2.1, Fp.2.2.2, Complex.ofReal_neg,
      Complex.ofReal_one, neg_one_mul] at h
    change Fp.1.DK v r = 0
    exact Complex.ofReal_eq_zero.mp (by linear_combination hTr - h)
  have hgAdj : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  intro r
  obtain ⟨P, _, _, _, _, hP, _, u, hu, hRank, U, hUL, hUR, hForm⟩ :=
    r3_classD_Sminus_proj_aux H F hc hb g hU hUr
      (fun v k l => (Fp.2.1 v k l).symm) (fun v k l => (Fp.2.2.1 v k l).symm)
      (fun v k l => (Fp.2.2.2 v k l).symm)
      (fun k P hProj => compressedEffect_of_liftA_proj ctx g k P hProj ▸
        compressedEffect_in_L_real ctx H hH hDiag hNe hKern _ hgAdj k)
      r (fun ⟨v, hv⟩ => hv (hDK v r))
  have hOuter : P = Matrix.vecMulVec u (star u) :=
    Matrix.ext fun k l => hRank k l
  exact ⟨u, U, hu, hOuter ▸ hP, hUL, hUR, hForm⟩

private theorem siteA_monomial_of_two_edges
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (i j k l : Bus B) (he₁ : H i j ≠ 0) (he₂ : H k l ≠ 0)
    (hc : compOf H hH i ≠ compOf H hH k)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hOff : HasDiagonalMediatorOrbit g) :
    IsR3SplitOrLocal g ∅ := by
  refine ⟨fun r _ => ?_, fun r hr => (Set.notMem_empty r hr).elim⟩
  obtain ⟨u, U, hu, hP, hUL, hUR, hForm⟩ :=
    siteA_ray_columns_of_diagonal_orbit ctx H hH hDiag hNe hKern g hg hOff r
  obtain ⟨m, hm⟩ : ∃ m, u m ≠ 0 := by
    by_contra! hz
    simp [hz] at hu
  have hZero := matching_rank_one_offdiag_zero i j k l
    (fun e => he₁ (e ▸ hDiag i)) (fun e => he₂ (e ▸ hDiag k))
    (fun e => hc (congrArg (compOf H hH) e)) he₁ he₂
    (H_eq_zero_across_comp H hH hc) u hP
  have hv (t : Bus B) (ht : t ≠ m) : u t = 0 :=
    (mul_eq_zero.mp (hZero t m ht)).resolve_right (star_ne_zero.mpr hm)
  have hNorm : star (u m) * u m = 1 := by
    rw [Finset.sum_eq_single m] at hu
    · exact hu
    · intro t _ ht
      rw [hv t ht, mul_zero]
    · simp
  refine ⟨m, u m • U, ?_, ?_, fun b t a => ?_⟩
  · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hUL, smul_smul, hNorm,
      one_smul]
  · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hUR, smul_smul,
      mul_comm (u m), hNorm, one_smul]
  · by_cases ht : t = m
    · subst t
      simp [hForm, Matrix.smul_apply, mul_comm]
    · simp [hForm, ht, hv t ht]

/-- With two distinct phase edges, diagonal one-site Heisenberg orbits force
mediator permutations. This gives PPT for all word lengths and PSD inputs. -/
theorem r3_le2_diagonal_orbit_word_ppt_of_two_edges
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (i j k l : Bus B) (he₁ : H i j ≠ 0) (he₂ : H k l ≠ 0)
    (hc : compOf H hH i ≠ compOf H hH k)
    (word : List (LocalLetter B)) (hWord : ∀ w ∈ word, w.toMatrix ∈ ctx.G)
    (hOrbits : ∀ w ∈ word, match w with
      | .siteA g => HasDiagonalMediatorOrbit g
      | .siteB g => HasDiagonalMediatorOrbit g)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef := by
  have hNe : H ≠ 0 := fun e => he₁ (by rw [e, Matrix.zero_apply])
  apply r3_3B_I_full_word_ppt ctx word hWord _ _ ρ hρ
  · intro g hg
    exact siteA_monomial_of_two_edges ctx H hH hDiag hNe hKern i j k l he₁ he₂ hc
      g (hWord _ hg) (hOrbits _ hg)
  · intro g hg
    have hKern' := fun X => (swap_kernel ctx X).trans (hKern X)
    exact siteA_monomial_of_two_edges ctx.swap H hH hDiag hNe hKern' i j k l he₁ he₂ hc
      g ((liftA_mem_swap_iff ctx g).mpr (hWord _ hg)) (hOrbits _ hg)

private def PreservesMatterLabels (W : CMatrix (Whole (Bus B)) (Whole (Bus B))) : Prop :=
  ∀ (p q : Path) (i j : Bus B), p ≠ q → W (p, i) (q, j) = 0

omit [DecidableEq B] [Nonempty B] in
private theorem preservesMatterLabels_mul
    (W V : CMatrix (Whole (Bus B)) (Whole (Bus B)))
    (hW : PreservesMatterLabels W) (hV : PreservesMatterLabels V) :
    PreservesMatterLabels (W * V) := by
  intro p q i j hpq
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  rintro ⟨r, k⟩ _
  by_cases h : r = p
  · rw [h, hV p q k j hpq, mul_zero]
  · rw [hW p r i k (Ne.symm h), zero_mul]

omit [Nonempty B] in
private theorem word_preservesMatterLabels (word : List (LocalLetter B))
    (hWord : ∀ l ∈ word, match l with
      | .siteA g => ∀ (a b : Qubit) (i j : Bus B), a ≠ b → g (a, i) (b, j) = 0
      | .siteB g => ∀ (a b : Qubit) (i j : Bus B), a ≠ b → g (a, i) (b, j) = 0) :
    PreservesMatterLabels (localCircuit word) := by
  induction word with
  | nil =>
    intro p q i j hpq
    exact Matrix.one_apply_ne (fun h => hpq (congrArg Prod.fst h))
  | cons l word ih =>
    rw [localCircuit]
    apply preservesMatterLabels_mul _ _ (ih fun a ha => hWord a (List.mem_cons_of_mem _ ha))
    have h := hWord l (List.mem_cons_self ..)
    intro p q i j hpq
    rcases p with ⟨a, b⟩
    rcases q with ⟨c, d⟩
    cases l with
    | siteA g =>
      change localLiftA g ((a, b), i) ((c, d), j) = 0
      rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply]
      by_cases hb : b = d
      · subst d
        simp [h a c i j (fun e => hpq (e ▸ rfl))]
      · simp [hb]
    | siteB g =>
      change localLiftB g ((a, b), i) ((c, d), j) = 0
      rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply]
      by_cases ha : a = c
      · subst c
        simp [h b d i j (fun e => hpq (e ▸ rfl))]
      · simp [ha]

private theorem matter_diagonal_gate_ppt
    (ctx : QuantumContext B)
    (hX : ∀ p q : Path, p ≠ q → ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2) → ctx.ω.matrix p q = 0)
    (W : CMatrix (Whole (Bus B)) (Whole (Bus B))) (hU : Wᴴ * W = 1)
    (hDiag : PreservesMatterLabels W)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  let V (a b : Qubit) : CMatrix (Bus B) (Bus B) := fun i j => W ((a, b), i) ((a, b), j)
  have hV (a b : Qubit) : (V a b)ᴴ * V a b = 1 := by
    ext i j
    have he := congrFun (congrFun hU ((a, b), i)) ((a, b), j)
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single ((a, b) : Path)] at he
    · simpa [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using he
    · intro p _ hp
      apply Finset.sum_eq_zero
      intro k _
      rw [Matrix.conjTranspose_apply, hDiag p (a, b) k i hp, star_zero, zero_mul]
    · simp
  have hForm : W = fun x y : Whole (Bus B) => if x.1 = y.1 then V x.1.1 x.1.2 x.2 y.2 else 0 := by
    ext ⟨p, i⟩ ⟨q, j⟩
    change W (p, i) (q, j) = if p = q then V p.1 p.2 i j else 0
    by_cases h : p = q
    · subst q
      simp [V]
    · simp [h, hDiag p q i j h]
  by_cases hPos : 0 < (Matrix.trace ρ).re
  · let σ := Density.normalize ρ hρ hPos
    obtain ⟨hDiagω, h₁, h₂⟩ := isSeparable_xstate_ppt_bounds ctx.ω ctx.hSep
    have hp := general_xstate_controlled_ppt ctx.ω.matrix ctx.ω.positive.isHermitian
      hX hDiagω h₁ h₂ V hV σ
    rw [← hForm] at hp
    let t : ℂ := ((Matrix.trace ρ).re : ℂ)
    have ht : 0 ≤ t := by
      dsimp only [t]
      exact_mod_cast hPos.le
    have hρEq : ρ = t • σ.matrix := (Density.weight_smul_normalize ρ hρ hPos).symm
    have hRead : partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ) =
        t • partialTraceRight (W * (ctx.ω.matrix ⊗ₖ σ.matrix) * Wᴴ) := by
      rw [hρEq, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]
      ext p q
      simp [partialTraceRight, Finset.mul_sum]
    change (Classification.partialTranspose (partialTraceRight
      (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ))).PosSemidef
    rw [hRead]
    exact hp.smul ht
  · have hz : (Matrix.trace ρ).re = 0 :=
      le_antisymm (le_of_not_gt hPos) (psd_real_trace_nonneg ρ hρ)
    rw [(psd_real_trace_zero_iff ρ hρ).mp hz]
    rw [Matrix.kronecker_zero, Matrix.mul_zero, Matrix.zero_mul]
    have hZero : Classification.partialTranspose
        (partialTraceRight (0 : CMatrix (Whole (Bus B)) (Whole (Bus B)))) = 0 := by
      ext ⟨a, b⟩ ⟨c, d⟩
      simp [Classification.partialTranspose, partialTraceRight]
    rw [hZero]
    exact Matrix.PosSemidef.zero

/-- When all letters preserve the matter labels in a single product frame in
which the input is an X-state, mediator bases can differ at successive letters.
The output is PPT for every PSD mediator input and every finite bus. -/
theorem r3_matter_diagonal_xstate_word_ppt
    (ctx : QuantumContext B)
    (hX : ∀ p q : Path, p ≠ q → ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2) → ctx.ω.matrix p q = 0)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hWord : ∀ l ∈ word, match l with
      | .siteA g => ∀ (a b : Qubit) (i j : Bus B), a ≠ b → g (a, i) (b, j) = 0
      | .siteB g => ∀ (a b : Qubit) (i j : Bus B), a ≠ b → g (a, i) (b, j) = 0)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef := by
  exact matter_diagonal_gate_ppt ctx hX _
    (ctx.hG_unit _ (localCircuit_mem_G_of_3B3 ctx word hMem)).1
    (word_preservesMatterLabels word hWord) ρ hρ

/-- The common matter frame can be any pair of local bases. The exact
context conjugation returns the X-state proof to the original readout. -/
theorem r3_matter_diagonal_xstate_word_ppt_of_local_frame
    (ctx : QuantumContext B) (UA UB : CMatrix Qubit Qubit)
    (hA : UAᴴ * UA = 1 ∧ UA * UAᴴ = 1) (hB : UBᴴ * UB = 1 ∧ UB * UBᴴ = 1)
    (hX : ∀ p q : Path, p ≠ q → ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2) →
      (densityConjLocalAB ctx.ω UA UB hA hB).matrix p q = 0)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hWord : ∀ l ∈ word.map (localLetterConjAB UA UB), match l with
      | .siteA g => ∀ (a b : Qubit) (i j : Bus B), a ≠ b → g (a, i) (b, j) = 0
      | .siteB g => ∀ (a b : Qubit) (i j : Bus B), a ≠ b → g (a, i) (b, j) = 0)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef := by
  obtain ⟨_, _, _, _, _, hProps⟩ := ctxConjLocalAB_r3_props ctx UA UB hA hB
  obtain ⟨hMem', hRead⟩ := hProps word hMem
  have hp := r3_matter_diagonal_xstate_word_ppt (ctxConjLocalAB_r3 ctx UA UB hA hB)
    hX _ hMem' hWord ρ hρ
  rw [hRead ρ] at hp
  let U := UA ⊗ₖ UB
  have hU : Uᴴ * U = 1 := by
    simp [U, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA.1, hB.1]
  have he : UAᴴ ⊗ₖ UBᴴ = Uᴴ := by simp [U, Matrix.conjTranspose_kronecker]
  have h := partialTranspose_conj_local_posSemidef UAᴴ UBᴴ _ hp
  rw [he, Matrix.conjTranspose_conjTranspose] at h
  let R := partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ)
  have hUndo : Uᴴ * (U * R * Uᴴ) * U = R := by
    calc _ = (Uᴴ * U) * R * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
         _ = _ := by simp [hU]
  change (Classification.partialTranspose (Uᴴ * (U * R * Uᴴ) * U)).PosSemidef at h
  rwa [hUndo] at h

/-- Equal diagonal blocks on one matter site give a PPT state. This
criterion also applies when the full word mixes both mediator rays. -/
theorem ppt_of_equal_matter_diagonal_blocks (R : CMatrix Path Path)
    (hR : R.PosSemidef)
    (h : (∀ b d : Qubit, R (0, b) (0, d) = R (1, b) (1, d)) ∨
         (∀ a c : Qubit, R (a, 0) (c, 0) = R (a, 1) (c, 1))) :
    (Classification.partialTranspose R).PosSemidef := by
  rcases h with hA | hB
  · let f : Path → Path := fun p => (1 - p.1, p.2)
    have he : Classification.partialTranspose R = (R.submatrix f f)ᵀ := by
      ext ⟨a, b⟩ ⟨c, d⟩
      fin_cases a <;> fin_cases c
      · exact hA d b
      · rfl
      · rfl
      · exact (hA d b).symm
    rw [he]
    exact (hR.submatrix f).transpose
  · let f : Path → Path := fun p => (p.1, 1 - p.2)
    have he : Classification.partialTranspose R = R.submatrix f f := by
      ext ⟨a, b⟩ ⟨c, d⟩
      fin_cases b <;> fin_cases d
      · exact hB a c
      · rfl
      · rfl
      · exact (hB a c).symm
    rw [he]
    exact hR.submatrix f

private abbrev readout (ω : CMatrix Path Path)
    (W : CMatrix (Whole (Bus B)) (Whole (Bus B))) (X : CMatrix (Bus B) (Bus B)) :
    CMatrix Path Path :=
  partialTraceRight (W * (ω ⊗ₖ X) * Wᴴ)

omit [Nonempty B] in
private theorem readout_single_zero (ω : CMatrix Path Path)
    (W : CMatrix (Whole (Bus B)) (Whole (Bus B))) (i j : Bus B) (p q : Path)
    (h : (∀ r m, W (p, m) (r, i) = 0) ∨ (∀ r m, W (q, m) (r, j) = 0)) :
    readout ω W (Matrix.single i j 1) p q = 0 := by
  rw [readout, trace_single_input_blocks]
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rcases h with h | h <;> simp [h]

/-- If each input column on the selected support reaches a fixed output sector
of site A, exact strictness makes the readout diagonal on A. The fixed sector
may depend on the input label and the B maps may vary with the destination. -/
theorem r3_fixed_site_columns_ppt_on_support
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (W : CMatrix (Whole (Bus B)) (Whole (Bus B))) (hW : W ∈ ctx.G)
    (S : Finset (Bus B)) (f : Bus B → Qubit)
    (hFixed : ∀ i ∈ S, ∀ (p q : Path) (m : Bus B), p.1 ≠ f i → W (p, m) (q, i) = 0)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef)
    (hSupport : ∀ i j, i ∉ S ∨ j ∉ S → ρ i j = 0) :
    (Classification.partialTranspose (readout ctx.ω.matrix W ρ)).PosSemidef := by
  obtain ⟨C, hC, hCoeff, _⟩ := r3_inStrictB2L_offdiag_herm ctx H hH hDiag hNe hKern W hW
  let Φ := readout ctx.ω.matrix W
  have hSingle (i j : Bus B) (hi : i ∈ S) (hj : j ∈ S) (p q : Path) (hpq : p.1 ≠ q.1) :
      Φ (Matrix.single i j 1) p q = 0 := by
    by_cases ha : p.1 = f i
    swap
    · exact readout_single_zero _ _ _ _ _ _
        (Or.inl fun r m => hFixed i hi p r m ha)
    by_cases hb : q.1 = f j
    swap
    · exact readout_single_zero _ _ _ _ _ _
        (Or.inr fun r m => hFixed j hj q r m hb)
    have hij : i ≠ j := fun e => hpq (ha.trans (e ▸ hb.symm))
    have hz : Φ (Matrix.single i j 1) q p = 0 :=
      readout_single_zero _ _ _ _ _ _
        (Or.inl fun r m => hFixed i hi q r m (fun e => hpq (ha.trans e.symm)))
    have he : Φ (Matrix.single i j 1) = H j i • C := hCoeff i j hij
    by_cases hji : H j i = 0
    · rw [he, hji, zero_smul, Matrix.zero_apply]
    · rw [he, Matrix.smul_apply, smul_eq_mul] at hz
      have hZero := (mul_eq_zero.mp hz).resolve_left hji
      have hHerm := congrFun (congrFun hC.eq p) q
      rw [Matrix.conjTranspose_apply, hZero, star_zero] at hHerm
      rw [he, Matrix.smul_apply, hHerm.symm, smul_zero]
  let L : CMatrix (Bus B) (Bus B) →ₗ[ℂ] CMatrix Path Path :=
    { toFun := Φ
      map_add' := by
        intro X Y
        simp only [Φ, readout, Matrix.kronecker_add, Matrix.mul_add,
          Matrix.add_mul, partialTraceRight_add]
      map_smul' := by
        intro t X
        ext p q
        simp [Φ, readout, Matrix.kronecker_smul,
          partialTraceRight, Finset.mul_sum] }
  have hExpansion := congrArg L (Matrix.matrix_eq_sum_single ρ)
  have hLift (i j : Bus B) :
      L (Matrix.single i j (ρ i j)) = ρ i j • Φ (Matrix.single i j 1) := by
    rw [show Matrix.single i j (ρ i j) = ρ i j • Matrix.single i j 1 by
      ext k l
      by_cases he : i = k ∧ j = l <;> simp [Matrix.smul_apply, he],
      map_smul]
    rfl
  simp only [map_sum, hLift] at hExpansion
  have hRead : Φ ρ = ∑ i, ∑ j, ρ i j • Φ (Matrix.single i j 1) := hExpansion
  have hP : (Φ ρ).PosSemidef := partialTraceRight_posSemidef
    ((ctx.ω.positive.kronecker hρ).mul_mul_conjTranspose_same W)
  apply isPSDProductSum_ppt
  apply isPSDProductSum_of_posSemidef_diagA (Φ ρ) hP
  intro a c b d hac
  rw [hRead, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Matrix.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Matrix.smul_apply]
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · rw [hSingle i j hi hj (a, b) (c, d) hac, smul_zero]
    · rw [hSupport i j (Or.inr hj), zero_smul]
  · rw [hSupport i j (Or.inl hi), zero_smul]

/-- A matching word is PPT if every source component reaches fixed matter
sectors on one site. The witnessing site can differ between components. -/
theorem r3_le2_full_word_ppt_of_fixed_site_columns
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hLe2 : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hFixed : ∀ c : GraphComp H hH,
      (∃ f : Bus B → Qubit, ∀ i ∈ compSet H hH c, ∀ (p q : Path) (m : Bus B),
        p.1 ≠ f i → localCircuit word (p, m) (q, i) = 0) ∨
      (∃ f : Bus B → Qubit, ∀ i ∈ compSet H hH c, ∀ (p q : Path) (m : Bus B),
        p.2 ≠ f i → localCircuit word (p, m) (q, i) = 0))
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (readout ctx.ω.matrix (localCircuit word) ρ)).PosSemidef := by
  have hComponent (c : GraphComp H hH) (v : Bus B → ℂ)
      (hv : ∀ i ∉ compSet H hH c, v i = 0) :
      (Classification.partialTranspose (readout ctx.ω.matrix (localCircuit word)
        (Matrix.vecMulVec v (star v)))).PosSemidef := by
    have hSupp (i j : Bus B) (h : i ∉ compSet H hH c ∨ j ∉ compSet H hH c) :
        Matrix.vecMulVec v (star v) i j = 0 := by
      rcases h with h | h <;> simp [Matrix.vecMulVec_apply, hv _ h]
    have hOuter := Matrix.posSemidef_vecMulVec_self_star v
    rcases hFixed c with ⟨f, hf⟩ | ⟨f, hf⟩
    · exact r3_fixed_site_columns_ppt_on_support ctx H hH hDiag hNe hKern _
        (localCircuit_mem_G_of_3B3 ctx word hWord) _ f hf _ hOuter hSupp
    · apply swapped_word_ppt ctx word
      have hKer' := fun X => (swap_kernel ctx X).trans (hKern X)
      apply r3_fixed_site_columns_ppt_on_support ctx.swap H hH hDiag hNe hKer' _
        (localCircuit_mem_G_of_3B3 ctx.swap _ (mem_swapped_word ctx word hWord))
        (compSet H hH c) f _ _ hOuter hSupp
      intro i hi p q m hp
      rw [← localCircuit_swap]
      exact hf i hi (p.2, p.1) (q.2, q.1) m hp
  apply r3_le2_full_word_ppt_of_vertex_and_edge ctx H hH hKern hLe2 word hWord _ _ ρ hρ
  · intro i hi v hv
    exact hComponent (compOf H hH i) v (fun k hk => hv k (by simpa [hi] using hk))
  · intro i j hij he v hv
    have hEq := (compOf_eq_iff H hH i j).mpr (Relation.ReflTransGen.single ⟨hij, he⟩)
    have hi : i ∈ compSet H hH (compOf H hH i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hj : j ∈ compSet H hH (compOf H hH i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq.symm⟩
    apply hComponent (compOf H hH i) v
    intro k hk
    exact hv k (fun e => hk (by rw [e]; exact hi)) (fun e => hk (by rw [e]; exact hj))

/-- The matter matrix at an incoming and outgoing mediator label. -/
def mediatorEntry
    (W : CMatrix (Whole (Bus B)) (Whole (Bus B))) (m i : Bus B) : CMatrix Path Path :=
  fun p q => W (p, m) (q, i)

omit [DecidableEq B] [Nonempty B] in
private theorem mediatorEntry_mul (V W : CMatrix (Whole (Bus B)) (Whole (Bus B)))
    (m i : Bus B) :
    mediatorEntry (V * W) m i = ∑ k, mediatorEntry V m k * mediatorEntry W k i := by
  ext p q
  change (V * W) (p, m) (q, i) = _
  rw [Matrix.mul_apply, Fintype.sum_prod_type (f := fun x : Whole (Bus B) => _)]
  simp only [mediatorEntry, Matrix.mul_apply, Matrix.sum_apply]
  rw [Finset.sum_comm]

omit [Nonempty B] in
private theorem population_of_matrix_unit (ω : CMatrix Path Path)
    (W : CMatrix (Whole (Bus B)) (Whole (Bus B))) (m i j : Bus B) :
    Matrix.trace (compressedEffect ω W m * Matrix.single i j 1) =
      Matrix.trace (mediatorEntry W m i * ω * (mediatorEntry W m j)ᴴ) := by
  rw [compressedEffect_trace_eq_diag_sum]
  have hInner (p q : Path) (k : Bus B) :
      (W * (ω ⊗ₖ Matrix.single i j (1 : ℂ))) (p, m) (q, k) =
        if k = j then (mediatorEntry W m i * ω) p q else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type (f := fun x : Whole (Bus B) => _)]
    by_cases hk : k = j
    · subst k
      simp only [Matrix.kroneckerMap_apply, Matrix.single_apply, and_true, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.mul_apply, mediatorEntry]
    · simp [Matrix.kroneckerMap_apply, hk, Ne.symm hk]
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type (f := fun x : Whole (Bus B) => _),
    Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [hInner, Matrix.conjTranspose_apply, mediatorEntry, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Exact terminal strictness makes every phase edge visible in at least
one population outcome. Its two input columns therefore overlap in one
output mediator label and one output matter row. -/
theorem r3_terminal_edge_arrival_witness
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ k, X k k = 0) ∧ Matrix.trace (H * X) = 0)
    (i j : Bus B) (hij : i ≠ j) (hEdge : H j i ≠ 0) :
    ∃ (m : Bus B) (p r s : Path),
      ctx.T (p,m) (r,i) ≠ 0 ∧ ctx.T (p,m) (s,j) ≠ 0 := by
  by_contra! hNo
  let X : CMatrix (Bus B) (Bus B) := Matrix.single i j 1
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
    constructor
    · intro m
      change Matrix.trace (compressedEffect ctx.ω.matrix ctx.T m * Matrix.single i j 1) = 0
      rw [population_of_matrix_unit]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Finset.sum_mul, mediatorEntry]
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun r _ => ?_
      by_cases h : ctx.T (p,m) (r,i) = 0
      · simp [h]
      · simp [hNo m p r s h]
    · intro c
      rw [trace_orderProj_mul]
      refine Finset.sum_eq_zero fun s _ => ?_
      simp only [X, Matrix.single_apply]
      exact if_neg (fun h => hij (h.1.trans h.2.symm))
  exact hEdge (by simpa [X, Matrix.trace_mul_single] using ((hKern X).mp hX).2)

private theorem scalar_of_commutes_rank_three_slice (ω : CMatrix Path Path) (C : CMatrix Qubit Qubit)
    (hComm : ((1 : CMatrix Qubit Qubit) ⊗ₖ C) * ω = ω * ((1 : CMatrix Qubit Qubit) ⊗ₖ C))
    (h01 : Matrix.single 0 1 1 ∈ sliceSubspaceA_r3 (swapPathMatrix ω))
    (h10 : Matrix.single 1 0 1 ∈ sliceSubspaceA_r3 (swapPathMatrix ω)) :
    C = C 0 0 • 1 := by
  let S (a d : Qubit) : CMatrix Qubit Qubit := fun b e => ω (a, b) (d, e)
  have hBlock (a d : Qubit) : C * S a d = S a d * C := by
    ext b e
    have he := congrFun (congrFun hComm (a, b)) (d, e)
    fin_cases a <;> fin_cases d <;>
      simpa [S, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply,
        Matrix.one_apply] using he
  have hSlice (O : CMatrix Qubit Qubit) :
      C * sliceA_r3 (swapPathMatrix ω) O = sliceA_r3 (swapPathMatrix ω) O * C := by
    have he : sliceA_r3 (swapPathMatrix ω) O = ∑ a : Qubit, ∑ d : Qubit, O d a • S a d := by
      ext b e
      simp only [sliceA_r3, swapPathMatrix, Matrix.submatrix_apply, Equiv.prodComm_apply,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      simp [S, mul_comm]
    rw [he]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hBlock]
  obtain ⟨O, hO⟩ := h01
  obtain ⟨V, hV⟩ := h10
  change sliceA_r3 (swapPathMatrix ω) O = _ at hO
  change sliceA_r3 (swapPathMatrix ω) V = _ at hV
  have he01 := hO ▸ hSlice O
  have he10 := hV ▸ hSlice V
  have hv₁ := congrFun (congrFun he01 0) 0
  have hv₂ := congrFun (congrFun he10 1) 1
  have hv₃ := congrFun (congrFun he01 0) 1
  simp [Matrix.mul_apply, Matrix.single_apply] at hv₁ hv₂ hv₃
  ext a b
  fin_cases a <;> fin_cases b
  · simp
  · simpa using hv₂.symm
  · simpa using hv₁.symm
  · simpa using hv₃.symm

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem mediatorEntry_adj (W : CMatrix (Whole (Bus B)) (Whole (Bus B))) (i j : Bus B) :
    mediatorEntry Wᴴ i j = (mediatorEntry W j i)ᴴ := rfl

/-- A monomial B letter carries an edge to an edge if an admissible gate mixes
the two labels with a common A action. An invisible transported coherence
would force both a zero population trace and a scalar relative B action. -/
theorem r3_monomial_arrival_preserves_mixed_edge
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (h01 : Matrix.single 0 1 1 ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix)
    (h10 : Matrix.single 1 0 1 ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix)
    (u v : Bus B) (huv : u ≠ v)
    (A : CMatrix Qubit Qubit) (hA : Aᴴ * A = 1)
    (α β : Bus B → ℂ)
    (hαsupp : ∀ k, k ≠ u → k ≠ v → α k = 0)
    (hMix : α u * star (β u) ≠ 0)
    (G : CMatrix (Whole (Bus B)) (Whole (Bus B))) (hG : G ∈ ctx.G)
    (hα : ∀ k, mediatorEntry G k u = α k • (A ⊗ₖ (1 : CMatrix Qubit Qubit)))
    (hβ : ∀ k, mediatorEntry G k v = β k • (A ⊗ₖ (1 : CMatrix Qubit Qubit)))
    (F : CMatrix (Whole (Bus B)) (Whole (Bus B))) (hF : F ∈ ctx.G)
    (π : Bus B ≃ Bus B) (U : Bus B → CMatrix Qubit Qubit)
    (hU : ∀ k, (U k)ᴴ * U k = 1)
    (hForm : ∀ m i, mediatorEntry F m i =
      if m = π i then (1 : CMatrix Qubit Qubit) ⊗ₖ U i else 0) :
    H (π v) (π u) ≠ 0 := by
  intro hInvisible
  let X : CMatrix (Bus B) (Bus B) := Matrix.single (π u) (π v) 1
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
    apply (hKern X).mpr
    refine ⟨fun k => ?_, ?_⟩
    · simp [X, Matrix.single_apply]
      intro h1 h2
      exact huv (π.injective (h1.trans h2.symm))
    · simp [X, Matrix.trace_mul_single, hInvisible]
  let W := G * Fᴴ
  have hW : W ∈ ctx.G := ctx.hG_mul _ hG _ (ctx.hG_adj _ hF)
  have hFW : F * W ∈ ctx.G := ctx.hG_mul _ hF _ hW
  have hWentry (k i : Bus B) (c : ℂ)
      (hi : mediatorEntry G k i = c • (A ⊗ₖ (1 : CMatrix Qubit Qubit))) :
      mediatorEntry W k (π i) = c • (A ⊗ₖ (U i)ᴴ) := by
    rw [mediatorEntry_mul, Finset.sum_eq_single i]
    · rw [mediatorEntry_adj, hForm, if_pos rfl, hi, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, Matrix.smul_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, Matrix.one_mul]
    · intro j _ hj
      rw [mediatorEntry_adj, hForm, if_neg ((π.injective.ne hj).symm),
        Matrix.conjTranspose_zero, Matrix.mul_zero]
    · simp
  have hFWentry (k i : Bus B) :
      mediatorEntry (F * W) (π k) i =
        (((1 : CMatrix Qubit Qubit) ⊗ₖ U k) * mediatorEntry W k i) := by
    rw [mediatorEntry_mul, Finset.sum_eq_single k]
    · rw [hForm, if_pos rfl]
    · intro j _ hj
      rw [hForm, if_neg ((π.injective.ne hj).symm), Matrix.zero_mul]
    · simp
  let C := U v * (U u)ᴴ
  let Q := (1 : CMatrix Qubit Qubit) ⊗ₖ C
  let J := A ⊗ₖ (1 : CMatrix Qubit Qubit)
  let z := α u * star (β u)
  have hz : z ≠ 0 := hMix
  have hJ : Jᴴ * J = 1 := by
    simp [J, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA]
  have hOrth : α v * star (β v) = -(α u * star (β u)) := by
    have hIdentity : mediatorEntry (1 : CMatrix (Whole (Bus B)) (Whole (Bus B))) v u = 0 := by
      ext p q
      exact Matrix.one_apply_ne (fun he => huv (congrArg Prod.snd he).symm)
    have h := mediatorEntry_mul Gᴴ G v u
    rw [(ctx.hG_unit G hG).1, hIdentity] at h
    have he : (∑ k, (α k * star (β k)) • (1 : CMatrix Path Path)) = 0 := by
      simpa only [mediatorEntry_adj, hα, hβ, Matrix.conjTranspose_smul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, ← show J = A ⊗ₖ (1 : CMatrix Qubit Qubit) from rfl,
        hJ] using h.symm
    rw [Finset.sum_eq_add u v huv] at he
    · have hEntry := congrFun (congrFun he ((0, 0) : Path)) (0, 0)
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one, Matrix.zero_apply] at hEntry
      linear_combination hEntry
    · intro k _ hk
      simp [hαsupp k hk.1 hk.2]
    · simp
    · simp
  have hPop := (ctx.hAnn W hW X hX).2 u
  change Matrix.trace (compressedEffect ctx.ω.matrix W u * Matrix.single (π u) (π v) 1) = 0 at hPop
  rw [population_of_matrix_unit, hWentry u u (α u) (hα u), hWentry u v (β u) (hβ u),
    Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm (star (β u)) (α u)] at hPop
  have hQtrace : Matrix.trace (Q * ctx.ω.matrix) = 0 := by
    have h := (mul_eq_zero.mp hPop).resolve_left hz
    rw [Matrix.trace_mul_cycle, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_conjTranspose, ← Matrix.mul_kronecker_mul, hA] at h
    exact h
  have hPW := (ctx.hAnn (F * W) hFW X hX).1
  change readout ctx.ω.matrix (F * W) (Matrix.single (π u) (π v) 1) = 0 at hPW
  rw [readout, trace_single_input_blocks] at hPW
  change (∑ k, mediatorEntry (F * W) k (π u) * ctx.ω.matrix *
    (mediatorEntry (F * W) k (π v))ᴴ) = 0 at hPW
  rw [← Equiv.sum_comp π
    (fun k => mediatorEntry (F * W) k (π u) * ctx.ω.matrix *
      (mediatorEntry (F * W) k (π v))ᴴ)] at hPW
  simp only [hFWentry, hWentry _ _ _ (hα _),
    hWentry _ _ _ (hβ _), Matrix.mul_smul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul] at hPW
  rw [Finset.sum_eq_add u v huv] at hPW
  · have hUU (k : Bus B) : U k * (U k)ᴴ = 1 := mul_eq_one_comm.mp (hU k)
    simp only [hUU, Matrix.conjTranspose_smul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_comm (star (β u)) (α u), mul_comm (star (β v)) (α v), hOrth] at hPW
    have hJadj : Aᴴ ⊗ₖ (1 : CMatrix Qubit Qubit) = Jᴴ := by
      simp [J, Matrix.conjTranspose_kronecker]
    rw [hJadj] at hPW
    change z • (J * ctx.ω.matrix * (Aᴴ ⊗ₖ C)) +
      (-z) • ((A ⊗ₖ C) * ctx.ω.matrix * Jᴴ) = 0 at hPW
    have h1 : Aᴴ ⊗ₖ C = Q * Jᴴ := by
      simp [Q, J, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    have h2 : A ⊗ₖ C = J * Q := by simp [J, Q, ← Matrix.mul_kronecker_mul]
    rw [h1, h2, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hPW
    have hEq := sub_eq_zero.mp ((smul_eq_zero.mp hPW).resolve_left hz)
    have hComm : Q * ctx.ω.matrix = ctx.ω.matrix * Q := by
      calc
        _ = (Jᴴ * J) * (Q * ctx.ω.matrix) * (Jᴴ * J) := by rw [hJ, Matrix.one_mul, Matrix.mul_one]
        _ = Jᴴ * ((J * Q) * ctx.ω.matrix * Jᴴ) * J := by simp only [Matrix.mul_assoc]
        _ = Jᴴ * (J * ctx.ω.matrix * (Q * Jᴴ)) * J := by rw [hEq]
        _ = (Jᴴ * J) * (ctx.ω.matrix * Q) * (Jᴴ * J) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hJ, Matrix.one_mul, Matrix.mul_one]
    have hScalar := scalar_of_commutes_rank_three_slice ctx.ω.matrix C hComm h01 h10
    have hQ : Q = C 0 0 • (1 : CMatrix Path Path) := by
      calc
        Q = (1 : CMatrix Qubit Qubit) ⊗ₖ (C 0 0 • (1 : CMatrix Qubit Qubit)) :=
          congrArg ((1 : CMatrix Qubit Qubit) ⊗ₖ ·) hScalar
        _ = _ := by rw [Matrix.kronecker_smul, Matrix.one_kronecker_one]
    have h0 : C 0 0 = 0 := by
      simpa [hQ, Matrix.smul_mul, Matrix.trace_smul, ctx.ω.trace_one] using hQtrace
    have hCL : Cᴴ * C = 1 := by
      simp only [C, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (U v)ᴴ, hU v, Matrix.one_mul, hUU u]
    rw [hScalar, h0, zero_smul, Matrix.conjTranspose_zero, Matrix.zero_mul] at hCL
    exact zero_ne_one hCL
  · intro k _ hk
    simp [hαsupp k hk.1 hk.2]
  · simp
  · simp


omit [Nonempty B] in
private theorem word_preserves_A_label (word : List (LocalLetter B))
    (hWord : ∀ g, LocalLetter.siteA g ∈ word →
      ∀ (a b : Qubit) (i j : Bus B), a ≠ b → g (a, i) (b, j) = 0) :
    ∀ (p q : Path) (i j : Bus B), p.1 ≠ q.1 → localCircuit word (p, i) (q, j) = 0 := by
  induction word with
  | nil =>
    intro p q i j hpq
    exact Matrix.one_apply_ne (fun h => hpq (congrArg (fun x : Whole (Bus B) => x.1.1) h))
  | cons l word ih =>
    have hFirst : ∀ (p q : Path) (i j : Bus B), p.1 ≠ q.1 → l.toMatrix (p, i) (q, j) = 0 := by
      rintro ⟨a, b⟩ ⟨c, d⟩ i j h
      cases l with
      | siteA g =>
        change localLiftA g ((a, b), i) ((c, d), j) = 0
        simp [hWord g (List.mem_cons_self ..) a c i j h]
      | siteB g =>
        change localLiftB g ((a, b), i) ((c, d), j) = 0
        simp [h]
    intro p q i j hpq
    rw [localCircuit, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun ⟨r, k⟩ _ => ?_
    by_cases hr : p.1 = r.1
    · rw [hFirst r q k j (fun he => hpq (hr.trans he)), mul_zero]
    · rw [ih (fun g hg => hWord g (List.mem_cons_of_mem _ hg)) p r i k hr, zero_mul]

/-- On a split support, an initial paired A split gives PPT through any
admitted suffix that preserves the A label. In particular the suffix may
contain arbitrary admitted B letters, with any depth and any mediator basis. -/
theorem r3_paired_split_prefix_ppt_on_support
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (Splus : Set (Bus B)) (hSplit : IsR3SplitOrLocal g Splus)
    (S : Finset (Bus B)) (hS : ∀ i ∈ S, i ∈ Splus)
    (suffix : List (LocalLetter B)) (hMem : ∀ l ∈ suffix, l.toMatrix ∈ ctx.G)
    (hStay : ∀ t, LocalLetter.siteA t ∈ suffix →
      ∀ (a b : Qubit) (i j : Bus B), a ≠ b → t (a, i) (b, j) = 0)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef)
    (hSupport : ∀ i j, i ∉ S ∨ j ∉ S → ρ i j = 0) :
    (Classification.partialTranspose
      (readout ctx.ω.matrix (localCircuit (.siteA g :: suffix)) ρ)).PosSemidef := by
  have hCols : ∀ i ∈ S, ∃ f : Qubit, ∀ a m c, a ≠ f → g (a, m) (c, i) = 0 := by
    intro i hi
    obtain ⟨_, f, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h0, h1, _, _⟩ :=
      hSplit.2 i (hS i hi)
    refine ⟨f, ?_⟩
    intro a m c ha
    fin_cases c
    · simp [h0, ha]
    · simp [h1, ha]
  choose f hf using hCols
  let f' (i : Bus B) : Qubit := if hi : i ∈ S then f i hi else 0
  apply r3_fixed_site_columns_ppt_on_support ctx H hH hDiag hNe hKern
    (localCircuit (.siteA g :: suffix))
    (ctx.hG_mul _ (localCircuit_mem_G_of_3B3 ctx suffix hMem) _ hg)
    S f' _ ρ hρ hSupport
  intro i hi p q m hp
  have ha : p.1 ≠ f i hi := by simpa [f', hi] using hp
  rw [localCircuit, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun ⟨r, k⟩ _ => ?_
  by_cases hr : p.1 = r.1
  · have e : r.1 ≠ f i hi := fun he => ha (hr.trans he)
    change localCircuit suffix (p, m) (r, k) * localLiftA g (r, k) (q, i) = 0
    rcases r with ⟨a, b⟩
    rcases q with ⟨c, d⟩
    rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply]
    simp [hf i hi a k c e]
  · rw [word_preserves_A_label suffix hStay p r m k hr, zero_mul]


/-- The pair of exact edge controls with X and Z mediator axes has no
product mediator ray. The (s,t) labels are the eigenvalues of the two
matter control axes. All four images would have to be collinear. -/
theorem competing_axis_edge_has_no_product_ray (x : Qubit → ℂ) (hx : x ≠ 0) :
    let R (s : Qubit) : CMatrix Qubit Qubit :=
      ((1 / 2 : ℂ) • (1 + pauliX)) +
        (if s = 0 then Complex.I / 2 else -Complex.I / 2) • (1 - pauliX)
    let C (t : Qubit) : CMatrix Qubit Qubit :=
      Matrix.diagonal (fun q => if q = 0 then 1 else if t = 0 then Complex.I else -Complex.I)
    ¬ (∀ s t : Qubit, ∃ z : ℂ, (C t * R s).mulVec x = z • (C 0 * R 0).mulVec x) := by
  intro R C h
  let det₂ (u v : Qubit → ℂ) := u 0 * v 1 - u 1 * v 0
  have hdet (s t : Qubit) :
      det₂ ((C 0 * R 0).mulVec x) ((C t * R s).mulVec x) = 0 := by
    obtain ⟨z, hz⟩ := h s t
    rw [hz]
    simp only [det₂, Pi.smul_apply, smul_eq_mul]
    ring
  have he₁ : det₂ ((C 0 * R 0).mulVec x) ((C 1 * R 0).mulVec x) =
      -Complex.I * (x 0 ^ 2 + x 1 ^ 2) := by
    simp [det₂, C, R, Matrix.mulVec, dotProduct, Fin.sum_univ_two, pauliX, Matrix.one_apply]
    ring_nf
    simp
    ring
  have he₂ : det₂ ((C 0 * R 0).mulVec x) ((C 0 * R 1).mulVec x) =
      -(x 0 ^ 2 - x 1 ^ 2) := by
    simp [det₂, C, R, Matrix.mulVec, dotProduct, Fin.sum_univ_two, pauliX, Matrix.one_apply]
    ring_nf
    simp [Complex.I_sq]
  have h₁ : x 0 ^ 2 + x 1 ^ 2 = 0 :=
    (mul_eq_zero.mp (he₁.symm.trans (hdet 0 1))).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
  have h₂ : x 0 ^ 2 - x 1 ^ 2 = 0 := neg_eq_zero.mp (he₂.symm.trans (hdet 1 0))
  have h₀ : x 0 = 0 := by
    have hs : x 0 ^ 2 = 0 := by linear_combination (h₁ + h₂) / 2
    exact mul_self_eq_zero.mp (by simpa [pow_two] using hs)
  have h₁' : x 1 = 0 := by
    have hs : x 1 ^ 2 = 0 := by linear_combination (h₁ - h₂) / 2
    exact mul_self_eq_zero.mp (by simpa [pow_two] using hs)
  apply hx
  funext p
  fin_cases p
  · exact h₀
  · exact h₁'


section EdgeRestriction

private def incidence {L M : Type*} [DecidableEq M] (e : L ↪ M) : Matrix M L ℂ :=
  fun i j => if i = e j then 1 else 0

private theorem mul_incidence_apply {L M N : Type*} [Fintype M] [DecidableEq M]
    (e : L ↪ M) (W : Matrix N M ℂ) (p : N) (j : L) :
    (W * incidence e) p j = W p (e j) := by
  simp [incidence, Matrix.mul_apply, mul_ite]

private theorem incidence_mul_image {L M N : Type*} [Fintype L] [DecidableEq M]
    (e : L ↪ M) (W : Matrix L N ℂ) (i : L) (q : N) :
    (incidence e * W) (e i) q = W i q := by
  classical
  simp [incidence, Matrix.mul_apply, ite_mul, e.injective.eq_iff]

private def embedMatrix {L M : Type*} [Fintype L] [DecidableEq M] (e : L ↪ M)
    (X : CMatrix L L) : CMatrix M M :=
  incidence e * X * (incidence e)ᴴ

private theorem embedMatrix_image {L M : Type*} [Fintype L] [DecidableEq M]
    (e : L ↪ M) (X : CMatrix L L) (i j : L) :
    embedMatrix e X (e i) (e j) = X i j := by
  classical
  simp [embedMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, incidence,
    e.injective.eq_iff, ite_mul, mul_ite]

private theorem embedMatrix_off_range {L M : Type*} [Fintype L] [DecidableEq M]
    (e : L ↪ M) (X : CMatrix L L) (i j : M)
    (h : i ∉ Set.range e ∨ j ∉ Set.range e) : embedMatrix e X i j = 0 := by
  rcases h with h | h
  · have h0 (a : L) : incidence e i a = 0 := if_neg (fun he => h ⟨a, he.symm⟩)
    simp [embedMatrix, Matrix.mul_apply, h0]
  · have h0 (a : L) : incidence e j a = 0 := if_neg (fun he => h ⟨a, he.symm⟩)
    simp [embedMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, h0]

private def onWhole {M : Type*} (e : Qubit ↪ M) : Whole Qubit ↪ Whole M :=
  ⟨fun p => (p.1, e p.2), fun _ _ h =>
    Prod.ext (congrArg (fun p : Whole M => p.1) h) (e.injective (congrArg Prod.snd h))⟩

/-- Restrict a whole gate to a two-label mediator sector by an intertwiner.
The embedding retains the entire matter space. -/
def RestrictsToEdge (e : Qubit ↪ Bus B)
    (W : CMatrix (Whole (Bus B)) (Whole (Bus B))) (V : CMatrix (Whole Qubit) (Whole Qubit)) : Prop :=
  W * incidence (onWhole e) = incidence (onWhole e) * V

omit [Nonempty B] in
private theorem RestrictsToEdge.mul {e : Qubit ↪ Bus B}
    {W Z : CMatrix (Whole (Bus B)) (Whole (Bus B))} {V U : CMatrix (Whole Qubit) (Whole Qubit)}
    (hW : RestrictsToEdge e W V) (hZ : RestrictsToEdge e Z U) :
    RestrictsToEdge e (W * Z) (V * U) := by
  change W * incidence (onWhole e) = _ at hW
  change Z * incidence (onWhole e) = _ at hZ
  change (W * Z) * incidence (onWhole e) = _
  rw [Matrix.mul_assoc, hZ, ← Matrix.mul_assoc, hW, Matrix.mul_assoc]

omit [Nonempty B] in
private theorem RestrictsToEdge.adj {e : Qubit ↪ Bus B}
    {W : CMatrix (Whole (Bus B)) (Whole (Bus B))} {V : CMatrix (Whole Qubit) (Whole Qubit)}
    (h : RestrictsToEdge e W V) (hW : Wᴴ * W = 1) (hV : V * Vᴴ = 1) :
    RestrictsToEdge e Wᴴ Vᴴ := by
  let E := incidence (onWhole e)
  change W * E = E * V at h
  change Wᴴ * E = E * Vᴴ
  calc
    Wᴴ * E = Wᴴ * (E * V) * Vᴴ := by
      rw [Matrix.mul_assoc Wᴴ (E * V) Vᴴ, Matrix.mul_assoc E V Vᴴ, hV, Matrix.mul_one]
    _ = E * Vᴴ := by rw [← h, ← Matrix.mul_assoc Wᴴ W, hW, Matrix.one_mul]

omit [Nonempty B] in
private theorem RestrictsToEdge.entry {e : Qubit ↪ Bus B}
    {W : CMatrix (Whole (Bus B)) (Whole (Bus B))} {V : CMatrix (Whole Qubit) (Whole Qubit)}
    (h : RestrictsToEdge e W V) (p q : Path) (k l : Qubit) :
    W (p, e k) (q, e l) = V (p, k) (q, l) := by
  have he := congrFun (congrFun h (onWhole e (p,k))) (q,l)
  simpa only [mul_incidence_apply, incidence_mul_image] using he

omit [Nonempty B] in
private theorem RestrictsToEdge.outside {e : Qubit ↪ Bus B}
    {W : CMatrix (Whole (Bus B)) (Whole (Bus B))} {V : CMatrix (Whole Qubit) (Whole Qubit)}
    (h : RestrictsToEdge e W V) (p q : Path) (k : Bus B) (l : Qubit)
    (hk : k ∉ Set.range e) : W (p,k) (q,e l) = 0 := by
  have he := congrFun (congrFun h (p,k)) (q,l)
  rw [mul_incidence_apply] at he
  change W (p,k) (q,e l) = _ at he
  rw [he, Matrix.mul_apply]
  exact Finset.sum_eq_zero fun r _ =>
    mul_eq_zero_of_left (if_neg (fun hr => hk ⟨r.2, (congrArg Prod.snd hr).symm⟩)) _

omit [Fintype B] [Nonempty B] in
private theorem edge_incidence_kronecker (e : Qubit ↪ Bus B) :
    incidence (onWhole e) = (1 : CMatrix Path Path) ⊗ₖ incidence e := by
  ext ⟨p,m⟩ ⟨q,i⟩
  by_cases hp : p = q <;> by_cases hm : m = e i <;>
    simp [incidence, onWhole, Matrix.kroneckerMap_apply, hp, hm]

omit [Nonempty B] in
private theorem trace_embed_whole (e : Qubit ↪ Bus B) (Q : CMatrix (Whole Qubit) (Whole Qubit)) :
    partialTraceRight (embedMatrix (onWhole e) Q) = partialTraceRight Q := by
  ext p q
  change (∑ m, embedMatrix (onWhole e) Q (p,m) (q,m)) = ∑ i, Q (p,i) (q,i)
  let S : Finset (Bus B) := Finset.univ.map e
  have hS : (∑ m ∈ S, embedMatrix (onWhole e) Q (p,m) (q,m)) =
      ∑ i, Q (p,i) (q,i) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact embedMatrix_image (onWhole e) Q (p,i) (q,i)
  rw [← hS]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_
  have hout : (p,m) ∉ Set.range (onWhole e) := by
    rintro ⟨⟨q',i⟩,hi⟩
    exact hm (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, congrArg Prod.snd hi⟩)
  exact embedMatrix_off_range _ _ _ _ (Or.inl hout)

omit [Nonempty B] in
private theorem edge_restricted_readout (e : Qubit ↪ Bus B) (ω : CMatrix Path Path)
    (W : CMatrix (Whole (Bus B)) (Whole (Bus B))) (V : CMatrix (Whole Qubit) (Whole Qubit))
    (h : RestrictsToEdge e W V) (X : CMatrix Qubit Qubit) :
    readout ω W (embedMatrix e X) = partialTraceRight (V * (ω ⊗ₖ X) * Vᴴ) := by
  let J := incidence (onWhole e)
  have hJ : J = (1 : CMatrix Path Path) ⊗ₖ incidence e := edge_incidence_kronecker e
  have hTensor : ω ⊗ₖ embedMatrix e X = J * (ω ⊗ₖ X) * Jᴴ := by
    rw [hJ, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rfl
  change W * J = J * V at h
  have hProduct : W * (ω ⊗ₖ embedMatrix e X) * Wᴴ =
      embedMatrix (onWhole e) (V * (ω ⊗ₖ X) * Vᴴ) := by
    rw [hTensor]
    calc
      _ = (W * J) * (ω ⊗ₖ X) * (W * J)ᴴ := by
        simp only [Matrix.mul_assoc, Matrix.conjTranspose_mul]
      _ = _ := by
        rw [h]
        simp only [embedMatrix, J, Matrix.mul_assoc, Matrix.conjTranspose_mul]
  rw [readout, hProduct, trace_embed_whole]

omit [Fintype B] [Nonempty B] in
private theorem embed_single (e : Qubit ↪ Bus B) (i j : Qubit) (z : ℂ) :
    embedMatrix e (Matrix.single i j z) = Matrix.single (e i) (e j) z := by
  ext a b
  by_cases ha : a ∈ Set.range e <;> by_cases hb : b ∈ Set.range e
  · obtain ⟨a,rfl⟩ := ha
    obtain ⟨b,rfl⟩ := hb
    rw [embedMatrix_image]
    simp [Matrix.single_apply, e.injective.eq_iff]
  · rw [embedMatrix_off_range _ _ _ _ (Or.inr hb)]
    simp [show e j ≠ b from fun h => hb ⟨j,h⟩]
  · rw [embedMatrix_off_range _ _ _ _ (Or.inl ha)]
    simp [show e i ≠ a from fun h => ha ⟨i,h⟩]
  · rw [embedMatrix_off_range _ _ _ _ (Or.inl ha)]
    simp [show e i ≠ a from fun h => ha ⟨i,h⟩]

end EdgeRestriction


section SplitObstructions

private theorem skew_edge_in_shadow
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (e : Qubit ↪ Bus B) (hSym : H (e 0) (e 1) = H (e 1) (e 0)) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (embedMatrix e pauliY) := by
  have he : pauliY = Matrix.single 0 1 (-Complex.I) + Matrix.single 1 0 Complex.I := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pauliY]
  have hm : embedMatrix e pauliY =
      Matrix.single (e 0) (e 1) (-Complex.I) + Matrix.single (e 1) (e 0) Complex.I := by
    rw [he, ← embed_single e 0 1 (-Complex.I), ← embed_single e 1 0 Complex.I]
    simp only [embedMatrix, Matrix.mul_add, Matrix.add_mul]
  apply (hKern _).mpr
  rw [hm]
  refine ⟨fun k => ?_, ?_⟩
  · have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
    simp only [Matrix.add_apply, Matrix.single_apply]
    by_cases h0 : e 0 = k <;> by_cases h1 : e 1 = k <;> simp_all
  · simp [Matrix.mul_add, Matrix.trace_add, Matrix.trace_mul_single, hSym, mul_comm]

private theorem invisible_edge_readout
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (e : Qubit ↪ Bus B) (hSym : H (e 0) (e 1) = H (e 1) (e 0))
    (W : CMatrix (Whole (Bus B)) (Whole (Bus B))) (hW : W ∈ ctx.G)
    (V : CMatrix (Whole Qubit) (Whole Qubit)) (hV : RestrictsToEdge e W V) :
    partialTraceRight (V * (ctx.ω.matrix ⊗ₖ pauliY) * Vᴴ) = 0 := by
  rw [← edge_restricted_readout e ctx.ω.matrix W V hV]
  exact (ctx.hAnn W hW _ (skew_edge_in_shadow ctx H hKern e hSym)).1

/-- A swap of the matter qubit and the edge bit, with phases on the four
basis columns. This allows separate phases for the two sites. -/
def phasedEdgeSwap (η : Qubit → Qubit → ℂ) : CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
  fun (a,i) (b,j) => if a = j ∧ i = b then η b j else 0

/-- The paired SWAP · CZ on the binary edge sector. -/
def pairedEdgeSwapCZ : CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
  phasedEdgeSwap (fun a m => if a = 1 ∧ m = 1 then -1 else 1)

/-- A real mediator rotation on the embedded binary edge sector. -/
def realEdgeRotation (c s : ℝ) : CMatrix Qubit Qubit :=
  !![(c : ℂ), (s : ℂ); -(s : ℂ), (c : ℂ)]

private def splitRotationProduct (c s : ℝ) : CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
  let S := pairedEdgeSwapCZ
  let R := (1 : CMatrix Qubit Qubit) ⊗ₖ realEdgeRotation c s
  S * R * S * R * S

set_option maxHeartbeats 2500000 in
private theorem five_letter_coeff (c s : ℝ) (a b : Qubit) :
    let G := splitRotationProduct c s
    Matrix.trace ((gBlk G 0 b)ᴴ * gBlk G 0 a * pauliY) =
      if a = b then 0 else if a = 0 then 4 * Complex.I * (c : ℂ)^2 * (s : ℂ)^2
        else -(4 * Complex.I * (c : ℂ)^2 * (s : ℂ)^2) := by
  fin_cases a <;> fin_cases b <;>
    norm_num [splitRotationProduct, pairedEdgeSwapCZ, phasedEdgeSwap, realEdgeRotation,
      gBlk, pauliY, Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply,
      Complex.star_def] <;> ring

/-- The five-letter word S R S R S obstructs a genuinely mixing real
mediator rotation on an edge carrying a canonical paired split. The
equatorial slice condition supplies the off-diagonal asymmetry it reads. -/
private theorem split_rotation_skew_obstruction
    (ω : CMatrix Path Path)
    (hSlice : ∀ O : CMatrix Qubit Qubit,
      O ∈ sliceSubspaceA_r3 ω ↔ O 0 0 - O 1 1 = 0)
    (c s : ℝ)
    (hz : let W := localLiftA (splitRotationProduct c s)
      ∀ b d : Qubit, partialTraceRight (W * (ω ⊗ₖ pauliY) * Wᴴ) (0,b) (0,d) = 0) :
    c = 0 ∨ s = 0 := by
  by_contra! hn
  let K := 4 * Complex.I * (c : ℂ)^2 * (s : ℂ)^2
  have hK : K ≠ 0 := mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hn.1)))
    (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hn.2))
  have hEq (b d : Qubit) : ω (0,b) (1,d) = ω (1,b) (0,d) := by
    have he := hz b d
    rw [partialTraceRight_localLiftA_entry] at he
    simp only [Fin.sum_univ_two, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul, five_letter_coeff, zero_ne_one, one_ne_zero, if_true, if_false,
      mul_zero, zero_add, add_zero] at he
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show K * (ω (0,b) (1,d) - ω (1,b) (0,d)) = 0 by
        dsimp only [K]
        linear_combination he)).resolve_left hK
  have hYmem : pauliY ∈ sliceSubspaceA_r3 ω :=
    (hSlice _).mpr (by simp [pauliY])
  obtain ⟨O, hO⟩ := hYmem
  change sliceA_r3 ω O = pauliY at hO
  have he : sliceA_r3 ω O 0 1 = sliceA_r3 ω O 1 0 := by
    simp only [sliceA_r3, hEq]
  rw [hO] at he
  have hi := congrArg Complex.im he
  norm_num [pauliY] at hi

/-- The canonical paired split excludes every genuinely mixing real
mediator rotation on the same invariant edge. -/
theorem r3_paired_split_excludes_real_edge_rotation
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hSlice : ∀ O : CMatrix Qubit Qubit,
      O ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔ O 0 0 - O 1 1 = 0)
    (e : Qubit ↪ Bus B) (hSym : H (e 0) (e 1) = H (e 1) (e 0))
    (S R : CMatrix (Whole (Bus B)) (Whole (Bus B))) (hS : S ∈ ctx.G) (hR : R ∈ ctx.G)
    (c s : ℝ)
    (hSplit : RestrictsToEdge e S (localLiftA pairedEdgeSwapCZ))
    (hRot : RestrictsToEdge e R (localLiftA ((1 : CMatrix Qubit Qubit) ⊗ₖ realEdgeRotation c s))) :
    c = 0 ∨ s = 0 := by
  let W := S * R * S * R * S
  have hW : W ∈ ctx.G := ctx.hG_mul _
    (ctx.hG_mul _ (ctx.hG_mul _ (ctx.hG_mul _ hS _ hR) _ hS) _ hR) _ hS
  have hRest : RestrictsToEdge e W (localLiftA (splitRotationProduct c s)) := by
    simpa only [splitRotationProduct, ← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_mul] using
      ((((hSplit.mul hRot).mul hSplit).mul hRot).mul hSplit)
  have hz := invisible_edge_readout ctx H hKern e hSym _ hW _ hRest
  exact split_rotation_skew_obstruction ctx.ω.matrix hSlice c s
    (fun b d => by simpa only [Matrix.zero_apply] using congrFun (congrFun hz (0,b)) (0,d))

set_option maxHeartbeats 2200000 in
private theorem opposite_split_readout_entry
    (ω : CMatrix Path Path) (η ξ : Qubit → Qubit → ℂ) (a : Qubit)
    (hξ : ∀ b c, ξ b c * star (ξ b c) = 1) :
    let V := localLiftB (phasedEdgeSwap ξ) * localLiftA (phasedEdgeSwap η)
    partialTraceRight (V * (ω ⊗ₖ pauliY) * Vᴴ) (0,a) (1,a) =
      (-Complex.I * η a 0 * star (η a 1)) * ∑ b : Qubit, ω (a,b) (a,b) := by
  simp only [Complex.star_def] at hξ
  fin_cases a <;>
    simp [phasedEdgeSwap, partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two, pauliY]
  · linear_combination
      (ω (0,0) (0,0) * (-Complex.I * η 0 0 * (starRingEnd ℂ) (η 0 1))) * (hξ 0 0) +
      (ω (0,1) (0,1) * (-Complex.I * η 0 0 * (starRingEnd ℂ) (η 0 1))) * (hξ 1 0)
  · linear_combination
      (ω (1,0) (1,0) * (-Complex.I * η 1 0 * (starRingEnd ℂ) (η 1 1))) * (hξ 0 1) +
      (ω (1,1) (1,1) * (-Complex.I * η 1 0 * (starRingEnd ℂ) (η 1 1))) * (hξ 1 1)

/-- Opposite-site phased swaps on the same real-gauged edge are incompatible
with the exact shadow. The two-letter word reads the source trace on the
invisible skew edge probe, even with independent column phases. -/
theorem r3_opposite_paired_edge_splits_impossible
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (e : Qubit ↪ Bus B) (hSym : H (e 0) (e 1) = H (e 1) (e 0))
    (A F : CMatrix (Whole (Bus B)) (Whole (Bus B))) (hA : A ∈ ctx.G) (hF : F ∈ ctx.G)
    (η ξ : Qubit → Qubit → ℂ) (hη : ∀ a m, η a m ≠ 0)
    (hξ : ∀ b m, ξ b m * star (ξ b m) = 1)
    (hAS : RestrictsToEdge e A (localLiftA (phasedEdgeSwap η)))
    (hFS : RestrictsToEdge e F (localLiftB (phasedEdgeSwap ξ))) : False := by
  have hZ := invisible_edge_readout ctx H hKern e hSym _ (ctx.hG_mul _ hF _ hA)
    _ (hFS.mul hAS)
  have hSum (a : Qubit) : ∑ b : Qubit, ctx.ω.matrix (a,b) (a,b) = 0 := by
    have he := congrFun (congrFun hZ (0,a)) (1,a)
    rw [opposite_split_readout_entry _ _ _ _ hξ, Matrix.zero_apply] at he
    exact (mul_eq_zero.mp he).resolve_left
      (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (hη _ _))
        (star_ne_zero.mpr (hη _ _)))
  have ht := ctx.ω.trace_one
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, hSum, Finset.sum_const_zero] at ht
  exact zero_ne_one ht

end SplitObstructions


section SplitWords

private abbrev BBlock := CMatrix Qubit Qubit

private def edgeTwist (p : Bool) (a m : Qubit) : Qubit × Qubit :=
  if p then (m,a) else (a,m)

private def routedEdge (p : Bool) (F : Qubit → Qubit → BBlock) :
    CMatrix (Whole Qubit) (Whole Qubit) :=
  fun ((a,b),m) ((d,f),n) =>
    if a = (edgeTwist p d n).1 then
      if m = (edgeTwist p d n).2 then F d n b f else 0 else 0

set_option maxHeartbeats 1200000 in
private theorem routedEdge_mul (p q : Bool) (V U : Qubit → Qubit → BBlock) :
    routedEdge q U * routedEdge p V =
      routedEdge (q ^^ p) (fun a m => U (edgeTwist p a m).1 (edgeTwist p a m).2 * V a m) := by
  ext ⟨⟨a,b⟩,m⟩ ⟨⟨d,f⟩,n⟩
  cases p <;> cases q <;>
    fin_cases a <;> fin_cases m <;> fin_cases d <;> fin_cases n <;>
    simp [routedEdge, edgeTwist, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem routedEdge_one : routedEdge false (fun _ _ => (1 : BBlock)) = 1 := by
  ext ⟨⟨a,b⟩,m⟩ ⟨⟨d,f⟩,n⟩
  by_cases ha : a = d <;> by_cases hb : b = f <;> by_cases hm : m = n <;>
    simp [routedEdge, edgeTwist, Matrix.one_apply, ha, hb, hm]

private theorem split_is_routed (φ : Qubit → Qubit → ℂ) :
    localLiftA (phasedEdgeSwap φ) =
      routedEdge true (fun a m => φ a m • (1 : BBlock)) := by
  ext ⟨⟨a,b⟩,m⟩ ⟨⟨d,f⟩,n⟩
  by_cases ha : a = n <;> by_cases hb : b = f <;> by_cases hm : m = d <;>
    simp [phasedEdgeSwap, routedEdge, edgeTwist, ha, hb, hm]

/-- Edge restrictions admitted by the split-word return. Site A can swap the
matter qubit with the edge bit or apply diagonal phases. Site B applies a
qubit unitary controlled by the edge bit. -/
inductive SplitEdgeAction where
  | split (phase : Qubit → Qubit → ℂ)
  | phaseA (phase : Qubit → Qubit → ℂ)
  | controlB (U : Qubit → CMatrix Qubit Qubit)

/-- The whole two-label matrix for an edge action. -/
def SplitEdgeAction.toMatrix : SplitEdgeAction → CMatrix (Whole Qubit) (Whole Qubit)
  | .split φ => localLiftA (phasedEdgeSwap φ)
  | .phaseA φ => routedEdge false (fun a m => φ a m • (1 : BBlock))
  | .controlB U => routedEdge false (fun _ m => U m)

/-- Phase columns have modulus one. A control's unitarity follows from
its restriction from an admitted whole gate. -/
def SplitEdgeAction.UnitPhases : SplitEdgeAction → Prop
  | .split φ | .phaseA φ => ∀ a m, φ a m * star (φ a m) = 1
  | .controlB _ => True

private def diagonalA (ω : CMatrix Path Path) (a : Qubit) : BBlock :=
  fun b d => ω (a,b) (a,d)

set_option maxHeartbeats 1500000 in
private theorem control_after_split_readout (ω : CMatrix Path Path)
    (η : Qubit → Qubit → ℂ) (U : Qubit → BBlock)
    (b d : Qubit) :
    let W := routedEdge false (fun _ m => U m) * localLiftA (phasedEdgeSwap η)
    partialTraceRight (W * (ω ⊗ₖ pauliY) * Wᴴ) (0,b) (1,d) =
      -Complex.I * (η 0 0 * star (η 0 1) * (U 0 * diagonalA ω 0 * (U 0)ᴴ) b d +
        η 1 0 * star (η 1 1) * (U 1 * diagonalA ω 1 * (U 1)ᴴ) b d) := by
  simp [phasedEdgeSwap, routedEdge, edgeTwist, diagonalA, partialTraceRight,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Matrix.kroneckerMap_apply, pauliY]
  ring

omit [Nonempty B] in
private theorem restrictsToEdge_one (e : Qubit ↪ Bus B) :
    RestrictsToEdge e 1 1 := by
  simp [RestrictsToEdge]

/-- Exact shadow forces the two relative phases of any admitted
equal-block swap on an invariant edge to be opposite. -/
theorem r3_phased_edge_swap_relative_signs
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (e : Qubit ↪ Bus B) (hSym : H (e 0) (e 1) = H (e 1) (e 0))
    (S : CMatrix (Whole (Bus B)) (Whole (Bus B))) (hS : S ∈ ctx.G)
    (η : Qubit → Qubit → ℂ) (hSplit : RestrictsToEdge e S (localLiftA (phasedEdgeSwap η)))
    (hEquator : ∀ b d : Qubit, ctx.ω.matrix (1,b) (1,d) = ctx.ω.matrix (0,b) (0,d)) :
    η 1 0 * star (η 1 1) = -(η 0 0 * star (η 0 1)) := by
  let D := diagonalA ctx.ω.matrix 0
  have hD : diagonalA ctx.ω.matrix 1 = D := Matrix.ext hEquator
  have h1 : RestrictsToEdge e (1 : CMatrix (Whole (Bus B)) (Whole (Bus B)))
      (routedEdge false fun _ _ => (1 : BBlock)) := by
    rw [routedEdge_one]
    exact restrictsToEdge_one e
  have hz := invisible_edge_readout ctx H hKern e hSym _ (ctx.hG_mul _ ctx.hG_one _ hS)
    _ (h1.mul hSplit)
  have hNZ : ∃ b : Qubit, D b b ≠ 0 := by
    by_contra! h
    have ht := ctx.ω.trace_one
    simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      hEquator, show ctx.ω.matrix (0,0) (0,0) = 0 from h 0,
      show ctx.ω.matrix (0,1) (0,1) = 0 from h 1] at ht
  obtain ⟨b, hb⟩ := hNZ
  have hx := congrFun (congrFun hz (0,b)) (1,b)
  rw [control_after_split_readout _ η (fun _ => 1) b b, Matrix.zero_apply] at hx
  simp only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, hD,
    show diagonalA ctx.ω.matrix 0 = D from rfl] at hx
  have h0 := ((mul_eq_zero.mp hx).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero))
  have hFact : (η 1 0 * star (η 1 1) + η 0 0 * star (η 0 1)) * D b b = 0 := by
    linear_combination h0
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hFact).resolve_right hb)

private theorem phase_diagonal_unitary (u : Qubit → ℂ)
    (hu : ∀ a, u a * star (u a) = 1) :
    (Matrix.diagonal u)ᴴ * Matrix.diagonal u = 1 ∧
      Matrix.diagonal u * (Matrix.diagonal u)ᴴ = 1 := by
  have h : Matrix.diagonal u * (Matrix.diagonal u)ᴴ = 1 := by
    ext i j
    by_cases he : i = j
    · subst j
      simpa using hu i
    · simp [he]
  exact ⟨mul_eq_one_comm.mp h, h⟩

private theorem split_phase_factorization (η : Qubit → Qubit → ℂ)
    (hη : ∀ a m, η a m * star (η a m) = 1)
    (hSigns : η 1 0 * star (η 1 1) = -(η 0 0 * star (η 0 1))) :
    ∃ n m : Qubit → ℂ, (∀ a, n a * star (n a) = 1) ∧ (∀ a, m a * star (m a) = 1) ∧
      phasedEdgeSwap η =
        (Matrix.diagonal n ⊗ₖ (1 : BBlock)) * pairedEdgeSwapCZ *
          (Matrix.diagonal m ⊗ₖ (1 : BBlock)) := by
  let m (a : Qubit) := η a 0
  let n (i : Qubit) := η 0 i * star (η 0 0)
  have hn0 : n 0 = 1 := hη 0 0
  have hn (i : Qubit) : n i * star (n i) = 1 := by
    dsimp only [n]
    rw [star_mul', star_star]
    calc
      _ = (η 0 i * star (η 0 i)) * (η 0 0 * star (η 0 0)) := by ring
      _ = 1 := by rw [hη, hη, one_mul]
  have hFactor (a i : Qubit) :
      η a i = n i * (if a = 1 ∧ i = 1 then -1 else 1) * m a := by
    fin_cases a <;> fin_cases i
    · simp [m, hn0]
    · change η 0 1 = (η 0 1 * star (η 0 0)) * 1 * η 0 0
      rw [mul_one, mul_assoc, mul_comm (star (η 0 0)), hη, mul_one]
    · simp [m, hn0]
    · change η 1 1 = (η 0 1 * star (η 0 0)) * (-1) * η 1 0
      have hz := congrArg (fun z : ℂ => star z * η 1 0) hSigns
      simp only [star_mul', star_neg, star_star] at hz
      linear_combination hz - η 1 1 * hη 1 0
  refine ⟨n, m, hn, fun a => hη a 0, ?_⟩
  ext ⟨a,i⟩ ⟨b,j⟩
  fin_cases a <;> fin_cases i <;> fin_cases b <;> fin_cases j <;>
    norm_num [pairedEdgeSwapCZ, phasedEdgeSwap, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.kroneckerMap_apply, Matrix.one_apply, hFactor]

private theorem pairedEdgeSwapCZ_adjoint : pairedEdgeSwapCZᴴ = pairedEdgeSwapCZ := by
  ext ⟨a,i⟩ ⟨b,j⟩
  fin_cases a <;> fin_cases i <;> fin_cases b <;> fin_cases j <;>
    norm_num [pairedEdgeSwapCZ, phasedEdgeSwap, Matrix.conjTranspose_apply]

private theorem pairedEdgeSwapCZ_unitary : pairedEdgeSwapCZ * pairedEdgeSwapCZᴴ = 1 := by
  ext ⟨a,i⟩ ⟨b,j⟩
  fin_cases a <;> fin_cases i <;> fin_cases b <;> fin_cases j <;>
    norm_num [pairedEdgeSwapCZ, phasedEdgeSwap, Matrix.conjTranspose_apply, Matrix.mul_apply,
      Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem localLiftA_fixedMediator (A : BBlock) :
    localLiftA (A ⊗ₖ (1 : BBlock)) =
      (A ⊗ₖ (1 : BBlock)) ⊗ₖ (1 : BBlock) := by
  ext ⟨⟨a,b⟩,i⟩ ⟨⟨d,f⟩,j⟩
  rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply]
  change (if b = f then A a d * (1 : BBlock) i j else 0) = A a d * (1 : BBlock) b f * (1 : BBlock) i j
  by_cases h : b = f
  · subst f
    simp
  · rw [if_neg h, Matrix.one_apply_ne h, mul_zero, zero_mul]

/-- In the five-letter obstruction the middle swap may be adjointed.
The endpoint phase factors then cancel across the two mediator rotations,
so arbitrary unit phases on the swap columns are covered. -/
theorem r3_phased_split_excludes_real_edge_rotation
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hSlice : ∀ O : BBlock, O ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔ O 0 0 - O 1 1 = 0)
    (e : Qubit ↪ Bus B) (hSym : H (e 0) (e 1) = H (e 1) (e 0))
    (S R : CMatrix (Whole (Bus B)) (Whole (Bus B))) (hS : S ∈ ctx.G) (hR : R ∈ ctx.G)
    (η : Qubit → Qubit → ℂ) (hη : ∀ a m, η a m * star (η a m) = 1) (c s : ℝ)
    (hSplit : RestrictsToEdge e S (localLiftA (phasedEdgeSwap η)))
    (hRot : RestrictsToEdge e R (localLiftA ((1 : BBlock) ⊗ₖ realEdgeRotation c s))) :
    c = 0 ∨ s = 0 := by
  let A := phasedEdgeSwap η
  let V := (1 : BBlock) ⊗ₖ realEdgeRotation c s
  have hEquator := equal_diagonal_blocks_of_equatorial ctx.ω.matrix hSlice
  have hSigns := r3_phased_edge_swap_relative_signs ctx H hKern e hSym S hS η hSplit
    (fun b d => (hEquator b d).symm)
  obtain ⟨n, m, hn, hm, hFactor⟩ := split_phase_factorization η hη hSigns
  let P : BBlock := Matrix.diagonal m
  let Q : BBlock := Matrix.diagonal n
  let L := P ⊗ₖ (1 : BBlock)
  let U := Q ⊗ₖ (1 : BBlock)
  have hP : Pᴴ * P = 1 ∧ P * Pᴴ = 1 := phase_diagonal_unitary m hm
  have hQ : Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 := phase_diagonal_unitary n hn
  have hL : L * Lᴴ = 1 := by
    simp only [L, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      hP.2, Matrix.one_mul, Matrix.one_kronecker_one]
  have hU : Uᴴ * U = 1 := by
    simp only [U, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      hQ.1, Matrix.one_mul, Matrix.one_kronecker_one]
  change A = U * pairedEdgeSwapCZ * L at hFactor
  have hA : A * Aᴴ = 1 := by
    calc
      _ = U * (pairedEdgeSwapCZ * (L * Lᴴ) * pairedEdgeSwapCZᴴ) * Uᴴ := by
        simp only [hFactor, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hL, Matrix.mul_one, pairedEdgeSwapCZ_unitary, Matrix.mul_one, mul_eq_one_comm.mp hU]
  have hWhole : localLiftA A * (localLiftA A)ᴴ = 1 := by
    rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftA_conjTranspose,
      HeadlineShadowGQuantumB2GraphDispatch.localLiftA_mul, hA]
    ext ⟨⟨a,b⟩,i⟩ ⟨⟨d,f⟩,j⟩
    rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply]
    by_cases hb : b = f <;> simp [Matrix.one_apply, Prod.ext_iff, and_comm, hb]
  have hS' := hSplit.adj (ctx.hG_unit _ hS).1 hWhole
  rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftA_conjTranspose] at hS'
  have hW := ctx.hG_mul _
    (ctx.hG_mul _ (ctx.hG_mul _ (ctx.hG_mul _ hS _ hR) _ (ctx.hG_adj _ hS)) _ hR) _ hS
  have hRest : RestrictsToEdge e (S * R * Sᴴ * R * S) (localLiftA (A * V * Aᴴ * V * A)) := by
    simpa only [HeadlineShadowGQuantumB2GraphDispatch.localLiftA_mul] using
      ((((hSplit.mul hRot).mul hS').mul hRot).mul hSplit)
  have hz := invisible_edge_readout ctx H hKern e hSym _ hW _ hRest
  have hCommL : L * V = V * L := by
    simp only [L, V, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hCommU : Uᴴ * V = V * Uᴴ := by
    simp only [U, V, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
  have hCancelL (X : CMatrix (Qubit × Qubit) (Qubit × Qubit)) :
      L * (V * (Lᴴ * X)) = V * X := by
    rw [← Matrix.mul_assoc L V, hCommL, Matrix.mul_assoc, ← Matrix.mul_assoc L Lᴴ, hL, Matrix.one_mul]
  have hCancelU (X : CMatrix (Qubit × Qubit) (Qubit × Qubit)) :
      Uᴴ * (V * (U * X)) = V * X := by
    rw [← Matrix.mul_assoc Uᴴ V, hCommU, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
  have hProd : A * V * Aᴴ * V * A = U * splitRotationProduct c s * L := by
    simp only [hFactor, Matrix.conjTranspose_mul, Matrix.mul_assoc, hCancelU, hCancelL,
      pairedEdgeSwapCZ_adjoint, splitRotationProduct, V]
  simp only [hProd, ← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_mul] at hz
  let Z := localLiftA (splitRotationProduct c s)
  let ω' := (P ⊗ₖ (1 : BBlock)) * ctx.ω.matrix * (P ⊗ₖ (1 : BBlock))ᴴ
  have hω' : localLiftA L * (ctx.ω.matrix ⊗ₖ pauliY) * (localLiftA L)ᴴ = ω' ⊗ₖ pauliY := by
    dsimp only [L]
    rw [localLiftA_fixedMediator]
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, ω']
  have hOut : partialTraceRight (Z * (ω' ⊗ₖ pauliY) * Zᴴ) = 0 := by
    have hRewrite : (localLiftA U * Z * localLiftA L) * (ctx.ω.matrix ⊗ₖ pauliY) *
        (localLiftA U * Z * localLiftA L)ᴴ =
        localLiftA U * (Z * (ω' ⊗ₖ pauliY) * Zᴴ) * (localLiftA U)ᴴ := by
      rw [← hω']
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    change partialTraceRight _ = 0 at hz
    rw [hRewrite] at hz
    dsimp only [U] at hz
    rw [localLiftA_fixedMediator, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      partialTraceRight_conj_left] at hz
    let R' := partialTraceRight (Z * (ω' ⊗ₖ pauliY) * Zᴴ)
    change U * R' * Uᴴ = 0 at hz
    change R' = 0
    calc
      R' = Uᴴ * (U * R' * Uᴴ) * U := by
        simp only [Matrix.mul_assoc, hU, Matrix.mul_one]
        rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
      _ = 0 := by rw [hz, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨_, _, _, hMem, _, _⟩ :=
    ctxConjLocalAB_r3_props ctx P 1 hP ⟨by simp, by simp⟩
  have hSlice' (Y : BBlock) : Y ∈ sliceSubspaceA_r3 ω' ↔ Y 0 0 - Y 1 1 = 0 := by
    rw [show Y ∈ sliceSubspaceA_r3 ω' ↔ Pᴴ * Y * P ∈ sliceSubspaceA_r3 ctx.ω.matrix from hMem Y,
      hSlice]
    have hDiag' (a : Qubit) : (Pᴴ * Y * P) a a = Y a a := by
      dsimp only [P]
      rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
      change star (m a) * Y a a * m a = Y a a
      calc
        _ = Y a a * (m a * star (m a)) := by ring
        _ = _ := by rw [hm, mul_one]
    rw [hDiag', hDiag']
  exact split_rotation_skew_obstruction ω' hSlice' c s
    (fun b d => by simpa only [Matrix.zero_apply] using congrFun (congrFun hOut (0,b)) (0,d))

private theorem isZNorm2_of_conjugated_offdiag_equal_diagonal
    (A : BBlock) (hA : Aᴴ * A = 1)
    (hDiag : (A * (Matrix.single 0 1 1 : BBlock) * Aᴴ) 0 0 =
      (A * (Matrix.single 0 1 1 : BBlock) * Aᴴ) 1 1) :
    IsZNorm2 A := by
  have hOrth := congrFun (congrFun hA (1 : Qubit)) (0 : Qubit)
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] at hOrth
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] at hDiag
  have h0 : A 0 0 * star (A 0 1) = 0 := by
    rw [Complex.star_def]
    linear_combination (hOrth + hDiag) / 2
  have h1 : A 1 0 * star (A 1 1) = 0 := by
    rw [Complex.star_def, ← hDiag]
    exact h0
  rcases mul_eq_zero.mp h0 with ha | ha
  · left
    refine ⟨ha, star_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left ?_)⟩
    intro hb
    have he := congrFun (congrFun hA (0 : Qubit)) (0 : Qubit)
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb] at he
  · have ha' := star_eq_zero.mp ha
    right
    refine ⟨ha', (mul_eq_zero.mp h1).resolve_right ?_⟩
    intro hb
    have he := congrFun (congrFun hA (1 : Qubit)) (1 : Qubit)
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha', star_eq_zero.mp hb] at he

/-- An admitted matter-only product pulse on a split edge must normalize
the missing Z direction at the splitting site. The pulse may act
differently away from the edge. -/
theorem r3_equatorial_split_locks_product_pulse
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (e : Qubit ↪ Bus B) (hSym : H (e 0) (e 1) = H (e 1) (e 0))
    (hSlice : ∀ Y : BBlock, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔ Y 0 0 - Y 1 1 = 0)
    (S : CMatrix (Whole (Bus B)) (Whole (Bus B))) (hS : S ∈ ctx.G)
    (η : Qubit → Qubit → ℂ) (hSplit : RestrictsToEdge e S (localLiftA (phasedEdgeSwap η)))
    (hη : ∀ a m, η a m ≠ 0)
    (A C : BBlock) (hA : Aᴴ * A = 1 ∧ A * Aᴴ = 1) (hC : Cᴴ * C = 1 ∧ C * Cᴴ = 1)
    (W : CMatrix (Whole (Bus B)) (Whole (Bus B))) (hW : W ∈ ctx.G)
    (hPulse : RestrictsToEdge e W ((A ⊗ₖ C) ⊗ₖ (1 : BBlock))) :
    IsZNorm2 A := by
  have hEquator := equal_diagonal_blocks_of_equatorial ctx.ω.matrix hSlice
  have hSigns := r3_phased_edge_swap_relative_signs ctx H hKern e hSym S hS η hSplit
    (fun b d => (hEquator b d).symm)
  let U : CMatrix Path Path := A ⊗ₖ C
  let ω' := U * ctx.ω.matrix * Uᴴ
  let F := localLiftA (phasedEdgeSwap η)
  let V := U ⊗ₖ (1 : BBlock)
  have hSkew := invisible_edge_readout ctx H hKern e hSym _ (ctx.hG_mul _ hS _ hW)
    _ (hSplit.mul hPulse)
  have hCov : (F * V) * (ctx.ω.matrix ⊗ₖ pauliY) * (F * V)ᴴ = F * (ω' ⊗ₖ pauliY) * Fᴴ := by
    have hMiddle : V * (ctx.ω.matrix ⊗ₖ pauliY) * Vᴴ = ω' ⊗ₖ pauliY := by
      simp only [V, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ω']
    rw [← hMiddle, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  change partialTraceRight ((F * V) * (ctx.ω.matrix ⊗ₖ pauliY) * (F * V)ᴴ) = 0 at hSkew
  rw [hCov] at hSkew
  have hEq (b d : Qubit) : ω' (0,b) (0,d) = ω' (1,b) (1,d) := by
    have he := congrFun (congrFun hSkew (0,b)) (1,d)
    have hCalc := control_after_split_readout ω' η (fun _ => 1) b d
    simp only [routedEdge_one, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one,
      hSigns, diagonalA] at hCalc
    change partialTraceRight (F * (ω' ⊗ₖ pauliY) * Fᴴ) (0,b) (1,d) = _ at hCalc
    rw [hCalc, Matrix.zero_apply] at he
    have h0 := (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
    rw [neg_mul, ← sub_eq_add_neg, ← mul_sub] at h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left
      (mul_ne_zero (hη _ _) (star_ne_zero.mpr (hη _ _))))
  obtain ⟨_, _, _, hMem, _, _⟩ := ctxConjLocalAB_r3_props ctx A C hA hC
  let E : BBlock := Matrix.single 0 1 1
  have hE : E ∈ sliceSubspaceA_r3 ctx.ω.matrix := by
    rw [hSlice]
    simp [E]
  have hBack : Aᴴ * (A * E * Aᴴ) * A = E := by
    simp only [Matrix.mul_assoc, hA.1, Matrix.mul_one]
    rw [← Matrix.mul_assoc Aᴴ A, hA.1, Matrix.one_mul]
  have he := (hMem (A * E * Aᴴ)).mpr (show Aᴴ * (A * E * Aᴴ) * A ∈
    sliceSubspaceA_r3 ctx.ω.matrix by rwa [hBack])
  obtain ⟨O, hO⟩ := he
  change sliceA_r3 ω' O = A * E * Aᴴ at hO
  apply isZNorm2_of_conjugated_offdiag_equal_diagonal A hA.1
  change (A * E * Aᴴ) 0 0 = (A * E * Aᴴ) 1 1
  rw [← hO]
  simp only [sliceA_r3, hEq]

/-- On a same-order equatorial split edge, the strict shadow locks the
splitting site's clock to the equatorial Z normalizer. -/
theorem r3_equatorial_split_locks_same_order_clock
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (e : Qubit ↪ Bus B) (hSym : H (e 0) (e 1) = H (e 1) (e 0))
    (o : Qubit) (hOrder : ∀ i, (e i).1 = o)
    (hSlice : ∀ Y : BBlock, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔ Y 0 0 - Y 1 1 = 0)
    (S : CMatrix (Whole (Bus B)) (Whole (Bus B))) (hS : S ∈ ctx.G)
    (η : Qubit → Qubit → ℂ) (hSplit : RestrictsToEdge e S (localLiftA (phasedEdgeSwap η)))
    (hη : ∀ a m, η a m ≠ 0) : IsZNorm2 (ctx.LA o) := by
  refine r3_equatorial_split_locks_product_pulse ctx H hKern e hSym hSlice S hS η hSplit hη
    _ _ (ctx.hLA_unit o) (ctx.hLB_unit o) _ ctx.hD_mem ?_
  let V : CMatrix (Whole Qubit) (Whole Qubit) := (ctx.LA o ⊗ₖ ctx.LB o) ⊗ₖ (1 : BBlock)
  change sharedTemporalOp ctx.LA ctx.LB * incidence (onWhole e) = incidence (onWhole e) * V
  ext ⟨p,k⟩ ⟨q,i⟩
  rw [mul_incidence_apply]
  change sharedTemporalOp ctx.LA ctx.LB (p,k) (q,e i) = (incidence (onWhole e) * V) (p,k) (q,i)
  by_cases hk : k ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hk
    change _ = (incidence (onWhole e) * V) (onWhole e (p,j)) (q,i)
    rw [incidence_mul_image]
    by_cases he : j = i
    · subst j
      fin_cases o <;> simp [V, sharedTemporalOp, orderProj, Matrix.kroneckerMap_apply, hOrder]
    · simp [V, sharedTemporalOp, orderProj, Matrix.kroneckerMap_apply, e.injective.ne he, he]
  · have he : k ≠ e i := fun hf => hk ⟨i, hf.symm⟩
    have hZero (z : Whole Qubit) : incidence (onWhole e) (p,k) z = 0 := by
      apply if_neg
      intro h
      exact hk ⟨z.2, (congrArg Prod.snd h).symm⟩
    simp [sharedTemporalOp, orderProj, Matrix.kroneckerMap_apply, he, Matrix.mul_apply, hZero]

private theorem control_reductions_equal
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (e : Qubit ↪ Bus B) (hSym : H (e 0) (e 1) = H (e 1) (e 0))
    (S : CMatrix (Whole (Bus B)) (Whole (Bus B))) (hS : S ∈ ctx.G)
    (η : Qubit → Qubit → ℂ) (hSplit : RestrictsToEdge e S (localLiftA (phasedEdgeSwap η)))
    (hη : ∀ a m, η a m ≠ 0)
    (hSign : η 1 0 * star (η 1 1) = -(η 0 0 * star (η 0 1)))
    (hω : diagonalA ctx.ω.matrix 1 = diagonalA ctx.ω.matrix 0)
    (C : CMatrix (Whole (Bus B)) (Whole (Bus B))) (hC : C ∈ ctx.G)
    (U : Qubit → BBlock) (hControl : RestrictsToEdge e C (routedEdge false (fun _ m => U m))) :
    U 1 * diagonalA ctx.ω.matrix 0 * (U 1)ᴴ = U 0 * diagonalA ctx.ω.matrix 0 * (U 0)ᴴ := by
  have hz := invisible_edge_readout ctx H hKern e hSym _ (ctx.hG_mul _ hC _ hS)
    _ (hControl.mul hSplit)
  ext b d
  have he := congrFun (congrFun hz (0,b)) (1,d)
  rw [control_after_split_readout _ η U b d, hω, hSign, Matrix.zero_apply] at he
  have h0 := (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
  rw [neg_mul, ← sub_eq_add_neg, ← mul_sub] at h0
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left
    (mul_ne_zero (hη _ _) (star_ne_zero.mpr (hη _ _))))).symm

private theorem phase_preserves_reduction
    (φ : ℂ) (hφ : φ * star φ = 1) (U R : BBlock) :
    (φ • U) * R * (φ • U)ᴴ = U * R * Uᴴ := by
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [mul_comm (star φ) φ, hφ, one_smul]

set_option maxHeartbeats 1500000 in
private theorem routed_even_diagonal_readout
    (ω : CMatrix Path Path) (F : Qubit → Qubit → BBlock)
    (ρ : CMatrix Qubit Qubit) (a b d : Qubit) :
    let W := routedEdge false F
    partialTraceRight (W * (ω ⊗ₖ ρ) * Wᴴ) (a,b) (a,d) =
      ∑ m : Qubit, ρ m m * (F a m * diagonalA ω a * (F a m)ᴴ) b d := by
  fin_cases a <;>
    simp [routedEdge, edgeTwist, diagonalA, partialTraceRight, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.kroneckerMap_apply] <;> ring

omit [Fintype B] [Nonempty B] in
private theorem embed_restricted_input
    (e : Qubit ↪ Bus B) (ρ : CMatrix (Bus B) (Bus B))
    (hρ : ∀ i j, i ∉ Set.range e ∨ j ∉ Set.range e → ρ i j = 0) :
    embedMatrix e (ρ.submatrix e e) = ρ := by
  ext i j
  by_cases hi : i ∈ Set.range e <;> by_cases hj : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hi
    obtain ⟨j,rfl⟩ := hj
    rw [embedMatrix_image]
    rfl
  · rw [embedMatrix_off_range _ _ _ _ (Or.inr hj), hρ _ _ (Or.inr hj)]
  · rw [embedMatrix_off_range _ _ _ _ (Or.inl hi), hρ _ _ (Or.inl hi)]
  · rw [embedMatrix_off_range _ _ _ _ (Or.inl hi), hρ _ _ (Or.inl hi)]

/-- Arbitrary alternations of phased A splits, diagonal A phases and
mediator-controlled B actions on an invariant edge are PPT. The pure
B subword forces every choice of B controls along the two tracks to have
the same diagonal reduction. Odd parity instead gives fixed A sectors. -/
theorem r3_paired_split_phase_word_ppt_on_edge
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B))
    (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (e : Qubit ↪ Bus B) (hSym : H (e 0) (e 1) = H (e 1) (e 0))
    (S : CMatrix (Whole (Bus B)) (Whole (Bus B))) (hS : S ∈ ctx.G)
    (η : Qubit → Qubit → ℂ) (hSplit : RestrictsToEdge e S (localLiftA (phasedEdgeSwap η)))
    (hη : ∀ a m, η a m ≠ 0)
    (hEquator : ∀ b d : Qubit, ctx.ω.matrix (1,b) (1,d) = ctx.ω.matrix (0,b) (0,d))
    (word : List (CMatrix (Whole (Bus B)) (Whole (Bus B))))
    (hWord : ∀ W ∈ word, W ∈ ctx.G ∧
      ∃ l : SplitEdgeAction, l.UnitPhases ∧ RestrictsToEdge e W l.toMatrix)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef)
    (hSupport : ∀ i j, i ∉ Set.range e ∨ j ∉ Set.range e → ρ i j = 0) :
    (Classification.partialTranspose (readout ctx.ω.matrix word.prod ρ)).PosSemidef := by
  let D := diagonalA ctx.ω.matrix 0
  have hEquator' : diagonalA ctx.ω.matrix 1 = D := Matrix.ext hEquator
  have hSign := r3_phased_edge_swap_relative_signs ctx H hKern e hSym S hS η hSplit hEquator
  have hB (C : CMatrix (Whole (Bus B)) (Whole (Bus B))) (hC : C ∈ ctx.G) (U : Qubit → BBlock)
      (hU : RestrictsToEdge e C (routedEdge false fun _ m => U m)) (m : Qubit) :
      U m * D * (U m)ᴴ = U 0 * D * (U 0)ᴴ := by
    fin_cases m
    · rfl
    · exact control_reductions_equal ctx H hKern e hSym S hS η hSplit hη hSign hEquator' C hC U hU
  have hInvariant (ws : List (CMatrix (Whole (Bus B)) (Whole (Bus B))))
      (hw : ∀ W ∈ ws, W ∈ ctx.G ∧
        ∃ l : SplitEdgeAction, l.UnitPhases ∧ RestrictsToEdge e W l.toMatrix) :
      ws.prod ∈ ctx.G ∧
      ∃ (p : Bool) (F : Qubit → Qubit → BBlock)
        (C : CMatrix (Whole (Bus B)) (Whole (Bus B))) (U : Qubit → BBlock),
      C ∈ ctx.G ∧ RestrictsToEdge e C (routedEdge false fun _ m => U m) ∧
      RestrictsToEdge e ws.prod (routedEdge p F) ∧
      ∀ a m, F a m * D * (F a m)ᴴ = U 0 * D * (U 0)ᴴ := by
    induction ws with
    | nil =>
      refine ⟨ctx.hG_one, false, fun _ _ => 1, 1, fun _ => 1,
        ctx.hG_one, ?_, ?_, fun _ _ => rfl⟩ <;>
        simp [RestrictsToEdge, routedEdge_one]
    | cons W ws ih =>
      obtain ⟨hW, l, hl, hlW⟩ := hw _ (List.mem_cons_self ..)
      obtain ⟨hws, p, F, C, U, hCG, hCR, hWR, hEq⟩ :=
        ih (fun V hV => hw _ (List.mem_cons_of_mem _ hV))
      refine ⟨ctx.hG_mul _ hW _ hws, ?_⟩
      cases l with
      | split φ =>
        change RestrictsToEdge e W (localLiftA (phasedEdgeSwap φ)) at hlW
        rw [split_is_routed] at hlW
        let F' (a m : Qubit) := φ (edgeTwist p a m).1 (edgeTwist p a m).2 • F a m
        refine ⟨true ^^ p, F', C, U, hCG, hCR, ?_, ?_⟩
        · simpa [List.prod_cons, routedEdge_mul, F', Matrix.smul_mul] using hlW.mul hWR
        · intro a m
          rw [phase_preserves_reduction _ (hl ..), hEq]
      | phaseA φ =>
        let F' (a m : Qubit) := φ (edgeTwist p a m).1 (edgeTwist p a m).2 • F a m
        refine ⟨false ^^ p, F', C, U, hCG, hCR, ?_, ?_⟩
        · simpa [List.prod_cons, SplitEdgeAction.toMatrix, routedEdge_mul, F', Matrix.smul_mul]
            using hlW.mul hWR
        · intro a m
          rw [phase_preserves_reduction _ (hl ..), hEq]
      | controlB V =>
        change RestrictsToEdge e W (routedEdge false fun _ m => V m) at hlW
        let U' (m : Qubit) := V m * U m
        have hG' := ctx.hG_mul _ hW _ hCG
        have hR' : RestrictsToEdge e (W * C) (routedEdge false fun _ m => U' m) := by
          simpa [routedEdge_mul, edgeTwist, U'] using hlW.mul hCR
        refine ⟨false ^^ p, fun a m => V (edgeTwist p a m).2 * F a m, W * C, U',
          hG', hR', ?_, ?_⟩
        · simpa only [List.prod_cons, routedEdge_mul] using hlW.mul hWR
        · intro a m
          let j := (edgeTwist p a m).2
          calc
            _ = V j * (F a m * D * (F a m)ᴴ) * (V j)ᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, j]
            _ = V j * (U j * D * (U j)ᴴ) * (V j)ᴴ := by rw [hEq, hB C hCG U hCR j]
            _ = U' j * D * (U' j)ᴴ := by simp only [U', Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = _ := hB _ hG' U' hR' j
  obtain ⟨hG, p, F, C, U, _, _, hR, hEq⟩ := hInvariant word hWord
  cases p with
  | false =>
    let σ := ρ.submatrix e e
    have hσ : σ.PosSemidef := hρ.submatrix e
    rw [← embed_restricted_input e ρ hSupport]
    rw [edge_restricted_readout e ctx.ω.matrix _ _ hR]
    apply ppt_of_equal_matter_diagonal_blocks _
      (partialTraceRight_posSemidef ((ctx.ω.positive.kronecker hσ).mul_mul_conjTranspose_same _))
    left
    intro b d
    rw [routed_even_diagonal_readout, routed_even_diagonal_readout, hEquator']
    simp only [show diagonalA ctx.ω.matrix 0 = D from rfl, hEq]
  | true =>
    let L : Finset (Bus B) := Finset.univ.map e
    have hL (i : Bus B) : i ∈ L ↔ i ∈ Set.range e := by
      simp [L, Set.mem_range]
    let f (i : Bus B) : Qubit := if i = e 0 then 0 else 1
    refine r3_fixed_site_columns_ppt_on_support ctx H hH hDiag hNe hKern _ hG L f ?_ ρ hρ ?_
    · intro i hi p q m hp
      obtain ⟨j,rfl⟩ := (hL i).mp hi
      have hj : f (e j) = j := by
        fin_cases j
        · simp [f]
        · simp [f, e.injective.ne (by decide : (1 : Qubit) ≠ 0)]
      rw [hj] at hp
      by_cases hm : m ∈ Set.range e
      · obtain ⟨k,rfl⟩ := hm
        rw [hR.entry]
        rcases p with ⟨a,b⟩
        rcases q with ⟨d,g⟩
        simp [routedEdge, edgeTwist, hp]
      · exact hR.outside p q m j hm
    · intro i j h
      exact hSupport i j (h.imp (fun hi him => hi ((hL i).mpr him))
        (fun hj hjm => hj ((hL j).mpr hjm)))

end SplitWords

section SplitTerminal

omit [Nonempty B] in
private theorem split_actions_restrict_product (e : Qubit ↪ Bus B)
    (word : List (CMatrix (Whole (Bus B)) (Whole (Bus B))))
    (h : ∀ W ∈ word, ∃ l : SplitEdgeAction, RestrictsToEdge e W l.toMatrix) :
    ∃ (p : Bool) (F : Qubit → Qubit → BBlock), RestrictsToEdge e word.prod (routedEdge p F) := by
  induction word with
  | nil =>
    refine ⟨false, fun _ _ => 1, ?_⟩
    change RestrictsToEdge e 1 (routedEdge false fun _ _ => 1)
    rw [routedEdge_one]
    exact restrictsToEdge_one e
  | cons W rest ih =>
    obtain ⟨l, hl⟩ := h W (List.mem_cons_self ..)
    obtain ⟨p, F, hF⟩ := ih (fun V hV => h V (List.mem_cons_of_mem _ hV))
    have hOne : ∃ (q : Bool) (U : Qubit → Qubit → BBlock), RestrictsToEdge e W (routedEdge q U) := by
      cases l with
      | split φ =>
        change RestrictsToEdge e W (localLiftA (phasedEdgeSwap φ)) at hl
        rw [split_is_routed] at hl
        exact ⟨true, _, hl⟩
      | phaseA φ => exact ⟨false, _, hl⟩
      | controlB U => exact ⟨false, _, hl⟩
    obtain ⟨q, U, hU⟩ := hOne
    refine ⟨q ^^ p, (fun a m => U (edgeTwist p a m).1 (edgeTwist p a m).2 * F a m), ?_⟩
    simpa only [List.prod_cons, routedEdge_mul] using hU.mul hF

/-- The paired-split alphabet cannot itself synthesize the strict terminal
on its own phase edge. A terminal population needs overlap from two input
labels in the same output row, which either swap parity forbids. -/
theorem r3_terminal_excludes_split_alphabet_on_edge
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (e : Qubit ↪ Bus B) (hEdge : H (e 1) (e 0) ≠ 0)
    (word : List (LocalLetter B)) (hTerm : localCircuit word = ctx.T)
    (hLetters : ∀ l ∈ word, ∃ a : SplitEdgeAction, RestrictsToEdge e l.toMatrix a.toMatrix) :
    False := by
  have hList : ∀ W ∈ word.reverse.map LocalLetter.toMatrix,
      ∃ l : SplitEdgeAction, RestrictsToEdge e W l.toMatrix := by
    intro W hW
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hW
    exact hLetters l (List.mem_reverse.mp hl)
  obtain ⟨b, F, hF⟩ := split_actions_restrict_product e _ hList
  rw [← localCircuit_eq_reverse_prod, hTerm] at hF
  obtain ⟨m, p, q, r, hq, hr⟩ := r3_terminal_edge_arrival_witness ctx H hKern _ _
    (e.injective.ne (by decide : (0 : Qubit) ≠ 1)) hEdge
  by_cases hm : m ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hm
    rw [hF.entry] at hq hr
    cases b
    · have hq' : i = 0 := by
        by_contra hi
        simp [routedEdge, edgeTwist, hi] at hq
      have hr' : i = 1 := by
        by_contra hi
        simp [routedEdge, edgeTwist, hi] at hr
      exact zero_ne_one (hq'.symm.trans hr')
    · have hq' : p.1 = 0 := by
        by_contra hi
        simp [routedEdge, edgeTwist, hi] at hq
      have hr' : p.1 = 1 := by
        by_contra hi
        simp [routedEdge, edgeTwist, hi] at hr
      exact zero_ne_one (hq'.symm.trans hr')
  · exact hq (hF.outside p q m 0 hm)

end SplitTerminal

section SplitComponentDispatch

/-- A component has an invariant edge carrying a phased split witness
and a word made of phased splits, diagonal phases and opposite-site
controls. The data refer to the original bus and the original word. -/
structure SplitComponentRoute
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B))
    (C : Finset (Bus B)) (word : List (LocalLetter B)) where
  edge : Qubit ↪ Bus B
  support : ∀ m, m ∈ C ↔ m ∈ Set.range edge
  phase : H (edge 0) (edge 1) = H (edge 1) (edge 0)
  witness : CMatrix (Whole (Bus B)) (Whole (Bus B))
  admitted : witness ∈ ctx.G
  witnessPhase : Qubit → Qubit → ℂ
  split : RestrictsToEdge edge witness (localLiftA (phasedEdgeSwap witnessPhase))
  nonzeroPhase : ∀ a m, witnessPhase a m ≠ 0
  equalBlocks : ∀ b d : Qubit, ctx.ω.matrix (1,b) (1,d) = ctx.ω.matrix (0,b) (0,d)
  letters : ∀ l ∈ word, ∃ action : SplitEdgeAction,
    action.UnitPhases ∧ RestrictsToEdge edge l.toMatrix action.toMatrix

/-- A split route proves PPT on its component for the literal local circuit
and every PSD input supported there. -/
theorem r3_split_component_route_ppt
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B))
    (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (C : Finset (Bus B)) (route : SplitComponentRoute ctx H C word)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef)
    (hSupport : ∀ i j, i ∉ C ∨ j ∉ C → ρ i j = 0) :
    (Classification.partialTranspose (readout ctx.ω.matrix (localCircuit word) ρ)).PosSemidef := by
  rw [localCircuit_eq_reverse_prod]
  have hList : ∀ W ∈ word.reverse.map LocalLetter.toMatrix, W ∈ ctx.G ∧
      ∃ l : SplitEdgeAction, l.UnitPhases ∧ RestrictsToEdge route.edge W l.toMatrix := by
    intro W hW
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hW
    exact ⟨hWord l (List.mem_reverse.mp hl), route.letters l (List.mem_reverse.mp hl)⟩
  exact r3_paired_split_phase_word_ppt_on_edge ctx H hH hDiag hNe hKern route.edge
    route.phase route.witness route.admitted route.witnessPhase route.split route.nonzeroPhase
    route.equalBlocks _ hList ρ hρ (fun i j h => hSupport i j (by simpa only [route.support] using h))

/-- Factor routes and paired-split routes may coexist on different components
and at different sites. Component pinching then gives the full-word return
for arbitrary coherent PSD input on the whole bus. -/
theorem r3_le2_full_word_ppt_of_factor_and_split_routes
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B))
    (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hRoute : ∀ c : GraphComp H hH,
      SiteBFactorRoute word (compSet H hH c) ∨
      SiteBFactorRoute (word.map LocalLetter.swap) (compSet H hH c) ∨
      Nonempty (SplitComponentRoute ctx H (compSet H hH c) word) ∨
      Nonempty (SplitComponentRoute ctx.swap H (compSet H hH c) (word.map LocalLetter.swap)))
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (readout ctx.ω.matrix (localCircuit word) ρ)).PosSemidef := by
  let W := localCircuit word
  let f (c : GraphComp H hH) := readout ctx.ω.matrix W (componentBlock (compOf H hH) c ρ)
  change (Classification.partialTranspose (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ))).PosSemidef
  rw [partialTraceRight_eq_sum_componentPinch ctx H hKern (compOf H hH)
    (fun _ _ h => H_eq_zero_across_comp H hH h) W (localCircuit_mem_G_of_3B3 ctx word hWord) ρ]
  change (Classification.partialTranspose (∑ c, f c)).PosSemidef
  have hSum : Classification.partialTranspose (∑ c, f c) =
      ∑ c, Classification.partialTranspose (f c) := by
    ext ⟨a,b⟩ ⟨d,g⟩
    simp only [Classification.partialTranspose, Matrix.sum_apply]
  rw [hSum]
  apply Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ => h₁.add h₂) Matrix.PosSemidef.zero
  intro c _
  let ρc := componentBlock (compOf H hH) c ρ
  have hcP := componentBlock_posSemidef (compOf H hH) c ρ hρ
  have hcS (i j : Bus B) (h : i ∉ compSet H hH c ∨ j ∉ compSet H hH c) : ρc i j = 0 := by
    change componentBlock (compOf H hH) c ρ i j = 0
    rw [componentBlock_apply]
    apply if_neg
    rintro ⟨hi,hj⟩
    exact h.elim (fun hn => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
      (fun hn => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
  change (Classification.partialTranspose (readout ctx.ω.matrix W ρc)).PosSemidef
  rcases hRoute c with route | route | route | route
  · exact r3_support_ppt_of_siteB_factor_route ctx word _ route ρc hcP hcS
  · apply swapped_word_ppt ctx word
    exact r3_support_ppt_of_siteB_factor_route ctx.swap _ _ route ρc hcP hcS
  · obtain ⟨route⟩ := route
    exact r3_split_component_route_ppt ctx H hH hDiag hNe hKern word hWord _ route ρc hcP hcS
  · obtain ⟨route⟩ := route
    apply swapped_word_ppt ctx word
    exact r3_split_component_route_ppt ctx.swap H hH hDiag hNe
      (fun X => (swap_kernel ctx X).trans (hKern X)) _ (mem_swapped_word ctx word hWord) _ route ρc hcP hcS

end SplitComponentDispatch


section TwoLetterCase1

private def matterControlledGate {M : Type*} (F : Path → CMatrix M M) :
    CMatrix (Whole M) (Whole M) :=
  fun (p,k) (q,i) => if p = q then F p k i else 0

private theorem matterControlledGate_readout {M : Type*} [Fintype M] (ω : CMatrix Path Path)
    (F : Path → CMatrix M M) (ρ : CMatrix M M) (p q : Path) :
    let W := matterControlledGate F
    partialTraceRight (W * (ω ⊗ₖ ρ) * Wᴴ) p q =
      ω p q * Matrix.trace (F p * ρ * (F q)ᴴ) := by
  intro W
  have hInner (m i : M) (r : Path) :
      (W * (ω ⊗ₖ ρ)) (p,m) (r,i) = ω p r * (F p * ρ) m i := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type (f := fun v : Whole M => _)]
    rw [Finset.sum_eq_single p]
    · simp only [W, matterControlledGate, if_true, Matrix.kroneckerMap_apply,
        Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    · intro s _ hs
      exact Finset.sum_eq_zero fun j _ => by simp [W, matterControlledGate, Ne.symm hs]
    · simp
  change (∑ m : M, (W * (ω ⊗ₖ ρ) * Wᴴ) (p,m) (q,m)) = _
  simp only [Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type (f := fun v : Whole M => _)]
  rw [Finset.sum_eq_single q]
  · simp only [hInner, Matrix.mul_apply, Finset.mul_sum, Matrix.conjTranspose_apply,
      W, matterControlledGate, if_true]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, mul_assoc]
  · intro s _ hs
    exact Finset.sum_eq_zero fun j _ => by simp [W, matterControlledGate, Ne.symm hs]
  · simp

private def edgeMixBlock (T : CMatrix Qubit Qubit) (lam μ : Qubit → ℂ) (p : Path) :
    CMatrix Qubit Qubit :=
  fun k i => T k i * (if i = 0 then 1 else lam p.1) * (if k = 0 then 1 else μ p.2)

/-- The two-letter edge form after diagonalizing the relative matter
controls. The mediator transition T sits between the A and B controls. -/
def edgeRelativeControls (T : CMatrix Qubit Qubit) (lam μ : Qubit → ℂ) :
    CMatrix (Whole Qubit) (Whole Qubit) :=
  matterControlledGate (edgeMixBlock T lam μ)

private theorem relative_controls_skew_readout (ω : CMatrix Path Path)
    (T : CMatrix Qubit Qubit) (hT : Tᴴ * T = 1) (lam μ : Qubit → ℂ) (p q : Path) :
    let W := edgeRelativeControls T lam μ
    let c := T 0 0 * star (T 0 1)
    partialTraceRight (W * (ω ⊗ₖ pauliY) * Wᴴ) p q =
      (-Complex.I) * ω p q * (c * star (lam q.1) - star c * lam p.1) *
        (1 - μ p.2 * star (μ q.2)) := by
  intro W c
  have ho : T 1 0 * star (T 1 1) = -c := by
    have h := congrFun (congrFun hT (1 : Qubit)) (0 : Qubit)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply_ne
      (by decide : (1 : Qubit) ≠ 0)] at h
    dsimp only [c]
    linear_combination h
  change partialTraceRight (matterControlledGate (edgeMixBlock T lam μ) *
      (ω ⊗ₖ pauliY) * (matterControlledGate (edgeMixBlock T lam μ))ᴴ) p q = _
  rw [matterControlledGate_readout]
  calc
    _ = (-Complex.I) * ω p q *
        ((c * star (lam q.1) - star c * lam p.1) +
        (T 1 0 * star (T 1 1) * star (lam q.1) -
          star (T 1 0 * star (T 1 1)) * lam p.1) * (μ p.2 * star (μ q.2))) := by
      simp [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        edgeMixBlock, pauliY, c, star_mul']
      ring
    _ = _ := by
      rw [ho, star_neg]
      ring

private theorem unit_phase_distinct_factor (μ : Qubit → ℂ)
    (hU : ∀ b, μ b * star (μ b) = 1) (hμ : μ 0 ≠ μ 1)
    (b d : Qubit) (hbd : b ≠ d) : 1 - μ b * star (μ d) ≠ 0 := by
  intro h
  have he := sub_eq_zero.mp h
  have hon : μ b = μ d := by
    calc
      μ b = (μ b * star (μ d)) * μ d := by
        rw [mul_assoc, mul_comm (star (μ d)) (μ d), hU d, mul_one]
      _ = μ d := by rw [← he, one_mul]
  fin_cases b <;> fin_cases d
  · exact hbd rfl
  · exact hμ hon
  · exact hμ hon.symm
  · exact hbd rfl

/-- Exact Case 1 entry identity on a two-label sector. The coefficient is
the transported mediator overlap times the relative B contrast. -/
theorem r3_case1_edge_shadow_identity
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (e : Qubit ↪ Bus B) (hSym : H (e 0) (e 1) = H (e 1) (e 0))
    (W : CMatrix (Whole (Bus B)) (Whole (Bus B))) (hW : W ∈ ctx.G)
    (T : CMatrix Qubit Qubit) (hT : Tᴴ * T = 1)
    (lam μ : Qubit → ℂ) (hlam : ∀ a, lam a * star (lam a) = 1)
    (hμ : ∀ b, μ b * star (μ b) = 1) (hContrast : μ 0 ≠ μ 1)
    (hForm : RestrictsToEdge e W (edgeRelativeControls T lam μ))
    (a d b f : Qubit) (hbf : b ≠ f) :
    let c := T 0 0 * star (T 0 1)
    (c - star c * lam a * lam d) * ctx.ω.matrix (a,b) (d,f) = 0 := by
  intro c
  have hz := invisible_edge_readout ctx H hKern e hSym _ hW _ hForm
  have he := congrFun (congrFun hz (a,b)) (d,f)
  rw [relative_controls_skew_readout _ T hT lam μ (a,b) (d,f), Matrix.zero_apply] at he
  have h0 := (mul_eq_zero.mp he).resolve_right (unit_phase_distinct_factor μ hμ hContrast b f hbf)
  change (-Complex.I) * ctx.ω.matrix (a,b) (d,f) *
    (c * star (lam d) - star c * lam a) = 0 at h0
  rw [mul_assoc] at h0
  have h1 := (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
  have h2 := congrArg (fun z => z * lam d) h1
  have h3 : star (lam d) * lam d = 1 := by rw [mul_comm, hlam]
  linear_combination h2 - (c * ctx.ω.matrix (a,b) (d,f)) * h3

/-- A nonzero transported contrast gives either zero anti-diagonal or
vanishing single-site B coherences in the relative-control matter frame. -/
theorem r3_case1_edge_zero_anti_or_B_single
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (e : Qubit ↪ Bus B) (hSym : H (e 0) (e 1) = H (e 1) (e 0))
    (W : CMatrix (Whole (Bus B)) (Whole (Bus B))) (hW : W ∈ ctx.G)
    (T : CMatrix Qubit Qubit) (hT : Tᴴ * T = 1) (hMix : T 0 0 * star (T 0 1) ≠ 0)
    (lam μ : Qubit → ℂ) (hlam : ∀ a, lam a * star (lam a) = 1) (hlamne : lam 0 ≠ lam 1)
    (hμ : ∀ b, μ b * star (μ b) = 1) (hContrast : μ 0 ≠ μ 1)
    (hForm : RestrictsToEdge e W (edgeRelativeControls T lam μ)) :
    (∀ a d b f : Qubit, a ≠ d → b ≠ f → ctx.ω.matrix (a,b) (d,f) = 0) ∨
      (∀ a b f : Qubit, b ≠ f → ctx.ω.matrix (a,b) (a,f) = 0) := by
  let c := T 0 0 * star (T 0 1)
  have hCoeff := r3_case1_edge_shadow_identity ctx H hKern e hSym W hW T hT lam μ hlam hμ hContrast hForm
  by_cases hm : c = star c * lam 0 * lam 1
  · right
    have hc : star c ≠ 0 := star_ne_zero.mpr hMix
    have hNe (a : Qubit) : lam a ≠ 0 := by
      intro h
      have he := hlam a
      rw [h, zero_mul] at he
      exact zero_ne_one he
    intro a b f hbf
    have hz := hCoeff a a b f hbf
    apply (mul_eq_zero.mp hz).resolve_left
    intro he
    fin_cases a
    · apply hlamne
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (star c * lam 0) * (lam 0 - lam 1) = 0 by
        change c - star c * lam 0 * lam 0 = 0 at he
        linear_combination -he + hm)).resolve_left (mul_ne_zero hc (hNe 0))
    · apply hlamne
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (star c * lam 1) * (lam 0 - lam 1) = 0 by
        change c - star c * lam 1 * lam 1 = 0 at he
        linear_combination he - hm)).resolve_left (mul_ne_zero hc (hNe 1))
  · left
    intro a d b f had hbf
    have hz := hCoeff a d b f hbf
    have hn : c - star c * lam 0 * lam 1 ≠ 0 := sub_ne_zero.mpr hm
    fin_cases a <;> fin_cases d
    · exact (had rfl).elim
    · exact (mul_eq_zero.mp hz).resolve_left hn
    · exact (mul_eq_zero.mp hz).resolve_left (by
        change c - star c * lam 1 * lam 0 ≠ 0
        convert hn using 1
        ring)
    · exact (had rfl).elim

end TwoLetterCase1


section MatterNormalizer

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem letter_permutes_matter_labels (l : LocalLetter B)
    (hl : match l with
      | .siteA g => PreservesZOnA g
      | .siteB g => PreservesZOnA g) :
    ∃ (πA πB : Qubit ≃ Qubit), ∀ (p q : Path) (i j : Bus B),
      p ≠ (πA q.1, πB q.2) → l.toMatrix (p,i) (q,j) = 0 := by
  cases l with
  | siteA g =>
    obtain ⟨π,hπ⟩ := hl
    refine ⟨π, Equiv.refl _, ?_⟩
    rintro ⟨a,b⟩ ⟨d,f⟩ i j h
    change localLiftA g ((a,b),i) ((d,f),j) = 0
    by_cases hbf : b = f
    · subst f
      simp [hπ a d i j (fun e => h (by simpa using congrArg (fun z => (z,b)) e))]
    · simp [hbf]
  | siteB g =>
    obtain ⟨π,hπ⟩ := hl
    refine ⟨Equiv.refl _, π, ?_⟩
    rintro ⟨a,b⟩ ⟨d,f⟩ i j h
    change localLiftB g ((a,b),i) ((d,f),j) = 0
    by_cases had : a = d
    · subst d
      simp [hπ b f i j (fun e => h (by simpa using congrArg (fun z => (a,z)) e))]
    · simp [had]

omit [Nonempty B] in
private theorem word_permutes_matter_labels (word : List (LocalLetter B))
    (hWord : ∀ l ∈ word, match l with
      | .siteA g => PreservesZOnA g
      | .siteB g => PreservesZOnA g) :
    ∃ (πA πB : Qubit ≃ Qubit), ∀ (p q : Path) (i j : Bus B),
      p ≠ (πA q.1, πB q.2) → localCircuit word (p,i) (q,j) = 0 := by
  induction word with
  | nil =>
    refine ⟨Equiv.refl _, Equiv.refl _, fun p q i j h => ?_⟩
    exact Matrix.one_apply_ne (fun he => h (congrArg Prod.fst he))
  | cons l ws ih =>
    obtain ⟨α, β, hL⟩ := letter_permutes_matter_labels l (hWord l (List.mem_cons_self ..))
    obtain ⟨γ, δ, hT⟩ := ih (fun a ha => hWord a (List.mem_cons_of_mem _ ha))
    refine ⟨α.trans γ, β.trans δ, ?_⟩
    intro p q i j hpq
    rw [localCircuit, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun ⟨r,k⟩ _ => ?_
    by_cases hr : r = (α q.1, β q.2)
    · rw [hr, hT _ _ _ _ hpq, zero_mul]
    · rw [hL _ _ _ _ hr, mul_zero]

private abbrev undoMatterPermutation (π : Path ≃ Path)
    (W : CMatrix (Whole (Bus B)) (Whole (Bus B))) : CMatrix (Whole (Bus B)) (Whole (Bus B)) :=
  W.submatrix (π.prodCongr (Equiv.refl (Bus B))) id

omit [DecidableEq B] [Nonempty B] in
private theorem undoMatterPermutation_ppt {πA πB : Qubit ≃ Qubit}
    (ω : CMatrix Path Path) (W : CMatrix (Whole (Bus B)) (Whole (Bus B)))
    (ρ : CMatrix (Bus B) (Bus B))
    (hp : (Classification.partialTranspose
      (readout ω (undoMatterPermutation (πA.prodCongr πB) W) ρ)).PosSemidef) :
    (Classification.partialTranspose (readout ω W ρ)).PosSemidef := by
  let π := πA.prodCongr πB
  let τ := π.prodCongr (Equiv.refl (Bus B))
  let idW := Equiv.refl (Whole (Bus B))
  let V := undoMatterPermutation π W
  let P := ω ⊗ₖ ρ
  have hProd : V * P * Vᴴ = (W * P * Wᴴ).submatrix τ τ := by
    change W.submatrix τ idW * P.submatrix idW idW * Wᴴ.submatrix idW τ = _
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  let Q := Classification.partialTranspose (readout ω W ρ)
  have he : Classification.partialTranspose (partialTraceRight (V * P * Vᴴ)) =
      Q.submatrix π π := by
    rw [hProd]
    rfl
  change (Classification.partialTranspose (partialTraceRight (V * P * Vᴴ))).PosSemidef at hp
  rw [he] at hp
  have hBack : (Q.submatrix π π).submatrix π.symm π.symm = Q := by
    ext p q
    change Q (π (π.symm p)) (π (π.symm q)) = Q p q
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change Q.PosSemidef
  rw [← hBack]
  exact hp.submatrix π.symm

/-- The X-state return allows a diagonal or antidiagonal action at either
site. The accumulated matter permutations are local output relabelings. -/
theorem r3_matter_normalizer_xstate_word_ppt
    (ctx : QuantumContext B)
    (hX : ∀ p q : Path, p ≠ q → ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2) → ctx.ω.matrix p q = 0)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hWord : ∀ l ∈ word, match l with
      | .siteA g => PreservesZOnA g
      | .siteB g => PreservesZOnA g)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (readout ctx.ω.matrix (localCircuit word) ρ)).PosSemidef := by
  obtain ⟨πA, πB, hw⟩ := word_permutes_matter_labels word hWord
  let π := πA.prodCongr πB
  let τ := π.prodCongr (Equiv.refl (Bus B))
  let W := localCircuit word
  let idW := Equiv.refl (Whole (Bus B))
  let V := W.submatrix τ idW
  have hVadj : Vᴴ = Wᴴ.submatrix idW τ := rfl
  have hW := (ctx.hG_unit W (localCircuit_mem_G_of_3B3 ctx word hMem)).1
  have hV : Vᴴ * V = 1 := by
    rw [hVadj]
    change Wᴴ.submatrix idW τ * W.submatrix τ idW = _
    rw [Matrix.submatrix_mul_equiv, hW]
    rfl
  have hvD : PreservesMatterLabels V := by
    intro p q i j hpq
    exact hw (π p) q i j (fun he => hpq (π.injective he))
  exact undoMatterPermutation_ppt ctx.ω.matrix W ρ
    (matter_diagonal_gate_ppt ctx hX V hV hvD ρ hρ)

/-- The same X-state return in a common local matter frame. Each letter may
flip its matter basis independently of the mediator. -/
theorem r3_matter_normalizer_xstate_word_ppt_of_local_frame
    (ctx : QuantumContext B) (UA UB : CMatrix Qubit Qubit)
    (hA : UAᴴ * UA = 1 ∧ UA * UAᴴ = 1) (hB : UBᴴ * UB = 1 ∧ UB * UBᴴ = 1)
    (hX : ∀ p q : Path, p ≠ q → ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2) →
      (densityConjLocalAB ctx.ω UA UB hA hB).matrix p q = 0)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hWord : ∀ l ∈ word.map (localLetterConjAB UA UB), match l with
      | .siteA g => PreservesZOnA g
      | .siteB g => PreservesZOnA g)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (readout ctx.ω.matrix (localCircuit word) ρ)).PosSemidef := by
  obtain ⟨_, _, _, _, _, hProps⟩ := ctxConjLocalAB_r3_props ctx UA UB hA hB
  obtain ⟨hMem', hRead⟩ := hProps word hMem
  have hp := r3_matter_normalizer_xstate_word_ppt (ctxConjLocalAB_r3 ctx UA UB hA hB)
    hX _ hMem' hWord ρ hρ
  rw [readout, hRead ρ] at hp
  let U := UA ⊗ₖ UB
  have hU : Uᴴ * U = 1 := by
    simp [U, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA.1, hB.1]
  have he : UAᴴ ⊗ₖ UBᴴ = Uᴴ := by simp [U, Matrix.conjTranspose_kronecker]
  have h := partialTranspose_conj_local_posSemidef UAᴴ UBᴴ _ hp
  rw [he, Matrix.conjTranspose_conjTranspose] at h
  let R := readout ctx.ω.matrix (localCircuit word) ρ
  have hUndo : Uᴴ * (U * R * Uᴴ) * U = R := by
    calc _ = (Uᴴ * U) * R * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
         _ = _ := by simp [hU]
  change (Classification.partialTranspose (Uᴴ * (U * R * Uᴴ) * U)).PosSemidef at h
  rwa [hUndo] at h

end MatterNormalizer


section ZeroAntiDiagonal

private theorem real_zero_anti_diagonal_gate_ppt
    (ctx : QuantumContext B)
    (hAnti : ∀ a d b f : Qubit, a ≠ d → b ≠ f → ctx.ω.matrix (a,b) (d,f) = 0)
    (W : CMatrix (Whole (Bus B)) (Whole (Bus B))) (hDiag : PreservesMatterLabels W)
    (hReal : ∀ p q, star (W p q) = W p q)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef)
    (hRealρ : ∀ i j, star (ρ i j) = ρ i j) :
    (Classification.partialTranspose (readout ctx.ω.matrix W ρ)).PosSemidef := by
  let F (p : Path) : CMatrix (Bus B) (Bus B) := fun i j => W (p,i) (p,j)
  have hForm : W = matterControlledGate F := by
    ext ⟨p,i⟩ ⟨q,j⟩
    by_cases h : p = q
    · subst q
      simp [matterControlledGate, F]
    · simp [matterControlledGate, h, hDiag p q i j h]
  let C (p q : Path) := Matrix.trace (F p * ρ * (F q)ᴴ)
  have hF (p : Path) (i j : Bus B) : star (F p i j) = F p i j := hReal _ _
  have hCr (p q : Path) : star (C p q) = C p q := by
    simp only [C, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, star_sum, star_mul', hF, hRealρ]
  have hC (p q : Path) : C q p = C p q := by
    calc
      C q p = Matrix.trace (F p * ρ * (F q)ᴴ)ᴴ := by
        simp only [C, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          hρ.isHermitian.eq, Matrix.mul_assoc]
      _ = star (C p q) := Matrix.trace_conjTranspose _
      _ = _ := hCr p q
  have hω := separableMatrix_partialTranspose_posSemidef ctx.ω.matrix ctx.hSep
  let σ := Classification.partialTranspose ctx.ω.matrix
  have hReturn : Classification.partialTranspose (readout ctx.ω.matrix W ρ) = readout σ W ρ := by
    ext ⟨a,b⟩ ⟨d,f⟩
    change readout ctx.ω.matrix W ρ (a,f) (d,b) = readout σ W ρ (a,b) (d,f)
    rw [readout, readout, hForm, matterControlledGate_readout, matterControlledGate_readout]
    change ctx.ω.matrix (a,f) (d,b) * C (a,f) (d,b) =
      ctx.ω.matrix (a,f) (d,b) * C (a,b) (d,f)
    by_cases hbf : b = f
    · subst f
      rfl
    · by_cases had : a = d
      · subst d
        rw [hC (a,b) (a,f)]
      · rw [hAnti a d f b had (Ne.symm hbf), zero_mul, zero_mul]
  rw [hReturn]
  exact partialTraceRight_posSemidef ((hω.kronecker hρ).mul_mul_conjTranspose_same W)

omit [Nonempty B] in
private theorem real_word_entries (word : List (LocalLetter B))
    (hReal : ∀ l ∈ word, ∀ p q, star (l.toMatrix p q) = l.toMatrix p q) :
    ∀ p q, star (localCircuit word p q) = localCircuit word p q := by
  induction word with
  | nil => intro p q; simp [localCircuit, Matrix.one_apply]
  | cons l ws ih =>
    intro p q
    have hT := ih (fun a ha => hReal a (List.mem_cons_of_mem _ ha))
    have hL := hReal l (List.mem_cons_self ..)
    simp only [localCircuit, Matrix.mul_apply, star_sum, star_mul', hT, hL]

/-- On a real-gauged matching, the zero-anti-diagonal return covers all
admitted real normalizers of a common matter basis. Shadow reduction extends
the real edge tests to every PSD mediator input. -/
theorem r3_le2_zero_anti_real_normalizer_word_ppt
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hLe2 : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (hGauge : ∀ i j, star (H i j) = H i j)
    (hAnti : ∀ a d b f : Qubit, a ≠ d → b ≠ f → ctx.ω.matrix (a,b) (d,f) = 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hNorm : ∀ l ∈ word, match l with
      | .siteA g => PreservesZOnA g
      | .siteB g => PreservesZOnA g)
    (hReal : ∀ l ∈ word, ∀ p q, star (l.toMatrix p q) = l.toMatrix p q)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (readout ctx.ω.matrix (localCircuit word) ρ)).PosSemidef := by
  obtain ⟨πA, πB, hw⟩ := word_permutes_matter_labels word hNorm
  let W := localCircuit word
  let V := undoMatterPermutation (πA.prodCongr πB) W
  have hV : PreservesMatterLabels V := by
    intro p q i j hpq
    exact hw ((πA.prodCongr πB) p) q i j (fun he => hpq ((πA.prodCongr πB).injective he))
  have hP (X : CMatrix (Bus B) (Bus B)) (hX : X.PosSemidef)
      (hRX : ∀ i j, star (X i j) = X i j) :
      (Classification.partialTranspose (readout ctx.ω.matrix W X)).PosSemidef :=
    undoMatterPermutation_ppt ctx.ω.matrix W X
      (real_zero_anti_diagonal_gate_ppt ctx hAnti V hV
        (fun p q => real_word_entries word hReal _ _) X hX hRX)
  apply r3_le2_full_word_ppt_of_real_edge_probes ctx H hH hDiag hNe hKern hLe2 word hWord _ _ ρ hρ
  · intro i _
    exact hP _ (posSemidef_single_one i) (fun a b => by
      simp [Matrix.single_apply, apply_ite star])
  · intro i j _ _ a b
    dsimp only
    let u (k : Bus B) := if k = i then (a : ℂ) else if k = j then H j i * (b : ℂ) else 0
    have hu (k : Bus B) : star (u k) = u k := by
      dsimp only [u]
      split_ifs <;> simp [star_mul', hGauge]
    apply hP _ (Matrix.posSemidef_vecMulVec_self_star u)
    intro k l
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, star_mul', hu]

end ZeroAntiDiagonal

section TwoSidedCase1

/-- A transported contrast on an invariant edge in the chosen matter frame.
Both local relative controls must be non-scalar and the two incoming rays
must have nonzero overlap at a common outgoing mediator label. -/
structure EdgeCase1Contrast
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) where
  edge : Qubit ↪ Bus B
  phase : H (edge 0) (edge 1) = H (edge 1) (edge 0)
  matrix : CMatrix (Whole (Bus B)) (Whole (Bus B))
  admitted : matrix ∈ ctx.G
  transition : CMatrix Qubit Qubit
  unitary : transitionᴴ * transition = 1
  overlap : transition 0 0 * star (transition 0 1) ≠ 0
  lam : Qubit → ℂ
  mu : Qubit → ℂ
  lamUnit : ∀ a, lam a * star (lam a) = 1
  muUnit : ∀ b, mu b * star (mu b) = 1
  lamContrast : lam 0 ≠ lam 1
  muContrast : mu 0 ≠ mu 1
  form : RestrictsToEdge edge matrix (edgeRelativeControls transition lam mu)

/-- In a single matter frame, a transported contrast in each site order
forces the source to have either zero anti-diagonal or X-state support.
The two contrast witnesses can use different mediator edges. -/
theorem r3_case1_zero_anti_or_xstate
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (forward : EdgeCase1Contrast ctx H) (reverse : EdgeCase1Contrast ctx.swap H) :
    (∀ a d b f : Qubit, a ≠ d → b ≠ f → ctx.ω.matrix (a,b) (d,f) = 0) ∨
      (∀ p q : Path, p ≠ q → ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2) → ctx.ω.matrix p q = 0) := by
  have hRead (ctx' : QuantumContext B)
      (hK : ∀ X, InQuantumShadowKernel ctx'.ω.matrix ctx'.T X ↔
        (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
      (w : EdgeCase1Contrast ctx' H) :=
    r3_case1_edge_zero_anti_or_B_single ctx' H hK w.edge w.phase w.matrix w.admitted
      w.transition w.unitary w.overlap w.lam w.mu w.lamUnit w.lamContrast w.muUnit w.muContrast w.form
  rcases hRead ctx hKern forward with hAnti | hB
  · exact Or.inl hAnti
  rcases hRead ctx.swap (fun X => (swap_kernel ctx X).trans (hKern X)) reverse with hAnti | hA
  · exact Or.inl fun a d b f ha hb => hAnti b f a d hb ha
  · right
    rintro ⟨a,b⟩ ⟨d,f⟩ hne hn
    by_cases ha : a = d
    · subst d
      exact hB a b f (fun hb => hne (Prod.ext rfl hb))
    · have hb : b = f := by_contra fun hb => hn ⟨ha, hb⟩
      subst f
      exact hA b a d ha

/-- The two transported contrasts close the matching return in a common
matter normalizer frame if the zero-anti-diagonal branch has real
phase-aligned letters. In the X-state branch the phases may be complex. -/
theorem r3_le2_case1_full_word_ppt_of_two_contrasts
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B))
    (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hLe2 : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (forward : EdgeCase1Contrast ctx H) (reverse : EdgeCase1Contrast ctx.swap H)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hNorm : ∀ l ∈ word, match l with
      | .siteA g => PreservesZOnA g
      | .siteB g => PreservesZOnA g)
    (hReal : (∀ a d b f : Qubit, a ≠ d → b ≠ f → ctx.ω.matrix (a,b) (d,f) = 0) →
      (∀ i j, star (H i j) = H i j) ∧
      (∀ l ∈ word, ∀ p q, star (l.toMatrix p q) = l.toMatrix p q))
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (readout ctx.ω.matrix (localCircuit word) ρ)).PosSemidef := by
  rcases r3_case1_zero_anti_or_xstate ctx H hKern forward reverse with hA | hX
  · obtain ⟨hRH, hRW⟩ := hReal hA
    exact r3_le2_zero_anti_real_normalizer_word_ppt ctx H hH hDiag hNe hKern hLe2 hRH
      hA word hWord hNorm hRW ρ hρ
  · exact r3_matter_normalizer_xstate_word_ppt ctx hX word hWord hNorm ρ hρ

end TwoSidedCase1


section TiltedPairFactorization

omit [Nonempty B] in
private theorem mul_qubit_right_apply (g : SiteGate B) (U : CMatrix Qubit Qubit)
    (a b : Qubit) (i j : Bus B) :
    (g * (U ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (a,i) (b,j) =
      ∑ d : Qubit, g (a,i) (d,j) * U d b := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type (f := fun v : Qubit × Bus B => _)]
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite]

/-- An active tilted one-site gate has two controlled projector branches on
every phase edge. The outgoing mediator map is an isometry into the whole
bus, so this extraction retains the destination information. -/
theorem r3_tilted_site_gate_pair_factorization
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (lam : ℝ) (hlo : -1 < lam) (hhi : lam < 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + (lam : ℂ) * Y 1 1 = 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (hAct : ∃ (O : CMatrix Qubit Qubit) (a b : Qubit) (i j : Bus B), i ≠ j ∧
      (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a,i) (b,j) ≠ 0)
    (c : GraphComp H hH) (i j : Bus B) (hi : compOf H hH i = c) (hj : compOf H hH j = c)
    (he : H i j ≠ 0) :
    let J := {k : Bus B // compOf H hH k = c}
    ∃ (f : J → ℝ) (δ : ℝ) (V : Matrix (Bus B) J ℂ) (Ap Am : CMatrix Qubit Qubit),
      0 < δ ∧ Vᴴ * V = 1 ∧ Apᴴ * Ap = 1 ∧ Amᴴ * Am = 1 ∧
      (∀ z : ℂ, Apᴴ * Am ≠ z • 1) ∧
      let G := ((δ : ℂ)⁻¹) • (restrictH H hH c + Matrix.diagonal (fun k => (f k : ℂ)))
      G.IsHermitian ∧ G * G = 1 ∧
      let Pp := (1 / 2 : ℂ) • (1 + G)
      let Pm := (1 / 2 : ℂ) • (1 - G)
      ∀ (a b : Qubit) (m : Bus B) (j : J),
        g (a,m) (b,j.1) = ∑ k : J, V m k * (Ap a b * Pp k j + Am a b * Pm k j) := by
  let M := Bus B
  let J := {k : M // compOf H hH k = c}
  have hPC := r3_tilted_isPureChoiA ctx H hH hDiag hNe hKern lam hlo.le hhi hlo.ne' hSlice g hg
  have hgl := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hgr := mul_eq_one_comm.mp hgl
  obtain ⟨U, hUL, hUR, hComp⟩ := r3_isPureChoiA_to_compPureChoi H hH hDiag hNe g hgl hgr hPC hAct
  let gR := g * (U ⊗ₖ (1 : CMatrix M M))
  have hgRL : gRᴴ * gR = 1 := by
    simp only [gR, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc gᴴ g, hgl, Matrix.one_mul, ← Matrix.mul_kronecker_mul,
      hUL, Matrix.one_mul, Matrix.one_kronecker_one]
  have hgRR := mul_eq_one_comm.mp hgRL
  let F := r3BlockFamily_of_isPureChoiA H hH hDiag hNe gR hgRL hgRR
    (isPureChoiA_right_mul_qubit H g hPC U)
  change IsR3CompPureChoiFamily F.1 at hComp
  obtain ⟨f, δ, hδ, hGsq, A, D, hAL, hAR, hDL, hDR, hDiff, hRep⟩ :=
    r3_compPureChoi_two_projector_data F.1 gR hgRL hgRR F.2.1 F.2.2.1 F.2.2.2
      hComp c i j hi hj he
  let G : CMatrix J J := ((δ : ℂ)⁻¹) • (restrictH H hH c + Matrix.diagonal (fun k => (f k : ℂ)))
  have hGh : G.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [G, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      (restrictH_isHermitian H hH c).eq, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    congr 2
    ext p q
    by_cases h : p = q
    · subst q
      simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, h, Ne.symm h]
  obtain ⟨V, hV, hEntry⟩ :=
    two_projector_isometry_factorization c gR hgRL G hGh hGsq A D hAL hAR hDL hDR hRep
  let Ap := A * Uᴴ
  let Am := D * Uᴴ
  have hProd (F : CMatrix Qubit Qubit) (hF : Fᴴ * F = 1) : (F * Uᴴ)ᴴ * (F * Uᴴ) = 1 := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Fᴴ F, hF, Matrix.one_mul, hUR]
  refine ⟨f, δ, V, Ap, Am, hδ, hV, hProd A hAL, hProd D hDL, ?_, hGh, hGsq, ?_⟩
  · intro z hz
    apply hDiff z
    have hCancel : Uᴴ * (Apᴴ * Am) * U = Aᴴ * D := by
      calc
        _ = (Uᴴ * U) * (Aᴴ * D) * (Uᴴ * U) := by
          simp only [Ap, Am, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = _ := by rw [hUL, Matrix.one_mul, Matrix.mul_one]
    rw [← hCancel, hz, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUL]
  · change ∀ (a b : Qubit) (m : Bus B) (j : J), _
    intro a b m j
    let Pp : CMatrix J J := (1 / 2 : ℂ) • (1 + G)
    let Pm : CMatrix J J := (1 / 2 : ℂ) • (1 - G)
    change g (a,m) (b,j.1) = ∑ k : J, V m k * (Ap a b * Pp k j + Am a b * Pm k j)
    have hPull : gR * (Uᴴ ⊗ₖ (1 : CMatrix M M)) = g := by
      simp only [gR, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hUR,
        Matrix.one_kronecker_one, Matrix.mul_one]
    calc
      _ = ∑ d : Qubit, gR (a,m) (d,j.1) * Uᴴ d b := by
        rw [← hPull, mul_qubit_right_apply]
      _ = _ := by
        simp_rw [hEntry]
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Ap, Am, Matrix.mul_apply, mul_add, add_mul, Finset.sum_mul,
          Finset.mul_sum, Finset.sum_add_distrib]
        apply congrArg₂ (· + ·) <;> exact Finset.sum_congr rfl fun d _ => by ring

end TiltedPairFactorization

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close
