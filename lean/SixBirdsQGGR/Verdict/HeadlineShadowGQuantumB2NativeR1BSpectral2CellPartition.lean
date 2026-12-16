import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1BFinitePartition

/-!
# Lean-Proved Preparation-Only 2-Cell Spectral Partition for `V2.V.ROWS.Q.1B` (`R1_1B_SPECTRAL_2CELL_V2`)

Imports ONLY frozen verified module `HeadlineShadowGQuantumB2NativeR1BFinitePartition.lean` with ZERO
edits to any frozen upstream module and ZERO extra axioms.

Matches the exact model-level consumer signature of `SixBirdsQGGR.Verdict.r1_1b_3cell_partition`:
- retains V1's unconditional absorption of `IsAliceEigenControlledT σ ctx.T`,
  `IsBobEigenControlledT τ ctx.T`, `IsUnitaryDressedT1B ctx`, and Quadrant 4
  (`AllDiagShiftedPPT1B ctx ∧ AllDecoupledZeroPhase1B ctx H`),
- unconditionally absorbs 100% of one-site circuits (`allSiteA ∨ allSiteB`) via `not_gie_of_ppt`,
- replaces V1's 3-cell circuit-dependent `(AllDiagShiftedPPT1B, AllDecoupledZeroPhase1B)` partition
  with a genuinely new, strictly 2-cell, preparation-only, scale-invariant, `A ↔ B`-symmetric
  spectral partition on the one-pure product preparation `ω = σ ⊗ₖ τ` (`hOri`):
  - `R1_1B_C1_MIXED_NONSCALAR_V2`: `R1_1BCell_MixedNonScalar_V2 σ τ` (the strictly mixed qubit
    factor is NOT scalar, hence has strictly distinct positive eigenvalues `λ₁ > λ₂ > 0` and a
    unique Bloch axis),
  - `R1_1B_C2_MIXED_SCALAR_V2`: `R1_1BCell_MixedScalar_V2 σ τ` (the strictly mixed qubit factor
    IS proportional to `I₂`, giving full `SU(2)` local unitary invariance on the mixed site).
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR1PosReadoutCert
open HeadlineShadowGQuantumB2NativeR1BFinitePartition

section R1_1BSpectral2CellPartition

private abbrev BusLabel (B : Type) := Qubit × B
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit
private abbrev BusMat (B : Type) := CMatrix (BusLabel B) (BusLabel B)
private abbrev SiteGate (B : Type) := CMatrix (Qubit × BusLabel B) (Qubit × BusLabel B)

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Scale-invariant predicate asserting that a `2 × 2` matrix is a complex scalar multiple of `I₂`. -/
def IsScalarQMat1B (M : QMat) : Prop :=
  ∃ c : ℂ, M = c • (1 : QMat)

/-- Preparation-only, scale-invariant, `A ↔ B`-symmetric predicate asserting that the strictly mixed
factor of a one-pure product state `σ ⊗ₖ τ` is scalar (`∝ I₂`). -/
def R1_1B_MixedFactorIsScalar (σ τ : QMat) : Prop :=
  (σ.det = 0 ∧ IsScalarQMat1B τ) ∨ (τ.det = 0 ∧ IsScalarQMat1B σ)

/-- Cell `R1_1B_C1_MIXED_NONSCALAR_V2`: the strictly mixed qubit factor is not proportional to `I₂`
(equivalently, it has two strictly distinct positive eigenvalues and a unique Bloch axis). -/
def R1_1BCell_MixedNonScalar_V2 (σ τ : QMat) : Prop :=
  ¬ R1_1B_MixedFactorIsScalar σ τ

/-- Cell `R1_1B_C2_MIXED_SCALAR_V2`: the strictly mixed qubit factor is proportional to `I₂`
(equivalently, full `SU(2)` local unitary invariance holds on the mixed site). -/
def R1_1BCell_MixedScalar_V2 (σ τ : QMat) : Prop :=
  R1_1B_MixedFactorIsScalar σ τ

/-- **Exact `A ↔ B` Swap Symmetry of `R1_1B_MixedFactorIsScalar`:** -/
theorem r1_1b_mixedFactorIsScalar_swap (σ τ : QMat) :
    R1_1B_MixedFactorIsScalar σ τ ↔ R1_1B_MixedFactorIsScalar τ σ := by
  simp [R1_1B_MixedFactorIsScalar, or_comm]

/-- **Exact Scale Invariance of `R1_1B_MixedFactorIsScalar` under Nonzero Rescalings:** -/
theorem r1_1b_mixedFactorIsScalar_scale_inv (σ τ : QMat) {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) :
    R1_1B_MixedFactorIsScalar (c • σ) (d • τ) ↔ R1_1B_MixedFactorIsScalar σ τ := by
  have hDet : ∀ (a : ℂ) (M : QMat), a ≠ 0 → ((a • M).det = 0 ↔ M.det = 0) := by
    intro a M ha
    rw [Matrix.det_smul, Fintype.card_fin]
    simp [mul_eq_zero, ha]
  have hSc : ∀ (a : ℂ) (M : QMat), a ≠ 0 → (IsScalarQMat1B (a • M) ↔ IsScalarQMat1B M) := by
    intro a M ha
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨a⁻¹ * k, ?_⟩
      calc M = a⁻¹ • (a • M) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
        _ = a⁻¹ • (k • (1 : QMat)) := by rw [hk]
        _ = (a⁻¹ * k) • (1 : QMat) := by rw [smul_smul]
    · rintro ⟨k, hk⟩
      exact ⟨a * k, by rw [hk, smul_smul]⟩
  simp only [R1_1B_MixedFactorIsScalar, hDet c σ hc, hDet d τ hd, hSc c σ hc, hSc d τ hd]

/-- **Pairwise Disjointness of the 2 Preparation-Only `1B` Cells:** -/
theorem r1_1b_spectral_2cells_disjoint (σ τ : QMat) :
    ¬ (R1_1BCell_MixedNonScalar_V2 σ τ ∧ R1_1BCell_MixedScalar_V2 σ τ) := by
  rintro ⟨h1, h2⟩
  exact h1 h2

/-- **Exhaustiveness of the 2 Preparation-Only `1B` Cells:** -/
theorem r1_1b_spectral_2cell_exhaustive (σ τ : QMat) :
    R1_1BCell_MixedNonScalar_V2 σ τ ∨ R1_1BCell_MixedScalar_V2 σ τ := by
  by_cases h : R1_1B_MixedFactorIsScalar σ τ
  · exact Or.inr h
  · exact Or.inl h

/-! ### Self-Contained One-Site Circuit PPT Absorption (`allSiteA ∨ allSiteB → IsPPT`) -/

omit [Fintype B] [Nonempty B] in
private lemma r1b_localLiftA_one :
    localLiftA (1 : SiteGate B) = (1 : CMatrix (Whole (BusLabel B)) (Whole (BusLabel B))) := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  simp only [localLiftA, agLayout, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Equiv.coe_fn_mk, Prod.mk.injEq]
  by_cases hb : b1 = b2 <;> by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;> simp_all

omit [Fintype B] [Nonempty B] in
private lemma r1b_localLiftB_one :
    localLiftB (1 : SiteGate B) = (1 : CMatrix (Whole (BusLabel B)) (Whole (BusLabel B))) := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  simp only [localLiftB, bgLayout, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Equiv.coe_fn_mk, Prod.mk.injEq]
  by_cases hb : b1 = b2 <;> by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;> simp_all

omit [DecidableEq B] [Nonempty B] in
private lemma r1b_localLiftA_mul_eq (U V : SiteGate B) :
    localLiftA U * localLiftA V = localLiftA (U * V) := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  simp only [Matrix.mul_apply, localLiftA, agLayout, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Equiv.coe_fn_mk]
  rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
  rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  by_cases hb : b1 = b2
  · subst hb
    simp only [ite_true, one_mul]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single b1]
    · simp only [ite_true, one_mul]
      rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
    · intro b _ hbb; exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun m _ => by simp [Ne.symm hbb]
    · simp
  · simp only [hb, ite_false, zero_mul]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun m _ => ?_
    by_cases h1 : b1 = b
    · subst h1; simp [hb]
    · simp [h1]

omit [DecidableEq B] [Nonempty B] in
private lemma r1b_localLiftB_mul_eq (U V : SiteGate B) :
    localLiftB U * localLiftB V = localLiftB (U * V) := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  simp only [Matrix.mul_apply, localLiftB, bgLayout, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Equiv.coe_fn_mk]
  rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
  rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  by_cases ha : a1 = a2
  · subst ha
    simp only [ite_true, one_mul]
    rw [Finset.sum_eq_single a1]
    · simp only [ite_true, one_mul]
      rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
    · intro a _ haa; exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun m _ => by simp [Ne.symm haa]
    · simp
  · simp only [ha, ite_false, zero_mul]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun m _ => ?_
    by_cases h1 : a1 = a
    · subst h1; simp [ha]
    · simp [h1]

omit [Nonempty B] in
private lemma r1b_allSiteA_localCircuit_exists :
    ∀ (letters : List (LocalLetter B)),
      (∀ l ∈ letters, ∃ U : SiteGate B, l = .siteA U) →
      ∃ U : SiteGate B, localCircuit letters = localLiftA U
  | [], _ => ⟨1, r1b_localLiftA_one.symm⟩
  | l :: rest, hAll => by
      obtain ⟨U, rfl⟩ := hAll l (List.mem_cons_self ..)
      obtain ⟨Urest, hrest⟩ := r1b_allSiteA_localCircuit_exists rest
        (fun l' hl' => hAll l' (List.mem_cons_of_mem _ hl'))
      refine ⟨Urest * U, ?_⟩
      change localCircuit rest * (LocalLetter.siteA U).toMatrix = localLiftA (Urest * U)
      rw [hrest, LocalLetter.toMatrix, r1b_localLiftA_mul_eq]

omit [Nonempty B] in
private lemma r1b_allSiteB_localCircuit_exists :
    ∀ (letters : List (LocalLetter B)),
      (∀ l ∈ letters, ∃ V : SiteGate B, l = .siteB V) →
      ∃ V : SiteGate B, localCircuit letters = localLiftB V
  | [], _ => ⟨1, r1b_localLiftB_one.symm⟩
  | l :: rest, hAll => by
      obtain ⟨V, rfl⟩ := hAll l (List.mem_cons_self ..)
      obtain ⟨Vrest, hrest⟩ := r1b_allSiteB_localCircuit_exists rest
        (fun l' hl' => hAll l' (List.mem_cons_of_mem _ hl'))
      refine ⟨Vrest * V, ?_⟩
      change localCircuit rest * (LocalLetter.siteB V).toMatrix = localLiftB (Vrest * V)
      rw [hrest, LocalLetter.toMatrix, r1b_localLiftB_mul_eq]

omit [DecidableEq B] [Nonempty B] in
private lemma r1b_partialTraceRight_siteA_product (U : SiteGate B) (σA σB : QMat) (ρ : BusMat B) :
    partialTraceRight (localLiftA U * ((σA ⊗ₖ σB) ⊗ₖ ρ) * (localLiftA U)ᴴ) =
      ((fun a₁ a₂ : Qubit => ∑ r : BusLabel B, (U * (σA ⊗ₖ ρ) * Uᴴ) (a₁, r) (a₂, r)) : QMat) ⊗ₖ σB := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [partialTraceRight, Matrix.kroneckerMap_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
  rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B), Finset.sum_mul]
  rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_eq_single b2]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
    rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
    simp only [localLiftA, agLayout, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.conjTranspose_apply, Equiv.coe_fn_mk, ite_true, one_mul]
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    have hInner : (∑ a'' : Qubit, ∑ b'' : Qubit, ∑ m'' : BusLabel B,
        (if b1 = b'' then (1 : ℂ) else 0) * U (a1, r) (a'', m'') *
          (σA a'' a' * σB b'' b2 * ρ m'' m')) =
        (∑ a'' : Qubit, ∑ m'' : BusLabel B, U (a1, r) (a'', m'') * (σA a'' a' * ρ m'' m')) *
          σB b1 b2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a'' _ => ?_
      rw [Finset.sum_eq_single b1, Finset.sum_mul]
      · refine Finset.sum_congr rfl fun m'' _ => by simp only [ite_true, one_mul]; ring
      · intro b'' _ hb''; exact Finset.sum_eq_zero fun m'' _ => by simp [Ne.symm hb'']
      · simp
    rw [hInner]; ring
  · intro b' _ hb'
    refine Finset.sum_eq_zero fun m' _ => ?_
    simp [localLiftA, agLayout, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.conjTranspose_apply, Equiv.coe_fn_mk, Ne.symm hb']
  · simp

omit [DecidableEq B] [Nonempty B] in
private lemma r1b_partialTraceRight_siteB_product (V : SiteGate B) (σA σB : QMat) (ρ : BusMat B) :
    partialTraceRight (localLiftB V * ((σA ⊗ₖ σB) ⊗ₖ ρ) * (localLiftB V)ᴴ) =
      σA ⊗ₖ ((fun b₁ b₂ : Qubit => ∑ r : BusLabel B, (V * (σB ⊗ₖ ρ) * Vᴴ) (b₁, r) (b₂, r)) : QMat) := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [partialTraceRight, Matrix.kroneckerMap_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
  rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B), Finset.mul_sum]
  rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Finset.sum_eq_single a2]
  · refine Finset.sum_congr rfl fun b' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
    rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
    simp only [localLiftB, bgLayout, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.conjTranspose_apply, Equiv.coe_fn_mk, ite_true, one_mul]
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Finset.sum_eq_single a1]
    · have hInner : (∑ b'' : Qubit, ∑ m'' : BusLabel B,
          (if a1 = a1 then (1 : ℂ) else 0) * V (b1, r) (b'', m'') *
            (σA a1 a2 * σB b'' b' * ρ m'' m')) =
          σA a1 a2 * ∑ b'' : Qubit, ∑ m'' : BusLabel B, V (b1, r) (b'', m'') * (σB b'' b' * ρ m'' m') := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b'' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m'' _ => by simp only [ite_true, one_mul]; ring
      rw [hInner]; ring
    · intro a'' _ ha''
      exact Finset.sum_eq_zero fun b'' _ => Finset.sum_eq_zero fun m'' _ => by simp [Ne.symm ha'']
    · simp
  · intro a' _ ha'
    exact Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun m' _ => by
      simp [localLiftB, bgLayout, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        Matrix.conjTranspose_apply, Equiv.coe_fn_mk, Ne.symm ha']
  · simp

omit [Nonempty B] in
private lemma r1b_partialTraceRight_site_posSemidef (G : SiteGate B) (σ : QMat) (ρ : BusMat B)
    (hσ : σ.PosSemidef) (hρ : ρ.PosSemidef) :
    Matrix.PosSemidef ((fun q₁ q₂ : Qubit => ∑ r : BusLabel B, (G * (σ ⊗ₖ ρ) * Gᴴ) (q₁, r) (q₂, r)) : QMat) := by
  have hM : (G * (σ ⊗ₖ ρ) * Gᴴ).PosSemidef := (hσ.kronecker hρ).mul_mul_conjTranspose_same G
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · rw [Matrix.IsHermitian]
    ext q₁ q₂
    simp only [Matrix.conjTranspose_apply, star_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM.isHermitian.eq (q₁, r)) (q₂, r)
  · have hRow (r : BusLabel B) :
        let y : Qubit × BusLabel B → ℂ := fun p => if p.2 = r then x p.1 else 0
        star y ⬝ᵥ (G * (σ ⊗ₖ ρ) * Gᴴ).mulVec y =
          ∑ q₁ : Qubit, star (x q₁) * ∑ q₂ : Qubit, (G * (σ ⊗ₖ ρ) * Gᴴ) (q₁, r) (q₂, r) * x q₂ := by
      intro y
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.sum_eq_single r]
      · simp only [y, ite_true]
        congr 1
        rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
        refine Finset.sum_congr rfl fun q₂ _ => ?_
        rw [Finset.sum_eq_single r]
        · simp
        · intro r' _ hr'; simp [hr']
        · simp
      · intro r' _ hr'; simp [y, hr']
      · simp
    have hEq : star x ⬝ᵥ Matrix.mulVec ((fun q₁ q₂ : Qubit =>
          ∑ r : BusLabel B, (G * (σ ⊗ₖ ρ) * Gᴴ) (q₁, r) (q₂, r)) : QMat) x =
        ∑ r : BusLabel B,
          let y : Qubit × BusLabel B → ℂ := fun p => if p.2 = r then x p.1 else 0
          star y ⬝ᵥ (G * (σ ⊗ₖ ρ) * Gᴴ).mulVec y := by
      simp_rw [hRow]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₂ _ => ?_
      rw [Finset.sum_mul]
    rw [hEq]
    exact Finset.sum_nonneg fun r _ =>
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2
        (fun p : Qubit × BusLabel B => if p.2 = r then x p.1 else 0)

private lemma r1b_partialTranspose_kronecker_posSemidef (σA σB : QMat)
    (hA : σA.PosSemidef) (hB : σB.PosSemidef) :
    (Classification.partialTranspose (σA ⊗ₖ σB)).PosSemidef := by
  have hEq : Classification.partialTranspose (σA ⊗ₖ σB) = σA ⊗ₖ σB.transpose := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩; rfl
  rw [hEq]
  exact hA.kronecker hB.transpose

omit [Nonempty B] in
private lemma r1b_siteA_product_ppt (U : SiteGate B) (σ τ : QMat)
    (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (ρ : Density (BusLabel B)) :
    (Classification.partialTranspose
      (partialTraceRight (localLiftA U * ((σ ⊗ₖ τ) ⊗ₖ ρ.matrix) * (localLiftA U)ᴴ))).PosSemidef := by
  rw [r1b_partialTraceRight_siteA_product]
  exact r1b_partialTranspose_kronecker_posSemidef _ _
    (r1b_partialTraceRight_site_posSemidef U σ ρ.matrix hσ ρ.positive) hτ

omit [Nonempty B] in
private lemma r1b_siteB_product_ppt (V : SiteGate B) (σ τ : QMat)
    (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (ρ : Density (BusLabel B)) :
    (Classification.partialTranspose
      (partialTraceRight (localLiftB V * ((σ ⊗ₖ τ) ⊗ₖ ρ.matrix) * (localLiftB V)ᴴ))).PosSemidef := by
  rw [r1b_partialTraceRight_siteB_product]
  exact r1b_partialTranspose_kronecker_posSemidef _ _ hσ
    (r1b_partialTraceRight_site_posSemidef V τ ρ.matrix hτ ρ.positive)

/-- **FROZEN 2-CELL PREPARATION-ONLY SPECTRAL PARTITION FOR `V2.V.ROWS.Q.1B`
(`R1_1B_SPECTRAL_2CELL_V2`, NATIVE `1/100, 1/1000` NO-GIE RETURN):**
Matches the exact model-level consumer signature of `r1_1b_3cell_partition` (`σ ⊗ₖ τ` with `hOri`
and `hStrictExtracted`), retains V1's unconditional absorption of eigenbasis-controlled terminals,
unitary-dressed terminals, and Quadrant 4 (`AllDiagShiftedPPT1B ∧ AllDecoupledZeroPhase1B`),
unconditionally absorbs 100% of one-site circuits (`allSiteA ∨ allSiteB`) via `not_gie_of_ppt`,
and partitions the remaining genuine two-site domain into strictly 2 pairwise-disjoint,
preparation-only, scale-invariant, `A ↔ B`-symmetric spectral cells:
- `R1_1B_C1_MIXED_NONSCALAR_V2` (`R1_1BCell_MixedNonScalar_V2 σ τ`), and
- `R1_1B_C2_MIXED_SCALAR_V2` (`R1_1BCell_MixedScalar_V2 σ τ`). -/
theorem r1_1b_spectral_2cell_partition
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (σ τ : CMatrix Qubit Qubit) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hProd : m.point.matter.matrix = σ ⊗ₖ τ)
    (hOri : (σ.det = 0 ∧ τ.det ≠ 0) ∨ (σ.det ≠ 0 ∧ τ.det = 0))
    (hStrictExtracted : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
        m.core.order = .shared rest e →
        ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
        (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        ¬ IsDiagonalB1 ctx)
    (hC1 : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
        (K : CMatrix Path Path) (f : Qubit × Fin rest → ℂ)
        (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)),
        m.core.order = .shared rest e →
        ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
        (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        ¬ IsAliceEigenControlledT σ ctx.T →
        ¬ IsBobEigenControlledT τ ctx.T →
        ¬ IsUnitaryDressedT1B ctx →
        (∀ i, f i = 1 ∨ f i = -1) → (∀ b, f (0, b) = -f (1, b)) →
        K.IsHermitian → Commute K ctx.ω.matrix → K * K * ctx.ω.matrix = ctx.ω.matrix →
        reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) =
          (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
        H.IsHermitian → (∀ i, H i i = 0) → H ≠ 0 →
        (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
          (∀ i, X i i = 0) ∧ (H * X).trace = 0) →
        (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
          terminalMatter ctx (m.point.mediator.reindex e).matrix →
        ¬ (AllDiagShiftedPPT1B ctx ∧ AllDecoupledZeroPhase1B ctx H) →
        ¬ ((∀ l ∈ wordLetters, ∃ U : SiteGate (Fin rest), l = .siteA U) ∨
           (∀ l ∈ wordLetters, ∃ V : SiteGate (Fin rest), l = .siteB V)) →
        R1_1BCell_MixedNonScalar_V2 σ τ →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC2 : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
        (K : CMatrix Path Path) (f : Qubit × Fin rest → ℂ)
        (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)),
        m.core.order = .shared rest e →
        ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
        (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        ¬ IsAliceEigenControlledT σ ctx.T →
        ¬ IsBobEigenControlledT τ ctx.T →
        ¬ IsUnitaryDressedT1B ctx →
        (∀ i, f i = 1 ∨ f i = -1) → (∀ b, f (0, b) = -f (1, b)) →
        K.IsHermitian → Commute K ctx.ω.matrix → K * K * ctx.ω.matrix = ctx.ω.matrix →
        reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) =
          (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
        H.IsHermitian → (∀ i, H i i = 0) → H ≠ 0 →
        (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
          (∀ i, X i i = 0) ∧ (H * X).trace = 0) →
        (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
          terminalMatter ctx (m.point.mediator.reindex e).matrix →
        ¬ (AllDiagShiftedPPT1B ctx ∧ AllDecoupledZeroPhase1B ctx H) →
        ¬ ((∀ l ∈ wordLetters, ∃ U : SiteGate (Fin rest), l = .siteA U) ∨
           (∀ l ∈ wordLetters, ∃ V : SiteGate (Fin rest), l = .siteB V)) →
        R1_1BCell_MixedScalar_V2 σ τ →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  have hCommon : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
        (K : CMatrix Path Path) (f : Qubit × Fin rest → ℂ)
        (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)),
        m.core.order = .shared rest e →
        ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
        (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        ¬ IsAliceEigenControlledT σ ctx.T →
        ¬ IsBobEigenControlledT τ ctx.T →
        ¬ IsUnitaryDressedT1B ctx →
        (∀ i, f i = 1 ∨ f i = -1) → (∀ b, f (0, b) = -f (1, b)) →
        K.IsHermitian → Commute K ctx.ω.matrix → K * K * ctx.ω.matrix = ctx.ω.matrix →
        reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) =
          (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
        H.IsHermitian → (∀ i, H i i = 0) → H ≠ 0 →
        (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
          (∀ i, X i i = 0) ∧ (H * X).trace = 0) →
        (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
          terminalMatter ctx (m.point.mediator.reindex e).matrix →
        ¬ (AllDiagShiftedPPT1B ctx ∧ AllDecoupledZeroPhase1B ctx H) →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
    intro rest hrest e ctx wordLetters temporalLetters K f H
      hOrder hω hWordMem hTempMem hCirc hTempCirc hT hA hBc hU hf hOpp
      hK hComm hSq hCompare hH hd hn hk hOut hNotQ4
    letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
    by_cases hOne :
        (∀ l ∈ wordLetters, ∃ U : SiteGate (Fin rest), l = .siteA U) ∨
        (∀ l ∈ wordLetters, ∃ V : SiteGate (Fin rest), l = .siteB V)
    · apply not_gie_of_ppt m
      rw [hOut]
      change (Classification.partialTranspose
        (partialTraceRight (ctx.T *
          (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx.Tᴴ))).PosSemidef
      have hProdCtx : ctx.ω.matrix = σ ⊗ₖ τ := by rw [hω]; exact hProd
      rw [hProdCtx]
      rcases hOne with hAllA | hAllB
      · obtain ⟨U, hUcirc⟩ := r1b_allSiteA_localCircuit_exists wordLetters hAllA
        rw [← hCirc, hUcirc]
        exact r1b_siteA_product_ppt U σ τ hσ hτ (m.point.mediator.reindex e)
      · obtain ⟨V, hVcirc⟩ := r1b_allSiteB_localCircuit_exists wordLetters hAllB
        rw [← hCirc, hVcirc]
        exact r1b_siteB_product_ppt V σ τ hσ hτ (m.point.mediator.reindex e)
    · rcases r1_1b_spectral_2cell_exhaustive σ τ with hNS | hSc
      · exact hC1 rest hrest e ctx wordLetters temporalLetters K f H
          hOrder hω hWordMem hTempMem hCirc hTempCirc hT hA hBc hU hf hOpp
          hK hComm hSq hCompare hH hd hn hk hOut hNotQ4 hOne hNS
      · exact hC2 rest hrest e ctx wordLetters temporalLetters K f H
          hOrder hω hWordMem hTempMem hCirc hTempCirc hT hA hBc hU hf hOpp
          hK hComm hSq hCompare hH hd hn hk hOut hNotQ4 hOne hSc
  exact r1_1b_3cell_partition kappa m hB hG hBg σ τ hσ hτ hProd hOri hStrictExtracted
    (fun rest hrest e ctx wl tl K f H hOrder hω hWM hTM hC hTC hT hA hBc hU hf hOpp
        hK hComm hSq hCmp hH hd hn hk hOut hCell =>
      hCommon rest hrest e ctx wl tl K f H hOrder hω hWM hTM hC hTC hT hA hBc hU hf hOpp
        hK hComm hSq hCmp hH hd hn hk hOut (fun hQ4 => hCell.2 hQ4.2))
    (fun rest hrest e ctx wl tl K f H hOrder hω hWM hTM hC hTC hT hA hBc hU hf hOpp
        hK hComm hSq hCmp hH hd hn hk hOut hCell =>
      hCommon rest hrest e ctx wl tl K f H hOrder hω hWM hTM hC hTC hT hA hBc hU hf hOpp
        hK hComm hSq hCmp hH hd hn hk hOut (fun hQ4 => hCell.1 hQ4.1))
    (fun rest hrest e ctx wl tl K f H hOrder hω hWM hTM hC hTC hT hA hBc hU hf hOpp
        hK hComm hSq hCmp hH hd hn hk hOut hCell =>
      hCommon rest hrest e ctx wl tl K f H hOrder hω hWM hTM hC hTC hT hA hBc hU hf hOpp
        hK hComm hSq hCmp hH hd hn hk hOut (fun hQ4 => hCell.1 hQ4.1))

end R1_1BSpectral2CellPartition

end SixBirdsQGGR.Verdict
