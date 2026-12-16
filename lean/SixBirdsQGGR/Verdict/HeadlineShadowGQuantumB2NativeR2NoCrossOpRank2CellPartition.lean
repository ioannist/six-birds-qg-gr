import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossCell1Close

/-!
# Frozen 2-Cell Operator-Schmidt-Rank Preparation Partition for `V2.V.ROWS.Q.2.IGGI_NOCROSS`
(`IGGI_NOCROSS_OPRANK_2CELL_V2`)

Imports ONLY frozen verified Module `#225`
(`HeadlineShadowGQuantumB2NativeR2NoCrossCell1Close.lean`, which transitively imports
`HeadlineShadowGQuantumB2NativeR2NoCrossFinitePartitionV4.lean` and
`HeadlineShadowGQuantumB2NativeR2IGGIDoubleFaceSpectral.lean`) with ZERO edits to any frozen
Lean file or frozen overlay and strictly standard Lean 4 axioms
`[propext, Classical.choice, Quot.sound]`.

## Key Structural Contributions (100% Word-Independent & Preparation-Only)
1. **Unconditional Absorption of ALL One-Site Circuits (`allSiteA ∨ allSiteB`) + V4 Quadrants:**
   Retains `nocross_3cell_partition_v4`'s unconditional absorption of `¬ (3 ≤ rest ∧ split f)` and
   Quadrant 4 (`IsScalarKNoCrossV4 ∧ HasTwoSignHNoCrossV4`), AND unconditionally absorbs 100% of
   one-site circuits (`(∀ l ∈ wordLetters, ∃ U, l = .siteA U) ∨ (∀ l ∈ wordLetters, ∃ V, l = .siteB V)`)
   via `not_gie_of_ppt` BEFORE invoking either open cell callback!
2. **Strictly 2-Cell, Preparation-Only Exhaustive Partition (`IGGI_NOCROSS_OPRANK_2CELL_V2`):**
   Replaces V4's 3-cell `K`/`H`-dependent partition (`IGGI_NOCROSS_SPECTRAL_SECTOR_3CELL_V4`) with a
   genuinely new, strictly 2-cell, preparation-only partition completely independent of `ctx.T`,
   `wordLetters`, `K`, `f`, and `H`:
   - **`NOCROSS_C1_OPRANK4_V2` (`NoCrossCell_OpRank4_V2 ctx`):**
     `HasRawSliceRank4A ctx.ω.matrix ∧ HasRawSliceRank4B ctx.ω.matrix` (full operator-Schmidt rank
     `r_op = 4`, directly unlocking `#225`'s `r_op = 4` inactive-clique rigidity across all genuine
     two-site circuits).
   - **`NOCROSS_C2_OPRANK_LE3_V2` (`NoCrossCell_OpRankLe3_V2 ctx`):**
     `¬ NoCrossCell_OpRank4_V2 ctx` (operator-Schmidt rank `r_op ≤ 3`, including all product
     `r_op = 1`, pure rank-1, and rank-2/3 separable preparations).

Matches the exact model-level consumer signature of `nocross_3cell_partition_v4`
(`ModelHasZeroCrossOrderPopEffect m` + `hStrictExtracted`) with ZERO extra branch callbacks.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2IGGIDoubleFaceSpectral
open HeadlineShadowGQuantumB2NativeR2NoCrossSignedOrder
open HeadlineShadowGQuantumB2NativeR2NoCrossPhaseDet
open HeadlineShadowGQuantumB2NativeR2NoCrossGradedContrast
open HeadlineShadowGQuantumB2NativeR2NoCrossMultiRowAndHighRankClose
open HeadlineShadowGQuantumB2NativeR2NoCrossFinitePartitionV4
open HeadlineShadowGQuantumB2NativeR2NoCrossCell1Close

section NoCrossOpRank2CellPartition

private abbrev QMat := CMatrix Qubit Qubit
private abbrev Matter := CMatrix Path Path
private abbrev BusLabel (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (BusLabel B) (BusLabel B)
private abbrev Gate (B : Type) := CMatrix (Whole (BusLabel B)) (Whole (BusLabel B))
private abbrev SiteGate (B : Type) := CMatrix (Qubit × BusLabel B) (Qubit × BusLabel B)

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Cell 1 (`NOCROSS_C1_OPRANK4_V2`): full operator-Schmidt rank `r_op = 4` preparation
(`HasRawSliceRank4A ctx.ω.matrix ∧ HasRawSliceRank4B ctx.ω.matrix`). -/
def NoCrossCell_OpRank4_V2 (ctx : QuantumContext B) : Prop :=
  HasRawSliceRank4A ctx.ω.matrix ∧ HasRawSliceRank4B ctx.ω.matrix

/-- Cell 2 (`NOCROSS_C2_OPRANK_LE3_V2`): operator-Schmidt rank `r_op ≤ 3` preparation. -/
def NoCrossCell_OpRankLe3_V2 (ctx : QuantumContext B) : Prop :=
  ¬ NoCrossCell_OpRank4_V2 ctx

/-- Pairwise disjointness of the 2 preparation-only cells of `IGGI_NOCROSS_OPRANK_2CELL_V2`. -/
theorem nocross_oprank_2cells_disjoint (ctx : QuantumContext B) :
    NoCrossCell_OpRank4_V2 ctx → ¬ NoCrossCell_OpRankLe3_V2 ctx := by
  intro h1 h2
  exact h2 h1

/-- Exhaustiveness of `IGGI_NOCROSS_OPRANK_2CELL_V2` on every `QuantumContext B`. -/
theorem nocross_oprank_2cell_exhaustive (ctx : QuantumContext B) :
    NoCrossCell_OpRank4_V2 ctx ∨ NoCrossCell_OpRankLe3_V2 ctx := by
  by_cases h : NoCrossCell_OpRank4_V2 ctx
  · exact Or.inl h
  · exact Or.inr h

omit [Fintype B] [Nonempty B] in
private lemma nc_localLiftA_one : localLiftA (1 : SiteGate B) = (1 : Gate B) := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> by_cases hm : m1 = m2 <;>
    simp [localLiftA, agLayout, Matrix.submatrix_apply, Matrix.one_apply, ha, hb, hm]

omit [Fintype B] [Nonempty B] in
private lemma nc_localLiftB_one : localLiftB (1 : SiteGate B) = (1 : Gate B) := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> by_cases hm : m1 = m2 <;>
    simp [localLiftB, bgLayout, Matrix.submatrix_apply, Matrix.one_apply, ha, hb, hm]

omit [DecidableEq B] [Nonempty B] in
private lemma nc_localLiftA_mul_eq (U₁ U₂ : SiteGate B) :
    localLiftA U₁ * localLiftA U₂ = localLiftA (U₁ * U₂) := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
  simp only [localLiftA, agLayout, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Equiv.coe_fn_mk]
  rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
  rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  by_cases hb : b1 = b2
  · subst hb
    simp only [ite_true, one_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single b1]
    · simp only [ite_true, one_mul]
    · intro b _ hbb; exact Finset.sum_eq_zero fun m _ => by simp [Ne.symm hbb]
    · simp
  · simp only [hb, ite_false, zero_mul]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun m _ => ?_
    by_cases h1 : b1 = b
    · subst h1; simp [hb]
    · simp [h1]

omit [DecidableEq B] [Nonempty B] in
private lemma nc_localLiftB_mul_eq (V₁ V₂ : SiteGate B) :
    localLiftB V₁ * localLiftB V₂ = localLiftB (V₁ * V₂) := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
  simp only [localLiftB, bgLayout, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Equiv.coe_fn_mk]
  rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
  rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  by_cases ha : a1 = a2
  · subst ha
    simp only [ite_true, one_mul]
    rw [Finset.sum_eq_single a1]
    · refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m _ => by simp
    · intro a _ haa; exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun m _ => by simp [Ne.symm haa]
    · simp
  · simp only [ha, ite_false, zero_mul]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun m _ => ?_
    by_cases h1 : a1 = a
    · subst h1; simp [ha]
    · simp [h1]

omit [Nonempty B] in
private lemma nc_allSiteA_localCircuit_exists :
    ∀ (letters : List (LocalLetter B)),
      (∀ l ∈ letters, ∃ U : SiteGate B, l = .siteA U) →
      ∃ U : SiteGate B, localCircuit letters = localLiftA U
  | [], _ => ⟨1, nc_localLiftA_one.symm⟩
  | l :: rest, hAll => by
      obtain ⟨U, rfl⟩ := hAll l (List.mem_cons_self ..)
      obtain ⟨Urest, hrest⟩ := nc_allSiteA_localCircuit_exists rest
        (fun l' hl' => hAll l' (List.mem_cons_of_mem _ hl'))
      refine ⟨Urest * U, ?_⟩
      change localCircuit rest * (LocalLetter.siteA U).toMatrix = localLiftA (Urest * U)
      rw [hrest, LocalLetter.toMatrix, nc_localLiftA_mul_eq]

omit [Nonempty B] in
private lemma nc_allSiteB_localCircuit_exists :
    ∀ (letters : List (LocalLetter B)),
      (∀ l ∈ letters, ∃ V : SiteGate B, l = .siteB V) →
      ∃ V : SiteGate B, localCircuit letters = localLiftB V
  | [], _ => ⟨1, nc_localLiftB_one.symm⟩
  | l :: rest, hAll => by
      obtain ⟨V, rfl⟩ := hAll l (List.mem_cons_self ..)
      obtain ⟨Vrest, hrest⟩ := nc_allSiteB_localCircuit_exists rest
        (fun l' hl' => hAll l' (List.mem_cons_of_mem _ hl'))
      refine ⟨Vrest * V, ?_⟩
      change localCircuit rest * (LocalLetter.siteB V).toMatrix = localLiftB (Vrest * V)
      rw [hrest, LocalLetter.toMatrix, nc_localLiftB_mul_eq]

omit [DecidableEq B] [Nonempty B] in
private lemma nc_partialTraceRight_siteA_product (U : SiteGate B) (σA σB : QMat) (ρ : BusMat B) :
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
private lemma nc_partialTraceRight_siteB_product (V : SiteGate B) (σA σB : QMat) (ρ : BusMat B) :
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
private lemma nc_partialTraceRight_site_posSemidef (G : SiteGate B) (σ : QMat) (ρ : BusMat B)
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

private lemma nc_partialTranspose_kronecker_posSemidef (A C : QMat)
    (hA : A.PosSemidef) (hC : C.PosSemidef) :
    (Classification.partialTranspose (A ⊗ₖ C)).PosSemidef := by
  have hEq : Classification.partialTranspose (A ⊗ₖ C) = A ⊗ₖ Cᵀ := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [Classification.partialTranspose, Matrix.kroneckerMap_apply, Matrix.transpose_apply]
  rw [hEq]
  exact hA.kronecker hC.transpose

private lemma nc_partialTranspose_sum_local {ι : Type*} (s : Finset ι) (f : ι → Matter) :
    Classification.partialTranspose (∑ i ∈ s, f i) =
      ∑ i ∈ s, Classification.partialTranspose (f i) := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp [Classification.partialTranspose, Matrix.sum_apply]

private lemma nc_partialTranspose_real_smul_local (r : ℝ) (M : Matter) :
    Classification.partialTranspose (r • M) = r • Classification.partialTranspose M := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp [Classification.partialTranspose, Matrix.smul_apply]

private lemma nc_posSemidef_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Matter)
    (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  induction s using Finset.cons_induction with
  | empty => simpa using Matrix.PosSemidef.zero
  | cons a s ha ih =>
      rw [Finset.sum_cons]
      exact (hf a (Finset.mem_cons_self a s)).add
        (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

omit [DecidableEq B] [Nonempty B] in
private lemma nc_partialTraceRight_add_local (W : Gate B) (M₁ M₂ : Matter) (ρ : BusMat B) :
    partialTraceRight (W * ((M₁ + M₂) ⊗ₖ ρ) * Wᴴ) =
      partialTraceRight (W * (M₁ ⊗ₖ ρ) * Wᴴ) + partialTraceRight (W * (M₂ ⊗ₖ ρ) * Wᴴ) := by
  rw [Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul]
  ext p q
  simp [partialTraceRight, Finset.sum_add_distrib]

omit [DecidableEq B] [Nonempty B] in
private lemma nc_partialTraceRight_zero_local (W : Gate B) (ρ : BusMat B) :
    partialTraceRight (W * ((0 : Matter) ⊗ₖ ρ) * Wᴴ) = 0 := by
  rw [Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul]
  ext p q
  simp [partialTraceRight]

omit [DecidableEq B] [Nonempty B] in
private lemma nc_partialTraceRight_sum_linear {ι : Type*} (s : Finset ι) (W : Gate B)
    (f : ι → Matter) (ρ : BusMat B) :
    partialTraceRight (W * ((∑ i ∈ s, f i) ⊗ₖ ρ) * Wᴴ) =
      ∑ i ∈ s, partialTraceRight (W * (f i ⊗ₖ ρ) * Wᴴ) := by
  induction s using Finset.cons_induction with
  | empty => simpa using nc_partialTraceRight_zero_local W ρ
  | cons a s ha ih =>
      rw [Finset.sum_cons, nc_partialTraceRight_add_local, ih, Finset.sum_cons]

omit [DecidableEq B] [Nonempty B] in
private lemma nc_partialTraceRight_real_smul_linear (W : Gate B) (c : ℝ) (M : Matter) (ρ : BusMat B) :
    partialTraceRight (W * ((c • M) ⊗ₖ ρ) * Wᴴ) =
      c • partialTraceRight (W * (M ⊗ₖ ρ) * Wᴴ) := by
  have h1 : (c • M) ⊗ₖ ρ = (c : ℂ) • (M ⊗ₖ ρ) := by
    ext ⟨p1, m1⟩ ⟨p2, m2⟩
    simp [Matrix.kroneckerMap_apply, Matrix.smul_apply, Complex.real_smul, mul_assoc]
  rw [h1, Matrix.mul_smul, Matrix.smul_mul]
  ext p q
  simp only [partialTraceRight, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  rw [Finset.mul_sum]

omit [Nonempty B] in
private lemma nc_siteA_terminal_ppt (U : SiteGate B) (ω : Matter)
    (hSep : Classification.SeparableMatrix ω) (ρ : Density (BusLabel B)) :
    (Classification.partialTranspose
      (partialTraceRight (localLiftA U * (ω ⊗ₖ ρ.matrix) * (localLiftA U)ᴴ))).PosSemidef := by
  obtain ⟨n, p, α, β, hp, _, hω⟩ := hSep
  rw [hω, nc_partialTraceRight_sum_linear, nc_partialTranspose_sum_local]
  refine nc_posSemidef_finset_sum Finset.univ _ fun i _ => ?_
  rw [nc_partialTraceRight_real_smul_linear, nc_partialTranspose_real_smul_local,
    nc_partialTraceRight_siteA_product]
  exact (nc_partialTranspose_kronecker_posSemidef _ _
    (nc_partialTraceRight_site_posSemidef U (α i).matrix ρ.matrix (α i).positive ρ.positive)
    (β i).positive).smul (hp i)

omit [Nonempty B] in
private lemma nc_siteB_terminal_ppt (V : SiteGate B) (ω : Matter)
    (hSep : Classification.SeparableMatrix ω) (ρ : Density (BusLabel B)) :
    (Classification.partialTranspose
      (partialTraceRight (localLiftB V * (ω ⊗ₖ ρ.matrix) * (localLiftB V)ᴴ))).PosSemidef := by
  obtain ⟨n, p, α, β, hp, _, hω⟩ := hSep
  rw [hω, nc_partialTraceRight_sum_linear, nc_partialTranspose_sum_local]
  refine nc_posSemidef_finset_sum Finset.univ _ fun i _ => ?_
  rw [nc_partialTraceRight_real_smul_linear, nc_partialTranspose_real_smul_local,
    nc_partialTraceRight_siteB_product]
  exact (nc_partialTranspose_kronecker_posSemidef _ _
    (α i).positive
    (nc_partialTraceRight_site_posSemidef V (β i).matrix ρ.matrix (β i).positive ρ.positive)).smul (hp i)

/-- **FROZEN 2-CELL OPERATOR-SCHMIDT-RANK PREPARATION PARTITION FOR `V2.V.ROWS.Q.2.IGGI_NOCROSS`
(`IGGI_NOCROSS_OPRANK_2CELL_V2`, NATIVE `1/100, 1/1000` NO-GIE RETURN):**
Matches the exact model-level consumer signature of `nocross_3cell_partition_v4`
(`ModelHasZeroCrossOrderPopEffect m` + `hStrictExtracted`), retains V4's unconditional absorption of
`¬ (3 ≤ rest ∧ split f)` and Quadrant 4 (`IsScalarKNoCrossV4 ∧ HasTwoSignHNoCrossV4`), unconditionally
absorbs 100% of one-site circuits (`allSiteA ∨ allSiteB`) via `not_gie_of_ppt`, and partitions the
remaining genuine two-site domain into strictly 2 pairwise-disjoint, preparation-only,
circuit-independent cells:
- `NOCROSS_C1_OPRANK4_V2` (`NoCrossCell_OpRank4_V2 ctx`), and
- `NOCROSS_C2_OPRANK_LE3_V2` (`NoCrossCell_OpRankLe3_V2 ctx`). -/
theorem nocross_oprank_2cell_partition
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hNoCrossModel : ModelHasZeroCrossOrderPopEffect m)
    (hStrictExtracted : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      m.core.order = .shared rest e →
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest))
        (primitiveLetters : Fin m.core.primitiveCount → LocalLetter (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
        ctx.ω = m.point.matter →
        (∀ c : Fin m.core.primitiveCount,
          (primitiveLetters c).toMatrix ∈ ctx.G ∧ (primitiveLetters c).toMatrixᴴ ∈ ctx.G) →
        wordLetters = m.core.word.map primitiveLetters →
        temporalLetters = m.temporalWord.map primitiveLetters →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        ¬ IsDiagonalB1 ctx)
    (hC1 : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      m.core.order = .shared rest e →
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest))
        (primitiveLetters : Fin m.core.primitiveCount → LocalLetter (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
        (K : Matter) (f : Qubit × Fin rest → ℂ) (H : BusMat (Fin rest)),
        ctx.ω = m.point.matter →
        (∀ c : Fin m.core.primitiveCount,
          (primitiveLetters c).toMatrix ∈ ctx.G ∧ (primitiveLetters c).toMatrixᴴ ∈ ctx.G) →
        wordLetters = m.core.word.map primitiveLetters →
        temporalLetters = m.temporalWord.map primitiveLetters →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        (∀ i, f i = 1 ∨ f i = -1) → (∀ b, f (0, b) = -f (1, b)) →
        K.IsHermitian → Commute K ctx.ω.matrix → K * K * ctx.ω.matrix = ctx.ω.matrix →
        reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
          (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
        H.IsHermitian → (∀ i, H i i = 0) → H ≠ 0 →
        (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
          (∀ i, X i i = 0) ∧ (H * X).trace = 0) →
        (∀ i j, i.1 ≠ j.1 → H i j = 0) →
        (3 ≤ rest ∧ (∃ b₀ : Fin rest, f (0, b₀) = 1) ∧ (∃ b₁ : Fin rest, f (0, b₁) = -1)) →
        (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
          terminalMatter ctx (m.point.mediator.reindex e).matrix →
        ¬ ((∀ l ∈ wordLetters, ∃ U : SiteGate (Fin rest), l = .siteA U) ∨
           (∀ l ∈ wordLetters, ∃ V : SiteGate (Fin rest), l = .siteB V)) →
        NoCrossCell_OpRank4_V2 ctx →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC2 : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      m.core.order = .shared rest e →
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest))
        (primitiveLetters : Fin m.core.primitiveCount → LocalLetter (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
        (K : Matter) (f : Qubit × Fin rest → ℂ) (H : BusMat (Fin rest)),
        ctx.ω = m.point.matter →
        (∀ c : Fin m.core.primitiveCount,
          (primitiveLetters c).toMatrix ∈ ctx.G ∧ (primitiveLetters c).toMatrixᴴ ∈ ctx.G) →
        wordLetters = m.core.word.map primitiveLetters →
        temporalLetters = m.temporalWord.map primitiveLetters →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        (∀ i, f i = 1 ∨ f i = -1) → (∀ b, f (0, b) = -f (1, b)) →
        K.IsHermitian → Commute K ctx.ω.matrix → K * K * ctx.ω.matrix = ctx.ω.matrix →
        reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
          (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
        H.IsHermitian → (∀ i, H i i = 0) → H ≠ 0 →
        (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
          (∀ i, X i i = 0) ∧ (H * X).trace = 0) →
        (∀ i j, i.1 ≠ j.1 → H i j = 0) →
        (3 ≤ rest ∧ (∃ b₀ : Fin rest, f (0, b₀) = 1) ∧ (∃ b₁ : Fin rest, f (0, b₁) = -1)) →
        (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
          terminalMatter ctx (m.point.mediator.reindex e).matrix →
        ¬ ((∀ l ∈ wordLetters, ∃ U : SiteGate (Fin rest), l = .siteA U) ∨
           (∀ l ∈ wordLetters, ∃ V : SiteGate (Fin rest), l = .siteB V)) →
        NoCrossCell_OpRankLe3_V2 ctx →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  have hCommon : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      m.core.order = .shared rest e →
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest))
        (primitiveLetters : Fin m.core.primitiveCount → LocalLetter (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
        (K : Matter) (f : Qubit × Fin rest → ℂ) (H : BusMat (Fin rest)),
        ctx.ω = m.point.matter →
        (∀ c : Fin m.core.primitiveCount,
          (primitiveLetters c).toMatrix ∈ ctx.G ∧ (primitiveLetters c).toMatrixᴴ ∈ ctx.G) →
        wordLetters = m.core.word.map primitiveLetters →
        temporalLetters = m.temporalWord.map primitiveLetters →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        (∀ i, f i = 1 ∨ f i = -1) → (∀ b, f (0, b) = -f (1, b)) →
        K.IsHermitian → Commute K ctx.ω.matrix → K * K * ctx.ω.matrix = ctx.ω.matrix →
        reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
          (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
        H.IsHermitian → (∀ i, H i i = 0) → H ≠ 0 →
        (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
          (∀ i, X i i = 0) ∧ (H * X).trace = 0) →
        (∀ i j, i.1 ≠ j.1 → H i j = 0) →
        (3 ≤ rest ∧ (∃ b₀ : Fin rest, f (0, b₀) = 1) ∧ (∃ b₁ : Fin rest, f (0, b₁) = -1)) →
        (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
          terminalMatter ctx (m.point.mediator.reindex e).matrix →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
    intro rest hrest e hOrder ctx primitiveLetters wordLetters temporalLetters K f H
      hω hPrim hWmap hTmap hCirc hTempCirc hT hf hOpp hK hComm hSq hCompare
      hH hd hne hKern hNoCross hSplit hOut
    letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
    by_cases hOne :
        (∀ l ∈ wordLetters, ∃ U : SiteGate (Fin rest), l = .siteA U) ∨
        (∀ l ∈ wordLetters, ∃ V : SiteGate (Fin rest), l = .siteB V)
    · apply not_gie_of_ppt m
      rw [hOut]
      change (Classification.partialTranspose
        (partialTraceRight (ctx.T *
          (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx.Tᴴ))).PosSemidef
      rcases hOne with hA | hB'
      · obtain ⟨U, hU⟩ := nc_allSiteA_localCircuit_exists wordLetters hA
        rw [← hCirc, hU]
        exact nc_siteA_terminal_ppt U ctx.ω.matrix ctx.hSep (m.point.mediator.reindex e)
      · obtain ⟨V, hV⟩ := nc_allSiteB_localCircuit_exists wordLetters hB'
        rw [← hCirc, hV]
        exact nc_siteB_terminal_ppt V ctx.ω.matrix ctx.hSep (m.point.mediator.reindex e)
    · rcases nocross_oprank_2cell_exhaustive ctx with hR4 | hR3
      · exact hC1 rest hrest e hOrder ctx primitiveLetters wordLetters temporalLetters K f H
          hω hPrim hWmap hTmap hCirc hTempCirc hT hf hOpp hK hComm hSq hCompare
          hH hd hne hKern hNoCross hSplit hOut hOne hR4
      · exact hC2 rest hrest e hOrder ctx primitiveLetters wordLetters temporalLetters K f H
          hω hPrim hWmap hTmap hCirc hTempCirc hT hf hOpp hK hComm hSq hCompare
          hH hd hne hKern hNoCross hSplit hOut hOne hR3
  exact nocross_3cell_partition_v4 kappa m hB hG hBg hNoCrossModel hStrictExtracted
    (fun rest hrest e hOrder ctx prim wl tl K f H hω hPrim hWmap hTmap hCirc hTempCirc hT
        hf hOpp hK hComm hSq hCompare hH hd hne hKern hNoCross hSplit hOut _ =>
      hCommon rest hrest e hOrder ctx prim wl tl K f H hω hPrim hWmap hTmap hCirc hTempCirc hT
        hf hOpp hK hComm hSq hCompare hH hd hne hKern hNoCross hSplit hOut)
    (fun rest hrest e hOrder ctx prim wl tl K f H hω hPrim hWmap hTmap hCirc hTempCirc hT
        hf hOpp hK hComm hSq hCompare hH hd hne hKern hNoCross hSplit hOut _ =>
      hCommon rest hrest e hOrder ctx prim wl tl K f H hω hPrim hWmap hTmap hCirc hTempCirc hT
        hf hOpp hK hComm hSq hCompare hH hd hne hKern hNoCross hSplit hOut)
    (fun rest hrest e hOrder ctx prim wl tl K f H hω hPrim hWmap hTmap hCirc hTempCirc hT
        hf hOpp hK hComm hSq hCompare hH hd hne hKern hNoCross hSplit hOut _ =>
      hCommon rest hrest e hOrder ctx prim wl tl K f H hω hPrim hWmap hTmap hCirc hTempCirc hT
        hf hOpp hK hComm hSq hCompare hH hd hne hKern hNoCross hSplit hOut)

end NoCrossOpRank2CellPartition

end SixBirdsQGGR.Verdict
