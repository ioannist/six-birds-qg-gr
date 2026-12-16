import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1TypeIIFinitePartition

/-!
# Cell-1 (`B1_TYPEII_C1_SUPP2_COL`, `typeIISuppCard ctx.T m = 2`) Backward-Induction Reduction,
Unconditional `IsSupp2Locked` PPT Return, and Case-4 Single-Block Remerge Trace Law

Strictly additive child module on top of frozen
`SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1TypeIIFinitePartition` (`B1_TYPEII_SUPP_CARD_3CELL_V1`).

## Honest Scope Notice
This module does **NOT** claim an unconditional zero-callback closure of whole cell
`B1_TYPEII_C1_SUPP2_COL` (`FINITE_PARTITION_SHRUNK`). Phase 0A established two sharp structural
obstructions:
1. **Nonlocal `word`-free obstruction (`T_cyc(U_ent_ev)` on `om_par3`, `|B| = 3`):**
   A nonlocal unitary satisfying ALL literal `QuantumContext` + `TypeIIContextData` +
   `IsDiagonalB1` (`rk = 6/6`) + full clocked-group `hAnn = 0` + `typeIISuppCard = 2` has
   `PPT = False` and `columnPauliDet = -65536/17850625 ≠ 0`. Hence `hT = localCircuit word` is
   indispensable.
2. **Cell-1 ↔ Cell-2 dynamical coupling (`PP_diff(prev = 4)`, witnessed 832 times in `Q_3`, `C_4`,
   `swap4_O35`, `arch17`):** Under `List.reverseRecOn` on `word`, Cases 0 (`word = []`),
   1 (`MM`), 2 (`PP-same, prev = 1`), 3A (`PP-same, prev = 2` Alice-locked), and 3B
   (`PP-same, prev = 2` shared-Bob-ray) all close **unconditionally** into `IsSupp2Locked` → PPT,
   leaving the single coupled re-entry callback **Case 4 (`PM / PP-diff`)** where a support row
   `r1` is a pair destination with empty partner `s1 ∉ {r1, r2}` (`V_{s1, m} = 0`) and
   `typeIISuppCard W m ∈ {2, 3, 4}` (plus opposite-ray Bob-locked `PP-same(prev = 2)`).

For Case 4, we also prove the unconditional single-block remerge trace obstruction law
`case4_remerge_single_block_trace_zero` directly from `typeII_adjoint_pop_block_zero` on `Lᴴ * V`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB1 HeadlineShadowGQuantumB1R12 ChunkR2TypeIIStep1
open ChunkR2TypeIIBlocks ChunkR2TypeIIFreeBase ChunkR2TypeIIFreeStep12
open HeadlineShadowGQuantumB1R12TypeII
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

section B1TypeIICell1Reduction

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "Bus" => Qubit × B
local notation "JointMat" => CMatrix (Whole Bus) (Whole Bus)
local notation "SiteMat" => CMatrix (Qubit × Bus) (Qubit × Bus)

/-! ### Section 1: Exact `suppCard = 2` Extraction, `IsSupp2Locked`, and Unconditional PPT Return -/

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Rank-1 `uY` projection `|uY s⟩⟨uY s|` on a single qubit. -/
def uYProjC1 (s : Qubit) : CMatrix Qubit Qubit :=
  Matrix.vecMulVec (uY s) (star (uY s))

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Left-Alice `uY` locking: `(uYProjC1 sA ⊗ I) * K = K`. -/
def IsLeftUYLockedA (K : CMatrix Path Path) (sA : Qubit) : Prop :=
  (uYProjC1 sA ⊗ₖ (1 : CMatrix Qubit Qubit)) * K = K

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Left-Bob `uY` locking: `(I ⊗ uYProjC1 sB) * K = K`. -/
def IsLeftUYLockedB (K : CMatrix Path Path) (sB : Qubit) : Prop :=
  ((1 : CMatrix Qubit Qubit) ⊗ₖ uYProjC1 sB) * K = K

omit [Fintype B] [DecidableEq B] [Nonempty B] in
lemma isLeftUYLockedA_swap {K : CMatrix Path Path} {s : Qubit} :
    IsLeftUYLockedA (swapPathMatrix K) s ↔ IsLeftUYLockedB K s := by
  constructor <;> intro h <;> ext ⟨a, b⟩ ⟨c, d⟩
  · have h' := congrFun (congrFun h (b, a)) (d, c)
    simpa [IsLeftUYLockedA, IsLeftUYLockedB, swapPathMatrix, Matrix.mul_apply,
      Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_comm,
      Fin.sum_univ_two] using h'
  · have h' := congrFun (congrFun h (b, a)) (d, c)
    simpa [IsLeftUYLockedA, IsLeftUYLockedB, swapPathMatrix, Matrix.mul_apply,
      Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_comm,
      Fin.sum_univ_two] using h'

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma uY_ip_self (s : Qubit) :
    ∑ a : Qubit, star (uY s a) * uY s a = 1 := by
  have hsq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  fin_cases s <;>
    (simp [uY, Fin.sum_univ_two, mul_comm]; ring_nf; rw [Complex.I_sq, inv_pow, hsq]; norm_num)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma uY_ip_opp (s : Qubit) :
    ∑ a : Qubit, star (uY (1 - s) a) * uY s a = 0 := by
  fin_cases s <;>
    (simp [uY, Fin.sum_univ_two]; ring_nf; norm_num [Complex.I_sq])

omit [Fintype B] [DecidableEq B] [Nonempty B] in
lemma isLeftUYLockedA_of_factor {K : CMatrix Path Path} {sA : Qubit}
    (h : ∀ a b p, K (a, b) p = uY sA a * ∑ c : Qubit, star (uY sA c) * K (c, b) p) :
    IsLeftUYLockedA K sA := by
  ext ⟨a, b⟩ p
  simp only [uYProjC1, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.one_apply]
  have hSum :
      (∑ c : Qubit, ∑ d : Qubit, uY sA a * star (uY sA c) * (if b = d then (1 : ℂ) else 0) * K (c, d) p) =
      uY sA a * ∑ c : Qubit, star (uY sA c) * K (c, b) p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single b]
    · simp [mul_assoc]
    · intro d _ hdb; simp [Ne.symm hdb]
    · simp
  rw [hSum, ← h a b p]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Any left-Alice `uY`-locked `4×4` block `K` maps any PSD `ω` to a separable product state
`|uY sA⟩⟨uY sA| ⊗ σ_B`, hence `partialTranspose (K * ω * Kᴴ)` is unconditionally PSD! -/
theorem ppt_of_leftUYLockedA {ω K : CMatrix Path Path} (hω : ω.PosSemidef)
    {sA : Qubit} (hLock : IsLeftUYLockedA K sA) :
    (Classification.partialTranspose (K * ω * Kᴴ)).PosSemidef := by
  let R : CMatrix Path Path := K * ω * Kᴴ
  have hRPos : R.PosSemidef := hω.mul_mul_conjTranspose_same K
  let σB : CMatrix Qubit Qubit := fun b d =>
    ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY sA a1) * R (a1, b) (a2, d) * uY sA a2
  have hProd : R = uYProjC1 sA ⊗ₖ σB := by
    have hProj : (uYProjC1 sA ⊗ₖ (1 : CMatrix Qubit Qubit)) * R *
        (uYProjC1 sA ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ = R := by
      dsimp only [R]
      calc
        (uYProjC1 sA ⊗ₖ (1 : CMatrix Qubit Qubit)) * (K * ω * Kᴴ) *
            (uYProjC1 sA ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ
            = ((uYProjC1 sA ⊗ₖ (1 : CMatrix Qubit Qubit)) * K) * ω *
                ((uYProjC1 sA ⊗ₖ (1 : CMatrix Qubit Qubit)) * K)ᴴ := by
                  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = K * ω * Kᴴ := by rw [hLock]
    rw [← hProj]
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [uYProjC1, σB, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, Matrix.one_apply, star_mul', star_star]
    simp only [Fin.sum_univ_two]
    fin_cases b <;> fin_cases d <;> simp <;> ring
  have hσPos : σB.PosSemidef := by
    let V : CMatrix Path Qubit := fun ⟨a, b⟩ j => if b = j then uY sA a else 0
    have hEq : σB = Vᴴ * R * V := by
      ext b d
      simp only [σB, V, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two]
      fin_cases b <;> fin_cases d <;> simp <;> ring
    rw [hEq]
    exact hRPos.conjTranspose_mul_mul_same V
  have hPT : Classification.partialTranspose R = uYProjC1 sA ⊗ₖ σBᵀ := by
    rw [hProd]
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [Classification.partialTranspose, Matrix.kroneckerMap_apply, Matrix.transpose_apply]
  change (Classification.partialTranspose R).PosSemidef
  rw [hPT]
  exact (Matrix.posSemidef_vecMulVec_self_star (uY sA)).kronecker hσPos.transpose

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Symmetric left-Bob `uY`-locked unconditional PPT return. -/
theorem ppt_of_leftUYLockedB {ω K : CMatrix Path Path} (hω : ω.PosSemidef)
    {sB : Qubit} (hLock : IsLeftUYLockedB K sB) :
    (Classification.partialTranspose (K * ω * Kᴴ)).PosSemidef := by
  let R : CMatrix Path Path := K * ω * Kᴴ
  have hRPos : R.PosSemidef := hω.mul_mul_conjTranspose_same K
  let σA : CMatrix Qubit Qubit := fun a c =>
    ∑ b1 : Qubit, ∑ b2 : Qubit, star (uY sB b1) * R (a, b1) (c, b2) * uY sB b2
  have hProd : R = σA ⊗ₖ uYProjC1 sB := by
    have hProj : ((1 : CMatrix Qubit Qubit) ⊗ₖ uYProjC1 sB) * R *
        ((1 : CMatrix Qubit Qubit) ⊗ₖ uYProjC1 sB)ᴴ = R := by
      dsimp only [R]
      calc
        ((1 : CMatrix Qubit Qubit) ⊗ₖ uYProjC1 sB) * (K * ω * Kᴴ) *
            ((1 : CMatrix Qubit Qubit) ⊗ₖ uYProjC1 sB)ᴴ
            = (((1 : CMatrix Qubit Qubit) ⊗ₖ uYProjC1 sB) * K) * ω *
                (((1 : CMatrix Qubit Qubit) ⊗ₖ uYProjC1 sB) * K)ᴴ := by
                  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = K * ω * Kᴴ := by rw [hLock]
    rw [← hProj]
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [uYProjC1, σA, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, Matrix.one_apply, star_mul', star_star]
    simp only [Fin.sum_univ_two]
    fin_cases a <;> fin_cases c <;> simp <;> ring
  have hσPos : σA.PosSemidef := by
    let V : CMatrix Path Qubit := fun ⟨a, b⟩ j => if a = j then uY sB b else 0
    have hEq : σA = Vᴴ * R * V := by
      ext a c
      simp only [σA, V, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two]
      fin_cases a <;> fin_cases c <;> simp <;> ring
    rw [hEq]
    exact hRPos.conjTranspose_mul_mul_same V
  have hPT : Classification.partialTranspose R = σA ⊗ₖ (uYProjC1 sB)ᵀ := by
    rw [hProd]
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [Classification.partialTranspose, Matrix.kroneckerMap_apply, Matrix.transpose_apply]
  change (Classification.partialTranspose R).PosSemidef
  rw [hPT]
  exact hσPos.kronecker (Matrix.posSemidef_vecMulVec_self_star (uY sB)).transpose

/-- **Cell-1 Structural Invariant (`IsSupp2Locked`):**
Every nonzero block `W_{r, m}` of column `m` is either Alice-`uY`-locked with `HasPure2A ctx r`,
or Bob-`uY`-locked with `HasPure2B ctx r` (matching 4,296/4,296 Phase 0A `suppCard = 2` columns!). -/
def IsSupp2LockedA (ctx : QuantumContext B) (W : JointMat) (m : Bus) : Prop :=
  ∀ r : Bus, mediatorBlock W r m ≠ 0 →
    HasPure2A ctx r ∧ ∃ sA : Qubit, IsLeftUYLockedA (mediatorBlock W r m) sA

def IsSupp2LockedB (ctx : QuantumContext B) (W : JointMat) (m : Bus) : Prop :=
  ∀ r : Bus, mediatorBlock W r m ≠ 0 →
    HasPure2B ctx r ∧ ∃ sB : Qubit, IsLeftUYLockedB (mediatorBlock W r m) sB

def IsSupp2Locked (ctx : QuantumContext B) (W : JointMat) (m : Bus) : Prop :=
  IsSupp2LockedA ctx W m ∨ IsSupp2LockedB ctx W m

lemma isSupp2Locked_swap {ctx : QuantumContext B} {W : JointMat} {m : Bus}
    (h : IsSupp2Locked ctx W m) : IsSupp2Locked ctx.swap (swapWholeMatrix W) m := by
  have hCtx : ctx.swap.swap = ctx := by cases ctx; rfl
  have hBlk (r : Bus) : mediatorBlock (swapWholeMatrix W) r m = swapPathMatrix (mediatorBlock W r m) := by
    ext ⟨a, b⟩ ⟨c, d⟩; rfl
  rcases h with hA | hB
  · refine Or.inr fun r hr => ?_
    have hr' : mediatorBlock W r m ≠ 0 := by
      intro hz; apply hr; rw [hBlk, hz]; ext ⟨a, b⟩ ⟨c, d⟩; rfl
    obtain ⟨hP, sA, hL⟩ := hA r hr'
    refine ⟨by simpa [HasPure2B, hCtx] using hP, sA, ?_⟩
    rw [hBlk, ← isLeftUYLockedA_swap, ChunkR2TypeIIStep1.swapPathMatrix_involutive]
    exact hL
  · refine Or.inl fun r hr => ?_
    have hr' : mediatorBlock W r m ≠ 0 := by
      intro hz; apply hr; rw [hBlk, hz]; ext ⟨a, b⟩ ⟨c, d⟩; rfl
    obtain ⟨hP, sB, hL⟩ := hB r hr'
    refine ⟨hP, sB, ?_⟩
    rw [hBlk, isLeftUYLockedA_swap]
    exact hL

/-- **Unconditional PPT Return from `IsSupp2Locked`:**
Every `IsSupp2Locked ctx W m` column (of any support size) has a PPT summed matter output! -/
theorem ppt_of_isSupp2Locked {ctx : QuantumContext B} {W : JointMat} {m : Bus}
    (hLock : IsSupp2Locked ctx W m) :
    (Classification.partialTranspose (partialTraceRight
      (W * (ctx.ω.matrix ⊗ₖ matUnit m m) * Wᴴ))).PosSemidef := by
  have hEq : partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit m m) * Wᴴ) =
      ∑ r : Bus, mediatorBlock W r m * ctx.ω.matrix * (mediatorBlock W r m)ᴴ := by
    ext p q
    simp only [partialTraceRight, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus),
      mediatorBlock, matUnit]
    simp [mul_ite, ite_and, Finset.sum_ite_eq']
  rw [hEq, Classification.partialTranspose_sum]
  apply Matrix.posSemidef_sum
  intro r _
  by_cases hr : mediatorBlock W r m = 0
  · have hPT0 : Classification.partialTranspose (0 : CMatrix Path Path) = 0 := by ext p q; rfl
    rw [hr, Matrix.zero_mul, Matrix.zero_mul, hPT0]
    exact Matrix.PosSemidef.zero
  · rcases hLock with hA | hB
    · obtain ⟨_, sA, hL⟩ := hA r hr
      exact ppt_of_leftUYLockedA ctx.ω.positive hL
    · obtain ⟨_, sB, hL⟩ := hB r hr
      exact ppt_of_leftUYLockedB ctx.ω.positive hL

omit [Nonempty B] in
/-- Exact 2-element support extraction for `TypeIICell_C1_SUPP2_COL`. -/
theorem exists_pair_of_typeIICell_C1 {W : JointMat} {m : Bus}
    (hC1 : TypeIICell_C1_SUPP2_COL W m) :
    ∃ r1 r2 : Bus, r1 ≠ r2 ∧
      mediatorBlock W r1 m ≠ 0 ∧ mediatorBlock W r2 m ≠ 0 ∧
      (∀ r : Bus, r ≠ r1 → r ≠ r2 → mediatorBlock W r m = 0) := by
  unfold TypeIICell_C1_SUPP2_COL typeIISuppCard at hC1
  rcases Finset.card_eq_two.mp hC1 with ⟨r1, r2, hne, hEq⟩
  have hMem1 : r1 ∈ Finset.univ.filter (fun r : Bus => mediatorBlock W r m ≠ 0) := by
    rw [hEq]; simp
  have hMem2 : r2 ∈ Finset.univ.filter (fun r : Bus => mediatorBlock W r m ≠ 0) := by
    rw [hEq]; simp
  refine ⟨r1, r2, hne, (Finset.mem_filter.mp hMem1).2, (Finset.mem_filter.mp hMem2).2, ?_⟩
  intro r hr1 hr2
  by_contra hnz
  have hMem : r ∈ Finset.univ.filter (fun s : Bus => mediatorBlock W s m ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ r, hnz⟩
  rw [hEq] at hMem
  simp [hr1, hr2] at hMem

omit [Nonempty B] in
theorem typeIICell_C1_of_pair {W : JointMat} {m r1 r2 : Bus}
    (hne : r1 ≠ r2) (h1 : mediatorBlock W r1 m ≠ 0) (h2 : mediatorBlock W r2 m ≠ 0)
    (hOut : ∀ r : Bus, r ≠ r1 → r ≠ r2 → mediatorBlock W r m = 0) :
    TypeIICell_C1_SUPP2_COL W m := by
  unfold TypeIICell_C1_SUPP2_COL typeIISuppCard
  have hEq : Finset.univ.filter (fun r : Bus => mediatorBlock W r m ≠ 0) = {r1, r2} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hnz
      by_contra hnot
      push_neg at hnot
      exact hnz (hOut r hnot.1 hnot.2)
    · rintro (rfl | rfl)
      · exact h1
      · exact h2
  rw [hEq, Finset.card_pair hne]

omit [Nonempty B] in
/-- Base case (`word = []`): identity has `typeIISuppCard 1 m = 1`, hence never lies in Cell 1! -/
theorem not_typeIICell_C1_one (m : Bus) : ¬ TypeIICell_C1_SUPP2_COL (1 : JointMat) m := by
  intro hC1
  obtain ⟨r1, r2, hne, h1, h2, _⟩ := exists_pair_of_typeIICell_C1 hC1
  have hEq1 : r1 = m := by
    by_contra hm
    apply h1
    ext p q; simp [mediatorBlock, hm]
  have hEq2 : r2 = m := by
    by_contra hm
    apply h2
    ext p q; simp [mediatorBlock, hm]
  exact hne (hEq1.trans hEq2.symm)

/-! ### Section 2: Unconditional Discharge of Cases 1 (`MM`), 2 (`PP-same, prev=1`), 3A & 3B (`PP-same, prev=2`) -/

omit [DecidableEq B] [Nonempty B] in
private lemma mediatorBlock_localLiftA_mul (g : SiteMat) (W : JointMat) (r m : Bus) :
    mediatorBlock (localLiftA g * W) r m =
      ∑ k : Bus, ((fun c a => g (c, r) (a, k) : CMatrix Qubit Qubit) ⊗ₖ (1 : CMatrix Qubit Qubit)) *
        mediatorBlock W k m := by
  ext ⟨c, d⟩ ⟨a, b⟩
  simp only [mediatorBlock, Matrix.sum_apply, Matrix.mul_apply,
    Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), localLiftA_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Fin.sum_univ_two]
  fin_cases d <;> simp [mul_comm]

private lemma isLeftUYLockedA_of_yMonomial_mul {U : CMatrix Qubit Qubit} {K : CMatrix Path Path}
    {sA : Qubit} (hYM : IsYMonomial2x2 U) (hLock : IsLeftUYLockedA K sA) :
    ∃ sA' : Qubit, IsLeftUYLockedA ((U ⊗ₖ (1 : CMatrix Qubit Qubit)) * K) sA' := by
  obtain ⟨c0, z0, z1, _, _, h0, h1⟩ := hYM
  have hUvec : ∃ (sA' : Qubit) (z : ℂ), ∀ a, (U.mulVec (uY sA)) a = z * uY sA' a := by
    fin_cases sA
    · exact ⟨c0, z0, h0⟩
    · exact ⟨1 - c0, z1, h1⟩
  obtain ⟨sA', z, hz⟩ := hUvec
  refine ⟨sA', ?_⟩
  have hProj : uYProjC1 sA' * (U * uYProjC1 sA) = U * uYProjC1 sA := by
    ext a c
    have hMul : ∀ x, (U * uYProjC1 sA) x c = z * uY sA' x * star (uY sA c) := fun x => by
      have hEval := hz x
      simp only [Matrix.mulVec, dotProduct] at hEval
      calc
        (U * uYProjC1 sA) x c
            = (∑ j : Qubit, U x j * uY sA j) * star (uY sA c) := by
                simp only [Matrix.mul_apply, uYProjC1, Matrix.vecMulVec_apply, Pi.star_apply,
                  Finset.sum_mul, mul_assoc]
        _ = z * uY sA' x * star (uY sA c) := by rw [hEval]
    calc
      (uYProjC1 sA' * (U * uYProjC1 sA)) a c
          = ∑ j : Qubit, (uY sA' a * star (uY sA' j)) * (z * uY sA' j * star (uY sA c)) := by
              rw [Matrix.mul_apply]
              refine Finset.sum_congr rfl fun j _ => by
                rw [hMul j]; simp only [uYProjC1, Matrix.vecMulVec_apply, Pi.star_apply]
      _ = z * uY sA' a * star (uY sA c) * (∑ j : Qubit, star (uY sA' j) * uY sA' j) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = z * uY sA' a * star (uY sA c) := by rw [uY_ip_self, mul_one]
      _ = (U * uYProjC1 sA) a c := (hMul a).symm
  unfold IsLeftUYLockedA
  calc
    (uYProjC1 sA' ⊗ₖ (1 : CMatrix Qubit Qubit)) * ((U ⊗ₖ (1 : CMatrix Qubit Qubit)) * K)
        = (uYProjC1 sA' ⊗ₖ (1 : CMatrix Qubit Qubit)) *
            ((U ⊗ₖ (1 : CMatrix Qubit Qubit)) * ((uYProjC1 sA ⊗ₖ (1 : CMatrix Qubit Qubit)) * K)) := by
              rw [hLock]
    _ = ((uYProjC1 sA' * (U * uYProjC1 sA)) ⊗ₖ (1 : CMatrix Qubit Qubit)) * K := by
          simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    _ = ((U * uYProjC1 sA) ⊗ₖ (1 : CMatrix Qubit Qubit)) * K := by rw [hProj]
    _ = (U ⊗ₖ (1 : CMatrix Qubit Qubit)) * ((uYProjC1 sA ⊗ₖ (1 : CMatrix Qubit Qubit)) * K) := by
          simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    _ = (U ⊗ₖ (1 : CMatrix Qubit Qubit)) * K := by rw [hLock]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma isLeftUYLockedB_of_alice_left_mul {U : CMatrix Qubit Qubit} {K : CMatrix Path Path}
    {sB : Qubit} (hLock : IsLeftUYLockedB K sB) :
    IsLeftUYLockedB ((U ⊗ₖ (1 : CMatrix Qubit Qubit)) * K) sB := by
  unfold IsLeftUYLockedB at hLock ⊢
  calc
    ((1 : CMatrix Qubit Qubit) ⊗ₖ uYProjC1 sB) * ((U ⊗ₖ (1 : CMatrix Qubit Qubit)) * K)
        = (U ⊗ₖ (1 : CMatrix Qubit Qubit)) * (((1 : CMatrix Qubit Qubit) ⊗ₖ uYProjC1 sB) * K) := by
            simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    _ = (U ⊗ₖ (1 : CMatrix Qubit Qubit)) * K := by rw [hLock]

omit [Fintype B] [Nonempty B] in
private lemma mono_row_of_adj_mono_col {g : SiteMat} {r k : Bus} {U : CMatrix Qubit Qubit}
    (hCol : ∀ a c v, gᴴ (c, v) (a, r) = if v = k then U c a else 0) :
    ∀ a c v, g (c, r) (a, v) = if v = k then Uᴴ c a else 0 := by
  intro a c v
  have h := congrArg star (hCol c a v)
  simpa only [Matrix.conjTranspose_apply, star_star, apply_ite star, star_zero] using h

omit [Nonempty B] in
private lemma mono_col_of_adj_mono_col {g : SiteMat}
    (hgU1 : gᴴ * g = 1) (hgU2 : g * gᴴ = 1) {r k : Bus} {U : CMatrix Qubit Qubit}
    (hCol : ∀ a c v, gᴴ (c, v) (a, r) = if v = k then U c a else 0) :
    ∀ a c v, g (c, v) (a, k) = if v = r then Uᴴ c a else 0 := by
  have hRow := mono_row_of_adj_mono_col hCol
  have hU1 : Uᴴ * U = 1 := by
    ext a c
    have h := congrFun (congrFun hgU2 (a, r)) (c, r)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Bus),
      Matrix.one_apply, Prod.mk.injEq, and_true] at h
    rw [Finset.sum_comm] at h
    rw [Finset.sum_eq_single k] at h
    · simpa [hRow, hCol, Matrix.mul_apply] using h
    · intro v _ hv; simp [hRow, hv]
    · simp
  intro a c v
  by_cases hv : v = r
  · subst hv; simpa using hRow a c k
  · simp only [if_neg hv]
    have hDiag := congrFun (congrFun hgU1 (a, k)) (a, k)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Bus),
      Matrix.one_apply, ↓reduceIte] at hDiag
    have hSplit :
        (∑ x : Bus, ∑ y : Qubit, star (g (y, x) (a, k)) * g (y, x) (a, k)) = 1 := by
      rw [Finset.sum_comm] at hDiag; exact hDiag
    have hAtR : (∑ y : Qubit, star (g (y, r) (a, k)) * g (y, r) (a, k)) = 1 := by
      have hU2 : U * Uᴴ = 1 := mul_eq_one_comm.mp hU1
      have h1 := congrFun (congrFun hU2 a) a
      simpa [hRow, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm] using h1
    have hRestZero :
        (∑ x ∈ Finset.univ.erase r, ∑ y : Qubit, star (g (y, x) (a, k)) * g (y, x) (a, k)) = 0 := by
      have hAdd := Finset.add_sum_erase Finset.univ
        (fun x : Bus => ∑ y : Qubit, star (g (y, x) (a, k)) * g (y, x) (a, k)) (Finset.mem_univ r)
      dsimp only at hAdd
      rw [hAtR, hSplit] at hAdd
      linear_combination hAdd
    have hRe := congrArg Complex.re hRestZero
    rw [Complex.re_sum, Complex.zero_re] at hRe
    have hTermNN : ∀ (z : ℂ), 0 ≤ (star z * z).re := fun z => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
      simpa using Complex.normSq_nonneg z
    have hNonneg : ∀ x ∈ Finset.univ.erase r,
        0 ≤ (∑ y : Qubit, star (g (y, x) (a, k)) * g (y, x) (a, k)).re := by
      intro x _
      rw [Complex.re_sum]
      exact Finset.sum_nonneg fun y _ => hTermNN _
    have hvZero := (Finset.sum_eq_zero_iff_of_nonneg hNonneg).mp hRe v
      (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩)
    rw [Complex.re_sum] at hvZero
    have hcZero : (star (g (c, v) (a, k)) * g (c, v) (a, k)).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hTermNN _).mp hvZero c (Finset.mem_univ c)
    rw [mul_comm, Complex.star_def, Complex.mul_conj] at hcZero
    have hNorm : Complex.normSq (g (c, v) (a, k)) = 0 := by simpa using hcZero
    exact Complex.normSq_eq_zero.mp hNorm

/-- **CASE 1 (`MM`) UNCONDITIONAL DISCHARGE:**
If `V = localLiftA g * W` lies in Cell 1 (`{r1, r2}`) and BOTH `r1, r2` are Mono columns of `gᴴ`,
then `W` ALSO lies in Cell 1 AND `IsSupp2Locked ctx W m → IsSupp2Locked ctx V m`! -/
theorem isSupp2Locked_stepA_mono_mono
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    {g : SiteMat} (hg : localLiftA g ∈ ctx.G)
    {W : JointMat} {m r1 r2 : Bus} (hr12 : r1 ≠ r2)
    (hV1 : mediatorBlock (localLiftA g * W) r1 m ≠ 0)
    (hV2 : mediatorBlock (localLiftA g * W) r2 m ≠ 0)
    (hVOut : ∀ r : Bus, r ≠ r1 → r ≠ r2 → mediatorBlock (localLiftA g * W) r m = 0)
    (hMono1 : ∃ (k1 : Bus) (U1 : CMatrix Qubit Qubit), U1ᴴ * U1 = 1 ∧ U1 * U1ᴴ = 1 ∧
      ∀ a c v, gᴴ (c, v) (a, r1) = if v = k1 then U1 c a else 0)
    (hMono2 : ∃ (k2 : Bus) (U2 : CMatrix Qubit Qubit), U2ᴴ * U2 = 1 ∧ U2 * U2ᴴ = 1 ∧
      ∀ a c v, gᴴ (c, v) (a, r2) = if v = k2 then U2 c a else 0) :
    TypeIICell_C1_SUPP2_COL W m ∧
      (IsSupp2Locked ctx W m → IsSupp2Locked ctx (localLiftA g * W) m) := by
  have hgU := localLiftA_unitary g (ctx.hG_unit _ hg).1
  have hgU1 : gᴴ * g = 1 := hgU.2
  have hgU2 : g * gᴴ = 1 := hgU.1
  obtain ⟨k1, U1, hU1L, hU1R, hCol1⟩ := hMono1
  obtain ⟨k2, U2, hU2L, hU2R, hCol2⟩ := hMono2
  have hRow1 := mono_row_of_adj_mono_col hCol1
  have hRow2 := mono_row_of_adj_mono_col hCol2
  have hGCol1 := mono_col_of_adj_mono_col hgU1 hgU2 hCol1
  have hGCol2 := mono_col_of_adj_mono_col hgU1 hgU2 hCol2
  have hk12 : k1 ≠ k2 := by
    intro hEq
    subst hEq
    have hU1_raw : ∀ a c, U1 a c = 0 := fun a c => by
      have ha := hGCol1 a c r1
      have hb := hGCol2 a c r1
      simp only [if_neg hr12] at ha hb
      have hStar : star (U1 a c) = 0 := by simpa [Matrix.conjTranspose_apply] using ha.symm.trans hb
      exact star_eq_zero.mp hStar
    have hUnit := congrFun (congrFun hU1L 0) 0
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hU1_raw] at hUnit
  have hBlk1 : mediatorBlock (localLiftA g * W) r1 m =
      (U1ᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) * mediatorBlock W k1 m := by
    rw [mediatorBlock_localLiftA_mul, Finset.sum_eq_single k1]
    · congr 1; ext ⟨c, d⟩ ⟨a, b⟩; simp [hRow1, Matrix.kroneckerMap_apply]
    · intro k _ hk
      have hZ : ((fun c a => g (c, r1) (a, k) : CMatrix Qubit Qubit) ⊗ₖ (1 : CMatrix Qubit Qubit)) = 0 := by
        ext ⟨c, d⟩ ⟨a, b⟩; simp [Matrix.kroneckerMap_apply, hRow1, hk]
      rw [hZ, Matrix.zero_mul]
    · simp
  have hBlk2 : mediatorBlock (localLiftA g * W) r2 m =
      (U2ᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) * mediatorBlock W k2 m := by
    rw [mediatorBlock_localLiftA_mul, Finset.sum_eq_single k2]
    · congr 1; ext ⟨c, d⟩ ⟨a, b⟩; simp [hRow2, Matrix.kroneckerMap_apply]
    · intro k _ hk
      have hZ : ((fun c a => g (c, r2) (a, k) : CMatrix Qubit Qubit) ⊗ₖ (1 : CMatrix Qubit Qubit)) = 0 := by
        ext ⟨c, d⟩ ⟨a, b⟩; simp [Matrix.kroneckerMap_apply, hRow2, hk]
      rw [hZ, Matrix.zero_mul]
    · simp
  have hW1 : mediatorBlock W k1 m ≠ 0 := by
    intro hz; apply hV1; rw [hBlk1, hz, Matrix.mul_zero]
  have hW2 : mediatorBlock W k2 m ≠ 0 := by
    intro hz; apply hV2; rw [hBlk2, hz, Matrix.mul_zero]
  have hWBack : W = localLiftA gᴴ * (localLiftA g * W) := by
    rw [← Matrix.mul_assoc, HeadlineShadowGQuantumB1.localLiftA_conjTranspose,
      (ctx.hG_unit _ hg).1, Matrix.one_mul]
  have hWOut : ∀ k : Bus, k ≠ k1 → k ≠ k2 → mediatorBlock W k m = 0 := by
    intro k hk1 hk2
    rw [hWBack, mediatorBlock_localLiftA_mul]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases h1 : r = r1
    · rw [h1]
      have hZ : ((fun c a => gᴴ (c, k) (a, r1) : CMatrix Qubit Qubit) ⊗ₖ (1 : CMatrix Qubit Qubit)) = 0 := by
        ext ⟨c, d⟩ ⟨a, b⟩; simp [Matrix.kroneckerMap_apply, hRow1, hk1]
      rw [hZ, Matrix.zero_mul]
    · by_cases h2 : r = r2
      · rw [h2]
        have hZ : ((fun c a => gᴴ (c, k) (a, r2) : CMatrix Qubit Qubit) ⊗ₖ (1 : CMatrix Qubit Qubit)) = 0 := by
          ext ⟨c, d⟩ ⟨a, b⟩; simp [Matrix.kroneckerMap_apply, hRow2, hk2]
        rw [hZ, Matrix.zero_mul]
      · rw [hVOut r h1 h2, Matrix.mul_zero]
  refine ⟨typeIICell_C1_of_pair hk12 hW1 hW2 hWOut, ?_⟩
  intro hLock
  have hU1H_L : (U1ᴴ)ᴴ * U1ᴴ = 1 := by simpa using hU1R
  have hU1H_R : U1ᴴ * (U1ᴴ)ᴴ = 1 := by simpa using hU1L
  have hU2H_L : (U2ᴴ)ᴴ * U2ᴴ = 1 := by simpa using hU2R
  have hU2H_R : U2ᴴ * (U2ᴴ)ᴴ = 1 := by simpa using hU2L
  rcases hLock with hLA | hLB
  · refine Or.inl fun r hr => ?_
    have hr12' : r = r1 ∨ r = r2 := by
      by_contra hnot; push_neg at hnot; exact hr (hVOut r hnot.1 hnot.2)
    rcases hr12' with rfl | rfl
    · obtain ⟨hP1, sA1, hL1⟩ := hLA k1 hW1
      have hPureYM := hasPure2A_iff_and_yMonomial_monoA data hg hU1H_L hU1H_R hGCol1
      refine ⟨hPureYM.1.mp hP1, ?_⟩
      rw [hBlk1]
      exact isLeftUYLockedA_of_yMonomial_mul (hPureYM.2 hP1) hL1
    · obtain ⟨hP2, sA2, hL2⟩ := hLA k2 hW2
      have hPureYM := hasPure2A_iff_and_yMonomial_monoA data hg hU2H_L hU2H_R hGCol2
      refine ⟨hPureYM.1.mp hP2, ?_⟩
      rw [hBlk2]
      exact isLeftUYLockedA_of_yMonomial_mul (hPureYM.2 hP2) hL2
  · refine Or.inr fun r hr => ?_
    have hr12' : r = r1 ∨ r = r2 := by
      by_contra hnot; push_neg at hnot; exact hr (hVOut r hnot.1 hnot.2)
    have hgSwap : localLiftB g ∈ ctx.swap.G := by
      change swapWholeMatrix (localLiftB g) ∈ ctx.G
      rwa [localLiftB_swap]
    rcases hr12' with rfl | rfl
    · obtain ⟨hP1, sB1, hL1⟩ := hLB k1 hW1
      have hPureB := typeII_hasPure2A_iff_of_siteB_mono data.swap hgSwap hU1H_L hU1H_R hGCol1
      refine ⟨hPureB.mp hP1, sB1, ?_⟩
      rw [hBlk1]
      exact isLeftUYLockedB_of_alice_left_mul hL1
    · obtain ⟨hP2, sB2, hL2⟩ := hLB k2 hW2
      have hPureB := typeII_hasPure2A_iff_of_siteB_mono data.swap hgSwap hU2H_L hU2H_R hGCol2
      refine ⟨hPureB.mp hP2, sB2, ?_⟩
      rw [hBlk2]
      exact isLeftUYLockedB_of_alice_left_mul hL2

/-- **CASE 2 (`PP-same, prev = 1`) UNCONDITIONAL DISCHARGE:**
If `V = localLiftA g * W` lies in Cell 1 (`{r1, r2}`) and `r1, r2` are paired with EACH OTHER in
`g` (`{k1, k2} → {r1, r2}`) while `W` is sole on `{k1, k2}` (one of `W_{k1,m}, W_{k2,m}` is 0),
then `IsSupp2Locked ctx V m` holds **UNCONDITIONALLY** (zero IH needed)! -/
theorem isSupp2Locked_stepA_pairSame_prevSole
    {ctx : QuantumContext B}
    {g : SiteMat} (hg : localLiftA g ∈ ctx.G)
    {W : JointMat} {m r1 r2 k1 k2 : Bus}
    {sA tA : Qubit} {z00 z10 z01 z11 : ℂ}
    (hk12 : k2 ≠ k1) (hr12 : r1 ≠ r2)
    (hz00 : ‖z00‖ = 1) (hz10 : ‖z10‖ = 1) (hz01 : ‖z01‖ = 1) (hz11 : ‖z11‖ = 1)
    (hOrth : z00 * star z01 + z10 * star z11 = 0)
    (hg1 : ∀ a c v, g (c, v) (a, k1) =
      uY sA c * (if v = r1 then z00 * star (uY tA a)
                 else if v = r2 then z10 * star (uY (1 - tA) a) else 0))
    (hg2 : ∀ a c v, g (c, v) (a, k2) =
      uY (1 - sA) c * (if v = r1 then z01 * star (uY tA a)
                       else if v = r2 then z11 * star (uY (1 - tA) a) else 0))
    (hRow1 : ∀ a c v, g (c, r1) (a, v) ≠ 0 → v = k1 ∨ v = k2)
    (hRow2 : ∀ a c v, g (c, r2) (a, v) ≠ 0 → v = k1 ∨ v = k2)
    (hVOut : ∀ r : Bus, r ≠ r1 → r ≠ r2 → mediatorBlock (localLiftA g * W) r m = 0)
    (hOneZero : mediatorBlock W k1 m = 0 ∨ mediatorBlock W k2 m = 0) :
    IsSupp2Locked ctx (localLiftA g * W) m := by
  have hPure := pure2APair_of_isTypeIIPairCol_outputs hg hk12 hr12 hz00 hz10 hz01 hz11 hOrth
    hg1 hg2 hRow1 hRow2
  have hP1 : HasPure2A ctx r1 := pure2APair_hasPure2A_left hPure
  have hP2 : HasPure2A ctx r2 := pure2APair_hasPure2A_right hPure
  have hLockSingle (r k : Bus) (sOut : Qubit) (f : Qubit → ℂ)
      (hOtherZero : ∀ v : Bus, v ≠ k → (∀ a c, g (c, r) (a, v) = 0) ∨ mediatorBlock W v m = 0)
      (hEntry : ∀ a c, g (c, r) (a, k) = uY sOut c * f a) :
      IsLeftUYLockedA (mediatorBlock (localLiftA g * W) r m) sOut := by
    have hBlk : mediatorBlock (localLiftA g * W) r m =
        (Matrix.vecMulVec (uY sOut) f ⊗ₖ (1 : CMatrix Qubit Qubit)) * mediatorBlock W k m := by
      rw [mediatorBlock_localLiftA_mul, Finset.sum_eq_single k]
      · congr 1
        ext ⟨c, d⟩ ⟨a, b⟩
        simp [Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, hEntry]
      · intro v _ hvk
        rcases hOtherZero v hvk with hG0 | hW0
        · have hM0 : ((fun c a => g (c, r) (a, v) : CMatrix Qubit Qubit) ⊗ₖ
              (1 : CMatrix Qubit Qubit)) = 0 := by
            ext ⟨c, d⟩ ⟨a, b⟩; simp [Matrix.kroneckerMap_apply, hG0]
          rw [hM0, Matrix.zero_mul]
        · rw [hW0, Matrix.mul_zero]
      · simp
    rw [hBlk]
    unfold IsLeftUYLockedA
    rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    congr 1
    congr 1
    ext c a
    simp only [Matrix.mul_apply, uYProjC1, Matrix.vecMulVec_apply, Pi.star_apply]
    calc
      (∑ j : Qubit, (uY sOut c * star (uY sOut j)) * (uY sOut j * f a))
          = uY sOut c * f a * (∑ j : Qubit, star (uY sOut j) * uY sOut j) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = uY sOut c * f a := by rw [uY_ip_self, mul_one]
  refine Or.inl fun r hr => ?_
  have hr12' : r = r1 ∨ r = r2 := by
    by_contra hnot; push_neg at hnot; exact hr (hVOut r hnot.1 hnot.2)
  rcases hOneZero with hW1 | hW2
  · -- Only k2 can be nonzero
    rcases hr12' with hEq | hEq
    · rw [hEq]
      refine ⟨hP1, 1 - sA, hLockSingle r1 k2 (1 - sA) (fun a => z01 * star (uY tA a)) ?_ ?_⟩
      · intro v hvk2
        by_cases hvk1 : v = k1
        · subst hvk1; exact Or.inr hW1
        · refine Or.inl fun a c => ?_
          by_contra hnz
          exact (hRow1 a c v hnz).elim hvk1 hvk2
      · intro a c; simp [hg2]
    · rw [hEq]
      refine ⟨hP2, 1 - sA, hLockSingle r2 k2 (1 - sA) (fun a => z11 * star (uY (1 - tA) a)) ?_ ?_⟩
      · intro v hvk2
        by_cases hvk1 : v = k1
        · subst hvk1; exact Or.inr hW1
        · refine Or.inl fun a c => ?_
          by_contra hnz
          exact (hRow2 a c v hnz).elim hvk1 hvk2
      · intro a c; simp [hg2, hr12.symm]
  · -- Only k1 can be nonzero
    rcases hr12' with hEq | hEq
    · rw [hEq]
      refine ⟨hP1, sA, hLockSingle r1 k1 sA (fun a => z00 * star (uY tA a)) ?_ ?_⟩
      · intro v hvk1
        by_cases hvk2 : v = k2
        · subst hvk2; exact Or.inr hW2
        · refine Or.inl fun a c => ?_
          by_contra hnz
          exact (hRow1 a c v hnz).elim hvk1 hvk2
      · intro a c; simp [hg1]
    · rw [hEq]
      refine ⟨hP2, sA, hLockSingle r2 k1 sA (fun a => z10 * star (uY (1 - tA) a)) ?_ ?_⟩
      · intro v hvk1
        by_cases hvk2 : v = k2
        · subst hvk2; exact Or.inr hW2
        · refine Or.inl fun a c => ?_
          by_contra hnz
          exact (hRow2 a c v hnz).elim hvk1 hvk2
      · intro a c; simp [hg1, hr12.symm]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma yArm_mul_leftUYLockedA_opp {sOut t sA : Qubit} {z : ℂ} {K : CMatrix Path Path}
    (hOpp : sA = 1 - t) (hLock : IsLeftUYLockedA K sA) :
    (Matrix.vecMulVec (uY sOut) (fun a => z * star (uY t a)) ⊗ₖ (1 : CMatrix Qubit Qubit)) * K = 0 := by
  rw [← hLock, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hM0 : Matrix.vecMulVec (uY sOut) (fun a => z * star (uY t a)) * uYProjC1 sA = 0 := by
    ext c a
    simp only [Matrix.mul_apply, uYProjC1, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.zero_apply]
    calc
      (∑ j : Qubit, (uY sOut c * (z * star (uY t j))) * (uY sA j * star (uY sA a)))
          = uY sOut c * z * star (uY sA a) * (∑ j : Qubit, star (uY t j) * uY sA j) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = uY sOut c * z * star (uY sA a) * 0 := by
              congr 1
              subst hOpp
              have h1 : 1 - (1 - t) = t := by fin_cases t <;> decide
              simpa [h1] using uY_ip_opp (1 - t)
      _ = 0 := mul_zero _
  rw [hM0, Matrix.zero_kronecker, Matrix.zero_mul]

/-- **CASE 3A (`PP-same, prev = 2`, Alice-locked) UNCONDITIONAL DISCHARGE:**
If `V = localLiftA g * W` lies in Cell 1 (`{r1, r2}`), `r1, r2` are paired with EACH OTHER in `g`
(`{k1, k2} → {r1, r2}`), and `W` satisfies `IsSupp2LockedA ctx W m` (both `W_{k1, m}, W_{k2, m}`
Alice-`uY`-locked), then `IsSupp2Locked ctx V m` holds **UNCONDITIONALLY**!
(Equal Alice rays force `V_{r1,m} = 0` or `V_{r2,m} = 0`, contradicting Cell 1; opposite Alice
rays leave a single rank-1 `uY`-locked term on each of `r1` and `r2`!) -/
theorem isSupp2Locked_stepA_pairSame_prevAliceLocked
    {ctx : QuantumContext B}
    {g : SiteMat} (hg : localLiftA g ∈ ctx.G)
    {W : JointMat} {m r1 r2 k1 k2 : Bus}
    {sA tA : Qubit} {z00 z10 z01 z11 : ℂ}
    (hk12 : k2 ≠ k1) (hr12 : r1 ≠ r2)
    (hz00 : ‖z00‖ = 1) (hz10 : ‖z10‖ = 1) (hz01 : ‖z01‖ = 1) (hz11 : ‖z11‖ = 1)
    (hOrth : z00 * star z01 + z10 * star z11 = 0)
    (hg1 : ∀ a c v, g (c, v) (a, k1) =
      uY sA c * (if v = r1 then z00 * star (uY tA a)
                 else if v = r2 then z10 * star (uY (1 - tA) a) else 0))
    (hg2 : ∀ a c v, g (c, v) (a, k2) =
      uY (1 - sA) c * (if v = r1 then z01 * star (uY tA a)
                       else if v = r2 then z11 * star (uY (1 - tA) a) else 0))
    (hRow1 : ∀ a c v, g (c, r1) (a, v) ≠ 0 → v = k1 ∨ v = k2)
    (hRow2 : ∀ a c v, g (c, r2) (a, v) ≠ 0 → v = k1 ∨ v = k2)
    (hV1 : mediatorBlock (localLiftA g * W) r1 m ≠ 0)
    (hV2 : mediatorBlock (localLiftA g * W) r2 m ≠ 0)
    (hVOut : ∀ r : Bus, r ≠ r1 → r ≠ r2 → mediatorBlock (localLiftA g * W) r m = 0)
    (hW1 : mediatorBlock W k1 m ≠ 0) (hW2 : mediatorBlock W k2 m ≠ 0)
    (hLockW : IsSupp2LockedA ctx W m) :
    IsSupp2Locked ctx (localLiftA g * W) m := by
  have hPure := pure2APair_of_isTypeIIPairCol_outputs hg hk12 hr12 hz00 hz10 hz01 hz11 hOrth
    hg1 hg2 hRow1 hRow2
  have hP1 : HasPure2A ctx r1 := pure2APair_hasPure2A_left hPure
  have hP2 : HasPure2A ctx r2 := pure2APair_hasPure2A_right hPure
  obtain ⟨_, s1, hL1⟩ := hLockW k1 hW1
  obtain ⟨_, s2, hL2⟩ := hLockW k2 hW2
  have hSumRow (r : Bus) (hRow : ∀ a c v, g (c, r) (a, v) ≠ 0 → v = k1 ∨ v = k2)
      (f1 f2 : Qubit → ℂ)
      (hE1 : ∀ a c, g (c, r) (a, k1) = uY sA c * f1 a)
      (hE2 : ∀ a c, g (c, r) (a, k2) = uY (1 - sA) c * f2 a) :
      mediatorBlock (localLiftA g * W) r m =
        (Matrix.vecMulVec (uY sA) f1 ⊗ₖ (1 : CMatrix Qubit Qubit)) * mediatorBlock W k1 m +
        (Matrix.vecMulVec (uY (1 - sA)) f2 ⊗ₖ (1 : CMatrix Qubit Qubit)) * mediatorBlock W k2 m := by
    rw [mediatorBlock_localLiftA_mul]
    have hSub : ∀ v : Bus, v ≠ k1 → v ≠ k2 →
        ((fun c a => g (c, r) (a, v) : CMatrix Qubit Qubit) ⊗ₖ (1 : CMatrix Qubit Qubit)) *
          mediatorBlock W v m = 0 := by
      intro v hv1 hv2
      have hG0 : ∀ a c, g (c, r) (a, v) = 0 := fun a c => by
        by_contra hnz; exact (hRow a c v hnz).elim hv1 hv2
      have hM0 : ((fun c a => g (c, r) (a, v) : CMatrix Qubit Qubit) ⊗ₖ
          (1 : CMatrix Qubit Qubit)) = 0 := by
        ext ⟨c, d⟩ ⟨a, b⟩; simp [Matrix.kroneckerMap_apply, hG0]
      rw [hM0, Matrix.zero_mul]
    rw [Finset.sum_eq_add k1 k2 hk12.symm]
    · congr 1
      · congr 1; ext ⟨c, d⟩ ⟨a, b⟩; simp [Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, hE1]
      · congr 1; ext ⟨c, d⟩ ⟨a, b⟩; simp [Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, hE2]
    · intro v _ hv; exact hSub v hv.1 hv.2
    · intro h; exact (h (Finset.mem_univ k1)).elim
    · intro h; exact (h (Finset.mem_univ k2)).elim
  have hVr1 := hSumRow r1 hRow1 (fun a => z00 * star (uY tA a)) (fun a => z01 * star (uY tA a))
    (fun a c => by simp [hg1]) (fun a c => by simp [hg2])
  have hVr2 := hSumRow r2 hRow2 (fun a => z10 * star (uY (1 - tA) a)) (fun a => z11 * star (uY (1 - tA) a))
    (fun a c => by simp [hg1, hr12.symm]) (fun a c => by simp [hg2, hr12.symm])
  have hLeftLock (sOut : Qubit) (f : Qubit → ℂ) (K : CMatrix Path Path) :
      IsLeftUYLockedA ((Matrix.vecMulVec (uY sOut) f ⊗ₖ (1 : CMatrix Qubit Qubit)) * K) sOut := by
    unfold IsLeftUYLockedA
    rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    congr 1; congr 1
    ext c a
    simp only [Matrix.mul_apply, uYProjC1, Matrix.vecMulVec_apply, Pi.star_apply]
    calc
      (∑ j : Qubit, (uY sOut c * star (uY sOut j)) * (uY sOut j * f a))
          = uY sOut c * f a * (∑ j : Qubit, star (uY sOut j) * uY sOut j) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = uY sOut c * f a := by rw [uY_ip_self, mul_one]
  have hs1 : s1 = tA ∨ s1 = 1 - tA := by fin_cases s1 <;> fin_cases tA <;> decide
  have hs2 : s2 = tA ∨ s2 = 1 - tA := by fin_cases s2 <;> fin_cases tA <;> decide
  have h1t : 1 - (1 - tA) = tA := by fin_cases tA <;> decide
  rcases hs1 with h1eq | h1opp <;> rcases hs2 with h2eq | h2opp
  · -- s1 = tA, s2 = tA => V_{r2, m} = 0, contradiction!
    exfalso; apply hV2
    rw [hVr2, yArm_mul_leftUYLockedA_opp (by rw [h1t]; exact h1eq) hL1,
      yArm_mul_leftUYLockedA_opp (by rw [h1t]; exact h2eq) hL2, add_zero]
  · -- s1 = tA, s2 = 1 - tA => r1 keeps k1 (sA), r2 keeps k2 (1 - sA)!
    refine Or.inl fun r hr => ?_
    have hr12' : r = r1 ∨ r = r2 := by
      by_contra hnot; push_neg at hnot; exact hr (hVOut r hnot.1 hnot.2)
    rcases hr12' with rfl | rfl
    · refine ⟨hP1, sA, ?_⟩
      rw [hVr1, yArm_mul_leftUYLockedA_opp h2opp hL2, add_zero]
      exact hLeftLock sA _ _
    · refine ⟨hP2, 1 - sA, ?_⟩
      rw [hVr2, yArm_mul_leftUYLockedA_opp (by rw [h1t]; exact h1eq) hL1, zero_add]
      exact hLeftLock (1 - sA) _ _
  · -- s1 = 1 - tA, s2 = tA => r1 keeps k2 (1 - sA), r2 keeps k1 (sA)!
    refine Or.inl fun r hr => ?_
    have hr12' : r = r1 ∨ r = r2 := by
      by_contra hnot; push_neg at hnot; exact hr (hVOut r hnot.1 hnot.2)
    rcases hr12' with rfl | rfl
    · refine ⟨hP1, 1 - sA, ?_⟩
      rw [hVr1, yArm_mul_leftUYLockedA_opp h1opp hL1, zero_add]
      exact hLeftLock (1 - sA) _ _
    · refine ⟨hP2, sA, ?_⟩
      rw [hVr2, yArm_mul_leftUYLockedA_opp (by rw [h1t]; exact h2eq) hL2, add_zero]
      exact hLeftLock sA _ _
  · -- s1 = 1 - tA, s2 = 1 - tA => V_{r1, m} = 0, contradiction!
    exfalso; apply hV1
    rw [hVr1, yArm_mul_leftUYLockedA_opp h1opp hL1, yArm_mul_leftUYLockedA_opp h2opp hL2, add_zero]

/-- **CASE 3B (`PP-same, prev = 2`, shared Bob ray) UNCONDITIONAL DISCHARGE:**
If `V = localLiftA g * W` lies in Cell 1 (`{r1, r2}`), `r1, r2` are paired with EACH OTHER in `g`
(`{k1, k2} → {r1, r2}`), and BOTH `W_{k1, m}` and `W_{k2, m}` share the same Bob `uY` ray `sB`,
then BOTH `V_{r1, m}` and `V_{r2, m}` stay Bob-`uY`-locked to `sB` (hence PPT unconditionally)! -/
theorem ppt_stepA_pairSame_prevBobSameRay
    {ctx : QuantumContext B}
    {g : SiteMat}
    {W : JointMat} {m r1 r2 k1 k2 : Bus} {sB : Qubit}
    (hRow1 : ∀ a c v, g (c, r1) (a, v) ≠ 0 → v = k1 ∨ v = k2)
    (hRow2 : ∀ a c v, g (c, r2) (a, v) ≠ 0 → v = k1 ∨ v = k2)
    (hVOut : ∀ r : Bus, r ≠ r1 → r ≠ r2 → mediatorBlock (localLiftA g * W) r m = 0)
    (hLB1 : IsLeftUYLockedB (mediatorBlock W k1 m) sB)
    (hLB2 : IsLeftUYLockedB (mediatorBlock W k2 m) sB) :
    (Classification.partialTranspose (partialTraceRight
      ((localLiftA g * W) * (ctx.ω.matrix ⊗ₖ matUnit m m) * (localLiftA g * W)ᴴ))).PosSemidef := by
  have hRowLock (r : Bus) (hRow : ∀ a c v, g (c, r) (a, v) ≠ 0 → v = k1 ∨ v = k2) :
      IsLeftUYLockedB (mediatorBlock (localLiftA g * W) r m) sB := by
    unfold IsLeftUYLockedB
    rw [mediatorBlock_localLiftA_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv1 : v = k1
    · subst hv1; exact isLeftUYLockedB_of_alice_left_mul hLB1
    · by_cases hv2 : v = k2
      · subst hv2; exact isLeftUYLockedB_of_alice_left_mul hLB2
      · have hG0 : ∀ a c, g (c, r) (a, v) = 0 := fun a c => by
          by_contra hnz; exact (hRow a c v hnz).elim hv1 hv2
        have hM0 : ((fun c a => g (c, r) (a, v) : CMatrix Qubit Qubit) ⊗ₖ
            (1 : CMatrix Qubit Qubit)) = 0 := by
          ext ⟨c, d⟩ ⟨a, b⟩; simp [Matrix.kroneckerMap_apply, hG0]
        simp [hM0]
  have hEq : partialTraceRight
      ((localLiftA g * W) * (ctx.ω.matrix ⊗ₖ matUnit m m) * (localLiftA g * W)ᴴ) =
      ∑ r : Bus, mediatorBlock (localLiftA g * W) r m * ctx.ω.matrix *
        (mediatorBlock (localLiftA g * W) r m)ᴴ := by
    ext p q
    simp only [partialTraceRight, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus),
      mediatorBlock, matUnit]
    simp [mul_ite, ite_and, Finset.sum_ite_eq']
  rw [hEq, Classification.partialTranspose_sum]
  apply Matrix.posSemidef_sum
  intro r _
  by_cases h1 : r = r1
  · rw [h1]; exact ppt_of_leftUYLockedB ctx.ω.positive (hRowLock r1 hRow1)
  · by_cases h2 : r = r2
    · rw [h2]; exact ppt_of_leftUYLockedB ctx.ω.positive (hRowLock r2 hRow2)
    · have hPT0 : Classification.partialTranspose (0 : CMatrix Path Path) = 0 := by ext p q; rfl
      rw [hVOut r h1 h2, Matrix.zero_mul, Matrix.zero_mul, hPT0]
      exact Matrix.PosSemidef.zero

/-! ### Section 3: Unconditional Case-4 (`PM / PP-diff`) Single-Block Remerge Trace Obstruction Law -/

/-- **UNCONDITIONAL CASE-4 SINGLE-BLOCK REMERGE TRACE LAW:**
Whenever `V ∈ ctx.G`, `localLiftA g ∈ ctx.G`, `g` has an Alice pair `{k, j} → {r1, s1}` (`k ≠ j`,
`r1 ≠ s1`), AND the partner row `s1` vanishes on column `m` (`mediatorBlock V s1 m = 0` — which
holds in EVERY Case-4 `PM` and `PP-diff` re-entry from `suppCard ∈ {2, 3, 4}` into Cell 1!),
adjoint population B1 on `Lᴴ * V ∈ ctx.G` forces:
`tr(V_{r1, m}ᴴ * (|uY a⟩⟨uY (1-a)| ⊗ reducedB ω) * V_{r1, m}) = 0`!
This unconditionally rules out computational-parity projectors `P_ev` (for which the trace is
`(dB0 - dB1)/2 ≠ 0` by `data.hdBne`)! -/
theorem case4_remerge_single_block_trace_zero
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    {V : JointMat} (hV : V ∈ ctx.G)
    {g : SiteMat} (hg : localLiftA g ∈ ctx.G)
    {m r1 s1 k j : Bus} {a t : Qubit} {z0 z1 w0 w1 : ℂ}
    (hkj : j ≠ k) (hrs : r1 ≠ s1)
    (hz0 : ‖z0‖ = 1) (hw0 : ‖w0‖ = 1)
    (hgk : ∀ i c v, g (c, v) (i, k) =
      uY a c * (if v = r1 then z0 * star (uY t i)
                else if v = s1 then z1 * star (uY (1 - t) i) else 0))
    (hgj : ∀ i c v, g (c, v) (i, j) =
      uY (1 - a) c * (if v = r1 then w0 * star (uY t i)
                      else if v = s1 then w1 * star (uY (1 - t) i) else 0))
    (hEmpty : mediatorBlock V s1 m = 0) :
    ((mediatorBlock V r1 m)ᴴ *
      (Matrix.vecMulVec (uY a) (star (uY (1 - a))) ⊗ₖ reducedB ctx.ω.matrix) *
      mediatorBlock V r1 m).trace = 0 := by
  let L := localLiftA g
  have hLH : Lᴴ ∈ ctx.G := ctx.hG_adj _ hg
  have hW : Lᴴ * V ∈ ctx.G := ctx.hG_mul _ hLH _ hV
  -- Adjoint population B1 on `Lᴴ * V` for distinct rows `k ≠ j` at column `m`:
  have hPop := typeII_adjoint_pop_block_zero data hW hkj.symm m
  have hAdjBlock (u : Bus) (hOut : ∀ v, v ≠ r1 → v ≠ s1 → ∀ i c, g (c, v) (i, u) = 0) :
      mediatorBlock (Lᴴ * V) u m = (mediatorBlock L r1 u)ᴴ * mediatorBlock V r1 m := by
    have hMul : mediatorBlock (Lᴴ * V) u m =
        ∑ v : Bus, (mediatorBlock L v u)ᴴ * mediatorBlock V v m := by
      ext p q
      simp only [mediatorBlock, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus)]
      rw [Finset.sum_comm]
    rw [hMul, Finset.sum_eq_single r1]
    · intro v _ hv
      by_cases hvs : v = s1
      · subst hvs; rw [hEmpty, Matrix.mul_zero]
      · have hL0 : mediatorBlock L v u = 0 := by
          ext ⟨c, d⟩ ⟨i, b⟩
          simp [mediatorBlock, L, localLiftA_apply, hOut v hv hvs]
        rw [hL0, Matrix.conjTranspose_zero, Matrix.zero_mul]
    · simp
  have hWk : mediatorBlock (Lᴴ * V) k m = (mediatorBlock L r1 k)ᴴ * mediatorBlock V r1 m :=
    hAdjBlock k fun v hv1 hv2 i c => by simp [hgk, hv1, hv2]
  have hWj : mediatorBlock (Lᴴ * V) j m = (mediatorBlock L r1 j)ᴴ * mediatorBlock V r1 m :=
    hAdjBlock j fun v hv1 hv2 i c => by simp [hgj, hv1, hv2]
  rw [hWk, hWj] at hPop
  -- Simplify `(L_{r1, k} * ω * L_{r1, j}ᴴ) = (z0 * star w0 * (2:ℂ)⁻¹) • (|uY a⟩⟨uY (1-a)| ⊗ reducedB ω)`!
  have hMid : mediatorBlock L r1 k * ctx.ω.matrix * (mediatorBlock L r1 j)ᴴ =
      (z0 * star w0 * (2 : ℂ)⁻¹) •
        (Matrix.vecMulVec (uY a) (star (uY (1 - a))) ⊗ₖ reducedB ctx.ω.matrix) := by
    ext ⟨c1, b1⟩ ⟨c2, b2⟩
    have hDA := data.hDiagA t b1 b2
    simp only [mediatorBlock, L, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), localLiftA_apply, hgk, hgj,
      Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def]
    simp only [Fin.sum_univ_two, Complex.star_def] at hDA ⊢
    fin_cases b1 <;> fin_cases b2 <;> simp at hDA ⊢ <;>
      linear_combination (z0 * (starRingEnd ℂ) w0 * uY a c1 * (starRingEnd ℂ) (uY (1 - a) c2)) * hDA
  have hReassoc :
      (((mediatorBlock L r1 k)ᴴ * mediatorBlock V r1 m)ᴴ * ctx.ω.matrix *
        ((mediatorBlock L r1 j)ᴴ * mediatorBlock V r1 m)).trace =
      ((mediatorBlock V r1 m)ᴴ * (mediatorBlock L r1 k * ctx.ω.matrix * (mediatorBlock L r1 j)ᴴ) *
        mediatorBlock V r1 m).trace := by
    have hEq :
        ((mediatorBlock L r1 k)ᴴ * mediatorBlock V r1 m)ᴴ * ctx.ω.matrix *
          ((mediatorBlock L r1 j)ᴴ * mediatorBlock V r1 m) =
        (mediatorBlock V r1 m)ᴴ * (mediatorBlock L r1 k * ctx.ω.matrix * (mediatorBlock L r1 j)ᴴ) *
          mediatorBlock V r1 m := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hEq]
  rw [hReassoc, hMid, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at hPop
  have hz0_ne : z0 ≠ 0 := by intro h; simp [h] at hz0
  have hw0_ne : w0 ≠ 0 := by intro h; simp [h] at hw0
  have hCoeff : z0 * star w0 * (2 : ℂ)⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hz0_ne (star_ne_zero.mpr hw0_ne)) (by norm_num)
  exact (mul_eq_zero.mp hPop).resolve_left hCoeff

/-! ### Section 4: Exact 4-Case Cell-1 Reduction Wired into `b1_typeII_3cell_partition` -/

/-- Helper predicate: a local letter `l` is a pair-row step on at least one of the two support
rows `{r1, r2}` of `l.toMatrix * W` on column `m` (excludes Case 1 `MM` where both `r1, r2`
are Mono rows of `l`!). -/
def IsCell1PairRowStep (l : LocalLetter B) (W : JointMat) (m : Bus) : Prop :=
  ∃ r1 r2 : Bus, r1 ≠ r2 ∧
    mediatorBlock (l.toMatrix * W) r1 m ≠ 0 ∧
    mediatorBlock (l.toMatrix * W) r2 m ≠ 0 ∧
    (∀ r : Bus, r ≠ r1 → r ≠ r2 → mediatorBlock (l.toMatrix * W) r m = 0) ∧
    match l with
    | .siteA g => IsTypeIIPairCol gᴴ r1 ∨ IsTypeIIPairCol gᴴ r2
    | .siteB g => IsTypeIIPairCol gᴴ r1 ∨ IsTypeIIPairCol gᴴ r2

/-- **CELL-1 BACKWARD-INDUCTION REDUCTION (DISCHARGING CASE 0 `[]` AND CASE 1 `MM` ON BOTH SITES
UNCONDITIONALLY INSIDE THE INDUCTION; CASES 2 `PP-same(prev=1)` & 3A/3B PROVED IN §2):**
For arbitrary finite nonempty `B` and arbitrary admitted `word`, proves PPT on EVERY Cell-1
column `m` (`TypeIICell_C1_SUPP2_COL ctx.T m`) conditional ONLY on `hPairStep` for steps where
at least one of the two output rows `{r1, r2}` is a pair destination (`IsTypeIIPairCol gᴴ r`). -/
theorem b1_typeII_cell1_of_case4_remerge
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    (word : List (LocalLetter B)) (hT : ctx.T = localCircuit word)
    (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hPairStep : ∀ (pre : List (LocalLetter B)) (l : LocalLetter B),
      (∀ x ∈ pre, x.toMatrix ∈ ctx.G) → l.toMatrix ∈ ctx.G →
      ∀ m : Bus, IsCell1PairRowStep l (localCircuit pre) m →
      (TypeIICell_C1_SUPP2_COL (localCircuit pre) m → IsSupp2Locked ctx (localCircuit pre) m) →
      IsSupp2Locked ctx (l.toMatrix * localCircuit pre) m)
    (m : Bus) (hC1 : TypeIICell_C1_SUPP2_COL ctx.T m) :
    (Classification.partialTranspose (partialTraceRight
      (ctx.T * (ctx.ω.matrix ⊗ₖ matUnit m m) * ctx.Tᴴ))).PosSemidef := by
  have hMain : ∀ (w : List (LocalLetter B)), (∀ x ∈ w, x.toMatrix ∈ ctx.G) →
      ∀ k : Bus, TypeIICell_C1_SUPP2_COL (localCircuit w) k →
      IsSupp2Locked ctx (localCircuit w) k := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      intro _ k hC
      exact (not_typeIICell_C1_one k hC).elim
    | append_singleton pre l ih =>
      intro hW k hC
      have hPre : ∀ x ∈ pre, x.toMatrix ∈ ctx.G :=
        fun x hx => hW x (List.mem_append_left _ hx)
      have hl : l.toMatrix ∈ ctx.G := hW l (List.mem_append_right _ (by simp))
      rw [localCircuit_append, show localCircuit [l] = l.toMatrix by simp [localCircuit]] at hC ⊢
      obtain ⟨r1, r2, hr12, hV1, hV2, hVOut⟩ := exists_pair_of_typeIICell_C1 hC
      cases l with
      | siteA g =>
        have hg' : localLiftA gᴴ ∈ ctx.G := by
          rw [← localLiftA_conjTranspose]; exact ctx.hG_adj _ hl
        rcases r2_typeII_gate_of_mem_G ctx data.hB1 data.αA data.hαA0 data.hαA1 data.hSliceA gᴴ hg' r1 with
          hM1 | hP1
        · rcases r2_typeII_gate_of_mem_G ctx data.hB1 data.αA data.hαA0 data.hαA1 data.hSliceA gᴴ hg' r2 with
            hM2 | hP2
          · obtain ⟨hPrevC1, hStep⟩ := isSupp2Locked_stepA_mono_mono data hl hr12 hV1 hV2 hVOut hM1 hM2
            exact hStep (ih hPre k hPrevC1)
          · exact hPairStep pre (.siteA g) hPre hl k ⟨r1, r2, hr12, hV1, hV2, hVOut, Or.inr hP2⟩ (ih hPre k)
        · exact hPairStep pre (.siteA g) hPre hl k ⟨r1, r2, hr12, hV1, hV2, hVOut, Or.inl hP1⟩ (ih hPre k)
      | siteB g =>
        have hgSwap : localLiftA g ∈ ctx.swap.G := by
          change swapWholeMatrix (localLiftA g) ∈ ctx.G
          rwa [localLiftA_swap]
        have hgSwap' : localLiftA gᴴ ∈ ctx.swap.G := by
          rw [← localLiftA_conjTranspose]; exact ctx.swap.hG_adj _ hgSwap
        rcases r2_typeII_gate_of_mem_G ctx.swap data.swap.hB1 data.swap.αA data.swap.hαA0
            data.swap.hαA1 data.swap.hSliceA gᴴ hgSwap' r1 with hM1 | hP1
        · rcases r2_typeII_gate_of_mem_G ctx.swap data.swap.hB1 data.swap.αA data.swap.hαA0
              data.swap.hαA1 data.swap.hSliceA gᴴ hgSwap' r2 with hM2 | hP2
          · have hCtx : ctx.swap.swap = ctx := by cases ctx; rfl
            have hBlkSw (U : JointMat) (r : Bus) :
                mediatorBlock (swapWholeMatrix U) r k = swapPathMatrix (mediatorBlock U r k) := by
              ext ⟨a, b⟩ ⟨c, d⟩; rfl
            have hSwNe {U : JointMat} {r : Bus} (h : mediatorBlock U r k ≠ 0) :
                mediatorBlock (swapWholeMatrix U) r k ≠ 0 := by
              intro hz; apply h
              have hEq := congrArg swapPathMatrix hz
              rw [hBlkSw, ChunkR2TypeIIStep1.swapPathMatrix_involutive] at hEq
              rw [hEq]; ext ⟨a, b⟩ ⟨c, d⟩; rfl
            have hSwMul : swapWholeMatrix (localLiftB g * localCircuit pre) =
                localLiftA g * swapWholeMatrix (localCircuit pre) := by
              rw [swapWholeMatrix_mul, localLiftB_swap]
            have hV1' : mediatorBlock (localLiftA g * swapWholeMatrix (localCircuit pre)) r1 k ≠ 0 := by
              rw [← hSwMul]; exact hSwNe hV1
            have hV2' : mediatorBlock (localLiftA g * swapWholeMatrix (localCircuit pre)) r2 k ≠ 0 := by
              rw [← hSwMul]; exact hSwNe hV2
            have hVOut' : ∀ r, r ≠ r1 → r ≠ r2 →
                mediatorBlock (localLiftA g * swapWholeMatrix (localCircuit pre)) r k = 0 := by
              intro r h1 h2
              rw [← hSwMul, hBlkSw]
              change swapPathMatrix (mediatorBlock ((LocalLetter.siteB g).toMatrix * localCircuit pre) r k) = 0
              rw [hVOut r h1 h2]; ext ⟨a, b⟩ ⟨c, d⟩; rfl
            obtain ⟨hPrevC1', hStep'⟩ :=
              isSupp2Locked_stepA_mono_mono data.swap hgSwap hr12 hV1' hV2' hVOut' hM1 hM2
            have hPrevC1 : TypeIICell_C1_SUPP2_COL (localCircuit pre) k := by
              obtain ⟨q1, q2, hq12, hq1, hq2, hqOut⟩ := exists_pair_of_typeIICell_C1 hPrevC1'
              refine typeIICell_C1_of_pair hq12 ?_ ?_ ?_
              · intro hz; apply hq1; rw [hBlkSw, hz]; ext ⟨a, b⟩ ⟨c, d⟩; rfl
              · intro hz; apply hq2; rw [hBlkSw, hz]; ext ⟨a, b⟩ ⟨c, d⟩; rfl
              · intro r h1 h2
                have hz := congrArg swapPathMatrix (hqOut r h1 h2)
                rw [hBlkSw, ChunkR2TypeIIStep1.swapPathMatrix_involutive] at hz
                rw [hz]; ext ⟨a, b⟩ ⟨c, d⟩; rfl
            have hSwRes := isSupp2Locked_swap (hStep' (isSupp2Locked_swap (ih hPre k hPrevC1)))
            simpa only [hCtx, ← hSwMul, swapWholeMatrix_involutive] using hSwRes
          · exact hPairStep pre (.siteB g) hPre hl k ⟨r1, r2, hr12, hV1, hV2, hVOut, Or.inr hP2⟩ (ih hPre k)
        · exact hPairStep pre (.siteB g) hPre hl k ⟨r1, r2, hr12, hV1, hV2, hVOut, Or.inl hP1⟩ (ih hPre k)
  rw [hT] at hC1 ⊢
  exact ppt_of_isSupp2Locked (hMain word hWord m hC1)

/-- Direct wiring of `b1_typeII_cell1_of_case4_remerge` into frozen `b1_typeII_3cell_partition`
(retains the explicit `hPairStep` callback alongside `hC2`, `hC3`; does NOT claim zero-callback
`FINITE_PARTITION_SHRUNK`). -/
theorem b1_typeII_partition_of_case4_and_c2_c3
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    (word : List (LocalLetter B)) (hT : ctx.T = localCircuit word)
    (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hPairStep : ∀ (pre : List (LocalLetter B)) (l : LocalLetter B),
      (∀ x ∈ pre, x.toMatrix ∈ ctx.G) → l.toMatrix ∈ ctx.G →
      ∀ m : Bus, IsCell1PairRowStep l (localCircuit pre) m →
      (TypeIICell_C1_SUPP2_COL (localCircuit pre) m → IsSupp2Locked ctx (localCircuit pre) m) →
      IsSupp2Locked ctx (l.toMatrix * localCircuit pre) m)
    (hC2 : ∀ m : Bus, TypeIICell_C2_SUPP3_4_COL ctx.T m →
      (Classification.partialTranspose (partialTraceRight
        (ctx.T * (ctx.ω.matrix ⊗ₖ matUnit m m) * ctx.Tᴴ))).PosSemidef)
    (hC3 : ∀ m : Bus, TypeIICell_C3_SUPP_GE5_COL ctx.T m →
      (Classification.partialTranspose (partialTraceRight
        (ctx.T * (ctx.ω.matrix ⊗ₖ matUnit m m) * ctx.Tᴴ))).PosSemidef)
    (ρ : CMatrix Bus Bus) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ))).PosSemidef :=
  b1_typeII_3cell_partition data word hT hWord
    (fun m h1 => b1_typeII_cell1_of_case4_remerge data word hT hWord hPairStep m h1)
    hC2 hC3 ρ hρ

end B1TypeIICell1Reduction

end SixBirdsQGGR.Verdict

