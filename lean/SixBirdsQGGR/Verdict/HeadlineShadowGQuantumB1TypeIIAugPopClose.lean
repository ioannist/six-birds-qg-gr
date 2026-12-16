import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1TypeIIFinitePartition

/-!
# Cell-1 (`B1_TYPEII_C1_SUPP2_COL`) Row-Equality Law into Frozen `augPopVec_injective`
and Pure `hAnn`-Only `uY`-Monomial PPT Closure

Strictly additive child module on top of frozen
`SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1TypeIIFinitePartition` (`B1_TYPEII_SUPP_CARD_3CELL_V1`).
Imports ONLY frozen files; ZERO edits to any frozen file.

## Honest Scope Notice
This module does **NOT** claim an unconditional zero-callback closure of whole cell
`B1_TYPEII_C1_SUPP2_COL` (`FINITE_PARTITION_SHRUNK`). Phase 0A exact `ℚ(i)` controls established:
1. **Nonlocal `word`-free obstruction (`T_cyc(U_ent_ev)` on orientation-fixed `om_par3_pos`,
   `αA = 11/13, αB = 1/3, c = 1/5`, passing 100% literal `hSliceA` & `hSliceB`):**
   `128/128` BFS elements pass `hAnn = (0, 0)`, `rk = 6/6`, `suppCard = 2`, yet `PPT = False`
   and `pauli_det = -1146228736/11156640625 ≠ 0`.
2. **Local-`Z`-gauge refutation of fixed-basis `uY`-monomiality (`<D_ZX, A_sh, B_sh, M_swap(S2, S2ᴴ)>`,
   `N = 32`, `256/256` closed BFS elements, `bad_hAnn = 0`):**
   `128/256` admitted local circuits are NOT fixed-basis `IsUYMonomialJoint`, refuting both
   fixed-basis `uY`-monomiality of arbitrary `localCircuit word` and `HasPure2A` propagation
   across `siteB` paired gates. Yet `256/256` (`100%`) ARE `IsColConstLocalUYMonomial` AND
   `IsOrderPure`!

## Main Proved Theorems (Zero `sorry`, Strictly Std-3 Axioms)
1. `augPop_false_of_row_eq_and_orderPure`: Any order-pure `ctx.T` whose `reachedPopMatrix` has
   two distinct equal rows yields `v ∈ OrderZeroSubspace B \ {0}` with `P(ctx.T) v = 0`,
   directly contradicting frozen `augPopVec_injective ctx` (`False`).
2. `cell1_row_eq_of_localUYMonomial`: Any `IsColConstLocalUYMonomial` unitary `W ∈ ctx.G`
   (covering BOTH fixed-basis `IsUYMonomialJoint` AND `M_swap(S2/T8)` local-gauge circuits)
   with a Cell-1 column `m` (`typeIISuppCard W m = 2`, support rows `r₁ ≠ r₂`) satisfies
   `|O(r₁, m)| = |O(r₂, m)| = 2`, `∀ c, O(r₁, c) = O(r₂, c)`, and exact row equality
   `∀ c, reachedPopMatrix ctx.ω.matrix W r₁ c = reachedPopMatrix ctx.ω.matrix W r₂ c`.
3. `cell1_false_of_localUYMonomial_and_orderPure`: Combines (1) + (2) to prove
   `¬ TypeIICell_C1_SUPP2_COL ctx.T m` (`False`) via frozen `augPopVec_injective ctx`.
4. `cell1_ppt_of_uYMonomial`: ZERO `D`, ZERO `IsOrderPure`, ZERO `augPopVec`! Uses pure
   `hAnn(W) + hAnn(Wᴴ) + TypeIIContextData` (`data.hDiagA`, `data.hDiagB`, `data.hGap`) to prove
   every Cell-1 column of every `IsUYMonomialJoint` unitary `W ∈ ctx.G` is `IsTypeIIPerRowFixedA`
   or `IsTypeIIPerRowFixedB`, hence unconditionally PPT.
5. `b1_typeII_partition_of_localUYMonomial` and `b1_typeII_partition_of_uYMonomial`:
   Direct wirings into frozen `SixBirdsQGGR.Verdict.b1_typeII_3cell_partition`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB1 HeadlineShadowGQuantumB1R12 ChunkR2TypeIIStep1
open ChunkR2TypeIIBlocks ChunkR2TypeIIFreeBase ChunkR2TypeIIFreeStep12
open HeadlineShadowGQuantumB1R12TypeII
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

section B1TypeIIAugPopClose

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "Bus" => Qubit × B
local notation "JointMat" => CMatrix (Whole Bus) (Whole Bus)

/-! ### Section 1: `uY` Unitary Basis & Exact `ωUY` Sparsity / Gap Properties -/

/-- `2×2` unitary matrix whose columns are `uY 0` and `uY 1`. -/
def uYMat : CMatrix Qubit Qubit := fun a s => uY s a

/-- `4×4` unitary `uY ⊗ uY` change-of-basis matrix on `Path = Qubit × Qubit`. -/
def uY2 : CMatrix Path Path := uYMat ⊗ₖ uYMat

/-- Matter state `ω` expressed in the `uY ⊗ uY` orthonormal basis: `uY2ᴴ * ω * uY2`. -/
def omegaUY (ω : CMatrix Path Path) : CMatrix Path Path := uY2ᴴ * ω * uY2

/-- Opposite corner `(1 - p.1, 1 - p.2)` in `Path = Qubit × Qubit`. -/
def oppPath (p : Path) : Path := (1 - p.1, 1 - p.2)

private lemma qubit_cases (q : Qubit) : q = 0 ∨ q = 1 := by
  fin_cases q
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma uY_inner_eq (s t : Qubit) :
    ∑ a : Qubit, star (uY s a) * uY t a = if s = t then 1 else 0 := by
  have hsq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  rcases qubit_cases s with rfl | rfl <;> rcases qubit_cases t with rfl | rfl <;>
    (simp [uY, Fin.sum_univ_two]; try (ring_nf; rw [inv_pow, hsq]; norm_num))

private lemma uY_outer_eq (a b : Qubit) :
    ∑ s : Qubit, uY s a * star (uY s b) = if a = b then 1 else 0 := by
  have hsq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;>
    (simp [uY, Fin.sum_univ_two]; try (ring_nf; rw [inv_pow, hsq]; norm_num))

lemma uY2_conjTranspose_mul_self : uY2ᴴ * uY2 = 1 := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [uY2, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, star_mul', uYMat]
  have hFactor :
      (∑ x : Qubit, ∑ y : Qubit,
        star (uY a1 x) * star (uY b1 y) * (uY a2 x * uY b2 y)) =
      (∑ x : Qubit, star (uY a1 x) * uY a2 x) * (∑ y : Qubit, star (uY b1 y) * uY b2 y) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hFactor, uY_inner_eq, uY_inner_eq]
  by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb]

lemma uY2_mul_conjTranspose_self : uY2 * uY2ᴴ = 1 := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [uY2, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, star_mul', uYMat]
  have hFactor :
      (∑ x : Qubit, ∑ y : Qubit,
        uY x a1 * uY y b1 * (star (uY x a2) * star (uY y b2))) =
      (∑ x : Qubit, uY x a1 * star (uY x a2)) * (∑ y : Qubit, uY y b1 * star (uY y b2)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hFactor, uY_outer_eq, uY_outer_eq]
  by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb]

private lemma uY2_conj_mul_prod (A ω B' : CMatrix Path Path) :
    (uY2ᴴ * A * uY2) * omegaUY ω * (uY2ᴴ * B' * uY2)ᴴ = uY2ᴴ * (A * ω * B'ᴴ) * uY2 := by
  have h1 : (uY2ᴴ * B' * uY2)ᴴ = uY2ᴴ * B'ᴴ * uY2 := by
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [h1, omegaUY]
  calc
    (uY2ᴴ * A * uY2) * (uY2ᴴ * ω * uY2) * (uY2ᴴ * B'ᴴ * uY2)
      = uY2ᴴ * A * (uY2 * uY2ᴴ) * ω * (uY2 * uY2ᴴ) * B'ᴴ * uY2 := by
          simp only [Matrix.mul_assoc]
    _ = uY2ᴴ * A * 1 * ω * 1 * B'ᴴ * uY2 := by rw [uY2_mul_conjTranspose_self]
    _ = uY2ᴴ * (A * ω * B'ᴴ) * uY2 := by simp only [Matrix.mul_one, Matrix.mul_assoc]

private lemma uY2_conj_adj_mul_prod (A ω B' : CMatrix Path Path) :
    (uY2ᴴ * A * uY2)ᴴ * omegaUY ω * (uY2ᴴ * B' * uY2) = uY2ᴴ * (Aᴴ * ω * B') * uY2 := by
  have h1 : (uY2ᴴ * A * uY2)ᴴ = uY2ᴴ * Aᴴ * uY2 := by
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [h1, omegaUY]
  calc
    (uY2ᴴ * Aᴴ * uY2) * (uY2ᴴ * ω * uY2) * (uY2ᴴ * B' * uY2)
      = uY2ᴴ * Aᴴ * (uY2 * uY2ᴴ) * ω * (uY2 * uY2ᴴ) * B' * uY2 := by
          simp only [Matrix.mul_assoc]
    _ = uY2ᴴ * Aᴴ * 1 * ω * 1 * B' * uY2 := by rw [uY2_mul_conjTranspose_self]
    _ = uY2ᴴ * (Aᴴ * ω * B') * uY2 := by simp only [Matrix.mul_one, Matrix.mul_assoc]

lemma omegaUY_apply (ω : CMatrix Path Path) (p q : Path) :
    omegaUY ω p q =
      ∑ a1 : Qubit, ∑ a2 : Qubit, ∑ b1 : Qubit, ∑ b2 : Qubit,
        star (uY p.1 a1) * star (uY p.2 b1) * ω (a1, b1) (a2, b2) * uY q.1 a2 * uY q.2 b2 := by
  simp only [omegaUY, uY2, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, star_mul', uYMat, Fin.sum_univ_two]
  ring

lemma omegaUY_hermitian {ω : CMatrix Path Path} (hHerm : ω.IsHermitian) (p q : Path) :
    omegaUY ω q p = star (omegaUY ω p q) := by
  have h1 : (omegaUY ω).IsHermitian := by
    change (uY2ᴴ * ω * uY2)ᴴ = uY2ᴴ * ω * uY2
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, hHerm.eq]
  have h := congrFun (congrFun h1.eq q) p
  simpa [Matrix.conjTranspose_apply] using h.symm

private lemma reducedB_real_symm {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) :
    (∀ i j, (reducedB ctx.ω.matrix i j).im = 0) ∧
    reducedB ctx.ω.matrix 0 1 = reducedB ctx.ω.matrix 1 0 := by
  have hRed : reducedB ctx.ω.matrix = VB * Matrix.diagonal ![(data.dB0 : ℂ), (data.dB1 : ℂ)] * VBᴴ := by
    calc reducedB ctx.ω.matrix = (VB * VBᴴ) * reducedB ctx.ω.matrix * (VB * VBᴴ) := by rw [data.hVB2]; simp
      _ = VB * (VBᴴ * reducedB ctx.ω.matrix * VB) * VBᴴ := by simp only [Matrix.mul_assoc]
      _ = VB * Matrix.diagonal ![(data.dB0 : ℂ), (data.dB1 : ℂ)] * VBᴴ := by rw [data.hVBDiag]
  have hEntry : ∀ i j, reducedB ctx.ω.matrix i j =
      VB i 0 * (data.dB0 : ℂ) * star (VB j 0) + VB i 1 * (data.dB1 : ℂ) * star (VB j 1) := by
    intro i j
    rw [hRed]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
  have hStar : ∀ i j, star (VB i j) = VB i j := by
    intro i j
    apply Complex.ext
    · simp
    · simp [data.hVBReal i j]
  refine ⟨?_, ?_⟩
  · intro i j
    rw [hEntry i j, hStar j 0, hStar j 1]
    simp [data.hVBReal i 0, data.hVBReal j 0, data.hVBReal i 1, data.hVBReal j 1]
  · rw [hEntry 0 1, hEntry 1 0, hStar 1 0, hStar 1 1, hStar 0 0, hStar 0 1]
    ring

private lemma trace_reducedB_eq_one (ctx : QuantumContext B) :
    reducedB ctx.ω.matrix 0 0 + reducedB ctx.ω.matrix 1 1 = 1 := by
  have hTr := ctx.ω.trace_one
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at hTr
  simp only [reducedB, Fin.sum_univ_two]
  linear_combination hTr

/-- Every diagonal entry of `omegaUY ctx.ω.matrix` is identically `1/4`. -/
lemma omegaUY_diag_eq_quarter {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) (p : Path) :
    omegaUY ctx.ω.matrix p p = (4 : ℂ)⁻¹ := by
  rcases p with ⟨s, t⟩
  rw [omegaUY_apply]
  have hStep :
      (∑ a1 : Qubit, ∑ a2 : Qubit, ∑ b1 : Qubit, ∑ b2 : Qubit,
        star (uY s a1) * star (uY t b1) * ctx.ω.matrix (a1, b1) (a2, b2) * uY s a2 * uY t b2) =
      ∑ b1 : Qubit, ∑ b2 : Qubit,
        star (uY t b1) * ((2 : ℂ)⁻¹ * reducedB ctx.ω.matrix b1 b2) * uY t b2 := by
    calc
      ∑ a1 : Qubit, ∑ a2 : Qubit, ∑ b1 : Qubit, ∑ b2 : Qubit,
          star (uY s a1) * star (uY t b1) * ctx.ω.matrix (a1, b1) (a2, b2) * uY s a2 * uY t b2
        = ∑ b1 : Qubit, ∑ b2 : Qubit,
            star (uY t b1) * (∑ a1 : Qubit, ∑ a2 : Qubit,
              star (uY s a1) * ctx.ω.matrix (a1, b1) (a2, b2) * uY s a2) * uY t b2 := by
            simp only [Fin.sum_univ_two]; ring
      _ = ∑ b1 : Qubit, ∑ b2 : Qubit,
            star (uY t b1) * ((2 : ℂ)⁻¹ * reducedB ctx.ω.matrix b1 b2) * uY t b2 := by
            refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => ?_
            rw [data.hDiagA s b1 b2]
  rw [hStep]
  have hSym := (reducedB_real_symm data).2
  have hTr := trace_reducedB_eq_one ctx
  have hsq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  rcases qubit_cases t with rfl | rfl <;>
    (simp [Fin.sum_univ_two, uY]; rw [hSym]; ring_nf;
     rw [Complex.I_sq, inv_pow, hsq];
     linear_combination (4 : ℂ)⁻¹ * hTr)

/-- Every same-Alice different-Bob entry `omegaUY (a, b) (a, 1 - b)` is nonzero! -/
lemma omegaUY_sameA_ne_zero {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) (a b : Qubit) :
    omegaUY ctx.ω.matrix (a, b) (a, 1 - b) ≠ 0 := by
  rw [omegaUY_apply]
  have hStep :
      (∑ a1 : Qubit, ∑ a2 : Qubit, ∑ b1 : Qubit, ∑ b2 : Qubit,
        star (uY a a1) * star (uY b b1) * ctx.ω.matrix (a1, b1) (a2, b2) * uY a a2 * uY (1 - b) b2) =
      (2 : ℂ)⁻¹ * ∑ b1 : Qubit, ∑ b2 : Qubit,
        star (uY b b1) * reducedB ctx.ω.matrix b1 b2 * uY (1 - b) b2 := by
    calc
      ∑ a1 : Qubit, ∑ a2 : Qubit, ∑ b1 : Qubit, ∑ b2 : Qubit,
          star (uY a a1) * star (uY b b1) * ctx.ω.matrix (a1, b1) (a2, b2) * uY a a2 * uY (1 - b) b2
        = ∑ b1 : Qubit, ∑ b2 : Qubit,
            star (uY b b1) * (∑ a1 : Qubit, ∑ a2 : Qubit,
              star (uY a a1) * ctx.ω.matrix (a1, b1) (a2, b2) * uY a a2) * uY (1 - b) b2 := by
            simp only [Fin.sum_univ_two]; ring
      _ = ∑ b1 : Qubit, ∑ b2 : Qubit,
            star (uY b b1) * ((2 : ℂ)⁻¹ * reducedB ctx.ω.matrix b1 b2) * uY (1 - b) b2 := by
            refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => ?_
            rw [data.hDiagA a b1 b2]
      _ = (2 : ℂ)⁻¹ * ∑ b1 : Qubit, ∑ b2 : Qubit,
            star (uY b b1) * reducedB ctx.ω.matrix b1 b2 * uY (1 - b) b2 := by
            simp only [Fin.sum_univ_two]; ring
  rw [hStep]
  intro hZ
  have hInner : ∑ b1 : Qubit, ∑ b2 : Qubit,
      star (uY b b1) * reducedB ctx.ω.matrix b1 b2 * uY (1 - b) b2 = 0 :=
    (mul_eq_zero.mp hZ).resolve_left (by norm_num)
  have hReal := (reducedB_real_symm data).1
  have hSym := (reducedB_real_symm data).2
  have hsq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hInv2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [inv_pow, hsq]
  have hScalar : reducedB ctx.ω.matrix 0 0 = reducedB ctx.ω.matrix 1 1 ∧
      reducedB ctx.ω.matrix 0 1 = 0 := by
    rcases qubit_cases b with rfl | rfl
    · have hEval :
          (2 : ℂ)⁻¹ * (reducedB ctx.ω.matrix 0 0 - reducedB ctx.ω.matrix 1 1) -
          Complex.I * reducedB ctx.ω.matrix 1 0 = 0 := by
        simp [Fin.sum_univ_two, uY] at hInner
        rw [hSym] at hInner
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        have hAlg :
            (2 : ℂ)⁻¹ * (reducedB ctx.ω.matrix 0 0 - reducedB ctx.ω.matrix 1 1) -
            Complex.I * reducedB ctx.ω.matrix 1 0 =
            ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 * (reducedB ctx.ω.matrix 0 0 + Complex.I ^ 2 * reducedB ctx.ω.matrix 1 1) -
            (2 * Complex.I * ((Real.sqrt 2 : ℂ)⁻¹) ^ 2) * reducedB ctx.ω.matrix 1 0 := by
          rw [hInv2, hI2]; ring
        rw [hAlg]
        linear_combination hInner
      have hRe := congrArg Complex.re hEval
      have hIm := congrArg Complex.im hEval
      simp only [Complex.zero_re, Complex.zero_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        hReal 0 0, hReal 1 1, hReal 1 0] at hRe hIm
      have hHalf : ((2 : ℂ)⁻¹).re = (1 / 2 : ℝ) ∧ ((2 : ℂ)⁻¹).im = 0 := by
        constructor <;> norm_num
      rw [hHalf.1, hHalf.2] at hRe hIm
      constructor
      · exact Complex.ext (by linarith) (by rw [hReal 0 0, hReal 1 1])
      · rw [hSym]; exact Complex.ext (by simp only [Complex.zero_re]; linarith) (by simp [hReal 1 0])
    · have hEval :
          (2 : ℂ)⁻¹ * (reducedB ctx.ω.matrix 0 0 - reducedB ctx.ω.matrix 1 1) +
          Complex.I * reducedB ctx.ω.matrix 1 0 = 0 := by
        simp [Fin.sum_univ_two, uY] at hInner
        rw [hSym] at hInner
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        have hAlg :
            (2 : ℂ)⁻¹ * (reducedB ctx.ω.matrix 0 0 - reducedB ctx.ω.matrix 1 1) +
            Complex.I * reducedB ctx.ω.matrix 1 0 =
            ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 * (reducedB ctx.ω.matrix 0 0 + Complex.I ^ 2 * reducedB ctx.ω.matrix 1 1) +
            (2 * Complex.I * ((Real.sqrt 2 : ℂ)⁻¹) ^ 2) * reducedB ctx.ω.matrix 1 0 := by
          rw [hInv2, hI2]; ring
        rw [hAlg]
        linear_combination hInner
      have hRe := congrArg Complex.re hEval
      have hIm := congrArg Complex.im hEval
      simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        hReal 0 0, hReal 1 1, hReal 1 0] at hRe hIm
      have hHalf : ((2 : ℂ)⁻¹).re = (1 / 2 : ℝ) ∧ ((2 : ℂ)⁻¹).im = 0 := by
        constructor <;> norm_num
      rw [hHalf.1, hHalf.2] at hRe hIm
      constructor
      · exact Complex.ext (by linarith) (by rw [hReal 0 0, hReal 1 1])
      · rw [hSym]; exact Complex.ext (by simp only [Complex.zero_re]; linarith) (by simp [hReal 1 0])
  -- A scalar matrix cannot have two distinct eigenvalues `dB0 ≠ dB1`!
  set lam : ℂ := reducedB ctx.ω.matrix 0 0
  have hRedEq : reducedB ctx.ω.matrix = lam • (1 : CMatrix Qubit Qubit) := by
    ext i j
    rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
    · simp [lam]
    · simp [hScalar.2]
    · simp [← hSym, hScalar.2]
    · simp [lam, hScalar.1]
  have hDiag : Matrix.diagonal ![(data.dB0 : ℂ), (data.dB1 : ℂ)] =
      lam • (1 : CMatrix Qubit Qubit) := by
    rw [← data.hVBDiag, hRedEq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, data.hVB1]
  have h00 := congrFun (congrFun hDiag 0) 0
  have h11 := congrFun (congrFun hDiag 1) 1
  simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h11
  exact data.hdBne (Complex.ofReal_injective (h00.trans h11.symm))

/-- Every different-Alice same-Bob entry `omegaUY (a, b) (1 - a, b)` is nonzero (via `data.swap`)! -/
lemma omegaUY_sameB_ne_zero {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) (a b : Qubit) :
    omegaUY ctx.ω.matrix (a, b) (1 - a, b) ≠ 0 := by
  have hSw := omegaUY_sameA_ne_zero data.swap b a
  have hEq : omegaUY ctx.swap.ω.matrix (b, a) (b, 1 - a) = omegaUY ctx.ω.matrix (a, b) (1 - a, b) := by
    rw [omegaUY_apply, omegaUY_apply]
    change ∑ a1 : Qubit, ∑ a2 : Qubit, ∑ b1 : Qubit, ∑ b2 : Qubit,
        star (uY b a1) * star (uY a b1) * ctx.ω.matrix (b1, a1) (b2, a2) * uY b a2 * uY (1 - a) b2 = _
    simp only [Fin.sum_univ_two]; ring
  rw [hEq] at hSw
  exact hSw

/-- **Property (1a):** Every entry of `omegaUY ctx.ω.matrix` EXCEPT possibly the unique opposite
corner `(1 - p.1, 1 - p.2)` is strictly nonzero (hence at most 1 zero per row and per column)! -/
lemma omegaUY_ne_zero_of_ne_opp {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) {p q : Path} (hNe : q ≠ oppPath p) :
    omegaUY ctx.ω.matrix p q ≠ 0 := by
  rcases p with ⟨a1, b1⟩
  rcases q with ⟨a2, b2⟩
  rcases qubit_cases a1 with rfl | rfl <;> rcases qubit_cases b1 with rfl | rfl <;>
    rcases qubit_cases a2 with rfl | rfl <;> rcases qubit_cases b2 with rfl | rfl
  all_goals first
    | (exfalso; exact hNe rfl)
    | (rw [omegaUY_diag_eq_quarter data]; norm_num)
    | exact omegaUY_sameA_ne_zero data _ _
    | exact omegaUY_sameB_ne_zero data _ _

/-- **Property (1b):** Exact modulus gap between the two opposite-corner pairs (direct from `data.hGap`). -/
lemma omegaUY_diag_pair_norm_ne {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) :
    ‖omegaUY ctx.ω.matrix (1, 0) (0, 1)‖ ≠ ‖omegaUY ctx.ω.matrix (0, 0) (1, 1)‖ := by
  simpa only [omegaUY_apply] using data.hGap

/-- **Property (1c):** If an opposite-corner entry `omegaUY p (oppPath p)` vanishes, then EVERY
entry in the complementary rows `q ∉ {p, oppPath p}` is strictly nonzero! -/
lemma omegaUY_compl_ne_zero {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) {p : Path}
    (hZero : omegaUY ctx.ω.matrix p (oppPath p) = 0)
    {q : Path} (hq1 : q ≠ p) (hq2 : q ≠ oppPath p) (r : Path) :
    omegaUY ctx.ω.matrix q r ≠ 0 := by
  by_cases hr : r = oppPath q
  · subst hr
    have hHerm := ctx.ω.positive.1
    intro hZeroQ
    have hGap := omegaUY_diag_pair_norm_ne data
    have hNormEq : ∀ {x y : Path}, omegaUY ctx.ω.matrix x y = 0 → omegaUY ctx.ω.matrix y x = 0 := by
      intro x y hxy
      rw [omegaUY_hermitian hHerm, hxy, star_zero]
    rcases p with ⟨a1, b1⟩
    rcases q with ⟨a2, b2⟩
    rcases qubit_cases a1 with rfl | rfl <;> rcases qubit_cases b1 with rfl | rfl <;>
      rcases qubit_cases a2 with rfl | rfl <;> rcases qubit_cases b2 with rfl | rfl
    all_goals first
      | exact hq1 rfl
      | exact hq2 rfl
      | (simp only [oppPath] at hZero hZeroQ
         have h00 : omegaUY ctx.ω.matrix (0, 0) (1, 1) = 0 := by
           first | exact hZero | exact hZeroQ | exact hNormEq hZero | exact hNormEq hZeroQ
         have h10 : omegaUY ctx.ω.matrix (1, 0) (0, 1) = 0 := by
           first | exact hZero | exact hZeroQ | exact hNormEq hZero | exact hNormEq hZeroQ
         exact hGap (by rw [h10, h00]))
  · exact omegaUY_ne_zero_of_ne_opp data hr

/-! ### Section 2: `IsUYMonomialJoint`, `IsColConstLocalUYMonomial`, and Exact `P(W) = Q(W)` -/

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- A joint unitary `M` is fixed-basis `uY ⊗ uY ⊗ Bus`-monomial: in the `uY2` matter basis,
every block `uY2ᴴ * M_{r, c} * uY2` is supported on the graph of a single bijection
`π : Whole Bus ≃ Whole Bus` with unit-modulus phases `φ`. -/
def IsUYMonomialJoint (M : JointMat) : Prop :=
  ∃ (π : Whole Bus ≃ Whole Bus) (φ : Whole Bus → ℂ),
    (∀ x, ‖φ x‖ = 1) ∧
    ∀ (r c : Bus) (o i : Path),
      (uY2ᴴ * mediatorBlock M r c * uY2) o i =
        if π (i, c) = (o, r) then φ (i, c) else 0

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **Column-Constant Row-Local-Gauge `uY`-Monomiality:**
Covers BOTH fixed-basis `IsUYMonomialJoint` AND adversarial local-`Z`-gauge circuits such as
`<D_ZX, A_sh, B_sh, M_swap(S2, S2ᴴ)>` (`256/256` elements!). Every row `r` carries a local
product unitary `U_A(r) ⊗ U_B(r)` that is constant across rows sharing any nonzero column `c`. -/
def IsColConstLocalUYMonomial (W : JointMat) : Prop :=
  ∃ (U_A U_B : Bus → CMatrix Qubit Qubit) (M : JointMat),
    (∀ r, (U_A r)ᴴ * U_A r = 1 ∧ U_A r * (U_A r)ᴴ = 1) ∧
    (∀ r, (U_B r)ᴴ * U_B r = 1 ∧ U_B r * (U_B r)ᴴ = 1) ∧
    IsUYMonomialJoint M ∧
    (∀ r c, mediatorBlock W r c = (U_A r ⊗ₖ U_B r) * mediatorBlock M r c) ∧
    (∀ c r₁ r₂, mediatorBlock W r₁ c ≠ 0 → mediatorBlock W r₂ c ≠ 0 →
      U_A r₁ = U_A r₂ ∧ U_B r₁ = U_B r₂)

omit [Fintype B] [Nonempty B] in
lemma IsUYMonomialJoint.toColConstLocal {W : JointMat} (h : IsUYMonomialJoint W) :
    IsColConstLocalUYMonomial W :=
  ⟨fun _ => 1, fun _ => 1, W, fun _ => ⟨by simp, by simp⟩, fun _ => ⟨by simp, by simp⟩, h,
    fun r c => by
      have h1 : ((1 : CMatrix Qubit Qubit) ⊗ₖ (1 : CMatrix Qubit Qubit)) =
          (1 : CMatrix Path Path) := by
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;>
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ha, hb]
      rw [h1, Matrix.one_mul],
    fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩

omit [Fintype B] [Nonempty B] in
/-- Output `uY` subset of row `r` fed by column `c` under bijection `π`. -/
def uYOutSet (π : Whole Bus ≃ Whole Bus) (r c : Bus) : Finset Path :=
  Finset.univ.filter fun o : Path => (π.symm (o, r)).2 = c

omit [Fintype B] [Nonempty B] in
/-- Input `uY` subset of column `c` sent to row `r` under bijection `π`. -/
def uYInSet (π : Whole Bus ≃ Whole Bus) (r c : Bus) : Finset Path :=
  Finset.univ.filter fun i : Path => (π (i, c)).2 = r

omit [Fintype B] [Nonempty B] in
lemma card_uYOutSet_eq_card_uYInSet (π : Whole Bus ≃ Whole Bus) (r c : Bus) :
    (uYOutSet π r c).card = (uYInSet π r c).card := by
  refine Finset.card_bij (fun o _ => (π.symm (o, r)).1) ?_ ?_ ?_
  · intro o ho
    simp only [uYOutSet, uYInSet, Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢
    have hEq : ((π.symm (o, r)).1, c) = π.symm (o, r) := Prod.ext rfl ho.symm
    rw [hEq, Equiv.apply_symm_apply]
  · intro o₁ ho₁ o₂ ho₂ hEq
    simp only [uYOutSet, Finset.mem_filter, Finset.mem_univ, true_and] at ho₁ ho₂
    have hPair : π.symm (o₁, r) = π.symm (o₂, r) := Prod.ext hEq (ho₁.trans ho₂.symm)
    exact congrArg Prod.fst (π.symm.injective hPair)
  · intro i hi
    simp only [uYOutSet, uYInSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    refine ⟨(π (i, c)).1, ?_, ?_⟩
    · have hEq : ((π (i, c)).1, r) = π (i, c) := Prod.ext rfl hi.symm
      rw [hEq, Equiv.symm_apply_apply]
    · have hEq : ((π (i, c)).1, r) = π (i, c) := Prod.ext rfl hi.symm
      rw [hEq, Equiv.symm_apply_apply]

omit [Nonempty B] in
lemma sum_card_uYInSet_eq_four (π : Whole Bus ≃ Whole Bus) (c : Bus) :
    ∑ r : Bus, (uYInSet π r c).card = 4 := by
  have h1 : (∑ r : Bus, (uYInSet π r c).card) = (Finset.univ : Finset Path).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext i
      simp [uYInSet]
    · intro r₁ _ r₂ _ hne
      change Disjoint (uYInSet π r₁ c) (uYInSet π r₂ c)
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [uYInSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      exact hne (hi₁.symm.trans hi₂)
  rw [h1]
  decide

omit [Fintype B] [Nonempty B] in
private lemma uYMonomial_block_ne_zero_iff {M : JointMat} {π : Whole Bus ≃ Whole Bus}
    {φ : Whole Bus → ℂ} (hφ : ∀ x, ‖φ x‖ = 1)
    (hM : ∀ r c o i, (uY2ᴴ * mediatorBlock M r c * uY2) o i =
      if π (i, c) = (o, r) then φ (i, c) else 0) (r c : Bus) :
    mediatorBlock M r c ≠ 0 ↔ (uYOutSet π r c).Nonempty := by
  have hConj : mediatorBlock M r c = 0 ↔ uY2ᴴ * mediatorBlock M r c * uY2 = 0 := by
    constructor
    · intro h; simp [h]
    · intro h
      have h1 : uY2 * (uY2ᴴ * mediatorBlock M r c * uY2) * uY2ᴴ = 0 := by simp [h]
      have h2 : uY2 * (uY2ᴴ * mediatorBlock M r c * uY2) * uY2ᴴ = mediatorBlock M r c := by
        calc uY2 * (uY2ᴴ * mediatorBlock M r c * uY2) * uY2ᴴ
            = (uY2 * uY2ᴴ) * mediatorBlock M r c * (uY2 * uY2ᴴ) := by simp only [Matrix.mul_assoc]
          _ = mediatorBlock M r c := by rw [uY2_mul_conjTranspose_self, Matrix.one_mul, Matrix.mul_one]
      exact h2.symm.trans h1
  rw [ne_eq, hConj]
  constructor
  · intro hNe
    by_contra hEmp
    apply hNe
    ext o i
    rw [hM r c o i, Matrix.zero_apply]
    split_ifs with hEq
    · exfalso
      apply hEmp
      refine ⟨o, Finset.mem_filter.mpr ⟨Finset.mem_univ o, ?_⟩⟩
      rw [← hEq, Equiv.symm_apply_apply]
    · rfl
  · rintro ⟨o, ho⟩ hZero
    simp only [uYOutSet, Finset.mem_filter, Finset.mem_univ, true_and] at ho
    set i := (π.symm (o, r)).1
    have hPair : π (i, c) = (o, r) := by
      have : (i, c) = π.symm (o, r) := Prod.ext rfl ho.symm
      rw [this, Equiv.apply_symm_apply]
    have hEntry := congrFun (congrFun hZero o) i
    rw [hM r c o i, if_pos hPair, Matrix.zero_apply] at hEntry
    have hNorm := hφ (i, c)
    rw [hEntry, norm_zero] at hNorm
    norm_num at hNorm

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma kron_unitary_mul_left_ne_zero {UA UB : CMatrix Qubit Qubit}
    (hA : UAᴴ * UA = 1) (hB : UBᴴ * UB = 1) (K : CMatrix Path Path) :
    (UA ⊗ₖ UB) * K ≠ 0 ↔ K ≠ 0 := by
  have hU : (UA ⊗ₖ UB)ᴴ * (UA ⊗ₖ UB) = 1 := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Fintype.sum_prod_type, star_mul']
    have hF :
        (∑ x : Qubit, ∑ y : Qubit, star (UA x a1) * star (UB y b1) * (UA x a2 * UB y b2)) =
        (∑ x : Qubit, star (UA x a1) * UA x a2) * (∑ y : Qubit, star (UB y b1) * UB y b2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hF]
    have hA' := congrFun (congrFun hA a1) a2
    have hB' := congrFun (congrFun hB b1) b2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hA' hB'
    rw [hA', hB']
    by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb]
  constructor
  · intro h hK; exact h (by simp [hK])
  · intro h hUK
    apply h
    have h1 := congrArg (fun X => (UA ⊗ₖ UB)ᴴ * X) hUK
    dsimp only at h1
    rw [Matrix.mul_zero, ← Matrix.mul_assoc, hU, Matrix.one_mul] at h1
    exact h1

/-- **Exact `P(W) = Q(W) = |O(r, c)| / 4` Identity for ALL `IsColConstLocalUYMonomial` Unitaries!**
The row-local unitary `U_A(r) ⊗ U_B(r)` cancels identically inside the trace. -/
theorem reachedPopMatrix_eq_card_div_four_of_localUYMonomial
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) {W : JointMat}
    {U_A U_B : Bus → CMatrix Qubit Qubit} {M : JointMat}
    (hUA : ∀ r, (U_A r)ᴴ * U_A r = 1 ∧ U_A r * (U_A r)ᴴ = 1)
    (hUB : ∀ r, (U_B r)ᴴ * U_B r = 1 ∧ U_B r * (U_B r)ᴴ = 1)
    {π : Whole Bus ≃ Whole Bus} {φ : Whole Bus → ℂ} (hφ : ∀ x, ‖φ x‖ = 1)
    (hM : ∀ r c o i, (uY2ᴴ * mediatorBlock M r c * uY2) o i =
      if π (i, c) = (o, r) then φ (i, c) else 0)
    (hWM : ∀ r c, mediatorBlock W r c = (U_A r ⊗ₖ U_B r) * mediatorBlock M r c)
    (r c : Bus) :
    reachedPopMatrix ctx.ω.matrix W r c = ((uYOutSet π r c).card : ℂ) / 4 := by
  have hKronU : (U_A r ⊗ₖ U_B r)ᴴ * (U_A r ⊗ₖ U_B r) = 1 := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Fintype.sum_prod_type, star_mul']
    have hF :
        (∑ x : Qubit, ∑ y : Qubit, star (U_A r x a1) * star (U_B r y b1) * (U_A r x a2 * U_B r y b2)) =
        (∑ x : Qubit, star (U_A r x a1) * U_A r x a2) *
          (∑ y : Qubit, star (U_B r y b1) * U_B r y b2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hF]
    have hA' := congrFun (congrFun (hUA r).1 a1) a2
    have hB' := congrFun (congrFun (hUB r).1 b1) b2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hA' hB'
    rw [hA', hB']
    by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb]
  let K : CMatrix Path Path := uY2ᴴ * mediatorBlock M r c * uY2
  have hTr1 : reachedPopMatrix ctx.ω.matrix W r c = (K * omegaUY ctx.ω.matrix * Kᴴ).trace := by
    unfold reachedPopMatrix
    rw [hWM r c]
    have hCancel : ((U_A r ⊗ₖ U_B r) * mediatorBlock M r c * ctx.ω.matrix *
        ((U_A r ⊗ₖ U_B r) * mediatorBlock M r c)ᴴ).trace =
        (mediatorBlock M r c * ctx.ω.matrix * (mediatorBlock M r c)ᴴ).trace := by
      rw [Matrix.conjTranspose_mul]
      calc ((U_A r ⊗ₖ U_B r) * mediatorBlock M r c * ctx.ω.matrix *
              ((mediatorBlock M r c)ᴴ * (U_A r ⊗ₖ U_B r)ᴴ)).trace
          = ((U_A r ⊗ₖ U_B r) * (mediatorBlock M r c * ctx.ω.matrix * (mediatorBlock M r c)ᴴ) *
              (U_A r ⊗ₖ U_B r)ᴴ).trace := by simp only [Matrix.mul_assoc]
        _ = ((U_A r ⊗ₖ U_B r)ᴴ * (U_A r ⊗ₖ U_B r) *
              (mediatorBlock M r c * ctx.ω.matrix * (mediatorBlock M r c)ᴴ)).trace := by
            rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = (mediatorBlock M r c * ctx.ω.matrix * (mediatorBlock M r c)ᴴ).trace := by
            rw [hKronU, Matrix.one_mul]
    rw [hCancel]
    calc (mediatorBlock M r c * ctx.ω.matrix * (mediatorBlock M r c)ᴴ).trace
        = ((uY2 * uY2ᴴ) * (mediatorBlock M r c * ctx.ω.matrix * (mediatorBlock M r c)ᴴ)).trace := by
            rw [uY2_mul_conjTranspose_self, Matrix.one_mul]
      _ = (uY2 * (uY2ᴴ * (mediatorBlock M r c * ctx.ω.matrix * (mediatorBlock M r c)ᴴ))).trace := by
            simp only [Matrix.mul_assoc]
      _ = (uY2ᴴ * (mediatorBlock M r c * ctx.ω.matrix * (mediatorBlock M r c)ᴴ) * uY2).trace := by
            rw [Matrix.trace_mul_comm]
      _ = (K * omegaUY ctx.ω.matrix * Kᴴ).trace := by
            rw [uY2_conj_mul_prod]
  rw [hTr1]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hRow : ∀ o : Path,
      (∑ j : Path, (∑ i : Path, K o i * omegaUY ctx.ω.matrix i j) * star (K o j)) =
      if o ∈ uYOutSet π r c then (4 : ℂ)⁻¹ else 0 := by
    intro o
    by_cases ho : o ∈ uYOutSet π r c
    · rw [if_pos ho]
      simp only [uYOutSet, Finset.mem_filter, Finset.mem_univ, true_and] at ho
      set i₀ := (π.symm (o, r)).1
      have hHit : π (i₀, c) = (o, r) := by
        have : (i₀, c) = π.symm (o, r) := Prod.ext rfl ho.symm
        rw [this, Equiv.apply_symm_apply]
      have hOnly : ∀ i : Path, K o i = if i = i₀ then φ (i₀, c) else 0 := by
        intro i
        change (uY2ᴴ * mediatorBlock M r c * uY2) o i = _
        rw [hM r c o i]
        by_cases hi : i = i₀
        · subst hi; simp [hHit]
        · have hNe : π (i, c) ≠ (o, r) := by
            intro hEq
            exact hi (congrArg Prod.fst (π.injective (hEq.trans hHit.symm)))
          simp [hi, hNe]
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single i₀]
        · rw [hOnly i₀, if_pos rfl, omegaUY_diag_eq_quarter data i₀]
          have hNorm1 : φ (i₀, c) * star (φ (i₀, c)) = 1 := by
            have h1 : ‖φ (i₀, c)‖ = 1 := hφ (i₀, c)
            have h2 : Complex.normSq (φ (i₀, c)) = 1 := by
              rw [Complex.normSq_eq_norm_sq, h1]; norm_num
            rw [Complex.star_def, mul_comm, ← Complex.normSq_eq_conj_mul_self, h2]
            simp
          calc φ (i₀, c) * (4 : ℂ)⁻¹ * star (φ (i₀, c))
              = (φ (i₀, c) * star (φ (i₀, c))) * (4 : ℂ)⁻¹ := by ring
            _ = (4 : ℂ)⁻¹ := by rw [hNorm1, one_mul]
        · intro i _ hi; rw [hOnly i, if_neg hi, zero_mul]
        · intro h; exact (h (Finset.mem_univ i₀)).elim
      · intro j _ hj; rw [hOnly j, if_neg hj, star_zero, mul_zero]
      · intro h; exact (h (Finset.mem_univ i₀)).elim
    · rw [if_neg ho]
      have hZero : ∀ i : Path, K o i = 0 := by
        intro i
        change (uY2ᴴ * mediatorBlock M r c * uY2) o i = 0
        rw [hM r c o i]
        split_ifs with hEq
        · exfalso
          apply ho
          simp only [uYOutSet, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hEq, Equiv.symm_apply_apply]
        · rfl
      simp [hZero]
  simp_rw [hRow]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  ring

/-! ### Section 3: Master Theorem 1 (`cell1_row_eq_of_localUYMonomial`) -/

private lemma ann_mat_block_sum_zero {ctx : QuantumContext B} (hB1 : IsDiagonalB1 ctx)
    {W : JointMat} (hW : W ∈ ctx.G) {m₁ m₂ : Bus} (hm : m₁ ≠ m₂) :
    ∑ r : Bus, mediatorBlock W r m₁ * ctx.ω.matrix * (mediatorBlock W r m₂)ᴴ = 0 := by
  ext ⟨c1, d1⟩ ⟨c2, d2⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply,
    mediatorBlock]
  have hAnn := ann_entry_zero hB1 hW hm c1 d1 c2 d2
  rw [← hAnn]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma ann_adj_mat_block_sum_zero {ctx : QuantumContext B} (hB1 : IsDiagonalB1 ctx)
    {W : JointMat} (hW : W ∈ ctx.G) {r₁ r₂ : Bus} (hr : r₁ ≠ r₂) :
    ∑ c : Bus, (mediatorBlock W r₁ c)ᴴ * ctx.ω.matrix * mediatorBlock W r₂ c = 0 := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply,
    mediatorBlock]
  have hAnn := ann_adj_entry_zero hB1 hW hr a1 b1 a2 b2
  rw [← hAnn]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]

omit [Fintype B] [Nonempty B] in
/-- Entrywise evaluation of `K_{r, m₁} * omegaUY ω * K_{r, m₂}ᴴ` for `uY`-monomial `M`. -/
private lemma uY_prod_entry {M : JointMat} {π : Whole Bus ≃ Whole Bus} {φ : Whole Bus → ℂ}
    (hM : ∀ r c o i, (uY2ᴴ * mediatorBlock M r c * uY2) o i =
      if π (i, c) = (o, r) then φ (i, c) else 0)
    (ω : CMatrix Path Path) (r m₁ m₂ : Bus) (o₁ o₂ : Path) :
    ((uY2ᴴ * mediatorBlock M r m₁ * uY2) * omegaUY ω *
      (uY2ᴴ * mediatorBlock M r m₂ * uY2)ᴴ) o₁ o₂ =
      if o₁ ∈ uYOutSet π r m₁ ∧ o₂ ∈ uYOutSet π r m₂ then
        φ ((π.symm (o₁, r)).1, m₁) * omegaUY ω (π.symm (o₁, r)).1 (π.symm (o₂, r)).1 *
          star (φ ((π.symm (o₂, r)).1, m₂))
      else 0 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hM]
  by_cases h1 : o₁ ∈ uYOutSet π r m₁
  · by_cases h2 : o₂ ∈ uYOutSet π r m₂
    · rw [if_pos ⟨h1, h2⟩]
      simp only [uYOutSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      set i₁ := (π.symm (o₁, r)).1
      set i₂ := (π.symm (o₂, r)).1
      have hp1 : π (i₁, m₁) = (o₁, r) := by
        have : (i₁, m₁) = π.symm (o₁, r) := Prod.ext rfl h1.symm
        rw [this, Equiv.apply_symm_apply]
      have hp2 : π (i₂, m₂) = (o₂, r) := by
        have : (i₂, m₂) = π.symm (o₂, r) := Prod.ext rfl h2.symm
        rw [this, Equiv.apply_symm_apply]
      rw [Finset.sum_eq_single i₂]
      · rw [Finset.sum_eq_single i₁]
        · rw [if_pos hp1, if_pos hp2]
        · intro i _ hi
          have hNe : π (i, m₁) ≠ (o₁, r) := fun hEq =>
            hi (congrArg Prod.fst (π.injective (hEq.trans hp1.symm)))
          rw [if_neg hNe, zero_mul]
        · intro h; exact (h (Finset.mem_univ i₁)).elim
      · intro j _ hj
        have hNe : π (j, m₂) ≠ (o₂, r) := fun hEq =>
          hj (congrArg Prod.fst (π.injective (hEq.trans hp2.symm)))
        rw [if_neg hNe, star_zero, mul_zero]
      · intro h; exact (h (Finset.mem_univ i₂)).elim
    · rw [if_neg (fun h => h2 h.2)]
      apply Finset.sum_eq_zero
      intro j _
      have hNe : π (j, m₂) ≠ (o₂, r) := by
        intro hEq; apply h2
        simp only [uYOutSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hEq, Equiv.symm_apply_apply]
      simp [hNe]
  · rw [if_neg (fun h => h1 h.1)]
    apply Finset.sum_eq_zero
    intro j _
    have hZero : ∀ i : Path, (if π (i, m₁) = (o₁, r) then φ (i, m₁) else 0) = 0 := by
      intro i
      split_ifs with hEq
      · exfalso; apply h1
        simp only [uYOutSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hEq, Equiv.symm_apply_apply]
      · rfl
    simp [hZero]

private lemma oppPath_involutive (p : Path) : oppPath (oppPath p) = p := by
  rcases p with ⟨a, b⟩
  rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;> decide

/-- Core `uY`-basis structural theorem for ANY Cell-1 column `m` of ANY `IsColConstLocalUYMonomial`
unitary `W ∈ ctx.G`:
1. `|O(r₁, m)| = |O(r₂, m)| = 2`,
2. `∀ c, O(r₁, c) = O(r₂, c)` (identical `uY` output subsets in every column `c`),
3. `∀ c, reachedPopMatrix ctx.ω.matrix W r₁ c = reachedPopMatrix ctx.ω.matrix W r₂ c`. -/
theorem cell1_output_eq_of_localUYMonomial
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) {W : JointMat} (hW : W ∈ ctx.G)
    {U_A U_B : Bus → CMatrix Qubit Qubit} {M : JointMat}
    (hUA : ∀ r, (U_A r)ᴴ * U_A r = 1 ∧ U_A r * (U_A r)ᴴ = 1)
    (hUB : ∀ r, (U_B r)ᴴ * U_B r = 1 ∧ U_B r * (U_B r)ᴴ = 1)
    {π : Whole Bus ≃ Whole Bus} {φ : Whole Bus → ℂ} (hφ : ∀ x, ‖φ x‖ = 1)
    (hM : ∀ r c o i, (uY2ᴴ * mediatorBlock M r c * uY2) o i =
      if π (i, c) = (o, r) then φ (i, c) else 0)
    (hWM : ∀ r c, mediatorBlock W r c = (U_A r ⊗ₖ U_B r) * mediatorBlock M r c)
    (hConst : ∀ c r₁ r₂, mediatorBlock W r₁ c ≠ 0 → mediatorBlock W r₂ c ≠ 0 →
      U_A r₁ = U_A r₂ ∧ U_B r₁ = U_B r₂)
    {m : Bus} (hC1 : TypeIICell_C1_SUPP2_COL W m) :
    ∃ r₁ r₂ : Bus, r₁ ≠ r₂ ∧
      (∀ r : Bus, mediatorBlock W r m ≠ 0 ↔ r = r₁ ∨ r = r₂) ∧
      (uYOutSet π r₁ m).card = 2 ∧
      (uYOutSet π r₂ m).card = 2 ∧
      (∀ c : Bus, uYOutSet π r₁ c = uYOutSet π r₂ c) ∧
      (∀ c : Bus, reachedPopMatrix ctx.ω.matrix W r₁ c = reachedPopMatrix ctx.ω.matrix W r₂ c) := by
  unfold TypeIICell_C1_SUPP2_COL typeIISuppCard at hC1
  rcases Finset.card_eq_two.mp hC1 with ⟨r₁, r₂, hr12, hSuppEq⟩
  have hSuppIff : ∀ r : Bus, mediatorBlock W r m ≠ 0 ↔ r = r₁ ∨ r = r₂ := by
    intro r
    have hm' : r ∈ Finset.univ.filter (fun s : Bus => mediatorBlock W s m ≠ 0) ↔ r ∈ ({r₁, r₂} : Finset Bus) := by
      rw [hSuppEq]
    simpa [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] using hm'
  have hNz1 : mediatorBlock W r₁ m ≠ 0 := (hSuppIff r₁).mpr (Or.inl rfl)
  have hNz2 : mediatorBlock W r₂ m ≠ 0 := (hSuppIff r₂).mpr (Or.inr rfl)
  obtain ⟨hUA12, hUB12⟩ := hConst m r₁ r₂ hNz1 hNz2
  let U0 : CMatrix Path Path := U_A r₁ ⊗ₖ U_B r₁
  have hU0L : U0ᴴ * U0 = 1 := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [U0, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Fintype.sum_prod_type, star_mul']
    have hF :
        (∑ x : Qubit, ∑ y : Qubit,
          star (U_A r₁ x a1) * star (U_B r₁ y b1) * (U_A r₁ x a2 * U_B r₁ y b2)) =
        (∑ x : Qubit, star (U_A r₁ x a1) * U_A r₁ x a2) *
          (∑ y : Qubit, star (U_B r₁ y b1) * U_B r₁ y b2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hF]
    have hA' := congrFun (congrFun (hUA r₁).1 a1) a2
    have hB' := congrFun (congrFun (hUB r₁).1 b1) b2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hA' hB'
    rw [hA', hB']
    by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb]
  -- Exact 2-term `uY`-basis matrix identity for every `m' ≠ m`!
  have hTwoTerm : ∀ m' : Bus, m' ≠ m →
      (uY2ᴴ * mediatorBlock M r₁ m * uY2) * omegaUY ctx.ω.matrix *
        (uY2ᴴ * mediatorBlock M r₁ m' * uY2)ᴴ +
      (uY2ᴴ * mediatorBlock M r₂ m * uY2) * omegaUY ctx.ω.matrix *
        (uY2ᴴ * mediatorBlock M r₂ m' * uY2)ᴴ = 0 := by
    intro m' hm'
    have hSum := ann_mat_block_sum_zero data.hB1 hW (Ne.symm hm')
    have hOnlyTwo :
        (∑ r : Bus, mediatorBlock W r m * ctx.ω.matrix * (mediatorBlock W r m')ᴴ) =
        mediatorBlock W r₁ m * ctx.ω.matrix * (mediatorBlock W r₁ m')ᴴ +
        mediatorBlock W r₂ m * ctx.ω.matrix * (mediatorBlock W r₂ m')ᴴ := by
      rw [← Finset.sum_subset (Finset.subset_univ ({r₁, r₂} : Finset Bus))]
      · rw [Finset.sum_pair hr12]
      · intro r _ hrNot
        have hZr : mediatorBlock W r m = 0 := by
          by_contra hN
          exact hrNot (by simpa using (hSuppIff r).mp hN)
        simp [hZr]
    rw [hOnlyTwo, hWM r₁ m, hWM r₁ m', hWM r₂ m, hWM r₂ m', ← hUA12, ← hUB12] at hSum
    have hFactor :
        U0 * (mediatorBlock M r₁ m * ctx.ω.matrix * (mediatorBlock M r₁ m')ᴴ +
              mediatorBlock M r₂ m * ctx.ω.matrix * (mediatorBlock M r₂ m')ᴴ) * U0ᴴ = 0 := by
      simpa only [U0, Matrix.mul_add, Matrix.add_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        using hSum
    have hCancel :
        mediatorBlock M r₁ m * ctx.ω.matrix * (mediatorBlock M r₁ m')ᴴ +
        mediatorBlock M r₂ m * ctx.ω.matrix * (mediatorBlock M r₂ m')ᴴ = 0 := by
      have h1 := congrArg (fun X => U0ᴴ * X * U0) hFactor
      dsimp only at h1
      rw [Matrix.mul_zero, Matrix.zero_mul] at h1
      calc
        mediatorBlock M r₁ m * ctx.ω.matrix * (mediatorBlock M r₁ m')ᴴ +
            mediatorBlock M r₂ m * ctx.ω.matrix * (mediatorBlock M r₂ m')ᴴ
          = (U0ᴴ * U0) * (mediatorBlock M r₁ m * ctx.ω.matrix * (mediatorBlock M r₁ m')ᴴ +
              mediatorBlock M r₂ m * ctx.ω.matrix * (mediatorBlock M r₂ m')ᴴ) * (U0ᴴ * U0) := by
              rw [hU0L, Matrix.one_mul, Matrix.mul_one]
        _ = U0ᴴ * (U0 * (mediatorBlock M r₁ m * ctx.ω.matrix * (mediatorBlock M r₁ m')ᴴ +
              mediatorBlock M r₂ m * ctx.ω.matrix * (mediatorBlock M r₂ m')ᴴ) * U0ᴴ) * U0 := by
              simp only [Matrix.mul_assoc]
        _ = 0 := h1
    rw [uY2_conj_mul_prod, uY2_conj_mul_prod]
    calc
      uY2ᴴ * (mediatorBlock M r₁ m * ctx.ω.matrix * (mediatorBlock M r₁ m')ᴴ) * uY2 +
          uY2ᴴ * (mediatorBlock M r₂ m * ctx.ω.matrix * (mediatorBlock M r₂ m')ᴴ) * uY2
        = uY2ᴴ * (mediatorBlock M r₁ m * ctx.ω.matrix * (mediatorBlock M r₁ m')ᴴ +
            mediatorBlock M r₂ m * ctx.ω.matrix * (mediatorBlock M r₂ m')ᴴ) * uY2 := by
            rw [Matrix.mul_add, Matrix.add_mul]
      _ = 0 := by rw [hCancel, Matrix.mul_zero, Matrix.zero_mul]
  have hTransfer : ∀ {m' : Bus} (hm' : m' ≠ m) {o₁ o₂ : Path},
      o₁ ∈ uYOutSet π r₁ m → o₂ ∈ uYOutSet π r₁ m' →
      omegaUY ctx.ω.matrix (π.symm (o₁, r₁)).1 (π.symm (o₂, r₁)).1 ≠ 0 →
      o₁ ∈ uYOutSet π r₂ m ∧ o₂ ∈ uYOutSet π r₂ m' := by
    intro m' hm' o₁ o₂ ho₁ ho₂ hOm
    have hEq := congrFun (congrFun (hTwoTerm m' hm') o₁) o₂
    simp only [Matrix.add_apply, Matrix.zero_apply, uY_prod_entry hM] at hEq
    rw [if_pos ⟨ho₁, ho₂⟩] at hEq
    by_contra hNot
    rw [if_neg hNot, add_zero] at hEq
    have hφ1 : φ ((π.symm (o₁, r₁)).1, m) ≠ 0 := by
      intro h0; have := hφ ((π.symm (o₁, r₁)).1, m); rw [h0, norm_zero] at this; norm_num at this
    have hφ2 : star (φ ((π.symm (o₂, r₁)).1, m')) ≠ 0 := by
      intro h0; have := hφ ((π.symm (o₂, r₁)).1, m')
      rw [star_eq_zero.mp h0, norm_zero] at this; norm_num at this
    exact mul_ne_zero (mul_ne_zero hφ1 hOm) hφ2 hEq
  have hTransferSym : ∀ {m' : Bus} (hm' : m' ≠ m) {o₁ o₂ : Path},
      o₁ ∈ uYOutSet π r₂ m → o₂ ∈ uYOutSet π r₂ m' →
      omegaUY ctx.ω.matrix (π.symm (o₁, r₂)).1 (π.symm (o₂, r₂)).1 ≠ 0 →
      o₁ ∈ uYOutSet π r₁ m ∧ o₂ ∈ uYOutSet π r₁ m' := by
    intro m' hm' o₁ o₂ ho₁ ho₂ hOm
    have hEq := congrFun (congrFun (hTwoTerm m' hm') o₁) o₂
    simp only [Matrix.add_apply, Matrix.zero_apply, uY_prod_entry hM] at hEq
    by_contra hNot
    rw [if_neg hNot, zero_add, if_pos ⟨ho₁, ho₂⟩] at hEq
    have hφ1 : φ ((π.symm (o₁, r₂)).1, m) ≠ 0 := by
      intro h0; have := hφ ((π.symm (o₁, r₂)).1, m); rw [h0, norm_zero] at this; norm_num at this
    have hφ2 : star (φ ((π.symm (o₂, r₂)).1, m')) ≠ 0 := by
      intro h0; have := hφ ((π.symm (o₂, r₂)).1, m')
      rw [star_eq_zero.mp h0, norm_zero] at this; norm_num at this
    exact mul_ne_zero (mul_ne_zero hφ1 hOm) hφ2 hEq
  have hCardPos1 : 1 ≤ (uYOutSet π r₁ m).card := by
    rw [Finset.one_le_card, ← uYMonomial_block_ne_zero_iff hφ hM r₁ m]
    rw [hWM r₁ m, kron_unitary_mul_left_ne_zero (hUA r₁).1 (hUB r₁).1] at hNz1
    exact hNz1
  have hCardPos2 : 1 ≤ (uYOutSet π r₂ m).card := by
    rw [Finset.one_le_card, ← uYMonomial_block_ne_zero_iff hφ hM r₂ m]
    rw [hWM r₂ m, kron_unitary_mul_left_ne_zero (hUA r₂).1 (hUB r₂).1] at hNz2
    exact hNz2
  have hCardSum : (uYOutSet π r₁ m).card + (uYOutSet π r₂ m).card = 4 := by
    have hTot := sum_card_uYInSet_eq_four π m
    have hSub : ∑ r : Bus, (uYInSet π r m).card =
        (uYInSet π r₁ m).card + (uYInSet π r₂ m).card := by
      rw [← Finset.sum_subset (Finset.subset_univ ({r₁, r₂} : Finset Bus))]
      · rw [Finset.sum_pair hr12]
      · intro r _ hrNot
        rw [← card_uYOutSet_eq_card_uYInSet, Finset.card_eq_zero]
        apply Finset.not_nonempty_iff_eq_empty.mp
        rw [← uYMonomial_block_ne_zero_iff hφ hM r m]
        intro hN
        have hWN : mediatorBlock W r m ≠ 0 := by
          rw [hWM r m, kron_unitary_mul_left_ne_zero (hUA r).1 (hUB r).1]; exact hN
        exact hrNot (by simpa using (hSuppIff r).mp hWN)
    rw [hSub, ← card_uYOutSet_eq_card_uYInSet, ← card_uYOutSet_eq_card_uYInSet] at hTot
    exact hTot
  have hNotThreeOne : ∀ (ra rb : Bus),
      (∀ {m' : Bus}, m' ≠ m → ∀ {o₁ o₂ : Path},
        o₁ ∈ uYOutSet π ra m → o₂ ∈ uYOutSet π ra m' →
        omegaUY ctx.ω.matrix (π.symm (o₁, ra)).1 (π.symm (o₂, ra)).1 ≠ 0 →
        o₁ ∈ uYOutSet π rb m ∧ o₂ ∈ uYOutSet π rb m') →
      (uYOutSet π ra m).card = 3 → (uYOutSet π rb m).card = 1 → False := by
    intro ra rb hTr h3 h1
    have hExists : ∃ oStar : Path, oStar ∉ uYOutSet π ra m := by
      by_contra hall; push_neg at hall
      have hAll : uYOutSet π ra m = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      rw [hAll] at h3
      exact absurd h3 (by decide)
    rcases hExists with ⟨oStar, hoStar⟩
    set m' := (π.symm (oStar, ra)).2
    have hm' : m' ≠ m := fun hEq => hoStar (Finset.mem_filter.mpr ⟨Finset.mem_univ oStar, hEq⟩)
    have hoStarMem : oStar ∈ uYOutSet π ra m' := Finset.mem_filter.mpr ⟨Finset.mem_univ oStar, rfl⟩
    set jStar := (π.symm (oStar, ra)).1
    let good : Finset Path := (uYOutSet π ra m).filter fun o => (π.symm (o, ra)).1 ≠ oppPath jStar
    have hGoodCard : 2 ≤ good.card := by
      have hBadCard : ((uYOutSet π ra m).filter fun o => (π.symm (o, ra)).1 = oppPath jStar).card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro x hx y hy
        simp only [uYOutSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        have hPair : π.symm (x, ra) = π.symm (y, ra) :=
          Prod.ext (hx.2.trans hy.2.symm) (hx.1.trans hy.1.symm)
        exact congrArg Prod.fst (π.symm.injective hPair)
      have hSplit := Finset.card_filter_add_card_filter_not
        (s := uYOutSet π ra m) (p := fun o => (π.symm (o, ra)).1 = oppPath jStar)
      have hGoodEq : good = (uYOutSet π ra m).filter (fun o => ¬ (π.symm (o, ra)).1 = oppPath jStar) := rfl
      rw [← hGoodEq, h3] at hSplit
      omega
    have hSub : good ⊆ uYOutSet π rb m := by
      intro o ho
      simp only [good, Finset.mem_filter] at ho
      have hNeOpp : (π.symm (oStar, ra)).1 ≠ oppPath (π.symm (o, ra)).1 := by
        intro hEq
        apply ho.2
        have h2 := congrArg oppPath hEq
        rw [oppPath_involutive] at h2
        exact h2.symm
      exact (hTr hm' ho.1 hoStarMem (omegaUY_ne_zero_of_ne_opp data hNeOpp)).1
    have hLe := Finset.card_le_card hSub
    omega
  have hCard1 : (uYOutSet π r₁ m).card = 2 := by
    by_contra hNe2
    have hCases : ((uYOutSet π r₁ m).card = 3 ∧ (uYOutSet π r₂ m).card = 1) ∨
        ((uYOutSet π r₁ m).card = 1 ∧ (uYOutSet π r₂ m).card = 3) := by omega
    rcases hCases with ⟨h3, h1⟩ | ⟨h1, h3⟩
    · exact hNotThreeOne r₁ r₂ hTransfer h3 h1
    · exact hNotThreeOne r₂ r₁ hTransferSym h3 h1
  have hCard2 : (uYOutSet π r₂ m).card = 2 := by omega
  have hOutEqNe : ∀ m' : Bus, m' ≠ m → uYOutSet π r₁ m' = uYOutSet π r₂ m' := by
    intro m' hm'
    ext o₂
    constructor
    · intro ho₂
      set j₂ := (π.symm (o₂, r₁)).1
      have hExists : ∃ o₁ ∈ uYOutSet π r₁ m, (π.symm (o₁, r₁)).1 ≠ oppPath j₂ := by
        by_contra hall; push_neg at hall
        have hLe1 : (uYOutSet π r₁ m).card ≤ 1 := by
          refine Finset.card_le_one.mpr ?_
          intro x hx y hy
          have hx' := Finset.mem_filter.mp hx
          have hy' := Finset.mem_filter.mp hy
          have hPair : π.symm (x, r₁) = π.symm (y, r₁) :=
            Prod.ext ((hall x hx).trans (hall y hy).symm) (hx'.2.trans hy'.2.symm)
          exact congrArg Prod.fst (π.symm.injective hPair)
        omega
      rcases hExists with ⟨o₁, ho₁, hNe⟩
      have hNeOpp : j₂ ≠ oppPath (π.symm (o₁, r₁)).1 := by
        intro hEq; apply hNe
        have h2 := congrArg oppPath hEq
        rw [oppPath_involutive] at h2
        exact h2.symm
      exact (hTransfer hm' ho₁ ho₂ (omegaUY_ne_zero_of_ne_opp data hNeOpp)).2
    · intro ho₂
      set j₂ := (π.symm (o₂, r₂)).1
      have hExists : ∃ o₁ ∈ uYOutSet π r₂ m, (π.symm (o₁, r₂)).1 ≠ oppPath j₂ := by
        by_contra hall; push_neg at hall
        have hLe1 : (uYOutSet π r₂ m).card ≤ 1 := by
          refine Finset.card_le_one.mpr ?_
          intro x hx y hy
          have hx' := Finset.mem_filter.mp hx
          have hy' := Finset.mem_filter.mp hy
          have hPair : π.symm (x, r₂) = π.symm (y, r₂) :=
            Prod.ext ((hall x hx).trans (hall y hy).symm) (hx'.2.trans hy'.2.symm)
          exact congrArg Prod.fst (π.symm.injective hPair)
        omega
      rcases hExists with ⟨o₁, ho₁, hNe⟩
      have hNeOpp : j₂ ≠ oppPath (π.symm (o₁, r₂)).1 := by
        intro hEq; apply hNe
        have h2 := congrArg oppPath hEq
        rw [oppPath_involutive] at h2
        exact h2.symm
      exact (hTransferSym hm' ho₁ ho₂ (omegaUY_ne_zero_of_ne_opp data hNeOpp)).2
  have hOutEqAll : ∀ c : Bus, uYOutSet π r₁ c = uYOutSet π r₂ c := by
    intro c
    by_cases hc : c = m
    · rw [hc]
      ext o
      have hNot : o ∉ uYOutSet π r₁ m ↔ o ∉ uYOutSet π r₂ m := by
        constructor
        · intro ho1 ho2
          set c1 := (π.symm (o, r₁)).2
          have hc1 : c1 ≠ m := fun hEq => ho1 (Finset.mem_filter.mpr ⟨Finset.mem_univ o, hEq⟩)
          have hIn1 : o ∈ uYOutSet π r₁ c1 := Finset.mem_filter.mpr ⟨Finset.mem_univ o, rfl⟩
          rw [hOutEqNe c1 hc1] at hIn1
          exact hc1 ((Finset.mem_filter.mp hIn1).2.symm.trans (Finset.mem_filter.mp ho2).2)
        · intro ho2 ho1
          set c2 := (π.symm (o, r₂)).2
          have hc2 : c2 ≠ m := fun hEq => ho2 (Finset.mem_filter.mpr ⟨Finset.mem_univ o, hEq⟩)
          have hIn2 : o ∈ uYOutSet π r₂ c2 := Finset.mem_filter.mpr ⟨Finset.mem_univ o, rfl⟩
          rw [← hOutEqNe c2 hc2] at hIn2
          exact hc2 ((Finset.mem_filter.mp hIn2).2.symm.trans (Finset.mem_filter.mp ho1).2)
      tauto
    · exact hOutEqNe c hc
  refine ⟨r₁, r₂, hr12, hSuppIff, hCard1, hCard2, hOutEqAll, fun c => ?_⟩
  rw [reachedPopMatrix_eq_card_div_four_of_localUYMonomial data hUA hUB hφ hM hWM r₁ c,
      reachedPopMatrix_eq_card_div_four_of_localUYMonomial data hUA hUB hφ hM hWM r₂ c,
      hOutEqAll c]

/-- **MASTER THEOREM 1 (`cell1_row_eq_of_localUYMonomial`):**
For EVERY `IsColConstLocalUYMonomial` unitary `W ∈ ctx.G` (including all fixed-basis
`IsUYMonomialJoint` circuits AND `M_swap(S2/T8)` local-gauge circuits) and EVERY Cell-1 column `m`,
`reachedPopMatrix ctx.ω.matrix W` has two distinct identical rows `r₁ ≠ r₂`! -/
theorem cell1_row_eq_of_localUYMonomial
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) {W : JointMat} (hW : W ∈ ctx.G)
    (hLoc : IsColConstLocalUYMonomial W) {m : Bus} (hC1 : TypeIICell_C1_SUPP2_COL W m) :
    ∃ r₁ r₂ : Bus, r₁ ≠ r₂ ∧
      ∀ c : Bus, reachedPopMatrix ctx.ω.matrix W r₁ c = reachedPopMatrix ctx.ω.matrix W r₂ c := by
  rcases hLoc with ⟨U_A, U_B, M, hUA, hUB, ⟨π, φ, hφ, hM⟩, hWM, hConst⟩
  obtain ⟨r₁, r₂, hr12, _, _, _, _, hRowEq⟩ :=
    cell1_output_eq_of_localUYMonomial data hW hUA hUB hφ hM hWM hConst hC1
  exact ⟨r₁, r₂, hr12, hRowEq⟩

/-! ### Section 4: Master Theorem 2 (`augPop_false_of_row_eq_and_orderPure`) into Frozen `augPopVec_injective` -/

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- A joint unitary `W` is order-pure if every nonzero mediator block preserves the physical
order bit (`r.1 = c.1`). -/
def IsOrderPure (W : JointMat) : Prop :=
  ∀ r c : Bus, mediatorBlock W r c ≠ 0 → r.1 = c.1

private lemma reachedPopMatrix_col_sum_eq_one {ctx : QuantumContext B}
    {W : JointMat} (hU : Wᴴ * W = 1) (c : Bus) :
    ∑ r : Bus, reachedPopMatrix ctx.ω.matrix W r c = 1 := by
  have hExpand :
      (∑ r : Bus, reachedPopMatrix ctx.ω.matrix W r c) =
      ∑ p : Path, ∑ q : Path, ctx.ω.matrix p q * (Wᴴ * W) (q, c) (p, c) := by
    have hEntry : ∀ p q : Path,
        (Wᴴ * W) (q, c) (p, c) = ∑ a : Path, ∑ r : Bus, star (W (a, r) (q, c)) * W (a, r) (p, c) := by
      intro p q
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      exact Fintype.sum_prod_type (fun x : Path × Bus => star (W x (q, c)) * W x (p, c))
    simp_rw [hEntry]
    simp only [reachedPopMatrix, mediatorBlock, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    calc
      ∑ r : Bus, ∑ a : Path, ∑ q : Path,
          (∑ p : Path, W (a, r) (p, c) * ctx.ω.matrix p q) * star (W (a, r) (q, c))
        = ∑ r : Bus, ∑ a : Path, ∑ q : Path, ∑ p : Path,
            W (a, r) (p, c) * ctx.ω.matrix p q * star (W (a, r) (q, c)) := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun q _ => Finset.sum_mul _ _ _
      _ = ∑ a : Path, ∑ r : Bus, ∑ q : Path, ∑ p : Path,
            W (a, r) (p, c) * ctx.ω.matrix p q * star (W (a, r) (q, c)) := Finset.sum_comm
      _ = ∑ a : Path, ∑ q : Path, ∑ p : Path, ∑ r : Bus,
            ctx.ω.matrix p q * (star (W (a, r) (q, c)) * W (a, r) (p, c)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ q : Path, ∑ p : Path, ∑ a : Path, ∑ r : Bus,
            ctx.ω.matrix p q * (star (W (a, r) (q, c)) * W (a, r) (p, c)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
      _ = ∑ p : Path, ∑ q : Path, ∑ a : Path, ∑ r : Bus,
            ctx.ω.matrix p q * (star (W (a, r) (q, c)) * W (a, r) (p, c)) := Finset.sum_comm
      _ = ∑ p : Path, ∑ q : Path, ctx.ω.matrix p q *
            ∑ a : Path, ∑ r : Bus, star (W (a, r) (q, c)) * W (a, r) (p, c) := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            simp only [Finset.mul_sum]
  rw [hExpand, hU]
  have hDiag : ∀ p : Path,
      (∑ q : Path, ctx.ω.matrix p q * (1 : JointMat) (q, c) (p, c)) = ctx.ω.matrix p p := by
    intro p
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp; simp [hqp]
    · intro h; exact (h (Finset.mem_univ p)).elim
  simp_rw [hDiag]
  exact ctx.ω.trace_one

/-- **MASTER THEOREM 2 (`augPop_false_of_row_eq_and_orderPure`):**
Direct wire into frozen `augPopVec_injective ctx` (`chunk_r2_typeII_order_zero_gram_quartic.lean:309`).
For EVERY `ctx : QuantumContext B`, if `ctx.T` is order-pure and `reachedPopMatrix ctx.ω.matrix ctx.T`
has two distinct equal rows `r₁ ≠ r₂`, then `False`! -/
theorem augPop_false_of_row_eq_and_orderPure (ctx : QuantumContext B)
    (hPure : IsOrderPure ctx.T) {r₁ r₂ : Bus} (hr12 : r₁ ≠ r₂)
    (hRowEq : ∀ c : Bus,
      reachedPopMatrix ctx.ω.matrix ctx.T r₁ c = reachedPopMatrix ctx.ω.matrix ctx.T r₂ c) :
    False := by
  let P : CMatrix Bus Bus := reachedPopMatrix ctx.ω.matrix ctx.T
  let L : (Bus → ℂ) →ₗ[ℂ] (Bus → ℂ) := Matrix.mulVecLin P
  have hNotSurj : ¬ Function.Surjective L := by
    intro hSurj
    rcases hSurj (Pi.single r₁ (1 : ℂ)) with ⟨v, hv⟩
    have hEq12 : (L v) r₁ = (L v) r₂ := by
      simp only [L, P, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun c _ => by rw [hRowEq c]
    rw [hv, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hr12)] at hEq12
    exact one_ne_zero hEq12
  have hNotInj : ¬ Function.Injective L := fun hInj =>
    hNotSurj (LinearMap.injective_iff_surjective.mp hInj)
  have hExistsKer : ∃ v : Bus → ℂ, v ≠ 0 ∧ P.mulVec v = 0 := by
    by_contra hAll; push_neg at hAll
    apply hNotInj
    intro v₁ v₂ hEq
    have hDiff : P.mulVec (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub]
      exact sub_eq_zero.mpr hEq
    by_contra hNe
    exact hAll (v₁ - v₂) (sub_ne_zero.mpr hNe) hDiff
  rcases hExistsKer with ⟨v, hvNe, hvP⟩
  have hvOrd : orderIndicatorRows v = 0 := by
    ext q
    simp only [orderIndicatorRows, Pi.zero_apply]
    have hSumZero : ∑ r : Bus, (if r.1 = q then (P.mulVec v) r else 0) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [congrFun hvP r]; simp
    have hSwap :
        (∑ r : Bus, if r.1 = q then (P.mulVec v) r else 0) =
        ∑ c : Bus, (∑ r : Bus, if r.1 = q then P r c else 0) * v c := by
      calc
        ∑ r : Bus, (if r.1 = q then (P.mulVec v) r else 0)
          = ∑ r : Bus, ∑ c : Bus, (if r.1 = q then P r c else 0) * v c := by
              refine Finset.sum_congr rfl fun r _ => ?_
              by_cases hr : r.1 = q
              · simp [hr, Matrix.mulVec, dotProduct]
              · simp [hr]
        _ = ∑ c : Bus, ∑ r : Bus, (if r.1 = q then P r c else 0) * v c := Finset.sum_comm
        _ = ∑ c : Bus, (∑ r : Bus, if r.1 = q then P r c else 0) * v c := by
              refine Finset.sum_congr rfl fun c _ => (Finset.sum_mul _ _ _).symm
    rw [hSwap] at hSumZero
    have hTermEq :
        (∑ c : Bus, if c.1 = q then v c else 0) =
        ∑ c : Bus, (∑ r : Bus, if r.1 = q then P r c else 0) * v c := by
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : c.1 = q
      · rw [if_pos hc]
        have hCol1 : (∑ r : Bus, if r.1 = q then P r c else 0) = 1 := by
          have hEqAll : (∑ r : Bus, if r.1 = q then P r c else 0) = ∑ r : Bus, P r c := by
            refine Finset.sum_congr rfl fun r _ => ?_
            by_cases hr : r.1 = q
            · rw [if_pos hr]
            · rw [if_neg hr]
              have hBlk0 : mediatorBlock ctx.T r c = 0 := by
                by_contra hN
                exact hr ((hPure r c hN).trans hc)
              simp [P, reachedPopMatrix, hBlk0]
          rw [hEqAll]
          exact reachedPopMatrix_col_sum_eq_one (ctx.hG_unit _ ctx.hT_mem).1 c
        rw [hCol1, one_mul]
      · rw [if_neg hc]
        have hCol0 : (∑ r : Bus, if r.1 = q then P r c else 0) = 0 := by
          refine Finset.sum_eq_zero fun r _ => ?_
          split_ifs with hr
          · have hBlk0 : mediatorBlock ctx.T r c = 0 := by
              by_contra hN
              exact hc ((hPure r c hN).symm.trans hr)
            simp [P, reachedPopMatrix, hBlk0]
          · rfl
        rw [hCol0, zero_mul]
    exact hTermEq.trans hSumZero
  have hAug0 : augPopVec ctx.ω.matrix ctx.T v = augPopVec ctx.ω.matrix ctx.T 0 := by
    ext r
    · simp [augPopVec, P, hvP]
    · simp [augPopVec, hvOrd, orderIndicatorRows]
  exact hvNe (augPopVec_injective ctx hAug0)

/-- **COROLLARY (`cell1_false_of_localUYMonomial_and_orderPure`):**
NO order-pure `IsColConstLocalUYMonomial` Type-II terminal `ctx.T` can EVER have a Cell-1 column! -/
theorem cell1_false_of_localUYMonomial_and_orderPure
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    (hLoc : IsColConstLocalUYMonomial ctx.T) (hPure : IsOrderPure ctx.T)
    (m : Bus) :
    ¬ TypeIICell_C1_SUPP2_COL ctx.T m := by
  intro hC1
  obtain ⟨r₁, r₂, hr12, hRowEq⟩ :=
    cell1_row_eq_of_localUYMonomial data ctx.hT_mem hLoc hC1
  exact augPop_false_of_row_eq_and_orderPure ctx hPure hr12 hRowEq

/-! ### Section 5: Master Theorem 3 (`cell1_ppt_of_uYMonomial`) — ZERO `D`, ZERO `IsOrderPure`, ZERO `augPopVec`! -/

omit [Fintype B] [Nonempty B] in
/-- Entrywise evaluation of `K_{r₁, c}ᴴ * omegaUY ω * K_{r₂, c}` for `uY`-monomial `M`. -/
private lemma uY_adj_prod_entry {M : JointMat} {π : Whole Bus ≃ Whole Bus} {φ : Whole Bus → ℂ}
    (hM : ∀ r c o i, (uY2ᴴ * mediatorBlock M r c * uY2) o i =
      if π (i, c) = (o, r) then φ (i, c) else 0)
    (ω : CMatrix Path Path) (r₁ r₂ c : Bus) (i j : Path) :
    ((uY2ᴴ * mediatorBlock M r₁ c * uY2)ᴴ * omegaUY ω *
      (uY2ᴴ * mediatorBlock M r₂ c * uY2)) i j =
      if i ∈ uYInSet π r₁ c ∧ j ∈ uYInSet π r₂ c then
        star (φ (i, c)) * omegaUY ω (π (i, c)).1 (π (j, c)).1 * φ (j, c)
      else 0 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hM]
  by_cases h1 : i ∈ uYInSet π r₁ c
  · by_cases h2 : j ∈ uYInSet π r₂ c
    · rw [if_pos ⟨h1, h2⟩]
      simp only [uYInSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      set o₁ := (π (i, c)).1
      set o₂ := (π (j, c)).1
      have hp1 : π (i, c) = (o₁, r₁) := Prod.ext rfl h1
      have hp2 : π (j, c) = (o₂, r₂) := Prod.ext rfl h2
      rw [Finset.sum_eq_single o₂]
      · rw [Finset.sum_eq_single o₁]
        · rw [if_pos hp1, if_pos hp2]
        · intro x _ hx
          have hNe : π (i, c) ≠ (x, r₁) := fun hEq => hx (congrArg Prod.fst (hEq.symm.trans hp1))
          rw [if_neg hNe, star_zero, zero_mul]
        · intro h; exact (h (Finset.mem_univ o₁)).elim
      · intro y _ hy
        have hNe : π (j, c) ≠ (y, r₂) := fun hEq => hy (congrArg Prod.fst (hEq.symm.trans hp2))
        rw [if_neg hNe, mul_zero]
      · intro h; exact (h (Finset.mem_univ o₂)).elim
    · rw [if_neg (fun h => h2 h.2)]
      apply Finset.sum_eq_zero
      intro y _
      have hNe : π (j, c) ≠ (y, r₂) := fun hEq => h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, congrArg Prod.snd hEq⟩)
      simp [hNe]
  · rw [if_neg (fun h => h1 h.1)]
    apply Finset.sum_eq_zero
    intro y _
    have hZero : ∀ x : Path, (if π (i, c) = (x, r₁) then φ (i, c) else 0) = 0 := by
      intro x
      split_ifs with hEq
      · exfalso; exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, congrArg Prod.snd hEq⟩)
      · rfl
    simp [hZero]

omit [Fintype B] [Nonempty B] in
private lemma perRowFixedA_of_uYOutSet_eq_A {M : JointMat} {π : Whole Bus ≃ Whole Bus}
    {φ : Whole Bus → ℂ}
    (hM : ∀ r c o i, (uY2ᴴ * mediatorBlock M r c * uY2) o i =
      if π (i, c) = (o, r) then φ (i, c) else 0)
    {m : Bus} {a₀ : Qubit}
    (hLock : ∀ r : Bus, ∀ o ∈ uYOutSet π r m, o.1 = a₀) :
    IsTypeIIPerRowFixedA M m := by
  intro r
  let K : CMatrix Path Path := uY2ᴴ * mediatorBlock M r m * uY2
  refine ⟨uY a₀, fun b p =>
    ∑ b' : Qubit, ∑ i : Path, uY b' b * K (a₀, b') i * star (uY i.1 p.1) * star (uY i.2 p.2), ?_⟩
  intro a b p
  have hBlk : mediatorBlock M r m = uY2 * K * uY2ᴴ := by
    calc mediatorBlock M r m
        = (uY2 * uY2ᴴ) * mediatorBlock M r m * (uY2 * uY2ᴴ) := by
            rw [uY2_mul_conjTranspose_self, Matrix.one_mul, Matrix.mul_one]
      _ = uY2 * K * uY2ᴴ := by simp only [K, Matrix.mul_assoc]
  change mediatorBlock M r m (a, b) p = _
  rw [hBlk]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, uY2, Matrix.kroneckerMap_apply, uYMat,
    Fintype.sum_prod_type, star_mul']
  have hKZero : ∀ a' b' i, a' ≠ a₀ → K (a', b') i = 0 := by
    intro a' b' i hNe
    change (uY2ᴴ * mediatorBlock M r m * uY2) (a', b') i = 0
    rw [hM r m (a', b') i]
    split_ifs with hEq
    · exfalso
      have hMem : (a', b') ∈ uYOutSet π r m := by
        simp only [uYOutSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hEq, Equiv.symm_apply_apply]
      exact hNe (hLock r (a', b') hMem)
    · rfl
  have hStep1 : ∀ i1 i2 : Qubit,
      (∑ a' : Qubit, ∑ b' : Qubit, uY a' a * uY b' b * K (a', b') (i1, i2)) =
      uY a₀ a * ∑ b' : Qubit, uY b' b * K (a₀, b') (i1, i2) := by
    intro i1 i2
    rw [Finset.sum_eq_single a₀]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b' _ => by ring
    · intro a' _ ha'; refine Finset.sum_eq_zero fun b' _ => by rw [hKZero a' b' (i1, i2) ha', mul_zero]
    · intro h; exact (h (Finset.mem_univ a₀)).elim
  simp_rw [hStep1]
  rw [Finset.mul_sum]
  calc
    ∑ i1 : Qubit, ∑ i2 : Qubit,
        uY a₀ a * (∑ b' : Qubit, uY b' b * K (a₀, b') (i1, i2)) *
          (star (uY i1 p.1) * star (uY i2 p.2))
      = ∑ i1 : Qubit, ∑ i2 : Qubit, ∑ b' : Qubit,
          uY a₀ a * (uY b' b * K (a₀, b') (i1, i2) * star (uY i1 p.1) * star (uY i2 p.2)) := by
          refine Finset.sum_congr rfl fun i1 _ => Finset.sum_congr rfl fun i2 _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b' _ => by ring
    _ = ∑ b' : Qubit, uY a₀ a * ∑ i1 : Qubit, ∑ i2 : Qubit,
          uY b' b * K (a₀, b') (i1, i2) * star (uY i1 p.1) * star (uY i2 p.2) := by
          calc
            ∑ i1 : Qubit, ∑ i2 : Qubit, ∑ b' : Qubit,
                uY a₀ a * (uY b' b * K (a₀, b') (i1, i2) * star (uY i1 p.1) * star (uY i2 p.2))
              = ∑ i1 : Qubit, ∑ b' : Qubit, ∑ i2 : Qubit,
                  uY a₀ a * (uY b' b * K (a₀, b') (i1, i2) * star (uY i1 p.1) * star (uY i2 p.2)) :=
                  Finset.sum_congr rfl fun i1 _ => Finset.sum_comm
            _ = ∑ b' : Qubit, ∑ i1 : Qubit, ∑ i2 : Qubit,
                  uY a₀ a * (uY b' b * K (a₀, b') (i1, i2) * star (uY i1 p.1) * star (uY i2 p.2)) :=
                  Finset.sum_comm
            _ = ∑ b' : Qubit, uY a₀ a * ∑ i1 : Qubit, ∑ i2 : Qubit,
                  uY b' b * K (a₀, b') (i1, i2) * star (uY i1 p.1) * star (uY i2 p.2) := by
                  refine Finset.sum_congr rfl fun b' _ => by simp only [Finset.mul_sum]

omit [Fintype B] [Nonempty B] in
private lemma perRowFixedB_of_uYOutSet_eq_B {M : JointMat} {π : Whole Bus ≃ Whole Bus}
    {φ : Whole Bus → ℂ}
    (hM : ∀ r c o i, (uY2ᴴ * mediatorBlock M r c * uY2) o i =
      if π (i, c) = (o, r) then φ (i, c) else 0)
    {m : Bus} {b₀ : Qubit}
    (hLock : ∀ r : Bus, ∀ o ∈ uYOutSet π r m, o.2 = b₀) :
    IsTypeIIPerRowFixedB M m := by
  intro r
  let K : CMatrix Path Path := uY2ᴴ * mediatorBlock M r m * uY2
  refine ⟨uY b₀, fun a p =>
    ∑ a' : Qubit, ∑ i : Path, uY a' a * K (a', b₀) i * star (uY i.1 p.2) * star (uY i.2 p.1), ?_⟩
  intro b a p
  have hBlk : mediatorBlock M r m = uY2 * K * uY2ᴴ := by
    calc mediatorBlock M r m
        = (uY2 * uY2ᴴ) * mediatorBlock M r m * (uY2 * uY2ᴴ) := by
            rw [uY2_mul_conjTranspose_self, Matrix.one_mul, Matrix.mul_one]
      _ = uY2 * K * uY2ᴴ := by simp only [K, Matrix.mul_assoc]
  change mediatorBlock M r m (a, b) p.swap = _
  rw [hBlk]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, uY2, Matrix.kroneckerMap_apply, uYMat,
    Fintype.sum_prod_type, star_mul', Prod.fst_swap, Prod.snd_swap]
  have hKZero : ∀ a' b' i, b' ≠ b₀ → K (a', b') i = 0 := by
    intro a' b' i hNe
    change (uY2ᴴ * mediatorBlock M r m * uY2) (a', b') i = 0
    rw [hM r m (a', b') i]
    split_ifs with hEq
    · exfalso
      have hMem : (a', b') ∈ uYOutSet π r m := by
        simp only [uYOutSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hEq, Equiv.symm_apply_apply]
      exact hNe (hLock r (a', b') hMem)
    · rfl
  have hStep1 : ∀ i1 i2 : Qubit,
      (∑ a' : Qubit, ∑ b' : Qubit, uY a' a * uY b' b * K (a', b') (i1, i2)) =
      uY b₀ b * ∑ a' : Qubit, uY a' a * K (a', b₀) (i1, i2) := by
    intro i1 i2
    rw [Finset.sum_comm, Finset.sum_eq_single b₀]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a' _ => by ring
    · intro b' _ hb'; refine Finset.sum_eq_zero fun a' _ => by rw [hKZero a' b' (i1, i2) hb', mul_zero]
    · intro h; exact (h (Finset.mem_univ b₀)).elim
  simp_rw [hStep1]
  rw [Finset.mul_sum]
  calc
    ∑ i1 : Qubit, ∑ i2 : Qubit,
        uY b₀ b * (∑ a' : Qubit, uY a' a * K (a', b₀) (i1, i2)) *
          (star (uY i1 p.2) * star (uY i2 p.1))
      = ∑ i1 : Qubit, ∑ i2 : Qubit, ∑ a' : Qubit,
          uY b₀ b * (uY a' a * K (a', b₀) (i1, i2) * star (uY i1 p.2) * star (uY i2 p.1)) := by
          refine Finset.sum_congr rfl fun i1 _ => Finset.sum_congr rfl fun i2 _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a' _ => by ring
    _ = ∑ a' : Qubit, uY b₀ b * ∑ i1 : Qubit, ∑ i2 : Qubit,
          uY a' a * K (a', b₀) (i1, i2) * star (uY i1 p.2) * star (uY i2 p.1) := by
          calc
            ∑ i1 : Qubit, ∑ i2 : Qubit, ∑ a' : Qubit,
                uY b₀ b * (uY a' a * K (a', b₀) (i1, i2) * star (uY i1 p.2) * star (uY i2 p.1))
              = ∑ i1 : Qubit, ∑ a' : Qubit, ∑ i2 : Qubit,
                  uY b₀ b * (uY a' a * K (a', b₀) (i1, i2) * star (uY i1 p.2) * star (uY i2 p.1)) :=
                  Finset.sum_congr rfl fun i1 _ => Finset.sum_comm
            _ = ∑ a' : Qubit, ∑ i1 : Qubit, ∑ i2 : Qubit,
                  uY b₀ b * (uY a' a * K (a', b₀) (i1, i2) * star (uY i1 p.2) * star (uY i2 p.1)) :=
                  Finset.sum_comm
            _ = ∑ a' : Qubit, uY b₀ b * ∑ i1 : Qubit, ∑ i2 : Qubit,
                  uY a' a * K (a', b₀) (i1, i2) * star (uY i1 p.2) * star (uY i2 p.1) := by
                  refine Finset.sum_congr rfl fun a' _ => by simp only [Finset.mul_sum]

/-- Any 2-element subset `O` of `Path = Qubit × Qubit` is either Alice-locked, Bob-locked,
the diagonal pair `{(0,0), (1,1)}`, or the anti-diagonal pair `{(0,1), (1,0)}`. -/
private lemma path_card_two_cases (O : Finset Path) (hCard : O.card = 2) :
    (∃ a₀ : Qubit, ∀ o ∈ O, o.1 = a₀) ∨
    (∃ b₀ : Qubit, ∀ o ∈ O, o.2 = b₀) ∨
    O = ({(0, 0), oppPath (0, 0)} : Finset Path) ∨
    O = ({(1, 0), oppPath (1, 0)} : Finset Path) := by
  rcases Finset.card_eq_two.mp hCard with ⟨⟨a1, b1⟩, ⟨a2, b2⟩, hne, rfl⟩
  rcases qubit_cases a1 with rfl | rfl <;> rcases qubit_cases b1 with rfl | rfl <;>
    rcases qubit_cases a2 with rfl | rfl <;> rcases qubit_cases b2 with rfl | rfl
  · exact (hne rfl).elim
  · exact Or.inl ⟨0, by simp⟩
  · exact Or.inr (Or.inl ⟨0, by simp⟩)
  · right; right; left; decide
  · exact Or.inl ⟨0, by simp⟩
  · exact (hne rfl).elim
  · right; right; right; decide
  · exact Or.inr (Or.inl ⟨1, by simp⟩)
  · exact Or.inr (Or.inl ⟨0, by simp⟩)
  · right; right; right; decide
  · exact (hne rfl).elim
  · exact Or.inl ⟨1, by simp⟩
  · right; right; left; decide
  · exact Or.inr (Or.inl ⟨1, by simp⟩)
  · exact Or.inl ⟨1, by simp⟩
  · exact (hne rfl).elim

/-- Frobenius norm squared of `K_{r₁, c}ᴴ * omegaUY ω * K_{r₂, c}` for a 2-element opposite-corner
set `O = {p, oppPath p}`. -/
private lemma frob_norm_sq_opp_pair {M : JointMat} {π : Whole Bus ≃ Whole Bus} {φ : Whole Bus → ℂ}
    (hφ : ∀ x, ‖φ x‖ = 1)
    (hM : ∀ r c o i, (uY2ᴴ * mediatorBlock M r c * uY2) o i =
      if π (i, c) = (o, r) then φ (i, c) else 0)
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    {r₁ r₂ c : Bus} {p : Path}
    (hO1 : uYOutSet π r₁ c = ({p, oppPath p} : Finset Path))
    (hO2 : uYOutSet π r₂ c = ({p, oppPath p} : Finset Path)) :
    (∑ i : Path, ∑ j : Path,
      ‖((uY2ᴴ * mediatorBlock M r₁ c * uY2)ᴴ * omegaUY ctx.ω.matrix *
        (uY2ᴴ * mediatorBlock M r₂ c * uY2)) i j‖ ^ 2) =
      (1 / 8 : ℝ) + 2 * ‖omegaUY ctx.ω.matrix p (oppPath p)‖ ^ 2 := by
  have hNormEntry : ∀ i j : Path,
      ‖((uY2ᴴ * mediatorBlock M r₁ c * uY2)ᴴ * omegaUY ctx.ω.matrix *
        (uY2ᴴ * mediatorBlock M r₂ c * uY2)) i j‖ ^ 2 =
      if i ∈ uYInSet π r₁ c ∧ j ∈ uYInSet π r₂ c then
        ‖omegaUY ctx.ω.matrix (π (i, c)).1 (π (j, c)).1‖ ^ 2
      else 0 := by
    intro i j
    rw [uY_adj_prod_entry hM]
    split_ifs
    · simp only [norm_mul, norm_star, hφ, one_mul, mul_one]
    · simp
  simp_rw [hNormEntry]
  have hFilter :
      (∑ i : Path, ∑ j : Path,
        if i ∈ uYInSet π r₁ c ∧ j ∈ uYInSet π r₂ c then
          ‖omegaUY ctx.ω.matrix (π (i, c)).1 (π (j, c)).1‖ ^ 2 else 0) =
      ∑ i ∈ uYInSet π r₁ c, ∑ j ∈ uYInSet π r₂ c,
        ‖omegaUY ctx.ω.matrix (π (i, c)).1 (π (j, c)).1‖ ^ 2 := by
    have h1 : ∀ i : Path,
        (∑ j : Path, if i ∈ uYInSet π r₁ c ∧ j ∈ uYInSet π r₂ c then
          ‖omegaUY ctx.ω.matrix (π (i, c)).1 (π (j, c)).1‖ ^ 2 else 0) =
        if i ∈ uYInSet π r₁ c then
          ∑ j ∈ uYInSet π r₂ c, ‖omegaUY ctx.ω.matrix (π (i, c)).1 (π (j, c)).1‖ ^ 2
        else 0 := by
      intro i
      by_cases hi : i ∈ uYInSet π r₁ c
      · simp [hi]
      · simp [hi]
    simp_rw [h1]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hFilter]
  have hReindex1 :
      (∑ i ∈ uYInSet π r₁ c, ∑ j ∈ uYInSet π r₂ c,
        ‖omegaUY ctx.ω.matrix (π (i, c)).1 (π (j, c)).1‖ ^ 2) =
      ∑ o₁ ∈ uYOutSet π r₁ c, ∑ o₂ ∈ uYOutSet π r₂ c, ‖omegaUY ctx.ω.matrix o₁ o₂‖ ^ 2 := by
    refine Finset.sum_bij (fun i _ => (π (i, c)).1) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [uYInSet, uYOutSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hEq : ((π (i, c)).1, r₁) = π (i, c) := Prod.ext rfl hi.symm
      rw [hEq, Equiv.symm_apply_apply]
    · intro i₁ hi₁ i₂ hi₂ hEq
      simp only [uYInSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      exact congrArg Prod.fst (π.injective (Prod.ext hEq (hi₁.trans hi₂.symm)))
    · intro o ho
      simp only [uYInSet, uYOutSet, Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢
      refine ⟨(π.symm (o, r₁)).1, ?_, ?_⟩
      · have hEq : ((π.symm (o, r₁)).1, c) = π.symm (o, r₁) := Prod.ext rfl ho.symm
        rw [hEq, Equiv.apply_symm_apply]
      · have hEq : ((π.symm (o, r₁)).1, c) = π.symm (o, r₁) := Prod.ext rfl ho.symm
        rw [hEq, Equiv.apply_symm_apply]
    · intro i _
      refine Finset.sum_bij (fun j _ => (π (j, c)).1) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [uYInSet, uYOutSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have hEq : ((π (j, c)).1, r₂) = π (j, c) := Prod.ext rfl hj.symm
        rw [hEq, Equiv.symm_apply_apply]
      · intro j₁ hj₁ j₂ hj₂ hEq
        simp only [uYInSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        exact congrArg Prod.fst (π.injective (Prod.ext hEq (hj₁.trans hj₂.symm)))
      · intro o ho
        simp only [uYInSet, uYOutSet, Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢
        refine ⟨(π.symm (o, r₂)).1, ?_, ?_⟩
        · have hEq : ((π.symm (o, r₂)).1, c) = π.symm (o, r₂) := Prod.ext rfl ho.symm
          rw [hEq, Equiv.apply_symm_apply]
        · have hEq : ((π.symm (o, r₂)).1, c) = π.symm (o, r₂) := Prod.ext rfl ho.symm
          rw [hEq, Equiv.apply_symm_apply]
      · intro j _; rfl
  rw [hReindex1, hO1, hO2]
  have hpNe : p ≠ oppPath p := by
    rcases p with ⟨a, b⟩
    rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;> decide
  rw [Finset.sum_pair hpNe, Finset.sum_pair hpNe, Finset.sum_pair hpNe]
  rw [omegaUY_diag_eq_quarter data p, omegaUY_diag_eq_quarter data (oppPath p)]
  have hSymNorm : ‖omegaUY ctx.ω.matrix (oppPath p) p‖ = ‖omegaUY ctx.ω.matrix p (oppPath p)‖ := by
    rw [omegaUY_hermitian ctx.ω.positive.1, norm_star]
  rw [hSymNorm]
  norm_num
  ring

/-- Unified refutation of an opposite-corner Cell-1 output set `{p, oppPath p}` using `hAnn(Wᴴ)`,
`data.hGap` (Subcase B2), `4 > 2` (Subcase B1a), and `|r₁⟩⟨r₃|` + `omegaUY_compl_ne_zero` (Subcase B1b). -/
private lemma cell1_opp_pair_false
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) {W : JointMat} (hW : W ∈ ctx.G)
    {π : Whole Bus ≃ Whole Bus} {φ : Whole Bus → ℂ} (hφ : ∀ x, ‖φ x‖ = 1)
    (hM : ∀ r c o i, (uY2ᴴ * mediatorBlock W r c * uY2) o i =
      if π (i, c) = (o, r) then φ (i, c) else 0)
    {m r₁ r₂ : Bus} (hr12 : r₁ ≠ r₂)
    (hOutEq : ∀ c : Bus, uYOutSet π r₁ c = uYOutSet π r₂ c)
    (hEmptyOther : ∀ r : Bus, r ≠ r₁ → r ≠ r₂ → uYOutSet π r m = ∅)
    {p q : Path} (hpq1 : q ≠ p) (hpq2 : q ≠ oppPath p)
    (hAll4 : ∀ o : Path, o = p ∨ o = oppPath p ∨ o = q ∨ o = oppPath q)
    (hGapPQ : ‖omegaUY ctx.ω.matrix p (oppPath p)‖ ≠ ‖omegaUY ctx.ω.matrix q (oppPath q)‖)
    (hpDef : uYOutSet π r₁ m = ({p, oppPath p} : Finset Path)) :
    False := by
  have hpNe : p ≠ oppPath p := by
    rcases p with ⟨a, b⟩
    rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;> decide
  have hqNe : q ≠ oppPath q := by
    rcases q with ⟨a, b⟩
    rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;> decide
  have hqOpp1 : oppPath q ≠ p := fun h => hpq2 (by rw [← oppPath_involutive q, h])
  have hqOpp2 : oppPath q ≠ oppPath p := fun h => hpq1 (by rw [← oppPath_involutive q, h, oppPath_involutive])
  have hpDef2 : uYOutSet π r₂ m = ({p, oppPath p} : Finset Path) := (hOutEq m).symm.trans hpDef
  have hpIn1 : p ∈ uYOutSet π r₁ m := by rw [hpDef]; simp
  have hpOppIn1 : oppPath p ∈ uYOutSet π r₁ m := by rw [hpDef]; simp
  have hpIn2 : p ∈ uYOutSet π r₂ m := by rw [hpDef2]; simp
  have hpOppIn2 : oppPath p ∈ uYOutSet π r₂ m := by rw [hpDef2]; simp
  have hqNot : q ∉ uYOutSet π r₁ m := by rw [hpDef]; simp [hpq1, hpq2]
  have hqOppNot : oppPath q ∉ uYOutSet π r₁ m := by rw [hpDef]; simp [hqOpp1, hqOpp2]
  set m' := (π.symm (q, r₁)).2
  set m'' := (π.symm (oppPath q, r₁)).2
  have hm' : m' ≠ m := fun hEq => hqNot (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hEq⟩)
  have hm'' : m'' ≠ m := fun hEq => hqOppNot (Finset.mem_filter.mpr ⟨Finset.mem_univ (oppPath q), hEq⟩)
  have hZeroRest : ∀ c : Bus, c ≠ m → c ≠ m' → c ≠ m'' → uYOutSet π r₁ c = ∅ := by
    intro c hcm hcm' hcm''
    rw [Finset.eq_empty_iff_forall_notMem]
    intro o ho
    have hcEq : (π.symm (o, r₁)).2 = c := (Finset.mem_filter.mp ho).2
    rcases hAll4 o with rfl | rfl | rfl | rfl
    · exact hcm (hcEq.symm.trans (Finset.mem_filter.mp hpIn1).2)
    · exact hcm (hcEq.symm.trans (Finset.mem_filter.mp hpOppIn1).2)
    · exact hcm' hcEq.symm
    · exact hcm'' hcEq.symm
  let T : Bus → CMatrix Path Path := fun c =>
    (uY2ᴴ * mediatorBlock W r₁ c * uY2)ᴴ * omegaUY ctx.ω.matrix *
      (uY2ᴴ * mediatorBlock W r₂ c * uY2)
  have hTSum : ∑ c : Bus, T c = 0 := by
    have h0 := ann_adj_mat_block_sum_zero data.hB1 hW hr12
    have h1 := congrArg (fun X => uY2ᴴ * X * uY2) h0
    dsimp only at h1
    rw [Matrix.mul_zero, Matrix.zero_mul, Finset.mul_sum, Finset.sum_mul] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun c _ => uY2_conj_adj_mul_prod _ _ _
  have hTZeroRest : ∀ c : Bus, c ≠ m → c ≠ m' → c ≠ m'' → T c = 0 := by
    intro c hcm hcm' hcm''
    ext i j
    dsimp only [T]
    rw [uY_adj_prod_entry hM, Matrix.zero_apply]
    split_ifs with hIn
    · exfalso
      have hMem : (π (i, c)).1 ∈ uYOutSet π r₁ c := by
        have hi := (Finset.mem_filter.mp hIn.1).2
        have hEq : ((π (i, c)).1, r₁) = π (i, c) := Prod.ext rfl hi.symm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hEq, Equiv.symm_apply_apply]⟩
      rw [hZeroRest c hcm hcm' hcm''] at hMem
      exact Finset.notMem_empty _ hMem
    · rfl
  by_cases hmm : m' = m''
  · -- Subcase B2 (`m' = m''`): `T m + T m' = 0` ⇒ Frobenius norm equality contradicts `hGapPQ`!
    have hO1m' : uYOutSet π r₁ m' = ({q, oppPath q} : Finset Path) := by
      ext o
      simp only [Finset.mem_insert, Finset.mem_singleton, uYOutSet, Finset.mem_filter,
        Finset.mem_univ, true_and]
      rcases hAll4 o with rfl | rfl | rfl | rfl
      · exact ⟨fun h => (hm' (h.symm.trans (Finset.mem_filter.mp hpIn1).2)).elim,
               fun h => by rcases h with h1 | h2; exact (hpq1 h1.symm).elim; exact (hqOpp1 h2.symm).elim⟩
      · exact ⟨fun h => (hm' (h.symm.trans (Finset.mem_filter.mp hpOppIn1).2)).elim,
               fun h => by rcases h with h1 | h2; exact (hpq2 h1.symm).elim; exact (hqOpp2 h2.symm).elim⟩
      · exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
      · exact ⟨fun _ => Or.inr rfl, fun _ => hmm.symm⟩
    have hO2m' : uYOutSet π r₂ m' = ({q, oppPath q} : Finset Path) := (hOutEq m').symm.trans hO1m'
    have hPairSum : T m + T m' = 0 := by
      rw [← Finset.sum_pair (Ne.symm hm'), Finset.sum_subset (Finset.subset_univ _)]
      · exact hTSum
      · intro c _ hcNot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcNot
        exact hTZeroRest c hcNot.1 hcNot.2 (by rw [← hmm]; exact hcNot.2)
    have hNeg : T m = -T m' := eq_neg_of_add_eq_zero_left hPairSum
    have hFrobEq :
        (∑ i : Path, ∑ j : Path, ‖T m i j‖ ^ 2) = ∑ i : Path, ∑ j : Path, ‖T m' i j‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hNeg, Matrix.neg_apply, norm_neg]
    rw [frob_norm_sq_opp_pair hφ hM data hpDef hpDef2,
        frob_norm_sq_opp_pair hφ hM data hO1m' hO2m'] at hFrobEq
    have hSq : ‖omegaUY ctx.ω.matrix p (oppPath p)‖ ^ 2 = ‖omegaUY ctx.ω.matrix q (oppPath q)‖ ^ 2 := by
      linarith
    have hNormEq : ‖omegaUY ctx.ω.matrix p (oppPath p)‖ = ‖omegaUY ctx.ω.matrix q (oppPath q)‖ := by
      have h1 : 0 ≤ ‖omegaUY ctx.ω.matrix p (oppPath p)‖ := norm_nonneg _
      have h2 : 0 ≤ ‖omegaUY ctx.ω.matrix q (oppPath q)‖ := norm_nonneg _
      nlinarith
    exact hGapPQ hNormEq
  · -- Subcase B1 (`m' ≠ m''`): `T m + T m' + T m'' = 0`!
    have hTriSum : T m + T m' + T m'' = 0 := by
      have hEqS : ∑ c ∈ ({m, m', m''} : Finset Bus), T c = T m + T m' + T m'' := by
        rw [Finset.sum_insert (by simp [Ne.symm hm', Ne.symm hm'']),
            Finset.sum_pair hmm, add_assoc]
      rw [← hEqS, Finset.sum_subset (Finset.subset_univ _)]
      · exact hTSum
      · intro c _ hcNot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcNot
        exact hTZeroRest c hcNot.1 hcNot.2.1 hcNot.2.2
    have hO1m' : uYOutSet π r₁ m' = ({q} : Finset Path) := by
      ext o
      simp only [Finset.mem_singleton, uYOutSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hAll4 o with rfl | rfl | rfl | rfl
      · exact ⟨fun h => (hm' (h.symm.trans (Finset.mem_filter.mp hpIn1).2)).elim, fun h => (hpq1 h.symm).elim⟩
      · exact ⟨fun h => (hm' (h.symm.trans (Finset.mem_filter.mp hpOppIn1).2)).elim, fun h => (hpq2 h.symm).elim⟩
      · exact ⟨fun _ => rfl, fun _ => rfl⟩
      · exact ⟨fun h => (hmm h.symm).elim, fun h => (hqNe h.symm).elim⟩
    have hO1m'' : uYOutSet π r₁ m'' = ({oppPath q} : Finset Path) := by
      ext o
      simp only [Finset.mem_singleton, uYOutSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hAll4 o with rfl | rfl | rfl | rfl
      · exact ⟨fun h => (hm'' (h.symm.trans (Finset.mem_filter.mp hpIn1).2)).elim, fun h => (hqOpp1 h.symm).elim⟩
      · exact ⟨fun h => (hm'' (h.symm.trans (Finset.mem_filter.mp hpOppIn1).2)).elim, fun h => (hqOpp2 h.symm).elim⟩
      · exact ⟨fun h => (hmm h).elim, fun h => (hqNe h).elim⟩
      · exact ⟨fun _ => rfl, fun _ => rfl⟩
    have hCardIn1m' : (uYInSet π r₁ m').card = 1 := by
      rw [← card_uYOutSet_eq_card_uYInSet, hO1m', Finset.card_singleton]
    have hCardIn2m' : (uYInSet π r₂ m').card = 1 := by
      rw [← card_uYOutSet_eq_card_uYInSet, ← hOutEq m', hO1m', Finset.card_singleton]
    have hCardIn1m'' : (uYInSet π r₁ m'').card = 1 := by
      rw [← card_uYOutSet_eq_card_uYInSet, hO1m'', Finset.card_singleton]
    have hCardIn2m'' : (uYInSet π r₂ m'').card = 1 := by
      rw [← card_uYOutSet_eq_card_uYInSet, ← hOutEq m'', hO1m'', Finset.card_singleton]
    rcases Finset.card_eq_one.mp hCardIn1m' with ⟨a', ha'⟩
    rcases Finset.card_eq_one.mp hCardIn2m' with ⟨b', hb'⟩
    rcases Finset.card_eq_one.mp hCardIn1m'' with ⟨a'', ha''⟩
    rcases Finset.card_eq_one.mp hCardIn2m'' with ⟨b'', hb''⟩
    have hCover : ∀ i j : Path, T m i j ≠ 0 → (i = a' ∧ j = b') ∨ (i = a'' ∧ j = b'') := by
      intro i j hNe
      have hSumIJ := congrFun (congrFun hTriSum i) j
      simp only [Matrix.add_apply, Matrix.zero_apply] at hSumIJ
      by_contra hNeither
      push_neg at hNeither
      have hZ1 : T m' i j = 0 := by
        dsimp only [T]
        rw [uY_adj_prod_entry hM, if_neg]
        intro hIn; rw [ha', hb', Finset.mem_singleton, Finset.mem_singleton] at hIn
        exact hNeither.1 hIn.1 hIn.2
      have hZ2 : T m'' i j = 0 := by
        dsimp only [T]
        rw [uY_adj_prod_entry hM, if_neg]
        intro hIn; rw [ha'', hb'', Finset.mem_singleton, Finset.mem_singleton] at hIn
        exact hNeither.2 hIn.1 hIn.2
      rw [hZ1, hZ2, add_zero, add_zero] at hSumIJ
      exact hNe hSumIJ
    set ip1 := (π.symm (p, r₁)).1
    set iq1 := (π.symm (oppPath p, r₁)).1
    set ip2 := (π.symm (p, r₂)).1
    set iq2 := (π.symm (oppPath p, r₂)).1
    have hHit_ip1 : π (ip1, m) = (p, r₁) := by
      have hEq : (ip1, m) = π.symm (p, r₁) := Prod.ext rfl (Finset.mem_filter.mp hpIn1).2.symm
      rw [hEq, Equiv.apply_symm_apply]
    have hHit_iq1 : π (iq1, m) = (oppPath p, r₁) := by
      have hEq : (iq1, m) = π.symm (oppPath p, r₁) := Prod.ext rfl (Finset.mem_filter.mp hpOppIn1).2.symm
      rw [hEq, Equiv.apply_symm_apply]
    have hHit_ip2 : π (ip2, m) = (p, r₂) := by
      have hEq : (ip2, m) = π.symm (p, r₂) := Prod.ext rfl (Finset.mem_filter.mp hpIn2).2.symm
      rw [hEq, Equiv.apply_symm_apply]
    have hHit_iq2 : π (iq2, m) = (oppPath p, r₂) := by
      have hEq : (iq2, m) = π.symm (oppPath p, r₂) := Prod.ext rfl (Finset.mem_filter.mp hpOppIn2).2.symm
      rw [hEq, Equiv.apply_symm_apply]
    have hNe1 : ip1 ≠ iq1 := fun h => hpNe (congrArg Prod.fst (hHit_ip1.symm.trans (by rw [h, hHit_iq1])))
    have hNe2 : ip2 ≠ iq2 := fun h => hpNe (congrArg Prod.fst (hHit_ip2.symm.trans (by rw [h, hHit_iq2])))
    have hφNe : ∀ x, φ x ≠ 0 := fun x h0 => by
      have := hφ x; rw [h0, norm_zero] at this; norm_num at this
    have hTmNz : ∀ (i j : Path) (o₁ o₂ : Path),
        π (i, m) = (o₁, r₁) → π (j, m) = (o₂, r₂) →
        omegaUY ctx.ω.matrix o₁ o₂ ≠ 0 → T m i j ≠ 0 := by
      intro i j o₁ o₂ h1 h2 hOm
      dsimp only [T]
      rw [uY_adj_prod_entry hM, if_pos ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.snd h1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.snd h2⟩⟩]
      rw [h1, h2]
      exact mul_ne_zero (mul_ne_zero (star_ne_zero.mpr (hφNe _)) hOm) (hφNe _)
    have hDiag1 := hCover ip1 ip2 (hTmNz ip1 ip2 p p hHit_ip1 hHit_ip2 (by rw [omegaUY_diag_eq_quarter data]; norm_num))
    have hDiag2 := hCover iq1 iq2 (hTmNz iq1 iq2 (oppPath p) (oppPath p) hHit_iq1 hHit_iq2 (by rw [omegaUY_diag_eq_quarter data]; norm_num))
    by_cases hOm0 : omegaUY ctx.ω.matrix p (oppPath p) = 0
    · -- Case B1b: `a' ≠ a''`, pick `r₃ ∉ {r₁, r₂}` hitting `m'` and apply `hAnn(Wᴴ)` on `|r₁⟩⟨r₃|`!
      have haNe : a' ≠ a'' := by
        rcases hDiag1 with ⟨h1a, _⟩ | ⟨h1a, _⟩ <;> rcases hDiag2 with ⟨h2a, _⟩ | ⟨h2a, _⟩
        · exact (hNe1 (h1a.trans h2a.symm)).elim
        · rw [← h1a, ← h2a]; exact hNe1
        · rw [← h1a, ← h2a]; exact hNe1.symm
        · exact (hNe1 (h1a.trans h2a.symm)).elim
      have hExists3 : ∃ r₃ : Bus, r₃ ≠ r₁ ∧ r₃ ≠ r₂ ∧ (uYInSet π r₃ m').Nonempty := by
        by_contra hall; push_neg at hall
        have hSum4 := sum_card_uYInSet_eq_four π m'
        have hSub : ∑ r : Bus, (uYInSet π r m').card =
            (uYInSet π r₁ m').card + (uYInSet π r₂ m').card := by
          rw [← Finset.sum_subset (Finset.subset_univ ({r₁, r₂} : Finset Bus))]
          · rw [Finset.sum_pair hr12]
          · intro r _ hrNot
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hrNot
            rw [Finset.card_eq_zero]
            exact hall r hrNot.1 hrNot.2
        rw [hSub, hCardIn1m', hCardIn2m'] at hSum4
        omega
      rcases hExists3 with ⟨r₃, hr31, hr32, ⟨k₃, hk₃⟩⟩
      have h0 := ann_adj_mat_block_sum_zero data.hB1 hW (Ne.symm hr31)
      have h1 := congrArg (fun X => (uY2ᴴ * X * uY2) a' k₃) h0
      dsimp only at h1
      rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply, Finset.mul_sum, Finset.sum_mul,
          Matrix.sum_apply] at h1
      have hOnlyM' :
          (∑ c : Bus, (uY2ᴴ * ((mediatorBlock W r₁ c)ᴴ * ctx.ω.matrix * mediatorBlock W r₃ c) * uY2) a' k₃) =
          ((uY2ᴴ * mediatorBlock W r₁ m' * uY2)ᴴ * omegaUY ctx.ω.matrix *
            (uY2ᴴ * mediatorBlock W r₃ m' * uY2)) a' k₃ := by
        have hRewrite : ∀ c : Bus,
            (uY2ᴴ * ((mediatorBlock W r₁ c)ᴴ * ctx.ω.matrix * mediatorBlock W r₃ c) * uY2) =
            (uY2ᴴ * mediatorBlock W r₁ c * uY2)ᴴ * omegaUY ctx.ω.matrix *
              (uY2ᴴ * mediatorBlock W r₃ c * uY2) := fun c => (uY2_conj_adj_mul_prod _ _ _).symm
        simp_rw [hRewrite]
        rw [Finset.sum_eq_single m']
        · intro c _ hcm'
          rw [uY_adj_prod_entry hM, if_neg]
          intro hIn
          by_cases hcm : c = m
          · rw [hcm] at hIn
            have hMem : (π (k₃, m)).1 ∈ uYOutSet π r₃ m := by
              have hk := (Finset.mem_filter.mp hIn.2).2
              have hEq : ((π (k₃, m)).1, r₃) = π (k₃, m) := Prod.ext rfl hk.symm
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hEq, Equiv.symm_apply_apply]⟩
            rw [hEmptyOther r₃ hr31 hr32] at hMem
            exact Finset.notMem_empty _ hMem
          · by_cases hcm'' : c = m''
            · rw [hcm''] at hIn
              have haEq : a' = a'' := Finset.mem_singleton.mp (by rw [← ha'']; exact hIn.1)
              exact haNe haEq
            · have hMem : (π (a', c)).1 ∈ uYOutSet π r₁ c := by
                have ha := (Finset.mem_filter.mp hIn.1).2
                have hEq : ((π (a', c)).1, r₁) = π (a', c) := Prod.ext rfl ha.symm
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hEq, Equiv.symm_apply_apply]⟩
              rw [hZeroRest c hcm hcm' hcm''] at hMem
              exact Finset.notMem_empty _ hMem
        · intro h; exact (h (Finset.mem_univ m')).elim
      rw [hOnlyM', uY_adj_prod_entry hM, if_pos ⟨by rw [ha']; exact Finset.mem_singleton_self a', hk₃⟩] at h1
      have hO1Eq : (π (a', m')).1 = q := by
        have haMem : a' ∈ uYInSet π r₁ m' := by rw [ha']; exact Finset.mem_singleton_self a'
        have ha : (π (a', m')).2 = r₁ := (Finset.mem_filter.mp haMem).2
        have hMem : (π (a', m')).1 ∈ uYOutSet π r₁ m' := by
          have hEq : ((π (a', m')).1, r₁) = π (a', m') := Prod.ext rfl ha.symm
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hEq, Equiv.symm_apply_apply]⟩
        rw [hO1m', Finset.mem_singleton] at hMem
        exact hMem
      rw [hO1Eq] at h1
      have hOmNe : omegaUY ctx.ω.matrix q (π (k₃, m')).1 ≠ 0 :=
        omegaUY_compl_ne_zero data hOm0 hpq1 hpq2 _
      exact mul_ne_zero (mul_ne_zero (star_ne_zero.mpr (hφNe _)) hOmNe) (hφNe _) h1
    · -- Case B1a: `(ip1, iq2)` is ALSO nonzero, contradicting `|{(a', b'), (a'', b'')}| ≤ 2`!
      have hOff := hCover ip1 iq2 (hTmNz ip1 iq2 p (oppPath p) hHit_ip1 hHit_iq2 hOm0)
      rcases hDiag1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hDiag2 with ⟨h1, _⟩ | ⟨rfl, rfl⟩
        · exact hNe1 h1.symm
        · rcases hOff with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hNe2 h2.symm
          · exact hNe1 h1
      · rcases hDiag2 with ⟨rfl, rfl⟩ | ⟨h1, _⟩
        · rcases hOff with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hNe1 h1
          · exact hNe2 h2.symm
        · exact hNe1 h1.symm

/-- **MASTER THEOREM 3 (`cell1_ppt_of_uYMonomial`) — ZERO `D`, ZERO `IsOrderPure`, ZERO `augPopVec`!**
Pure `hAnn(W) + hAnn(Wᴴ) + TypeIIContextData` proves that EVERY Cell-1 column `m` of EVERY
`IsUYMonomialJoint` unitary `W ∈ ctx.G` is either `IsTypeIIPerRowFixedA` or `IsTypeIIPerRowFixedB`,
hence its summed readout `partialTraceRight (W * (ω ⊗ |m⟩⟨m|) * Wᴴ)` is unconditionally PPT! -/
theorem cell1_ppt_of_uYMonomial
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) {W : JointMat} (hW : W ∈ ctx.G)
    (hUY : IsUYMonomialJoint W) {m : Bus} (hC1 : TypeIICell_C1_SUPP2_COL W m) :
    (Classification.partialTranspose (partialTraceRight
      (W * (ctx.ω.matrix ⊗ₖ matUnit m m) * Wᴴ))).PosSemidef := by
  rcases hUY with ⟨π, φ, hφ, hM⟩
  have hLoc1 : ∀ r c, mediatorBlock W r c =
      ((1 : CMatrix Qubit Qubit) ⊗ₖ (1 : CMatrix Qubit Qubit)) * mediatorBlock W r c := by
    intro r c
    have h1 : ((1 : CMatrix Qubit Qubit) ⊗ₖ (1 : CMatrix Qubit Qubit)) = (1 : CMatrix Path Path) := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;>
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ha, hb]
    rw [h1, Matrix.one_mul]
  obtain ⟨r₁, r₂, hr12, hSuppIff, hCard1, _, hOutEq, _⟩ :=
    cell1_output_eq_of_localUYMonomial data hW
      (fun _ => ⟨by simp, by simp⟩) (fun _ => ⟨by simp, by simp⟩)
      hφ hM hLoc1 (fun _ _ _ _ _ => ⟨rfl, rfl⟩) hC1
  have hEmptyOther : ∀ r : Bus, r ≠ r₁ → r ≠ r₂ → uYOutSet π r m = ∅ := by
    intro r h1 h2
    rw [Finset.eq_empty_iff_forall_notMem]
    intro o ho
    have hNz : mediatorBlock W r m ≠ 0 := (uYMonomial_block_ne_zero_iff hφ hM r m).mpr ⟨o, ho⟩
    rcases (hSuppIff r).mp hNz with rfl | rfl
    · exact h1 rfl
    · exact h2 rfl
  rcases path_card_two_cases (uYOutSet π r₁ m) hCard1 with
    ⟨a₀, hA⟩ | ⟨b₀, hB⟩ | hDiag | hAnti
  · apply IsTypeIIPerRowFixedA.ppt
    refine perRowFixedA_of_uYOutSet_eq_A hM (a₀ := a₀) ?_
    intro r o ho
    by_cases h1 : r = r₁
    · subst h1; exact hA o ho
    · by_cases h2 : r = r₂
      · subst h2; rw [← hOutEq m] at ho; exact hA o ho
      · rw [hEmptyOther r h1 h2] at ho; exact (Finset.notMem_empty o ho).elim
  · apply IsTypeIIPerRowFixedB.ppt
    refine perRowFixedB_of_uYOutSet_eq_B hM (b₀ := b₀) ?_
    intro r o ho
    by_cases h1 : r = r₁
    · subst h1; exact hB o ho
    · by_cases h2 : r = r₂
      · subst h2; rw [← hOutEq m] at ho; exact hB o ho
      · rw [hEmptyOther r h1 h2] at ho; exact (Finset.notMem_empty o ho).elim
  · exfalso
    exact cell1_opp_pair_false data hW hφ hM hr12 hOutEq hEmptyOther
      (p := (0, 0)) (q := (1, 0)) (by decide) (by decide)
      (fun o => by rcases o with ⟨a, b⟩; rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;> decide)
      (Ne.symm (omegaUY_diag_pair_norm_ne data)) hDiag
  · exfalso
    exact cell1_opp_pair_false data hW hφ hM hr12 hOutEq hEmptyOther
      (p := (1, 0)) (q := (0, 0)) (by decide) (by decide)
      (fun o => by rcases o with ⟨a, b⟩; rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;> decide)
      (omegaUY_diag_pair_norm_ne data) hAnti

/-! ### Section 6: Direct Wirings into Frozen `SixBirdsQGGR.Verdict.b1_typeII_3cell_partition` -/

/-- Direct wiring into frozen `b1_typeII_3cell_partition` discharging 100% of Cell 1
(`B1_TYPEII_C1_SUPP2_COL`) whenever `ctx.T` is `IsColConstLocalUYMonomial` and `IsOrderPure`
(via frozen `augPopVec_injective ctx`), leaving only `hC2` and `hC3`. -/
theorem b1_typeII_partition_of_localUYMonomial
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    (word : List (LocalLetter B)) (hT : ctx.T = localCircuit word)
    (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hLoc : IsColConstLocalUYMonomial ctx.T) (hPure : IsOrderPure ctx.T)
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
    (fun m hC1 => (cell1_false_of_localUYMonomial_and_orderPure data hLoc hPure m hC1).elim)
    hC2 hC3 ρ hρ

/-- Direct wiring into frozen `b1_typeII_3cell_partition` discharging 100% of Cell 1
(`B1_TYPEII_C1_SUPP2_COL`) whenever `ctx.T` is `IsUYMonomialJoint` (WITHOUT `IsOrderPure`!),
leaving only `hC2` and `hC3`. -/
theorem b1_typeII_partition_of_uYMonomial
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    (word : List (LocalLetter B)) (hT : ctx.T = localCircuit word)
    (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hUY : IsUYMonomialJoint ctx.T)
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
    (fun _ hC1 => cell1_ppt_of_uYMonomial data ctx.hT_mem hUY hC1)
    hC2 hC3 ρ hρ

end B1TypeIIAugPopClose

end SixBirdsQGGR.Verdict
