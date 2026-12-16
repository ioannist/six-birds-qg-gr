import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2FinalClose
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable


/-!
# Native four-label strict B2

The carrier is the physical order qubit times a two-label bus. The
comparison identity used below says that the pulled output-order sign,
multiplied on the right by `ω ⊗ I`, is `(K * ω) ⊗ diag f`. This is the
support-weighted form of P6918, §§2–3. It permits singular matter densities.
The comparison identity and compressed commutation are explicit inputs to
their respective theorems.

## Exact tests

For the calculation, order the mediator labels as `00, 11, 01, 10`.
Write `Eij` for mediator units in this ordering, `R` for the real
Hadamard, `R0 = R ⊕ I`, `R1 = I ⊕ R`, and `P, Q` for the
permutation matrices with column destinations `[0,2,1,3]` and
`[1,3,0,2]`. The source sign is `diag(1,1,-1,-1)`. The original order
contrast is `diag(1,-1,1,-1)`.

* Two edges. Use `ω = p |00><00| + q |11><11|`, with `p=3/4` and
  `q=1/4`. Define an isometry `S` on its support times the mediator.
  On the two matter branches use mediator maps `P R0` and `Q R1`,
  respectively. In both branches send the plus input sign to the matter
  ray `(|01>+|10>)/sqrt(2)` and the minus sign to
  `(|01>-|10>)/sqrt(2)`. For a fixed ray, the two branch images have
  opposite output orders, so this is an isometry into the orthogonal
  complement of the source support. Extend by zero on the source
  complement and set `T = S + Sᴴ + I - Sᴴ*S - S*Sᴴ`. This is a
  self-adjoint involution. The pulled comparison on the support is
  `K ⊗ F`, with matter signs `+,-` on the two occupied branches.
  The four compressed effects and original order span the full diagonal
  space plus `H = p(E01+E10) + q(E23+E32)`. In particular
  `D0-D2 = H`. The determinant of the diagonal rows from `D0+D2`,
  `D1`, `D3`, and the original order contrast is `-2(2p-1)^2`.
  Each normalized pair input returns the corresponding Bell state.
* One edge. Use `ω = |00><00|` and let `S` send this ray to
  `(|01>+|10>)/sqrt(2)` with mediator map `P R0`. Use the same involution
  extension. The pulled comparison has deterministic matter sign, and the
  compressed span is the diagonal space plus `H=E01+E10`. In particular,
  each isolated basis input returns the same Bell state.

SymPy checked both annihilation equations for every vector of the
11-dimensional complex kernel at both group elements `I,T`. It also
checked the pulled comparison, the population span rank five, and the
partial-transpose spectrum `(-1/2,1/2,1/2,1/2)` on the indicated inputs.
Thus the relaxed assumptions already permit negativity `1/2` on both
pairs in the first case and on both isolated vertices in the second.

The involution groups have no nonidentity one-site letter. Also, adjoining
the tested shared temporal operation with branches `Z⊗Z,X⊗X` breaks
annihilation. In the two-edge test `(T D)^3` sends the kernel matrix
`E23-E01/3` to population readout `(1/4,0,-1/4,0)`. In the one-edge test
`T D` has nonzero matter readout on `E12`. These are controls for the
comparison and annihilation equations on a relaxed group.

For comparison, putting `P R0,Q R1` directly under site A's computational
control gives a genuine one-letter two-edge candidate with the same
terminal populations. Its inverse gives nonzero populations on `E02`,
which violates the full group law. A one-site clock for the one-edge case
can use off-diagonal A blocks `P R0,(P R0)ᴴ`. It gives product matter
output for the two-element group and also fails the tested temporal
enlargement.

## Native return

The checkable exclusions use the comparison order contrast. A fixed
cross-order pair contributes one label to each output order. If every
letter preserves that pair, the only two possible population responses on
its edge have both zero sum and zero signed sum, contradicting visibility.
With deterministic matter sign, every output label receives exactly one
source sign on the matter-weighted support. Since a nonzero strict B2
population coefficient must appear on both visible edges, two sign-sector
edges are impossible in that case.

The isolated pure-product return uses the dimensions of the mediator row
spaces at every legal prefix. They are pairwise orthogonal across components.
The visible pair consumes at least two dimensions because a single
direction would send its two independent input columns to proportional
matter vectors under the annihilated off-diagonal combination. The two
isolates therefore each consume exactly one dimension. Locality at each
prefix keeps that column a product across the matter sites as well.

There is also a hand proof for the pure edge block. At every prefix its
mediator row space has dimension two by the same count. The two eigenvectors
of the invisible Hermitian Pauli direction in that pair have equal matter
reductions. Equality of their Gram matrices gives a unitary between the
mediator factors of their purifications, by extending the row-space
isometry. Diagonalizing this two-dimensional unitary writes their images
in the span of two product vectors with orthogonal mediator rays.
The isometry of the two input columns gives an orthonormal input basis
whose images are those two product vectors. Under a single local letter,
a monomial change of this input basis keeps the spectator ray fixed
separately for each column. If the change is nonmonomial and the old
spectator rays are independent, projecting onto either old spectator ray
makes one nonzero propagated vector lie in both orthogonal new mediator
directions, a contradiction. If the old spectator rays are dependent,
the spectator factors out of both new columns. Starting at the empty word,
both matter outputs are therefore product, and tracing the orthogonal
mediator rays gives PPT on the entire pure edge block. The Lean proof
constructs the row isometry through the common Gram kernel, extends it on
the two-dimensional row space, and uses the resulting eigenbasis at
every prefix. The component pinching is applied to the actual input.
The literal comparison adapter retains the same shared layout as the
alphabet extraction.

## Mixed-matter local controls

A seeded NumPy sample of 54,000 terminal words used actual site-A and
site-B lifts, including permutations and real Hadamard rotations in a
single two-coordinate plane. The mixed separable inputs had ranks 2, 3
and 4. The generator test used both adjoints and the shared temporal
operation with branches Z⊗Z and X⊗X. Across the three ranks, the one-edge
span and weighted comparison both held for 6, 4 and 6 sampled words,
respectively. Every one failed a local generator annihilation check.
Eight sampled two-edge words had the required terminal span, and their
weighted comparison failed. This finite sample leaves the general
mixed-matter existence question open.

Exact SymPy two-edge controls use P R0 and Q R1 as the two conditional
mediator unitaries of the site-A letter. The site-B letter adds the phase
(-1)^(b * bus) to the physical output. The diagonal matter weights in
order 00,01,10,11 are (3/4,0,0,1/4), (1/2,1/4,0,1/4), and
(1/2,1/4,1/8,1/8). Each meets the span and weighted comparison. In
original order-first coordinates the A-letter inverse sends the input
kernel direction E01 to population readout (3/8,1/8,-1/8,-3/8).
Exact one-edge controls also detect a local matter leak at each rank.
The checked mixed theorem generalizes the inverse argument to two-branch
matter-controlled order routing. Mixed circuits outside that form still
require a proof or a genuine witness.
-/


noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativePairs

open ConcreteSemantics Mediation Process
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2R12PairsD2Close (PreservesPair)
open FixedMediatorWords hiding Qubit

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private abbrev Label (B : Type) := Qubit × B

private def orderSign (B : Type) [DecidableEq B] : CMatrix (Label B) (Label B) :=
  orderProj 0 - orderProj 1

private def outputProj {M : Type} [DecidableEq M] (k : M) : CMatrix (Whole M) (Whole M) :=
  (1 : CMatrix Path Path) ⊗ₖ Matrix.single k k 1

private def traceMatter {M : Type} (X : CMatrix (Whole M) (Whole M)) : CMatrix M M :=
  fun i j => ∑ p : Path, X (p, i) (p, j)

private theorem effect_eq_traceMatter {M : Type} [Fintype M] [DecidableEq M]
    (ω : CMatrix Path Path) (T : CMatrix (Whole M) (Whole M)) (k : M) :
    compressedEffect ω T k =
      traceMatter (Tᴴ * outputProj k * T * (ω ⊗ₖ (1 : CMatrix M M))) := by
  ext i j
  unfold traceMatter compressedEffect
  let A := Tᴴ * outputProj k * T
  change (∑ p : Path, ∑ q : Path, ω p q * A (q, i) (p, j)) =
    ∑ p : Path, (A * (ω ⊗ₖ (1 : CMatrix M M))) (p, i) (p, j)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type (fun u : Whole M =>
    A (p, i) u * (ω ⊗ₖ (1 : CMatrix M M)) u (p, j))]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_eq_single j]
  · simp [Matrix.kroneckerMap_apply, mul_comm]
  · intro l _ hlj
    simp [Matrix.kroneckerMap_apply, hlj]
  · simp

private theorem trace_mul_unit {M : Type} [Fintype M] [DecidableEq M]
    (A : CMatrix M M) (i j : M) : (A * matUnit i j).trace = A j i := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, matUnit]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => by simp [ha]
  · simp

private theorem unit_diag_zero {M : Type} [DecidableEq M] {i j : M} (h : i ≠ j) :
    ∀ k, matUnit i j k k = 0 := by
  intro k
  by_cases hk : k = i
  · subst k; simp [matUnit, h]
  · simp [matUnit, hk]

private theorem effect_zero_at_edge_propagates (ctx : QuantumContext B)
    {H : CMatrix (Label B) (Label B)}
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {k i j : Label B} (hij : i ≠ j) (he : H i j ≠ 0)
    (hzero : compressedEffect ctx.ω.matrix ctx.T k i j = 0) :
    ∀ a b, a ≠ b → compressedEffect ctx.ω.matrix ctx.T k a b = 0 := by
  intro a b hab
  let X := H i j • matUnit b a - H a b • matUnit j i
  have hX : ∀ x, X x x = 0 := by
    intro x
    simp [X, unit_diag_zero hab.symm x, unit_diag_zero hij.symm x]
  have traceX (A : CMatrix (Label B) (Label B)) :
      (A * X).trace = H i j * A a b - H a b * A i j := by
    simp [X, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_smul, trace_mul_unit]
  have hXK := (hKern X).mpr ⟨hX, by rw [traceX]; ring⟩
  apply (mul_eq_zero.mp ?_).resolve_left he
  simpa [traceX, hzero] using hXK.1 k

omit [Nonempty B] in
private theorem order_trace_unit_zero (c : Qubit) {i j : Label B} (hij : i ≠ j) :
    ((orderProj c : CMatrix (Label B) (Label B)) * matUnit j i).trace = 0 := by
  rw [trace_mul_unit]
  simp [orderProj, Matrix.diagonal_apply_ne _ hij]

private theorem false_of_edge_invisible (ctx : QuantumContext B)
    {H : CMatrix (Label B) (Label B)}
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {i j : Label B} (hij : i ≠ j) (he : H i j ≠ 0)
    (hzero : ∀ k, compressedEffect ctx.ω.matrix ctx.T k i j = 0) : False := by
  have hk : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit j i) :=
    ⟨fun k => (trace_mul_unit _ _ _).trans (hzero k), fun c => order_trace_unit_zero c hij⟩
  exact he ((trace_mul_unit H j i).symm.trans ((hKern _).mp hk).2)

private theorem sum_effect_order_sign (ctx : QuantumContext B) :
    (∑ k : Label B, (if k.1 = 0 then (1 : ℂ) else -1) •
      compressedEffect ctx.ω.matrix ctx.T k) =
    traceMatter (ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ orderSign B) * ctx.T *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Label B) (Label B)))) := by
  have hproj : (∑ k : Label B, (if k.1 = 0 then (1 : ℂ) else -1) • outputProj k) =
      (1 : CMatrix Path Path) ⊗ₖ orderSign B := by
    ext ⟨p, i⟩ ⟨q, j⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, outputProj,
      Matrix.kroneckerMap_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst j
        rcases i with ⟨c, b⟩
        fin_cases c <;> simp [orderSign, orderProj]
      · simp [orderSign, orderProj, hij]
    · intro k _ hki
      simp [hki]
    · simp
  have hs : traceMatter
      (∑ k : Label B, (if k.1 = 0 then (1 : ℂ) else -1) •
        (ctx.Tᴴ * outputProj k * ctx.T * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Label B) (Label B))))) =
      ∑ k : Label B, (if k.1 = 0 then (1 : ℂ) else -1) •
        traceMatter (ctx.Tᴴ * outputProj k * ctx.T *
          (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Label B) (Label B)))) := by
    ext i j
    simp only [traceMatter, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_comm
  simp_rw [effect_eq_traceMatter]
  rw [← hs, ← hproj, Matrix.mul_sum, Finset.sum_mul, Finset.sum_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul]


/-- A balanced matter comparison sign forces a linear dependence among
the terminal populations. In strict B2 the terminal populations are independent. -/
theorem ctx_zero_comparison_bias_isDiagonalB1 (ctx : QuantumContext B)
    (K : CMatrix Path Path) (f : Label B → ℂ)
    (hCompare : ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ (orderProj 0 - orderProj 1)) * ctx.T *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Label B) (Label B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hBias : (K * ctx.ω.matrix).trace = 0) : IsDiagonalB1 ctx := by
  rcases quantum_shadow_dichotomy ctx with h | ⟨_, _, _, _, _, _, hInd⟩
  · exact h
  have hContr := (sum_effect_order_sign ctx).trans (congrArg traceMatter hCompare)
  have hZero : traceMatter ((K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) = 0 := by
    ext i j
    simp only [traceMatter, Matrix.kroneckerMap_apply, Matrix.zero_apply, ← Finset.sum_mul]
    change (K * ctx.ω.matrix).trace * Matrix.diagonal f i j = 0
    rw [hBias, zero_mul]
  have hInd' : LinearIndependent ℝ (compressedEffect ctx.ω.matrix ctx.T) :=
    hInd.comp Option.some (Option.some_injective _)
  let s (k : Label B) : ℝ := if k.1 = 0 then 1 else -1
  have hSum : ∑ k, s k • compressedEffect ctx.ω.matrix ctx.T k = 0 := by
    rw [hZero] at hContr
    convert hContr using 1
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k.1 = 0 <;> simp [s, hk]
  have hs := Fintype.linearIndependent_iff.mp hInd' s hSum (0, Classical.choice inferInstance)
  simp [s] at hs

private theorem offdiag_order_contrast_zero (ctx : QuantumContext B)
    (K : CMatrix Path Path) (f : Label B → ℂ)
    (hCompare : ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ orderSign B) * ctx.T *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Label B) (Label B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    {i j : Label B} (hij : i ≠ j) :
    ∑ k : Label B, (if k.1 = 0 then (1 : ℂ) else -1) *
      compressedEffect ctx.ω.matrix ctx.T k i j = 0 := by
  have hEq := congrFun (congrFun ((sum_effect_order_sign ctx).trans
    (congrArg traceMatter hCompare)) i) j
  simpa only [traceMatter, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hij,
    mul_zero, Finset.sum_const_zero, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hEq

private theorem outputProj_mul_apply {M : Type} [Fintype M] [DecidableEq M]
    (k i j : M) (p q : Path) (U : CMatrix (Whole M) (Whole M)) :
    (outputProj k * U) (p, i) (q, j) = if i = k then U (p, i) (q, j) else 0 := by
  have hp : outputProj k = Matrix.diagonal (fun x : Whole M => if x.2 = k then 1 else 0) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [outputProj, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply,
      Matrix.diagonal_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
    exact ‹b ≠ d› (‹k = b ∧ k = d›.1.symm.trans ‹k = b ∧ k = d›.2)
  rw [hp, Matrix.diagonal_mul]
  split_ifs <;> simp

private theorem effect_zero_of_output_column_zero
    {M : Type} [Fintype M] [DecidableEq M]
    (ω : CMatrix Path Path) (T : CMatrix (Whole M) (Whole M)) (k i j : M)
    (hz : ∀ p q : Path, (T * (ω ⊗ₖ (1 : CMatrix M M))) (p, k) (q, j) = 0) :
    compressedEffect ω T k i j = 0 := by
  rw [effect_eq_traceMatter]
  unfold traceMatter
  have hm : Tᴴ * outputProj k * T * (ω ⊗ₖ (1 : CMatrix M M)) =
      Tᴴ * (outputProj k * (T * (ω ⊗ₖ (1 : CMatrix M M)))) := by
    simp only [Matrix.mul_assoc]
  rw [hm]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun ⟨q, a⟩ _ => ?_
  rw [outputProj_mul_apply]
  split_ifs with h
  · subst a; rw [hz, mul_zero]
  · rw [mul_zero]

private theorem effect_zero_of_terminal_support (ctx : QuantumContext B)
    (e : Qubit ↪ Label B) (hp : PreservesPair e ctx.T)
    {k i j : Label B} (hk : k ∉ Set.range e) (hj : j ∈ Set.range e) :
    compressedEffect ctx.ω.matrix ctx.T k i j = 0 := by
  apply effect_zero_of_output_column_zero
  intro p q
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun ⟨r, l⟩ _ => ?_
  by_cases hl : l = j
  · subst l
    rw [(hp p r k j).resolve_left (fun h => hk (h.mpr hj)), zero_mul]
  · simp [Matrix.kroneckerMap_apply, hl]

open private preservesPair_one PreservesPair.mul from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12PairsD2Close

omit [Nonempty B] in
private theorem circuit_preserves_pair (e : Qubit ↪ Label B) (word : List (LocalLetter B))
    (hFix : ∀ l ∈ word, PreservesPair e l.toMatrix) : PreservesPair e (localCircuit word) := by
  induction word with
  | nil => exact preservesPair_one e
  | cons l w ih =>
    exact PreservesPair.mul (ih fun a ha => hFix a (List.mem_cons_of_mem l ha))
      (hFix l List.mem_cons_self)

private theorem opposite_order_signs (a b : Qubit) (hab : a ≠ b) :
    (if a = 0 then (1 : ℂ) else -1) = -(if b = 0 then (1 : ℂ) else -1) := by
  fin_cases a <;> fin_cases b <;> (first | contradiction | norm_num)

/-- A contrast that is diagonal on the source rules out terminal preservation of
a visible pair whose two labels have different physical orders. -/
theorem ctx_cross_order_edge_requires_terminal_mixing (ctx : QuantumContext B)
    (H : CMatrix (Label B) (Label B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (e : Qubit ↪ Label B) (hOrd : (e 0).1 ≠ (e 1).1) (hEdge : H (e 0) (e 1) ≠ 0)
    (hContrast : ∀ i j : Label B, i ≠ j →
      ∑ k : Label B, (if k.1 = 0 then (1 : ℂ) else -1) *
        compressedEffect ctx.ω.matrix ctx.T k i j = 0) :
    ¬ PreservesPair e ctx.T := by
  intro hp
  have hij : e 0 ≠ e 1 := fun h => hOrd (congrArg Prod.fst h)
  have hOut (k : Label B) (hk : k ∉ Set.range e) :
      compressedEffect ctx.ω.matrix ctx.T k (e 0) (e 1) = 0 :=
    effect_zero_of_terminal_support ctx e hp hk ⟨1, rfl⟩
  have hsum := hContrast (e 0) (e 1) hij
  have hTotal := congrFun (congrFun (sum_compressedEffect_univ ctx.ω.matrix
    ctx.ω.trace_one ctx.T (ctx.hG_unit ctx.T ctx.hT_mem).1) (e 0)) (e 1)
  simp only [Matrix.sum_apply, Matrix.one_apply_ne hij] at hTotal
  have hpair (w : Label B → ℂ) :
      ∑ k : Label B, w k * compressedEffect ctx.ω.matrix ctx.T k (e 0) (e 1) =
        w (e 0) * compressedEffect ctx.ω.matrix ctx.T (e 0) (e 0) (e 1) +
        w (e 1) * compressedEffect ctx.ω.matrix ctx.T (e 1) (e 0) (e 1) := by
    rw [← Finset.sum_subset (s₁ := {e 0, e 1}) (s₂ := Finset.univ) (Finset.subset_univ _) (by
      intro k _ hk
      have hkr : k ∉ Set.range e := by
        rintro ⟨a, rfl⟩
        fin_cases a <;> simp at hk
      rw [hOut k hkr, mul_zero])]
    simp [Finset.sum_insert, hij]
  have hOne : compressedEffect ctx.ω.matrix ctx.T (e 0) (e 0) (e 1) +
      compressedEffect ctx.ω.matrix ctx.T (e 1) (e 0) (e 1) = 0 := by
    simpa only [one_mul, hTotal] using (hpair (fun _ => 1)).symm
  rw [hpair] at hsum
  have hFirst : compressedEffect ctx.ω.matrix ctx.T (e 0) (e 0) (e 1) = 0 := by
    by_cases h : (e 1).1 = 0
    · rw [opposite_order_signs _ _ hOrd, if_pos h] at hsum
      simp only [neg_mul, one_mul] at hsum
      linear_combination (hOne - hsum) / 2
    · rw [opposite_order_signs _ _ hOrd, if_neg h, neg_neg] at hsum
      simp only [neg_mul, one_mul] at hsum
      linear_combination (hOne + hsum) / 2
  have hSecond : compressedEffect ctx.ω.matrix ctx.T (e 1) (e 0) (e 1) = 0 := by
    simpa only [hFirst, zero_add] using hOne
  apply false_of_edge_invisible ctx hKern hij hEdge
  intro k
  by_cases hk : k ∈ Set.range e
  · obtain ⟨a, rfl⟩ := hk
    fin_cases a
    · exact hFirst
    · exact hSecond
  · exact hOut k hk

/-- The support-weighted reached comparison rules out a strict cross-order edge
whose pair is preserved by every local letter of the literal terminal word. -/
theorem native_cross_order_fixed_pair_not_gie
    (m : Model) (ctx : QuantumContext B) (word : List (LocalLetter B))
    (hTerminal : localCircuit word = ctx.T)
    (H : CMatrix (Label B) (Label B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : CMatrix Path Path) (f : Label B → ℂ)
    (hCompare : ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ (orderProj 0 - orderProj 1)) * ctx.T *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Label B) (Label B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (e : Qubit ↪ Label B) (hOrd : (e 0).1 ≠ (e 1).1) (hEdge : H (e 0) (e 1) ≠ 0)
    (hFix : ∀ l ∈ word, PreservesPair e l.toMatrix) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  exact False.elim
    (ctx_cross_order_edge_requires_terminal_mixing ctx H hKern e hOrd hEdge
      (fun _ _ hij => offdiag_order_contrast_zero ctx K f hCompare hij)
      (hTerminal ▸ circuit_preserves_pair e word hFix))


omit [Fintype B] [Nonempty B] in
private theorem orderSign_eq_diagonal :
    orderSign B = Matrix.diagonal (fun k : Label B => if k.1 = 0 then (1 : ℂ) else -1) := by
  ext i j
  by_cases hij : i = j
  · subst j
    rcases i with ⟨c, b⟩
    fin_cases c <;> simp [orderSign, orderProj]
  · simp [orderSign, orderProj, hij]

/-- When the reached matter sign is deterministic on the input support, each
terminal output label receives only one input sign. Two edges in opposite source
signs would require every non-diagonal population effect to see both signs. -/
theorem ctx_two_edge_signs_impossible_of_deterministic_comparison (ctx : QuantumContext B)
    (H : CMatrix (Label B) (Label B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (a b c d : Label B)
    (hab : a ≠ b) (hcd : c ≠ d) (hEdgeA : H a b ≠ 0) (hEdgeB : H c d ≠ 0)
    (hPlus : f b = 1) (hMinus : f d = -1)
    (hCompare : ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ (orderProj 0 - orderProj 1)) * ctx.T *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Label B) (Label B))) =
      ctx.ω.matrix ⊗ₖ Matrix.diagonal f) : False := by
  let U := ctx.T * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Label B) (Label B)))
  have hMove : ((1 : CMatrix Path Path) ⊗ₖ orderSign B) * U =
      U * ((1 : CMatrix Path Path) ⊗ₖ Matrix.diagonal f) := by
    have h := congrArg (fun X => ctx.T * X) hCompare
    simp only [← Matrix.mul_assoc, (ctx.hG_unit ctx.T ctx.hT_mem).2, Matrix.one_mul] at h
    have hProd : (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Label B) (Label B))) *
        ((1 : CMatrix Path Path) ⊗ₖ Matrix.diagonal f) =
        ctx.ω.matrix ⊗ₖ Matrix.diagonal f := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    simpa only [U, Matrix.mul_assoc, hProd, orderSign] using h
  have liftDiag (g : Label B → ℂ) :
      (1 : CMatrix Path Path) ⊗ₖ Matrix.diagonal g =
        Matrix.diagonal (fun x : Whole (Label B) => g x.2) := by
    ext ⟨p, i⟩ ⟨q, j⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply, Prod.mk.injEq]
    by_cases hp : p = q <;> by_cases hi : i = j <;> simp [hp, hi]
  rw [orderSign_eq_diagonal, liftDiag, liftDiag] at hMove
  have hZero (k j : Label B) (hne : (if k.1 = 0 then (1 : ℂ) else -1) ≠ f j) :
      ∀ p q : Path, U (p, k) (q, j) = 0 := by
    intro p q
    have h := congrFun (congrFun hMove (p, k)) (q, j)
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
    apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hne)
    linear_combination h
  apply false_of_edge_invisible ctx hKern hab hEdgeA
  intro k
  by_cases hk : k.1 = 0
  · have hz := effect_zero_of_output_column_zero ctx.ω.matrix ctx.T k c d
      (hZero k d (by rw [if_pos hk, hMinus]; norm_num))
    exact effect_zero_at_edge_propagates ctx hKern hcd hEdgeB hz a b hab
  · exact effect_zero_of_output_column_zero ctx.ω.matrix ctx.T k a b
      (hZero k b (by rw [if_neg hk, hPlus]; norm_num))



private theorem matter_sign_on_pure_support
    (ω K : CMatrix Path Path) (ψ : Path → ℂ) (hψ : ψ ≠ 0)
    (hω : ω = Matrix.vecMulVec ψ (star ψ))
    (hComm : Commute K ω) (hInv : K * K = 1) :
    K * ω = ω ∨ K * ω = -ω := by
  obtain ⟨j, hj⟩ : ∃ j : Path, ψ j ≠ 0 := by
    by_contra! h
    exact hψ (funext h)
  have hh : Matrix.vecMulVec (K *ᵥ ψ) (star ψ) =
      Matrix.vecMulVec ψ ((star ψ) ᵥ* K) := by
    simpa only [hω, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul] using hComm.eq
  let s := ((star ψ) ᵥ* K) j / star (ψ j)
  have hvec : K *ᵥ ψ = s • ψ := by
    funext i
    have h := congrFun (congrFun hh i) j
    simp only [Matrix.vecMulVec_apply, Pi.star_apply] at h
    change (K *ᵥ ψ) i = s * ψ i
    dsimp only [s]
    field_simp [hj]
    linear_combination h
  have hsq : ψ = (s * s) • ψ := calc
    ψ = K *ᵥ (K *ᵥ ψ) := by rw [Matrix.mulVec_mulVec, hInv, Matrix.one_mulVec]
    _ = (s * s) • ψ := by rw [hvec, Matrix.mulVec_smul, hvec, smul_smul]
  have hs : s * s = 1 := by
    have hj' := congrFun hsq j
    simp only [Pi.smul_apply, smul_eq_mul] at hj'
    apply (mul_right_cancel₀ hj)
    simpa only [one_mul] using hj'.symm
  have hs' : s = 1 ∨ s = -1 := by
    have hz : (s - 1) * (s + 1) = 0 := by linear_combination hs
    exact (mul_eq_zero.mp hz).imp (sub_eq_zero.mp) (eq_neg_of_add_eq_zero_left)
  rw [hω, Matrix.mul_vecMulVec, hvec]
  rcases hs' with h | h
  · simp [h]
  · right
    ext i k
    simp [h, Matrix.vecMulVec_apply]

/-- Pure matter with a commuting involutory comparison sign cannot support
both sign-sector edges, even when the terminal circuit mixes components. -/
theorem ctx_two_edge_signs_impossible_of_pure_comparison (ctx : QuantumContext B)
    (H : CMatrix (Label B) (Label B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ψ : Path → ℂ) (hψ : ψ ≠ 0) (hω : ctx.ω.matrix = Matrix.vecMulVec ψ (star ψ))
    (K : CMatrix Path Path) (hComm : Commute K ctx.ω.matrix) (hInv : K * K = 1)
    (f : Label B → ℂ) (a b c d : Label B)
    (hab : a ≠ b) (hcd : c ≠ d) (hEdgeA : H a b ≠ 0) (hEdgeB : H c d ≠ 0)
    (hPlus : f b = 1) (hMinus : f d = -1)
    (hCompare : ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ (orderProj 0 - orderProj 1)) * ctx.T *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Label B) (Label B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) : False := by
  rcases matter_sign_on_pure_support _ K ψ hψ hω hComm hInv with h | h
  · exact ctx_two_edge_signs_impossible_of_deterministic_comparison ctx H hKern f a b c d hab hcd
      hEdgeA hEdgeB hPlus hMinus (by rw [h] at hCompare; exact hCompare)
  · have hNeg : (-ctx.ω.matrix) ⊗ₖ Matrix.diagonal f =
        ctx.ω.matrix ⊗ₖ Matrix.diagonal (fun i => -f i) := by
      ext ⟨p, i⟩ ⟨q, j⟩
      by_cases hij : i = j <;> simp [Matrix.kroneckerMap_apply, hij]
    rw [h, hNeg] at hCompare
    exact ctx_two_edge_signs_impossible_of_deterministic_comparison ctx H hKern
      (fun i => -f i) c d a b hcd hab hEdgeB hEdgeA
      (by simp [hMinus]) (by simp [hPlus]) hCompare

private abbrev Mediator := Label Qubit

private def row (ψ : Whole Mediator → ℂ) (p : Path) : EuclideanSpace ℂ Mediator :=
  WithLp.toLp 2 (fun k => ψ (p, k))

private theorem factor_of_span_rank_one
    (R : Submodule ℂ (EuclideanSpace ℂ Mediator)) (hR : Module.finrank ℂ R = 1) :
    ∃ v : Mediator → ℂ, v ≠ 0 ∧ ∀ ψ : Whole Mediator → ℂ,
      (∀ p, row ψ p ∈ R) → ∃ u : Path → ℂ, ∀ p k, ψ (p, k) = u p * v k := by
  obtain ⟨⟨w, hw⟩, hwne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℂ R by rw [hR]; decide)
  have hwn : w ≠ 0 := fun h => hwne (Subtype.ext h)
  have heq : Submodule.span ℂ {w} = R :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw))
      ((finrank_span_singleton hwn).trans hR.symm)
  refine ⟨w.ofLp, fun h => hwn (WithLp.ofLp_injective 2 h), ?_⟩
  intro ψ hψ
  have hscale (p : Path) : ∃ c : ℂ, row ψ p = c • w := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (heq.symm ▸ hψ p)
    exact ⟨c, hc.symm⟩
  choose u hu using hscale
  exact ⟨u, fun p k => congrFun (congrArg WithLp.ofLp (hu p)) k⟩

private theorem rank_pos_of_nonzero_rows
    (R : Submodule ℂ (EuclideanSpace ℂ Mediator))
    (ψ : Whole Mediator → ℂ) (hψ : ψ ≠ 0) (hR : ∀ p, row ψ p ∈ R) :
    0 < Module.finrank ℂ R := by
  have h : ∃ p, row ψ p ≠ 0 := by
    by_contra! h
    apply hψ
    ext ⟨p, k⟩
    exact congrFun (congrArg WithLp.ofLp (h p)) k
  obtain ⟨p, hp⟩ := h
  exact Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨row ψ p, hR p⟩, fun he => hp (congrArg Subtype.val he)⟩

private theorem pair_row_rank
    (R : Submodule ℂ (EuclideanSpace ℂ Mediator))
    (ψ χ : Whole Mediator → ℂ) (hχ : χ ≠ 0)
    (hRψ : ∀ p, row ψ p ∈ R) (hRχ : ∀ p, row χ p ∈ R)
    (hind : ∀ c : ℂ, ψ ≠ c • χ) (z w : ℂ) (hz : z ≠ 0)
    (hRel : ∀ p q : Path, z * (∑ k : Mediator, ψ (p, k) * star (χ (q, k))) =
      w * (∑ k : Mediator, χ (p, k) * star (ψ (q, k)))) :
    2 ≤ Module.finrank ℂ R := by
  have hpos := rank_pos_of_nonzero_rows R χ hχ hRχ
  by_contra hn
  have hR : Module.finrank ℂ R = 1 := by omega
  obtain ⟨v, hv, hfac⟩ := factor_of_span_rank_one R hR
  obtain ⟨u, hu⟩ := hfac ψ hRψ
  obtain ⟨t, ht⟩ := hfac χ hRχ
  have htne : ∃ j, t j ≠ 0 := by
    by_contra! h
    apply hχ
    funext x
    rw [ht, h, zero_mul]
    rfl
  obtain ⟨j, hj⟩ := htne
  have hNorm : (∑ k : Mediator, v k * star (v k)) ≠ 0 := by
    have hself : inner ℂ (WithLp.toLp 2 v : EuclideanSpace ℂ Mediator)
        (WithLp.toLp 2 v) ≠ 0 :=
      fun h => hv (congrArg WithLp.ofLp (inner_self_eq_zero.mp h))
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using hself
  apply hind ((w * star (u j)) / (z * star (t j)))
  funext x
  have h := hRel x.1 j
  simp only [hu, ht, star_mul'] at h
  have hsum (a b : ℂ) :
      (∑ k : Mediator, (a * v k) * (star b * star (v k))) =
        (a * star b) * ∑ k : Mediator, v k * star (v k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsum, hsum] at h
  simp only [← mul_assoc] at h
  rw [mul_left_inj' hNorm] at h
  have hU : u x.1 = (w * star (u j)) / (z * star (t j)) * t x.1 := by
    field_simp [hz, hj]
    linear_combination h
  simp only [Pi.smul_apply, smul_eq_mul, hu, ht, hU, mul_assoc]

private def PairRows (a b : Whole Mediator → ℂ) : Prop :=
  ∃ R : Submodule ℂ (EuclideanSpace ℂ Mediator), Module.finrank ℂ R = 2 ∧
    (∀ p, row a p ∈ R) ∧ (∀ p, row b p ∈ R)

/-- An isometric four-label pure slice with one visible pair leaves exactly one
mediator row direction for each isolated input label. -/
private theorem native_pair_row_budget
    (φ : Fin 4 → Whole Mediator → ℂ) (hNz : ∀ i, φ i ≠ 0)
    (hind : ∀ c : ℂ, φ 0 ≠ c • φ 1)
    (z w : ℂ) (hz : z ≠ 0)
    (hPair : ∀ p q : Path, z * (∑ k : Mediator, φ 0 (p, k) * star (φ 1 (q, k))) =
      w * (∑ k : Mediator, φ 1 (p, k) * star (φ 0 (q, k))))
    (hCross : ∀ i j : Fin 4, i ≠ j → (2 ≤ i.val ∨ 2 ≤ j.val) → ∀ p q : Path,
      ∑ k : Mediator, φ j (q, k) * star (φ i (p, k)) = 0) :
    PairRows (φ 0) (φ 1) ∧
      (∃ u : Path → ℂ, ∃ v : Mediator → ℂ, ∀ p k, φ 2 (p, k) = u p * v k) := by
  let R (i : Fin 4) := Submodule.span ℂ (Set.range (row (φ i)))
  have hMem (i : Fin 4) (p : Path) : row (φ i) p ∈ R i := Submodule.subset_span ⟨p, rfl⟩
  have hPairDim : 2 ≤ Module.finrank ℂ (R 0 ⊔ R 1 : Submodule ℂ (EuclideanSpace ℂ Mediator)) :=
    pair_row_rank _ _ _ (hNz 1)
      (fun p => (le_sup_left : R 0 ≤ R 0 ⊔ R 1) (hMem 0 p)) (fun p => (le_sup_right : R 1 ≤ R 0 ⊔ R 1) (hMem 1 p)) hind z w hz hPair
  have hR2 := rank_pos_of_nonzero_rows (R 2) _ (hNz 2) (hMem 2)
  have hR3 := rank_pos_of_nonzero_rows (R 3) _ (hNz 3) (hMem 3)
  have hDisj (i j : Fin 4) (hij : i ≠ j) (hRest : 2 ≤ i.val ∨ 2 ≤ j.val) :
      R i ⟂ R j := by
    apply Submodule.isOrtho_span.mpr
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, row, WithLp.ofLp_toLp,
      Pi.star_apply] using hCross i j hij hRest p q
  have h23 : Disjoint (R 2) (R 3) :=
    (hDisj 2 3 (by decide) (Or.inl (by decide))).disjoint
  have hPairIso : Disjoint (R 0 ⊔ R 1) (R 2 ⊔ R 3) := by
    apply Submodule.IsOrtho.disjoint
    dsimp only [R]
    rw [← Submodule.span_union, ← Submodule.span_union, Submodule.isOrtho_span]
    rintro _ (h0 | h1) _ (h2 | h3)
    · exact (hDisj 0 2 (by decide) (Or.inr (by decide))).inner_eq
        (Submodule.subset_span h0) (Submodule.subset_span h2)
    · exact (hDisj 0 3 (by decide) (Or.inr (by decide))).inner_eq
        (Submodule.subset_span h0) (Submodule.subset_span h3)
    · exact (hDisj 1 2 (by decide) (Or.inr (by decide))).inner_eq
        (Submodule.subset_span h1) (Submodule.subset_span h2)
    · exact (hDisj 1 3 (by decide) (Or.inr (by decide))).inner_eq
        (Submodule.subset_span h1) (Submodule.subset_span h3)
  have hAdd := Submodule.finrank_sup_add_finrank_inf_eq (R 2) (R 3)
  rw [h23.eq_bot, finrank_bot, add_zero] at hAdd
  have hLe := Submodule.finrank_add_finrank_le_of_disjoint hPairIso
  rw [hAdd, (WithLp.linearEquiv 2 ℂ (Mediator → ℂ)).finrank_eq, Module.finrank_pi] at hLe
  have hcard : Fintype.card Mediator = 4 := by decide
  rw [hcard] at hLe
  refine ⟨⟨R 0 ⊔ R 1, by omega,
    fun p => (le_sup_left : R 0 ≤ R 0 ⊔ R 1) (hMem 0 p),
    fun p => (le_sup_right : R 1 ≤ R 0 ⊔ R 1) (hMem 1 p)⟩, ?_⟩
  have hDim : Module.finrank ℂ (R 2) = 1 := by omega
  obtain ⟨v, _, hv⟩ := factor_of_span_rank_one (R 2) hDim
  obtain ⟨u, hu⟩ := hv (φ 2) (hMem 2)
  exact ⟨u, v, hu⟩


private def injectionVec (ψ : Path → ℂ) (i : Mediator) : Whole Mediator → ℂ :=
  fun x => if x.2 = i then ψ x.1 else 0

private def basisColumn (ψ : Path → ℂ) (W : CMatrix (Whole Mediator) (Whole Mediator))
    (i : Mediator) : Whole Mediator → ℂ :=
  W *ᵥ injectionVec ψ i

private theorem pure_matUnit_conjugation (ω : CMatrix Path Path) (ψ : Path → ℂ)
    (hω : ω = Matrix.vecMulVec ψ (star ψ))
    (W : CMatrix (Whole Mediator) (Whole Mediator)) (i j : Mediator) :
    W * (ω ⊗ₖ matUnit i j) * Wᴴ =
      Matrix.vecMulVec (basisColumn ψ W i) (star (basisColumn ψ W j)) := by
  have hTensor : ω ⊗ₖ matUnit i j =
      Matrix.vecMulVec (injectionVec ψ i) (star (injectionVec ψ j)) := by
    ext ⟨p, a⟩ ⟨q, b⟩
    by_cases ha : a = i <;> by_cases hb : b = j <;>
      simp [hω, injectionVec, Matrix.vecMulVec_apply, matUnit, Matrix.kroneckerMap_apply, ha, hb]
  rw [hTensor, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  rfl

private theorem basisColumn_not_smul (ψ : Path → ℂ) (hψ : ψ ≠ 0)
    (W : CMatrix (Whole Mediator) (Whole Mediator)) (hW : Wᴴ * W = 1)
    (i j : Mediator) (hij : i ≠ j) (c : ℂ) :
    basisColumn ψ W i ≠ c • basisColumn ψ W j := by
  intro he
  have h := congrArg Wᴴ.mulVec he
  simp only [basisColumn, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hW, Matrix.one_mulVec] at h
  apply hψ
  funext p
  simpa [injectionVec, hij] using congrFun h (p, i)

private theorem basisColumn_ne_zero (ψ : Path → ℂ) (hψ : ψ ≠ 0)
    (W : CMatrix (Whole Mediator) (Whole Mediator)) (hW : Wᴴ * W = 1) (i : Mediator) :
    basisColumn ψ W i ≠ 0 := by
  intro he
  have h := congrArg Wᴴ.mulVec he
  simp only [basisColumn, Matrix.mulVec_mulVec, hW, Matrix.one_mulVec, Matrix.mulVec_zero] at h
  apply hψ
  funext p
  simpa [injectionVec] using congrFun h (p, i)

private theorem kron_sub_right (ω : CMatrix Path Path) (X Y : CMatrix Mediator Mediator) :
    ω ⊗ₖ (X - Y) = (ω ⊗ₖ X) - (ω ⊗ₖ Y) := by
  ext p q
  simp [Matrix.kroneckerMap_apply, mul_sub]

private theorem ctx_pure_row_analysis
    (ctx : QuantumContext Qubit) (ψ : Path → ℂ) (hψ : ψ ≠ 0)
    (hω : ctx.ω.matrix = Matrix.vecMulVec ψ (star ψ))
    (H : CMatrix Mediator Mediator)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (e : Fin 4 ≃ Mediator) (hEdge : H (e 0) (e 1) ≠ 0)
    (hIso : ∀ i j : Fin 4, i ≠ j → (2 ≤ i.val ∨ 2 ≤ j.val) → H (e i) (e j) = 0)
    (W : CMatrix (Whole Mediator) (Whole Mediator)) (hMem : W ∈ ctx.G) :
    PairRows (basisColumn ψ W (e 0)) (basisColumn ψ W (e 1)) ∧
    (∀ p q : Path, H (e 0) (e 1) *
      (∑ k : Mediator, basisColumn ψ W (e 0) (p, k) * star (basisColumn ψ W (e 1) (q, k))) =
      H (e 1) (e 0) *
      (∑ k : Mediator, basisColumn ψ W (e 1) (p, k) * star (basisColumn ψ W (e 0) (q, k)))) ∧
    (∃ u : Path → ℂ, ∃ v : Mediator → ℂ, ∀ p k,
      basisColumn ψ W (e 2) (p, k) = u p * v k) := by
  let φ (i : Fin 4) := basisColumn ψ W (e i)
  have hU := (ctx.hG_unit W hMem).1
  have hPair : ∀ p q : Path, H (e 0) (e 1) * (∑ k, φ 0 (p,k) * star (φ 1 (q,k))) =
      H (e 1) (e 0) * (∑ k, φ 1 (p,k) * star (φ 0 (q,k))) := by
    let X := H (e 0) (e 1) • matUnit (e 0) (e 1) - H (e 1) (e 0) • matUnit (e 1) (e 0)
    have h01 : e 0 ≠ e 1 := e.injective.ne (by decide)
    have hk : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
      apply (hKern X).mpr
      refine ⟨fun k => ?_, ?_⟩
      · simp [X, unit_diag_zero h01 k, unit_diag_zero h01.symm k]
      · simp only [X, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
          trace_mul_unit, smul_eq_mul]
        ring
    intro p q
    have h := congrFun (congrFun (ctx.hAnn W hMem X hk).1 p) q
    simp only [X, kron_sub_right, Matrix.kronecker_smul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, pure_matUnit_conjugation _ ψ hω, partialTraceRight,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Matrix.zero_apply, sub_eq_zero] at h
    exact h
  have hBudget := native_pair_row_budget φ (fun i => basisColumn_ne_zero ψ hψ W hU (e i))
    (basisColumn_not_smul ψ hψ W hU _ _ (e.injective.ne (by decide))) _ _ hEdge hPair (by
    intro i j hij hRest p q
    have hk := (hKern _).mpr ⟨unit_diag_zero (e.injective.ne hij.symm), by
      rw [trace_mul_unit, hIso i j hij hRest]⟩
    have h := congrFun (congrFun (ctx.hAnn W hMem (matUnit (e j) (e i)) hk).1 q) p
    simpa only [pure_matUnit_conjugation _ ψ hω, partialTraceRight, Matrix.vecMulVec_apply,
      Pi.star_apply, Matrix.zero_apply, φ] using h)
  exact ⟨hBudget.1, hPair, hBudget.2⟩

private theorem word_in_group (ctx : QuantumContext Qubit) (word : List (LocalLetter Qubit))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G) : localCircuit word ∈ ctx.G := by
  induction word with
  | nil => exact ctx.hG_one
  | cons l w ih =>
    exact ctx.hG_mul _ (ih fun a ha => hMem a (List.mem_cons_of_mem l ha))
      _ (hMem l List.mem_cons_self)

private theorem liftA_action
    (g : CMatrix (Qubit × Mediator) (Qubit × Mediator))
    (α β : Qubit → ℂ) (v : Mediator → ℂ) (a b : Qubit) (k : Mediator) :
    ((localLiftA g) *ᵥ (fun x : Whole Mediator => α x.1.1 * β x.1.2 * v x.2)) ((a, b), k) =
      (g *ᵥ (fun x : Qubit × Mediator => α x.1 * v x.2)) (a, k) * β b := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, localLiftA_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k' _ => by simp; ring
  · intro b' _ hne
    exact Finset.sum_eq_zero fun k' _ => by simp [Ne.symm hne]
  · simp

private theorem liftB_action
    (g : CMatrix (Qubit × Mediator) (Qubit × Mediator))
    (α β : Qubit → ℂ) (v : Mediator → ℂ) (a b : Qubit) (k : Mediator) :
    ((localLiftB g) *ᵥ (fun x : Whole Mediator => α x.1.1 * β x.1.2 * v x.2)) ((a, b), k) =
      α a * (g *ᵥ (fun x : Qubit × Mediator => β x.1 * v x.2)) (b, k) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, localLiftB_apply]
  rw [Finset.sum_eq_single a]
  · simp only [if_pos, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun k' _ =>
      Finset.sum_congr rfl fun m _ => by ring
  · intro a' _ hne
    exact Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun k' _ => by simp [Ne.symm hne]
  · simp


private def productVector (α β : Qubit → ℂ) (v : Mediator → ℂ) : Whole Mediator → ℂ :=
  fun x => α x.1.1 * β x.1.2 * v x.2

private theorem ctx_factored_column_product_output
    (ctx : QuantumContext Qubit) (α₀ β₀ : Qubit → ℂ)
    (hω : ctx.ω.matrix = Matrix.vecMulVec (fun p : Path => α₀ p.1 * β₀ p.2)
      (star (fun p : Path => α₀ p.1 * β₀ p.2)))
    (i : Mediator)
    (hFactor : ∀ (ψ : Path → ℂ), ψ ≠ 0 → ctx.ω.matrix = Matrix.vecMulVec ψ (star ψ) →
      ∀ (W : CMatrix (Whole Mediator) (Whole Mediator)), W ∈ ctx.G →
        ∃ u : Path → ℂ, ∃ v : Mediator → ℂ, ∀ p k, basisColumn ψ W i (p,k) = u p * v k)
    (word : List (LocalLetter Qubit)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G) :
    ∃ α β v, basisColumn (fun p : Path => α₀ p.1 * β₀ p.2) (localCircuit word) i =
      productVector α β v := by
  let ψ (p : Path) := α₀ p.1 * β₀ p.2
  have hψ : ψ ≠ 0 := by
    intro h
    have hZero : ctx.ω.matrix = 0 := by
      change ctx.ω.matrix = Matrix.vecMulVec ψ (star ψ) at hω
      rw [hω, h]
      ext p q
      simp [Matrix.vecMulVec_apply]
    have hTr := ctx.ω.trace_one
    rw [hZero, Matrix.trace_zero] at hTr
    exact zero_ne_one hTr
  change ∃ α β v, basisColumn ψ (localCircuit word) i = productVector α β v
  induction word using List.reverseRecOn with
  | nil =>
    refine ⟨α₀, β₀, fun k => if k = i then 1 else 0, ?_⟩
    ext ⟨⟨a, b⟩, k⟩
    simp only [localCircuit, basisColumn, Matrix.one_mulVec, injectionVec, productVector, ψ]
    split_ifs <;> simp
  | append_singleton pre l ih =>
    obtain ⟨α, β, v, hpre⟩ := ih fun a ha => hMem a (List.mem_append_left _ ha)
    let W := localCircuit (pre ++ [l])
    have hW : W ∈ ctx.G := word_in_group ctx _ hMem
    obtain ⟨u, t, hf⟩ := hFactor ψ hψ hω W hW
    have ht : ∃ k, t k ≠ 0 := by
      by_contra! h
      have hzero : basisColumn ψ W i = 0 := by
        ext ⟨p, k⟩
        simp only [hf, h, mul_zero, Pi.zero_apply]
      exact basisColumn_ne_zero ψ hψ W (ctx.hG_unit W hW).1 i hzero
    obtain ⟨k0, hk0⟩ := ht
    have step : basisColumn ψ W i = l.toMatrix *ᵥ productVector α β v := by
      simp only [W, localCircuit_append, localCircuit, Matrix.one_mul, basisColumn,
        ← Matrix.mulVec_mulVec]
      rw [show localCircuit pre *ᵥ injectionVec ψ i = productVector α β v from hpre]
    cases l with
    | siteA g =>
      let χ := g *ᵥ (fun x : Qubit × Mediator => α x.1 * v x.2)
      have hSite (a b : Qubit) (k : Mediator) :
          basisColumn ψ W i ((a, b), k) = χ (a, k) * β b :=
        (congrFun step ((a, b), k)).trans (liftA_action g α β v a b k)
      refine ⟨fun a => χ (a, k0) / t k0, β, t, ?_⟩
      ext ⟨⟨a, b⟩, k⟩
      have he : u (a, b) = χ (a, k0) / t k0 * β b := by
        field_simp
        exact (hf (a, b) k0).symm.trans (hSite a b k0)
      change basisColumn ψ W i ((a, b), k) = _
      rw [hf, he]
      rfl
    | siteB g =>
      let χ := g *ᵥ (fun x : Qubit × Mediator => β x.1 * v x.2)
      have hSite (a b : Qubit) (k : Mediator) :
          basisColumn ψ W i ((a, b), k) = α a * χ (b, k) :=
        (congrFun step ((a, b), k)).trans (liftB_action g α β v a b k)
      refine ⟨α, fun b => χ (b, k0) / t k0, t, ?_⟩
      ext ⟨⟨a, b⟩, k⟩
      have he : u (a, b) = α a * (χ (b, k0) / t k0) := by
        field_simp
        exact (hf (a, b) k0).symm.trans (hSite a b k0)
      change basisColumn ψ W i ((a, b), k) = _
      rw [hf, he]
      rfl

private theorem product_column_ppt
    (ctx : QuantumContext Qubit) (ψ : Path → ℂ)
    (hω : ctx.ω.matrix = Matrix.vecMulVec ψ (star ψ))
    (W : CMatrix (Whole Mediator) (Whole Mediator)) (i : Mediator)
    (u v : Qubit → ℂ) (w : Mediator → ℂ) (h : basisColumn ψ W i = productVector u v w) :
    (Classification.partialTranspose
      (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit i i) * Wᴴ))).PosSemidef := by
  rw [pure_matUnit_conjugation _ _ hω, h]
  apply isPSDProductSum_ppt
  let ξ (k : Mediator) (a : Qubit) := w k * u a
  refine ⟨Mediator, inferInstance, fun k => Matrix.vecMulVec (ξ k) (star (ξ k)),
    fun _ => Matrix.vecMulVec v (star v),
    fun _ => Matrix.posSemidef_vecMulVec_self_star _,
    fun _ => Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [partialTraceRight, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, productVector, ξ, star_mul']
  exact Finset.sum_congr rfl fun k _ => by ring


/-- For pure product matter, either isolated vertex in a one-edge four-label
graph gives PPT output for every legal local word. Place the vertex at `e 2`.
The argument permits every letter to mix the input graph components. -/
theorem ctx_native_isolated_pure_input_ppt
    (ctx : QuantumContext Qubit) (α β : Qubit → ℂ)
    (hω : ctx.ω.matrix = Matrix.vecMulVec (fun p : Path => α p.1 * β p.2)
      (star (fun p : Path => α p.1 * β p.2)))
    (H : CMatrix Mediator Mediator)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (e : Fin 4 ≃ Mediator) (hEdge : H (e 0) (e 1) ≠ 0)
    (hIso : ∀ i j : Fin 4, i ≠ j → (2 ≤ i.val ∨ 2 ≤ j.val) → H (e i) (e j) = 0)
    (word : List (LocalLetter Qubit)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit (e 2) (e 2)) *
        (localCircuit word)ᴴ))).PosSemidef := by
  obtain ⟨u,v,w,hh⟩ := ctx_factored_column_product_output ctx α β hω (e 2)
    (fun ψ hψ hp W hW => (ctx_pure_row_analysis ctx ψ hψ hp H hKern e hEdge hIso W hW).2.2)
    word hMem
  exact product_column_ppt ctx _ hω _ _ _ _ _ hh


/-- On the four-label carrier with a nonuniform comparison bus sign, the only
possible visible edges are the two opposite-corner pairs. -/
theorem ctx_four_label_edges_cross_both_coordinates
    (ctx : QuantumContext Qubit) (H : CMatrix Mediator Mediator)
    (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hComm : ∀ k, Commute
      (Matrix.diagonal (fun i : Mediator => if i.1 = i.2 then (1 : ℂ) else -1))
      (compressedEffect ctx.ω.matrix ctx.T k))
    (i j : Mediator) (he : H i j ≠ 0) :
    i.1 ≠ j.1 ∧ i.2 ≠ j.2 := by
  have hij : i ≠ j := fun h => he (h ▸ hDiag j)
  have hs : (if i.1 = i.2 then (1 : ℂ) else -1) =
      (if j.1 = j.2 then (1 : ℂ) else -1) := by
    by_contra h
    apply false_of_edge_invisible ctx hKern hij he
    intro k
    have hc := congrFun (congrFun (hComm k).eq i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hc
    apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr h)
    linear_combination hc
  rcases i with ⟨a, b⟩
  rcases j with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    (first | exact (hij rfl).elim | decide | (exfalso; norm_num at hs))

/-- A native preparation supported on the two isolated labels has zero
output negativity for pure product matter in the one-edge configuration.
Coherence between the two isolated labels is allowed in the input. -/
theorem native_isolated_support_not_gie_of_pure
    (m : Model) (ctx : QuantumContext Qubit) (α β : Qubit → ℂ)
    (hω : ctx.ω.matrix = Matrix.vecMulVec (fun p : Path => α p.1 * β p.2)
      (star (fun p : Path => α p.1 * β p.2)))
    (H : CMatrix Mediator Mediator)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (e : Fin 4 ≃ Mediator) (hEdge : H (e 0) (e 1) ≠ 0)
    (hIso : ∀ i j : Fin 4, i ≠ j → (2 ≤ i.val ∨ 2 ≤ j.val) → H (e i) (e j) = 0)
    (word : List (LocalLetter Qubit)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : Density Mediator)
    (hSupport : ∀ i j : Fin 4, i.val < 2 ∨ j.val < 2 → ρM.matrix (e i) (e j) = 0)
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt m
  rw [hOut]
  let x := ρM.matrix (e 2) (e 2)
  let y := ρM.matrix (e 3) (e 3)
  let R : CMatrix Mediator Mediator := x • matUnit (e 2) (e 2) + y • matUnit (e 3) (e 3)
  let W := localCircuit word
  let X := ρM.matrix - R
  have hK : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
    apply (hKern X).mpr
    have hD (i : Mediator) : X i i = 0 := by
      obtain ⟨r, rfl⟩ := e.surjective i
      fin_cases r
      · have hz := hSupport 0 0 (Or.inl (by decide))
        simp [X, R, matUnit, hz, e.injective.eq_iff]
      · have hz := hSupport 1 1 (Or.inl (by decide))
        simp [X, R, matUnit, hz, e.injective.eq_iff]
      · simp [X, R, x, matUnit, e.injective.eq_iff]
      · simp [X, R, y, matUnit, e.injective.eq_iff]
    refine ⟨hD, ?_⟩
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    obtain ⟨a, rfl⟩ := e.surjective i
    obtain ⟨b, rfl⟩ := e.surjective j
    by_cases hab : a = b
    · subst b; rw [hD, mul_zero]
    · by_cases hRest : 2 ≤ a.val ∨ 2 ≤ b.val
      · rw [hIso a b hab hRest, zero_mul]
      · have hzero := hSupport b a (Or.inl (by omega))
        have hne (r : Fin 4) : ¬ (b = r ∧ a = r) := fun ⟨hb, ha⟩ =>
          hab (ha.trans hb.symm)
        simp [X, R, hzero, matUnit, e.injective.eq_iff, hne 2, hne 3]
  have hReturn := (ctx.hAnn W (word_in_group ctx word hMem) X hK).1
  have hLinear :
      partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρM.matrix) * Wᴴ) =
      partialTraceRight (W * (ctx.ω.matrix ⊗ₖ R) * Wᴴ) := by
    apply sub_eq_zero.mp
    simpa only [X, kron_sub_right, Matrix.mul_sub, Matrix.sub_mul, partialTraceRight_sub] using hReturn
  rw [hLinear]
  have hTwo := ctx_native_isolated_pure_input_ppt ctx α β hω H hKern e hEdge hIso word hMem
  let swap : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  let e' := swap.trans e
  have hs0 : swap 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have hs1 : swap 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have hs2 : swap 2 = 3 := Equiv.swap_apply_left _ _
  have hs3 : swap 3 = 2 := Equiv.swap_apply_right _ _
  have hsPres (i : Fin 4) : 2 ≤ i.val → 2 ≤ (swap i).val := by
    fin_cases i <;> simp [hs0, hs1, hs2, hs3]
  have hIso' (i j : Fin 4) (hij : i ≠ j) (h : 2 ≤ i.val ∨ 2 ≤ j.val) :
      H (e' i) (e' j) = 0 :=
    hIso (swap i) (swap j) (swap.injective.ne hij) (h.imp (hsPres i) (hsPres j))
  have hEdge' : H (e' 0) (e' 1) ≠ 0 := by simpa only [e', Equiv.trans_apply, hs0, hs1] using hEdge
  have hThree := ctx_native_isolated_pure_input_ppt ctx α β hω H hKern e' hEdge' hIso' word hMem
  simp only [e', Equiv.trans_apply, hs2] at hThree
  have hReadout (U V : CMatrix (Whole Mediator) (Whole Mediator)) :
      Classification.partialTranspose (partialTraceRight (x • U + y • V)) =
      x • Classification.partialTranspose (partialTraceRight U) +
        y • Classification.partialTranspose (partialTraceRight V) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Classification.partialTranspose, partialTraceRight, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
  simpa only [R, Matrix.kronecker_add, Matrix.kronecker_smul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, hReadout, W] using
    (hTwo.smul (show 0 ≤ x from ρM.positive.diag_nonneg)).add
      (hThree.smul (show 0 ≤ y from ρM.positive.diag_nonneg))


section PurificationFrame

open scoped InnerProductSpace

private theorem isometry_of_equal_row_grams {I E : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (x y : I → E) (h : ∀ i j, ⟪x i, x j⟫_ℂ = ⟪y i, y j⟫_ℂ) :
    ∃ U : E →ₗᵢ[ℂ] E, ∀ i, U (x i) = y i := by
  let A := Fintype.linearCombination ℂ x
  let B := Fintype.linearCombination ℂ y
  have hg (a b : I → ℂ) : ⟪A a, A b⟫_ℂ = ⟪B a, B b⟫_ℂ := by
    simp only [A, B, Fintype.linearCombination_apply, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, h]
  have hk : LinearMap.ker A ≤ LinearMap.ker B := by
    intro a ha
    rw [LinearMap.mem_ker] at ha ⊢
    exact inner_self_eq_zero.mp (by simpa only [ha, inner_zero_left] using (hg a a).symm)
  let L : LinearMap.range A →ₗ[ℂ] E :=
    ((LinearMap.ker A).liftQ B hk).comp A.quotKerEquivRange.symm.toLinearMap
  have hL (a : I → ℂ) : L ⟨A a, LinearMap.mem_range_self A a⟩ = B a := by
    have he : A.quotKerEquivRange (Submodule.Quotient.mk a) =
        ⟨A a, LinearMap.mem_range_self A a⟩ := by
      exact Subtype.ext (A.quotKerEquivRange_apply_mk a)
    rw [← he]
    simp [L, Submodule.liftQ_apply]
  have hIsom (u v : LinearMap.range A) : ⟪L u, L v⟫_ℂ = ⟪u, v⟫_ℂ := by
    obtain ⟨u, ⟨a, rfl⟩⟩ := u
    obtain ⟨v, ⟨b, rfl⟩⟩ := v
    rw [hL, hL]
    exact (hg a b).symm
  let U := L.isometryOfInner hIsom
  refine ⟨U.extend, fun i => ?_⟩
  have hx : A (Pi.single i 1) = x i := by
    simp [A, Fintype.linearCombination_apply, Pi.single_apply]
  have hy : B (Pi.single i 1) = y i := by
    simp [B, Fintype.linearCombination_apply, Pi.single_apply]
  rw [← hx]
  exact (LinearIsometry.extend_apply U ⟨A _, LinearMap.mem_range_self _ _⟩).trans
    ((hL _).trans hy)

private theorem isometry_eigenbasis_of_finrank_two {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (hdim : Module.finrank ℂ E = 2) (U : E →ₗᵢ[ℂ] E) :
    ∃ (b : OrthonormalBasis Qubit ℂ E) (z : Qubit → ℂ), ∀ i, U (b i) = z i • b i := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hdim]; decide)
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue (U.toLinearMap : Module.End ℂ E)
  obtain ⟨x, hx⟩ := hz.exists_hasEigenvector
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx.2
  have hz0 : z ≠ 0 := by
    intro h
    have hh := hx.apply_eq_smul
    rw [h, zero_smul] at hh
    exact hx.2 (U.injective (hh.trans (map_zero U).symm))
  let x' := ((‖x‖⁻¹ : ℝ) : ℂ) • x
  have hx' : ‖x'‖ = 1 := by
    dsimp only [x']
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hn]
  have hxx : x' ≠ 0 := norm_ne_zero_iff.mp (by rw [hx']; exact one_ne_zero)
  have hUx : U x' = z • x' := by
    have h : U x = z • x := hx.apply_eq_smul
    rw [show x' = ((‖x‖⁻¹ : ℝ) : ℂ) • x from rfl, map_smul, h, smul_comm]
  let S : Submodule ℂ E := (ℂ ∙ x')ᗮ
  letI : Fact (Module.finrank ℂ E = 1 + 1) := ⟨hdim⟩
  let bS : OrthonormalBasis (Fin 1) ℂ S := OrthonormalBasis.fromOrthogonalSpanSingleton 1 hxx
  let y : E := bS 0
  have hy : ⟪x', y⟫_ℂ = 0 :=
    (bS 0).property _ (Submodule.mem_span_singleton_self x')
  have hUy : U y ∈ S := by
    intro a ha
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha
    rw [inner_smul_left]
    suffices hh : ⟪x', U y⟫_ℂ = 0 by rw [hh, mul_zero]
    have hh := U.inner_map_map x' y
    rw [hUx, hy, inner_smul_left] at hh
    exact (mul_eq_zero.mp hh).resolve_left (by simpa using hz0)
  let w := (bS.repr ⟨U y, hUy⟩).ofLp 0
  have hY : U y = w • y := by
    have hh := bS.sum_repr ⟨U y, hUy⟩
    rw [Fin.sum_univ_one] at hh
    exact (congrArg Subtype.val hh).symm
  let f : Qubit → E := ![x', y]
  have hf : Orthonormal ℂ f := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · simp [f, inner_self_eq_norm_sq_to_K, hx']
    · exact hy
    · exact inner_eq_zero_symm.mp hy
    · change ⟪bS 0, bS 0⟫_ℂ = 1
      simpa only [if_pos rfl] using orthonormal_iff_ite.mp bS.orthonormal 0 0
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range f) := by
    exact (hf.linearIndependent.span_eq_top_of_card_eq_finrank (by simpa using hdim.symm)).ge
  let b := OrthonormalBasis.mk hf hspan
  have hb (i : Qubit) : b i = f i := OrthonormalBasis.coe_mk hf hspan ▸ rfl
  refine ⟨b, ![z,w], fun i => ?_⟩
  rw [hb]
  fin_cases i
  · exact hUx
  · exact hY

end PurificationFrame


section EdgeFrame

open scoped InnerProductSpace

private def matterEnvVec (u : Path → ℂ) (v : EuclideanSpace ℂ Mediator) :
    Whole Mediator → ℂ := fun x => u x.1 * v.ofLp x.2

private theorem inner_phase_gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (z : ℂ) (a b c d : E) (h : z * inner ℂ b c = star z * inner ℂ a d) :
    inner ℂ (z • a + Complex.I • b) (z • c + Complex.I • d) =
      inner ℂ (z • a - Complex.I • b) (z • c - Complex.I • d) := by
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    inner_smul_left,inner_smul_right,starRingEnd_apply,hI]
  linear_combination -2 * Complex.I * h

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 150000 in
private theorem frame_of_hermitian_cross
    (R : Submodule ℂ (EuclideanSpace ℂ Mediator)) (hR : Module.finrank ℂ R = 2)
    (a b : Whole Mediator → ℂ) (ha : ∀ p, row a p ∈ R) (hb : ∀ p, row b p ∈ R)
    (z : ℂ) (hz : z ≠ 0)
    (h : ∀ p q, z * (∑ k : Mediator, a (p,k) * star (b (q,k))) =
      star z * (∑ k : Mediator, b (p,k) * star (a (q,k)))) :
    ∃ (u : Qubit → Path → ℂ) (v : Qubit → EuclideanSpace ℂ Mediator),
      Orthonormal ℂ v ∧ ∃ c d : Qubit → ℂ,
      a = ∑ j, c j • matterEnvVec (u j) (v j) ∧
      b = ∑ j, d j • matterEnvVec (u j) (v j) := by
  letI : InnerProductSpace ℂ ℂ := RCLike.innerProductSpace
  letI : InnerProductSpace ℂ (EuclideanSpace ℂ Mediator) :=
    PiLp.innerProductSpace (fun _ : Mediator => ℂ)
  letI : InnerProductSpace ℂ ↥R := Submodule.innerProductSpace R
  let aR (p : Path) : R := ⟨row a p, ha p⟩
  let bR (p : Path) : R := ⟨row b p, hb p⟩
  let x (p : Path) : R := z • aR p + Complex.I • bR p
  let y (p : Path) : R := z • aR p - Complex.I • bR p
  have hGram (p q : Path) : ⟪x p, x q⟫_ℂ = ⟪y p, y q⟫_ℂ := by
    have h0 : z * inner ℂ (bR p) (aR q) = star z * inner ℂ (aR p) (bR q) := by
      change z * inner ℂ (row b p) (row a q) = star z * inner ℂ (row a p) (row b q)
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, row,
        WithLp.ofLp_toLp, dotProduct, Pi.star_apply] using h q p
    exact inner_phase_gram z (aR p) (bR p) (aR q) (bR q) h0
  obtain ⟨U, hU⟩ := isometry_of_equal_row_grams x y hGram
  obtain ⟨e, f, hf⟩ := isometry_eigenbasis_of_finrank_two hR U
  let v (j : Qubit) : EuclideanSpace ℂ Mediator := e j
  let u (j : Qubit) (p : Path) := (e.repr (x p)).ofLp j
  have hRepr (p : Path) (j : Qubit) : (e.repr (y p)).ofLp j = f j * u j p := by
    have hVec : y p = ∑ j, (u j p * f j) • e j := by
      calc
        _ = U (x p) := (hU p).symm
        _ = U (∑ j, u j p • e j) := by rw [show (∑ j, u j p • e j) = x p from e.sum_repr _]
        _ = _ := by simp only [map_sum, map_smul, hf, smul_smul]
    rw [hVec]
    have hx : e.repr (∑ j, (u j p * f j) • e j) =
        ∑ j, (u j p * f j) • e.repr (e j) := by simp only [map_sum,map_smul]
    rw [hx, WithLp.ofLp_sum]
    simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  have hcoord (p : Path) (j : Qubit) :
      (e.repr (aR p)).ofLp j = ((1 + f j) / (2 * z)) * u j p ∧
      (e.repr (bR p)).ofLp j = ((1 - f j) / (2 * Complex.I)) * u j p := by
    have hxp : z * (e.repr (aR p)).ofLp j + Complex.I * (e.repr (bR p)).ofLp j =
        u j p := by simp [u, x, map_add, map_smul]
    have hyp : z * (e.repr (aR p)).ofLp j - Complex.I * (e.repr (bR p)).ofLp j =
        f j * u j p := by
      have hh := hRepr p j
      simpa [y, map_sub, map_smul, WithLp.ofLp_sub, WithLp.ofLp_smul] using hh
    constructor
    · field_simp [hz]
      linear_combination hxp + hyp
    · field_simp [Complex.I_ne_zero]
      linear_combination hxp - hyp
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    exact orthonormal_iff_ite.mp e.orthonormal i j
  refine ⟨u, v, hv, fun j => (1 + f j)/(2*z), fun j => (1-f j)/(2*Complex.I), ?_, ?_⟩
  · ext ⟨p,k⟩
    have hsum := congrFun (congrArg (fun t : R => (t : EuclideanSpace ℂ Mediator).ofLp)
      (e.sum_repr (aR p))) k
    simp only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      show (↑(aR p) : EuclideanSpace ℂ Mediator).ofLp k = a (p,k) from rfl] at hsum
    rw [← hsum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matterEnvVec, v]
    exact Finset.sum_congr rfl fun i _ => by rw [(hcoord p i).1,mul_assoc]
  · ext ⟨p,k⟩
    have hsum := congrFun (congrArg (fun t : R => (t : EuclideanSpace ℂ Mediator).ofLp)
      (e.sum_repr (bR p))) k
    simp only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      show (↑(bR p) : EuclideanSpace ℂ Mediator).ofLp k = b (p,k) from rfl] at hsum
    rw [← hsum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matterEnvVec, v]
    exact Finset.sum_congr rfl fun i _ => by rw [(hcoord p i).2,mul_assoc]

end EdgeFrame


section Spectator

open scoped InnerProductSpace

private def tripleRow (χ : Qubit → Mediator → ℂ) (β : Qubit → ℂ) :
    Whole Mediator → ℂ := fun x => χ x.1.1 x.2 * β x.1.2

private theorem spectatorProduct_of_frame
    (u : Qubit → Path → ℂ) (v : Qubit → EuclideanSpace ℂ Mediator)
    (hv : Orthonormal ℂ v) (hu : ∀ j, u j ≠ 0)
    (χ : Qubit → Qubit → Mediator → ℂ) (β : Qubit → Qubit → ℂ)
    (hSpan : ∀ j, ∃ c d : ℂ, matterEnvVec (u j) (v j) =
      c • tripleRow (χ 0) (β 0) + d • tripleRow (χ 1) (β 1)) :
    ∀ j, ∃ α γ : Qubit → ℂ, ∀ a b : Qubit, u j (a,b) = α a * γ b := by
  have hV (j : Qubit) : ∃ k, (v j).ofLp k ≠ 0 := by
    by_contra! h
    have hz : v j = 0 := WithLp.ofLp_injective 2 (funext h)
    have hn := hv.norm_eq_one j
    rw [hz, norm_zero] at hn
    exact zero_ne_one hn
  let det := β 0 0 * β 1 1 - β 0 1 * β 1 0
  intro j
  obtain ⟨c,d,hj⟩ := hSpan j
  have hAt (a b : Qubit) (k : Mediator) : u j (a,b) * (v j).ofLp k =
      (c * χ 0 a k) * β 0 b + (d * χ 1 a k) * β 1 b := by
    have hh := congrFun hj ((a,b),k)
    simp only [matterEnvVec, tripleRow, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hh
    linear_combination hh
  obtain ⟨k0,hk0⟩ := hV j
  by_cases hd0 : det = 0
  · by_cases h0 : β 0 = 0
    · refine ⟨fun a => d * χ 1 a k0 / (v j).ofLp k0, β 1, fun a b => ?_⟩
      have hh := hAt a b k0
      simp only [h0, Pi.zero_apply, mul_zero, zero_add] at hh
      field_simp [hk0]
      linear_combination hh
    · have hβ : ∃ r : ℂ, β 1 = r • β 0 := by
        have hDet := sub_eq_zero.mp hd0
        by_cases h00 : β 0 0 = 0
        · have h01 : β 0 1 ≠ 0 := by
            intro h
            apply h0
            funext b
            fin_cases b
            · exact h00
            · exact h
          have h10 : β 1 0 = 0 := by
            rw [h00, zero_mul] at hDet
            exact (mul_eq_zero.mp hDet.symm).resolve_left h01
          refine ⟨β 1 1 / β 0 1, ?_⟩
          funext b
          fin_cases b
          · simp [h00,h10]
          · simp [div_mul_cancel₀ _ h01]
        · refine ⟨β 1 0 / β 0 0, ?_⟩
          funext b
          fin_cases b
          · simp [div_mul_cancel₀ _ h00]
          · change β 1 1 = (β 1 0 / β 0 0) * β 0 1
            field_simp [h00]
            linear_combination hDet
      obtain ⟨r,hr⟩ := hβ
      refine ⟨fun a => (c * χ 0 a k0 + d * χ 1 a k0 * r) / (v j).ofLp k0,
        β 0, fun a b => ?_⟩
      have hh := hAt a b k0
      rw [hr] at hh
      simp only [Pi.smul_apply, smul_eq_mul] at hh
      field_simp [hk0]
      linear_combination hh
  · have hSplit : c = 0 ∨ d = 0 := by
      by_contra! hBoth
      let j' : Qubit := if j = 0 then 1 else 0
      have hj' : j ≠ j' := by fin_cases j <;> decide
      let τ (i a : Qubit) := ∑ k : Mediator, star ((v j').ofLp k) * χ i a k
      have eqProjected (i : Qubit) (r s : ℂ)
          (h : matterEnvVec (u i) (v i) =
            r • tripleRow (χ 0) (β 0) + s • tripleRow (χ 1) (β 1)) (a b : Qubit) :
          u i (a,b) * (if j' = i then 1 else 0) =
            (r * τ 0 a) * β 0 b + (s * τ 1 a) * β 1 b := by
        have horth := orthonormal_iff_ite.mp hv j' i
        rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
        have hsum : (∑ k : Mediator, star ((v j').ofLp k) * (v i).ofLp k) =
            if j' = i then 1 else 0 := by
          rw [← horth]
          exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]
        rw [← hsum]
        calc
          _ = ∑ k : Mediator, star ((v j').ofLp k) * (u i (a,b) * (v i).ofLp k) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
          _ = ∑ k : Mediator, ((r * (star ((v j').ofLp k) * χ 0 a k)) * β 0 b +
              (s * (star ((v j').ofLp k) * χ 1 a k)) * β 1 b) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have hh := congrFun h ((a,b),k)
            simp only [matterEnvVec, tripleRow, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hh
            linear_combination (star ((v j').ofLp k)) * hh
          _ = _ := by simp only [τ, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      have h0 (a : Qubit) : τ 0 a = 0 := by
        have h₀ := eqProjected j c d hj a 0
        have h₁ := eqProjected j c d hj a 1
        simp only [if_neg hj'.symm, mul_zero] at h₀ h₁
        have hh : (c * det) * τ 0 a = 0 := by
          dsimp only [det]
          linear_combination -(β 1 1) * h₀ + (β 1 0) * h₁
        exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero hBoth.1 hd0)
      have h1 (a : Qubit) : τ 1 a = 0 := by
        have h₀ := eqProjected j c d hj a 0
        have h₁ := eqProjected j c d hj a 1
        simp only [if_neg hj'.symm, mul_zero] at h₀ h₁
        have hh : (d * det) * τ 1 a = 0 := by
          dsimp only [det]
          linear_combination (β 0 1) * h₀ - (β 0 0) * h₁
        exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero hBoth.2 hd0)
      obtain ⟨r,s,hh⟩ := hSpan j'
      apply hu j'
      ext ⟨a,b⟩
      simpa only [eq_self, if_true, mul_one, h0, h1, mul_zero, zero_mul, add_zero, Pi.zero_apply] using
        eqProjected j' r s hh a b
    rcases hSplit with hc | hd
    · refine ⟨fun a => d * χ 1 a k0 / (v j).ofLp k0, β 1, fun a b => ?_⟩
      have hh := hAt a b k0
      rw [hc, zero_mul, zero_mul, zero_add] at hh
      field_simp [hk0]
      linear_combination hh
    · refine ⟨fun a => c * χ 0 a k0 / (v j).ofLp k0, β 0, fun a b => ?_⟩
      have hh := hAt a b k0
      rw [hd, zero_mul, zero_mul, add_zero] at hh
      field_simp [hk0]
      linear_combination hh

end Spectator


section PureEdgePrefix

open scoped InnerProductSpace

private def pairSpan (v : Qubit → Whole Mediator → ℂ) :
    Submodule ℂ (Whole Mediator → ℂ) := Submodule.span ℂ (Set.range v)

private theorem pairSpan_coefficients {v : Qubit → Whole Mediator → ℂ}
    {x : Whole Mediator → ℂ} (h : x ∈ pairSpan v) :
    ∃ c d : ℂ, x = c • v 0 + d • v 1 := by
  obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
  exact ⟨z 0, z 1, by simpa only [Fin.sum_univ_two] using hz.symm⟩

private theorem basis_pair_independent (ψ : Path → ℂ) (hψ : ψ ≠ 0)
    (W : CMatrix (Whole Mediator) (Whole Mediator)) (hW : Wᴴ * W = 1)
    (e : Fin 4 ≃ Mediator) :
    LinearIndependent ℂ (fun j : Qubit => basisColumn ψ W (e (Fin.castLE (by decide) j))) := by
  apply linearIndependent_fin2.mpr
  exact ⟨basisColumn_ne_zero ψ hψ W hW (e 1),
    fun c => (basisColumn_not_smul ψ hψ W hW (e 0) (e 1) (e.injective.ne (by decide)) c).symm⟩

private theorem frame_same_span
    (φ v : Qubit → Whole Mediator → ℂ) (hφ : LinearIndependent ℂ φ)
    (h : ∀ i, φ i ∈ pairSpan v) :
    pairSpan φ = pairSpan v ∧ LinearIndependent ℂ v := by
  have hLe : pairSpan φ ≤ pairSpan v := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h i)
  have hDim : Module.finrank ℂ (pairSpan φ) = Fintype.card Qubit := finrank_span_eq_card hφ
  have hvLe : Module.finrank ℂ (pairSpan v) ≤ Fintype.card Qubit :=
    finrank_range_le_card v
  have he := Submodule.eq_of_le_of_finrank_le hLe (hvLe.trans_eq hDim.symm)
  refine ⟨he, linearIndependent_iff_card_eq_finrank_span.mpr ?_⟩
  change Fintype.card Qubit = Module.finrank ℂ (pairSpan v)
  rw [← he, hDim]

private def edgeColumnFamily (ψ : Path → ℂ)
    (W : CMatrix (Whole Mediator) (Whole Mediator)) (e : Fin 4 ≃ Mediator)
    (i : Qubit) : Whole Mediator → ℂ :=
  basisColumn ψ W (e (Fin.castLE (by decide) i))

private theorem ctx_edge_frame_of_mem
    (ctx : QuantumContext Qubit) (ψ : Path → ℂ) (hψ : ψ ≠ 0)
    (hω : ctx.ω.matrix = Matrix.vecMulVec ψ (star ψ))
    (H : CMatrix Mediator Mediator) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (e : Fin 4 ≃ Mediator) (hEdge : H (e 0) (e 1) ≠ 0)
    (hIso : ∀ i j : Fin 4, i ≠ j → (2 ≤ i.val ∨ 2 ≤ j.val) → H (e i) (e j) = 0)
    (W : CMatrix (Whole Mediator) (Whole Mediator)) (hMem : W ∈ ctx.G) :
    ∃ (u : Qubit → Path → ℂ) (v : Qubit → EuclideanSpace ℂ Mediator),
      Orthonormal ℂ v ∧ (∀ j, u j ≠ 0) ∧
      pairSpan (edgeColumnFamily ψ W e) = pairSpan (fun j => matterEnvVec (u j) (v j)) := by
  obtain ⟨⟨R, hR, h0, h1⟩, hRel, _⟩ :=
    ctx_pure_row_analysis ctx ψ hψ hω H hKern e hEdge hIso W hMem
  have hConj : H (e 1) (e 0) = star (H (e 0) (e 1)) := by
    exact (congrFun (congrFun hH.eq (e 1)) (e 0)).symm
  rw [hConj] at hRel
  obtain ⟨u,v,hv,c,d,hc,hd⟩ := frame_of_hermitian_cross R hR _ _ h0 h1 _ hEdge hRel
  let f (j : Qubit) := matterEnvVec (u j) (v j)
  have hc' (i : Qubit) : edgeColumnFamily ψ W e i ∈ pairSpan f := by
    apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
    fin_cases i
    · exact ⟨c, hc.symm⟩
    · exact ⟨d, hd.symm⟩
  obtain ⟨hSpan,hLi⟩ := frame_same_span _ f
    (basis_pair_independent ψ hψ W (ctx.hG_unit W hMem).1 e) hc'
  refine ⟨u,v,hv,fun j hj => hLi.ne_zero j ?_,hSpan⟩
  funext x
  simp [f, matterEnvVec, hj]

private theorem push_span_through_letter
    (ψ : Path → ℂ) (e : Fin 4 ≃ Mediator) (pre : List (LocalLetter Qubit))
    (l : LocalLetter Qubit) (P Q : Qubit → Whole Mediator → ℂ)
    (hP : pairSpan (edgeColumnFamily ψ (localCircuit pre) e) = pairSpan P)
    (hQ : pairSpan (edgeColumnFamily ψ (localCircuit (pre ++ [l])) e) = pairSpan Q)
    (k : Qubit) :
    ∃ c d : ℂ, Q k = c • (l.toMatrix *ᵥ P 0) + d • (l.toMatrix *ᵥ P 1) := by
  apply pairSpan_coefficients (v := fun j => l.toMatrix *ᵥ P j)
  have hsub : pairSpan (edgeColumnFamily ψ (localCircuit (pre ++ [l])) e) ≤
      pairSpan (fun j => l.toMatrix *ᵥ P j) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have hpre : edgeColumnFamily ψ (localCircuit pre) e j ∈ pairSpan P := by
      rw [← hP]
      exact Submodule.subset_span ⟨j,rfl⟩
    obtain ⟨a,b,hab⟩ := pairSpan_coefficients hpre
    have he :
        edgeColumnFamily ψ (localCircuit (pre ++ [l])) e j =
          l.toMatrix *ᵥ edgeColumnFamily ψ (localCircuit pre) e j := by
      simp only [edgeColumnFamily, basisColumn, localCircuit_append, localCircuit,
        Matrix.one_mul, Matrix.mulVec_mulVec]
    rw [he,hab,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0,rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1,rfl⟩))
  have h : Q k ∈ pairSpan Q := Submodule.subset_span ⟨k,rfl⟩
  rw [← hQ] at h
  exact hsub h

private theorem pure_edge_product_prefixes
    (ctx : QuantumContext Qubit) (α β : Qubit → ℂ)
    (ψ : Path → ℂ) (hψ : ψ ≠ 0) (hProd : ∀ p : Path, ψ p = α p.1 * β p.2)
    (hω : ctx.ω.matrix = Matrix.vecMulVec ψ (star ψ))
    (H : CMatrix Mediator Mediator) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (e : Fin 4 ≃ Mediator) (hEdge : H (e 0) (e 1) ≠ 0)
    (hIso : ∀ i j : Fin 4, i ≠ j → (2 ≤ i.val ∨ 2 ≤ j.val) → H (e i) (e j) = 0)
    (word : List (LocalLetter Qubit)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G) :
    ∃ (u : Qubit → Path → ℂ) (v : Qubit → EuclideanSpace ℂ Mediator),
      Orthonormal ℂ v ∧ pairSpan (edgeColumnFamily ψ (localCircuit word) e) =
          pairSpan (fun j => matterEnvVec (u j) (v j)) ∧
      (∀ j, ∃ a b : Qubit → ℂ, ∀ p : Path, u j p = a p.1 * b p.2) := by
  induction word using List.reverseRecOn with
  | nil =>
    let ee (i : Qubit) := e (Fin.castLE (by decide) i)
    let v (j : Qubit) := EuclideanSpace.basisFun Mediator ℂ (ee j)
    have hi : Function.Injective ee := fun _ _ h => Fin.ext (congrArg (fun k : Fin 4 => k.val) (e.injective h))
    have hEq (j : Qubit) : edgeColumnFamily ψ (localCircuit []) e j = matterEnvVec ψ (v j) := by
      ext ⟨p,k⟩
      by_cases hk : k = ee j <;>
        simp [edgeColumnFamily, basisColumn, localCircuit, injectionVec, matterEnvVec, v,
          EuclideanSpace.basisFun_apply, hk, ee]
    exact ⟨fun _ => ψ, v, (EuclideanSpace.basisFun Mediator ℂ).orthonormal.comp ee hi,
      congrArg pairSpan (funext hEq), fun _ => ⟨α,β,hProd⟩⟩
  | append_singleton pre l ih =>
    obtain ⟨u₀,v₀,_,h₀,hprod⟩ := ih fun l hl => hMem l (List.mem_append_left _ hl)
    let W := localCircuit (pre ++ [l])
    obtain ⟨u,v,hv,hu,hSpan⟩ := ctx_edge_frame_of_mem ctx ψ hψ hω H hH hKern e hEdge hIso
      W (word_in_group ctx _ hMem)
    refine ⟨u,v,hv,hSpan,?_⟩
    have move (k : Qubit) := push_span_through_letter ψ e pre l _ _ h₀ hSpan k
    choose aa bb hP using hprod
    have inputVec (j : Qubit) :
        matterEnvVec (u₀ j) (v₀ j) = productVector (aa j) (bb j) (v₀ j).ofLp := by
      funext x
      exact congrArg (· * (v₀ j).ofLp x.2) (hP j x.1)
    cases l with
    | siteA g =>
      let χ (j : Qubit) (a : Qubit) (k : Mediator) :=
        (g *ᵥ (fun x : Qubit × Mediator => aa j x.1 * (v₀ j).ofLp x.2)) (a,k)
      have he (j : Qubit) :
          (LocalLetter.siteA g).toMatrix *ᵥ matterEnvVec (u₀ j) (v₀ j) = tripleRow (χ j) (bb j) := by
        rw [inputVec]
        ext ⟨⟨a,b⟩,k⟩
        exact liftA_action g (aa j) (bb j) (v₀ j).ofLp a b k
      simp only [he] at move
      intro j
      obtain ⟨a,b,h⟩ := spectatorProduct_of_frame u v hv hu χ bb move j
      exact ⟨a,b,fun ⟨p,q⟩ => h p q⟩
    | siteB g =>
      let χ (j : Qubit) (a : Qubit) (k : Mediator) :=
        (g *ᵥ (fun x : Qubit × Mediator => bb j x.1 * (v₀ j).ofLp x.2)) (a,k)
      let flip (x : Whole Mediator → ℂ) (p : Whole Mediator) := x (p.1.swap,p.2)
      let u' (j : Qubit) (p : Path) := u j p.swap
      have move' (j : Qubit) : ∃ c d : ℂ, matterEnvVec (u' j) (v j) =
          c • tripleRow (χ 0) (aa 0) + d • tripleRow (χ 1) (aa 1) := by
        obtain ⟨c,d,h⟩ := move j
        refine ⟨c,d,?_⟩
        ext ⟨⟨a,b⟩,k⟩
        have h0 := congrFun (congrArg flip h) ((a,b),k)
        simp only [flip, Prod.swap_prod_mk, inputVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
        have he (j : Qubit) :
            (localLiftB g *ᵥ productVector (aa j) (bb j) (v₀ j).ofLp) ((b,a),k) =
              aa j b * χ j a k := liftB_action g (aa j) (bb j) (v₀ j).ofLp b a k
        rw [show (LocalLetter.siteB g).toMatrix = localLiftB g from rfl,
          he 0, he 1] at h0
        simp only [u', matterEnvVec, tripleRow, Prod.swap_prod_mk, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, χ] at h0 ⊢
        linear_combination h0
      have hu' (j : Qubit) : u' j ≠ 0 := by
        intro h
        apply hu j
        funext p
        exact congrFun h p.swap
      intro j
      obtain ⟨a,b,h⟩ := spectatorProduct_of_frame u' v hv hu' χ aa move' j
      exact ⟨b,a,fun ⟨p,q⟩ => (h q p).trans (mul_comm _ _)⟩

end PureEdgePrefix


section PureEdgeReadout

open scoped InnerProductSpace

private abbrev edgeLabel (e : Fin 4 ≃ Mediator) (i : Qubit) : Mediator :=
  e (Fin.castLE (by decide) i)

private def embedEdge (e : Fin 4 ≃ Mediator) (ρ : CMatrix Qubit Qubit) : CMatrix Mediator Mediator :=
  ∑ i : Qubit, ∑ j : Qubit, ρ i j • matUnit (edgeLabel e i) (edgeLabel e j)

private def nativeMatterMap (ctx : QuantumContext Qubit)
    (W : CMatrix (Whole Mediator) (Whole Mediator)) :
    CMatrix Mediator Mediator →ₗ[ℂ] CMatrix Path Path where
  toFun X := partialTraceRight (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ)
  map_add' X Y := by
    rw [Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul]
    exact map_add (partialTraceRightLinear Mediator) _ _
  map_smul' c X := by
    rw [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]
    exact map_smul (partialTraceRightLinear Mediator) _ _

private theorem row_frame_readout
    (u : Qubit → Path → ℂ) (v : Qubit → EuclideanSpace ℂ Mediator)
    (hv : Orthonormal ℂ v) (S : CMatrix Qubit Qubit) :
    let A : CMatrix (Whole Mediator) Qubit := fun x j => matterEnvVec (u j) (v j) x
    partialTraceRight (A * S * Aᴴ) =
      ∑ j : Qubit, S j j • Matrix.vecMulVec (u j) (star (u j)) := by
  intro A
  ext p q
  have hOrtho (i j : Qubit) :
      (∑ k : Mediator, (v i).ofLp k * star ((v j).ofLp k)) =
        if j = i then 1 else 0 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply] using
      orthonormal_iff_ite.mp hv j i
  calc
    _ = ∑ k : Mediator, ∑ j : Qubit, ∑ i : Qubit,
        (S i j * (u i p * star (u j q))) * ((v i).ofLp k * star ((v j).ofLp k)) := by
      simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun i _ => ?_
      change u i p * (v i).ofLp k * S i j * star (u j q * (v j).ofLp k) = _
      rw [star_mul']
      ring
    _ = ∑ j : Qubit, ∑ i : Qubit, (S i j * (u i p * star (u j q))) *
        (if j = i then 1 else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, hOrtho]
    _ = _ := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
        Pi.star_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ h; simp [Ne.symm h]
      · simp

private theorem pure_edge_readout_eq_gram
    (ctx : QuantumContext Qubit) (ψ : Path → ℂ)
    (hω : ctx.ω.matrix = Matrix.vecMulVec ψ (star ψ))
    (W : CMatrix (Whole Mediator) (Whole Mediator))
    (e : Fin 4 ≃ Mediator) (ρ : CMatrix Qubit Qubit) :
    let V : CMatrix (Whole Mediator) Qubit := fun x i => edgeColumnFamily ψ W e i x
    nativeMatterMap ctx W (embedEdge e ρ) = partialTraceRight (V * ρ * Vᴴ) := by
  intro V
  have hRaw : W * (ctx.ω.matrix ⊗ₖ embedEdge e ρ) * Wᴴ =
      ∑ i : Qubit, ∑ j : Qubit, ρ i j • Matrix.vecMulVec
        (edgeColumnFamily ψ W e i) (star (edgeColumnFamily ψ W e j)) := by
    simp only [embedEdge, Fin.sum_univ_two, Matrix.kronecker_add, Matrix.kronecker_smul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      pure_matUnit_conjugation _ ψ hω, edgeColumnFamily, edgeLabel]
  change partialTraceRight (W * (ctx.ω.matrix ⊗ₖ embedEdge e ρ) * Wᴴ) = _
  rw [hRaw]
  congr 1
  ext p q
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Pi.star_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
    change ρ i j * (V p i * star (V q j)) = V p i * ρ i j * star (V q j)
    ring

private theorem pure_state_nonzero (ρ : Density Path) (ψ : Path → ℂ)
    (hω : ρ.matrix = Matrix.vecMulVec ψ (star ψ)) : ψ ≠ 0 := by
  intro hz
  have h := ρ.trace_one
  rw [hω,hz,Matrix.trace_vecMulVec] at h
  simp at h

/-- The visible two-label block is PPT for every legal local word on a
pure product matter input, allowing arbitrary component mixing. The source
has one edge in the enumerated pair and two isolated labels. -/
theorem ctx_native_pure_edge_input_ppt
    (ctx : QuantumContext Qubit) (α β : Qubit → ℂ)
    (hω : ctx.ω.matrix = Matrix.vecMulVec (fun p : Path => α p.1 * β p.2)
      (star (fun p : Path => α p.1 * β p.2)))
    (H : CMatrix Mediator Mediator) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (e : Fin 4 ≃ Mediator) (hEdge : H (e 0) (e 1) ≠ 0)
    (hIso : ∀ i j : Fin 4, i ≠ j → (2 ≤ i.val ∨ 2 ≤ j.val) → H (e i) (e j) = 0)
    (word : List (LocalLetter Qubit)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρ : CMatrix Qubit Qubit) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (nativeMatterMap ctx (localCircuit word)
      (embedEdge e ρ))).PosSemidef := by
  let ψ (p : Path) := α p.1 * β p.2
  let W := localCircuit word
  obtain ⟨u,v,hv,hSpan,hFact⟩ := pure_edge_product_prefixes ctx α β ψ
    (pure_state_nonzero _ _ hω) (fun _ => rfl) hω H hH hKern e hEdge hIso word hMem
  have hCoord (i : Qubit) : ∃ c : Qubit → ℂ,
      ∑ j, c j • matterEnvVec (u j) (v j) = edgeColumnFamily ψ W e i := by
    apply (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    change edgeColumnFamily ψ W e i ∈ pairSpan (fun j => matterEnvVec (u j) (v j))
    rw [← hSpan]
    exact Submodule.subset_span ⟨i,rfl⟩
  choose c hc using hCoord
  let V : CMatrix (Whole Mediator) Qubit := fun x i => edgeColumnFamily ψ W e i x
  let A : CMatrix (Whole Mediator) Qubit := fun x j => matterEnvVec (u j) (v j) x
  let C : CMatrix Qubit Qubit := fun j i => c i j
  have hV : V = A * C := by
    ext x i
    have h := congrFun (hc i) x
    simp only [V, A, C, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
    simpa only [mul_comm] using h.symm
  let S := C * ρ * Cᴴ
  have hS : S.PosSemidef := hρ.mul_mul_conjTranspose_same C
  change (Classification.partialTranspose (nativeMatterMap ctx W (embedEdge e ρ))).PosSemidef
  rw [pure_edge_readout_eq_gram ctx ψ hω W e ρ, show (fun x i => edgeColumnFamily ψ W e i x) = V from rfl, hV]
  have hReassoc : A * C * ρ * (A * C)ᴴ = A * S * Aᴴ := by
    simp only [S, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hReassoc,row_frame_readout u v hv S]
  apply isPSDProductSum_ppt
  choose a b hab using hFact
  refine ⟨Qubit,inferInstance,
    fun j => S j j • Matrix.vecMulVec (a j) (star (a j)),
    fun j => Matrix.vecMulVec (b j) (star (b j)),
    fun j => (Matrix.posSemidef_vecMulVec_self_star _).smul (hS.diag_nonneg (i := j)),
    fun j => Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  ext ⟨p,q⟩ ⟨r,s⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, Matrix.kroneckerMap_apply, Pi.star_apply, hab, star_mul']
  exact Finset.sum_congr rfl fun j _ => by ring

end PureEdgeReadout


private theorem pt_add (A D : CMatrix Path Path) :
    Classification.partialTranspose (A + D) =
      Classification.partialTranspose A + Classification.partialTranspose D := by
  ext ⟨a,b⟩ ⟨c,d⟩
  rfl

/-- The component pinching preserves the actual word output. On a pure product
one-edge context, all three retained input blocks have positive partial transpose. -/
theorem ctx_native_pure_one_edge_ppt
    (ctx : QuantumContext Qubit) (α β : Qubit → ℂ)
    (hω : ctx.ω.matrix = Matrix.vecMulVec (fun p : Path => α p.1 * β p.2)
      (star (fun p : Path => α p.1 * β p.2)))
    (H : CMatrix Mediator Mediator) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (e : Fin 4 ≃ Mediator) (hEdge : H (e 0) (e 1) ≠ 0)
    (hIso : ∀ i j : Fin 4, i ≠ j → (2 ≤ i.val ∨ 2 ≤ j.val) → H (e i) (e j) = 0)
    (word : List (LocalLetter Qubit)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρ : CMatrix Mediator Mediator) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef := by
  let Φ := nativeMatterMap ctx (localCircuit word)
  let A := ρ.submatrix (edgeLabel e) (edgeLabel e)
  let x := ρ (e 2) (e 2)
  let y := ρ (e 3) (e 3)
  let R := embedEdge e A + x • matUnit (e 2) (e 2) + y • matUnit (e 3) (e 3)
  have hR (i j : Fin 4) : R (e i) (e j) =
      if i.val < 2 ∧ j.val < 2 ∨ i = j then ρ (e i) (e j) else 0 := by
    fin_cases i <;> fin_cases j <;>
      simp [R, x, y, A, embedEdge, Fin.sum_univ_two, matUnit, e.injective.eq_iff,
        Matrix.submatrix_apply, edgeLabel, Fin.castLE]
  have hk : InQuantumShadowKernel ctx.ω.matrix ctx.T (ρ - R) := by
    apply (hKern _).mpr
    have hdiag (a : Mediator) : (ρ - R) a a = 0 := by
      obtain ⟨i,rfl⟩ := e.surjective a
      simp [hR]
    refine ⟨hdiag,?_⟩
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    obtain ⟨i,rfl⟩ := e.surjective p
    obtain ⟨j,rfl⟩ := e.surjective q
    by_cases hij : i = j
    · subst j; rw [hdiag, mul_zero]
    · by_cases hRest : 2 ≤ i.val ∨ 2 ≤ j.val
      · rw [hIso i j hij hRest, zero_mul]
      · have hSmall : j.val < 2 ∧ i.val < 2 := by omega
        simp [hR, hSmall]
  have hEq : Φ ρ = Φ R := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact (ctx.hAnn _ (word_in_group ctx word hMem) _ hk).1
  change (Classification.partialTranspose (Φ ρ)).PosSemidef
  rw [hEq]
  have hA := ctx_native_pure_edge_input_ppt ctx α β hω H hH hKern e hEdge hIso word hMem
    A (hρ.submatrix _)
  have h₂ := ctx_native_isolated_pure_input_ppt ctx α β hω H hKern e hEdge hIso word hMem
  let swap : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  let e' := swap.trans e
  have hs0 : swap 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have hs1 : swap 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have hs2 : swap 2 = 3 := Equiv.swap_apply_left _ _
  have hs3 : swap 3 = 2 := Equiv.swap_apply_right _ _
  have hsPres (i : Fin 4) : 2 ≤ i.val → 2 ≤ (swap i).val := by
    fin_cases i <;> simp [hs0, hs1, hs2, hs3]
  have hIso' (i j : Fin 4) (hij : i ≠ j) (h : 2 ≤ i.val ∨ 2 ≤ j.val) :
      H (e' i) (e' j) = 0 :=
    hIso (swap i) (swap j) (swap.injective.ne hij) (h.imp (hsPres i) (hsPres j))
  have hEdge' : H (e' 0) (e' 1) ≠ 0 := by simpa only [e', Equiv.trans_apply, hs0, hs1] using hEdge
  have h₃ := ctx_native_isolated_pure_input_ppt ctx α β hω H hKern e' hEdge' hIso' word hMem
  simp only [e', Equiv.trans_apply, hs2] at h₃
  simp only [R, map_add, map_smul, pt_add]
  exact (hA.add (h₂.smul (show 0 ≤ x from hρ.diag_nonneg))).add
    (h₃.smul (show 0 ≤ y from hρ.diag_nonneg))


section NativeDiagonal

open scoped InnerProductSpace

private theorem sum_row_rank_le_of_orthogonal
    {I : Type} [Fintype I] [DecidableEq I]
    (R : I → Submodule ℂ (EuclideanSpace ℂ Mediator))
    (hO : ∀ i j, i ≠ j → R i ⟂ R j)
    (s : Finset I) :
    Module.finrank ℂ (⨆ i ∈ s, R i : Submodule ℂ (EuclideanSpace ℂ Mediator)) =
      ∑ i ∈ s, Module.finrank ℂ (R i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hSup : (⨆ i ∈ insert a s, R i : Submodule ℂ (EuclideanSpace ℂ Mediator)) =
        R a ⊔ (⨆ i ∈ s, R i) := by simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
    have hdis : Disjoint (⨆ i ∈ s, R i) (R a) := by
      apply Submodule.IsOrtho.disjoint
      exact iSup₂_le fun i hi => hO i a (fun h => ha (h ▸ hi))
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq (R a) (⨆ i ∈ s, R i)
    rw [hdis.symm.eq_bot, finrank_bot, add_zero,ih] at hdim
    exact hSup ▸ hdim

private theorem diagonalB1_column_factors
    (ctx : QuantumContext Qubit) (hB1 : IsDiagonalB1 ctx)
    (ψ : Path → ℂ) (hψ : ψ ≠ 0)
    (hω : ctx.ω.matrix = Matrix.vecMulVec ψ (star ψ))
    (W : CMatrix (Whole Mediator) (Whole Mediator)) (hW : W ∈ ctx.G)
    (i : Mediator) : ∃ u : Path → ℂ, ∃ v : Mediator → ℂ,
      ∀ p k, basisColumn ψ W i (p,k) = u p * v k := by
  let φ (j : Mediator) := basisColumn ψ W j
  let R (j : Mediator) := Submodule.span ℂ (Set.range (row (φ j)))
  have hMem (j : Mediator) (p : Path) : row (φ j) p ∈ R j := Submodule.subset_span ⟨p,rfl⟩
  have hO (i j : Mediator) (hij : i ≠ j) : R i ⟂ R j := by
    apply Submodule.isOrtho_span.mpr
    rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩
    have h := congrFun (congrFun (ctx.hAnn W hW _ (hB1 j i hij.symm)).1 q) p
    simpa only [φ, row, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, WithLp.ofLp_toLp,
      Pi.star_apply, pure_matUnit_conjugation _ ψ hω, partialTraceRight, Matrix.vecMulVec_apply,
      Matrix.zero_apply] using h
  have h₁ (j : Mediator) : 1 ≤ Module.finrank ℂ (R j) :=
    rank_pos_of_nonzero_rows _ _ (basisColumn_ne_zero ψ hψ W (ctx.hG_unit _ hW).1 j) (hMem j)
  have h₂ : (∑ j : Mediator, Module.finrank ℂ (R j)) ≤ Fintype.card Mediator := by
    rw [← sum_row_rank_le_of_orthogonal R hO Finset.univ]
    exact (Submodule.finrank_le _).trans_eq
      ((WithLp.linearEquiv 2 ℂ (Mediator → ℂ)).finrank_eq.trans (Module.finrank_pi ℂ))
  have hEq : Module.finrank ℂ (R i) = 1 := by
    have hsum := Finset.sum_le_sum (s := Finset.univ.erase i) (fun j _ => h₁ j)
    have hn : (Finset.univ.erase i : Finset Mediator).card + 1 = Fintype.card Mediator := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      have hc : Fintype.card Mediator = 4 := by decide
      omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h₂
    simp only [Finset.sum_const,smul_eq_mul,mul_one] at hsum
    have hi := h₁ i
    omega
  obtain ⟨v,_,hFac⟩ := factor_of_span_rank_one (R i) hEq
  obtain ⟨u,h⟩ := hFac (φ i) (hMem i)
  exact ⟨u,v,h⟩

private theorem diagonalB1_kernel_contains_offdiag (ctx : QuantumContext Qubit)
    (hB1 : IsDiagonalB1 ctx) (X : CMatrix Mediator Mediator) (hD : ∀ i, X i i = 0) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
  refine ⟨?_,?_⟩
  · intro k
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases he : i = j
    · subst j; rw [hD,mul_zero]
    · rw [(isDiagonalB1_iff_effects_diag ctx).mp hB1 k i j he,zero_mul]
  · intro c
    simp only [orderProj,Matrix.diagonal_mul,Matrix.trace,Matrix.diag_apply,hD,mul_zero,
      Finset.sum_const_zero]

private theorem diagonal_matUnit_sum (v : Mediator → ℂ) :
    Matrix.diagonal v = ∑ i : Mediator, v i • matUnit i i := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matUnit]
  rw [Finset.sum_eq_single i]
  · by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  · intro k _ h; simp [Ne.symm h]
  · simp

/-- Pure product four-label closure when the terminal shadow is diagonal.
The proof uses the same native local prefixes and allows all legal mixing. -/
theorem ctx_native_pure_diagonal_ppt
    (ctx : QuantumContext Qubit) (hB1 : IsDiagonalB1 ctx)
    (α β : Qubit → ℂ)
    (hω : ctx.ω.matrix = Matrix.vecMulVec (fun p : Path => α p.1 * β p.2)
      (star (fun p : Path => α p.1 * β p.2)))
    (word : List (LocalLetter Qubit)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρ : CMatrix Mediator Mediator) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef := by
  let W := localCircuit word
  let Φ := nativeMatterMap ctx W
  let d := Matrix.diagonal (fun i => ρ i i)
  have hk := diagonalB1_kernel_contains_offdiag ctx hB1 (ρ-d) (by intro i; simp [d])
  have he : Φ ρ = Φ d := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact (ctx.hAnn _ (word_in_group ctx _ hMem) _ hk).1
  change (Classification.partialTranspose (Φ ρ)).PosSemidef
  rw [he, show d = Matrix.diagonal (fun i => ρ i i) from rfl, diagonal_matUnit_sum, map_sum,
    Classification.partialTranspose_sum]
  apply Matrix.posSemidef_sum
  intro i _
  rw [map_smul]
  obtain ⟨u,v,w,h⟩ := ctx_factored_column_product_output ctx α β hω i
    (fun ψ hψ hp V hV => diagonalB1_column_factors ctx hB1 ψ hψ hp V hV i) word hMem
  exact (product_column_ppt ctx _ hω W i u v w h).smul
    (hρ.diag_nonneg (i := i))

end NativeDiagonal

/- The following comparison adapter uses the basis and coherent probe proof in
   HeadlineShadowGQuantumB2NativeComponents, following P6918 §§2–3
   (DERIVATION.md SHA-256 682efb0bb4310cd7599e7c00d3976536602d6a802f460d82ce55122b7cd59b8c). -/
section ReachedComparison

open FrozenCarrier
open scoped Classical MatrixOrder

private def outputOrderSign {M : Type*} [DecidableEq M] (order : M → Qubit) :
    CMatrix (Whole M) (Whole M) :=
  Matrix.diagonal fun i => if order i.2 = 0 then 1 else -1

private theorem outputOrderSign_hermitian {M : Type*} [DecidableEq M] (order : M → Qubit) :
    (outputOrderSign order).IsHermitian := by
  rw [Matrix.IsHermitian, outputOrderSign, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  by_cases hi : order i.2 = 0 <;> simp [hi]

private theorem outputOrderSign_sq {M : Type*} [Fintype M] [DecidableEq M] (order : M → Qubit) :
    outputOrderSign order * outputOrderSign order = 1 := by
  rw [outputOrderSign, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  split <;> norm_num

private theorem outputOrderPinch_eq {M : Type*} [Fintype M] [DecidableEq M] (order : M → Qubit)
    (X : CMatrix (Whole M) (Whole M)) (i j : Whole M) :
    (if order i.2 = order j.2 then X i j else 0) =
      ((1 / 2 : ℂ) • (X + outputOrderSign order * X * outputOrderSign order)) i j := by
  simp only [outputOrderSign, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  generalize order i.2 = c
  generalize order j.2 = d
  fin_cases c <;> fin_cases d <;> norm_num <;> ring

private def comparisonReflection (ctx : QuantumContext B) :
    CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) :=
  ctx.Tᴴ * outputOrderSign Prod.fst * ctx.T

private theorem comparisonReflection_hermitian (ctx : QuantumContext B) :
    (comparisonReflection ctx).IsHermitian := by
  simp only [Matrix.IsHermitian, comparisonReflection, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, (outputOrderSign_hermitian (M := Qubit × B) Prod.fst).eq,
    Matrix.mul_assoc]

private theorem comparisonReflection_sq (ctx : QuantumContext B) :
    comparisonReflection ctx * comparisonReflection ctx = 1 := by
  obtain ⟨hL, hR⟩ := ctx.hG_unit _ ctx.hT_mem
  calc
    _ = ctx.Tᴴ * (outputOrderSign Prod.fst * (ctx.T * ctx.Tᴴ) * outputOrderSign Prod.fst) * ctx.T := by
      simp only [comparisonReflection, Matrix.mul_assoc]
    _ = 1 := by rw [hR, Matrix.mul_one, outputOrderSign_sq, Matrix.mul_one, hL]

private theorem native_reindex_eq (m : ConcreteSemantics.Model) {rest : ℕ}
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hDirect : m.core.direct = none)
    (p : FrozenCarrier.Preparation m.core) :
    (nativeOutput m.core p).matrix.submatrix (Equiv.prodCongr (Equiv.refl Path) e.symm)
        (Equiv.prodCongr (Equiv.refl Path) e.symm) =
      reindexedCircuit m e m.core.word * (p.matter.matrix ⊗ₖ (p.mediator.reindex e).matrix) *
        (reindexedCircuit m e m.core.word)ᴴ := by
  unfold nativeOutput directInput
  rw [hDirect]
  let E := Equiv.prodCongr (Equiv.refl Path) e.symm
  let W := ProcessEmbedding.circuit m.core.alphabet m.core.word
  change (W * (p.matter.matrix ⊗ₖ p.mediator.matrix) * Wᴴ).submatrix E E =
    W.submatrix E E * (p.matter.matrix ⊗ₖ (p.mediator.reindex e).matrix) * (W.submatrix E E)ᴴ
  have hKr : p.matter.matrix ⊗ₖ (p.mediator.reindex e).matrix =
      (p.matter.matrix ⊗ₖ p.mediator.matrix).submatrix E E := rfl
  rw [hKr, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

private theorem reached_comparison_on_positive_orders (kappa : Comparator)
    (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (ρ : Density (Qubit × Fin rest)) (hOrd : ∀ c, 0 < (partialTraceRight ρ.matrix c c).re) :
    ∃ σ : Density (Qubit × Fin rest),
      comparisonReflection ctx * (ctx.ω.matrix ⊗ₖ ρ.matrix) * comparisonReflection ctx =
        ctx.ω.matrix ⊗ₖ ((2 : ℂ) • σ.matrix - ρ.matrix) ∧
      (∀ i, σ.matrix i i = ρ.matrix i i) ∧
      partialTraceRight σ.matrix = diagonalControl (partialTraceRight ρ.matrix) := by
  have hData := headline_shadowG_data kappa m hB hG
  obtain ⟨d, hd⟩ := hData.base_lawful
  obtain ⟨fixed, hFixed⟩ := hData.target_fixed
  have hMatterSel : selected m.domain.matter m.point.matter := hB.1.2.1.1
  have hTargetSel : selected m.domain.target ⟨m.point.target, m.point.target_normalized⟩ :=
    hB.1.2.1.2.1
  let p : FrozenCarrier.Preparation m.core := {m.point with mediator := ρ.reindex e.symm}
  have hρ : (p.mediator.reindex e).matrix = ρ.matrix := by
    ext i j
    simp [p, Density.reindex]
  have hpOrd : (orderControl m.core p).matrix = partialTraceRight ρ.matrix := by
    unfold orderControl
    rw [hOrder]
    change partialTraceRight (p.mediator.reindex e).matrix = _
    rw [hρ]
  have hp : allowed m p := by
    refine ⟨hMatterSel, hTargetSel, ?_, ?_, ?_⟩
    · simp [selected, hData.mediator_free]
    · simp [hBg]
    · intro _ c
      exact congrArg (fun X : CMatrix Qubit Qubit => (X c c).re) hpOrd ▸ hOrd c
  let j := ConcreteSemantics.actualState m ⟨p, hp⟩
  let j' := Packages.runWord d.action d.routeWordA j
  have hL : d.L = represented m := hd.1.2.2.2.2.1
  have hRoute : d.laws.routeUA = dephaseObject m := hd.1.2.2.2.2.2.2.2.1
  have hReach := hd.2.2.2.2.1.1 j
  change d.laws.routeUA (d.L j) = d.L j' at hReach
  rw [hL, hRoute] at hReach
  obtain ⟨q, hq⟩ := j'.property
  change jointReadout m.core q.val = j'.val at hq
  change dephaseObject m (jointReadout m.core p) = j'.val at hReach
  rw [← hq] at hReach
  have hqm : q.val.matter = m.point.matter := by
    have h := q.property.1
    rw [hData.matter_fixed] at h
    exact h
  have hqt : q.val.target = p.target := by
    have h₁ := q.property.2.1
    have h₂ := hTargetSel
    rw [hFixed] at h₁ h₂
    exact congrArg Subtype.val (h₁.trans h₂.symm)
  let σ := q.val.mediator.reindex e
  have hσOrd : (orderControl m.core q.val).matrix = partialTraceRight σ.matrix := by
    unfold orderControl
    rw [hOrder]
    rfl
  have hOrdEq : partialTraceRight σ.matrix = diagonalControl (partialTraceRight ρ.matrix) := by
    have h := congrArg Prod.snd hReach
    change dephase (switch p.target (orderControl m.core p).matrix) =
      switch q.val.target (orderControl m.core q.val).matrix at h
    rw [hqt, dephase_switch, hpOrd, hσOrd] at h
    exact (switch_injective p.target p.target_normalized h).symm
  let E := Equiv.prodCongr (Equiv.refl Path) e.symm
  let R := ctx.T * (ctx.ω.matrix ⊗ₖ ρ.matrix) * ctx.Tᴴ
  let S := ctx.T * (ctx.ω.matrix ⊗ₖ σ.matrix) * ctx.Tᴴ
  have hR : (nativeOutput m.core p).matrix.submatrix E E = R := by
    rw [native_reindex_eq m e hData.direct_none, hρ, ← hT, show p.matter = m.point.matter from rfl, ← hω]
  have hS : (nativeOutput m.core q.val).matrix.submatrix E E = S := by
    rw [native_reindex_eq m e hData.direct_none, ← hT, hqm, ← hω]
  have hNative : ∀ i j : Whole (Qubit × Fin rest), S i j =
      if i.2.1 = j.2.1 then R i j else 0 := by
    intro i j
    have he := congrFun (congrFun (congrArg Prod.fst hReach) (E i)) (E j)
    change nativeOrderPinch m (nativeOutput m.core p).matrix (E i) (E j) =
      (nativeOutput m.core q.val).matrix (E i) (E j) at he
    rw [nativeOrderPinch_entry] at he
    have hLabel (a : Whole (Qubit × Fin rest)) : mediatorOrderLabel m (E a).2 = a.2.1 := by
      simp [mediatorOrderLabel, hOrder, E]
    rw [hLabel, hLabel] at he
    change (if i.2.1 = j.2.1 then ((nativeOutput m.core p).matrix.submatrix E E) i j else 0) =
      ((nativeOutput m.core q.val).matrix.submatrix E E) i j at he
    rw [hR, hS] at he
    exact he.symm
  have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (σ.matrix - ρ.matrix) := by
    constructor
    · intro k
      rw [Matrix.mul_sub, Matrix.trace_sub, compressedEffect_trace_eq_diag_sum,
        compressedEffect_trace_eq_diag_sum]
      change (∑ a : Path, S (a,k) (a,k)) - ∑ a : Path, R (a,k) (a,k) = 0
      apply sub_eq_zero.mpr
      exact Finset.sum_congr rfl fun a _ => by rw [hNative, if_pos rfl]
    · intro c
      rw [Matrix.mul_sub, Matrix.trace_sub, trace_orderProj_mul, trace_orderProj_mul]
      exact sub_eq_zero.mpr (by
        have h := congrFun (congrFun hOrdEq c) c
        simpa only [partialTraceRight, diagonalControl, Matrix.diagonal_apply_eq] using h)
  have hDiag : ∀ i, σ.matrix i i = ρ.matrix i i := fun i =>
    sub_eq_zero.mp (diag_eq_zero_of_inQuantumShadowKernel ctx _ hKer i)
  have hPinch : S = (1 / 2 : ℂ) • (R + outputOrderSign Prod.fst * R * outputOrderSign Prod.fst) := by
    ext i j
    rw [hNative, outputOrderPinch_eq]
  let J := comparisonReflection ctx
  obtain ⟨hU, _⟩ := ctx.hG_unit _ ctx.hT_mem
  have hUndo (X : CMatrix (Whole (Qubit × Fin rest)) (Whole (Qubit × Fin rest))) :
      ctx.Tᴴ * (ctx.T * X * ctx.Tᴴ) * ctx.T = X := by
    calc
      _ = (ctx.Tᴴ * ctx.T) * X * (ctx.Tᴴ * ctx.T) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.one_mul, Matrix.mul_one]
  have hRefl : ctx.Tᴴ * (outputOrderSign Prod.fst * R * outputOrderSign Prod.fst) * ctx.T =
      J * (ctx.ω.matrix ⊗ₖ ρ.matrix) * J := by
    simp only [R, J, comparisonReflection, Matrix.mul_assoc]
  have hh := congrArg (fun X : CMatrix _ _ => ctx.Tᴴ * X * ctx.T) hPinch
  change ctx.Tᴴ * S * ctx.T =
    ctx.Tᴴ * ((1 / 2 : ℂ) • (R + outputOrderSign Prod.fst * R * outputOrderSign Prod.fst)) * ctx.T at hh
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hRefl] at hh
  dsimp only [R, S] at hh
  rw [hUndo, hUndo] at hh
  refine ⟨σ, ?_, hDiag, hOrdEq⟩
  have hh' := congrArg (fun X : CMatrix _ _ => (2 : ℂ) • X) hh
  simp only [smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul] at hh'
  have he : J * (ctx.ω.matrix ⊗ₖ ρ.matrix) * J =
      (2 : ℂ) • (ctx.ω.matrix ⊗ₖ σ.matrix) - ctx.ω.matrix ⊗ₖ ρ.matrix := by
    rw [hh', add_sub_cancel_left]
  rw [he, ← Matrix.kronecker_smul]
  ext i j
  simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply]
  ring


private def uniformCoherent (M : Type*) [Fintype M] [Nonempty M] : Density M where
  matrix := ((Fintype.card M : ℝ)⁻¹) • Matrix.vecMulVec 1 (star 1)
  positive := (Matrix.posSemidef_vecMulVec_self_star (1 : M → ℂ)).smul (by positivity)
  trace_one := by
    rw [Matrix.trace_smul, Matrix.trace_vecMulVec]
    simp only [star_one, dotProduct, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
    exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

private theorem uniformCoherent_apply {M : Type*} [Fintype M] [Nonempty M] (i j : M) :
    (uniformCoherent M).matrix i j = (((Fintype.card M : ℝ)⁻¹ : ℝ) : ℂ) := by
  simp [uniformCoherent, Matrix.smul_apply, Complex.real_smul]

private def basisDensity {M : Type*} [Fintype M] [DecidableEq M] (i : M) : Density M where
  matrix := Matrix.diagonal (Pi.single i 1)
  positive := Matrix.posSemidef_diagonal_iff.mpr (fun j => by
    rw [Pi.single_apply]
    split <;> simp)
  trace_one := by simp [Matrix.trace_diagonal]

private theorem basisDensity_diag {M : Type*} [Fintype M] [DecidableEq M] (i j : M) :
    (basisDensity i).matrix j j = if j = i then 1 else 0 := by
  simp [basisDensity, Pi.single_apply]

private theorem basisDensity_nonneg_order {B : Type} [Fintype B] [DecidableEq B]
    (i : Qubit × B) (c : Qubit) :
    0 ≤ (partialTraceRight (basisDensity i).matrix c c).re := by
  exact (Complex.nonneg_iff.mp
    ((partialTraceRight_positive _ (basisDensity i).positive).diag_nonneg (i := c))).1

private theorem comparison_fixes_basis (ctx : QuantumContext B)
    (reach : ∀ ρ : Density (Qubit × B), (∀ c, 0 < (partialTraceRight ρ.matrix c c).re) →
      ∃ σ : Density (Qubit × B),
        comparisonReflection ctx * (ctx.ω.matrix ⊗ₖ ρ.matrix) * comparisonReflection ctx =
          ctx.ω.matrix ⊗ₖ ((2 : ℂ) • σ.matrix - ρ.matrix) ∧
        (∀ i, σ.matrix i i = ρ.matrix i i)) :
    ∀ i : Qubit × B, comparisonReflection ctx * (ctx.ω.matrix ⊗ₖ (basisDensity i).matrix) *
      comparisonReflection ctx = ctx.ω.matrix ⊗ₖ (basisDensity i).matrix := by
  let u := uniformCoherent (Qubit × B)
  have hu c : 0 < (partialTraceRight u.matrix c c).re := by
    simp only [partialTraceRight, u, uniformCoherent_apply, Complex.re_sum, Complex.ofReal_re]
    exact Finset.sum_pos (fun _ _ => inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
      Finset.univ_nonempty
  obtain ⟨σu, hEqU, hDiagU⟩ := reach u hu
  intro i
  let ρi := basisDensity i
  let d := Density.mix (1 / 2) (by norm_num) (by norm_num) ρi u
  have hdOrder c : 0 < (partialTraceRight d.matrix c c).re := by
    have h0 := basisDensity_nonneg_order i c
    have he : (partialTraceRight d.matrix c c).re =
        (1 / 2 : ℝ) * (partialTraceRight ρi.matrix c c).re +
        (1 - 1 / 2 : ℝ) * (partialTraceRight u.matrix c c).re := by
      simp [d, Density.mix, partialTraceRight, Matrix.add_apply, Matrix.smul_apply,
        Complex.real_smul, Complex.mul_re, Finset.sum_add_distrib, Finset.mul_sum]
    rw [he]
    change 0 ≤ (partialTraceRight ρi.matrix c c).re at h0
    linarith [hu c]
  obtain ⟨σd, hEqD, hDiagD⟩ := reach d hdOrder
  let J := comparisonReflection ctx
  let Y := (2 : ℝ) • ((2 : ℂ) • σd.matrix - d.matrix) -
    ((2 : ℂ) • σu.matrix - u.matrix)
  have hd : d.matrix = (1 / 2 : ℝ) • (ρi.matrix + u.matrix) := by
    change (1 / 2 : ℝ) • ρi.matrix + (1 - 1 / 2 : ℝ) • u.matrix = _
    rw [smul_add, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  have hR : J * (ctx.ω.matrix ⊗ₖ ρi.matrix) * J = ctx.ω.matrix ⊗ₖ Y := by
    have he : ρi.matrix = (2 : ℝ) • d.matrix - u.matrix := by
      rw [hd, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, add_sub_cancel_right]
    have hSub (A D : CMatrix (Qubit × B) (Qubit × B)) :
        ctx.ω.matrix ⊗ₖ (A - D) = ctx.ω.matrix ⊗ₖ A - ctx.ω.matrix ⊗ₖ D := by
      ext x y
      simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, mul_sub]
    change comparisonReflection ctx * (ctx.ω.matrix ⊗ₖ ρi.matrix) * comparisonReflection ctx = _
    dsimp only [Y]
    rw [he, hSub, Matrix.kronecker_smul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, hEqD, hEqU, hSub, Matrix.kronecker_smul]
    simp only [hSub, Matrix.kronecker_smul]
  have hYdiag j : Y j j = ρi.matrix j j := by
    simp only [Y, Matrix.sub_apply, Matrix.smul_apply, hDiagD, hDiagU, Complex.real_smul,
      smul_eq_mul, hd, Matrix.add_apply]
    norm_num [Complex.ofReal_div]
    ring
  have hYpos : Y.PosSemidef := by
    have h := (ctx.ω.positive.kronecker ρi.positive).mul_mul_conjTranspose_same J
    rw [show Jᴴ = J from (comparisonReflection_hermitian ctx).eq, hR] at h
    have hSub : partialTraceRight ((ctx.ω.matrix ⊗ₖ Y).submatrix
        (Equiv.prodComm _ _).symm (Equiv.prodComm _ _).symm) = Y := by
      ext x y
      simp only [partialTraceRight, Matrix.submatrix_apply, Equiv.prodComm_symm,
        Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.kroneckerMap_apply, ← Finset.sum_mul]
      change ctx.ω.matrix.trace * Y x y = Y x y
      rw [ctx.ω.trace_one, one_mul]
    rw [← hSub]
    exact partialTraceRight_positive _ (h.submatrix (Equiv.prodComm _ _).symm)
  have hY : Y = ρi.matrix := by
    ext a b
    by_cases ha : a = i
    · subst a
      by_cases hb : b = i
      · subst b; exact hYdiag i
      · have hb0 : Y b b = 0 := by rw [hYdiag, basisDensity_diag, if_neg hb]
        rw [(posSemidef_row_zero_of_diag_zero Y hYpos b hb0 i).2]
        simp [ρi, basisDensity, Matrix.diagonal_apply_ne _ (Ne.symm hb)]
    · have ha0 : Y a a = 0 := by rw [hYdiag, basisDensity_diag, if_neg ha]
      rw [(posSemidef_row_zero_of_diag_zero Y hYpos a ha0 b).1]
      by_cases hab : a = b
      · subst b; simp [ρi, basisDensity_diag, ha]
      · simp [ρi, basisDensity, Matrix.diagonal_apply_ne _ hab]
  simpa only [hY] using hR

private def matterBlock {M : Type*} (A : CMatrix (Whole M) (Whole M)) (i j : M) :
    CMatrix Path Path :=
  A.submatrix (fun p => (p,i)) (fun p => (p,j))

private theorem matterBlock_mul {M : Type*} [Fintype M]
    (A D : CMatrix (Whole M) (Whole M)) (i j : M) :
    matterBlock (A * D) i j = ∑ k : M, matterBlock A i k * matterBlock D k j := by
  ext a b
  rw [Matrix.sum_apply]
  change (∑ x : Whole M, A (a,i) x * D x (b,j)) =
    ∑ k : M, ∑ p : Path, A (a,i) (p,k) * D (p,k) (b,j)
  rw [Fintype.sum_prod_type]
  exact Finset.sum_comm

private theorem matterBlock_kronecker {M : Type*} (ω : CMatrix Path Path)
    (X : CMatrix M M) (i j : M) :
    matterBlock (ω ⊗ₖ X) i j = X i j • ω := by
  ext a b
  simp [matterBlock, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]

private theorem comparison_sign_factor (ctx : QuantumContext B)
    (reach : ∀ ρ : Density (Qubit × B), (∀ c, 0 < (partialTraceRight ρ.matrix c c).re) →
      ∃ σ : Density (Qubit × B),
        comparisonReflection ctx * (ctx.ω.matrix ⊗ₖ ρ.matrix) * comparisonReflection ctx =
          ctx.ω.matrix ⊗ₖ ((2 : ℂ) • σ.matrix - ρ.matrix) ∧
        (∀ i, σ.matrix i i = ρ.matrix i i) ∧
        partialTraceRight σ.matrix = diagonalControl (partialTraceRight ρ.matrix)) :
    ∃ f : Qubit × B → ℂ, (∀ i, f i = 1 ∨ f i = -1) ∧ (∀ b, f (0,b) = -f (1,b)) ∧
      (∀ X : CMatrix (Qubit × B) (Qubit × B),
        comparisonReflection ctx * (ctx.ω.matrix ⊗ₖ X) * comparisonReflection ctx =
          ctx.ω.matrix ⊗ₖ (Matrix.diagonal f * X * Matrix.diagonal f)) ∧
      (∃ K : CMatrix Path Path,
        comparisonReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) =
          (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f ∧
        (∀ v : Path → ℂ, ctx.ω.matrix = Matrix.vecMulVec v (star v) →
          K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix) ∧
        K.IsHermitian ∧ Commute K ctx.ω.matrix ∧ K * K * ctx.ω.matrix = ctx.ω.matrix) := by
  let M := Qubit × B
  let J := comparisonReflection ctx
  let ω := ctx.ω.matrix
  let Ji (i : M) := matterBlock J i i
  let E (i : M) := (basisDensity i).matrix
  have hJ := comparisonReflection_sq ctx
  have hFixed : ∀ i : M, J * (ω ⊗ₖ E i) * J = ω ⊗ₖ E i :=
    comparison_fixes_basis ctx (fun ρ hρ => by
      obtain ⟨σ, he, hd, _⟩ := reach ρ hρ
      exact ⟨σ, he, hd⟩)
  have hComm i : J * (ω ⊗ₖ E i) = (ω ⊗ₖ E i) * J := by
    calc
      _ = (J * (ω ⊗ₖ E i) * J) * J := by
        rw [Matrix.mul_assoc (J * _), hJ, Matrix.mul_one]
      _ = _ := by rw [hFixed]
  have hE i k l : E i k l = if k = i ∧ l = i then 1 else 0 := by
    change Matrix.diagonal (Pi.single i (1 : ℂ)) k l = _
    rw [Matrix.diagonal_single, Matrix.single_apply]
    simp only [eq_comm]
  have hLeft (X : CMatrix M M) (i j : M) :
      matterBlock (J * (ω ⊗ₖ X)) i j = ∑ k : M, X k j • (matterBlock J i k * ω) := by
    rw [matterBlock_mul]
    simp_rw [matterBlock_kronecker, Matrix.mul_smul]
    rfl
  have hL i k : matterBlock (J * (ω ⊗ₖ E i)) k i = matterBlock J k i * ω := by
    rw [hLeft, Finset.sum_eq_single i]
    · simp [hE]
    · intro l _ hl; simp [hE, hl]
    · simp
  have hR i k : matterBlock ((ω ⊗ₖ E i) * J) i k = ω * matterBlock J i k := by
    rw [matterBlock_mul, Finset.sum_eq_single i]
    · simp [matterBlock_kronecker, hE]
    · intro l _ hl; simp [matterBlock_kronecker, hE, hl]
    · simp
  have hLzero i k (hk : k ≠ i) : matterBlock J k i * ω = 0 := by
    rw [← hL i k, hComm, matterBlock_mul]
    apply Finset.sum_eq_zero
    intro l _
    simp [matterBlock_kronecker, hE, hk]
  have hRzero i k (hk : k ≠ i) : ω * matterBlock J i k = 0 := by
    rw [← hR i k, ← hComm, hLeft]
    apply Finset.sum_eq_zero
    intro l _
    simp [hE, hk]
  have hDiagComm i : Ji i * ω = ω * Ji i := by
    change matterBlock J i i * ω = ω * matterBlock J i i
    rw [← hL i i, hComm, hR i i]
  have hLeft' (X : CMatrix M M) (i j : M) :
      matterBlock (J * (ω ⊗ₖ X)) i j = X i j • (Ji i * ω) := by
    rw [hLeft, Finset.sum_eq_single i]
    · intro k _ hk; simp [hLzero k i (Ne.symm hk)]
    · simp
  have hBoth (X : CMatrix M M) (i j : M) :
      matterBlock (J * (ω ⊗ₖ X) * J) i j = X i j • (Ji i * ω * Ji j) := by
    rw [matterBlock_mul, Finset.sum_eq_single j]
    · rw [hLeft', Matrix.smul_mul]
    · intro k _ hk
      rw [hLeft', Matrix.smul_mul, Matrix.mul_assoc, hRzero k j (Ne.symm hk), Matrix.mul_zero, smul_zero]
    · simp
  have hInvol i : Ji i * ω * Ji i = ω := by
    have h := congrArg (fun A => matterBlock A i i) (hFixed i)
    simpa only [hBoth, matterBlock_kronecker, hE, eq_self, and_self, if_true, one_smul] using h
  let u := uniformCoherent M
  have hu c : 0 < (partialTraceRight u.matrix c c).re := by
    simp only [partialTraceRight, u, uniformCoherent_apply, Complex.re_sum, Complex.ofReal_re]
    exact Finset.sum_pos (fun _ _ => inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
      Finset.univ_nonempty
  obtain ⟨σ, hσ, _, hσord⟩ := reach u hu
  let t : ℂ := (((Fintype.card M : ℝ)⁻¹ : ℝ) : ℂ)
  have htReal : 0 < (Fintype.card M : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have ht : t ≠ 0 := Complex.ofReal_ne_zero.mpr htReal.ne'
  let coeff (i j : M) := ((2 : ℂ) • σ.matrix - u.matrix) i j / t
  have hCoeff (i j : M) : Ji i * ω * Ji j = coeff i j • ω := by
    have h := congrArg (fun A => matterBlock A i j) hσ
    change matterBlock (J * (ω ⊗ₖ u.matrix) * J) i j =
      matterBlock (ω ⊗ₖ ((2 : ℂ) • σ.matrix - u.matrix)) i j at h
    rw [hBoth, matterBlock_kronecker, show u.matrix i j = t from uniformCoherent_apply _ _] at h
    have he := congrArg (fun A : CMatrix Path Path => t⁻¹ • A) h
    change t⁻¹ • (t • (Ji i * ω * Ji j)) =
      t⁻¹ • (((2 : ℂ) • σ.matrix - u.matrix) i j • ω) at he
    rw [smul_smul, inv_mul_cancel₀ ht, one_smul, smul_smul, mul_comm t⁻¹] at he
    exact he
  let i₀ : M := Classical.arbitrary M
  let f (i : M) := coeff i i₀
  have hfMul (i : M) : Ji i * ω = f i • (Ji i₀ * ω) := by
    have h := congrArg (fun A : CMatrix Path Path => A * Ji i₀) (hCoeff i i₀)
    change (Ji i * ω * Ji i₀) * Ji i₀ = (f i • ω) * Ji i₀ at h
    rw [Matrix.smul_mul, ← hDiagComm i₀] at h
    calc
      Ji i * ω = (Ji i * ω * Ji i₀) * Ji i₀ := by
        rw [Matrix.mul_assoc (Ji i * ω), Matrix.mul_assoc (Ji i), ← Matrix.mul_assoc ω,
          ← hDiagComm i₀, hInvol]
      _ = _ := h
  have hfBoth (i j : M) : Ji i * ω * Ji j = (f i * f j) • ω := by
    rw [hfMul i, Matrix.smul_mul, Matrix.mul_assoc, ← hDiagComm j, hfMul j,
      Matrix.mul_smul, smul_smul]
    congr 1
    calc
      Ji i₀ * (Ji i₀ * ω) = Ji i₀ * ω * Ji i₀ := by
        rw [Matrix.mul_assoc, ← hDiagComm i₀]
      _ = ω := hInvol i₀
  have hfSign (i : M) : f i = 1 ∨ f i = -1 := by
    have h := congrArg Matrix.trace ((hInvol i).symm.trans (hfBoth i i))
    rw [Matrix.trace_smul, ctx.ω.trace_one, smul_eq_mul, mul_one] at h
    exact mul_self_eq_one_iff.mp h.symm
  have hFactor (X : CMatrix M M) :
      J * (ω ⊗ₖ X) * J = ω ⊗ₖ (Matrix.diagonal f * X * Matrix.diagonal f) := by
    ext ⟨a,i⟩ ⟨b,j⟩
    have h := congrFun (congrFun (hBoth X i j) a) b
    rw [hfBoth] at h
    simpa only [matterBlock, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul,
      mul_left_comm, mul_assoc, mul_comm] using h
  have hσ' : (2 : ℂ) • σ.matrix - u.matrix = Matrix.diagonal f * u.matrix * Matrix.diagonal f := by
    have h := hσ.symm.trans (hFactor u.matrix)
    have htr (X : CMatrix M M) : partialTraceRight ((ω ⊗ₖ X).submatrix
        (Equiv.prodComm _ _).symm (Equiv.prodComm _ _).symm) = X := by
      ext x y
      simp only [partialTraceRight, Matrix.submatrix_apply, Equiv.prodComm_symm,
        Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.kroneckerMap_apply, ← Finset.sum_mul]
      change ctx.ω.matrix.trace * X x y = X x y
      rw [ctx.ω.trace_one, one_mul]
    exact (htr _).symm.trans ((congrArg (fun R : CMatrix (Whole M) (Whole M) =>
      partialTraceRight (R.submatrix (Equiv.prodComm _ _).symm (Equiv.prodComm _ _).symm)) h).trans (htr _))
  have hσsum : ∑ b : B, (σ.matrix (0,b) (1,b)).re = 0 := by
    have h := congrFun (congrFun hσord (0 : Qubit)) (1 : Qubit)
    change (∑ b : B, σ.matrix (0,b) (1,b)) = _ at h
    rw [diagonalControl, Matrix.diagonal_apply_ne _ (by decide : (0 : Qubit) ≠ 1)] at h
    simpa only [Complex.re_sum, Complex.zero_re] using congrArg Complex.re h
  have hσentry b : (2 : ℂ) * σ.matrix (0,b) (1,b) = (1 + f (0,b) * f (1,b)) * t := by
    have h := congrFun (congrFun hσ' (0,b)) (1,b)
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal,
      Matrix.diagonal_mul, show ∀ i j, u.matrix i j = t from fun i j => uniformCoherent_apply i j] at h
    linear_combination h
  have htPos : 0 < t.re := htReal
  have hσnonneg b : 0 ≤ (σ.matrix (0,b) (1,b)).re := by
    have h := congrArg Complex.re (hσentry b)
    rcases hfSign (0,b) with hf | hf <;> rcases hfSign (1,b) with hg | hg <;>
      rw [hf,hg] at h <;> norm_num [Complex.mul_re] at h <;> linarith
  have hOpp b : f (0,b) = -f (1,b) := by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hσnonneg b)).mp hσsum b (Finset.mem_univ b)
    have h := congrArg Complex.re (hσentry b)
    rcases hfSign (0,b) with hf | hf <;> rcases hfSign (1,b) with hg | hg <;>
      rw [hf,hg] at h ⊢ <;> norm_num [Complex.mul_re, hz] at h ⊢ <;> linarith
  have hMatterSign : (Ji i₀).IsHermitian ∧ Commute (Ji i₀) ω ∧ Ji i₀ * Ji i₀ * ω = ω := by
    refine ⟨(comparisonReflection_hermitian ctx).submatrix _, hDiagComm i₀, ?_⟩
    rw [Matrix.mul_assoc,hDiagComm i₀,← Matrix.mul_assoc,hInvol i₀]
  refine ⟨f, hfSign, hOpp, hFactor, Ji i₀, ?_, ?_, hMatterSign⟩
  · ext ⟨a,i⟩ ⟨b,j⟩
    have h := congrFun (congrFun (hLeft' (1 : CMatrix M M) i j) a) b
    rw [hfMul] at h
    simp only [matterBlock, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.smul_apply, smul_eq_mul] at h ⊢
    by_cases hij : i = j
    · subst j
      simpa [mul_comm] using h
    · simpa [hij] using h
  · intro v hv
    change ω = _ at hv
    let z := star v ⬝ᵥ (Ji i₀).mulVec v
    have hNorm : star v ⬝ᵥ v = 1 := by
      rw [dotProduct_comm, ← Matrix.trace_vecMulVec, ← hv]
      exact ctx.ω.trace_one
    have hId : ω * ω = ω := by
      rw [hv, Matrix.vecMulVec_mul_vecMulVec, hNorm, one_smul]
    have hSandwich : ω * (Ji i₀ * ω) = z • ω := by
      rw [hv, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul_vecMulVec]
      ext i j
      simp only [z, Matrix.vecMulVec_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hZ : Ji i₀ * ω = z • ω := by
      calc
        Ji i₀ * ω = Ji i₀ * (ω * ω) := by rw [hId]
        _ = ω * (Ji i₀ * ω) := by
          calc
            _ = (Ji i₀ * ω) * ω := (Matrix.mul_assoc _ _ _).symm
            _ = (ω * Ji i₀) * ω := congrArg (fun A => A * ω) (hDiagComm i₀)
            _ = _ := Matrix.mul_assoc _ _ _
        _ = _ := hSandwich
    have hSq : Ji i₀ * ω * Ji i₀ = (z * z) • ω := by
      rw [hZ, Matrix.smul_mul, ← hDiagComm i₀, hZ, smul_smul]
    have h := congrArg Matrix.trace ((hInvol i₀).symm.trans hSq)
    rw [Matrix.trace_smul, ctx.ω.trace_one, smul_eq_mul, mul_one] at h
    rcases mul_self_eq_one_iff.mp h.symm with hz | hz
    · left; rw [hZ, hz, one_smul]
    · right; rw [hZ, hz, neg_one_smul]


private theorem sign_card {B : Type} [Fintype B] [DecidableEq B]
    (f : Qubit × B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hOpp : ∀ b, f (0,b) = -f (1,b)) (s : ℂ) (hs : s = 1 ∨ s = -1) :
    Fintype.card {i : Qubit × B // f i = s} = Fintype.card B := by
  have hsNe : s ≠ -s := by rcases hs with rfl | rfl <;> norm_num
  have hUnique (b : B) (c d : Qubit) (hc : f (c,b) = s) (hd : f (d,b) = s) : c = d := by
    fin_cases c <;> fin_cases d
    · rfl
    · exact (hsNe (hc.symm.trans ((hOpp b).trans (congrArg Neg.neg hd)))).elim
    · exact (hsNe (hd.symm.trans ((hOpp b).trans (congrArg Neg.neg hc)))).elim
    · rfl
  have hExist (b : B) : ∃ c : Qubit, f (c,b) = s := by
    rcases hs with rfl | rfl
    · rcases hf (0,b) with h | h
      · exact ⟨0,h⟩
      · exact ⟨1, by simpa only [neg_neg] using congrArg Neg.neg ((hOpp b).symm.trans h)⟩
    · rcases hf (0,b) with h | h
      · exact ⟨1, by simpa only [neg_neg] using congrArg Neg.neg ((hOpp b).symm.trans h)⟩
      · exact ⟨0,h⟩
  apply Fintype.card_congr (Equiv.ofBijective (fun i : {i : Qubit × B // f i = s} => i.val.2) ?_)
  constructor
  · rintro ⟨⟨a,b⟩,ha⟩ ⟨⟨c,d⟩,hc⟩ (h : b = d)
    subst d
    exact Subtype.ext (Prod.ext (hUnique b a c ha hc) rfl)
  · intro b
    obtain ⟨c,hc⟩ := hExist b
    exact ⟨⟨(c,b),hc⟩,rfl⟩

private theorem diagonal_commute_entry {M : Type*} [Fintype M] [DecidableEq M]
    {f : M → ℂ} {A : CMatrix M M} (h : Commute (Matrix.diagonal f) A)
    {i j : M} (hij : A i j ≠ 0) : f i = f j := by
  apply mul_right_cancel₀ hij
  have he := congrFun (congrFun h.eq i) j
  simpa [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (A i j)] using he

private theorem compressedEffect_commutes_of_reflection (ctx : QuantumContext B)
    (f : Qubit × B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hFactor : ∀ X : CMatrix (Qubit × B) (Qubit × B),
      comparisonReflection ctx * (ctx.ω.matrix ⊗ₖ X) * comparisonReflection ctx =
        ctx.ω.matrix ⊗ₖ (Matrix.diagonal f * X * Matrix.diagonal f)) :
    ∀ k, Commute (Matrix.diagonal f) (compressedEffect ctx.ω.matrix ctx.T k) := by
  let F := Matrix.diagonal f
  let Z := outputOrderSign (M := Qubit × B) Prod.fst
  let J := comparisonReflection ctx
  obtain ⟨_,hU⟩ := ctx.hG_unit _ ctx.hT_mem
  have hLeft : ctx.T * J = Z * ctx.T := by
    change ctx.T * (ctx.Tᴴ * Z * ctx.T) = Z * ctx.T
    calc
      _ = (ctx.T * ctx.Tᴴ) * Z * ctx.T := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.one_mul]
  have hRight : J * ctx.Tᴴ = ctx.Tᴴ * Z := by
    change ctx.Tᴴ * Z * ctx.T * ctx.Tᴴ = ctx.Tᴴ * Z
    rw [Matrix.mul_assoc (ctx.Tᴴ * Z), hU, Matrix.mul_one]
  intro k
  let D := compressedEffect ctx.ω.matrix ctx.T k
  have hTrace (X : CMatrix (Qubit × B) (Qubit × B)) :
      (D * (F * X * F)).trace = (D * X).trace := by
    have hT : ctx.T * (ctx.ω.matrix ⊗ₖ (F * X * F)) * ctx.Tᴴ =
        Z * (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) * Z := by
      rw [← hFactor X]
      change ctx.T * (J * (ctx.ω.matrix ⊗ₖ X) * J) * ctx.Tᴴ = _
      calc
        _ = (ctx.T * J) * (ctx.ω.matrix ⊗ₖ X) * (J * ctx.Tᴴ) := by
          simp only [Matrix.mul_assoc]
        _ = _ := by rw [hLeft,hRight]; simp only [Matrix.mul_assoc]
    dsimp only [D]
    rw [compressedEffect_trace_eq_diag_sum, compressedEffect_trace_eq_diag_sum, hT]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Z, outputOrderSign, Matrix.mul_diagonal, Matrix.diagonal_mul]
    split <;> ring
  show F * D = D * F
  ext i j
  have hMat : F * matUnit j i * F = (f j * f i) • matUnit j i := by
    ext a b
    simp only [F, matUnit, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
      smul_eq_mul]
    by_cases h : a = j ∧ b = i
    · rcases h with ⟨rfl,rfl⟩
      simp
    · simp [h]
  have h := hTrace (matUnit j i)
  rw [hMat, Matrix.mul_smul, Matrix.trace_smul, trace_mul_unit, smul_eq_mul] at h
  have hsq : f j * f j = 1 := mul_self_eq_one_iff.mpr (hf j)
  simp only [F, Matrix.diagonal_mul, Matrix.mul_diagonal]
  calc
    f i * D i j = f j * ((f j * f i) * D i j) := by
      rw [← mul_assoc, ← mul_assoc, hsq, one_mul]
    _ = D i j * f j := by rw [h, mul_comm]

/-- The literal reached comparison provides a diagonal source sign. Its
restriction on each original bus label has one plus and one minus entry.
The weighted intertwining identity records the constraint on the full word. -/
theorem native_reached_comparison_sign (kappa : Comparator)
    (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)) (hH : H ∈ actualShadowSubspace ctx) :
    ∃ f : Qubit × Fin rest → ℂ, ∃ F : CMatrix (Qubit × Fin rest) (Qubit × Fin rest),
      F = Matrix.diagonal f ∧ (∀ i, f i = 1 ∨ f i = -1) ∧ (∀ b, f (0,b) = -f (1,b)) ∧
      Fintype.card {i // f i = 1} = rest ∧ Fintype.card {i // f i = -1} = rest ∧
      (∀ k, Commute F (compressedEffect ctx.ω.matrix ctx.T k)) ∧
      Commute F H ∧ (∀ i j, H i j ≠ 0 → F i i = F j j) ∧
      ∃ K : CMatrix Path Path,
        ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ (orderProj 0 - orderProj 1)) * ctx.T *
          (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) =
          (K * ctx.ω.matrix) ⊗ₖ F ∧
        (∀ v : Path → ℂ, ctx.ω.matrix = Matrix.vecMulVec v (star v) →
          K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix) ∧
        K.IsHermitian ∧ Commute K ctx.ω.matrix ∧ K * K * ctx.ω.matrix = ctx.ω.matrix := by
  obtain ⟨f, hf, hOpp, hFactor, K, hK, hPure, hMatterSign⟩ := comparison_sign_factor ctx
    (reached_comparison_on_positive_orders kappa m hB hG hBg e hOrder ctx hω hT)
  let F := Matrix.diagonal f
  have hD := compressedEffect_commutes_of_reflection ctx f hf hFactor
  have hHF : Commute F H := by
    unfold actualShadowSubspace at hH
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hH
    · rintro A (⟨k,rfl⟩ | h)
      · exact hD k
      · have hA : A = orderProj (B := Fin rest) 0 := h
        subst A
        simp [Commute, SemiconjBy, F, orderProj, Matrix.diagonal_mul_diagonal, mul_comm]
    · simp
    · intro A D _ _ hA hD'
      show F * (A + D) = (A + D) * F
      rw [Matrix.mul_add, Matrix.add_mul, hA.eq, hD'.eq]
    · intro r A _ hA
      show F * (r • A) = (r • A) * F
      rw [Matrix.mul_smul, Matrix.smul_mul, hA.eq]
  refine ⟨f,F,rfl,hf,hOpp,?_,?_,hD,hHF,?_,K,?_,hPure,hMatterSign⟩
  · simpa using sign_card f hf hOpp 1 (Or.inl rfl)
  · simpa using sign_card f hf hOpp (-1) (Or.inr rfl)
  · intro i j hij
    simpa [F] using diagonal_commute_entry hHF hij
  · have hZ : ((1 : CMatrix Path Path) ⊗ₖ (orderProj 0 - orderProj 1)) =
        (outputOrderSign (M := Qubit × Fin rest) Prod.fst) := by
      rw [show (orderProj 0 - orderProj 1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)) =
        orderSign (Fin rest) from rfl, orderSign_eq_diagonal]
      ext ⟨p,i⟩ ⟨q,j⟩
      by_cases hp : p = q <;> by_cases hi : i = j <;>
        simp [outputOrderSign, Matrix.kroneckerMap_apply, Prod.mk.injEq, hp, hi]
    rw [hZ]
    exact hK



private theorem uniform_bus_sign_isDiagonalB1 (ctx : QuantumContext Qubit)
    (K : CMatrix Path Path) (f : Mediator → ℂ)
    (hCmp : ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ (orderProj 0 - orderProj 1)) * ctx.T *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix Mediator Mediator)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b, f (0,b) = - f (1,b))
    (hUnif : f (0,0) = f (0,1)) : IsDiagonalB1 ctx := by
  by_cases hz : (K * ctx.ω.matrix).trace = 0
  · exact ctx_zero_comparison_bias_isDiagonalB1 ctx K f hCmp hz
  rcases quantum_shadow_dichotomy ctx with h | ⟨_,_,_,_,_,_,hInd⟩
  · exact h
  let D := compressedEffect ctx.ω.matrix ctx.T
  let S := Submodule.span ℝ (Set.range D)
  let d (i : Mediator) : ℝ := if i.1 = 0 then 1 else -1
  let c : ℂ := f (0,0) * (K * ctx.ω.matrix).trace
  have hc : c ≠ 0 := mul_ne_zero (by rcases hf (0,0) with h|h <;> rw [h] <;> norm_num) hz
  have hfOrd (i : Mediator) : f i = f (0,0) * (d i : ℂ) := by
    rcases i with ⟨a,b⟩
    fin_cases a <;> fin_cases b
    · simp [d]
    · simpa [d] using hUnif.symm
    · have h := hOpp 0
      have h' := congrArg Neg.neg h
      simpa [d] using h'.symm
    · have h := hOpp 1
      have h' := congrArg Neg.neg h
      simpa [d, ← hUnif] using h'.symm
  have he : (∑ i : Mediator, d i • D i) = c • orderSign Qubit := by
    have hEq := (sum_effect_order_sign ctx).trans (congrArg traceMatter hCmp)
    have hLeft : (∑ i : Mediator, d i • D i) =
        ∑ i : Mediator, (if i.1 = 0 then (1 : ℂ) else -1) • D i := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i.1 = 0 <;> simp [d, hi]
    rw [hLeft,hEq,orderSign_eq_diagonal]
    ext i j
    simp only [traceMatter, Matrix.kroneckerMap_apply, ← Finset.sum_mul,
      Matrix.smul_apply, smul_eq_mul]
    change (K * ctx.ω.matrix).trace * Matrix.diagonal f i j = _
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq, c]
      rw [hfOrd i]
      by_cases hi : i.1 = 0 <;> simp only [d,hi,if_true,if_false,Complex.ofReal_one,
        Complex.ofReal_neg,mul_one] <;> ring
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hIm : c.im = 0 := by
    let i : Mediator := (0,0)
    have hRe (k : Mediator) : (D k i i).im = 0 := by
      apply Complex.conj_eq_iff_im.mp
      exact congrFun (congrFun
        (compressedEffect_isHermitian ctx.ω.matrix ctx.ω.positive.isHermitian ctx.T k).eq i) i
    have hh := congrArg Complex.im (congrFun (congrFun he i) i)
    simpa [orderSign_eq_diagonal, i, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
      Complex.im_sum, Complex.mul_im, hRe] using hh.symm
  have hcRe : (c.re : ℂ) = c := Complex.ext (by simp) (by simp [hIm])
  have hn : c.re ≠ 0 := by intro h; apply hc; rw [← hcRe,h]; simp
  have hSm : (∑ i : Mediator, d i • D i) ∈ S :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  have hZm : orderSign Qubit ∈ S := by
    have hs : (∑ i : Mediator, d i • D i) = c.re • orderSign Qubit := by
      rw [he]
      ext a b
      simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul,hcRe]
    rw [hs] at hSm
    exact (Submodule.smul_mem_iff _ hn).mp hSm
  have hI : (1 : CMatrix Mediator Mediator) ∈ S := by
    rw [← sum_compressedEffect_univ ctx.ω.matrix ctx.ω.trace_one ctx.T (ctx.hG_unit _ ctx.hT_mem).1]
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i,rfl⟩
  have hOrder : (orderProj (B := Qubit) 0) =
      (1 / 2 : ℝ) • ((1 : CMatrix Mediator Mediator) + orderSign Qubit) := by
    ext i j
    by_cases hij : i = j
    · subst j
      rcases i with ⟨a,b⟩
      fin_cases a <;> norm_num [orderSign, orderProj, Matrix.smul_apply, Complex.real_smul]
    · simp [orderSign, orderProj, hij]
  have hm : (orderProj (B := Qubit) 0) ∈ S := by
    rw [hOrder]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ hI hZm)
  exact False.elim ((linearIndependent_option.mp hInd).2 hm)

/-- At strict B2 on four labels, the literal reached source sign is the
parity sign up to a global sign. -/
theorem native_reached_parity_commutation (kappa : Comparator)
    (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Mediator) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext Qubit) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word) (hStrict : ¬ IsDiagonalB1 ctx) :
    ∀ k, Commute (Matrix.diagonal (fun i : Mediator => if i.1 = i.2 then (1 : ℂ) else -1))
      (compressedEffect ctx.ω.matrix ctx.T k) := by
  obtain ⟨f,F,hF,hf,hOpp,_,_,hD,_,_,K,hCmp,_⟩ :=
    native_reached_comparison_sign kappa m hB hG hBg e hOrder ctx hω hT 0 (Submodule.zero_mem _)
  subst F
  have hNon : f (0,0) ≠ f (0,1) := fun he =>
    hStrict (uniform_bus_sign_isDiagonalB1 ctx K f hCmp hf hOpp he)
  have h₀ : f (0,0) ≠ 0 := by rcases hf (0,0) with h|h <;> simp [h]
  have hNeg : f (0,1) = -f (0,0) := by
    rcases hf (0,0) with h|h <;> rcases hf (0,1) with g|g <;>
      (first | exact False.elim (hNon (h.trans g.symm)) | simp only [h,g,neg_neg])
  let χ (i : Mediator) : ℂ := if i.1 = i.2 then 1 else -1
  have hχ (i : Mediator) : χ i = (f (0,0))⁻¹ * f i := by
    have hh := hOpp
    rcases i with ⟨a,b⟩
    fin_cases a <;> fin_cases b
    · simp [χ,h₀]
    · simp [χ,hNeg,h₀]
    · have he : f (1,0) = -f (0,0) := by
        simpa only [neg_neg] using (congrArg Neg.neg (hh 0)).symm
      change -1 = (f (0,0))⁻¹ * f (1,0)
      simp [he,h₀]
    · have he : f (1,1) = f (0,0) := by
        simpa only [neg_neg, hNeg] using (congrArg Neg.neg (hh 1)).symm
      change 1 = (f (0,0))⁻¹ * f (1,1)
      simp [he,h₀]
  intro k
  have hScale : Matrix.diagonal χ = (f (0,0))⁻¹ • Matrix.diagonal f := by
    ext i j
    by_cases he : i = j
    · subst j; simpa using hχ i
    · simp [he]
  change Commute (Matrix.diagonal χ) (compressedEffect ctx.ω.matrix ctx.T k)
  rw [hScale]
  exact (hD k).smul_left _

private theorem native_extract_context_with_layout (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa)) (hG : ShadowGPredicate m)
    (hBg : m.core.background = .quantum) :
    ∃ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∃ (ctx : QuantumContext (Fin rest)) (wordLetters : List (LocalLetter (Fin rest))),
        m.core.order = .shared rest e ∧ ctx.ω = m.point.matter ∧
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) ∧
        localCircuit wordLetters = ctx.T ∧
        ctx.T = reindexedCircuit m e m.core.word ∧
        partialTraceRight
          (ctx.T *
            (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) *
            ctx.Tᴴ) =
          (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix := by
  have hData := headline_shadowG_data kappa m hB hG
  obtain ⟨rest, e, hOrder, hTempCirc⟩ := hData.shared_word
  have hrest : 0 < rest := shared_rest_pos m e
  haveI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  have htempKnown : temporalKnown (OriginalDisjointControl.row kappa) := by
    change (Tri.pos : Tri) ≠ .unknown; decide
  have hZych : ZychPrimitiveLaw m.temporal := (hB.2.1.2.2.2.1 htempKnown).1
  have hTO : temporalCompatible .pos m := hB.2.2.2.2.1
  have hMatterSel : selected m.domain.matter m.point.matter := hB.1.2.1.1
  have hTargetSel : selected m.domain.target ⟨m.point.target, m.point.target_normalized⟩ := hB.1.2.1.2.1
  have hLA_unit : ∀ c, (localBranchA m.temporal c)ᴴ * localBranchA m.temporal c = 1 ∧
      localBranchA m.temporal c * (localBranchA m.temporal c)ᴴ = 1 := by
    intro c
    fin_cases c
    · change (m.temporal.b1.matrix * m.temporal.a1.matrix)ᴴ * (m.temporal.b1.matrix * m.temporal.a1.matrix) = 1 ∧ _
      have h1 : (m.temporal.b1.matrix * m.temporal.a1.matrix)ᴴ * (m.temporal.b1.matrix * m.temporal.a1.matrix) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc m.temporal.b1.matrixᴴ,
          show m.temporal.b1.matrixᴴ * m.temporal.b1.matrix = 1 from m.temporal.b1.legal,
          Matrix.one_mul, show m.temporal.a1.matrixᴴ * m.temporal.a1.matrix = 1 from m.temporal.a1.legal]
      exact ⟨h1, mul_eq_one_comm.mp h1⟩
    · change (m.temporal.a1.matrix * m.temporal.b1.matrix)ᴴ * (m.temporal.a1.matrix * m.temporal.b1.matrix) = 1 ∧ _
      have h1 : (m.temporal.a1.matrix * m.temporal.b1.matrix)ᴴ * (m.temporal.a1.matrix * m.temporal.b1.matrix) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc m.temporal.a1.matrixᴴ,
          show m.temporal.a1.matrixᴴ * m.temporal.a1.matrix = 1 from m.temporal.a1.legal,
          Matrix.one_mul, show m.temporal.b1.matrixᴴ * m.temporal.b1.matrix = 1 from m.temporal.b1.legal]
      exact ⟨h1, mul_eq_one_comm.mp h1⟩
  have hLB_unit : ∀ c, (localBranchB m.temporal c)ᴴ * localBranchB m.temporal c = 1 ∧
      localBranchB m.temporal c * (localBranchB m.temporal c)ᴴ = 1 := by
    intro c
    fin_cases c
    · change (m.temporal.b2.matrix * m.temporal.a2.matrix)ᴴ * (m.temporal.b2.matrix * m.temporal.a2.matrix) = 1 ∧ _
      have h1 : (m.temporal.b2.matrix * m.temporal.a2.matrix)ᴴ * (m.temporal.b2.matrix * m.temporal.a2.matrix) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc m.temporal.b2.matrixᴴ,
          show m.temporal.b2.matrixᴴ * m.temporal.b2.matrix = 1 from m.temporal.b2.legal,
          Matrix.one_mul, show m.temporal.a2.matrixᴴ * m.temporal.a2.matrix = 1 from m.temporal.a2.legal]
      exact ⟨h1, mul_eq_one_comm.mp h1⟩
    · change (m.temporal.a2.matrix * m.temporal.b2.matrix)ᴴ * (m.temporal.a2.matrix * m.temporal.b2.matrix) = 1 ∧ _
      have h1 : (m.temporal.a2.matrix * m.temporal.b2.matrix)ᴴ * (m.temporal.a2.matrix * m.temporal.b2.matrix) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc m.temporal.a2.matrixᴴ,
          show m.temporal.a2.matrixᴴ * m.temporal.a2.matrix = 1 from m.temporal.a2.legal,
          Matrix.one_mul, show m.temporal.b2.matrixᴴ * m.temporal.b2.matrix = 1 from m.temporal.b2.legal]
      exact ⟨h1, mul_eq_one_comm.mp h1⟩
  have hD_eq : reindexedCircuit m e m.temporalWord =
      sharedTemporalOp (B := Fin rest) (localBranchA m.temporal) (localBranchB m.temporal) := by
    ext ⟨⟨a1, b1⟩, ⟨c1, s1⟩⟩ ⟨⟨a2, b2⟩, ⟨c2, s2⟩⟩
    simp only [reindexedCircuit, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
      Prod.map_apply, hTempCirc, sharedLayout, Equiv.trans_apply, Equiv.prodAssoc_symm_apply,
      Equiv.prodComm_apply, Equiv.apply_symm_apply, Prod.swap_prod_mk, Matrix.kroneckerMap_apply,
      hZych.1, ControlledSchur.controlled, Matrix.one_apply, sharedTemporalOp, Matrix.sum_apply,
      orderProj, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single c1]
    · by_cases hc : c1 = c2 <;> by_cases hs : s1 = s2
      · subst hc; subst hs
        simp [orderBranch_eq_kronecker, Matrix.kroneckerMap_apply]
      · subst hc; simp [hs]
      · simp [hc]
      · simp [hc]
    · intro c _ hcc1
      by_cases h1 : (c1, s1) = (c2, s2)
      · simp [Ne.symm hcc1]
      · simp [h1]
    · intro h; exact (h (Finset.mem_univ c1)).elim
  let ctx : QuantumContext (Fin rest) :=
    { ω := m.point.matter
      hSep := hData.matter_separable
      LA := localBranchA m.temporal
      LB := localBranchB m.temporal
      hLA_unit := hLA_unit
      hLB_unit := hLB_unit
      hLA_sim := ⟨m.temporal.a1.matrix, m.temporal.a1.legal, mul_eq_one_comm.mp m.temporal.a1.legal, by
        change m.temporal.a1.matrix * m.temporal.b1.matrix =
          m.temporal.a1.matrix * (m.temporal.b1.matrix * m.temporal.a1.matrix) * m.temporal.a1.matrixᴴ
        rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_eq_one_comm.mp m.temporal.a1.legal, Matrix.mul_one]⟩
      hLB_sim := ⟨m.temporal.a2.matrix, m.temporal.a2.legal, mul_eq_one_comm.mp m.temporal.a2.legal, by
        change m.temporal.a2.matrix * m.temporal.b2.matrix =
          m.temporal.a2.matrix * (m.temporal.b2.matrix * m.temporal.a2.matrix) * m.temporal.a2.matrixᴴ
        rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_eq_one_comm.mp m.temporal.a2.legal, Matrix.mul_one]⟩
      hTO_not_prop := toPlus_branches_not_proportional m hTO hZych hData.matter_separable
      hTO_not_same_ray_A := fun u τ hτ hω hSame =>
        toPlus_not_same_ray_A m hTO hZych u τ hτ hω hSame
      hTO_not_same_ray_B := fun σ v hσ hω hSame =>
        toPlus_not_same_ray_B m hTO hZych σ v hσ hω hSame
      G := Set.range (signedCircuit m e)
      hG_unit := by rintro _ ⟨s, rfl⟩; exact signedCircuit_unitary m e s
      hG_one := ⟨[], rfl⟩
      hG_mul := by
        rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩
        exact ⟨s₂ ++ s₁, signedCircuit_append m e s₂ s₁⟩
      hG_adj := by
        rintro _ ⟨s, rfl⟩
        exact ⟨s.reverse.map fun p => (p.1, !p.2), signedCircuit_inv m e s⟩
      hD_mem := ⟨m.temporalWord.map fun c => (c, true), by
        rw [signedCircuit_all_true, hD_eq]⟩
      T := reindexedCircuit m e m.core.word
      hT_mem := ⟨m.core.word.map fun c => (c, true), by rw [signedCircuit_all_true]⟩
      hAnn := by
        rintro _ ⟨s, rfl⟩ X hX
        exact quantum_signed_word_annihilation m e hData.direct_none hBg hData.mediator_free
          hOrder hMatterSel hTargetSel hData.dynamics_through_G s X hX }
  let mkLetter : Fin m.core.primitiveCount → LocalLetter (Fin rest) := fun c =>
    let U := (m.core.alphabet.operation c).submatrix
      (Equiv.prodCongr (Equiv.refl Qubit) e.symm)
      (Equiv.prodCongr (Equiv.refl Qubit) e.symm)
    match m.core.alphabet.lab c with
    | .a => .siteA U
    | .b => .siteB U
  have hmkLetter : ∀ c : Fin m.core.primitiveCount,
      (mkLetter c).toMatrix = reindexedCircuit m e [c] := by
    intro c
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    dsimp only [mkLetter]
    simp only [reindexedCircuit, ProcessEmbedding.circuit, Matrix.one_mul,
      ProcessEmbedding.globalOperation]
    cases m.core.alphabet.lab c <;>
      simp [LocalLetter.toMatrix, localLiftA, localLiftB, agLayout, bgLayout,
        Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hCirc : localCircuit (m.core.word.map mkLetter) = reindexedCircuit m e m.core.word := by
    induction m.core.word with
    | nil =>
      simp only [List.map_nil, localCircuit, reindexedCircuit_nil]
    | cons c u ih =>
      simp only [List.map_cons, localCircuit, ih, hmkLetter c]
      have hsplit : c :: u = [c] ++ u := rfl
      rw [hsplit, reindexedCircuit_append]
  refine ⟨rest, hrest, e, ctx, m.core.word.map mkLetter, hOrder, rfl, ?_, hCirc, rfl, ?_⟩
  · intro l hl
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hl
    rw [hmkLetter c]
    exact ⟨[(c, true)], by simp [signedCircuit]⟩
  · have hNative := native_reindex_eq m e hData.direct_none m.point
    ext a b
    change (∑ i : Qubit × Fin rest,
        (ctx.T * (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx.Tᴴ) (a,i) (b,i)) =
      ∑ i : Fin m.core.mediatorSize, (nativeOutput m.core m.point).matrix (a,i) (b,i)
    rw [show ctx.T = reindexedCircuit m e m.core.word from rfl,
      show ctx.ω = m.point.matter from rfl, ← hNative]
    exact Equiv.sum_comp e.symm (fun i => (nativeOutput m.core m.point).matrix (a,i) (b,i))


end ReachedComparison


private theorem enumerate_edge {a b : Mediator} (hab : a ≠ b) :
    ∃ e : Fin 4 ≃ Mediator, e 0 = a ∧ e 1 = b := by
  let e₀ : Fin 4 ≃ Mediator :=
    (finCongr (show 4 = Fintype.card Mediator by decide)).trans (Fintype.equivFin Mediator).symm
  let e₁ := (Equiv.swap 0 (e₀.symm a)).trans e₀
  have h₀ : e₁ 0 = a := by simp [e₁]
  have hb : e₁.symm b ≠ 0 := by
    intro h
    exact hab (h₀.symm.trans (by rw [← h]; exact e₁.apply_symm_apply b))
  let e := (Equiv.swap 1 (e₁.symm b)).trans e₁
  refine ⟨e,?_,?_⟩
  · change e₁ (Equiv.swap 1 (e₁.symm b) 0) = a
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) hb.symm, h₀]
  · simp [e]

private theorem equal_comparison_sign_same_bus
    (f : Mediator → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hOpp : ∀ b, f (0,b) = -f (1,b)) (i j : Mediator)
    (hb : i.2 = j.2) (hS : f i = f j) : i = j := by
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  change b = d at hb
  subst d
  have h01 : f (0,b) ≠ f (1,b) := by
    intro h
    have he := hOpp b
    rw [← h] at he
    rcases hf (0,b) with hs|hs <;> rw [hs] at he <;> norm_num at he
  fin_cases a <;> fin_cases c
  · rfl
  · exact (h01 hS).elim
  · exact (h01 hS.symm).elim
  · rfl

private theorem native_one_visible_edge_of_pure_sign (ctx : QuantumContext Qubit)
    (H : CMatrix Mediator Mediator) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : CMatrix Path Path) (f : Mediator → ℂ)
    (hCmp : ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ (orderProj 0 - orderProj 1)) * ctx.T *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix Mediator Mediator)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b, f (0,b) = -f (1,b))
    (hHSign : ∀ i j, H i j ≠ 0 → f i = f j)
    (hPure : K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix) :
    ∃ e : Fin 4 ≃ Mediator, H (e 0) (e 1) ≠ 0 ∧
      (∀ i j : Fin 4, i ≠ j → (2 ≤ i.val ∨ 2 ≤ j.val) → H (e i) (e j) = 0) := by
  obtain ⟨a,b,hEdge⟩ : ∃ a b, H a b ≠ 0 := by
    by_contra! h
    exact hNe (funext fun a => funext fun b => h a b)
  have hab : a ≠ b := fun h => hEdge (h ▸ hDiag b)
  have hs := hHSign a b hEdge
  have habBus : a.2 ≠ b.2 := fun h => hab (equal_comparison_sign_same_bus f hf hOpp _ _ h hs)
  have hSameSign (u v : Mediator) (he : H u v ≠ 0) : f u = f a := by
    have huv : u ≠ v := fun h => he (h ▸ hDiag v)
    have hUV := hHSign u v he
    by_contra hne
    have hx : ∀ f' : Mediator → ℂ,
        (∀ i, f' i = 1 ∨ f' i = -1) → f' b ≠ f' v →
        ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ (orderProj 0 - orderProj 1)) * ctx.T *
          (ctx.ω.matrix ⊗ₖ (1 : CMatrix Mediator Mediator)) =
          ctx.ω.matrix ⊗ₖ Matrix.diagonal f' → False := by
      intro f' hf' hne' hcmp'
      rcases hf' b with hb|hb <;> rcases hf' v with hv|hv
      · exact hne' (hb.trans hv.symm)
      · exact ctx_two_edge_signs_impossible_of_deterministic_comparison ctx H hKern f'
          a b u v hab huv hEdge he hb hv hcmp'
      · exact ctx_two_edge_signs_impossible_of_deterministic_comparison ctx H hKern f'
          u v a b huv hab he hEdge hv hb hcmp'
      · exact hne' (hb.trans hv.symm)
    have hd : f b ≠ f v := fun h => hne (hUV.trans (h.symm.trans hs.symm))
    rcases hPure with hK|hK
    · exact hx f hf hd (by simpa only [hK] using hCmp)
    · apply hx (fun i => -f i)
      · intro i
        rcases hf i with h|h <;> simp [h]
      · exact fun h => hd (neg_injective h)
      · have hNeg : (-ctx.ω.matrix) ⊗ₖ Matrix.diagonal f =
            ctx.ω.matrix ⊗ₖ Matrix.diagonal (fun i => -f i) := by
          ext ⟨p,i⟩ ⟨q,j⟩
          by_cases hij : i = j <;> simp [Matrix.kroneckerMap_apply,hij]
        simpa only [hK,hNeg] using hCmp
  have hIn (i : Mediator) (hi : f i = f a) : i = a ∨ i = b := by
    have hh (u v w : Qubit) (h : v ≠ w) : u = v ∨ u = w := by
      fin_cases u <;> fin_cases v <;> fin_cases w <;>
        (first | exact (h rfl).elim | decide)
    rcases hh i.2 a.2 b.2 habBus with h|h
    · exact Or.inl (equal_comparison_sign_same_bus f hf hOpp _ _ h hi)
    · exact Or.inr (equal_comparison_sign_same_bus f hf hOpp _ _ h (hi.trans hs))
  obtain ⟨e,ha,hb⟩ := enumerate_edge hab
  refine ⟨e, by simpa only [ha,hb] using hEdge, ?_⟩
  intro i j _ hRest
  by_contra he
  have hi := hIn (e i) (hSameSign _ _ he)
  have hj := hIn (e j) ((hHSign _ _ he).symm.trans (hSameSign _ _ he))
  rw [← ha, ← hb] at hi hj
  rcases hRest with h|h
  · rcases hi with he|he <;> have hEq := e.injective he <;> subst i <;> omega
  · rcases hj with he|he <;> have hEq := e.injective he <;> subst j <;> omega

/-- Literal strict-B2 pure-product closure on four physical labels. The
terminal comparison is derived from the model, and every letter in the
actual word may mix components. -/
theorem native_reached_pure_four_strict_ppt (kappa : Comparator)
    (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (lay : Fin m.core.mediatorSize ≃ Mediator) (hOrder : m.core.order = .shared 2 lay)
    (ctx : QuantumContext Qubit) (hMatter : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m lay m.core.word)
    (hStrict : ¬ IsDiagonalB1 ctx)
    (α β : Qubit → ℂ)
    (hω : ctx.ω.matrix = Matrix.vecMulVec (fun p : Path => α p.1 * β p.2)
      (star (fun p : Path => α p.1 * β p.2)))
    (word : List (LocalLetter Qubit)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρ : CMatrix Mediator Mediator) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef := by
  rcases quantum_shadow_dichotomy ctx with h|⟨H,hH,hDiag,hNe,hSpan,hKern,_⟩
  · exact (hStrict h).elim
  have hHMem : H ∈ actualShadowSubspace ctx := by
    rw [hSpan]
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton H))
  obtain ⟨f,F,hF,hf,hOpp,_,_,_,_,hSign,K,hCmp,hK,_⟩ :=
    native_reached_comparison_sign kappa m hB hG hBg lay hOrder ctx hMatter hT H hHMem
  subst F
  have hEdgeSign (i j : Mediator) (he : H i j ≠ 0) : f i = f j := by
    simpa only [Matrix.diagonal_apply_eq] using hSign i j he
  obtain ⟨e,he,hIso⟩ := native_one_visible_edge_of_pure_sign ctx H hDiag hNe hKern K f
    hCmp hf hOpp hEdgeSign (hK _ hω)
  exact ctx_native_pure_one_edge_ppt ctx α β hω H hH hKern e he hIso word hMem ρ hρ

/-- Pure product matter gives PPT at the literal native terminal output of a
four-label quantum headline model. The comparison and legal alphabet are
extracted from the model. -/
theorem quantum_model_pure_four_label_ppt (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hCard : m.core.mediatorSize = 4) (α β : Qubit → ℂ)
    (hPure : m.point.matter.matrix =
      Matrix.vecMulVec (fun p : Path => α p.1 * β p.2) (star (fun p : Path => α p.1 * β p.2))) :
    (Classification.partialTranspose
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix).PosSemidef := by
  obtain ⟨rest,hrest,e,ctx,word,hOrder,hω,hWord,hCirc,hT,hOut⟩ :=
    native_extract_context_with_layout kappa m hB hG hBg
  have hSize := Fintype.card_congr e
  simp only [Fintype.card_fin,Fintype.card_prod,hCard] at hSize
  have hTwo : rest = 2 := by
    change 4 = 2 * rest at hSize
    omega
  subst rest
  have hPure' : ctx.ω.matrix =
      Matrix.vecMulVec (fun p : Path => α p.1 * β p.2) (star (fun p : Path => α p.1 * β p.2)) :=
    by rw [hω,hPure]
  let ρ := m.point.mediator.reindex e
  rw [← hOut, ← hCirc]
  by_cases hDiag : IsDiagonalB1 ctx
  · exact ctx_native_pure_diagonal_ppt ctx hDiag α β hPure' word hWord ρ.matrix ρ.positive
  · exact native_reached_pure_four_strict_ppt kappa m hB hG hBg e hOrder ctx hω hT hDiag
      α β hPure' word hWord ρ.matrix ρ.positive

/-- The literal pure product four-label quantum branch excludes positive GIE
at the original threshold. -/
theorem quantum_model_pure_four_label_not_gie (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hCard : m.core.mediatorSize = 4) (α β : Qubit → ℂ)
    (hPure : m.point.matter.matrix =
      Matrix.vecMulVec (fun p : Path => α p.1 * β p.2) (star (fun p : Path => α p.1 * β p.2))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  not_gie_of_ppt m (quantum_model_pure_four_label_ppt kappa m hB hG hBg hCard α β hPure)


section ControlledOrderRouting

private def orderChar (a : Qubit) : ℂ := if a = 0 then 1 else -1

private theorem orderChar_injective : Function.Injective orderChar := by
  intro a b h
  fin_cases a <;> fin_cases b <;> (first | rfl | norm_num [orderChar] at h)

private def controlWeight (ω : CMatrix Path Path) (a : Qubit) : ℂ :=
  ∑ b : Qubit, ω (a,b) (a,b)

private theorem controlled_population_formula
    (ω : CMatrix Path Path) (V : CMatrix (Whole Mediator) (Whole Mediator))
    (U : Qubit → CMatrix Mediator Mediator)
    (hV : ∀ (p q : Path) (i j : Mediator),
      V (p,i) (q,j) = if p = q then U p.1 i j else 0)
    (k i j : Mediator) :
    compressedEffect ω V k i j =
      ∑ a : Qubit, controlWeight ω a * star (U a k i) * U a k j := by
  rw [← trace_mul_unit (compressedEffect ω V k) j i, compressedEffect_trace_eq_diag_sum]
  have hMul (p q : Path) (l : Mediator) :
      (V * (ω ⊗ₖ matUnit j i)) (p,k) (q,l) =
        if l = i then ω p q * U p.1 k j else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single j]
      · by_cases hl : l = i <;> simp [hV, matUnit, Matrix.kroneckerMap_apply,hl,mul_comm]
      · intro b _ hb
        simp [hV, matUnit, Matrix.kroneckerMap_apply,hb]
      · simp
    · intro q' _ hq
      exact Finset.sum_eq_zero fun _ _ => by simp [hV, Ne.symm hq]
    · simp
  have hh (p : Path) :
      (V * (ω ⊗ₖ matUnit j i) * Vᴴ) (p,k) (p,k) =
        ω p p * star (U p.1 k i) * U p.1 k j := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single i]
      · simp only [hMul, eq_self, if_true, Matrix.conjTranspose_apply, hV]
        ring
      · intro b _ hb; simp [hMul,hb]
      · simp
    · intro q' _ hq
      exact Finset.sum_eq_zero fun _ _ => by simp [Matrix.conjTranspose_apply,hV,Ne.symm hq]
    · simp
  simp_rw [hh]
  rw [Fintype.sum_prod_type]
  simp only [controlWeight, Finset.sum_mul]

/-- The inverse group law excludes visible terminal populations in a
two-branch matter-controlled order routing. The proof applies to mixed
matter of any rank, and to any group member having this routing form. -/
theorem ctx_controlled_order_routing_populations_diagonal
    (ctx : QuantumContext Qubit) (H : CMatrix Mediator Mediator)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSameOrder : ∀ i j : Mediator, i.1 = j.1 → H i j = 0)
    (V : CMatrix (Whole Mediator) (Whole Mediator)) (hVmem : V ∈ ctx.G)
    (U : Qubit → CMatrix Mediator Mediator)
    (hV : ∀ (p q : Path) (i j : Mediator),
      V (p,i) (q,j) = if p = q then U p.1 i j else 0)
    (hU : ∀ a, (U a)ᴴ * U a = 1)
    (f : Mediator → ℂ) (hf : ∀ i, f i ≠ 0)
    (hRoute : ∀ a i k, U a i k ≠ 0 → orderChar i.1 = orderChar a * f k) :
    ∀ k i j, i ≠ j → compressedEffect ctx.ω.matrix V k i j = 0 := by
  have hAdj (p q : Path) (i j : Mediator) :
      Vᴴ (p,i) (q,j) = if p = q then (U p.1)ᴴ i j else 0 := by
    by_cases hp : p = q
    · subst q; simp [Matrix.conjTranspose_apply,hV]
    · simp [Matrix.conjTranspose_apply,hV,hp,Ne.symm hp]
  let w := controlWeight ctx.ω.matrix
  have hCol (a : Qubit) (ha : w a ≠ 0) (k i j : Mediator) (hij : i ≠ j) :
      U a i k * star (U a j k) = 0 := by
    by_contra h
    have hi : U a i k ≠ 0 := (mul_ne_zero_iff.mp h).1
    have hj : U a j k ≠ 0 := star_ne_zero.mp (mul_ne_zero_iff.mp h).2
    have hOrd : i.1 = j.1 := orderChar_injective
      ((hRoute a i k hi).trans (hRoute a j k hj).symm)
    have hInv : compressedEffect ctx.ω.matrix Vᴴ k i j = 0 := by
      let X := matUnit j i
      have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X :=
        (hKern X).mpr ⟨unit_diag_zero hij.symm, by rw [trace_mul_unit,hSameOrder i j hOrd]⟩
      simpa only [X,trace_mul_unit] using (ctx.hAnn Vᴴ (ctx.hG_adj V hVmem) X hX).2 k
    rw [controlled_population_formula _ _ (fun b => (U b)ᴴ) hAdj, Finset.sum_eq_single a] at hInv
    · simp only [Matrix.conjTranspose_apply,star_star] at hInv
      exact (mul_ne_zero (mul_ne_zero ha hi) (star_ne_zero.mpr hj)) hInv
    · intro b _ hb
      have hbZero : U b i k = 0 := by
        by_contra hb'
        have hh := (hRoute b i k hb').symm.trans (hRoute a i k hi)
        exact hb (orderChar_injective (mul_right_cancel₀ (hf k) hh))
      simp [Matrix.conjTranspose_apply,hbZero]
    · simp
  have hRow (a : Qubit) (ha : w a ≠ 0) (k i j : Mediator) (hij : i ≠ j) :
      star (U a k i) * U a k j = 0 := by
    by_contra h
    have hki : U a k i ≠ 0 := star_ne_zero.mp (mul_ne_zero_iff.mp h).1
    have hz (l : Mediator) (hl : l ≠ k) : U a l i = 0 :=
      (mul_eq_zero.mp (hCol a ha i l k hl)).resolve_right (star_ne_zero.mpr hki)
    have hh := congrFun (congrFun (hU a) i) j
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply_ne hij] at hh
    rw [Finset.sum_eq_single k] at hh
    · exact h hh
    · intro l _ hl; simp [hz l hl]
    · simp
  intro k i j hij
  rw [controlled_population_formula _ _ _ hV]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : w a = 0
  · change w a * _ * _ = 0
    rw [ha,zero_mul,zero_mul]
  · rw [mul_assoc,hRow a ha k i j hij,mul_zero]


/-- A reached four-label terminal word with the populations of a
two-branch matter-controlled order router has a diagonal shadow. The
router belongs to the full group, which contains its inverse. -/
theorem native_reached_controlled_order_routing_isDiagonalB1
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Mediator) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext Qubit) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (V : CMatrix (Whole Mediator) (Whole Mediator)) (hVmem : V ∈ ctx.G)
    (hPop : ∀ k, compressedEffect ctx.ω.matrix ctx.T k = compressedEffect ctx.ω.matrix V k)
    (U : Qubit → CMatrix Mediator Mediator)
    (hV : ∀ (p q : Path) (i j : Mediator),
      V (p,i) (q,j) = if p = q then U p.1 i j else 0)
    (hU : ∀ a, (U a)ᴴ * U a = 1)
    (f : Mediator → ℂ) (hf : ∀ i, f i ≠ 0)
    (hRoute : ∀ a i k, U a i k ≠ 0 → orderChar i.1 = orderChar a * f k) :
    IsDiagonalB1 ctx := by
  by_contra hb1
  rcases quantum_shadow_dichotomy ctx with h | ⟨H,_,hDiag,_,_,hKern,_⟩
  · exact hb1 h
  have hComm := native_reached_parity_commutation kappa m hB hG hBg e hOrder ctx hω hT hb1
  have hSupp (i j : Mediator) (hOrd : i.1 = j.1) : H i j = 0 := by
    by_contra h
    exact (ctx_four_label_edges_cross_both_coordinates ctx H hDiag hKern hComm i j h).1 hOrd
  apply hb1
  apply (isDiagonalB1_iff_effects_diag ctx).mpr
  intro k i j hij
  rw [hPop]
  exact ctx_controlled_order_routing_populations_diagonal ctx H hKern hSupp V hVmem U hV hU
    f hf hRoute k i j hij

end ControlledOrderRouting


/-- For invertible matter, the reached comparison makes every terminal
inverse population effect diagonal. The same-order entries use inverse
annihilation and the other entries use the pulled comparison. -/
theorem native_reached_full_rank_inverse_populations_diagonal
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Mediator) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext Qubit) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (Q : CMatrix Path Path) (hQ : ctx.ω.matrix * Q = 1) :
    ∀ k i j, i ≠ j → compressedEffect ctx.ω.matrix ctx.Tᴴ k i j = 0 := by
  obtain ⟨f,F,hF,_,_,_,_,_,_,_,K,hCmp,_⟩ :=
    native_reached_comparison_sign kappa m hB hG hBg e hOrder ctx hω hT 0 (Submodule.zero_mem _)
  subst F
  let Z := (1 : CMatrix Path Path) ⊗ₖ orderSign Qubit
  let J := ctx.Tᴴ * Z * ctx.T
  let Ω := ctx.ω.matrix ⊗ₖ (1 : CMatrix Mediator Mediator)
  let Q₀ := Q ⊗ₖ (1 : CMatrix Mediator Mediator)
  have hJ : J = K ⊗ₖ Matrix.diagonal f := by
    have hProd : Ω * Q₀ = 1 := by
      dsimp only [Ω,Q₀]
      rw [← Matrix.mul_kronecker_mul,hQ,Matrix.one_mul,Matrix.one_kronecker_one]
    calc
      _ = J * (Ω * Q₀) := by rw [hProd,Matrix.mul_one]
      _ = ((K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) * Q₀ := by
        rw [← Matrix.mul_assoc]
        exact congrArg (· * Q₀) hCmp
      _ = _ := by
        dsimp only [Q₀]
        rw [← Matrix.mul_kronecker_mul,Matrix.mul_assoc,hQ,Matrix.mul_one,Matrix.mul_one]
  have hZ : Z = outputOrderSign (M := Mediator) Prod.fst := by
    dsimp only [Z]
    rw [orderSign_eq_diagonal]
    ext ⟨p,i⟩ ⟨q,j⟩
    by_cases hp : p = q <;> by_cases hi : i = j <;>
      simp [outputOrderSign, Matrix.kroneckerMap_apply, Prod.mk.injEq, hp, hi]
  have hMove : Z * ctx.T = ctx.T * J := by
    dsimp only [J]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (ctx.hG_unit _ ctx.hT_mem).2, Matrix.one_mul]
  have hMove' : ctx.Tᴴ * Z = J * ctx.Tᴴ := by
    dsimp only [J]
    rw [Matrix.mul_assoc (ctx.Tᴴ * Z), (ctx.hG_unit _ ctx.hT_mem).2, Matrix.mul_one]
  have hInvMem := ctx.hG_adj _ ctx.hT_mem
  intro k i j hij
  by_cases ho : i.1 = j.1
  · have hker : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit j i) := by
      by_cases hB1 : IsDiagonalB1 ctx
      · exact hB1 j i hij.symm
      · have hc := native_reached_parity_commutation kappa m hB hG hBg e hOrder ctx hω hT hB1
        rcases quantum_shadow_dichotomy ctx with hb|⟨H,_,hDiag,_,_,hKern,_⟩
        · exact (hB1 hb).elim
        have hEdge : H i j = 0 := by
          by_contra hn
          exact (ctx_four_label_edges_cross_both_coordinates ctx H hDiag hKern hc i j hn).1 ho
        exact (hKern _).mpr ⟨unit_diag_zero hij.symm, by rw [trace_mul_unit,hEdge]⟩
    simpa only [trace_mul_unit] using (ctx.hAnn _ hInvMem _ hker).2 k
  · have hz : orderChar i.1 ≠ orderChar j.1 := fun hh => ho (orderChar_injective hh)
    have hProj : Commute J (outputProj k) := by
      rw [hJ]
      show (K ⊗ₖ Matrix.diagonal f) * outputProj k =
        outputProj k * (K ⊗ₖ Matrix.diagonal f)
      rw [outputProj,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
        Matrix.mul_one,Matrix.one_mul]
      congr 1
      ext a b
      simp only [Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.single_apply]
      by_cases ha : a = k <;> by_cases hb : b = k
      · subst a; subst b; simp
      · simp [ha,Ne.symm hb]
      · simp [Ne.symm ha,hb]
      · simp [Ne.symm ha,Ne.symm hb]
    have hTProj : Commute Z (ctx.T * outputProj k * ctx.Tᴴ) := by
      show Z * (ctx.T * outputProj k * ctx.Tᴴ) = (ctx.T * outputProj k * ctx.Tᴴ) * Z
      calc
        _ = (Z * ctx.T) * outputProj k * ctx.Tᴴ := by simp only [Matrix.mul_assoc]
        _ = ctx.T * (J * outputProj k) * ctx.Tᴴ := by rw [hMove,Matrix.mul_assoc ctx.T]
        _ = (ctx.T * outputProj k) * (J * ctx.Tᴴ) := by rw [hProj.eq]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [← hMove']; simp only [Matrix.mul_assoc]
    have hΩ : Commute Z Ω := by
      change Z * Ω = Ω * Z
      dsimp only [Z,Ω]
      rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,
        Matrix.mul_one,Matrix.mul_one,Matrix.one_mul]
    have hWeighted := hTProj.mul_right hΩ
    rw [effect_eq_traceMatter,Matrix.conjTranspose_conjTranspose]
    apply Finset.sum_eq_zero
    intro p _
    have h := congrFun (congrFun hWeighted.eq (p,i)) (p,j)
    rw [hZ] at h
    simp only [outputOrderSign,Matrix.diagonal_mul,Matrix.mul_diagonal] at h
    change orderChar i.1 * ((ctx.T * outputProj k * ctx.Tᴴ) * Ω) (p,i) (p,j) =
      ((ctx.T * outputProj k * ctx.Tᴴ) * Ω) (p,i) (p,j) * orderChar j.1 at h
    apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hz)
    linear_combination h

/-- With invertible matter a self-adjoint terminal word has diagonal
shadow, without a restriction on intermediate local letters. -/
theorem native_reached_full_rank_involution_isDiagonalB1
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Mediator) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext Qubit) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (Q : CMatrix Path Path) (hQ : ctx.ω.matrix * Q = 1) (hInv : ctx.Tᴴ = ctx.T) :
    IsDiagonalB1 ctx := by
  apply (isDiagonalB1_iff_effects_diag ctx).mpr
  have hi := native_reached_full_rank_inverse_populations_diagonal kappa m hB hG hBg e hOrder
    ctx hω hT Q hQ
  rwa [hInv] at hi

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativePairs
