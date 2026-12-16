import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedFinish

/-!
# Paired same-order tests and residual obstructions

The dual-order phase uses the same coefficient on its two visible
rectangles in the coupled clock test. A paired span of codimension at
most one forces the uncontracted response to vanish by the qubit
subalgebra argument. The cross-order rectangles need only be full
individually.

The mixed profile has a diagonal orbit at the full site. For the
deficient site, the remaining alternatives are a cross-order
observable response or a same-order response invisible to a common
rank-three slice. The tests below distinguish Heisenberg diagonality
from diagonality of the letters in the physical mediator basis.

## Exact diagnostics

Write `P(v) = vvᴴ/(vᴴv)`. The rank-two preparation
`(2/3) P(1,0) ⊗ P(1,0) + (1/3) P(3,4+i) ⊗ P(5+i,12)`
with projective involutions `2P(v) - I` has independent ranks
`(4,4,4,4)` at both sites. Use the two vectors `(1,2+i), (2+i,3-i)`
at A and `(1,3+i), (3+2i,4-i)` at B. The same-order paired ranks
are `(6,6)` over Gaussian rationals in SymPy 1.14.0. Powers zero
and one suffice for these involutions. Keeping the source and frames,
replace the A clocks by `P(v) + i(I - P(v))` and keep B involutive.
All individual rectangles are still full, the same-order paired ranks
are `(8,8)`, and the total coupled ranks are `(12,14)`. The two
examples test clock profiles independently of phase realizability.

For the two-letter order-routing diagnostic, order the four mediator
labels as `00,01,10,11`. One mediator unitary fixes the second order
and rotates the first by `[[3,-4],[4,3]]/5`. The other exchanges
`01` and `10`. Each maps every output label to a unique input
order, but the product of the rotation with the permutation has first
row `[3/5,0,-4/5,0]`. Their matter lifts have completely diagonal
active observable pullbacks. This calculation concerns the matrix
routing implication.

## Round 2 exact diagnostics

For an IG source choose `ω = diag(2/3,0,0,1/3)`, keep the A involutions
above, and use B clocks `P(v) + i(I - P(v))` with `v = (1,3), (1,-3)`.
The independent ranks in order `00,11,01,10` are `(3,3,4,4)` and
`(4,4,4,4)`. The paired cross ranks are `(6,7)`. These are exact
Gaussian-rational ranks using powers zero through eight. With the
nonorthogonal rank-two source and both sites involutive as above,
the determinants of the three Pauli rows from the zeroth moment and
the real and imaginary parts of the first cross moment are
`514612/41409225` at A and `271563076/6335611425` at B.

The two mixed words alone can miss nonproportional qubit factors.
On a two-label block take `ω = (I + X_A ⊗ Z_B)/4`, a signed swap g
of A and the mediator with phase `(-1)^(a*m)`, and h applying I or Z
to B by the incoming mediator label. The matter and population
readouts of g, h, hg and g†hg all vanish on both off-diagonal units.
In this test g†hg acts as controlled Z on the two matter qubits
with identity on the mediator. The test concerns those words at this
source, independently of the full signed-word assumptions.

On the four-label 6/6 source the raw mediator pair
`p = swap(01,10)`, `q = (I ⊗ R) p (I ⊗ R)ᵀ` with the rational
rotation R above has transported-projector commutator entry
`12/25`. Its mixed word qp has population vector
`(108,192,-108,-192)/625` on the forbidden cross unit `E_{00,10}`.
The pair fails the admission test on that source.

## Round 3 exact diagnostics

For the balanced matching control use the rank-two source
`(I + X ⊗ X)/4` and the involutions `(3 X + 4 Y)/5` and
`(5 X + 12 Y)/13` at the active site. Over Gaussian rationals,
the independent ranks are `(3,3,4,4)`, with annihilator Z on
both same-order rectangles. The active marginal is `I/2`.
The three-destination involution passes the forward and inverse
matter-line and forbidden-unit population tests for the matching.
The exact phase line tests visible entries as well, and excludes it.

For the signed swap and controlled Z, take the rational clock
`I_A ⊗ R_B ⊗ I_M`, with `R = [[3,-4],[4,3]]/5`.
The words `D h g D` and `h D g` give zero matter and population
responses on `E₀₁` in the two-label control. The word
`h g D h D†` has matter entries `12/25` at `(00,11)` and
`(01,10)`, and zero population response. The bare alphabet
preserves Bob's computational basis, yielding a positive product
sum from the two diagonal Bob blocks at every word depth.

-/

noncomputable section
set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedMaster

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2NativeComponents
open HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeR12Master HeadlineShadowGQuantumB2NativeR12Close
open HeadlineShadowGQuantumB2NativeR12ActiveClose HeadlineShadowGQuantumB2NativeR1Mixed
open HeadlineShadowGQuantumB2NativeR1MixedUncond HeadlineShadowGQuantumB2NativeR1MixedFinish
open HeadlineShadowGQuantumB2NativeR1MixedClose

open private inQuantumShadowKernel_swap_iff swapWholeMatrix_localLiftA
  diagonal_orbit_factorization nativeMatterReadout_single matterBlock_single_conjugation
  diagControlledA_conjTranspose diagFactor_apply
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close
open private observablePullback observablePullback_ker_criterion strict_phase_not_diagonal
  two_letter_factored_column trace_pair_columns trace_pair_tensor_sum partialTraceRight_mediator_frame from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12ActiveClose
open private localLiftB_mem_swap from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12ActiveClose
open private activeUnitary_of_admitted_lift swap_nativeMatterReadout from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose
open private trace_reducedB_one siteB_population_entry trace_kronecker_pairing from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Master
open private temporalInput_unit from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedClose
open private matterBlock from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private clock_rectangle_entry clockEntryFunctional_matUnit
  ctx_siteB_diagonal_of_cross_edge_and_paired_rank_seven functionals_proportional_of_codim_le_one
  restrictSiteGate
  contractedObservable contractedObservable_apply clock_coefficient from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedFinish

private abbrev Label (B : Type) := Qubit × B
private abbrev QMat := CMatrix Qubit Qubit
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private theorem liftA_mem_swap (ctx : QuantumContext B) (g : SiteGate B)
    (hg : localLiftA g ∈ ctx.G) : localLiftB g ∈ ctx.swap.G := by
  change swapWholeMatrix (localLiftB g) ∈ ctx.G
  rwa [← swapWholeMatrix_localLiftA, swapWholeMatrix_involutive]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem phase_ne_zero_of_entry {H : CMatrix (Label B) (Label B)}
    {i j : Label B} (h : H i j ≠ 0) : H ≠ 0 :=
  fun hz => h (by rw [hz, Matrix.zero_apply])

private theorem qmat_rank : Module.finrank ℂ QMat = 4 := by simp [Module.finrank_matrix]

private theorem scalar_commutant_of_full_slices (S : Submodule ℂ QMat) (hS : S = ⊤) :
    ClockSlicesScalarCommutant S :=
  clockSlicesScalarCommutant_of_finrank_ge_three S (by rw [hS, finrank_top, qmat_rank]; decide)

section SameOrderPair

/-- The two same-order rectangles tested at a common clock power and
spectator entry. -/
def sameOrderRectangleImage (ctx : QuantumContext B) : Submodule ℂ (QMat × QMat) :=
  (coupledClockSliceSubspace ctx).map (clockRectanglePair (0,0) (1,1))

omit [Nonempty B] in
private theorem vanishing_of_codim_one_pair (g : SiteGate B) (hg : gᴴ * g = 1)
    (S : Submodule ℂ (QMat × QMat)) (hRank : 7 ≤ Module.finrank ℂ S)
    (F : QMat →ₗ[ℂ] Module.Dual ℂ (QMat × QMat))
    (hF : ∀ O, S ≤ LinearMap.ker (F O))
    (hKernel : ∀ O, F O = 0 ↔ ∀ u v i j, i ≠ j → activeHeisenbergBlock g O u v i j = 0) :
    ∀ O u v i j, i ≠ j → activeHeisenbergBlock g O u v i j = 0 := by
  have hDim : Module.finrank ℂ (QMat × QMat) = 8 := by
    rw [Module.finrank_prod, qmat_rank]
  have hQ := S.finrank_quotient_add_finrank
  rw [hDim] at hQ
  have hCodim : Module.finrank ℂ ((QMat × QMat) ⧸ S) ≤ 1 := by omega
  by_cases hn : ∃ O, F O ≠ 0
  · obtain ⟨P,hP⟩ := hn
    have hEval : ∃ X, F P X ≠ 0 := by
      by_contra! hz
      exact hP (LinearMap.ext hz)
    obtain ⟨X,hX⟩ := hEval
    let f : QMat →ₗ[ℂ] ℂ := (LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) X).comp F
    have hf (O : QMat) : f O = 0 ↔ F O = 0 := by
      change F O X = 0 ↔ F O = 0
      constructor
      · intro he
        obtain ⟨z,hz⟩ := functionals_proportional_of_codim_le_one S hCodim
          _ _ (hF P) (hF O) hP
        rw [hz, LinearMap.smul_apply, smul_eq_mul] at he
        rw [hz, (mul_eq_zero.mp he).resolve_right hX, zero_smul]
      · intro he
        rw [he, LinearMap.zero_apply]
    intro O
    exact (hKernel O).mp ((hf O).mp (observablePullback_ker_criterion g hg
      (mul_eq_one_comm.mp hg) f (fun P => (hf P).trans (hKernel P)) O))
  · push_neg at hn
    exact fun O => (hKernel O).mp (hn O)

/-- A same-order edge in each order ties the two full same-order
rectangles to one phase coefficient. Joint rank seven forces every
one-site Heisenberg block to be diagonal on the mediator labels. -/
theorem ctx_siteB_diagonal_of_dual_order_paired_rank_seven
    (ctx : QuantumContext B) (H : CMatrix (Label B) (Label B))
    (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (hFull : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (hr : 7 ≤ Module.finrank ℂ (sameOrderRectangleImage ctx))
    (x y s t : B) (h0 : H (0,x) (0,y) ≠ 0) (h1 : H (1,s) (1,t) ≠ 0)
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G) :
    ∀ (O : QMat) (u v : Qubit) (i j : Label B), i ≠ j →
      activeHeisenbergBlock g O u v i j = 0 := by
  let i₀ : Label B := (0,x)
  let j₀ : Label B := (0,y)
  let i₁ : Label B := (1,s)
  let j₁ : Label B := (1,t)
  have hne₀ : i₀ ≠ j₀ := fun e => h0 (show H i₀ j₀ = 0 by rw [e, hd])
  have hne₁ : i₁ ≠ j₁ := fun e => h1 (show H i₁ j₁ = 0 by rw [e, hd])
  let F : QMat →ₗ[ℂ] Module.Dual ℂ (QMat × QMat) := {
    toFun O := H i₁ j₁ • (clockEntryFunctional g O i₀ j₀).comp (LinearMap.fst ℂ QMat QMat) -
      H i₀ j₀ • (clockEntryFunctional g O i₁ j₁).comp (LinearMap.snd ℂ QMat QMat)
    map_add' O P := by
      apply LinearMap.ext
      rintro ⟨X,Y⟩
      change H i₁ j₁ * clockHeisenbergSlice g X (O + P) i₀ j₀ -
        H i₀ j₀ * clockHeisenbergSlice g Y (O + P) i₁ j₁ =
        H i₁ j₁ * clockHeisenbergSlice g X O i₀ j₀ -
        H i₀ j₀ * clockHeisenbergSlice g Y O i₁ j₁ +
        (H i₁ j₁ * clockHeisenbergSlice g X P i₀ j₀ -
        H i₀ j₀ * clockHeisenbergSlice g Y P i₁ j₁)
      simp_rw [← contractedObservable_apply, map_add]
      ring
    map_smul' z O := by
      apply LinearMap.ext
      rintro ⟨X,Y⟩
      change H i₁ j₁ * clockHeisenbergSlice g X (z • O) i₀ j₀ -
        H i₀ j₀ * clockHeisenbergSlice g Y (z • O) i₁ j₁ =
        z * (H i₁ j₁ * clockHeisenbergSlice g X O i₀ j₀ -
        H i₀ j₀ * clockHeisenbergSlice g Y O i₁ j₁)
      simp_rw [← contractedObservable_apply, map_smul, smul_eq_mul]
      ring }
  have hEval (O X Y : QMat) :
      F O (X,Y) = H i₁ j₁ * clockEntryFunctional g O i₀ j₀ X -
        H i₀ j₀ * clockEntryFunctional g O i₁ j₁ Y := rfl
  apply vanishing_of_codim_one_pair g (activeUnitary_of_admitted_lift ctx g (Or.inr hg))
    _ hr F
  · intro O
    rintro _ ⟨X,hX,rfl⟩
    obtain ⟨z,hz⟩ := clock_coefficient ctx H hd hk g hg X hX O
    apply LinearMap.mem_ker.mpr
    change F O (X (0,0),X (1,1)) = 0
    rw [hEval]
    change H i₁ j₁ * clockHeisenbergSlice g (X (0,0)) O i₀ j₀ -
      H i₀ j₀ * clockHeisenbergSlice g (X (1,1)) O i₁ j₁ = 0
    rw [hz i₀ j₀ hne₀, hz i₁ j₁ hne₁]
    ring
  · intro O
    constructor
    · intro h u v i j hij
      have hZero₀ : activeHeisenbergBlock g O u v i₀ j₀ = 0 := by
        have he := LinearMap.congr_fun h (matUnit v u,0)
        rw [hEval, LinearMap.zero_apply, map_zero, mul_zero, sub_zero,
          clockEntryFunctional_matUnit] at he
        exact (mul_eq_zero.mp he).resolve_left h1
      have hZero₁ : activeHeisenbergBlock g O u v i₁ j₁ = 0 := by
        have he := LinearMap.congr_fun h (0,matUnit v u)
        rw [hEval, LinearMap.zero_apply, map_zero, mul_zero, zero_sub,
          neg_eq_zero, clockEntryFunctional_matUnit] at he
        exact (mul_eq_zero.mp he).resolve_left h0
      by_cases he : i.1 = j.1
      · have hc (a : Qubit) (hi : i.1 = a) (hj : j.1 = a) :
            activeHeisenbergBlock g O u v i j = 0 := by
          obtain ⟨c,hc⟩ := clock_rectangle_entry ctx H hd hk g hg a a (hFull a a) O u v
          rw [hc i j hij hi hj]
          suffices c = 0 by simp [this]
          fin_cases a
          · exact (mul_eq_zero.mp ((hc i₀ j₀ hne₀ rfl rfl).symm.trans hZero₀)).resolve_right h0
          · exact (mul_eq_zero.mp ((hc i₁ j₁ hne₁ rfl rfl).symm.trans hZero₁)).resolve_right h1
        exact hc j.1 he rfl
      · exact ctx_forbidden_entry_zero_of_full_rectangle ctx H hd hk g hg i j hij
          (hCross i j he) (hFull _ _) O u v
    · intro h
      apply LinearMap.ext
      rintro ⟨X,Y⟩
      rw [hEval, LinearMap.zero_apply]
      have hZ (i j : Label B) (hij : i ≠ j) (Z : QMat) : clockEntryFunctional g O i j Z = 0 := by
        change ∑ u : Qubit, ∑ v : Qubit, Z v u * activeHeisenbergBlock g O u v i j = 0
        simp [h _ _ i j hij]
      rw [hZ i₀ j₀ hne₀, hZ i₁ j₁ hne₁, mul_zero, mul_zero, sub_zero]

/-- Dual-order support is separable at paired same-order rank seven
on both sites. This criterion has no rank requirement on the coupled
cross-order projection or on the complete clock tuple. -/
theorem quantum_strict_b2_dual_order_paired_rank_sep
    (ctx : QuantumContext B) (H : CMatrix (Label B) (Label B)) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (hFullA : ∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤)
    (hFullB : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (hrA : 7 ≤ Module.finrank ℂ (sameOrderRectangleImage ctx.swap))
    (hrB : 7 ≤ Module.finrank ℂ (sameOrderRectangleImage ctx))
    (x y s t : B) (h0 : H (0,x) (0,y) ≠ 0) (h1 : H (1,s) (1,t) ≠ 0)
    (word : List (LocalLetter B)) (hw : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) (ρ : Density (Label B)) :
    IsPSDProductSum (terminalMatter ctx ρ.matrix) := by
  rw [terminalMatter, ← hT]
  apply ctx_clock_diagonal_onesite_sep ctx hFullB hFullA H hH hd (phase_ne_zero_of_entry h0)
    hk _ _ word hw ρ
  · intro g hg
    exact ctx_siteB_diagonal_of_dual_order_paired_rank_seven ctx.swap H hd
      (fun X => (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)) hCross hFullA hrA
      x y s t h0 h1 g (liftA_mem_swap ctx g hg)
  · exact ctx_siteB_diagonal_of_dual_order_paired_rank_seven ctx H hd hk hCross hFullB hrB
      x y s t h0 h1

end SameOrderPair

section MixedProfile

/-- For either orientation of the mixed profile, the span condition
supplies exactly the scalar-commutant input needed for the native
diagonal-orbit return. -/
def MixedClockProfile (ctx : QuantumContext B) : Prop :=
  (∀ a : Qubit, Module.finrank ℂ (matterClockSliceSubspace ctx a a) = 3) ∧
    matterClockSliceSubspace ctx 0 1 = ⊤ ∧ matterClockSliceSubspace ctx 1 0 = ⊤

private theorem scalar_commutant_of_mixed_profile (ctx : QuantumContext B)
    (h : MixedClockProfile ctx) (a b : Qubit) :
    ClockSlicesScalarCommutant (matterClockSliceSubspace ctx a b) := by
  by_cases he : a = b
  · subst b
    exact clockSlicesScalarCommutant_of_finrank_ge_three _ (h.1 _).ge
  · fin_cases a <;> fin_cases b
    · exact (he rfl).elim
    · exact scalar_commutant_of_full_slices _ h.2.1
    · exact scalar_commutant_of_full_slices _ h.2.2
    · exact (he rfl).elim

/-- Site-B observable response across the two physical orders. -/
def HasCrossOrderSiteBResponse (ctx : QuantumContext B) : Prop :=
  ∃ (g : SiteGate B), localLiftB g ∈ ctx.G ∧
    ∃ (O : QMat) (u v : Qubit) (i j : Label B), i.1 ≠ j.1 ∧
      activeHeisenbergBlock g O u v i j ≠ 0

/-- If one cross-order phase entry has zero uncontracted response and the
same-order annihilators are unbalanced, every same-order response vanishes
as well. Here the cross-order vanishing comes from the alphabet itself,
regardless of the rank of the paired clock projection. -/
theorem ctx_siteB_diagonal_of_unbalanced_residual_and_no_cross_response
    (ctx : QuantumContext B) (H : CMatrix (Label B) (Label B))
    (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y : Label B) (hxy : x.1 ≠ y.1) (he : H x y ≠ 0)
    (hRes : UnbalancedClockResidual ctx) (hCross : ¬ HasCrossOrderSiteBResponse ctx)
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G) :
    ∀ (O : QMat) (u v : Qubit) (i j : Label B), i ≠ j →
      activeHeisenbergBlock g O u v i j = 0 := by
  obtain ⟨c,hc,hD⟩ := hRes
  have hZero (O : QMat) (u v : Qubit) (i j : Label B) (hn : i.1 ≠ j.1) :
      activeHeisenbergBlock g O u v i j = 0 :=
    by_contra fun h => hCross ⟨g,hg,O,u,v,i,j,hn,h⟩
  have hLine (O : QMat) (i j : Label B) (hij : i ≠ j) (hs : i.1 = j.1) :
      activeHeisenbergBlock g O 0 1 i j = 0 ∧
      activeHeisenbergBlock g O 1 1 i j = (c i.1 : ℂ) * activeHeisenbergBlock g O 0 0 i j := by
    have hm := ctx_clock_entries_annihilate_of_zero_phase_edge ctx H hd hk g hg x y he
      (fun P u v => hZero P u v x y hxy) i j hij O
    rw [← hs] at hm
    simpa only [clockEntryFunctional_matUnit] using hD i.1 _ hm
  intro O u v i j hij
  apply activeHeisenberg_offlabel_zero_of_unbalanced_residual g
    (activeUnitary_of_admitted_lift ctx g (Or.inr hg)) (c i.1) (hc i.1) _ i _ O u v j hij
  · intro P k l hkl
    by_cases hs : k.1 = l.1
    · exact (hLine P k l hkl hs).1
    · exact hZero P 0 1 k l hs
  · intro P k hik
    by_cases hs : i.1 = k.1
    · exact (hLine P i k hik hs).2
    · rw [hZero P 0 0 i k hs,hZero P 1 1 i k hs,mul_zero]

/-- The exact mixed-profile obstruction from one-site orbit tests.
When the thinner site has no cross-order observable response, every
nonzero same-order response is in that order's one-dimensional
annihilator. The full site has zero response on every off-label entry. -/
theorem quantum_strict_b2_IG_cross_edge_obstruction
    (ctx : QuantumContext B) (H : CMatrix (Label B) (Label B)) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hIG : MixedClockProfile ctx.swap)
    (hFull : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (hr : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx))
    (x y : Label B) (hxy : x.1 ≠ y.1) (he : H x y ≠ 0)
    (word : List (LocalLetter B)) (hw : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) (ρ : Density (Label B))
    (hFail : ¬ IsPSDProductSum (terminalMatter ctx ρ.matrix)) :
    (HasCrossOrderSiteBResponse ctx.swap ∧
      Module.finrank ℂ (crossRectangleImage ctx.swap) ≤ 6) ∨
    (∃ (a : Qubit) (g : SiteGate B) (O : QMat) (i j : Label B),
      localLiftA g ∈ ctx.G ∧ i ≠ j ∧ i.1 = a ∧ j.1 = a ∧
      Module.finrank ℂ (matterClockSliceSubspace ctx.swap a a).dualAnnihilator = 1 ∧
      clockEntryFunctional g O i j ∈ (matterClockSliceSubspace ctx.swap a a).dualAnnihilator ∧
      clockEntryFunctional g O i j ≠ 0) := by
  have hks (X) := (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  by_cases hCross : HasCrossOrderSiteBResponse ctx.swap
  · left
    refine ⟨hCross,?_⟩
    by_contra! h
    obtain ⟨g,hg,O,u,v,i,j,hij,hn⟩ := hCross
    exact hn (ctx_cross_entries_zero_of_paired_rank_seven ctx.swap H hH hd hks
      hIG.2.1 hIG.2.2 h g hg O u v i j hij)
  · right
    have hZero (g : SiteGate B) (hg : localLiftB g ∈ ctx.swap.G) (O : QMat)
        (u v : Qubit) (i j : Label B) (hi : i.1 ≠ j.1) :
        activeHeisenbergBlock g O u v i j = 0 :=
      by_contra fun hn => hCross ⟨g,hg,O,u,v,i,j,hi,hn⟩
    by_contra! hNo
    apply hFail
    rw [terminalMatter, ← hT]
    apply ctx_clock_diagonal_onesite_sep_of_scalar_commutant ctx
      (fun a b => scalar_commutant_of_full_slices _ (hFull a b))
      (scalar_commutant_of_mixed_profile ctx.swap hIG) H hH hd (phase_ne_zero_of_entry he)
      hk _ (ctx_siteB_diagonal_of_cross_edge_and_paired_rank_seven ctx H hH hd hk hFull hr
        x y hxy he) word hw ρ
    intro g hg O u v i j hij
    have hgs := liftA_mem_swap ctx g hg
    by_cases hs : i.1 = j.1
    · have hm := ctx_clock_entries_annihilate_of_zero_phase_edge ctx.swap H hd hks
        g hgs x y he (fun P r s => hZero g hgs P r s x y hxy) i j hij O
      rw [← hs] at hm
      obtain ⟨hDim,_⟩ := ctx_same_order_rank_three_residual ctx.swap i.1 (hIG.1 i.1) H hd hks
      rw [← clockEntryFunctional_matUnit,
        hNo i.1 g O i j hg hij rfl hs.symm hDim hm, LinearMap.zero_apply]
    · exact hZero g hgs O u v i j hs

/-- Mixed IG under unbalanced same-order residuals and vanishing
cross-order observable responses at the thinner site. -/
theorem quantum_strict_b2_IG_cross_edge_sep_of_unbalanced_residual
    (ctx : QuantumContext B) (H : CMatrix (Label B) (Label B)) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hIG : MixedClockProfile ctx.swap)
    (hFull : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (hr : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx))
    (x y : Label B) (hxy : x.1 ≠ y.1) (he : H x y ≠ 0)
    (hRes : UnbalancedClockResidual ctx.swap) (hCross : ¬ HasCrossOrderSiteBResponse ctx.swap)
    (word : List (LocalLetter B)) (hw : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) (ρ : Density (Label B)) :
    IsPSDProductSum (terminalMatter ctx ρ.matrix) := by
  rw [terminalMatter, ← hT]
  apply ctx_clock_diagonal_onesite_sep_of_scalar_commutant ctx
    (fun a b => scalar_commutant_of_full_slices _ (hFull a b))
    (scalar_commutant_of_mixed_profile ctx.swap hIG) H hH hd (phase_ne_zero_of_entry he)
    hk _ (ctx_siteB_diagonal_of_cross_edge_and_paired_rank_seven ctx H hH hd hk hFull hr
      x y hxy he) word hw ρ
  intro g hg
  exact ctx_siteB_diagonal_of_unbalanced_residual_and_no_cross_response ctx.swap H hd
    (fun X => (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)) x y hxy he hRes hCross
    g (liftA_mem_swap ctx g hg)

/-- Mixed GI under the same thinner-site hypotheses, with Site A full. -/
theorem quantum_strict_b2_GI_cross_edge_sep_of_unbalanced_residual
    (ctx : QuantumContext B) (H : CMatrix (Label B) (Label B)) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hGI : MixedClockProfile ctx)
    (hFull : ∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤)
    (hr : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx.swap))
    (x y : Label B) (hxy : x.1 ≠ y.1) (he : H x y ≠ 0)
    (hRes : UnbalancedClockResidual ctx) (hCross : ¬ HasCrossOrderSiteBResponse ctx)
    (word : List (LocalLetter B)) (hw : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) (ρ : Density (Label B)) :
    IsPSDProductSum (terminalMatter ctx ρ.matrix) := by
  rw [terminalMatter, ← hT]
  apply ctx_clock_diagonal_onesite_sep_of_scalar_commutant ctx
    (scalar_commutant_of_mixed_profile ctx hGI)
    (fun a b => scalar_commutant_of_full_slices _ (hFull a b)) H hH hd (phase_ne_zero_of_entry he)
    hk _ (ctx_siteB_diagonal_of_unbalanced_residual_and_no_cross_response
      ctx H hd hk x y hxy he hRes hCross) word hw ρ
  intro g hg
  exact ctx_siteB_diagonal_of_cross_edge_and_paired_rank_seven ctx.swap H hH hd
    (fun X => (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)) hFull hr
    x y hxy he g (liftA_mem_swap ctx g hg)

end MixedProfile

section OrderTransport

private theorem lift_diagonal {Q M : Type*} [Fintype Q] [Fintype M]
    [DecidableEq Q] [DecidableEq M] (d : M → ℂ) :
    (1 : CMatrix Q Q) ⊗ₖ Matrix.diagonal d = Matrix.diagonal (fun p : Q × M => d p.2) := by
  rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
  simp

omit [Nonempty B] in
private theorem commute_orderProj_iff (W : SiteGate B) (a : Qubit) :
    Commute ((1 : QMat) ⊗ₖ orderProj a) W ↔
      ∀ u v (i j : Label B), i.1 ≠ j.1 → W (u,i) (v,j) = 0 := by
  rw [orderProj, lift_diagonal]
  constructor
  · intro h u v i j hij
    have he := congrFun (congrFun h.eq (u,i)) (v,j)
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at he
    have hs : (i.1 = a ∧ j.1 ≠ a) ∨ (j.1 = a ∧ i.1 ≠ a) := by
      generalize hi : i.1 = x at hij ⊢
      generalize hj : j.1 = y at hij ⊢
      fin_cases a <;> fin_cases x <;> fin_cases y <;> simp_all
    rcases hs with ⟨hi,hj⟩ | ⟨hj,hi⟩
    · simpa only [hi,hj,if_true,if_false,one_mul,mul_zero] using he
    · simpa only [hi,hj,if_true,if_false,zero_mul,mul_one] using he.symm
  · intro h
    ext ⟨u,i⟩ ⟨v,j⟩
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases he : i.1 = j.1
    · rw [he, mul_comm]
    · rw [h u v i j he, mul_zero, zero_mul]

private theorem eq_one_kronecker_of_commutes_active {M : Type*} [Fintype M] [DecidableEq M]
    (W : CMatrix (Qubit × M) (Qubit × M))
    (hW : ∀ O : QMat, Commute (O ⊗ₖ (1 : CMatrix M M)) W) :
    ∃ P : CMatrix M M, W = (1 : QMat) ⊗ₖ P := by
  let P : CMatrix M M := fun i j => W (0,i) (0,j)
  have eqn (a b r s : Qubit) (i j : M) :
      (if r = a then W (b,i) (s,j) else 0) =
        if s = b then W (r,i) (a,j) else 0 := by
    have h := congrFun (congrFun (hW (Matrix.single a b 1)).eq (r,i)) (s,j)
    fin_cases a <;> fin_cases b <;>
      simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.single_apply, Matrix.one_apply, eq_comm] using h
  refine ⟨P,?_⟩
  ext ⟨r,i⟩ ⟨s,j⟩
  by_cases h : r = s
  · subst s
    have he := eqn r 0 r 0 i j
    simpa [P, Matrix.kroneckerMap_apply] using he.symm
  · have he := eqn r r r s i j
    simpa [Ne.symm h, h, Matrix.kroneckerMap_apply, Matrix.one_apply] using he

omit [Nonempty B] in
/-- Cross-order Heisenberg vanishing transports the physical order
projector to a mediator projection. The transported projection may be
in a different basis from the physical label populations. -/
theorem active_transports_order_projector
    (g : SiteGate B) (hg : gᴴ * g = 1)
    (hCross : ∀ (O : QMat) (u v : Qubit) (i j : Label B), i.1 ≠ j.1 →
      activeHeisenbergBlock g O u v i j = 0) (a : Qubit) :
    ∃ P : CMatrix (Label B) (Label B), P.IsHermitian ∧ P * P = P ∧
      g * ((1 : QMat) ⊗ₖ orderProj a) * gᴴ = (1 : QMat) ⊗ₖ P := by
  let Q := (1 : QMat) ⊗ₖ orderProj (B := B) a
  have hQ : Qᴴ = Q := by
    rw [show Q = Matrix.diagonal (fun p : Qubit × Label B => if p.2.1 = a then 1 else 0)
      by exact lift_diagonal _]
    ext p q
    by_cases h : p = q
    · subst q
      by_cases h : p.2.1 = a <;> simp [Matrix.conjTranspose_apply,h]
    · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ h,
        Matrix.diagonal_apply_ne _ (Ne.symm h)]
  have hQQ : Q * Q = Q := by
    rw [show Q = Matrix.diagonal (fun p : Qubit × Label B => if p.2.1 = a then 1 else 0)
      by exact lift_diagonal _ , Matrix.diagonal_mul_diagonal]
    congr 1
    funext p
    by_cases h : p.2.1 = a <;> simp [h]
  have h : ∀ O : QMat, Commute (O ⊗ₖ (1 : CMatrix (Label B) (Label B))) (g * Q * gᴴ) := by
    intro O
    have hO : Commute Q (gᴴ * (O ⊗ₖ (1 : CMatrix (Label B) (Label B))) * g) :=
      (commute_orderProj_iff _ a).mpr (hCross O)
    have he := congrArg (fun W : SiteGate B => g * W * gᴴ) hO.eq
    let R := O ⊗ₖ (1 : CMatrix (Label B) (Label B))
    change R * (g * Q * gᴴ) = (g * Q * gᴴ) * R
    change g * (Q * (gᴴ * R * g)) * gᴴ = g * ((gᴴ * R * g) * Q) * gᴴ at he
    have hL : g * (Q * (gᴴ * R * g)) * gᴴ = (g * Q * gᴴ) * R := by
      rw [← Matrix.mul_assoc g Q, ← Matrix.mul_assoc (g * Q) (gᴴ * R), ← Matrix.mul_assoc
        (g * Q) gᴴ, Matrix.mul_assoc ((g * Q * gᴴ) * R), mul_eq_one_comm.mp hg, Matrix.mul_one]
    have hR : g * ((gᴴ * R * g) * Q) * gᴴ = R * (g * Q * gᴴ) := by
      rw [← Matrix.mul_assoc g, ← Matrix.mul_assoc g (gᴴ * R), ← Matrix.mul_assoc g gᴴ,
        mul_eq_one_comm.mp hg, Matrix.one_mul]
      simp only [Matrix.mul_assoc]
    rw [hL,hR] at he
    exact he.symm
  obtain ⟨P,hP⟩ := eq_one_kronecker_of_commutes_active _ h
  have cancel (U V : CMatrix (Label B) (Label B))
      (he : (1 : QMat) ⊗ₖ U = (1 : QMat) ⊗ₖ V) : U = V := by
    ext i j
    simpa [Matrix.kroneckerMap_apply] using congrFun (congrFun he (0,i)) (0,j)
  refine ⟨P, ?_, ?_, hP⟩
  · apply cancel
    have he := congrArg Matrix.conjTranspose hP
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hQ] at he
    rw [← he, ← Matrix.mul_assoc]
    exact hP
  · apply cancel
    rw [show (1 : QMat) ⊗ₖ (P * P) = ((1 : QMat) ⊗ₖ P) * ((1 : QMat) ⊗ₖ P) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul], ← hP]
    calc
      _ = g * Q * (gᴴ * g) * Q * gᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hg, Matrix.mul_one, Matrix.mul_assoc g Q Q, hQQ]

/-- The full cross rectangles and forbidden cross phases imply the
projector-transport statement for every admitted Site-B letter. -/
theorem ctx_siteB_transports_order_projector_of_full_cross
    (ctx : QuantumContext B) (H : CMatrix (Label B) (Label B))
    (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (hFull : ∀ a b, a ≠ b → matterClockSliceSubspace ctx a b = ⊤)
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G) (a : Qubit) :
    ∃ P : CMatrix (Label B) (Label B), P.IsHermitian ∧ P * P = P ∧
      g * ((1 : QMat) ⊗ₖ orderProj a) * gᴴ = (1 : QMat) ⊗ₖ P :=
  active_transports_order_projector g (activeUnitary_of_admitted_lift ctx g (Or.inr hg))
    (fun O u v i j hi => ctx_forbidden_entry_zero_of_full_rectangle ctx H hd hk g hg i j
      (fun e => hi (congrArg Prod.fst e)) (hCross i j hi) (hFull _ _ hi.symm) O u v) a

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem localLiftB_mediator_tensor (P : CMatrix (Label B) (Label B)) :
    localLiftB ((1 : QMat) ⊗ₖ P) = (1 : CMatrix Path Path) ⊗ₖ P := by
  ext ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
  by_cases ha : a = c <;> by_cases hb : b = d <;>
    simp [HeadlineShadowGQFTExclusion.localLiftB_apply, Matrix.kroneckerMap_apply,
      ha, hb]

/-- Inverse populations imply the transported order projector has
zero physical cross-order entries. The conclusion uses all inverse
population tests and the trace normalization of the actual preparation. -/
theorem ctx_siteB_order_projector_has_no_cross_entries
    (ctx : QuantumContext B) (H : CMatrix (Label B) (Label B))
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G) (a : Qubit)
    (P : CMatrix (Label B) (Label B))
    (hP : g * ((1 : QMat) ⊗ₖ orderProj a) * gᴴ = (1 : QMat) ⊗ₖ P) :
    ∀ i j, i.1 ≠ j.1 → P i j = 0 := by
  let S : Finset (Label B) := Finset.univ.filter (fun i => i.1 = a)
  have hS : diagProj S = (orderProj (B := B) a) := by
    simp [S,diagProj,orderProj]
  let W := (localLiftB g)ᴴ
  have hW : W ∈ ctx.G := ctx.hG_adj _ hg
  have hRead : Wᴴ * ((1 : CMatrix Path Path) ⊗ₖ diagProj S) * W =
      (1 : CMatrix Path Path) ⊗ₖ P := by
    have h := congrArg localLiftB hP
    simp only [← HeadlineShadowGQFTExclusion.localLiftB_mul,
      ← HeadlineShadowGQFTExclusion.localLiftB_conjTranspose,localLiftB_mediator_tensor] at h
    simpa only [W,hS,Matrix.conjTranspose_conjTranspose] using h
  have hSum := sum_compressedEffect_subset_eq_proj ctx.ω.matrix ctx.ω.trace_one W S P hRead
  intro i j hij
  rw [← hSum, Matrix.sum_apply]
  exact Finset.sum_eq_zero fun k _ => ctx_forbidden_entry_population_zero ctx H hk W hW i j k
    (fun e => hij (congrArg Prod.fst e)) (hCross i j hij)

/-- All transported order projectors of a single admitted local
alphabet commute. The proof applies the inverse population test to
the admitted relative letter. -/
theorem ctx_siteB_transported_order_projectors_commute
    (ctx : QuantumContext B) (H : CMatrix (Label B) (Label B))
    (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (hFull : ∀ a b, a ≠ b → matterClockSliceSubspace ctx a b = ⊤)
    (g h : SiteGate B) (hg : localLiftB g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (a b : Qubit) :
    Commute (g * ((1 : QMat) ⊗ₖ orderProj a) * gᴴ)
      (h * ((1 : QMat) ⊗ₖ orderProj b) * hᴴ) := by
  let K := gᴴ * h
  let Q := (1 : QMat) ⊗ₖ orderProj (B := B) a
  let R := (1 : QMat) ⊗ₖ orderProj (B := B) b
  have hK : localLiftB K ∈ ctx.G := by
    dsimp only [K]
    rw [← HeadlineShadowGQFTExclusion.localLiftB_mul,
      ← HeadlineShadowGQFTExclusion.localLiftB_conjTranspose]
    exact ctx.hG_mul _ (ctx.hG_adj _ hg) _ hh
  obtain ⟨P,_,_,hP⟩ := ctx_siteB_transports_order_projector_of_full_cross
    ctx H hd hk hCross hFull K hK b
  have hP' (u v : Qubit) (i j : Label B) (hi : i.1 ≠ j.1) :
      (K * R * Kᴴ) (u,i) (v,j) = 0 := by
    rw [hP]
    change (1 : QMat) u v * P i j = 0
    rw [ctx_siteB_order_projector_has_no_cross_entries ctx H hk hCross K hK b P hP i j hi, mul_zero]
  have hCom : Commute Q (K * R * Kᴴ) := (commute_orderProj_iff _ a).mpr hP'
  have he := congrArg (fun X : SiteGate B => g * X * gᴴ) hCom.eq
  have hgU := mul_eq_one_comm.mp (activeUnitary_of_admitted_lift ctx g (Or.inr hg))
  have hConj : K * R * Kᴴ = gᴴ * (h * R * hᴴ) * g := by
    simp [K, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  change Commute (g * Q * gᴴ) (h * R * hᴴ)
  change (g * Q * gᴴ) * (h * R * hᴴ) = (h * R * hᴴ) * (g * Q * gᴴ)
  rw [hConj] at he
  have hLeft : g * (Q * (gᴴ * (h * R * hᴴ) * g)) * gᴴ =
      (g * Q * gᴴ) * (h * R * hᴴ) := by
    calc
      _ = (g * Q * gᴴ) * (h * R * hᴴ) * (g * gᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hgU, Matrix.mul_one]
  have hRight : g * (gᴴ * (h * R * hᴴ) * g * Q) * gᴴ =
      (h * R * hᴴ) * (g * Q * gᴴ) := by
    calc
      _ = (g * gᴴ) * (h * R * hᴴ) * (g * Q * gᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hgU, Matrix.one_mul]
  change g * (Q * (gᴴ * (h * R * hᴴ) * g)) * gᴴ =
    g * (gᴴ * (h * R * hᴴ) * g * Q) * gᴴ at he
  rwa [hLeft,hRight] at he

omit [Nonempty B] in
/-- A common whole-order permutation for each letter composes in
execution order, even when different letters use different permutations. -/
theorem localCircuit_routes_physical_order (word : List (LocalLetter B))
    (hRoute : ∀ l ∈ word, ∃ π : Equiv.Perm Qubit, ∀ p q : Whole (Label B),
      p.2.1 ≠ π q.2.1 → l.toMatrix p q = 0) :
    ∃ π : Equiv.Perm Qubit, ∀ p q : Whole (Label B),
      p.2.1 ≠ π q.2.1 → localCircuit word p q = 0 := by
  induction word with
  | nil =>
      exact ⟨Equiv.refl _, fun p q h => Matrix.one_apply_ne (fun e =>
        h (congrArg (fun r : Whole (Label B) => r.2.1) e))⟩
  | cons l tail ih =>
      obtain ⟨π,hπ⟩ := hRoute l (List.mem_cons_self ..)
      obtain ⟨σ,hσ⟩ := ih (fun k hk => hRoute k (List.mem_cons_of_mem _ hk))
      refine ⟨π.trans σ, fun p q h => ?_⟩
      rw [localCircuit, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases he : k.2.1 = π q.2.1
      · rw [hσ p k (fun e => h (e.trans (congrArg σ he))), zero_mul]
      · rw [hπ k q he,mul_zero]

/-- The routing return requires only the whole-order permutations of
the actual letters. Once supplied, it excludes a strict terminal
without any clock-rank premise. -/
theorem ctx_no_strict_b2_of_whole_order_permuting_word
    (ctx : QuantumContext B) (H : CMatrix (Label B) (Label B))
    (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (word : List (LocalLetter B)) (hT : localCircuit word = ctx.T)
    (hRoute : ∀ l ∈ word, ∃ π : Equiv.Perm Qubit, ∀ p q : Whole (Label B),
      p.2.1 ≠ π q.2.1 → l.toMatrix p q = 0) : False := by
  obtain ⟨π,hπ⟩ := localCircuit_routes_physical_order word hRoute
  apply strict_phase_not_diagonal ctx H hd hn hk
  apply ctx_isDiagonalB1_of_terminal_order_routing ctx (fun i => π.symm i.1)
  intro p q hpq
  exact hT ▸ hπ p q (fun e => hpq (by simp [e]))

/-- With a cross-order phase, an admitted word that routes physical
input order by its output labels has completely diagonal populations.
This conclusion follows from the common phase coefficient on every
off-label population entry. -/
theorem ctx_population_diagonal_of_cross_phase_and_order_routing
    (ctx : QuantumContext B) (H : CMatrix (Label B) (Label B)) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y : Label B) (hxy : x.1 ≠ y.1) (he : H x y ≠ 0)
    (W : Gate B) (hW : W ∈ ctx.G) (f : Label B → Qubit)
    (hRoute : ∀ p q : Whole (Label B), f p.2 ≠ q.2.1 → W p q = 0) :
    ∀ k i j : Label B, i ≠ j → compressedEffect ctx.ω.matrix W k i j = 0 := by
  intro k
  have hZero (i : Label B) (hi : f k ≠ i.1) : matterBlock W k i = 0 :=
    Matrix.ext fun a b => hRoute (a,k) (b,i) hi
  have hEdge : compressedEffect ctx.ω.matrix W k x y = 0 := by
    have h : (compressedEffect ctx.ω.matrix W k * Matrix.single y x 1).trace = 0 := by
      rw [compressedEffect_trace_eq_diag_sum]
      change (matterBlock (W * (ctx.ω.matrix ⊗ₖ Matrix.single y x 1) * Wᴴ) k k).trace = 0
      rw [matterBlock_single_conjugation]
      by_cases h : f k = x.1
      · rw [hZero y (fun e => hxy (h.symm.trans e)), Matrix.zero_mul, Matrix.zero_mul,
          Matrix.trace_zero]
      · rw [hZero x h, Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.trace_zero]
    simpa [Matrix.trace_mul_single] using h
  obtain ⟨d,c,hc⟩ := compressedEffect_in_L_real ctx H hH hd (phase_ne_zero_of_entry he) hk W hW k
  have hxy' : x ≠ y := fun e => hxy (congrArg Prod.fst e)
  rw [hc] at hEdge
  simp only [Matrix.add_apply,Matrix.diagonal_apply_ne _ hxy',zero_add,
    Matrix.smul_apply,smul_eq_mul] at hEdge
  have hcz := (mul_eq_zero.mp hEdge).resolve_right he
  intro i j hij
  simp [hc,Matrix.diagonal_apply_ne _ hij,hcz]

omit [Nonempty B] in
/-- A mediator-only unitary has diagonal active Heisenberg blocks in
every basis in which the identity is diagonal. Its own entries can
mix or permute the physical mediator labels. -/
theorem activeHeisenberg_mediator_unitary
    (V : CMatrix (Label B) (Label B)) (hV : Vᴴ * V = 1)
    (O : QMat) (u v : Qubit) (i j : Label B) :
    activeHeisenbergBlock ((1 : QMat) ⊗ₖ V) O u v i j =
      O u v * (1 : CMatrix (Label B) (Label B)) i j := by
  change (((1 : QMat) ⊗ₖ V)ᴴ * (O ⊗ₖ (1 : CMatrix (Label B) (Label B))) *
    ((1 : QMat) ⊗ₖ V)) (u,i) (v,j) = _
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one,Matrix.mul_one,hV]
  rfl

private abbrev OrderControlLabel := Label Qubit
private abbrev RatMediator := Matrix OrderControlLabel OrderControlLabel ℚ

private def routingRotation : RatMediator := fun i j =>
  if i.1 = 0 ∧ j.1 = 0 then
    if i.2 = j.2 then 3/5 else if i.2 = 0 then -4/5 else 4/5
  else if i = j then 1 else 0

private def routingSwap : RatMediator := fun i j =>
  if i = Equiv.swap ((0,1) : OrderControlLabel) (1,0) j then 1 else 0

private theorem rational_mediator_unitary (V : RatMediator) (hV : Vᵀ * V = 1) :
    (V.map (Rat.castHom ℂ))ᴴ * V.map (Rat.castHom ℂ) = 1 := by
  have h : (V.map (Rat.castHom ℂ))ᴴ = Vᵀ.map (Rat.castHom ℂ) := by
    ext i j
    simp [Matrix.conjTranspose_apply,Matrix.transpose_apply]
  rw [h,← Matrix.map_mul,hV,Matrix.map_one _ (map_zero _) (map_one _)]

/-- Routing each output label to a unique input order is insufficient
for composing two letters. This holds even for rotations and
permutations acting only on the mediator. -/
theorem exists_order_routing_unitaries_with_unrouted_product :
    ∃ (U V : CMatrix OrderControlLabel OrderControlLabel),
      Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧
      (∃ f : OrderControlLabel → Qubit, ∀ i j, f i ≠ j.1 → U i j = 0) ∧
      (∃ f : OrderControlLabel → Qubit, ∀ i j, f i ≠ j.1 → V i j = 0) ∧
      ¬ (∃ f : OrderControlLabel → Qubit, ∀ i j, f i ≠ j.1 → (U * V) i j = 0) := by
  let U := routingRotation.map (Rat.castHom ℂ)
  let V := routingSwap.map (Rat.castHom ℂ)
  have hU : routingRotationᵀ * routingRotation = 1 :=
    Matrix.ext (show ∀ i j : OrderControlLabel,
      (routingRotationᵀ * routingRotation) i j = (1 : RatMediator) i j by decide +kernel)
  have hV : routingSwapᵀ * routingSwap = 1 :=
    Matrix.ext (show ∀ i j : OrderControlLabel,
      (routingSwapᵀ * routingSwap) i j = (1 : RatMediator) i j by decide +kernel)
  refine ⟨U,V,rational_mediator_unitary _ hU,rational_mediator_unitary _ hV,?_,?_,?_⟩
  · refine ⟨Prod.fst,fun i j h => ?_⟩
    have h0 : ∀ i j : OrderControlLabel, i.1 ≠ j.1 → routingRotation i j = 0 := by
      decide +kernel
    change (routingRotation i j : ℂ) = 0
    simp [h0 i j h]
  · let f (i : OrderControlLabel) := (Equiv.swap ((0,1) : OrderControlLabel) (1,0) i).1
    have h0 : ∀ i j : OrderControlLabel, f i ≠ j.1 → routingSwap i j = 0 := by
      decide +kernel
    exact ⟨f,fun i j h => by change (routingSwap i j : ℂ) = 0; simp [h0 i j h]⟩
  · rintro ⟨f,hf⟩
    have h0 : (routingRotation * routingSwap) (0,0) (0,0) = 3/5 := by decide +kernel
    have h1 : (routingRotation * routingSwap) (0,0) (1,0) = -4/5 := by decide +kernel
    have he : U * V = (routingRotation * routingSwap).map (Rat.castHom ℂ) := by
      simp only [U,V,Matrix.map_mul]
    by_cases hc : f (0,0) = 0
    · have h := hf (0,0) (1,0) (by rw [hc]; decide)
      rw [he] at h
      change ((routingRotation * routingSwap) (0,0) (1,0) : ℂ) = 0 at h
      norm_num [h1] at h
    · have h := hf (0,0) (0,0) hc
      rw [he] at h
      change ((routingRotation * routingSwap) (0,0) (0,0) : ℂ) = 0 at h
      norm_num [h0] at h

end OrderTransport

section BalancedResidual

private theorem qmat_eq_sum_units (O : QMat) :
    O = ∑ u : Qubit, ∑ v : Qubit, O u v • matUnit u v := by
  ext u v
  fin_cases u <;> fin_cases v <;> simp [matUnit, Matrix.sum_apply, Matrix.smul_apply]

/-- A scalar trace direction cannot be the annihilator of a same-order
clock slice: the initial reduced density belongs to that slice and has
trace one. The opposite-sign balanced direction is the one that can
survive this test. -/
theorem ctx_scalar_trace_residual_eq_zero (ctx : QuantumContext B) (a : Qubit)
    (f : Module.Dual ℂ QMat)
    (hf : f ∈ (matterClockSliceSubspace ctx a a).dualAnnihilator)
    (z : ℂ) (hTrace : ∀ S : QMat, f S = z * S.trace) :
    f = 0 := by
  have hReduced : partialTraceLeftQ ctx.ω.matrix ∈ matterClockSliceSubspace ctx a a :=
    reducedB_clockSliceSubspace_le_matterClockSliceSubspace ctx a a
      (Submodule.subset_span ⟨0, by simp⟩)
  have he := (Submodule.mem_dualAnnihilator _).mp hf _ hReduced
  rw [hTrace, trace_reducedB_one, mul_one] at he
  apply LinearMap.ext
  intro S
  simp [hTrace,he]

/-- If the four entries in a same-order residual form the identity
direction, the residual is zero. In particular the diagonal ratio
`c = 1` cannot give a nonzero same-order clock residual. -/
theorem ctx_equal_sign_diagonal_residual_eq_zero (ctx : QuantumContext B) (a : Qubit)
    (f : Module.Dual ℂ QMat)
    (hf : f ∈ (matterClockSliceSubspace ctx a a).dualAnnihilator)
    (h01 : f (matUnit 0 1) = 0) (h10 : f (matUnit 1 0) = 0)
    (h11 : f (matUnit 1 1) = f (matUnit 0 0)) : f = 0 := by
  apply ctx_scalar_trace_residual_eq_zero ctx a f hf (f (matUnit 0 0))
  intro S
  conv_lhs => rw [qmat_eq_sum_units S]
  simp [Matrix.trace, Fin.sum_univ_two, h01, h10, h11]
  ring

private abbrev ControlBus := Qubit × Qubit
private abbrev ControlLabel := Qubit × ControlBus
private abbrev ControlIndex := Qubit × ControlLabel
private abbrev RatSite := Matrix ControlIndex ControlIndex ℚ

private def auxReflection (i j : Qubit) : ℚ :=
  if i = j then (if i = 0 then 3/5 else -3/5) else 4/5

private def balancedControlRat : RatSite := fun p q =>
  if p.2.1 = q.2.1 ∧ p.1 = q.2.2.1 ∧ p.2.2.1 = q.1 then
    (if q.1 = 1 ∧ q.2.2.1 = 1 then -1 else 1) *
      (if q.1 = q.2.2.1 then (if p.2.2.2 = q.2.2.2 then 1 else 0)
       else auxReflection p.2.2.2 q.2.2.2)
  else 0

/-- A signed swap within physical order, conjugated by a conditional
reflection of the auxiliary mediator bit. -/
def balancedResidualControl : SiteGate ControlBus := balancedControlRat.map (Rat.castHom ℂ)

set_option maxHeartbeats 1200000 in
private theorem balancedControlRat_transpose : balancedControlRatᵀ = balancedControlRat :=
  Matrix.ext (show ∀ i j : ControlIndex, balancedControlRat j i = balancedControlRat i j by
    decide +kernel)

set_option maxHeartbeats 1200000 in
private theorem balancedControlRat_square : balancedControlRat * balancedControlRat = 1 :=
  Matrix.ext (show ∀ i j : ControlIndex, (balancedControlRat * balancedControlRat) i j =
    (1 : RatSite) i j by decide +kernel)

private theorem balancedControl_adjoint : balancedResidualControlᴴ = balancedResidualControl := by
  have h : balancedResidualControlᴴ = balancedControlRatᵀ.map (Rat.castHom ℂ) := by
    ext p q
    simp [balancedResidualControl, Matrix.conjTranspose_apply, Matrix.transpose_apply]
  rw [h, balancedControlRat_transpose]
  rfl

private theorem balancedControl_unitary : balancedResidualControlᴴ * balancedResidualControl = 1 := by
  rw [balancedControl_adjoint, balancedResidualControl, ← Matrix.map_mul, balancedControlRat_square,
    Matrix.map_one _ (map_zero _) (map_one _)]

private def ratUnitPullback (a b : Qubit) : RatSite :=
  balancedControlRatᵀ *
    ((Matrix.single a b (1 : ℚ)) ⊗ₖ (1 : Matrix ControlLabel ControlLabel ℚ)) *
    balancedControlRat

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem ratUnitPullback_test :
    ∀ (a b : Qubit) (i j : ControlLabel), i ≠ j →
      ratUnitPullback a b (0,i) (1,j) = 0 ∧
      ratUnitPullback a b (1,i) (0,j) = 0 ∧
      ratUnitPullback a b (1,i) (1,j) = -ratUnitPullback a b (0,i) (0,j) := by
  decide +kernel

private theorem rational_pullback_entry (G : RatSite) (a b u v : Qubit) (i j : ControlLabel) :
    activeHeisenbergBlock (G.map (Rat.castHom ℂ)) (matUnit a b) u v i j =
      ((Gᵀ * ((Matrix.single a b (1 : ℚ)) ⊗ₖ (1 : Matrix ControlLabel ControlLabel ℚ)) * G)
        (u,i) (v,j) : ℂ) := by
  have hSingle :
      (Matrix.single a b (1 : ℚ)).map (Rat.castHom ℂ) = matUnit a b := by
    ext i j
    by_cases h : a = i ∧ b = j <;> simp [matUnit, eq_comm, h]
  have hTensor :
      (((Matrix.single a b (1 : ℚ)) ⊗ₖ (1 : Matrix ControlLabel ControlLabel ℚ))).map
        (Rat.castHom ℂ) = matUnit a b ⊗ₖ (1 : CMatrix ControlLabel ControlLabel) := by
    ext ⟨p,k⟩ ⟨q,l⟩
    have he := congrFun (congrFun hSingle p) q
    simp only [Matrix.map_apply, Matrix.kroneckerMap_apply, map_mul] at he ⊢
    rw [he]
    by_cases h : k = l <;> simp [Matrix.one_apply,h]
  have hAdj : (G.map (Rat.castHom ℂ))ᴴ = Gᵀ.map (Rat.castHom ℂ) := by
    ext x y
    simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  have he :
      (Gᵀ * ((Matrix.single a b (1 : ℚ)) ⊗ₖ (1 : Matrix ControlLabel ControlLabel ℚ)) * G).map
        (Rat.castHom ℂ) =
        (G.map (Rat.castHom ℂ))ᴴ * (matUnit a b ⊗ₖ (1 : CMatrix ControlLabel ControlLabel)) *
          G.map (Rat.castHom ℂ) := by
    rw [Matrix.map_mul, Matrix.map_mul, hTensor, hAdj]
  exact (congrFun (congrFun he (u,i)) (v,j)).symm

private theorem ratUnitPullback_entry (a b u v : Qubit) (i j : ControlLabel) :
    activeHeisenbergBlock balancedResidualControl (matUnit a b) u v i j =
      (ratUnitPullback a b (u,i) (v,j) : ℂ) := by
  exact rational_pullback_entry balancedControlRat a b u v i j

private theorem balanced_of_matrix_units (G : SiteGate ControlBus) (i j : ControlLabel)
    (hu : ∀ a b : Qubit,
      activeHeisenbergBlock G (matUnit a b) 0 1 i j = 0 ∧
      activeHeisenbergBlock G (matUnit a b) 1 0 i j = 0 ∧
      activeHeisenbergBlock G (matUnit a b) 1 1 i j =
        -activeHeisenbergBlock G (matUnit a b) 0 0 i j)
    (O : QMat) :
    activeHeisenbergBlock G O 0 1 i j = 0 ∧
    activeHeisenbergBlock G O 1 0 i j = 0 ∧
    activeHeisenbergBlock G O 1 1 i j =
      -activeHeisenbergBlock G O 0 0 i j := by
  let L (u v : Qubit) : QMat →ₗ[ℂ] ℂ :=
    (LinearMap.proj (v,j)).comp ((LinearMap.proj (u,i)).comp (observablePullback G))
  have hzero (u v : Qubit) (h : ∀ a b, L u v (matUnit a b) = 0) :
      L u v O = 0 := by
    rw [qmat_eq_sum_units O]
    simp [h]
  refine ⟨hzero 0 1 (fun a b => (hu a b).1), hzero 1 0 (fun a b => (hu a b).2.1), ?_⟩
  change L 1 1 O = -L 0 0 O
  rw [qmat_eq_sum_units O]
  have hDiag (a b : Qubit) : L 1 1 (matUnit a b) = -L 0 0 (matUnit a b) := (hu a b).2.2
  simp [hDiag]
  ring

private theorem balancedControl_test (O : QMat) (i j : ControlLabel) (hij : i ≠ j) :
    activeHeisenbergBlock balancedResidualControl O 0 1 i j = 0 ∧
    activeHeisenbergBlock balancedResidualControl O 1 0 i j = 0 ∧
    activeHeisenbergBlock balancedResidualControl O 1 1 i j =
      -activeHeisenbergBlock balancedResidualControl O 0 0 i j := by
  apply balanced_of_matrix_units
  intro a b
  obtain ⟨h₀,h₁,hD⟩ := ratUnitPullback_test a b i j hij
  simp only [ratUnitPullback_entry, h₀,h₁,hD,Rat.cast_zero,Rat.cast_neg,and_self]

private theorem framed_transfer_support (e : Qubit ↪ ControlLabel)
    (g : SiteGate ControlBus) (h : FramedPhaseTransferOn e g)
    (q b : Qubit) (k : ControlLabel) (hk : k ∉ Set.range e) (p : Qubit) :
    g (p,k) (q,e b) = 0 := by
  obtain ⟨V,U,s,z,_,_,_,hs,rfl⟩ := h
  unfold PhaseTransferOn at hs
  have h0 (r t : Qubit) : s (r,k) (t,e b) = 0 := by
    rw [hs]
    exact if_neg (fun he => hk ⟨t,he.2.symm⟩)
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, h0]

/-- The opposite-sign residual alone permits an involution whose
one input label has three distinct physical destinations. Its columns
on that label cannot be those of a framed phase transfer on any pair.
This statement uses the one-site matrix premises. -/
theorem exists_balanced_offlabel_involution_without_pair_transfer :
    ∃ g : SiteGate ControlBus, gᴴ = g ∧ gᴴ * g = 1 ∧
      (∀ (O : QMat) (u v : Qubit) (i j : ControlLabel), i.1 ≠ j.1 →
        activeHeisenbergBlock g O u v i j = 0) ∧
      (∀ (O : QMat) (i j : ControlLabel), i ≠ j →
        activeHeisenbergBlock g O 0 1 i j = 0 ∧
        activeHeisenbergBlock g O 1 0 i j = 0 ∧
        activeHeisenbergBlock g O 1 1 i j = -activeHeisenbergBlock g O 0 0 i j) ∧
      (∃ i j k : ControlLabel, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        (∃ p q, g (p,i) (q,i) ≠ 0) ∧
        (∃ p q, g (p,j) (q,i) ≠ 0) ∧
        (∃ p q, g (p,k) (q,i) ≠ 0) ∧
        (∀ e : Qubit ↪ ControlLabel, i ∈ Set.range e → ¬ FramedPhaseTransferOn e g)) := by
  refine ⟨balancedResidualControl, balancedControl_adjoint, balancedControl_unitary, ?_,
    balancedControl_test, ?_⟩
  · intro O u v i j hij
    have hOrder (p q : ControlIndex) (h : p.2.1 ≠ q.2.1) : balancedResidualControl p q = 0 := by
      simp [balancedResidualControl, balancedControlRat, h]
    change (∑ x : ControlIndex,
        (∑ y : ControlIndex, star (balancedResidualControl y (u,i)) *
          (O y.1 x.1 * (1 : CMatrix ControlLabel ControlLabel) y.2 x.2)) *
          balancedResidualControl x (v,j)) = 0
    apply Finset.sum_eq_zero
    intro x _
    rw [Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro y _
    by_cases h : y.2 = x.2
    · by_cases hy : y.2.1 = i.1
      · have hx : x.2.1 ≠ j.1 := fun hn => hij (hy.symm.trans ((congrArg Prod.fst h).trans hn))
        rw [hOrder x (v,j) hx,mul_zero]
      · rw [hOrder y (u,i) hy,star_zero,zero_mul,zero_mul]
    · rw [Matrix.one_apply_ne h, mul_zero, mul_zero, zero_mul]
  · let i : ControlLabel := (0,0,0)
    let j : ControlLabel := (0,1,0)
    let k : ControlLabel := (0,1,1)
    have h₀ : balancedResidualControl (0,i) (0,i) ≠ 0 := by
      norm_num [balancedResidualControl, balancedControlRat, i]
    have h₁ : balancedResidualControl (0,j) (1,i) ≠ 0 := by
      norm_num [balancedResidualControl, balancedControlRat, auxReflection, i, j]
    have h₂ : balancedResidualControl (0,k) (1,i) ≠ 0 := by
      norm_num [balancedResidualControl, balancedControlRat, auxReflection, i, k]
    refine ⟨i,j,k,by decide,by decide,by decide,⟨0,0,h₀⟩,⟨0,1,h₁⟩,⟨0,1,h₂⟩,?_⟩
    rintro e ⟨b,hb⟩ he
    have hrj : j ∈ Set.range e := by
      by_contra hn
      exact h₁ (hb ▸ framed_transfer_support e balancedResidualControl he 1 b j hn 0)
    have hrk : k ∈ Set.range e := by
      by_contra hn
      exact h₂ (hb ▸ framed_transfer_support e balancedResidualControl he 1 b k hn 0)
    obtain ⟨c,hc⟩ := hrj
    obtain ⟨d,hd⟩ := hrk
    fin_cases b <;> fin_cases c <;> fin_cases d <;>
      first | exact (by decide : i ≠ j) (hb.symm.trans hc)
            | exact (by decide : i ≠ k) (hb.symm.trans hd)
            | exact (by decide : j ≠ k) (hc.symm.trans hd)

/-- A same-order population test detects the additional destinations
of the balanced control. Its coefficient is nonzero whenever the
second active input population is nonzero. -/
theorem balancedResidualControl_population (ω : CMatrix Path Path) :
    compressedEffect ω (localLiftB balancedResidualControl) (0,1,0) (0,0,0) (0,0,1) =
      (12/25 : ℂ) * partialTraceLeftQ ω 1 1 := by
  rw [siteB_population_entry]
  norm_num [Fin.sum_univ_two,balancedResidualControl,balancedControlRat,auxReflection]
  ring

/-- The balanced matrix control fails the strict cross-phase
population test when the second active input population is occupied. -/
theorem ctx_balancedResidualControl_excluded_of_cross_phase
    (ctx : QuantumContext ControlBus) (H : CMatrix ControlLabel ControlLabel)
    (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y : ControlLabel) (hxy : x.1 ≠ y.1) (he : H x y ≠ 0)
    (hOcc : partialTraceLeftQ ctx.ω.matrix 1 1 ≠ 0) :
    localLiftB balancedResidualControl ∉ ctx.G := by
  intro hg
  have hz := ctx_population_diagonal_of_cross_phase_and_order_routing ctx H hH hd hk
    x y hxy he _ hg Prod.fst
    (fun p q h => by
      rw [HeadlineShadowGQFTExclusion.localLiftB_apply]
      have h0 : balancedResidualControl (p.1.2,p.2) (q.1.2,q.2) = 0 := by
        simp [balancedResidualControl,balancedControlRat,h]
      rw [h0,mul_zero])
    (0,1,0) (0,0,0) (0,0,1) (by decide)
  rw [balancedResidualControl_population] at hz
  exact hOcc ((mul_eq_zero.mp hz).resolve_left (by norm_num))

private def rotatedSwapRat : RatSite := fun p q =>
  if p.2.1 = q.2.1 ∧ p.1 = q.2.2.1 then
    (if q.1 = 1 ∧ q.2.2.1 = 1 then -1 else 1) *
      (if p.2.2.1 = q.1 ∧ p.2.2.2 = q.2.2.2 then 3/5
        else if p.2.2.1 ≠ q.1 ∧ p.2.2.2 ≠ q.2.2.2 then
          (if p.2.2.1 = 0 then -4/5 else 4/5)
        else 0)
  else 0

/-- Signed swap followed by two mediator rotations, within each
physical order. The rotations mix each mediator bit pair with its complement. -/
def balancedRotatedSwap : SiteGate ControlBus := rotatedSwapRat.map (Rat.castHom ℂ)

private theorem rotatedSwapAdj : balancedRotatedSwapᴴ = rotatedSwapRatᵀ.map (Rat.castHom ℂ) := by
  ext p q
  simp [balancedRotatedSwap,Matrix.conjTranspose_apply,Matrix.transpose_apply]

set_option maxRecDepth 8192 in
private theorem rotatedSwapUnitary : balancedRotatedSwapᴴ * balancedRotatedSwap = 1 := by
  have h : rotatedSwapRatᵀ * rotatedSwapRat = 1 :=
    Matrix.ext (show ∀ i j : ControlIndex,
      (rotatedSwapRatᵀ * rotatedSwapRat) i j = (1 : RatSite) i j by decide +kernel)
  rw [rotatedSwapAdj,balancedRotatedSwap,← Matrix.map_mul,h,Matrix.map_one _ (map_zero _) (map_one _)]

private def rotatedPullbackRat (a b : Qubit) : RatSite :=
  rotatedSwapRatᵀ * ((Matrix.single a b (1 : ℚ)) ⊗ₖ (1 : Matrix ControlLabel ControlLabel ℚ)) *
    rotatedSwapRat

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem rotatedPullback_test :
    ∀ (a b : Qubit) (i j : ControlLabel), i ≠ j →
      rotatedPullbackRat a b (0,i) (1,j) = 0 ∧
      rotatedPullbackRat a b (1,i) (0,j) = 0 ∧
      rotatedPullbackRat a b (1,i) (1,j) = -rotatedPullbackRat a b (0,i) (0,j) := by
  decide +kernel

private theorem rotatedSwapBalanced (O : QMat) (i j : ControlLabel) (hij : i ≠ j) :
    activeHeisenbergBlock balancedRotatedSwap O 0 1 i j = 0 ∧
    activeHeisenbergBlock balancedRotatedSwap O 1 0 i j = 0 ∧
    activeHeisenbergBlock balancedRotatedSwap O 1 1 i j =
      -activeHeisenbergBlock balancedRotatedSwap O 0 0 i j := by
  apply balanced_of_matrix_units
  intro a b
  obtain ⟨h₀,h₁,hD⟩ := rotatedPullback_test a b i j hij
  have h (u v : Qubit) : activeHeisenbergBlock balancedRotatedSwap (matUnit a b) u v i j =
      (rotatedPullbackRat a b (u,i) (v,j) : ℂ) :=
    rational_pullback_entry rotatedSwapRat a b u v i j
  simp only [h,h₀,h₁,hD,Rat.cast_zero,Rat.cast_neg,and_self]

set_option maxRecDepth 8192 in
private theorem rotatedSwap_popRat :
    ∀ (r a : Qubit) (k i j : ControlLabel), i ≠ j →
      rotatedSwapRat (r,k) (a,i) * rotatedSwapRat (r,k) (a,j) = 0 := by
  decide +kernel

/-- The forward population shadow of the rotated signed swap is
diagonal for every preparation with diagonal active marginal. The
two active input populations are each tested separately. -/
theorem balancedRotatedSwap_population_diagonal (ω : CMatrix Path Path)
    (hω : ∀ a b : Qubit, a ≠ b → partialTraceLeftQ ω a b = 0) :
    ∀ k i j : ControlLabel, i ≠ j →
      compressedEffect ω (localLiftB balancedRotatedSwap) k i j = 0 := by
  intro k i j hij
  rw [siteB_population_entry]
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  by_cases hab : a = b
  · subst b
    have hz (r : Qubit) : star (balancedRotatedSwap (r,k) (a,i)) *
        balancedRotatedSwap (r,k) (a,j) = 0 := by
      simp only [balancedRotatedSwap,Matrix.map_apply]
      have hs (x : ℚ) : star ((Rat.castHom ℂ) x) = (Rat.castHom ℂ) x := by simp
      rw [hs,← map_mul,rotatedSwap_popRat r a k i j hij,map_zero]
    rw [Finset.sum_eq_zero (fun r _ => hz r),mul_zero]
  · simp [hω a b hab]

/-- A positive diagonal active marginal leaves a nonzero population in
the adjoint test, although the forward populations are diagonal. -/
theorem balancedRotatedSwap_adjoint_population (ω : CMatrix Path Path) (a : Qubit) :
    compressedEffect ω (localLiftB balancedRotatedSwapᴴ) (a,0,0) (a,0,0) (a,1,1) =
      (12/25 : ℂ) * partialTraceLeftQ ω 0 0 := by
  rw [siteB_population_entry,rotatedSwapAdj]
  fin_cases a <;> norm_num [Fin.sum_univ_two,rotatedSwapRat,Matrix.transpose_apply] <;> ring

/-- The rotated signed swap is excluded by the admitted adjoint test
for every strict phase with occupied active input zero. The control
has the same nonzero inverse population in both orders, so either
order can be tested against a phase edge outside that order. -/
theorem ctx_balancedRotatedSwap_excluded_by_adjoint_population
    (ctx : QuantumContext ControlBus) (H : CMatrix ControlLabel ControlLabel)
    (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y : ControlLabel) (he : H x y ≠ 0)
    (hOcc : partialTraceLeftQ ctx.ω.matrix 0 0 ≠ 0) :
    localLiftB balancedRotatedSwap ∉ ctx.G := by
  intro hg
  let W := localLiftB balancedRotatedSwapᴴ
  have hW : W ∈ ctx.G := by
    dsimp only [W]
    rw [← HeadlineShadowGQFTExclusion.localLiftB_conjTranspose]
    exact ctx.hG_adj _ hg
  let a : Qubit := 1 - x.1
  have hax : a ≠ x.1 := by
    dsimp only [a]
    generalize x.1 = z
    fin_cases z <;> decide
  let k : ControlLabel := (a,0,0)
  have hBlock : matterBlock W k x = 0 := by
    ext ⟨r,s⟩ ⟨u,v⟩
    change localLiftB balancedRotatedSwapᴴ ((r,s),k) ((u,v),x) = 0
    rw [HeadlineShadowGQFTExclusion.localLiftB_apply,rotatedSwapAdj]
    have hz : (rotatedSwapRatᵀ.map (Rat.castHom ℂ)) (s,k) (v,x) = 0 := by
      simp [rotatedSwapRat, Matrix.transpose_apply, k, Ne.symm hax]
    rw [hz,mul_zero]
  have hEdge : compressedEffect ctx.ω.matrix W k x y = 0 := by
    have mid : (compressedEffect ctx.ω.matrix W k * Matrix.single y x 1).trace = 0 := by
      rw [compressedEffect_trace_eq_diag_sum]
      change (matterBlock (W * (ctx.ω.matrix ⊗ₖ Matrix.single y x 1) * Wᴴ) k k).trace = 0
      rw [matterBlock_single_conjugation,hBlock,Matrix.conjTranspose_zero,Matrix.mul_zero,Matrix.trace_zero]
    simpa [Matrix.trace_mul_single] using mid
  obtain ⟨d,c,hc⟩ := compressedEffect_in_L_real ctx H hH hd (phase_ne_zero_of_entry he) hk W hW k
  have hxy : x ≠ y := fun h => he (h ▸ hd y)
  have hcz : (c : ℂ) = 0 := by
    rw [hc] at hEdge
    simp only [Matrix.add_apply,Matrix.diagonal_apply_ne _ hxy,zero_add,Matrix.smul_apply,
      smul_eq_mul] at hEdge
    exact (mul_eq_zero.mp hEdge).resolve_right he
  have hz : compressedEffect ctx.ω.matrix W k (a,0,0) (a,1,1) = 0 := by
    simp [hc,hcz]
  rw [balancedRotatedSwap_adjoint_population] at hz
  exact hOcc ((mul_eq_zero.mp hz).resolve_left (by norm_num))

/-- The balanced off-label matrix test and every forward population
test with diagonal active marginal allow four physical destinations
from one input label, even for an order-preserving unitary. -/
theorem exists_balanced_four_destination_gate_with_diagonal_populations :
    ∃ g : SiteGate ControlBus, gᴴ * g = 1 ∧
      (∀ p q : ControlIndex, p.2.1 ≠ q.2.1 → g p q = 0) ∧
      (∀ (O : QMat) (i j : ControlLabel), i ≠ j →
        activeHeisenbergBlock g O 0 1 i j = 0 ∧ activeHeisenbergBlock g O 1 0 i j = 0 ∧
        activeHeisenbergBlock g O 1 1 i j = -activeHeisenbergBlock g O 0 0 i j) ∧
      (∀ (ω : CMatrix Path Path), (∀ a b : Qubit, a ≠ b → partialTraceLeftQ ω a b = 0) →
        ∀ k i j : ControlLabel, i ≠ j → compressedEffect ω (localLiftB g) k i j = 0) ∧
      (∀ i : ControlLabel, i.1 = 0 → ∃ a : Qubit, g (0,i) (a,(0,0,0)) ≠ 0) := by
  refine ⟨balancedRotatedSwap,rotatedSwapUnitary,?_,rotatedSwapBalanced,
    balancedRotatedSwap_population_diagonal,?_⟩
  · intro p q hpq
    simp [balancedRotatedSwap,rotatedSwapRat,hpq]
  · rintro ⟨a,b,c⟩ ha
    change a = 0 at ha
    subst a
    fin_cases b <;> fin_cases c
    · exact ⟨0, by norm_num [balancedRotatedSwap,rotatedSwapRat]⟩
    · exact ⟨1, by norm_num [balancedRotatedSwap,rotatedSwapRat]⟩
    · exact ⟨1, by norm_num [balancedRotatedSwap,rotatedSwapRat]⟩
    · exact ⟨0, by norm_num [balancedRotatedSwap,rotatedSwapRat]⟩


/-- The matching on the two auxiliary labels at each fixed order and first bus bit. -/
def balancedControlMatching : CMatrix ControlLabel ControlLabel :=
  fun i j => if i.1 = j.1 ∧ i.2.1 = j.2.1 ∧ i.2.2 ≠ j.2.2 then 1 else 0

private theorem balancedControl_forbidden_population_term :
    ∀ (r a : Qubit) (k i j : ControlLabel), i ≠ j →
      ¬ (i.1 = j.1 ∧ i.2.1 = j.2.1 ∧ i.2.2 ≠ j.2.2) →
      balancedControlRat (r,k) (a,i) * balancedControlRat (r,k) (a,j) = 0 := by
  decide +kernel

private theorem balancedControl_matching_populations (ω : CMatrix Path Path)
    (hDiag : ∀ a b : Qubit, a ≠ b → partialTraceLeftQ ω a b = 0)
    (k i j : ControlLabel) (hne : i ≠ j) (hH : balancedControlMatching i j = 0) :
    compressedEffect ω (localLiftB balancedResidualControl) k i j = 0 := by
  have hMatch : ¬ (i.1 = j.1 ∧ i.2.1 = j.2.1 ∧ i.2.2 ≠ j.2.2) := by
    intro h
    simp [balancedControlMatching,h] at hH
  rw [siteB_population_entry]
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  by_cases he : a = b
  · subst b
    apply mul_eq_zero.mpr
    right
    apply Finset.sum_eq_zero
    intro r _
    have h := congrArg (Rat.castHom ℂ) (balancedControl_forbidden_population_term r a k i j hne hMatch)
    simpa [balancedResidualControl,Complex.star_def] using h
  · simp [hDiag a b he]

/-- All four forbidden-unit tests allow the three destinations of the
balanced involution on a matching support. This tests both orientations
on every source with diagonal active marginal. -/
theorem balancedResidualControl_passes_four_forbidden_tests
    (ω : CMatrix Path Path) (hDiag : ∀ a b : Qubit, a ≠ b → partialTraceLeftQ ω a b = 0) :
    balancedResidualControlᴴ * balancedResidualControl = 1 ∧
    (∀ W ∈ ({balancedResidualControl, balancedResidualControlᴴ} : Set (SiteGate ControlBus)),
      (∀ (O : QMat) (i j : ControlLabel), i ≠ j → balancedControlMatching i j = 0 →
        activeHeisenbergBlock W O 0 1 i j = 0 ∧
        activeHeisenbergBlock W O 1 0 i j = 0 ∧
        activeHeisenbergBlock W O 1 1 i j = -activeHeisenbergBlock W O 0 0 i j) ∧
      (∀ k i j : ControlLabel, i ≠ j → balancedControlMatching i j = 0 →
        compressedEffect ω (localLiftB W) k i j = 0)) ∧
    (∃ i j k : ControlLabel, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (∃ p q, balancedResidualControl (p,i) (q,i) ≠ 0) ∧
      (∃ p q, balancedResidualControl (p,j) (q,i) ≠ 0) ∧
      (∃ p q, balancedResidualControl (p,k) (q,i) ≠ 0)) := by
  refine ⟨balancedControl_unitary,?_,?_⟩
  · intro W hW
    rw [balancedControl_adjoint] at hW
    have h : W = balancedResidualControl := by simpa using hW
    subst W
    exact ⟨fun O i j ne _ => balancedControl_test O i j ne, balancedControl_matching_populations ω hDiag⟩
  · refine ⟨(0,0,0),(0,1,0),(0,1,1),by decide,by decide,by decide,
      ⟨0,0,?_⟩,⟨0,1,?_⟩,⟨0,1,?_⟩⟩ <;>
      norm_num [balancedResidualControl,balancedControlRat,auxReflection]

/-- The three-destination input column of the matching control
also fails the factored-unitary-column alternative. -/
theorem balancedResidualControl_three_destination_not_factored :
    ¬ ∃ (A : QMat) (z : ControlLabel → ℂ), Aᴴ * A = 1 ∧
      ∀ p q k, balancedResidualControl (p,k) (q,(0,0,0)) = z k * A p q := by
  rintro ⟨A,z,hU,h⟩
  have hn : z (0,0,0) ≠ 0 := by
    intro he
    have hz := h 0 0 (0,0,0)
    norm_num [balancedResidualControl,balancedControlRat,he] at hz
  have hz (p : Qubit) : A p 1 = 0 := by
    have hp : balancedResidualControl (p,(0,0,0)) (1,(0,0,0)) = 0 := by
      simp [balancedResidualControl,balancedControlRat]
    exact (mul_eq_zero.mp ((h p 1 (0,0,0)).symm.trans hp)).resolve_left hn
  have he := congrFun (congrFun hU (1 : Qubit)) (1 : Qubit)
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,hz] at he

/-- The three-destination involution fails the common phase coefficient
test for any nonzero strict phase: an output in the opposite physical
order has zero coefficient on a given visible edge, but it has a
nonzero off-label population within its own order. -/
theorem ctx_balancedResidualControl_excluded_of_visible_phase
    (ctx : QuantumContext ControlBus) (H : CMatrix ControlLabel ControlLabel)
    (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y : ControlLabel) (he : H x y ≠ 0)
    (hOcc : partialTraceLeftQ ctx.ω.matrix 1 1 ≠ 0) :
    localLiftB balancedResidualControl ∉ ctx.G := by
  intro hg
  let a : Qubit := 1 - x.1
  have hax : a ≠ x.1 := by
    dsimp only [a]
    generalize x.1 = z
    fin_cases z <;> decide
  obtain ⟨d,c,hc⟩ := compressedEffect_in_L_real ctx H hH hd
    (phase_ne_zero_of_entry he) hk _ hg (a,1,0)
  have hZero (r b : Qubit) : balancedResidualControl (r,(a,1,0)) (b,x) = 0 := by
    simp [balancedResidualControl,balancedControlRat,hax]
  have hz : compressedEffect ctx.ω.matrix (localLiftB balancedResidualControl)
      (a,1,0) x y = 0 := by
    rw [siteB_population_entry]
    simp [hZero]
  have hxy : x ≠ y := fun h => he (h ▸ hd y)
  rw [hc] at hz
  simp only [Matrix.add_apply,Matrix.diagonal_apply_ne _ hxy,zero_add,Matrix.smul_apply,
    smul_eq_mul] at hz
  have hc0 := (mul_eq_zero.mp hz).resolve_right he
  have hTest : compressedEffect ctx.ω.matrix (localLiftB balancedResidualControl)
      (a,1,0) (a,0,0) (a,0,1) = (12/25 : ℂ) * partialTraceLeftQ ctx.ω.matrix 1 1 := by
    rw [siteB_population_entry]
    norm_num [Fin.sum_univ_two,balancedResidualControl,balancedControlRat,auxReflection]
    ring
  rw [hc] at hTest
  have hne : ((a,0,0) : ControlLabel) ≠ (a,0,1) := by simp
  have hm : (12/25 : ℂ) * partialTraceLeftQ ctx.ω.matrix 1 1 = 0 := by
    simpa [hc0,Matrix.diagonal_apply_ne _ hne] using hTest.symm
  exact hOcc ((mul_eq_zero.mp hm).resolve_left (by norm_num))

end BalancedResidual

section MixedWord

private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)

private theorem forbidden_single_kernel
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i j : Label B) (hij : i ≠ j) (he : H j i = 0) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single i j 1) :=
  (hk _).mpr ⟨fun k => Matrix.single_apply_of_ne _ _ _ _ _
    (fun h => hij (h.1.trans h.2.symm)), by simp [Matrix.trace_mul_single,he]⟩

private theorem factored_columns_zero_of_matter_readout
    (ctx : QuantumContext B) (g h : SiteGate B) (i j : Label B)
    (hRead : ∀ n, nativeMatterReadout (localLiftB h * localLiftA g)
      (clockedMatter ctx i.1 j.1 n) (Matrix.single i j 1) = 0)
    (hFull : matterClockSliceSubspace ctx i.1 j.1 = ⊤)
    (A C : QMat) (hA : Aᴴ * A = 1) (hC : Cᴴ * C = 1)
    (u v : Label B → ℂ)
    (hu : ∀ a b k, g (a,k) (b,i) = u k * A a b)
    (hv : ∀ a b k, g (a,k) (b,j) = v k * C a b) (O : QMat) :
    let U k : QMat := ∑ t, u t • (fun a b => h (a,k) (b,t))
    let V k : QMat := ∑ t, v t • (fun a b => h (a,k) (b,t))
    ∑ k, (V k)ᴴ * O * U k = 0 := by
  intro U V
  let K := ∑ k, (V k)ᴴ * O * U k
  apply clockSlicePairing_injective_at_zero ctx i.1 j.1 hFull K
  intro n
  let ω := clockedMatter ctx i.1 j.1 n
  have hAnn := hRead n
  rw [nativeMatterReadout_single] at hAnn
  simp_rw [two_letter_factored_column g h i _ A u hu,
    two_letter_factored_column g h j _ C v hv] at hAnn
  change (∑ k, (A ⊗ₖ U k) * ω * (C ⊗ₖ V k)ᴴ) = 0 at hAnn
  have hTrace (P : QMat) : (clockSlicePairing ω K * P).trace = 0 := by
    let Q := C * P * Aᴴ
    have hQ : Cᴴ * Q * A = P := by
      calc
        _ = (Cᴴ * C) * P * (Aᴴ * A) := by simp only [Q, Matrix.mul_assoc]
        _ = _ := by rw [hC,hA,Matrix.one_mul,Matrix.mul_one]
    have h := congrArg (fun M : CMatrix Path Path => ((Q ⊗ₖ O) * M).trace) hAnn
    simp only [Matrix.mul_sum, Matrix.trace_sum, trace_pair_columns, hQ,
      Matrix.mul_zero, Matrix.trace_zero] at h
    rw [show (clockSlicePairing ω K * P).trace =
      ∑ k, (ω * (P ⊗ₖ ((V k)ᴴ * O * U k))).trace from trace_pair_tensor_sum ω P _]
    exact h
  ext x y
  simpa [Matrix.trace_mul_single] using hTrace (Matrix.single y x 1)

/-- Full Site-B slices make the mixed-word test uncontracted when the
two tested Site-A columns factor between matter and the mediator.
The input pair is any forbidden unit, in any order rectangle. -/
theorem ctx_two_letter_forbidden_factored_columns_zero
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g h : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (i j : Label B) (hij : i ≠ j) (he : H j i = 0)
    (hFull : matterClockSliceSubspace ctx i.1 j.1 = ⊤)
    (A C : QMat) (hA : Aᴴ * A = 1) (hC : Cᴴ * C = 1)
    (u v : Label B → ℂ)
    (hu : ∀ a b k, g (a,k) (b,i) = u k * A a b)
    (hv : ∀ a b k, g (a,k) (b,j) = v k * C a b) (O : QMat) :
    let U k : QMat := ∑ t, u t • (fun a b => h (a,k) (b,t))
    let V k : QMat := ∑ t, v t • (fun a b => h (a,k) (b,t))
    ∑ k, (V k)ᴴ * O * U k = 0 := by
  apply factored_columns_zero_of_matter_readout ctx g h i j _ hFull A C hA hC u v hu hv O
  intro n
  let W := localLiftB h * localLiftA g
  let X : BusMat B := Matrix.single i j 1
  have hSupp (r s : Label B) (hX : X r s ≠ 0) : r.1 = i.1 ∧ s.1 = j.1 := by
    by_cases h : i = r ∧ j = s
    · exact ⟨congrArg Prod.fst h.1.symm,congrArg Prod.fst h.2.symm⟩
    · exact (hX (Matrix.single_apply_of_ne _ _ _ _ _ h)).elim
  have hAnn := ctx_clock_right_supported_annihilation ctx W (ctx.hG_mul _ hh _ hg) X
    (forbidden_single_kernel ctx H hk i j hij he) i.1 j.1 hSupp n
  exact hAnn

/-- The full site's conclusion is a controlled matter unitary followed
by a mediator unitary. This is the factorization furnished by the full
rectangles and paired cross-order rank test. -/
theorem ctx_full_siteB_gate_factorization
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (hr : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx))
    (x y : Label B) (hxy : x.1 ≠ y.1) (he : H x y ≠ 0)
    (h : SiteGate B) (hh : localLiftB h ∈ ctx.G) :
    ∃ (V : BusMat B) (U : Label B → QMat),
      (Vᴴ * V = 1 ∧ V * Vᴴ = 1) ∧
      (∀ i, (U i)ᴴ * U i = 1 ∧ U i * (U i)ᴴ = 1) ∧
      h = ((1 : QMat) ⊗ₖ V) * diagControlledA U := by
  have hU := activeUnitary_of_admitted_lift ctx h (Or.inr hh)
  exact diagonal_orbit_factorization h ⟨hU,mul_eq_one_comm.mp hU⟩
    (ctx_siteB_diagonal_of_cross_edge_and_paired_rank_seven ctx H hH hd hk hFull hr x y hxy he h hh)

/-- On two common destinations of factored columns, the controlled part of a
Site-B gate with a mediator unitary must use proportional local unitaries.
The opposite path weights are the two terms of the column-orthogonality
relation, and both are tested against the full Site-B clock slice. -/
theorem ctx_mixed_word_relative_siteB_scalar_on_factored_pair_with_mediator
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (UB : Label B → QMat) (hB : ∀ k, (UB k)ᴴ * UB k = 1)
    (M : BusMat B) (hM : Mᴴ * M = 1)
    (hh : localLiftB (((1 : QMat) ⊗ₖ M) * diagControlledA UB) ∈ ctx.G)
    (i j : Label B) (hij : i ≠ j) (he : H j i = 0)
    (hFull : matterClockSliceSubspace ctx i.1 j.1 = ⊤)
    (A C : QMat) (hA : Aᴴ * A = 1) (hC : Cᴴ * C = 1)
    (u v : Label B → ℂ)
    (hu : ∀ a b k, g (a,k) (b,i) = u k * A a b)
    (hv : ∀ a b k, g (a,k) (b,j) = v k * C a b)
    (k l : Label B) (hkl : k ≠ l)
    (hSupport : ∀ t, t ≠ k → t ≠ l → star (v t) * u t = 0)
    (hOrth : star (v k) * u k + star (v l) * u l = 0)
    (hne : star (v k) * u k ≠ 0) :
    ∃ μ : ℂ, UB k = μ • UB l := by
  have readout (n : ℕ) :
      nativeMatterReadout (localLiftB (diagControlledA UB) * localLiftA g)
        (clockedMatter ctx i.1 j.1 n) (Matrix.single i j 1) = 0 := by
    let h := ((1 : QMat) ⊗ₖ M) * diagControlledA UB
    let W := localLiftB h * localLiftA g
    let X : BusMat B := Matrix.single i j 1
    let ω := clockedMatter ctx i.1 j.1 n
    have hSupp (r s : Label B) (hX : X r s ≠ 0) : r.1 = i.1 ∧ s.1 = j.1 := by
      by_cases e : i = r ∧ j = s
      · exact ⟨congrArg Prod.fst e.1.symm,congrArg Prod.fst e.2.symm⟩
      · exact (hX (Matrix.single_apply_of_ne _ _ _ _ _ e)).elim
    have hAnn := ctx_clock_right_supported_annihilation ctx W (ctx.hG_mul _ hh _ hg) X
      (forbidden_single_kernel ctx H hk i j hij he) i.1 j.1 hSupp n
    let W₀ := localLiftB (diagControlledA UB) * localLiftA g
    let J := (1 : CMatrix Path Path) ⊗ₖ M
    have hW : W = J * W₀ := by
      simp only [W,h,W₀,J, ← HeadlineShadowGQFTExclusion.localLiftB_mul,
        localLiftB_mediator_tensor, Matrix.mul_assoc]
    change nativeMatterReadout W ω X = 0 at hAnn
    have eqn : nativeMatterReadout W ω X = nativeMatterReadout W₀ ω X := by
      rw [hW]
      change partialTraceRight ((J * W₀) * (ω ⊗ₖ X) * (J * W₀)ᴴ) =
        partialTraceRight (W₀ * (ω ⊗ₖ X) * W₀ᴴ)
      rw [Matrix.conjTranspose_mul]
      have h := partialTraceRight_mediator_frame M hM (W₀ * (ω ⊗ₖ X) * W₀ᴴ)
      dsimp only at h
      simpa only [J, Matrix.mul_assoc] using h
    exact eqn.symm.trans hAnn
  have hDiag (w : Label B → ℂ) (r : Label B) :
      (∑ t : Label B, w t • (fun a b => (diagControlledA UB) (a,r) (b,t))) =
        w r • UB r := by
    ext a b
    simp [diagControlledA, Matrix.smul_apply]
  have hAdj (O : QMat) : (UB k)ᴴ * O * UB k = (UB l)ᴴ * O * UB l := by
    have h := factored_columns_zero_of_matter_readout ctx g (diagControlledA UB)
      i j readout hFull A C hA hC u v hu hv O
    dsimp only at h
    simp_rw [hDiag,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul] at h
    rw [← Finset.sum_subset (Finset.subset_univ ({k,l} : Finset (Label B))),Finset.sum_pair hkl] at h
    · have hh : star (v l) * u l = -(star (v k) * u k) := eq_neg_of_add_eq_zero_right hOrth
      rw [hh, neg_smul, ← sub_eq_add_neg, ← smul_sub, smul_eq_zero] at h
      exact sub_eq_zero.mp (h.resolve_left hne)
    · intro t _ ht
      have htn : t ≠ k ∧ t ≠ l := by simpa using ht
      rw [hSupport t htn.1 htn.2,zero_smul]
  let R := UB k * (UB l)ᴴ
  have hComm (O : QMat) : Commute O R := by
    have h := congrArg (fun X : QMat => UB k * X * (UB l)ᴴ) (hAdj O)
    have hk' := mul_eq_one_comm.mp (hB k)
    have hl' := mul_eq_one_comm.mp (hB l)
    change O * (UB k * (UB l)ᴴ) = (UB k * (UB l)ᴴ) * O
    calc
      _ = UB k * ((UB k)ᴴ * O * UB k) * (UB l)ᴴ := by
        simp only [← Matrix.mul_assoc, hk',Matrix.one_mul]
      _ = UB k * ((UB l)ᴴ * O * UB l) * (UB l)ᴴ := h
      _ = _ := by
        simp only [Matrix.mul_assoc, hl',Matrix.mul_one]
  obtain ⟨z,hz⟩ := scalar_commutant_of_full_slices ⊤ rfl R (fun O _ => hComm O)
  refine ⟨z,?_⟩
  have h := congrArg (fun X : QMat => X * UB l) hz
  simpa [R,Matrix.mul_assoc,hB l] using h

/-- On two common destinations of factored columns, a physically
mediator-controlled Site-B gate must use proportional local unitaries.
The opposite path weights are the two terms of the column-orthogonality
relation, and both are tested against the full Site-B clock slice. -/
theorem ctx_mixed_word_relative_siteB_scalar_on_factored_pair
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (UB : Label B → QMat) (hB : ∀ k, (UB k)ᴴ * UB k = 1)
    (hh : localLiftB (diagControlledA UB) ∈ ctx.G)
    (i j : Label B) (hij : i ≠ j) (he : H j i = 0)
    (hFull : matterClockSliceSubspace ctx i.1 j.1 = ⊤)
    (A C : QMat) (hA : Aᴴ * A = 1) (hC : Cᴴ * C = 1)
    (u v : Label B → ℂ)
    (hu : ∀ a b k, g (a,k) (b,i) = u k * A a b)
    (hv : ∀ a b k, g (a,k) (b,j) = v k * C a b)
    (k l : Label B) (hkl : k ≠ l)
    (hSupport : ∀ t, t ≠ k → t ≠ l → star (v t) * u t = 0)
    (hOrth : star (v k) * u k + star (v l) * u l = 0)
    (hne : star (v k) * u k ≠ 0) :
    ∃ μ : ℂ, UB k = μ • UB l := by
  exact ctx_mixed_word_relative_siteB_scalar_on_factored_pair_with_mediator
    ctx H hk g hg UB hB 1 (by simp)
    (by simpa only [Matrix.one_kronecker_one, Matrix.one_mul] using hh)
    i j hij he hFull A C hA hC u v hu hv k l hkl hSupport hOrth hne

/-- Two destinations share an interference test if the contribution
of a forbidden pair of factored input columns is supported on those
destinations, with nonzero opposite weights. -/
def ForbiddenFactoredMixingPair (ctx : QuantumContext B) (H : BusMat B)
    (k l : Label B) : Prop :=
  k ≠ l ∧ ∃ (g : SiteGate B) (i j : Label B) (A C : QMat) (u v : Label B → ℂ),
    localLiftA g ∈ ctx.G ∧ i ≠ j ∧ H j i = 0 ∧ Aᴴ * A = 1 ∧ Cᴴ * C = 1 ∧
    (∀ a b r, g (a,r) (b,i) = u r * A a b) ∧
    (∀ a b r, g (a,r) (b,j) = v r * C a b) ∧
    (∀ t, t ≠ k → t ≠ l → star (v t) * u t = 0) ∧
    star (v k) * u k + star (v l) * u l = 0 ∧ star (v k) * u k ≠ 0

/-- At arbitrary depth, a Site-B alphabet with controlled matter factors and arbitrary mediator unitaries has a
spectator cut on each preserved block whose labels are connected by
the Site-A factored-column tests. The tested Site-A letters can be
any admitted letters. All mediator coherences are included. -/
theorem quantum_strict_b2_sep_of_connected_factored_column_tests_with_mediator
    {S : Type} [Fintype S] [DecidableEq S]
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (block : Label B → S) (word : List (LocalLetter B))
    (hw : ∀ l ∈ word, l.toMatrix ∈ ctx.G) (hT : localCircuit word = ctx.T)
    (hPres : ∀ l ∈ word, ∀ p q : Whole (Label B),
      block p.2 ≠ block q.2 → l.toMatrix p q = 0)
    (hB : ∀ h, LocalLetter.siteB h ∈ word →
      ∃ (M : BusMat B) (U : Label B → QMat), Mᴴ * M = 1 ∧
        (∀ k, (U k)ᴴ * U k = 1) ∧ h = ((1 : QMat) ⊗ₖ M) * diagControlledA U)
    (hConnect : ∀ i j, block i = block j → Relation.ReflTransGen (ForbiddenFactoredMixingPair ctx H) i j)
    (ρ : Density (Label B)) :
    IsPSDProductSum (terminalMatter ctx ρ.matrix) := by
  apply quantum_strict_b2_block_transfer_alphabet_sep ctx H hk block word hw hT hPres _ ρ
  intro c
  right
  left
  intro h hh
  obtain ⟨M,U,hM,hU,rfl⟩ := hB h hh
  have hStep {k l : Label B} (hkl : ForbiddenFactoredMixingPair ctx H k l) :
      ∃ z : ℂ, U k = z • U l := by
    obtain ⟨hne,g,i,j,A,C,u,v,hg,hij,he,hA,hC,hu,hv,hS,hO,hW⟩ := hkl
    exact ctx_mixed_word_relative_siteB_scalar_on_factored_pair_with_mediator ctx H hk g hg U hU
      M hM (hw _ hh) i j hij he (hFull _ _) A C hA hC u v hu hv k l hne hS hO hW
  have hPath {k l : Label B} (hkl : Relation.ReflTransGen (ForbiddenFactoredMixingPair ctx H) k l) :
      ∃ z : ℂ, U k = z • U l := by
    induction hkl with
    | refl => exact ⟨1,(one_smul ℂ (U k)).symm⟩
    | tail _ hstep ih =>
        obtain ⟨z,hz⟩ := ih
        obtain ⟨w,hw⟩ := hStep hstep
        exact ⟨z * w, by rw [hz,hw,smul_smul]⟩
  by_cases hNonempty : Nonempty {i : Label B // block i = c}
  · obtain ⟨j⟩ := hNonempty
    have hScale (i : {i : Label B // block i = c}) : ∃ z : ℂ, U i.val = z • U j.val :=
      hPath (hConnect i.val j.val (i.property.trans j.property.symm))
    choose z hz using hScale
    refine ⟨U j.val, fun i k => M i.val k.val * z k,?_⟩
    ext ⟨a,i⟩ ⟨b,k⟩
    change ((((1 : QMat) ⊗ₖ M) * diagControlledA U) (a,i.val) (b,k.val)) =
      U j.val a b * (M i.val k.val * z k)
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, diagControlledA, ite_mul, one_mul,
      zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [show U k.val a b = z k * U j.val a b from congrFun (congrFun (hz k) a) b]
    ring
  · refine ⟨0, 0,?_⟩
    ext ⟨a,i⟩
    exact (hNonempty ⟨i⟩).elim

/-- At arbitrary depth, a mediator-controlled Site-B alphabet has a
spectator cut on each preserved block whose labels are connected by
the Site-A factored-column tests. The tested Site-A letters can be
any admitted letters. All mediator coherences are included. -/
theorem quantum_strict_b2_sep_of_connected_factored_column_tests
    {S : Type} [Fintype S] [DecidableEq S]
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (block : Label B → S) (word : List (LocalLetter B))
    (hw : ∀ l ∈ word, l.toMatrix ∈ ctx.G) (hT : localCircuit word = ctx.T)
    (hPres : ∀ l ∈ word, ∀ p q : Whole (Label B),
      block p.2 ≠ block q.2 → l.toMatrix p q = 0)
    (hB : ∀ h, LocalLetter.siteB h ∈ word →
      ∃ U : Label B → QMat, (∀ k, (U k)ᴴ * U k = 1) ∧ h = diagControlledA U)
    (hConnect : ∀ i j, block i = block j → Relation.ReflTransGen (ForbiddenFactoredMixingPair ctx H) i j)
    (ρ : Density (Label B)) :
    IsPSDProductSum (terminalMatter ctx ρ.matrix) := by
  refine quantum_strict_b2_sep_of_connected_factored_column_tests_with_mediator ctx H hk hFull
    block word hw hT hPres ?_ hConnect ρ
  intro h hh
  obtain ⟨U,hU,rfl⟩ := hB h hh
  exact ⟨1,U,by simp,hU,by simp⟩

/-- On the IG profile the full site supplies the required unitary
factorization automatically. The rank-three site can use the
unbalanced return or the preserved, connected factored-column return. -/
theorem quantum_strict_b2_IG_cross_edge_sep
    {S : Type} [Fintype S] [DecidableEq S]
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hIG : MixedClockProfile ctx.swap)
    (hFull : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (hr : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx))
    (x y : Label B) (hxy : x.1 ≠ y.1) (he : H x y ≠ 0)
    (block : Label B → S) (word : List (LocalLetter B))
    (hw : ∀ l ∈ word, l.toMatrix ∈ ctx.G) (hT : localCircuit word = ctx.T)
    (hCase : (UnbalancedClockResidual ctx.swap ∧ ¬ HasCrossOrderSiteBResponse ctx.swap) ∨
      ((∀ l ∈ word, ∀ p q : Whole (Label B), block p.2 ≠ block q.2 → l.toMatrix p q = 0) ∧
        (∀ i j, block i = block j → Relation.ReflTransGen (ForbiddenFactoredMixingPair ctx H) i j)))
    (ρ : Density (Label B)) :
    IsPSDProductSum (terminalMatter ctx ρ.matrix) := by
  rcases hCase with ⟨hRes,hCross⟩ | ⟨hPres,hConnect⟩
  · exact quantum_strict_b2_IG_cross_edge_sep_of_unbalanced_residual ctx H hH hd hk hIG
      hFull hr x y hxy he hRes hCross word hw hT ρ
  · apply quantum_strict_b2_sep_of_connected_factored_column_tests_with_mediator ctx H hk hFull
      block word hw hT hPres _ hConnect ρ
    intro h hh
    obtain ⟨M,U,hM,hU,heq⟩ := ctx_full_siteB_gate_factorization ctx H hH hd hk hFull hr
      x y hxy he h (hw _ hh)
    exact ⟨M,U,hM.1,fun k => (hU k).1,heq⟩

/-- Interchanging the matter sites gives the same two returns for GI. -/
theorem quantum_strict_b2_GI_cross_edge_sep
    {S : Type} [Fintype S] [DecidableEq S]
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hGI : MixedClockProfile ctx)
    (hFull : ∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤)
    (hr : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx.swap))
    (x y : Label B) (hxy : x.1 ≠ y.1) (he : H x y ≠ 0)
    (block : Label B → S) (word : List (LocalLetter B))
    (hw : ∀ l ∈ word, l.toMatrix ∈ ctx.G) (hT : localCircuit word = ctx.T)
    (hCase : (UnbalancedClockResidual ctx ∧ ¬ HasCrossOrderSiteBResponse ctx) ∨
      ((∀ l ∈ word, ∀ p q : Whole (Label B), block p.2 ≠ block q.2 → l.toMatrix p q = 0) ∧
        (∀ i j, block i = block j → Relation.ReflTransGen (ForbiddenFactoredMixingPair ctx.swap H) i j)))
    (ρ : Density (Label B)) :
    IsPSDProductSum (terminalMatter ctx ρ.matrix) := by
  rcases hCase with ⟨hRes,hCross⟩ | ⟨hPres,hConnect⟩
  · exact quantum_strict_b2_GI_cross_edge_sep_of_unbalanced_residual ctx H hH hd hk hGI
      hFull hr x y hxy he hRes hCross word hw hT ρ
  · let w := word.map LocalLetter.swap
    have hLetter (l : LocalLetter B) : l.swap.toMatrix = swapWholeMatrix l.toMatrix := by
      cases l with
      | siteA g => exact (swapWholeMatrix_localLiftA g).symm
      | siteB g =>
        change localLiftA g = swapWholeMatrix (localLiftB g)
        rw [← swapWholeMatrix_localLiftA,swapWholeMatrix_involutive]
    have hw' : ∀ l ∈ w, l.toMatrix ∈ ctx.swap.G := by
      rintro l hl
      obtain ⟨k,hk',rfl⟩ := List.mem_map.mp hl
      change swapWholeMatrix k.swap.toMatrix ∈ ctx.G
      rw [hLetter,swapWholeMatrix_involutive]
      exact hw k hk'
    have hT' : localCircuit w = ctx.swap.T := by
      rw [← localCircuit_swap,hT]
      rfl
    have hPres' : ∀ l ∈ w, ∀ p q : Whole (Label B), block p.2 ≠ block q.2 → l.toMatrix p q = 0 := by
      intro l hl p q he
      obtain ⟨k,hk',rfl⟩ := List.mem_map.mp hl
      rw [hLetter]
      exact hPres k hk' (swapWholeEquiv _ p) (swapWholeEquiv _ q) he
    have sep := quantum_strict_b2_sep_of_connected_factored_column_tests_with_mediator
      ctx.swap H (fun X => (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)) hFull
      block w hw' hT' hPres' (fun h hh => by
        obtain ⟨M,U,hM,hU,hEq⟩ := ctx_full_siteB_gate_factorization ctx.swap H hH hd
          (fun X => (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)) hFull hr x y hxy he h (hw' _ hh)
        exact ⟨M,U,hM.1,fun k => (hU k).1,hEq⟩) hConnect ρ
    have hSwap : swapPathMatrix (terminalMatter ctx ρ.matrix) = terminalMatter ctx.swap ρ.matrix :=
      swap_nativeMatterReadout ctx.T ctx.ω.matrix ρ.matrix
    rw [← hSwap] at sep
    simpa only [swapPathMatrix_involutive] using isPSDProductSum_swap sep

/-- Two paired cross rank-seven certificates remove the alphabet
premise from the unbalanced IG return. -/
theorem quantum_strict_b2_IG_cross_edge_sep_of_paired_ranks_and_unbalanced
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hIG : MixedClockProfile ctx.swap) (hRes : UnbalancedClockResidual ctx.swap)
    (hFull : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (hrA : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx.swap))
    (hrB : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx))
    (x y : Label B) (hxy : x.1 ≠ y.1) (he : H x y ≠ 0)
    (word : List (LocalLetter B)) (hw : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) (ρ : Density (Label B)) :
    IsPSDProductSum (terminalMatter ctx ρ.matrix) := by
  refine quantum_strict_b2_IG_cross_edge_sep_of_unbalanced_residual ctx H hH hd hk hIG
    hFull hrB x y hxy he hRes ?_ word hw hT ρ
  rintro ⟨g,hg,O,u,v,i,j,hij,hn⟩
  exact hn (ctx_cross_entries_zero_of_paired_rank_seven ctx.swap H hH hd
    (fun X => (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)) hIG.2.1 hIG.2.2
    hrA g hg O u v i j hij)

end MixedWord

section CrossPopulation

/-- The clocked active matrix available to a population test with
Site B active. The Site-A spectator is traced out. -/
def reducedCrossPopulation (ctx : QuantumContext B) (a b : Qubit) (n : ℕ) : QMat :=
  partialTraceLeftQ (clockedMatter ctx a b n)

omit [Nonempty B] in
private theorem trace_localLiftB_unit (S : SiteGate B) (ω : CMatrix Path Path) (i j : Label B) :
    (localLiftB S * (ω ⊗ₖ Matrix.single j i 1)).trace =
      (partialTraceLeftQ ω * localLetterBlock S i j).trace := by
  rw [trace_kronecker_pairing, Matrix.trace_mul_single]
  simp [localLetterBlock, partialTraceLeftQ, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, HeadlineShadowGQFTExclusion.localLiftB_apply]
  ring

omit [Nonempty B] in
private theorem trace_order_population (Y : Gate B) (c : Qubit) :
    (((1 : CMatrix Path Path) ⊗ₖ orderProj c) * Y).trace =
      (∑ b : B, matterBlock Y (c,b) (c,b)).trace := by
  rw [orderProj, lift_diagonal, Matrix.trace, Matrix.trace_sum]
  simp only [Matrix.diag_apply, Matrix.diagonal_mul]
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ p : Path, ∑ a : Qubit, ∑ b : B,
        (if a = c then (1 : ℂ) else 0) * Y (p,(a,b)) (p,(a,b)) := by
      apply Finset.sum_congr rfl
      intro p _
      exact Fintype.sum_prod_type _
    _ = ∑ p : Path, ∑ b : B, Y (p,(c,b)) (p,(c,b)) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_eq_single c]
      · simp
      · intro a _ ha
        simp [ha]
      · simp
    _ = _ := by
      rw [Finset.sum_comm]
      rfl

/-- If an admitted mixed word pulls an output-order projector back to
Site B, every cross-order matrix block of that pullback annihilates
the reduced cross population moments. -/
theorem ctx_cross_population_moments_annihilate_local_pullback
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (W : Gate B) (hW : W ∈ ctx.G) (c : Qubit) (S : SiteGate B)
    (hS : Wᴴ * ((1 : CMatrix Path Path) ⊗ₖ orderProj c) * W = localLiftB S)
    (i j : Label B) (hij : i ≠ j) (hEdge : H i j = 0) (n : ℕ) :
    (reducedCrossPopulation ctx j.1 i.1 n * localLetterBlock S i j).trace = 0 := by
  have h := ctx_two_sided_order_trace ctx W hW (Matrix.single j i 1)
    (forbidden_single_kernel ctx H hk j i hij.symm hEdge) n c
  rw [temporalInput_unit, ← trace_order_population] at h
  rw [reducedCrossPopulation, ← trace_localLiftB_unit, ← hS]
  let Q := (1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) c
  let X := clockedMatter ctx j.1 i.1 n ⊗ₖ Matrix.single j i (1 : ℂ)
  change (Wᴴ * Q * W * X).trace = 0
  change (Q * (W * X * Wᴴ)).trace = 0 at h
  calc
    _ = (Wᴴ * (Q * W * X)).trace := by simp only [Matrix.mul_assoc]
    _ = (Q * W * X * Wᴴ).trace := Matrix.trace_mul_comm _ _
    _ = 0 := by simpa only [Matrix.mul_assoc] using h

private theorem qubit_det_smul_adjoint (U : QMat) (hU : Uᴴ * U = 1) :
    U.det • Uᴴ = U.trace • (1 : QMat) - U := by
  have he : U.adjugate = U.trace • (1 : QMat) - U := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.adjugate_fin_two, Matrix.trace, Fin.sum_univ_two]
  calc
    _ = Uᴴ * (U * U.adjugate) := by simp only [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, hU, Matrix.one_mul, he]

/-- Two reduced population matrices can separate every unitary even
when their complex span is only two-dimensional. The trace-one
Hermitian moment supplies the adjoint relation, and the second
moment and its adjoint complete the test. -/
theorem qubit_unitary_not_in_two_population_moment_kernel
    (A C U : QMat) (hA : A.IsHermitian) (ht : A.trace = 1)
    (hSpan : Submodule.span ℂ ({1,A,C,Cᴴ} : Set QMat) = ⊤)
    (hU : Uᴴ * U = 1) (h0 : (A * U).trace = 0) (h1 : (C * U).trace = 0) : False := by
  have hdet : U.det ≠ 0 := by
    have he := congrArg Matrix.det hU
    rw [Matrix.det_mul, Matrix.det_one] at he
    exact right_ne_zero_of_mul (he ▸ one_ne_zero)
  have ha := (trace_hermitian_mul_conjTranspose A U hA).trans (by rw [h0,star_zero])
  have he := qubit_det_smul_adjoint U hU
  have htU : U.trace = 0 := by
    have h := congrArg (fun M : QMat => (A * M).trace) he
    simpa [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_sub,
      ht, ha, h0] using h.symm
  rw [htU,zero_smul,zero_sub] at he
  have hCA : (C * Uᴴ).trace = 0 := by
    have h := congrArg (fun M : QMat => (C * M).trace) he
    have hz : U.det * (C * Uᴴ).trace = 0 := by
      simpa [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_neg, Matrix.trace_neg, h1] using h
    exact (mul_eq_zero.mp hz).resolve_left hdet
  have hc : (Cᴴ * U).trace = 0 := by
    have h := congrArg star hCA
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm] at h
    simpa only [star_zero] using h
  let F : QMat →ₗ[ℂ] ℂ := {
    toFun X := (X * U).trace
    map_add' X Y := by simp [Matrix.add_mul, Matrix.trace_add]
    map_smul' z X := by simp [Matrix.trace_smul] }
  have hKer : Submodule.span ℂ ({1,A,C,Cᴴ} : Set QMat) ≤ LinearMap.ker F := by
    apply Submodule.span_le.mpr
    intro X hX
    rcases hX with rfl | rfl | rfl | rfl
    · simpa [F] using htU
    · exact LinearMap.mem_ker.mpr h0
    · exact LinearMap.mem_ker.mpr h1
    · exact LinearMap.mem_ker.mpr hc
  rw [hSpan] at hKer
  have hz := LinearMap.mem_ker.mp (hKer (show Uᴴ ∈ (⊤ : Submodule ℂ QMat) from trivial))
  change (Uᴴ * U).trace = 0 at hz
  rw [hU] at hz
  norm_num [Matrix.trace_one] at hz

/-- No relative unitary is invisible to all reduced population tests
on either cross-order orientation. -/
def CrossPopulationSeparatesUnitaries (ctx : QuantumContext B) : Prop :=
  ∀ a b : Qubit, a ≠ b → ∀ U : QMat, Uᴴ * U = 1 →
    ¬ (∀ n, (reducedCrossPopulation ctx a b n * U).trace = 0)

/-- A span test with the first cross population moment and its
adjoint yields the reduced unitary-separation hypothesis. -/
theorem crossPopulationSeparatesUnitaries_of_span (ctx : QuantumContext B)
    (hSpan : ∀ a b : Qubit, a ≠ b →
      let A := partialTraceLeftQ ctx.ω.matrix
      let C := reducedCrossPopulation ctx a b 1
      Submodule.span ℂ ({1,A,C,Cᴴ} : Set QMat) = ⊤) :
    CrossPopulationSeparatesUnitaries ctx := by
  intro a b hab U hU hz
  have hA : (partialTraceLeftQ ctx.ω.matrix).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, partialTraceLeftQ, star_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact congrFun (congrFun ctx.ω.positive.isHermitian.eq (k,i)) (k,j)
  exact qubit_unitary_not_in_two_population_moment_kernel _ _ _ hA
    (trace_reducedB_one ctx.ω) (hSpan a b hab) hU
    (by simpa [reducedCrossPopulation,clockedMatter] using hz 0) (hz 1)

private def qubitOffScalar : QMat →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun M i := if i = 0 then M 0 1 else if i = 1 then M 1 0 else M 1 1 - M 0 0
  map_add' U V := by
    ext i
    fin_cases i
    · simp
    · simp
    · simp
      ring
  map_smul' z U := by
    ext i
    fin_cases i
    · simp
    · simp
    · simp
      ring

private def populationMomentFamily (A C : QMat) (i : Fin 3) : QMat :=
  if i = 0 then A else if i = 1 then C else Cᴴ

/-- Columns for the two population moments and the first moment's
adjoint, modulo the scalar identity direction. -/
def reducedPopulationColumns (A C : QMat) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => qubitOffScalar (populationMomentFamily A C j) i

/-- A three-by-three determinant certifies the four-matrix span
needed in the unitary-separation theorem. -/
theorem qubit_population_moment_span_of_det (A C : QMat)
    (hdet : (reducedPopulationColumns A C).det ≠ 0) :
    Submodule.span ℂ ({1,A,C,Cᴴ} : Set QMat) = ⊤ := by
  let D := populationMomentFamily A C
  let F : Option (Fin 3) → QMat := Option.elim' 1 D
  have hi : LinearIndependent ℂ (fun i : Fin 3 => qubitOffScalar (D i)) :=
    Matrix.linearIndependent_cols_of_det_ne_zero hdet
  have hF : LinearIndependent ℂ F := by
    apply Fintype.linearIndependent_iff.mpr
    intro z hz i
    have he := congrArg qubitOffScalar hz
    have hone : qubitOffScalar (1 : QMat) = 0 := by
      ext i
      fin_cases i <;> simp [qubitOffScalar]
    rw [Fintype.sum_option] at he
    have hzero : ∑ j : Fin 3, z (some j) • qubitOffScalar (D j) = 0 := by
      simpa only [F, Option.elim'_none, Option.elim'_some, map_add,map_smul,map_sum,
        map_zero,hone,smul_zero,zero_add] using he
    have hSome (j : Fin 3) := Fintype.linearIndependent_iff.mp hi _ hzero j
    cases i with
    | some j => exact hSome j
    | none =>
      rw [Fintype.sum_option,Finset.sum_eq_zero (fun j _ => by rw [hSome j,zero_smul]),add_zero] at hz
      have h := congrFun (congrFun hz (0 : Qubit)) (0 : Qubit)
      simpa [F] using h
  have hTop : Submodule.span ℂ (Set.range F) = ⊤ :=
    hF.span_eq_top_of_card_eq_finrank (by rw [qmat_rank]; decide)
  apply top_unique
  rw [← hTop]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply Submodule.subset_span
  cases i with
  | none => simp [F]
  | some i => fin_cases i <;> simp [F,D,populationMomentFamily]

private def cpx (r s : ℝ) : ℂ := ⟨r,s⟩

/-- The two exact reduced matrices on Site B for the 6/6 clock
diagnostic, in the forward cross-order orientation. -/
def dualOrderSixSiteBMoments : QMat × QMat :=
  (!![cpx (61/85) 0, cpx (2/17) (2/85);
     cpx (2/17) (-2/85), cpx (24/85) 0],
   !![cpx (18316/328185) (1688/328185), cpx (1602/12155) (-135368/328185);
     cpx (16096/109395) (-1856/36465), cpx (-15104/109395) (37472/109395)])

/-- The two exact reduced matrices on Site A for the same clock
diagnostic, in the forward cross-order orientation. -/
def dualOrderSixSiteAMoments : QMat × QMat :=
  (!![cpx (61/78) 0, cpx (2/13) (-1/26);
     cpx (2/13) (1/26), cpx (17/78) 0],
   !![cpx (16/351) (1151/19305), cpx (283/3861) (-1652/6435);
     cpx (5/143) (-3112/19305), cpx (-2468/19305) (5561/19305)])

set_option maxHeartbeats 1000000 in
/-- Exact determinant certificates for the two 6/6 population moment
tables. The equalities use complex rational arithmetic. -/
theorem dualOrderSix_population_determinants :
    (reducedPopulationColumns dualOrderSixSiteAMoments.1 dualOrderSixSiteAMoments.2).det =
      (-514612/41409225 : ℂ) ∧
    (reducedPopulationColumns dualOrderSixSiteBMoments.1 dualOrderSixSiteBMoments.2).det =
      (-271563076/6335611425 : ℂ) := by
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  constructor <;> apply Complex.ext <;>
    norm_num [h20,h21,Matrix.det_fin_three,reducedPopulationColumns,qubitOffScalar,populationMomentFamily,
      dualOrderSixSiteAMoments,
      dualOrderSixSiteBMoments,cpx,Matrix.conjTranspose_apply,Complex.star_def,
      Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.div_re,Complex.div_im,Complex.normSq_apply,Complex.neg_re,Complex.neg_im]

/-- The 6/6 moment tables imply unitary separation at either site
whenever they are the exact zeroth and first reduced population data.
The reverse cross orientation follows by taking the adjoint. -/
theorem crossPopulationSeparatesUnitaries_of_six_moments (ctx : QuantumContext B)
    (P : QMat × QMat) (hTable : P = dualOrderSixSiteAMoments ∨ P = dualOrderSixSiteBMoments)
    (h0 : partialTraceLeftQ ctx.ω.matrix = P.1)
    (h1 : reducedCrossPopulation ctx 0 1 1 = P.2) :
    CrossPopulationSeparatesUnitaries ctx := by
  have hv : (reducedPopulationColumns P.1 P.2).det ≠ 0 := by
    rcases hTable with rfl | rfl
    · rw [dualOrderSix_population_determinants.1]
      norm_num
    · rw [dualOrderSix_population_determinants.2]
      norm_num
  have hSpan := qubit_population_moment_span_of_det _ _ hv
  apply crossPopulationSeparatesUnitaries_of_span ctx
  intro a b hab
  have hRev : reducedCrossPopulation ctx 1 0 1 = (reducedCrossPopulation ctx 0 1 1)ᴴ := by
    have he : (clockedMatter ctx 0 1 1)ᴴ = clockedMatter ctx 1 0 1 := by
      simp [clockedMatter, Matrix.conjTranspose_mul, ctx.ω.positive.isHermitian.eq,
        Matrix.mul_assoc]
    ext u v
    rw [reducedCrossPopulation,← he]
    simp [reducedCrossPopulation,partialTraceLeftQ,Matrix.conjTranspose_apply]
  fin_cases a <;> fin_cases b
  · exact (hab rfl).elim
  · change Submodule.span ℂ ({1,partialTraceLeftQ ctx.ω.matrix,
      reducedCrossPopulation ctx 0 1 1,(reducedCrossPopulation ctx 0 1 1)ᴴ} : Set QMat) = ⊤
    simpa only [h0,h1] using hSpan
  · change Submodule.span ℂ ({1,partialTraceLeftQ ctx.ω.matrix,
      reducedCrossPopulation ctx 1 0 1,(reducedCrossPopulation ctx 1 0 1)ᴴ} : Set QMat) = ⊤
    rw [h0,hRev,h1,Matrix.conjTranspose_conjTranspose]
    have he : ({1,P.1,P.2ᴴ,P.2} : Set QMat) = {1,P.1,P.2,P.2ᴴ} := by
      ext T
      simp [or_assoc,or_comm]
    rwa [he]
  · exact (hab rfl).elim

private def sixClockA : Qubit → QMat :=
  ![!![cpx (-2/3) 0,cpx (2/3) (-1/3); cpx (2/3) (1/3),cpx (2/3) 0],
    !![cpx (-1/3) 0,cpx (2/3) (2/3); cpx (2/3) (-2/3),cpx (1/3) 0]]

private def sixClockB : Qubit → QMat :=
  ![!![cpx (-9/11) 0,cpx (6/11) (-2/11); cpx (6/11) (2/11),cpx (9/11) 0],
    !![cpx (-2/15) 0,cpx (2/3) (11/15); cpx (2/3) (-11/15),cpx (2/15) 0]]

private def sixQ₀ : QMat := !![1,0;0,0]

private def sixQA : QMat :=
  !![cpx (9/26) 0,cpx (6/13) (-3/26); cpx (6/13) (3/26),cpx (17/26) 0]

private def sixQB : QMat :=
  !![cpx (13/85) 0,cpx (6/17) (6/85); cpx (6/17) (-6/85),cpx (72/85) 0]

/-- The two orientations of the exact rank-two source for the 6/6
diagnostic. The flag exchanges the matter sites. -/
def dualOrderSixSource (swap : Bool) : CMatrix Path Path :=
  (2/3 : ℂ) • (sixQ₀ ⊗ₖ sixQ₀) +
    (1/3 : ℂ) • (if swap then sixQB ⊗ₖ sixQA else sixQA ⊗ₖ sixQB)

/-- The matching clock data, with the same site exchange as the
preparation. -/
def dualOrderSixClocks (swap : Bool) : (Qubit → QMat) × (Qubit → QMat) :=
  if swap then (sixClockB,sixClockA) else (sixClockA,sixClockB)

private def reducedMatterLinear : CMatrix Path Path →ₗ[ℂ] QMat where
  toFun := partialTraceLeftQ
  map_add' A C := by
    ext i j
    simp [partialTraceLeftQ,Matrix.add_apply,Finset.sum_add_distrib]
  map_smul' z A := by
    ext i j
    simp [partialTraceLeftQ,Matrix.smul_apply,mul_add]

private theorem reducedMatter_tensor (A C : QMat) :
    reducedMatterLinear (A ⊗ₖ C) = A.trace • C := by
  ext i j
  simp [reducedMatterLinear,partialTraceLeftQ, Matrix.trace, add_mul]

set_option maxHeartbeats 2500000 in
/-- Exact population-separation certificate from the source and clock
matrices of the 6/6 example. Neither orientation requires a
full-dimensional span of reduced population moments. -/
theorem crossPopulationSeparatesUnitaries_of_six_source (ctx : QuantumContext B) (swap : Bool)
    (hω : ctx.ω.matrix = dualOrderSixSource swap)
    (hA : ctx.LA = (dualOrderSixClocks swap).1)
    (hB : ctx.LB = (dualOrderSixClocks swap).2) :
    CrossPopulationSeparatesUnitaries ctx := by
  let P := if swap then dualOrderSixSiteAMoments else dualOrderSixSiteBMoments
  have hTable : P = dualOrderSixSiteAMoments ∨ P = dualOrderSixSiteBMoments := by cases swap <;> simp [P]
  apply crossPopulationSeparatesUnitaries_of_six_moments ctx P hTable
  · change reducedMatterLinear ctx.ω.matrix = P.1
    rw [hω,dualOrderSixSource,map_add,map_smul,map_smul,reducedMatter_tensor]
    cases swap <;> simp only [Bool.false_eq_true,if_false,if_true,reducedMatter_tensor,P] <;>
      ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [dualOrderSixSiteAMoments,dualOrderSixSiteBMoments,cpx,sixQ₀,sixQA,sixQB,
        Matrix.trace,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
        Complex.div_re,Complex.div_im,Complex.normSq_apply,Complex.neg_re,Complex.neg_im]
  · change reducedMatterLinear (clockedMatter ctx 0 1 1) = P.2
    rw [clockedMatter,pow_one,pow_one,hω,hA,hB,dualOrderSixSource]
    cases swap <;> simp only [dualOrderSixClocks,Bool.false_eq_true,if_false,if_true,
      Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, map_add,map_smul,reducedMatter_tensor,P] <;>
      ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [dualOrderSixSiteAMoments,dualOrderSixSiteBMoments,cpx,sixQ₀,sixQA,sixQB,
        sixClockA,sixClockB,Matrix.trace,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,
        Matrix.conjTranspose_apply,
        Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
        Complex.div_re,Complex.div_im,Complex.normSq_apply,Complex.neg_re,Complex.neg_im]

omit [Nonempty B] in
private theorem factored_population_pullback_block
    (V R : BusMat B) (U : Label B → QMat) (i j : Label B) :
    let g := ((1 : QMat) ⊗ₖ V) * diagControlledA U
    localLetterBlock (gᴴ * ((1 : QMat) ⊗ₖ R) * g) i j =
      (Vᴴ * R * V) i j • ((U i)ᴴ * U j) := by
  intro g
  let M := Vᴴ * R * V
  have eqn : gᴴ * ((1 : QMat) ⊗ₖ R) * g =
      diagControlledA (fun k => (U k)ᴴ) * (((1 : QMat) ⊗ₖ M) * diagControlledA U) := by
    dsimp only [g,M]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one,diagControlledA_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((1 : QMat) ⊗ₖ R), ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      ← Matrix.mul_assoc ((1 : QMat) ⊗ₖ Vᴴ), ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [eqn]
  ext a b
  change (diagControlledA (fun k => (U k)ᴴ) * (((1 : QMat) ⊗ₖ M) * diagControlledA U))
      (a,i) (b,j) = M i j * ((U i)ᴴ * U j) a b
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp_rw [diagFactor_apply]
  simp only [diagControlledA,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,if_true,Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem localLiftA_mediator_tensor (P : BusMat B) :
    localLiftA ((1 : QMat) ⊗ₖ P) = (1 : CMatrix Path Path) ⊗ₖ P := by
  ext ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
  by_cases ha : a = c <;> by_cases hb : b = d <;>
    simp [HeadlineShadowGQFTExclusion.localLiftA_apply, Matrix.kroneckerMap_apply, ha, hb]

/-- In the dual-order regime, the two transported projectors commute
when the Site-B gate has factored columns and the reduced cross
population moments separate unitaries. The Site-A gate may have
nonfactored columns. -/
theorem ctx_mixed_order_projectors_commute_of_factored_columns
    (ctx : QuantumContext B) (H : BusMat B) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (hFullA : ∀ a b, a ≠ b → matterClockSliceSubspace ctx.swap a b = ⊤)
    (hFullB : ∀ a b, a ≠ b → matterClockSliceSubspace ctx a b = ⊤)
    (hSep : CrossPopulationSeparatesUnitaries ctx)
    (h : SiteGate B) (hh : localLiftA h ∈ ctx.G)
    (V : BusMat B) (U : Label B → QMat) (hU : ∀ i, (U i)ᴴ * U i = 1)
    (hg : localLiftB (((1 : QMat) ⊗ₖ V) * diagControlledA U) ∈ ctx.G)
    (a b : Qubit) :
    ∃ R P : BusMat B,
      h * ((1 : QMat) ⊗ₖ orderProj a) * hᴴ = (1 : QMat) ⊗ₖ R ∧
      ((((1 : QMat) ⊗ₖ V) * diagControlledA U) * ((1 : QMat) ⊗ₖ orderProj b) *
        (((1 : QMat) ⊗ₖ V) * diagControlledA U)ᴴ = (1 : QMat) ⊗ₖ P) ∧ Commute R P := by
  let g := ((1 : QMat) ⊗ₖ V) * diagControlledA U
  obtain ⟨R,_,_,hR⟩ := ctx_siteB_transports_order_projector_of_full_cross ctx.swap H hd
    (fun X => (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)) hCross hFullA h
    (liftA_mem_swap ctx h hh) a
  obtain ⟨P,_,_,hP⟩ := ctx_siteB_transports_order_projector_of_full_cross ctx H hd hk
    hCross hFullB g hg b
  let W := (localLiftA h)ᴴ * localLiftB g
  let S := gᴴ * ((1 : QMat) ⊗ₖ R) * g
  have hW : W ∈ ctx.G := ctx.hG_mul _ (ctx.hG_adj _ hh) _ hg
  have hS : Wᴴ * ((1 : CMatrix Path Path) ⊗ₖ orderProj a) * W = localLiftB S := by
    have hhR := congrArg localLiftA hR
    simp only [← HeadlineShadowGQFTExclusion.localLiftA_mul,
      ← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,localLiftA_mediator_tensor] at hhR
    have eqn : Wᴴ * ((1 : CMatrix Path Path) ⊗ₖ orderProj a) * W =
        (localLiftB g)ᴴ *
          (localLiftA h * ((1 : CMatrix Path Path) ⊗ₖ orderProj a) * (localLiftA h)ᴴ) *
          localLiftB g := by
      simp only [W, Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [eqn,hhR]
    simp only [S,← HeadlineShadowGQFTExclusion.localLiftB_mul,
      ← HeadlineShadowGQFTExclusion.localLiftB_conjTranspose,localLiftB_mediator_tensor]
  have hOff (i j : Label B) (hij : i.1 ≠ j.1) : localLetterBlock S i j = 0 := by
    have hZ (n : ℕ) := ctx_cross_population_moments_annihilate_local_pullback ctx H hk
      W hW a S hS i j (fun e => hij (congrArg Prod.fst e)) (hCross i j hij) n
    have he : localLetterBlock S i j = (Vᴴ * R * V) i j • ((U i)ᴴ * U j) :=
      factored_population_pullback_block V R U i j
    by_cases hz : (Vᴴ * R * V) i j = 0
    · rw [he,hz,zero_smul]
    · exfalso
      let A := (U i)ᴴ * U j
      have hA : Aᴴ * A = 1 := by
        dsimp only [A]
        rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
          ← Matrix.mul_assoc (U i),mul_eq_one_comm.mp (hU i),Matrix.one_mul,hU]
      apply hSep j.1 i.1 hij.symm A hA
      intro n
      have hn := hZ n
      rw [he,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul] at hn
      exact (mul_eq_zero.mp hn).resolve_left hz
  let Q := (1 : QMat) ⊗ₖ orderProj (B := B) b
  have hCom : Commute Q S := (commute_orderProj_iff _ b).mpr (fun u v i j hij =>
    congrFun (congrFun (hOff i j hij) u) v)
  have hgU := mul_eq_one_comm.mp (activeUnitary_of_admitted_lift ctx g (Or.inr hg))
  have eqn := congrArg (fun X : SiteGate B => g * X * gᴴ) hCom.eq
  have hl : g * (Q * S) * gᴴ = (g * Q * gᴴ) * ((1 : QMat) ⊗ₖ R) := by
    calc
      _ = (g * Q * gᴴ) * ((1 : QMat) ⊗ₖ R) * (g * gᴴ) := by simp only [S, Matrix.mul_assoc]
      _ = _ := by rw [hgU,Matrix.mul_one]
  have hright : g * (S * Q) * gᴴ = ((1 : QMat) ⊗ₖ R) * (g * Q * gᴴ) := by
    calc
      _ = (g * gᴴ) * ((1 : QMat) ⊗ₖ R) * (g * Q * gᴴ) := by simp only [S, Matrix.mul_assoc]
      _ = _ := by rw [hgU,Matrix.one_mul]
  change g * (Q * S) * gᴴ = g * (S * Q) * gᴴ at eqn
  rw [hl,hright,hP,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul] at eqn
  refine ⟨R,P,hR,hP,?_⟩
  ext i j
  have he := congrFun (congrFun eqn ((0 : Qubit),i)) ((0 : Qubit),j)
  simpa [Matrix.kroneckerMap_apply] using he.symm

/-- Any admitted word whose transported order projector is mediator
valued realizes that mediator operator as a sum of inverse population
effects. Its off-diagonal part therefore lies on the strict phase line. -/
theorem ctx_mediator_order_transport_in_phase_line (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (W : Gate B) (hW : W ∈ ctx.G) (a : Qubit) (P : BusMat B)
    (hP : W * ((1 : CMatrix Path Path) ⊗ₖ orderProj a) * Wᴴ = (1 : CMatrix Path Path) ⊗ₖ P) :
    InStrictB2LReal H P := by
  let S : Finset (Label B) := Finset.univ.filter (fun i => i.1 = a)
  have hsum : ∑ k ∈ S, compressedEffect ctx.ω.matrix Wᴴ k = P := by
    apply sum_compressedEffect_subset_eq_proj _ ctx.ω.trace_one
    have hs : diagProj S = (orderProj (B := B) a) := by simp [S,diagProj,orderProj]
    simpa only [hs, Matrix.conjTranspose_conjTranspose] using hP
  choose d c he using
    (fun k => compressedEffect_in_L_real ctx H hH hd hn hk _ (ctx.hG_adj _ hW) k)
  refine ⟨fun i => ∑ k ∈ S, d k i, ∑ k ∈ S, c k,?_⟩
  rw [← hsum]
  simp_rw [he]
  ext i j
  by_cases eqn : i = j
  · subst j
    simp [Matrix.sum_apply,hd]
  · simp [Matrix.sum_apply, Matrix.diagonal_apply_ne _ eqn,Finset.sum_mul]

omit [Nonempty B] in
/-- A forbidden entry of the squared phase forces every projection
on the affine phase line to be diagonal. -/
theorem phase_projection_diagonal_of_forbidden_square
    (H P : BusMat B) (hP : P * P = P) (hLine : InStrictB2LReal H P)
    (x y : Label B) (hne : x ≠ y) (hxy : H x y = 0) (hSq : (H * H) x y ≠ 0) :
    ∃ d : Label B → ℂ, P = Matrix.diagonal d := by
  obtain ⟨d,c,he⟩ := hLine
  have h := congrFun (congrFun hP x) y
  rw [he,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add] at h
  simp only [Matrix.add_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.diagonal_apply_ne _ hne, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.smul_apply, hxy, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add] at h
  have hc : (c : ℂ) = 0 := by
    rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hSq) with hc | hc <;> exact hc
  refine ⟨fun i => (d i : ℂ),?_⟩
  simpa only [hc,zero_smul,add_zero] using he

omit [Nonempty B] in
/-- A nonreal ratio between a square entry and a visible phase entry
also forces every projection on the real phase line to be diagonal. -/
theorem phase_projection_diagonal_of_nonreal_visible_square
    (H P : BusMat B) (hP : P * P = P) (hLine : InStrictB2LReal H P)
    (x y : Label B) (hne : x ≠ y)
    (hSq : ((H * H) x y * star (H x y)).im ≠ 0) :
    ∃ d : Label B → ℂ, P = Matrix.diagonal d := by
  obtain ⟨d,c,he⟩ := hLine
  have h := congrFun (congrFun hP x) y
  rw [he,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add] at h
  simp only [Matrix.add_apply,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul,
    Matrix.mul_diagonal,Matrix.diagonal_apply_ne _ hne,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,Matrix.smul_apply,smul_eq_mul,zero_add] at h
  have hBalance :
      ((c*c : ℝ) : ℂ) * ((H * H) x y * star (H x y)) =
        ((c - d x * c - c * d y : ℝ) : ℂ) * (H x y * star (H x y)) := by
    push_cast
    linear_combination star (H x y) * h
  have hNorm : (H x y * star (H x y)).im = 0 := by
    simp only [Complex.star_def,Complex.mul_im,Complex.conj_im,Complex.conj_re]
    ring
  have hi := congrArg Complex.im hBalance
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,hNorm,mul_zero] at hi
  have hc := (mul_eq_zero.mp ((mul_eq_zero.mp hi).resolve_right hSq)).elim id id
  exact ⟨fun i => (d i : ℂ), by simpa [hc] using he⟩

/-- The phase-square obstruction also forces mixed-site commutation
directly, regardless of the same-order ranks or the factorization of
either letter. -/
theorem ctx_mixed_order_projectors_commute_of_forbidden_square
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (hFullA : ∀ a b, a ≠ b → matterClockSliceSubspace ctx.swap a b = ⊤)
    (hFullB : ∀ a b, a ≠ b → matterClockSliceSubspace ctx a b = ⊤)
    (x y : Label B) (hne : x ≠ y) (hxy : H x y = 0) (hSq : (H * H) x y ≠ 0)
    (g h : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G) (a b : Qubit) :
    ∃ P R : BusMat B,
      g * ((1 : QMat) ⊗ₖ orderProj a) * gᴴ = (1 : QMat) ⊗ₖ P ∧
      h * ((1 : QMat) ⊗ₖ orderProj b) * hᴴ = (1 : QMat) ⊗ₖ R ∧ Commute P R := by
  have hn : H ≠ 0 := fun hz => hSq (by simp [hz])
  obtain ⟨P,_,hP,hPA⟩ := ctx_siteB_transports_order_projector_of_full_cross ctx.swap H hd
    (fun X => (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)) hCross hFullA g
    (liftA_mem_swap ctx g hg) a
  obtain ⟨R,_,hR,hRB⟩ := ctx_siteB_transports_order_projector_of_full_cross ctx H hd hk
    hCross hFullB h hh b
  have ha := congrArg localLiftA hPA
  have hb := congrArg localLiftB hRB
  simp only [← HeadlineShadowGQFTExclusion.localLiftA_mul,
    ← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,localLiftA_mediator_tensor] at ha
  simp only [← HeadlineShadowGQFTExclusion.localLiftB_mul,
    ← HeadlineShadowGQFTExclusion.localLiftB_conjTranspose,localLiftB_mediator_tensor] at hb
  obtain ⟨d,hdP⟩ := phase_projection_diagonal_of_forbidden_square H P hP
    (ctx_mediator_order_transport_in_phase_line ctx H hH hd hn hk _ hg a P ha) x y hne hxy hSq
  obtain ⟨e,hdR⟩ := phase_projection_diagonal_of_forbidden_square H R hR
    (ctx_mediator_order_transport_in_phase_line ctx H hH hd hn hk _ hh b R hb) x y hne hxy hSq
  refine ⟨P,R,hPA,hRB,?_⟩
  change P * R = R * P
  rw [hdP,hdR,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

private theorem diagonal_transport_routes (ctx : QuantumContext B) (a : Qubit)
    (d : Label B → ℂ) (hP : Matrix.diagonal d * Matrix.diagonal d = Matrix.diagonal d)
    (he : ctx.T * ((1 : CMatrix Path Path) ⊗ₖ orderProj a) * ctx.Tᴴ =
      (1 : CMatrix Path Path) ⊗ₖ Matrix.diagonal d) :
    IsDiagonalB1 ctx := by
  have hEntry (i : Label B) : d i = 0 ∨ d i = 1 := by
    have h := congrFun (congrFun hP i) i
    rw [Matrix.diagonal_mul_diagonal] at h
    simp only [Matrix.diagonal_apply_eq] at h
    have hz : d i * (d i - 1) = 0 := by rw [mul_sub,h,mul_one,sub_self]
    exact (mul_eq_zero.mp hz).imp id sub_eq_zero.mp
  let f (i : Label B) : Qubit := if d i = 1 then a else 1 - a
  apply ctx_isDiagonalB1_of_terminal_order_routing ctx f
  intro p q hne
  have h := congrArg (fun W : Gate B => W * ctx.T) he
  dsimp only at h
  rw [Matrix.mul_assoc (ctx.T * _), (ctx.hG_unit _ ctx.hT_mem).1, Matrix.mul_one] at h
  rw [orderProj,lift_diagonal,lift_diagonal] at h
  have hEntry' := congrFun (congrFun h p) q
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul] at hEntry'
  rcases hEntry p.2 with hz | ho
  · have hc : q.2.1 = a := by
      by_contra hq
      apply hne
      change (if d p.2 = 1 then a else 1 - a) = q.2.1
      rw [hz,if_neg zero_ne_one]
      generalize hqv : q.2.1 = b at hq ⊢
      fin_cases a <;> fin_cases b <;> simp_all
    simpa only [hc,if_true,mul_one,hz,zero_mul] using hEntry'
  · have hc : q.2.1 ≠ a := fun hq => hne (by simp [f,ho,hq])
    simpa only [hc,if_false,mul_zero,ho,one_mul] using hEntry'.symm

/-- A rank-free terminal exclusion when the actual terminal transports
order to a mediator projection and the phase has a forbidden entry
in its square. Both conditions are on the original carrier. -/
theorem ctx_no_strict_b2_of_mediator_order_transport_and_forbidden_square
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y : Label B) (hne : x ≠ y) (hxy : H x y = 0) (hSq : (H * H) x y ≠ 0)
    (a : Qubit) (P : BusMat B) (hP : P * P = P)
    (he : ctx.T * ((1 : CMatrix Path Path) ⊗ₖ orderProj a) * ctx.Tᴴ =
      (1 : CMatrix Path Path) ⊗ₖ P) : False := by
  have hn : H ≠ 0 := fun hz => hSq (by simp [hz])
  have hLine := ctx_mediator_order_transport_in_phase_line ctx H hH hd hn hk
    ctx.T ctx.hT_mem a P he
  obtain ⟨d,rfl⟩ := phase_projection_diagonal_of_forbidden_square H P hP hLine x y hne hxy hSq
  exact strict_phase_not_diagonal ctx H hd hn hk (diagonal_transport_routes ctx a d hP he)

/-- The visible-edge square test gives a rank-free terminal
exclusion even when every forbidden entry of the square cancels. -/
theorem ctx_no_strict_b2_of_mediator_order_transport_and_nonreal_square
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y : Label B) (hne : x ≠ y) (hSq : ((H * H) x y * star (H x y)).im ≠ 0)
    (a : Qubit) (P : BusMat B) (hP : P * P = P)
    (he : ctx.T * ((1 : CMatrix Path Path) ⊗ₖ orderProj a) * ctx.Tᴴ =
      (1 : CMatrix Path Path) ⊗ₖ P) : False := by
  have hn : H ≠ 0 := fun hz => hSq (by simp [hz])
  have hLine := ctx_mediator_order_transport_in_phase_line ctx H hH hd hn hk
    ctx.T ctx.hT_mem a P he
  obtain ⟨d,rfl⟩ := phase_projection_diagonal_of_nonreal_visible_square H P hP hLine x y hne hSq
  exact strict_phase_not_diagonal ctx H hd hn hk (diagonal_transport_routes ctx a d hP he)

end CrossPopulation



section MixedPopulationReturn

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Nonempty B] in
private theorem population_block_trace (ω : CMatrix Path Path) (W : Gate B)
    (k i j : Label B) :
    compressedEffect ω W k i j = (matterBlock W k j * ω * (matterBlock W k i)ᴴ).trace := by
  have h := compressedEffect_trace_eq_diag_sum ω W k (Matrix.single j i 1)
  change (compressedEffect ω W k * Matrix.single j i 1).trace =
    (matterBlock (W * (ω ⊗ₖ Matrix.single j i 1) * Wᴴ) k k).trace at h
  simpa only [Matrix.trace_mul_single, MulOpposite.op_one, one_smul,
    matterBlock_single_conjugation] using h

/-- A forbidden cross-unit population detects any pair of nonzero,
proportional matter blocks in the same output row, provided the
reference block has nonzero squared weight at the preparation. -/
theorem ctx_forbidden_population_excludes_proportional_row_blocks
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (W : Gate B) (hW : W ∈ ctx.G) (k i j : Label B) (hne : i ≠ j) (hij : H i j = 0)
    (z : ℂ) (hProp : matterBlock W k j = z • matterBlock W k i)
    (hWeight : (matterBlock W k i * ctx.ω.matrix * (matterBlock W k i)ᴴ).trace ≠ 0) :
    z = 0 := by
  have hZero : compressedEffect ctx.ω.matrix W k i j = 0 := by
    have hK := forbidden_single_kernel ctx H hk j i hne.symm hij
    have h := (ctx.hAnn W hW _ hK).2 k
    simpa [Matrix.trace_mul_single] using h
  rw [population_block_trace,hProp,Matrix.smul_mul,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul] at hZero
  exact (mul_eq_zero.mp hZero).resolve_right hWeight

omit [Nonempty B] in
private theorem factored_population_entry (ω : Density Path)
    (U : CMatrix Path Path) (hU : Uᴴ * U = 1) (V : BusMat B)
    (k i j : Label B) :
    compressedEffect ω.matrix (U ⊗ₖ V) k i j = V k j * star (V k i) := by
  have hBlock (l : Label B) : matterBlock (U ⊗ₖ V) k l = V k l • U := by
    ext a b
    exact mul_comm _ _
  have hTrace : (U * ω.matrix * Uᴴ).trace = 1 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, ω.trace_one]
  rw [population_block_trace, hBlock i, hBlock j, Matrix.conjTranspose_smul,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul,
    hTrace,smul_eq_mul,smul_eq_mul,mul_one]

/-- For a mediator-only word, the mixed-word population test forces
each output row to receive input labels from only one physical order. -/
theorem ctx_mediator_word_routes_order_of_cross_population
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j : Label B, i.1 ≠ j.1 → H i j = 0)
    (U : CMatrix Path Path) (hU : Uᴴ * U = 1) (V : BusMat B)
    (hW : U ⊗ₖ V ∈ ctx.G) :
    ∃ f : Label B → Qubit, ∀ p q : Whole (Label B), f p.2 ≠ q.2.1 → (U ⊗ₖ V) p q = 0 := by
  classical
  have he (k i j : Label B) (hij : i.1 ≠ j.1) : V k i = 0 ∨ V k j = 0 := by
    have hK := forbidden_single_kernel ctx H hk j i
      (fun e => hij (congrArg Prod.fst e.symm)) (hCross i j hij)
    have h := (ctx.hAnn _ hW _ hK).2 k
    have hz : compressedEffect ctx.ω.matrix (U ⊗ₖ V) k i j = 0 := by
      simpa [Matrix.trace_mul_single] using h
    rw [factored_population_entry ctx.ω U hU V] at hz
    rcases mul_eq_zero.mp hz with h | h
    · exact Or.inr h
    · exact Or.inl (star_eq_zero.mp h)
  let f (k : Label B) : Qubit := if ∃ i : Label B, i.1 = 0 ∧ V k i ≠ 0 then 0 else 1
  refine ⟨f, fun p q h => ?_⟩
  change U p.1 q.1 * V p.2 q.2 = 0
  apply mul_eq_zero.mpr
  right
  by_cases hf : ∃ i : Label B, i.1 = 0 ∧ V p.2 i ≠ 0
  · obtain ⟨i,hi,hn⟩ := hf
    have hf' : ∃ t : Label B, t.1 = 0 ∧ V p.2 t ≠ 0 := ⟨i,hi,hn⟩
    have hneq : i.1 ≠ q.2.1 := by simpa only [f,if_pos hf',hi] using h
    exact (he p.2 i q.2 hneq).resolve_left hn
  · by_contra hz
    have hq : q.2.1 ≠ 0 := fun eqn => hf ⟨q.2,eqn,hz⟩
    have hq' : q.2.1 = 1 := by
      generalize q.2.1 = a at hq ⊢
      fin_cases a <;> simp_all
    exact h (by simp only [f,if_neg hf,hq'])

/-- At any paired rank and for any phase support within physical
orders, a factored terminal cannot realize a nonzero strict phase. -/
theorem ctx_no_strict_b2_of_cross_population_and_factored_terminal
    (ctx : QuantumContext B) (H : BusMat B) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j : Label B, i.1 ≠ j.1 → H i j = 0)
    (U : CMatrix Path Path) (hU : Uᴴ * U = 1) (V : BusMat B) (hT : ctx.T = U ⊗ₖ V) : False := by
  obtain ⟨f,hf⟩ := ctx_mediator_word_routes_order_of_cross_population ctx H hk hCross U hU V
    (hT ▸ ctx.hT_mem)
  apply strict_phase_not_diagonal ctx H hd hn hk
  apply ctx_isDiagonalB1_of_terminal_order_routing ctx f
  simpa only [hT] using hf

/-- Two visible phase edges in distinct input components exclude any
terminal whose rows route whole input components. -/
theorem ctx_no_strict_b2_of_two_components_and_terminal_routing
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {C : Type*} (c f : Label B → C)
    (x y u v : Label B) (he : H x y ≠ 0) (he' : H u v ≠ 0) (hc : c x ≠ c u)
    (hRoute : ∀ p q : Whole (Label B), f p.2 ≠ c q.2 → ctx.T p q = 0) : False := by
  have hn := phase_ne_zero_of_entry he
  apply strict_phase_not_diagonal ctx H hd hn hk
  apply (isDiagonalB1_iff_effects_diag ctx).2
  intro k i j hij
  have hCoefficient (r s : Label B) (hEdge : H r s ≠ 0) (hDifferent : f k ≠ c r)
      (d : Label B → ℝ) (t : ℝ)
      (hLine : compressedEffect ctx.ω.matrix ctx.T k =
        Matrix.diagonal (fun l => (d l : ℂ)) + (t : ℂ) • H) : (t : ℂ) = 0 := by
    have hBlock : matterBlock ctx.T k r = 0 :=
      Matrix.ext (fun a b => hRoute (a,k) (b,r) hDifferent)
    have hZ : compressedEffect ctx.ω.matrix ctx.T k r s = 0 := by
      rw [population_block_trace,hBlock,Matrix.conjTranspose_zero,Matrix.mul_zero,Matrix.trace_zero]
    have hrs : r ≠ s := fun h => hEdge (h ▸ hd s)
    rw [hLine] at hZ
    simp only [Matrix.add_apply,Matrix.diagonal_apply_ne _ hrs,zero_add,Matrix.smul_apply,
      smul_eq_mul] at hZ
    exact (mul_eq_zero.mp hZ).resolve_right hEdge
  obtain ⟨d,t,hLine⟩ := compressedEffect_in_L_real ctx H hH hd hn hk _ ctx.hT_mem k
  have ht : (t : ℂ) = 0 := by
    by_cases h : f k = c x
    · exact hCoefficient u v he' (fun h' => hc (h.symm.trans h')) d t hLine
    · exact hCoefficient x y he h d t hLine
  simp [hLine, ht, Matrix.diagonal_apply_ne _ hij]


private def controlBothOrderRotation : RatMediator := fun i j =>
  if i.1 = j.1 then
    (if i.2 = j.2 then 3/5 else if i.2 = 0 then -4/5 else 4/5)
  else 0

/-- The first mediator permutation in the raw six-by-six control. -/
def sixSixPopulationP : BusMat Qubit := routingSwap.map (Rat.castHom ℂ)

/-- The conjugate of the mediator permutation by a rational rotation in each order. -/
def sixSixPopulationQ : BusMat Qubit :=
  (controlBothOrderRotation * routingSwap * controlBothOrderRotationᵀ).map (Rat.castHom ℂ)

/-- At every trace-one preparation, the mixed word in the raw six-by-six
control detects the first forbidden cross unit by its output populations. -/
theorem sixSix_mixed_word_population (ω : Density Path) (k : Label Qubit) :
    compressedEffect ω.matrix ((1 : CMatrix Path Path) ⊗ₖ (sixSixPopulationQ * sixSixPopulationP))
      k (0,0) (1,0) = (if k.1 = 0 then (1 : ℂ) else -1) *
        (if k.2 = 0 then 108/625 else 192/625) := by
  let V := controlBothOrderRotation * routingSwap * controlBothOrderRotationᵀ * routingSwap
  have hr : ∀ j : Label Qubit, V j (1,0) * V j (0,0) =
      (if j.1 = 0 then (1 : ℚ) else -1) * (if j.2 = 0 then 108/625 else 192/625) := by
    decide +kernel
  have he : sixSixPopulationQ * sixSixPopulationP = V.map (Rat.castHom ℂ) := by
    simp only [V,sixSixPopulationQ,sixSixPopulationP,Matrix.map_mul]
  rw [factored_population_entry ω 1 (by simp),he]
  have hc := congrArg (Rat.castHom ℂ) (hr k)
  change (V k (1,0) : ℂ) * star (V k (0,0) : ℂ) = _
  rcases k with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;>
    simpa [Complex.star_def,Rat.cast_div] using hc

/-- The raw noncommuting control cannot occur in a strict alphabet
with a forbidden cross unit, regardless of the clock ranks. -/
theorem ctx_no_sixSix_mediator_control_pair
    (ctx : QuantumContext Qubit) (H : BusMat Qubit)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : H (0,0) (1,0) = 0)
    (hp : (1 : CMatrix Path Path) ⊗ₖ sixSixPopulationP ∈ ctx.G)
    (hq : (1 : CMatrix Path Path) ⊗ₖ sixSixPopulationQ ∈ ctx.G) : False := by
  let W := (1 : CMatrix Path Path) ⊗ₖ (sixSixPopulationQ * sixSixPopulationP)
  have hW : W ∈ ctx.G := by
    have h := ctx.hG_mul _ hq _ hp
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul] at h
    exact h
  have hz := (ctx.hAnn W hW _ (forbidden_single_kernel ctx H hk (1,0) (0,0)
    (by decide) hCross)).2 (0,0)
  have hz' : compressedEffect ctx.ω.matrix W (0,0) (0,0) (1,0) = 0 := by
    simpa [Matrix.trace_mul_single] using hz
  rw [show W = (1 : CMatrix Path Path) ⊗ₖ (sixSixPopulationQ * sixSixPopulationP) from rfl,
    sixSix_mixed_word_population] at hz'
  norm_num at hz'

end MixedPopulationReturn



/-- A weighted four-cycle in one physical order. Its two length-two
paths between opposite vertices cancel exactly. -/
private def cycleRat : Matrix (Fin 4) (Fin 4) ℚ :=
  !![0,0,3/5,-4/5; 0,0,4/5,3/5; 3/5,4/5,0,0; -4/5,3/5,0,0]

/-- The forbidden-square criterion can fail outside clique supports,
even with identical nonempty support in both physical orders. -/
theorem exists_dual_order_phase_with_induced_path_and_no_forbidden_square :
    ∃ H : BusMat (Fin 4),
      H.IsHermitian ∧ (∀ i, H i i = 0) ∧ (∀ i j, i.1 ≠ j.1 → H i j = 0) ∧
      H * H = 1 ∧
      ∀ a : Qubit, H (a,0) (a,2) ≠ 0 ∧ H (a,2) (a,1) ≠ 0 ∧
        H (a,0) (a,1) = 0 := by
  let K : CMatrix (Fin 4) (Fin 4) := cycleRat.map (Rat.castHom ℂ)
  have hK : Kᴴ = K := by
    have ht : ∀ i j : Fin 4, cycleRat j i = cycleRat i j := by decide +kernel
    ext i j
    simp [K,Matrix.conjTranspose_apply,ht]
  have hSq : K * K = 1 := by
    have hR : cycleRat * cycleRat = 1 := Matrix.ext
      (show ∀ i j : Fin 4, (cycleRat * cycleRat) i j = (1 : Matrix (Fin 4) (Fin 4) ℚ) i j by decide +kernel)
    change cycleRat.map (Rat.castHom ℂ) * cycleRat.map (Rat.castHom ℂ) = 1
    rw [← Matrix.map_mul,hR,Matrix.map_one _ (map_zero _) (map_one _)]
  have hDiag : ∀ i, K i i = 0 := by
    have h : ∀ i : Fin 4, cycleRat i i = 0 := by decide +kernel
    intro i
    change (Rat.castHom ℂ) (cycleRat i i) = 0
    rw [h,map_zero]
  refine ⟨(1 : QMat) ⊗ₖ K,?_,?_,?_,?_,?_⟩
  · rw [Matrix.IsHermitian,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,hK]
  · intro i
    simp [Matrix.kroneckerMap_apply,hDiag]
  · intro i j h
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne h]
  · rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,hSq,Matrix.one_kronecker_one]
  · intro a
    have h02 : cycleRat 0 2 = 3/5 := by decide +kernel
    have h21 : cycleRat 2 1 = 4/5 := by decide +kernel
    have h01 : cycleRat 0 1 = 0 := by decide +kernel
    norm_num [Matrix.kroneckerMap_apply,K,h02,h21,h01]

section SpectatorBasis

variable {M : Type} [Fintype M] [DecidableEq M]

/-- A whole-system matrix preserves the fixed computational basis of
Bob when its entries between the two Bob sectors vanish. -/
def PreservesBobBasis (W : CMatrix (Whole M) (Whole M)) : Prop :=
  ∀ p q, p.1.2 ≠ q.1.2 → W p q = 0

omit [DecidableEq M] in
private theorem preservesBobBasis_mul {U V : CMatrix (Whole M) (Whole M)}
    (hU : PreservesBobBasis U) (hV : PreservesBobBasis V) : PreservesBobBasis (U * V) := by
  intro p q h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases he : p.1.2 = k.1.2
  · rw [hV k q (fun e => h (he.trans e)),mul_zero]
  · rw [hU p k he,zero_mul]

/-- The two positive diagonal Bob blocks give a product-sum
decomposition for words that preserve Bob's basis, at any word depth. -/
theorem bob_basis_word_sep (word : List (CMatrix (Whole M) (Whole M)))
    (hWord : ∀ W ∈ word, PreservesBobBasis W)
    (ω : CMatrix Path Path) (hω : ω.PosSemidef)
    (hDiag : ∀ a b : Path, a.2 ≠ b.2 → ω a b = 0)
    (ρ : CMatrix M M) (hρ : ρ.PosSemidef) :
    IsPSDProductSum (nativeMatterReadout (word.foldr (· * ·) 1) ω ρ) := by
  have hW : PreservesBobBasis (word.foldr (· * ·) 1) := by
    induction word with
    | nil =>
        exact fun p q h => Matrix.one_apply_ne (fun e => h (congrArg (·.1.2) e))
    | cons W t ih =>
        exact preservesBobBasis_mul (hWord W (List.mem_cons_self ..))
          (ih (fun V hV => hWord V (List.mem_cons_of_mem _ hV)))
  let W := word.foldr (· * ·) 1
  let R := nativeMatterReadout W ω ρ
  have hR : R.PosSemidef :=
    partialTraceRight_positive _ ((hω.kronecker hρ).mul_mul_conjTranspose_same W)
  have hInput : PreservesBobBasis (ω ⊗ₖ ρ) := by
    intro p q h
    change ω p.1 q.1 * ρ p.2 q.2 = 0
    rw [hDiag p.1 q.1 h,zero_mul]
  have hAdj : PreservesBobBasis Wᴴ := by
    intro p q h
    have hWp : PreservesBobBasis W := hW
    rw [Matrix.conjTranspose_apply,hWp q p h.symm,star_zero]
  have hConj := preservesBobBasis_mul (preservesBobBasis_mul hW hInput) hAdj
  have hOff (a b : Path) (h : a.2 ≠ b.2) : R a b = 0 := by
    change (∑ k : M, (W * (ω ⊗ₖ ρ) * Wᴴ) (a,k) (b,k)) = 0
    exact Finset.sum_eq_zero (fun k _ => hConj (a,k) (b,k) h)
  let A (b : Qubit) : QMat := R.submatrix (fun a => (a,b)) (fun a => (a,b))
  let E (b : Qubit) : QMat := Matrix.vecMulVec (Pi.single b 1) (star (Pi.single b 1))
  refine ⟨Qubit,inferInstance,A,E,fun b => hR.submatrix _,
    fun b => Matrix.posSemidef_vecMulVec_self_star _,?_⟩
  ext ⟨a,b⟩ ⟨c,d⟩
  change R (a,b) (c,d) = (∑ k, A k ⊗ₖ E k) (a,b) (c,d)
  rw [Matrix.sum_apply]
  by_cases he : b = d
  · subst d
    rw [Finset.sum_eq_single b]
    · simp [A,E,Matrix.vecMulVec_apply,Matrix.kroneckerMap_apply]
    · intro k _ hk
      simp [E,Matrix.vecMulVec_apply,Matrix.kroneckerMap_apply,hk.symm]
    · simp
  · rw [hOff (a,b) (c,d) he]
    symm
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : b = k <;>
      simp [E,Matrix.vecMulVec_apply,Matrix.kroneckerMap_apply,Pi.single_apply,
        hk,show b = k → d ≠ k from fun e h => he (e.trans h.symm)]

end SpectatorBasis



section SignedSwapControl

private abbrev TestMatrix := Matrix (Whole Qubit) (Whole Qubit) ℚ

private def signedSwapRat : TestMatrix := fun p q =>
  if p = ((q.2,q.1.2),q.1.1) then (if q.2 = 1 ∧ q.1.1 = 1 then -1 else 1) else 0

private def controlledZRat : TestMatrix := Matrix.diagonal
  (fun p => if p.1.2 = 1 ∧ p.2 = 1 then -1 else 1)

private def clockRotationRat : TestMatrix := fun p q =>
  if p.1.1 = q.1.1 ∧ p.2 = q.2 then
    (if p.1.2 = q.1.2 then 3/5 else if p.1.2 = 0 then -4/5 else 4/5)
  else 0

private def signedSwapSourceRat : Matrix Path Path ℚ := fun p q =>
  ((if p = q then 1 else 0) +
    (if p.1 ≠ q.1 ∧ p.2 = q.2 then (if p.2 = 0 then 1 else -1) else 0)) / 4

/-- The source `(I + X ⊗ Z)/4` in the signed-swap control. -/
def signedSwapSource : CMatrix Path Path := signedSwapSourceRat.map (Rat.castHom ℂ)

def signedSwapGate : CMatrix (Whole Qubit) (Whole Qubit) :=
  signedSwapRat.map (Rat.castHom ℂ)

def controlledZGate : CMatrix (Whole Qubit) (Whole Qubit) :=
  controlledZRat.map (Rat.castHom ℂ)

def clockRotationGate : CMatrix (Whole Qubit) (Whole Qubit) :=
  clockRotationRat.map (Rat.castHom ℂ)

private def testReadoutRat (W : TestMatrix) (p q : Path) : ℚ :=
  ∑ k : Qubit, (W * (signedSwapSourceRat ⊗ₖ Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℚ)) * Wᵀ)
    (p,k) (q,k)

private theorem rat_map_adjoint {I J : Type} (W : Matrix I J ℚ) :
    (W.map (Rat.castHom ℂ))ᴴ = Wᵀ.map (Rat.castHom ℂ) := by
  ext i j
  simp [Matrix.conjTranspose_apply,Matrix.transpose_apply]

private theorem signedSwap_test_readout (W : TestMatrix) (p q : Path) :
    nativeMatterReadout (W.map (Rat.castHom ℂ)) signedSwapSource (Matrix.single (0 : Qubit) (1 : Qubit) 1) p q =
      (testReadoutRat W p q : ℂ) := by
  have hK : (signedSwapSourceRat ⊗ₖ Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℚ)).map
      (Rat.castHom ℂ) = signedSwapSource ⊗ₖ Matrix.single (0 : Qubit) (1 : Qubit) 1 := by
    ext ⟨a,i⟩ ⟨b,j⟩
    have he : (((Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℚ)) i j : ℚ) : ℂ) =
        Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) i j := by
      fin_cases i <;> fin_cases j <;> norm_num
    simp [signedSwapSource,Matrix.kroneckerMap_apply,he]
  rw [nativeMatterReadout,rat_map_adjoint,← hK,← Matrix.map_mul,← Matrix.map_mul]
  exact (map_sum (Rat.castHom ℂ) _ _).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem short_clock_words_rat :
    ∀ p q, testReadoutRat (clockRotationRat * controlledZRat * signedSwapRat * clockRotationRat)
        p q = 0 ∧ testReadoutRat (controlledZRat * clockRotationRat * signedSwapRat) p q = 0 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem long_clock_word_rat :
    testReadoutRat (controlledZRat * signedSwapRat * clockRotationRat * controlledZRat *
      clockRotationRatᵀ) (0,0) (1,1) = 12/25 := by
  decide +kernel

/-- On the two-label control the short clock words have zero matter
response, while one longer signed word detects the same matrix unit. -/
theorem signedSwap_clock_word_responses :
    nativeMatterReadout (clockRotationGate * controlledZGate * signedSwapGate *
      clockRotationGate) signedSwapSource (Matrix.single (0 : Qubit) (1 : Qubit) 1) = 0 ∧
    nativeMatterReadout (controlledZGate * clockRotationGate * signedSwapGate)
      signedSwapSource (Matrix.single (0 : Qubit) (1 : Qubit) 1) = 0 ∧
    nativeMatterReadout (controlledZGate * signedSwapGate * clockRotationGate *
      controlledZGate * clockRotationGateᴴ) signedSwapSource (Matrix.single (0 : Qubit) (1 : Qubit) 1)
      (0,0) (1,1) = 12/25 := by
  simp only [signedSwapGate,controlledZGate,clockRotationGate,rat_map_adjoint,← Matrix.map_mul]
  refine ⟨?_,?_,?_⟩
  · ext p q
    rw [signedSwap_test_readout,(short_clock_words_rat p q).1]
    simp
  · ext p q
    rw [signedSwap_test_readout,(short_clock_words_rat p q).2]
    simp
  · rw [signedSwap_test_readout,long_clock_word_rat]
    norm_num

private theorem signedSwap_source_positive : signedSwapSource.PosSemidef := by
  have hr : signedSwapSourceRat * signedSwapSourceRatᵀ = (1/2 : ℚ) • signedSwapSourceRat :=
    Matrix.ext (show ∀ i j : Path, (signedSwapSourceRat * signedSwapSourceRatᵀ) i j =
      ((1/2 : ℚ) • signedSwapSourceRat) i j by decide +kernel)
  have h : signedSwapSource = (2 : ℂ) • (signedSwapSource * signedSwapSourceᴴ) := by
    rw [signedSwapSource,rat_map_adjoint,← Matrix.map_mul,hr]
    ext i j
    simp [Matrix.smul_apply]
  rw [h]
  apply (Matrix.posSemidef_self_mul_conjTranspose _).smul
  norm_num

/-- The bare signed swap and controlled Z generate separable outputs
at arbitrary depth and for every positive mediator preparation. -/
theorem signedSwap_control_alphabet_sep (word : List (CMatrix (Whole Qubit) (Whole Qubit)))
    (hWord : ∀ W ∈ word, W = signedSwapGate ∨ W = controlledZGate)
    (ρ : QMat) (hρ : ρ.PosSemidef) :
    IsPSDProductSum (nativeMatterReadout (word.foldr (· * ·) 1) signedSwapSource ρ) := by
  apply bob_basis_word_sep word _ _ signedSwap_source_positive _ ρ hρ
  · intro W hW p q hpq
    rcases hWord W hW with rfl | rfl
    · have hn : p ≠ ((q.2,q.1.2),q.1.1) := fun e => hpq (congrArg (·.1.2) e)
      simp [signedSwapGate,signedSwapRat,hn]
    · have hn : p ≠ q := fun e => hpq (congrArg (·.1.2) e)
      simp [controlledZGate,controlledZRat,Matrix.diagonal_apply_ne _ hn]
  · intro p q hpq
    have hn : p ≠ q := fun e => hpq (congrArg Prod.snd e)
    simp [signedSwapSource,signedSwapSourceRat,hn,hpq]


open private nativeMatterReadoutLinear from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- A vanishing readout on one visible phase unit makes every
off-label matter response vanish for the same admitted word. -/
theorem ctx_matter_readout_offlabel_zero_of_visible_zero
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (W : Gate B) (hW : W ∈ ctx.G)
    (x y : Label B) (hxy : x ≠ y) (hH : H y x ≠ 0)
    (hZero : nativeMatterReadout W ctx.ω.matrix (Matrix.single x y 1) = 0)
    (i j : Label B) (hij : i ≠ j) :
    nativeMatterReadout W ctx.ω.matrix (Matrix.single i j 1) = 0 := by
  let c := H j i / H y x
  let X := Matrix.single i j (1 : ℂ) - c • Matrix.single x y 1
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
    apply (hk X).2
    refine ⟨fun k => ?_,?_⟩
    · have h₀ : Matrix.single i j (1 : ℂ) k k = 0 :=
        Matrix.single_apply_of_ne _ _ _ _ _ (fun e => hij (e.1.trans e.2.symm))
      have h₁ : Matrix.single x y (1 : ℂ) k k = 0 :=
        Matrix.single_apply_of_ne _ _ _ _ _ (fun e => hxy (e.1.trans e.2.symm))
      simp only [X,Matrix.sub_apply,Matrix.smul_apply,h₀,h₁,smul_zero,sub_zero]
    · simp only [X,Matrix.mul_sub,Matrix.trace_sub,Matrix.mul_smul,Matrix.trace_smul,
        Matrix.trace_mul_single,MulOpposite.op_one,one_smul,smul_eq_mul,c,
        div_mul_cancel₀ _ hH,sub_self]
  let F := nativeMatterReadoutLinear W ctx.ω.matrix
  have hz : F X = 0 := (ctx.hAnn W hW X hX).1
  have hr : F (Matrix.single x y 1) = 0 := hZero
  change F (Matrix.single i j 1) = 0
  simpa only [X,map_sub,map_smul,hr,smul_zero,sub_zero] using hz

/-- Extend a two-label gate by an identical block on each physical order. -/
def replicateOnPhysicalOrders (W : CMatrix (Whole Qubit) (Whole Qubit)) : Gate Qubit :=
  fun p q => if p.2.1 = q.2.1 then W (p.1,p.2.2) (q.1,q.2.2) else 0

private theorem replicateOnPhysicalOrders_mul (U V : CMatrix (Whole Qubit) (Whole Qubit)) :
    replicateOnPhysicalOrders (U * V) = replicateOnPhysicalOrders U * replicateOnPhysicalOrders V := by
  ext p q
  by_cases he : p.2.1 = q.2.1
  · simp only [replicateOnPhysicalOrders,he,if_true,Matrix.mul_apply]
    rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro r _
    rw [Fintype.sum_prod_type]
    symm
    rw [Finset.sum_eq_single p.2.1]
    · simp [he]
    · intro b _ hb
      have hn : q.2.1 ≠ b := fun e => hb (e.symm.trans he.symm)
      simp only [if_neg hn,zero_mul,Finset.sum_const_zero]
    · simp
  · simp only [replicateOnPhysicalOrders,he,if_false,Matrix.mul_apply]
    symm
    apply Finset.sum_eq_zero
    intro k _
    by_cases h : p.2.1 = k.2.1
    · simp [h,show k.2.1 ≠ q.2.1 from fun e => he (h.trans e)]
    · simp [h]

private theorem replicateOnPhysicalOrders_adjoint (W : CMatrix (Whole Qubit) (Whole Qubit)) :
    (replicateOnPhysicalOrders W)ᴴ = replicateOnPhysicalOrders Wᴴ := by
  ext p q
  by_cases h : p.2.1 = q.2.1 <;>
    simp [replicateOnPhysicalOrders,Matrix.conjTranspose_apply,h,eq_comm]

private theorem replicateOnPhysicalOrders_block (W : CMatrix (Whole Qubit) (Whole Qubit))
    (k i : Label Qubit) :
    matterBlock (replicateOnPhysicalOrders W) k i =
      if k.1 = i.1 then matterBlock W k.2 i.2 else 0 := by
  ext p q
  by_cases h : k.1 = i.1 <;> simp [replicateOnPhysicalOrders,matterBlock,h]

private theorem replicateOnPhysicalOrders_readout
    (W : CMatrix (Whole Qubit) (Whole Qubit)) (ω : CMatrix Path Path)
    (a i j : Qubit) :
    nativeMatterReadout (replicateOnPhysicalOrders W) ω (Matrix.single (a,i) (a,j) 1) =
      nativeMatterReadout W ω (Matrix.single i j 1) := by
  rw [nativeMatterReadout_single,nativeMatterReadout_single,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp [replicateOnPhysicalOrders_block]
  · intro b _ h
    simp [replicateOnPhysicalOrders_block,h]
  · simp

private theorem replicateOnPhysicalOrders_cross_zero
    (W : CMatrix (Whole Qubit) (Whole Qubit)) (ω : CMatrix Path Path)
    (i j : Label Qubit) (h : i.1 ≠ j.1) :
    nativeMatterReadout (replicateOnPhysicalOrders W) ω (Matrix.single i j 1) = 0 := by
  rw [nativeMatterReadout_single]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k.1 = i.1
  · have hk' : k.1 ≠ j.1 := fun e => h (hk.symm.trans e)
    simp [replicateOnPhysicalOrders_block,hk']
  · simp [replicateOnPhysicalOrders_block,hk]

/-- The signed-swap control is excluded whenever an admitted clock
conjugates the controlled Z as the rational Bob rotation does.
The proof uses the longer mixed word and one visible cross unit. -/
theorem ctx_no_signedSwap_control_of_clock_conjugation
    (ctx : QuantumContext Qubit) (H : BusMat Qubit)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hω : ctx.ω.matrix = signedSwapSource)
    (x y : Label Qubit) (hxy : x.1 ≠ y.1) (hH : H y x ≠ 0)
    (hg : replicateOnPhysicalOrders signedSwapGate ∈ ctx.G)
    (hh : replicateOnPhysicalOrders controlledZGate ∈ ctx.G)
    (D : Gate Qubit) (hD : D ∈ ctx.G)
    (hConj : D * replicateOnPhysicalOrders controlledZGate * Dᴴ =
      replicateOnPhysicalOrders (clockRotationGate * controlledZGate * clockRotationGateᴴ)) :
    False := by
  let W := controlledZGate * signedSwapGate * clockRotationGate * controlledZGate *
    clockRotationGateᴴ
  have hW : replicateOnPhysicalOrders W ∈ ctx.G := by
    have hDH := ctx.hG_mul _ (ctx.hG_mul _ hD _ hh) _ (ctx.hG_adj _ hD)
    rw [hConj] at hDH
    have he : W = (controlledZGate * signedSwapGate) *
        (clockRotationGate * controlledZGate * clockRotationGateᴴ) := by
      simp only [W,Matrix.mul_assoc]
    rw [he,replicateOnPhysicalOrders_mul,replicateOnPhysicalOrders_mul controlledZGate]
    exact ctx.hG_mul _ (ctx.hG_mul _ hh _ hg) _ hDH
  have hZ := ctx_matter_readout_offlabel_zero_of_visible_zero ctx H hk _ hW x y
    (fun e => hxy (congrArg Prod.fst e)) hH
    (replicateOnPhysicalOrders_cross_zero W ctx.ω.matrix x y hxy)
    (0,0) (0,1) (by decide)
  rw [replicateOnPhysicalOrders_readout,hω] at hZ
  have hz := congrFun (congrFun hZ (0,0)) (1,1)
  change nativeMatterReadout W signedSwapSource (Matrix.single (0 : Qubit) (1 : Qubit) 1) (0,0) (1,1) = 0 at hz
  rw [show nativeMatterReadout W signedSwapSource (Matrix.single (0 : Qubit) (1 : Qubit) 1) (0,0) (1,1) = 12/25
    from signedSwap_clock_word_responses.2.2] at hz
  norm_num at hz

/-- The rational clock itself gives the excluded signed-swap control. -/
theorem ctx_no_signedSwap_control_clock_alphabet
    (ctx : QuantumContext Qubit) (H : BusMat Qubit)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hω : ctx.ω.matrix = signedSwapSource)
    (x y : Label Qubit) (hxy : x.1 ≠ y.1) (hH : H y x ≠ 0)
    (hg : replicateOnPhysicalOrders signedSwapGate ∈ ctx.G)
    (hh : replicateOnPhysicalOrders controlledZGate ∈ ctx.G)
    (hD : replicateOnPhysicalOrders clockRotationGate ∈ ctx.G) : False := by
  apply ctx_no_signedSwap_control_of_clock_conjugation ctx H hk hω x y hxy hH hg hh _ hD
  simp only [replicateOnPhysicalOrders_mul,replicateOnPhysicalOrders_adjoint]

end SignedSwapControl

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedMaster
