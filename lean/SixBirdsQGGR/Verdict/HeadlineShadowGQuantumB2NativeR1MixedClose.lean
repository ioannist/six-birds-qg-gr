import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1Mixed
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12ActiveClose

/-!
# Two-sided temporal tests for unrestricted local letters

Right clock powers select the transported input rectangle. Left clock powers
test the two physical output orders before they are summed. The mixed-word
version retains the two intermediate labels independently.

## Exact controls

The controls use SymPy 1.14.0 with Gaussian rational arithmetic. Labels
are ordered as 00, 01, 10, 11. The input factors, frames and two eigenvalue
choices are those described in the imported mixed module. The six
profiles are mixed-mixed and non-flat Type I with generic and involution
clocks, then classical-classical and nonorthogonal Type II with
involution clocks. In the last two profiles the exact active-slice ranks
on (00,11,01,10) are (3,3,4,4).

On the subspace with bus bit zero, let the two gates be the Cayley
transforms of `K` and `Kᵀ/2`, where
`3K = [[0,1,2,-1],[-1,0,1,1],[-2,-1,0,2],[1,-1,-2,0]]`.
Use identity on bus bit one and the convention
`Cayley(K) = (I-K)⁻¹ (I+K)` in active-major order. Both four-dimensional
blocks are dense. For the phase supported on the pair 00,10, all ten
forbidden units have zero contributions from each output order for
`g`, `gᴴ`, and `h*g` at all clock powers, by disjoint block support.
In all six profiles the additional phase probe `E₀₂-E₂₀` has a nonzero
matter response to `D*h*g*D`. The `(00,00)` matter entry for the mixed
generic profile is
`133863792748145145192493074668 i / 19577603505903432689651123046875`.

A second pair uses fully dense eight-by-eight Cayley gates. For
`0 ≤ a < b < 8` the skew-Hermitian generator at parameter `q` has
upper entries
`(((a+2)*(b+q+2)+q) mod 11 - 5)/19 + i*(((a+q)*(b+4)+1) mod 13 - 6)/23`.
The lower entries are the negative conjugates, and the diagonal is zero.
With `q=2,7` the single-site `D*g*D` test has a nonzero matter
contribution in both output orders on `E₀₁` in all six profiles.
The `D*h*g*D` matter sum on that same unit is nonzero in all six.

For the mixed Site-B spectator, the four factors of `phaseSpectator`
at left and right powers one have rank four in the generic profile and
rank three in the involution profile. After the zero left power has
removed the two orientation sums, the first-power linear map on the
remaining eight active coefficients has rank eight in the generic
profile and six in the involution profile. The same ranks eight and six
hold with the pure Site-A spectator. The joint commutator maps on
four-by-four matrices have ranks twelve and fifteen for the first
generic relative power alone and for the first two together,
respectively. The involution control has rank ten across all powers.

There is also a single-site control that passes all twelve off-diagonal
unit tests. On each order, in its Site-A clock frame, the gate sends
`(active,bus) = (u,b)` to `(b,u)` with factor `(-1)^(u*b)`.
It is self-adjoint. Use the Site-A density
`[[1/2,it],[-it,1/2]]` with `t = 1/7` for a mixed factor and
`t = 1/2` for a pure factor, and retain the stated mixed Site-B factor.
Every real clock frame preserves the equal diagonal, and conjugation by
each diagonal eigenvalue matrix preserves it at every power. In the
clock frame the two bus terms on a same-order off-diagonal unit are
opposite nonzero multiples of the same matter matrix unit. Cross-order
units have disjoint support. These equalities hold symbolically with
indeterminate off-diagonal entries. The same-order active spans have
dimensions three and two for the generic and involution clocks,
respectively. For the input pair 00,01 the Site-A Heisenberg block
with output observable `diag(1,0)` has entry `-84/625` at active
indices 0,0. A fixed mediator-independent Site-B gate leaves the
vanishing unit tests intact. This control preserves the physical
orders, and establishes the failure of the unit-based diagonality
inference. The strict reached comparison remains a separate requirement.

For the Pauli clock branches `X,Z`, the relative powers alternate
between the identity and `X*Z`. The latter is a nonscalar member of
their common commutant even though the two branches fail to commute.

The two biased populations and their exchange give determinant
`2p-1`. The independent exchange on both product factors gives the
tensor determinant `(2p-1)^2 (2q-1)^2`. The corresponding Lean proof
uses the admitted exchanges to extract the individual source slices, then
uses the native product-component prefix transport.

## Two-orientation phase and population controls

For the signed-swap control above, every oriented unit already vanishes
in total matter and in each label population, so both real phase
directions vanish as well. This includes pair 00,01 within one order
and pair 00,11 across orders, for both active densities and clock
choices. A fixed matter-only Site-B rotation preserves these tests.

Let `R(c,s) = [[c,-s],[s,c]]`. On output order zero let Site B apply
`R(3/5,4/5)` on bus zero and `R(5/13,12/13)` on bus one, with
identity on output order one. In the order-preserving word with the
signed swap, only the two orientations of 00,01 can contribute to
off-diagonal matter readout. At left and right power zero the matter
map on the two phase directions has rank two and the populations
vanish. In the other test, let Site B apply `R(5/13,12/13)` to
the order and `R(3/5,4/5)` to its matter while keeping the bus.
On 00,11 the matter sum vanishes for left and right powers zero
and one, while the stacked populations at right powers zero and
one have rank two on the phase directions. These two ranks hold
for both product preparations and both clock choices.

For the generic one-site phase tests the four transported spectator
matrices have rank four at m=1 and n=1,2,3 at both sites, including
the pure spectator. The zero-left-power equations remove the two
orientation sums. The reduced eight-column test then has rank eight.
Three successive positive powers recover the untwisted active term
by the three-frequency recurrence. The one-site population source
pairs over n=0 through 8 have rank six at both sites in both generic
product profiles, also after adjoining the isolated forward target.
The two-by-two spectator trace determinants from modes zero and one
are nonzero in all three spectator cases. The full matter source
pair spans instead have rank nine, increased to ten by the isolated
forward target. This last calculation uses the same nine frequencies
but keeps both matter factors before compression.

With projective involutions the four odd-power spectators have rank
three. Their relation is `V00 + V11 = V01 + V10`. The reduced test
leaves equal weighted orientations in the centralizer of the relative
active clock. Adding the order-zero population trace gives rank seven
with either mixed spectator and rank six with the real pure spectator.
For the classical-classical and nonorthogonal Type-II involutions, use
the active matrix-unit expansion of `ctx_siteA_phase_slice_equation`.
The 64 columns correspond to arbitrary linear maps on active matrices
at two output orders and two orientations. Stacking the four left
and right parity tests gives ranks 34 and 38, respectively, at either
site. Adding the two order populations at both right parities gives
ranks 36 and 38. The orientation-separated readouts have rank 64.
These ranks concern the linear equations before imposing that the
maps arise from a single unitary and its admitted continuations.

## Reached comparison sector certificate

For the generic full-rank mixed-mixed control the two eigenvalue
discriminants are `85/441` and `22929/148225`. The four product
eigenvalues are distinct. In each qubit basis one can compute the
compression using columns `(b, λ-a)` for a Hermitian input with
upper row `(a,b)` and eigenvalues λ. Normalizing these columns makes
no change to the paired ranks. The crossed source columns are the
nine products of the three clock modes on the two sites, paired
with the products in reverse orientation. The frequencies are
distinct, so these have the same span as right powers zero through
eight. Compress each orientation to the same chosen subset of
product eigenlines, and adjoin the forward compressed density with
zero reverse.

The modular certificate uses prime 277 with images 60 for `i`,
36 for the first discriminant square root, and 133 for the second.
The independent square classes of `-1`, 85 and 22929 give the
multiquadratic coefficient ring, and all denominators used in the
compressions are units modulo 277. Nonzero minors therefore certify
the same lower bounds in characteristic zero. The rank pairs before
and after adjoining the target are (2,2) for all four singletons,
(6,6) for the four pairs sharing a product coordinate, (8,8) for
the other two pairs, and (9,10) for all four triples. For a pair
sharing a coordinate, each orientation lies in a three-mode active
space containing its corresponding seed, giving the bound six
even after adjoining the target. For the other pairs the ambient
bound is eight. The triples have nine source columns, so an
augmented minor of size ten certifies failure of this test.
Adjoint gives the reverse-order certificates.

The checked terminal return uses the actual reached reflection to
place each terminal population in one matter sector. The balanced
comparison has two eigenlines in each sector. The six two-line
certificates then suffice for any such reflection. This excludes the
strict branch on four labels at arbitrary depth under the stated
source and comparison hypotheses. For larger buses it excludes
cross-order edges under the same sector test.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedClose

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGQuantumContext HeadlineShadowGQFTExclusion
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeR1Mixed HeadlineShadowGDecision
open HeadlineShadowGQuantumB2NativeR12Master HeadlineShadowGQuantumB2NativeR12Close
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR12ActiveClose

open private matterBlock matterBlock_mul matterBlock_kronecker compressedEffect_commutes_of_reflection diagonal_commute_entry
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private matterBlock_single_conjugation inQuantumShadowKernel_swap_iff
  swapWholeMatrix_localLiftA
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close
open private temporal_conj_block temporal_power_mem temporal_branch_unitary
  local_power_adjoint_mul two_qubit_kronecker_pow
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose
open private eq_zero_of_kronecker_left
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose
open private factoredColumns product_component_prefix component_readout_eq_columns
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose
open private readout_kernelOrbitG_zero
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Master
open private trace_unitary_conj
  partialTraceRight_tensor product_relative_clock_not_commute qubit_sq_trace_identity qubit_centralizer_le_span
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1Mixed

open private paired_clock_eigenframe frame_eigenvalues_unit clockMatterRatios
  clockMatterModes clock_matter_frame_formula three_frequency_recurrence span_of_distinct_frequency_modes
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Master

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private abbrev QMat := CMatrix Qubit Qubit
private abbrev Label (B : Type) := Qubit × B
private abbrev Gate (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)
private abbrev WholeMat (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev unit (i j : Label B) : CMatrix (Label B) (Label B) := Matrix.single i j 1

private abbrev L (ctx : QuantumContext B) (c : Qubit) : CMatrix Path Path :=
  ctx.LA c ⊗ₖ ctx.LB c

private abbrev D (ctx : QuantumContext B) : WholeMat B :=
  sharedTemporalOp ctx.LA ctx.LB

private abbrev temporalInput (ctx : QuantumContext B) (n : ℕ)
    (X : CMatrix (Label B) (Label B)) : WholeMat B :=
  D ctx ^ n * (ctx.ω.matrix ⊗ₖ X) * (D ctx ^ n)ᴴ

private abbrev orderMatter (Y : WholeMat B) (c : Qubit) : CMatrix Path Path :=
  ∑ b : B, matterBlock Y (c,b) (c,b)

omit [DecidableEq B] [Nonempty B] in
private theorem partialTrace_orderMatter (Y : WholeMat B) :
    partialTraceRight Y = orderMatter Y 0 + orderMatter Y 1 := by
  ext p q
  simp [partialTraceRight, orderMatter, matterBlock, Matrix.sum_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem orderMatter_temporal_conj (ctx : QuantumContext B) (n : ℕ)
    (Y : WholeMat B) (c : Qubit) :
    orderMatter (D ctx ^ n * Y * (D ctx ^ n)ᴴ) c =
      L ctx c ^ n * orderMatter Y c * (L ctx c ^ n)ᴴ := by
  simp only [orderMatter, temporal_conj_block, Matrix.mul_sum, Matrix.sum_mul]

/-- The active qubit block of a local gate between two mediator labels. -/
def localLetterBlock (g : Gate B) (i j : Label B) : QMat :=
  g.submatrix (fun a => (a,i)) (fun b => (b,j))

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem liftA_matterBlock (g : Gate B) (i j : Label B) :
    matterBlock (localLiftA g) i j = localLetterBlock g i j ⊗ₖ (1 : QMat) := by
  ext ⟨a,b⟩ ⟨a',b'⟩
  by_cases h : b = b' <;>
    simp [matterBlock, localLetterBlock, Matrix.kroneckerMap_apply, h]

private theorem spectator_summands_zero {I : Type*} [Fintype I]
    (A S : I → QMat) (hS : LinearIndependent ℂ S)
    (h : (∑ r, A r ⊗ₖ S r : CMatrix Path Path) = 0) (r : I) : A r = 0 := by
  ext a b
  have he : ∑ i, A i a b • S i = 0 := by
    ext c d
    have hh := congrFun (congrFun h (a,c)) (b,d)
    simpa only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.zero_apply] using hh
  simpa only [Matrix.zero_apply] using Fintype.linearIndependent_iff.mp hS _ he r

/-- The contribution of output order `c` to the one-site matrix-unit readout. -/
def orderUnitReadout (g : Gate B) (A : QMat) (i j : Label B) (c : Qubit) : QMat :=
  ∑ b : B, localLetterBlock g (c,b) i * A * (localLetterBlock g (c,b) j)ᴴ

/-- Left and right clock powers on any kernel probe for any preparation
and any admitted intermediate word. -/
theorem ctx_two_sided_order_sum (ctx : QuantumContext B)
    (W : WholeMat B) (hW : W ∈ ctx.G)
    (X : CMatrix (Label B) (Label B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (m n : ℕ) :
    let Y := W * temporalInput ctx n X * Wᴴ
    (∑ c : Qubit, L ctx c ^ m * orderMatter Y c * (L ctx c ^ m)ᴴ) = 0 := by
  intro Y
  have h := (ctx.hAnn _ (ctx.hG_mul _
    (ctx.hG_mul _ (temporal_power_mem ctx m) _ hW) _ (temporal_power_mem ctx n)) X hX).1
  have he : partialTraceRight (D ctx ^ m * Y * (D ctx ^ m)ᴴ) = 0 := by
    simpa only [Y, temporalInput, Matrix.conjTranspose_mul, Matrix.mul_assoc] using h
  simpa only [Fin.sum_univ_two, partialTrace_orderMatter, orderMatter_temporal_conj] using he

private theorem unitary_relative_commute_of_conjugation {M : Type*} [Fintype M]
    [DecidableEq M] (U V X : CMatrix M M) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hEq : U * X * Uᴴ = V * X * Vᴴ) :
    Commute X (Uᴴ * V) := by
  show X * (Uᴴ * V) = (Uᴴ * V) * X
  calc
    _ = Uᴴ * (U * X * Uᴴ) * V := by simp only [← Matrix.mul_assoc, hU, Matrix.one_mul]
    _ = Uᴴ * (V * X * Vᴴ) * V := by rw [hEq]
    _ = _ := by simp only [Matrix.mul_assoc, hV, Matrix.mul_one]

/-- The two order contributions cancel at zero left power, and every
positive power preserves their equality after transport. -/
theorem ctx_two_sided_order_commute (ctx : QuantumContext B)
    (W : WholeMat B) (hW : W ∈ ctx.G)
    (X : CMatrix (Label B) (Label B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (m n : ℕ) :
    let Y := W * temporalInput ctx n X * Wᴴ
    orderMatter Y 1 = -orderMatter Y 0 ∧
      Commute (orderMatter Y 0) ((L ctx 0 ^ m)ᴴ * L ctx 1 ^ m) := by
  intro Y
  have hz := ctx_two_sided_order_sum ctx W hW X hX 0 n
  simp only [Fin.sum_univ_two, pow_zero, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one] at hz
  have hNeg : orderMatter Y 1 = -orderMatter Y 0 := eq_neg_of_add_eq_zero_right hz
  refine ⟨hNeg, ?_⟩
  have hm := ctx_two_sided_order_sum ctx W hW X hX m n
  change (∑ c : Qubit, L ctx c ^ m * orderMatter Y c * (L ctx c ^ m)ᴴ) = 0 at hm
  rw [Fin.sum_univ_two, hNeg, mul_neg, neg_mul, ← sub_eq_add_neg] at hm
  exact unitary_relative_commute_of_conjugation (L ctx 0 ^ m) (L ctx 1 ^ m) (orderMatter Y 0)
    (temporal_branch_unitary ctx 0 m).1 (temporal_branch_unitary ctx 1 m).1 (sub_eq_zero.mp hm)

private theorem temporalInput_unit (ctx : QuantumContext B) (n : ℕ) (i j : Label B) :
    temporalInput ctx n (unit i j) = clockedMatter ctx i.1 j.1 n ⊗ₖ unit i j := by
  ext ⟨p,k⟩ ⟨q,l⟩
  change matterBlock (temporalInput ctx n (unit i j)) k l p q =
    matterBlock (clockedMatter ctx i.1 j.1 n ⊗ₖ unit i j) k l p q
  rw [show matterBlock (temporalInput ctx n (unit i j)) k l =
      L ctx k.1 ^ n * matterBlock (ctx.ω.matrix ⊗ₖ unit i j) k l * (L ctx l.1 ^ n)ᴴ
    from temporal_conj_block ctx n _ k l, matterBlock_kronecker, matterBlock_kronecker,
    Matrix.mul_smul, Matrix.smul_mul]
  by_cases h : k = i ∧ l = j
  · rcases h with ⟨rfl,rfl⟩
    rfl
  · have he : unit i j k l = 0 :=
      Matrix.single_apply_of_ne i j (1 : ℂ) k l (fun e => h ⟨e.1.symm,e.2.symm⟩)
    rw [he, zero_smul, zero_smul]

omit [Nonempty B] in
private theorem orderMatter_unit (W : WholeMat B) (Ω : CMatrix Path Path)
    (i j : Label B) (c : Qubit) :
    orderMatter (W * (Ω ⊗ₖ unit i j) * Wᴴ) c =
      ∑ b : B, matterBlock W (c,b) i * Ω * (matterBlock W (c,b) j)ᴴ := by
  simp only [orderMatter, matterBlock_single_conjugation]

private theorem clockedMatter_product (ctx : QuantumContext B)
    (A S : QMat) (hω : ctx.ω.matrix = A ⊗ₖ S) (r t : Qubit) (n : ℕ) :
    clockedMatter ctx r t n =
      (ctx.LA r ^ n * A * (ctx.LA t ^ n)ᴴ) ⊗ₖ
      (ctx.LB r ^ n * S * (ctx.LB t ^ n)ᴴ) := by
  simp only [clockedMatter, hω, two_qubit_kronecker_pow, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul]

omit [Nonempty B] in
private theorem orderMatter_liftA_unit (g : Gate B) (A S : QMat)
    (i j : Label B) (c : Qubit) :
    orderMatter (localLiftA g * ((A ⊗ₖ S) ⊗ₖ unit i j) * (localLiftA g)ᴴ) c =
      orderUnitReadout g A i j c ⊗ₖ S := by
  rw [orderMatter_unit]
  simp only [liftA_matterBlock, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, orderUnitReadout]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]

/-- The two tensor summands in the unrestricted Site-A order test. The
right clocked spectator uses the input orders of both indices. -/
theorem ctx_product_siteA_order_equation (ctx : QuantumContext B)
    (A S : QMat) (hω : ctx.ω.matrix = A ⊗ₖ S)
    (g : Gate B) (hg : localLiftA g ∈ ctx.G)
    (i j : Label B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (unit i j))
    (m n : ℕ) :
    let A' := ctx.LA i.1 ^ n * A * (ctx.LA j.1 ^ n)ᴴ
    let S' := ctx.LB i.1 ^ n * S * (ctx.LB j.1 ^ n)ᴴ
    (∑ c : Qubit,
      (ctx.LA c ^ m * orderUnitReadout g A' i j c * (ctx.LA c ^ m)ᴴ) ⊗ₖ
      (ctx.LB c ^ m * S' * (ctx.LB c ^ m)ᴴ)) = 0 := by
  have h := ctx_two_sided_order_sum ctx (localLiftA g) hg _ hX m n
  simpa only [temporalInput_unit, clockedMatter_product ctx A S hω, orderMatter_liftA_unit,
    two_qubit_kronecker_pow, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul] using h

private theorem pow_conj_zero {U X : QMat} (hU : Uᴴ * U = 1) (m : ℕ)
    (h : U ^ m * X * (U ^ m)ᴴ = 0) : X = 0 := by
  have hu := local_power_adjoint_mul U hU m
  calc
    X = ((U ^ m)ᴴ * U ^ m) * X * ((U ^ m)ᴴ * U ^ m) := by rw [hu, Matrix.one_mul, Matrix.mul_one]
    _ = (U ^ m)ᴴ * (U ^ m * X * (U ^ m)ᴴ) * U ^ m := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]

/-- Linear independence of the two left-transported spectator matrices
separates the order contributions at any right power. No trace or
Hermiticity of the right-transported spectator is required. -/
theorem ctx_product_siteA_split_of_independent (ctx : QuantumContext B)
    (A S : QMat) (hω : ctx.ω.matrix = A ⊗ₖ S)
    (g : Gate B) (hg : localLiftA g ∈ ctx.G)
    (i j : Label B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (unit i j))
    (m n : ℕ)
    (hS : LinearIndependent ℂ (fun c : Qubit => ctx.LB c ^ m *
      (ctx.LB i.1 ^ n * S * (ctx.LB j.1 ^ n)ᴴ) * (ctx.LB c ^ m)ᴴ)) (c : Qubit) :
    orderUnitReadout g (ctx.LA i.1 ^ n * A * (ctx.LA j.1 ^ n)ᴴ) i j c = 0 :=
  pow_conj_zero (ctx.hLA_unit c).1 m (spectator_summands_zero _ _ hS
    (ctx_product_siteA_order_equation ctx A S hω g hg i j hX m n) c)

private theorem two_leaves_independent_of_trace {S T : QMat} (ht : S.trace ≠ 0)
    (he : S.trace = T.trace) (hne : S ≠ T) (V : Qubit → QMat) (h0 : V 0 = S)
    (h1 : V 1 = T) : LinearIndependent ℂ V := by
  apply linearIndependent_fin2.mpr
  rw [h0, h1]
  refine ⟨fun h => ht (by rw [he, h, Matrix.trace_zero]), fun z hz => ?_⟩
  apply hne
  have h := congrArg Matrix.trace hz
  rw [Matrix.trace_smul, smul_eq_mul, ← he] at h
  have hz1 : z = 1 := mul_right_cancel₀ ht (h.trans (one_mul _).symm)
  simpa [hz1] using hz.symm

/-- The normalized spectator dichotomy at a fixed right power. Equal
trace is automatic for same-order probes and at right power zero.
For an opposite-order probe at positive right power, the nonzero trace
is a separate hypothesis. -/
theorem ctx_product_siteA_order_dichotomy (ctx : QuantumContext B)
    (A S : QMat) (hω : ctx.ω.matrix = A ⊗ₖ S)
    (g : Gate B) (hg : localLiftA g ∈ ctx.G)
    (i j : Label B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (unit i j)) (n : ℕ)
    (ht : (ctx.LB i.1 ^ n * S * (ctx.LB j.1 ^ n)ᴴ).trace ≠ 0) :
    let A' := ctx.LA i.1 ^ n * A * (ctx.LA j.1 ^ n)ᴴ
    let S' := ctx.LB i.1 ^ n * S * (ctx.LB j.1 ^ n)ᴴ
    let M := orderUnitReadout g A' i j
    M 1 = -M 0 ∧
      (∀ m : ℕ, Commute (M 0) ((ctx.LA 0 ^ m)ᴴ * ctx.LA 1 ^ m)) ∧
      ((∃ m : ℕ, ctx.LB 0 ^ m * S' * (ctx.LB 0 ^ m)ᴴ ≠
        ctx.LB 1 ^ m * S' * (ctx.LB 1 ^ m)ᴴ) → ∀ c, M c = 0) := by
  intro A' S' M
  let P (c : Qubit) (m : ℕ) := ctx.LA c ^ m
  let R (c : Qubit) (m : ℕ) := ctx.LB c ^ m
  have htr (c : Qubit) (m : ℕ) : (R c m * S' * (R c m)ᴴ).trace = S'.trace :=
    trace_unitary_conj _ _ (local_power_adjoint_mul _ (ctx.hLB_unit c).1 m)
  have hSum (m : ℕ) : (∑ c : Qubit,
      (P c m * M c * (P c m)ᴴ) ⊗ₖ (R c m * S' * (R c m)ᴴ)) = 0 :=
    ctx_product_siteA_order_equation ctx A S hω g hg i j hX m n
  have hEq (m : ℕ) : P 0 m * M 0 * (P 0 m)ᴴ + P 1 m * M 1 * (P 1 m)ᴴ = 0 := by
    have h := congrArg partialTraceRight (hSum m)
    rw [Fin.sum_univ_two] at h
    rw [show partialTraceRight (0 : CMatrix Path Path) = (0 : QMat) by
      ext a b; simp [partialTraceRight]] at h
    have hadd (F T : CMatrix Path Path) :
        partialTraceRight (F + T) = (partialTraceRight F : QMat) + partialTraceRight T := by
      ext a b
      simp only [partialTraceRight, Matrix.add_apply, Finset.sum_add_distrib]
    rw [hadd, partialTraceRight_tensor, partialTraceRight_tensor, htr, htr, ← smul_add] at h
    exact (smul_eq_zero.mp h).resolve_left ht
  have hn : M 1 = -M 0 := eq_neg_of_add_eq_zero_right
    (by simpa only [P, pow_zero, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using hEq 0)
  refine ⟨hn, fun m => ?_, ?_⟩
  · have h := hEq m
    rw [hn, mul_neg, neg_mul, ← sub_eq_add_neg] at h
    exact unitary_relative_commute_of_conjugation _ _ _
      (local_power_adjoint_mul _ (ctx.hLA_unit 0).1 m)
      (local_power_adjoint_mul _ (ctx.hLA_unit 1).1 m) (sub_eq_zero.mp h)
  · rintro ⟨m, hm⟩ c
    exact ctx_product_siteA_split_of_independent ctx A S hω g hg i j hX m n
      (two_leaves_independent_of_trace (by rw [htr]; exact ht)
        ((htr 0 m).trans (htr 1 m).symm) hm _ rfl rfl) c

/-- Populations annul the trace of each output order at every right power. -/
theorem ctx_two_sided_order_trace (ctx : QuantumContext B)
    (W : WholeMat B) (hW : W ∈ ctx.G)
    (X : CMatrix (Label B) (Label B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (n : ℕ) (c : Qubit) :
    (orderMatter (W * temporalInput ctx n X * Wᴴ) c).trace = 0 := by
  have h := ctx_output_order_residual_trace_zero ctx (W * D ctx ^ n)
    (ctx.hG_mul _ hW _ (temporal_power_mem ctx n)) X hX c
  simpa only [outputOrderMatter, orderMatter, temporalInput,
    Matrix.conjTranspose_mul, Matrix.mul_assoc] using h

/-- Each physical label population vanishes on the transported kernel probe
for every admitted intermediate word and every input clock power. -/
theorem ctx_right_temporal_label_population_zero (ctx : QuantumContext B)
    (W : WholeMat B) (hW : W ∈ ctx.G)
    (X : CMatrix (Label B) (Label B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (n : ℕ) (k : Label B) :
    (matterBlock (W * temporalInput ctx n X * Wᴴ) k k).trace = 0 := by
  have he := (ctx.hAnn (W * D ctx ^ n) (ctx.hG_mul _ hW _ (temporal_power_mem ctx n)) X hX).2 k
  rw [compressedEffect_trace_eq_diag_sum] at he
  simpa only [Matrix.trace, Matrix.diag_apply, matterBlock, Matrix.submatrix_apply, temporalInput,
    Matrix.conjTranspose_mul, Matrix.mul_assoc] using he

/-- A scalar common commutant of the relative joint clock powers splits
every admitted intermediate word, also for a nonproduct input. -/
theorem ctx_two_sided_split_of_joint_scalar_commutant (ctx : QuantumContext B)
    (hScalar : ∀ Z : CMatrix Path Path,
      (∀ m : ℕ, Commute Z ((L ctx 0 ^ m)ᴴ * L ctx 1 ^ m)) →
        ∃ z : ℂ, Z = z • (1 : CMatrix Path Path))
    (W : WholeMat B) (hW : W ∈ ctx.G)
    (X : CMatrix (Label B) (Label B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (n : ℕ) (c : Qubit) :
    orderMatter (W * temporalInput ctx n X * Wᴴ) c = 0 := by
  let Y := W * temporalInput ctx n X * Wᴴ
  have h (m : ℕ) := ctx_two_sided_order_commute ctx W hW X hX m n
  obtain ⟨z,hz⟩ := hScalar (orderMatter Y 0) (fun m => (h m).2)
  have htr := ctx_two_sided_order_trace ctx W hW X hX n 0
  change (orderMatter Y 0).trace = 0 at htr
  rw [hz, Matrix.trace_smul, Matrix.trace_one] at htr
  have h4 : (Fintype.card Path : ℂ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hz0 : z = 0 := (smul_eq_zero.mp htr).resolve_right h4
  have h0 : orderMatter Y 0 = 0 := by rw [hz,hz0,zero_smul]
  change orderMatter Y c = 0
  fin_cases c
  · exact h0
  · change orderMatter Y 1 = 0
    rw [(h 0).1, h0, neg_zero]

private theorem product_spectator_trace_ne_zero (ctx : QuantumContext B)
    (A S : QMat) (hω : ctx.ω.matrix = A ⊗ₖ S) : S.trace ≠ 0 := by
  intro ht
  have he := ctx.ω.trace_one
  rw [hω, Matrix.trace_kronecker, ht, mul_zero] at he
  exact zero_ne_one he

private theorem unitary_transport_injective (U V : QMat) (hU : Uᴴ * U = 1)
    (hV : Vᴴ * V = 1) : Function.Injective (fun X : QMat => U * X * Vᴴ) := by
  intro X Y h
  have he := congrArg (fun Z : QMat => Uᴴ * Z * V) h
  have hback (Z : QMat) : Uᴴ * (U * Z * Vᴴ) * V = Z := by
    calc
      _ = (Uᴴ * U) * Z * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
  exact (hback X).symm.trans (he.trans (hback Y))

/-- The projective dichotomy applies at every right power. The surviving
case requires proportional left-transported spectator matrices and
the matching scalar relation on the active order contribution. -/
theorem ctx_product_siteA_projective_dichotomy (ctx : QuantumContext B)
    (A S : QMat) (hω : ctx.ω.matrix = A ⊗ₖ S)
    (g : Gate B) (hg : localLiftA g ∈ ctx.G)
    (i j : Label B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (unit i j))
    (n : ℕ) :
    let A' := ctx.LA i.1 ^ n * A * (ctx.LA j.1 ^ n)ᴴ
    let S' := ctx.LB i.1 ^ n * S * (ctx.LB j.1 ^ n)ᴴ
    let M := orderUnitReadout g A' i j
    M 1 = -M 0 ∧
      ((∀ c, M c = 0) ∨ ∀ m : ℕ, ∃ z : ℂ, z ≠ 0 ∧
        ctx.LB 0 ^ m * S' * (ctx.LB 0 ^ m)ᴴ = z • (ctx.LB 1 ^ m * S' * (ctx.LB 1 ^ m)ᴴ) ∧
        ctx.LA 1 ^ m * M 0 * (ctx.LA 1 ^ m)ᴴ = z • (ctx.LA 0 ^ m * M 0 * (ctx.LA 0 ^ m)ᴴ)) := by
  intro A' S' M
  have hS : S ≠ 0 := fun h => product_spectator_trace_ne_zero ctx A S hω (by rw [h, Matrix.trace_zero])
  have hs' : S' ≠ 0 := by
    intro h
    apply hS
    apply unitary_transport_injective (ctx.LB i.1 ^ n) (ctx.LB j.1 ^ n)
      (local_power_adjoint_mul _ (ctx.hLB_unit i.1).1 _) (local_power_adjoint_mul _ (ctx.hLB_unit j.1).1 _)
    simpa only [Matrix.mul_zero, Matrix.zero_mul] using h
  have h (m : ℕ) := ctx_product_siteA_order_equation ctx A S hω g hg i j hX m n
  have hZero : (M 0 + M 1) ⊗ₖ S' = 0 := by
    rw [Matrix.add_kronecker]
    simpa only [Fin.sum_univ_two, pow_zero, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one] using h 0
  have hNeg : M 1 = -M 0 := eq_neg_of_add_eq_zero_right (eq_zero_of_kronecker_left hs' hZero)
  refine ⟨hNeg, ?_⟩
  by_cases h0 : M 0 = 0
  · left
    intro c
    fin_cases c
    · exact h0
    · change M 1 = 0
      rw [hNeg, h0, neg_zero]
  right
  intro m
  let P (c : Qubit) := ctx.LA c ^ m * M 0 * (ctx.LA c ^ m)ᴴ
  let R (c : Qubit) := ctx.LB c ^ m * S' * (ctx.LB c ^ m)ᴴ
  have hP : P 0 ≠ 0 := fun e => h0 (pow_conj_zero (ctx.hLA_unit 0).1 m e)
  have hR (c : Qubit) : R c ≠ 0 := fun e => hs' (pow_conj_zero (ctx.hLB_unit c).1 m e)
  have he : P 0 ⊗ₖ R 0 = P 1 ⊗ₖ R 1 := by
    have hm := h m
    change (∑ c : Qubit, (ctx.LA c ^ m * M c * (ctx.LA c ^ m)ᴴ) ⊗ₖ R c) = 0 at hm
    rw [Fin.sum_univ_two, hNeg, mul_neg, neg_mul] at hm
    change P 0 ⊗ₖ R 0 + (-P 1) ⊗ₖ R 1 = 0 at hm
    rw [← neg_one_smul ℂ (P 1), Matrix.smul_kronecker, neg_one_smul, ← sub_eq_add_neg] at hm
    exact sub_eq_zero.mp hm
  obtain ⟨a,b,hab⟩ : ∃ a b, P 0 a b ≠ 0 := by
    by_contra! hn
    exact hP (Matrix.ext fun a b => hn a b)
  let z := P 1 a b / P 0 a b
  have hz : R 0 = z • R 1 := by
    ext p q
    have e := congrFun (congrFun he (a,p)) (b,q)
    change P 0 a b * R 0 p q = P 1 a b * R 1 p q at e
    change R 0 p q = (P 1 a b / P 0 a b) * R 1 p q
    field_simp [hab]
    linear_combination e
  have hzne : z ≠ 0 := fun e => hR 0 (by rw [hz,e,zero_smul])
  have hp : (P 1 - z • P 0) ⊗ₖ R 1 = 0 := by
    rw [hz, Matrix.kronecker_smul] at he
    ext ⟨u,v⟩ ⟨p,q⟩
    have e := congrFun (congrFun he (u,v)) (p,q)
    simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul, Matrix.zero_apply] at e ⊢
    linear_combination -e
  exact ⟨z,hzne,hz,sub_eq_zero.mp (eq_zero_of_kronecker_left (hR 1) hp)⟩

/-- When two relative active powers fail to commute, the centralizer
constraint and the population trace rule force the active residual to zero. -/
theorem ctx_product_siteA_split_of_noncommuting_relative_powers (ctx : QuantumContext B)
    (A S : QMat) (hω : ctx.ω.matrix = A ⊗ₖ S)
    (g : Gate B) (hg : localLiftA g ∈ ctx.G)
    (i j : Label B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (unit i j))
    (n m k : ℕ) (ht : (ctx.LB i.1 ^ n * S * (ctx.LB j.1 ^ n)ᴴ).trace ≠ 0)
    (hNC : ¬ Commute ((ctx.LA 0 ^ m)ᴴ * ctx.LA 1 ^ m) ((ctx.LA 0 ^ k)ᴴ * ctx.LA 1 ^ k))
    (c : Qubit) :
    orderUnitReadout g (ctx.LA i.1 ^ n * A * (ctx.LA j.1 ^ n)ᴴ) i j c = 0 := by
  let A' := ctx.LA i.1 ^ n * A * (ctx.LA j.1 ^ n)ᴴ
  let S' := ctx.LB i.1 ^ n * S * (ctx.LB j.1 ^ n)ᴴ
  let M := orderUnitReadout g A' i j
  have he := ctx_product_siteA_order_dichotomy ctx A S hω g hg i j hX n ht
  obtain ⟨z,hz⟩ := qubit_scalar_of_two_trace_commutator_tests _ _ (M 0) hNC
    ((trace_commutator_tests_iff_commute _ _).mpr (he.2.1 m).symm)
    ((trace_commutator_tests_iff_commute _ _).mpr (he.2.1 k).symm)
  have htr := ctx_two_sided_order_trace ctx (localLiftA g) hg (unit i j) hX n 0
  rw [temporalInput_unit, clockedMatter_product ctx A S hω, orderMatter_liftA_unit,
    Matrix.trace_kronecker] at htr
  change (M 0).trace * S'.trace = 0 at htr
  have hz0 : (M 0).trace = 0 := (mul_eq_zero.mp htr).resolve_right ht
  rw [hz, Matrix.trace_smul, Matrix.trace_one] at hz0
  have h2 : (Fintype.card Qubit : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h0 : M 0 = 0 := by rw [hz, (smul_eq_zero.mp hz0).resolve_right h2, zero_smul]
  change M c = 0
  fin_cases c
  · exact h0
  · change M 1 = 0
    have hn : M 1 = -M 0 := he.1
    rw [hn, h0, neg_zero]

private theorem product_spectator_nonscalar (ctx : QuantumContext B)
    (A S : QMat) (hA : A.PosSemidef) (hS : S.PosSemidef)
    (hω : ctx.ω.matrix = A ⊗ₖ S) (z : ℂ) : S ≠ z • (1 : QMat) := by
  intro he
  have hz : 0 ≤ z := by
    simpa only [he, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      using hS.diag_nonneg (i := (0 : Qubit))
  apply ctx_typeI_scalar_siteB_excluded ctx (z • A) (hA.smul hz)
  rw [hω, he, Matrix.kronecker_smul, Matrix.smul_kronecker]

private theorem product_spectator_distinguished (ctx : QuantumContext B)
    (A S : QMat) (hA : A.PosSemidef) (hS : S.PosSemidef)
    (hω : ctx.ω.matrix = A ⊗ₖ S) :
    ctx.LB 0 * S * (ctx.LB 0)ᴴ ≠ ctx.LB 1 * S * (ctx.LB 1)ᴴ := by
  intro he
  exact product_relative_clock_not_commute ctx A S hA hS (product_spectator_nonscalar ctx A S hA hS hω) hω
    (unitary_relative_commute_of_conjugation _ _ _ (ctx.hLB_unit 1).1 (ctx.hLB_unit 0).1 he.symm)

private theorem product_spectator_independent (ctx : QuantumContext B)
    (A S : QMat) (hA : A.PosSemidef) (hS : S.PosSemidef)
    (hω : ctx.ω.matrix = A ⊗ₖ S) :
    LinearIndependent ℂ (fun c : Qubit => ctx.LB c * S * (ctx.LB c)ᴴ) := by
  have htr (c : Qubit) := trace_unitary_conj (ctx.LB c) S (ctx.hLB_unit c).1
  exact two_leaves_independent_of_trace
    (by rw [htr]; exact product_spectator_trace_ne_zero ctx A S hω)
    ((htr 0).trans (htr 1).symm) (product_spectator_distinguished ctx A S hA hS hω) _ rfl rfl

/-- For a positive product preparation the native ray guard already forces
separation at left power one and right power zero. -/
theorem ctx_product_siteA_order_split (ctx : QuantumContext B)
    (A S : QMat) (hA : A.PosSemidef) (hS : S.PosSemidef)
    (hω : ctx.ω.matrix = A ⊗ₖ S)
    (g : Gate B) (hg : localLiftA g ∈ ctx.G)
    (i j : Label B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (unit i j)) (c : Qubit) :
    orderUnitReadout g A i j c = 0 := by
  have h := product_spectator_independent ctx A S hA hS hω
  have he := ctx_product_siteA_split_of_independent ctx A S hω g hg i j hX 1 0
  simp only [pow_one, pow_zero, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at he
  exact he h c

/-- The native ray guard gives the corresponding zero-right-power split
for arbitrary Site-B letters. -/
theorem ctx_product_siteB_order_split (ctx : QuantumContext B)
    (A S : QMat) (hA : A.PosSemidef) (hS : S.PosSemidef) (hω : ctx.ω.matrix = A ⊗ₖ S)
    (g : Gate B) (hg : localLiftB g ∈ ctx.G)
    (i j : Label B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (unit i j)) (c : Qubit) :
    orderUnitReadout g S i j c = 0 := by
  have hω' : ctx.swap.ω.matrix = S ⊗ₖ A := by
    change swapPathMatrix ctx.ω.matrix = _
    rw [hω, swapPathMatrix_kronecker]
  have hg' : localLiftA g ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftA g) ∈ ctx.G
    rwa [swapWholeMatrix_localLiftA]
  exact ctx_product_siteA_order_split ctx.swap S A hS hA hω' g hg' i j
    ((inQuantumShadowKernel_swap_iff ctx _).mpr hX) c

private def otherOrder (a : Qubit) : Qubit := if a = 0 then 1 else 0

private theorem flip_spectator_transport (K : Qubit → QMat)
    (hSq : ∀ a, K a ^ 2 = K 0 ^ 2) (a c : Qubit) :
    K c * K a = K (otherOrder a) * K (otherOrder c) := by
  have h := (hSq 1).symm
  rw [pow_two, pow_two] at h
  fin_cases a <;> fin_cases c <;> simp [otherOrder,h]

private theorem transport_flip_independent (V : Qubit → QMat) (hV : LinearIndependent ℂ V)
    (U W : QMat) (hU : Uᴴ * U = 1) (hW : Wᴴ * W = 1) :
    LinearIndependent ℂ (fun c : Qubit => U * V (otherOrder c) * Wᴴ) := by
  apply Fintype.linearIndependent_iff.mpr
  intro v h c
  have hsum : U * (v 0 • V 1 + v 1 • V 0) * Wᴴ = 0 := by
    simpa only [Fin.sum_univ_two, otherOrder, if_pos rfl, if_neg (by decide : (1 : Qubit) ≠ 0),
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul] using h
  have he : v 0 • V 1 + v 1 • V 0 = 0 := by
    calc
      _ = (Uᴴ * U) * (v 0 • V 1 + v 1 • V 0) * (Wᴴ * W) := by
        rw [hU, hW, Matrix.one_mul, Matrix.mul_one]
      _ = Uᴴ * (U * (v 0 • V 1 + v 1 • V 0) * Wᴴ) * W := by
        simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hsum, Matrix.mul_zero, Matrix.zero_mul]
  have hV' : ∀ a, v (otherOrder a) = 0 := by
    apply Fintype.linearIndependent_iff.mp hV
    simpa only [Fin.sum_univ_two, otherOrder, if_pos rfl, if_neg (by decide : (1 : Qubit) ≠ 0),
      add_comm] using he
  fin_cases c
  · exact hV' 1
  · exact hV' 0

private theorem two_sided_common_square_period
    {M : Type*} [Fintype M] [DecidableEq M] (U V X : CMatrix M M) (z : ℂ)
    (hU : U ^ 2 = z • (1 : CMatrix M M)) (hV : V ^ 2 = z • (1 : CMatrix M M))
    (hz : z * star z = 1) (n : ℕ) :
    U ^ (n + 2) * X * (V ^ (n + 2))ᴴ = U ^ n * X * (V ^ n)ᴴ := by
  rw [pow_add, pow_add, hU, hV, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.mul_one, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hz, one_smul]

/-- A common spectator clock square propagates separation from right powers
zero and one to every right power, including opposite-order probes of
trace zero. The active clock can be arbitrary. -/
theorem ctx_product_siteA_involution_spectator_split (ctx : QuantumContext B)
    (A S : QMat) (hA : A.PosSemidef) (hS : S.PosSemidef)
    (hω : ctx.ω.matrix = A ⊗ₖ S)
    (z : ℂ) (hz : z * star z = 1) (hSq : ∀ a, ctx.LB a ^ 2 = z • (1 : QMat))
    (g : Gate B) (hg : localLiftA g ∈ ctx.G)
    (i j : Label B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (unit i j))
    (n : ℕ) (c : Qubit) :
    orderUnitReadout g (ctx.LA i.1 ^ n * A * (ctx.LA j.1 ^ n)ᴴ) i j c = 0 := by
  let F (k : ℕ) (d : Qubit) :=
    ctx.LB d * (ctx.LB i.1 ^ k * S * (ctx.LB j.1 ^ k)ᴴ) * (ctx.LB d)ᴴ
  have h0 : LinearIndependent ℂ (F 0) := by
    simpa only [F, pow_zero, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      using product_spectator_independent ctx A S hA hS hω
  have h1 : LinearIndependent ℂ (F 1) := by
    have hh := transport_flip_independent (F 0) h0 _ _
      (ctx.hLB_unit (otherOrder i.1)).1 (ctx.hLB_unit (otherOrder j.1)).1
    have he (a d : Qubit) := flip_spectator_transport ctx.LB
      (fun q => (hSq q).trans (hSq 0).symm) a d
    have hF : F 1 = fun d => ctx.LB (otherOrder i.1) * F 0 (otherOrder d) *
        (ctx.LB (otherOrder j.1))ᴴ := by
      funext d
      simp only [F, pow_zero, pow_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      calc
        _ = (ctx.LB d * ctx.LB i.1) * S * (ctx.LB d * ctx.LB j.1)ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = _ := by rw [he i.1 d, he j.1 d]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rwa [← hF] at hh
  have hind (k : ℕ) : LinearIndependent ℂ (F k) := by
    induction k using Nat.twoStepInduction with
    | zero => exact h0
    | one => exact h1
    | more k ih _ =>
      have he : F (k + 2) = F k := by
        funext d
        dsimp only [F]
        rw [two_sided_common_square_period _ _ _ z (hSq i.1) (hSq j.1) hz]
      rw [he]
      exact ih
  exact ctx_product_siteA_split_of_independent ctx A S hω g hg i j hX 1 n
    (by simpa only [pow_one] using hind n) c

/-- Site B satisfies the same all-right-power split with the Site-A
spectator clock. -/
theorem ctx_product_siteB_involution_spectator_split (ctx : QuantumContext B)
    (A S : QMat) (hA : A.PosSemidef) (hS : S.PosSemidef)
    (hω : ctx.ω.matrix = A ⊗ₖ S)
    (z : ℂ) (hz : z * star z = 1) (hSq : ∀ a, ctx.LA a ^ 2 = z • (1 : QMat))
    (g : Gate B) (hg : localLiftB g ∈ ctx.G)
    (i j : Label B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (unit i j))
    (n : ℕ) (c : Qubit) :
    orderUnitReadout g (ctx.LB i.1 ^ n * S * (ctx.LB j.1 ^ n)ᴴ) i j c = 0 := by
  have hω' : ctx.swap.ω.matrix = S ⊗ₖ A := by
    change swapPathMatrix ctx.ω.matrix = _
    rw [hω, swapPathMatrix_kronecker]
  have hg' : localLiftA g ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftA g) ∈ ctx.G
    rwa [swapWholeMatrix_localLiftA]
  exact ctx_product_siteA_involution_spectator_split ctx.swap S A hS hA hω'
    z hz hSq g hg' i j ((inQuantumShadowKernel_swap_iff ctx _).mpr hX) n c

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem liftB_matterBlock (g : Gate B) (i j : Label B) :
    matterBlock (localLiftB g) i j = (1 : QMat) ⊗ₖ localLetterBlock g i j := by
  ext ⟨a,b⟩ ⟨a',b'⟩
  by_cases h : a = a' <;>
    simp [matterBlock, localLetterBlock, Matrix.kroneckerMap_apply, h]

/-- The matter block of Site B after Site A, with intermediate labels
retained prior to tracing the output. -/
def mixedWordBlock (g h : Gate B) (k i : Label B) : CMatrix Path Path :=
  ∑ l : Label B, localLetterBlock g l i ⊗ₖ localLetterBlock h k l

omit [DecidableEq B] [Nonempty B] in
private theorem mixedWordBlock_eq (g h : Gate B) (k i : Label B) :
    matterBlock (localLiftB h * localLiftA g) k i = mixedWordBlock g h k i := by
  rw [matterBlock_mul]
  apply Finset.sum_congr rfl
  intro l _
  rw [liftA_matterBlock, liftB_matterBlock, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- The contribution of an input matrix unit to a single output order in
`h*g*D^n`, for an arbitrary matter preparation. -/
def mixedOrderUnit (ctx : QuantumContext B) (g h : Gate B) (i j : Label B)
    (n : ℕ) (c : Qubit) : CMatrix Path Path :=
  ∑ b : B, mixedWordBlock g h (c,b) i * clockedMatter ctx i.1 j.1 n *
    (mixedWordBlock g h (c,b) j)ᴴ

private theorem mixedOrderUnit_eq (ctx : QuantumContext B)
    (g h : Gate B) (i j : Label B) (n : ℕ) (c : Qubit) :
    let W := localLiftB h * localLiftA g
    orderMatter (W * temporalInput ctx n (unit i j) * Wᴴ) c =
      mixedOrderUnit ctx g h i j n c := by
  simp only [temporalInput_unit, orderMatter_unit, mixedWordBlock_eq, mixedOrderUnit]

/-- The full `D^m*h*g*D^n` matter equation on any invisible matrix unit. -/
theorem ctx_mixed_word_order_equation (ctx : QuantumContext B)
    (g h : Gate B) (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (i j : Label B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (unit i j))
    (m n : ℕ) :
    (∑ c : Qubit, L ctx c ^ m * mixedOrderUnit ctx g h i j n c * (L ctx c ^ m)ᴴ) = 0 := by
  have he := ctx_two_sided_order_sum ctx _ (ctx.hG_mul _ hh _ hg) _ hX m n
  simpa only [mixedOrderUnit_eq] using he

/-- The mixed word also annuls each resolved label population of an
invisible unit. A further left clock leaves each of these traces unchanged. -/
theorem ctx_mixed_word_unit_population_zero (ctx : QuantumContext B)
    (g h : Gate B) (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (i j : Label B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (unit i j))
    (n : ℕ) (k : Label B) :
    (mixedWordBlock g h k i * clockedMatter ctx i.1 j.1 n *
      (mixedWordBlock g h k j)ᴴ).trace = 0 := by
  simpa only [temporalInput_unit, matterBlock_single_conjugation, mixedWordBlock_eq] using
    ctx_right_temporal_label_population_zero ctx _ (ctx.hG_mul _ hh _ hg) _ hX n k

/-- The product expansion retains two independently summed intermediate
labels of the mixed word. -/
theorem mixedOrderUnit_product (ctx : QuantumContext B)
    (A S : QMat) (hω : ctx.ω.matrix = A ⊗ₖ S) (g h : Gate B)
    (i j : Label B) (n : ℕ) (c : Qubit) :
    let A' := ctx.LA i.1 ^ n * A * (ctx.LA j.1 ^ n)ᴴ
    let S' := ctx.LB i.1 ^ n * S * (ctx.LB j.1 ^ n)ᴴ
    mixedOrderUnit ctx g h i j n c =
      ∑ b : B, ∑ k : Label B, ∑ l : Label B,
        (localLetterBlock g k i * A' * (localLetterBlock g l j)ᴴ) ⊗ₖ
        (localLetterBlock h (c,b) k * S' * (localLetterBlock h (c,b) l)ᴴ) := by
  simp only [mixedOrderUnit, mixedWordBlock, clockedMatter_product ctx A S hω,
    Matrix.conjTranspose_sum, Matrix.conjTranspose_kronecker, Matrix.sum_mul,
    Matrix.mul_sum, ← Matrix.mul_kronecker_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact Finset.sum_comm

omit [Nonempty B] in
private theorem trace_mul_unit (H : CMatrix (Label B) (Label B)) (i j : Label B) :
    (H * unit i j).trace = H j i := by
  rw [Matrix.trace_mul_comm]
  exact Matrix.trace_single_mul _ _ _ _ |>.trans (one_mul _)

/-- In the strict one-phase kernel, an off-diagonal unit is invisible
when its transposed phase entry vanishes. -/
theorem offdiag_unit_kernel (ctx : QuantumContext B)
    (H : CMatrix (Label B) (Label B))
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i j : Label B) (hij : i ≠ j) (hz : H j i = 0) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (unit i j) := by
  refine (hKer _).mpr ⟨fun k => ?_, (trace_mul_unit H i j).trans hz⟩
  exact Matrix.single_apply_of_ne i j 1 k k (fun e => hij (e.1.trans e.2.symm))

private theorem phase_probe_kernel (ctx : QuantumContext B)
    (H : CMatrix (Label B) (Label B))
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i j : Label B) (hij : i ≠ j) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (H i j • unit i j - H j i • unit j i) := by
  apply (hKer _).mpr
  constructor
  · intro k
    have h1 : unit i j k k = 0 :=
      Matrix.single_apply_of_ne i j 1 k k (fun e => hij (e.1.trans e.2.symm))
    have h2 : unit j i k k = 0 :=
      Matrix.single_apply_of_ne j i 1 k k (fun e => hij (e.2.trans e.1.symm))
    simp only [Matrix.sub_apply, Matrix.smul_apply, h1, h2, smul_zero, sub_zero]
  · rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, trace_mul_unit, trace_mul_unit]
    simp [smul_eq_mul, mul_comm]

private theorem orderMatter_input_sub (ctx : QuantumContext B) (W : WholeMat B) (n : ℕ)
    (U V : CMatrix (Label B) (Label B)) (x y : ℂ) (c : Qubit) :
    orderMatter (W * temporalInput ctx n (x • U - y • V) * Wᴴ) c =
      x • orderMatter (W * temporalInput ctx n U * Wᴴ) c -
      y • orderMatter (W * temporalInput ctx n V * Wᴴ) c := by
  have h : ctx.ω.matrix ⊗ₖ (x • U - y • V) =
      x • (ctx.ω.matrix ⊗ₖ U) - y • (ctx.ω.matrix ⊗ₖ V) := by
    ext ⟨p,i⟩ ⟨q,j⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  ext a b
  simp only [temporalInput, h, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, orderMatter, matterBlock, Matrix.sum_apply, Matrix.submatrix_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, Finset.mul_sum]

/-- The mixed-word test on the remaining phase probe of an edge. This
uses both orientations even when neither matrix unit is in the kernel. -/
theorem ctx_mixed_word_phase_order_equation (ctx : QuantumContext B)
    (H : CMatrix (Label B) (Label B))
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g h : Gate B) (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (i j : Label B) (hij : i ≠ j) (m n : ℕ) :
    (∑ c : Qubit, L ctx c ^ m *
      (H i j • mixedOrderUnit ctx g h i j n c - H j i • mixedOrderUnit ctx g h j i n c) *
      (L ctx c ^ m)ᴴ) = 0 := by
  have he := ctx_two_sided_order_sum ctx _ (ctx.hG_mul _ hh _ hg) _
    (phase_probe_kernel ctx H hKer i j hij) m n
  simpa only [orderMatter_input_sub, mixedOrderUnit_eq] using he

/-- Common projective squares at both sites make the whole transported
source periodic in the right power even when the source is nonproduct. -/
theorem ctx_clockedMatter_period_two (ctx : QuantumContext B)
    (zA zB : ℂ) (hzA : zA * star zA = 1) (hzB : zB * star zB = 1)
    (hA : ∀ a, ctx.LA a ^ 2 = zA • (1 : QMat))
    (hB : ∀ b, ctx.LB b ^ 2 = zB • (1 : QMat))
    (a b : Qubit) (n : ℕ) :
    clockedMatter ctx a b (n + 2) = clockedMatter ctx a b n := by
  have hSq (c : Qubit) : L ctx c ^ 2 = (zA * zB) • (1 : CMatrix Path Path) := by
    change (ctx.LA c ⊗ₖ ctx.LB c) ^ 2 = _
    rw [two_qubit_kronecker_pow, hA, hB, Matrix.smul_kronecker, Matrix.kronecker_smul,
      Matrix.one_kronecker_one, smul_smul]
  have hz : (zA * zB) * star (zA * zB) = 1 := by
    rw [star_mul', mul_mul_mul_comm, hzA, hzB, mul_one]
  exact two_sided_common_square_period _ _ _ (zA * zB) (hSq a) (hSq b) hz n

/-- For a common-square involution clock the individual mixed-word
summands are determined by the parities of both exponents. -/
theorem mixedOrderUnit_transport_mod_two (ctx : QuantumContext B)
    (zA zB : ℂ) (hzA : zA * star zA = 1) (hzB : zB * star zB = 1)
    (hA : ∀ a, ctx.LA a ^ 2 = zA • (1 : QMat))
    (hB : ∀ b, ctx.LB b ^ 2 = zB • (1 : QMat))
    (g h : Gate B) (i j : Label B) (m n : ℕ) (c : Qubit) :
    L ctx c ^ m * mixedOrderUnit ctx g h i j n c * (L ctx c ^ m)ᴴ =
      L ctx c ^ (m % 2) * mixedOrderUnit ctx g h i j (n % 2) c * (L ctx c ^ (m % 2))ᴴ := by
  have hn : mixedOrderUnit ctx g h i j n c = mixedOrderUnit ctx g h i j (n % 2) c := by
    induction n using Nat.twoStepInduction with
    | zero => rfl
    | one => rfl
    | more n ih _ =>
      change (∑ b : B, mixedWordBlock g h (c,b) i * clockedMatter ctx i.1 j.1 (n + 2) *
        (mixedWordBlock g h (c,b) j)ᴴ) = _
      simp only [ctx_clockedMatter_period_two ctx zA zB hzA hzB hA hB, show (n + 2) % 2 = n % 2 by omega]
      exact ih
  rw [hn]
  clear hn
  let Z := mixedOrderUnit ctx g h i j (n % 2) c
  change L ctx c ^ m * Z * (L ctx c ^ m)ᴴ = L ctx c ^ (m % 2) * Z * (L ctx c ^ (m % 2))ᴴ
  have hSq : L ctx c ^ 2 = (zA * zB) • (1 : CMatrix Path Path) := by
    change (ctx.LA c ⊗ₖ ctx.LB c) ^ 2 = _
    rw [two_qubit_kronecker_pow, hA, hB, Matrix.smul_kronecker, Matrix.kronecker_smul,
      Matrix.one_kronecker_one, smul_smul]
  have hz : (zA * zB) * star (zA * zB) = 1 := by
    rw [star_mul', mul_mul_mul_comm, hzA, hzB, mul_one]
  induction m using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more m ih _ =>
    rw [two_sided_common_square_period _ _ _ _ hSq hSq hz, show (m + 2) % 2 = m % 2 by omega]
    exact ih

/-- Four spectator matrices, indexed by output order and orientation of
the input pair. Orientation zero uses `i,j` and orientation one uses
`j,i`. -/
def phaseSpectator (ctx : QuantumContext B) (S : QMat) (i j : Label B) (m n : ℕ)
    (p : Qubit × Qubit) : QMat :=
  ctx.LB p.1 ^ m *
    (if p.2 = 0 then ctx.LB i.1 ^ n * S * (ctx.LB j.1 ^ n)ᴴ
      else ctx.LB j.1 ^ n * S * (ctx.LB i.1 ^ n)ᴴ) * (ctx.LB p.1 ^ m)ᴴ

/-- Independent spectator matrices remove the two orientations of a
visible phase edge from the one-site matter readout, at the tested
right power and in each output order. -/
theorem ctx_product_siteA_phase_order_split (ctx : QuantumContext B)
    (A S : QMat) (hω : ctx.ω.matrix = A ⊗ₖ S)
    (H : CMatrix (Label B) (Label B))
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : Gate B) (hg : localLiftA g ∈ ctx.G)
    (i j : Label B) (hij : i ≠ j) (hEdge : H i j ≠ 0 ∧ H j i ≠ 0)
    (m n : ℕ) (hS : LinearIndependent ℂ (phaseSpectator ctx S i j m n))
    (c : Qubit) :
    orderUnitReadout g (ctx.LA i.1 ^ n * A * (ctx.LA j.1 ^ n)ᴴ) i j c = 0 ∧
    orderUnitReadout g (ctx.LA j.1 ^ n * A * (ctx.LA i.1 ^ n)ᴴ) j i c = 0 := by
  let P (c : Qubit) := ctx.LA c ^ m
  let M (i j : Label B) := orderUnitReadout g (ctx.LA i.1 ^ n * A * (ctx.LA j.1 ^ n)ᴴ) i j
  let F (p : Qubit × Qubit) :=
    if p.2 = 0 then H i j • (P p.1 * M i j p.1 * (P p.1)ᴴ)
    else (-H j i) • (P p.1 * M j i p.1 * (P p.1)ᴴ)
  let V := phaseSpectator ctx S i j m n
  have he := ctx_two_sided_order_sum ctx _ hg _ (phase_probe_kernel ctx H hKer i j hij) m n
  have hterm (c : Qubit) :
      L ctx c ^ m *
        (H i j • (M i j c ⊗ₖ (ctx.LB i.1 ^ n * S * (ctx.LB j.1 ^ n)ᴴ)) -
          H j i • (M j i c ⊗ₖ (ctx.LB j.1 ^ n * S * (ctx.LB i.1 ^ n)ᴴ))) *
        (L ctx c ^ m)ᴴ =
      ∑ a : Qubit, F (c,a) ⊗ₖ V (c,a) := by
    rw [Fin.sum_univ_two, Matrix.mul_sub, Matrix.sub_mul]
    simp only [F, V, phaseSpectator, P, if_pos rfl, if_neg (by decide : (1 : Qubit) ≠ 0),
      if_true, two_qubit_kronecker_pow, Matrix.conjTranspose_kronecker, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_kronecker, ← Matrix.mul_kronecker_mul]
    rw [sub_eq_add_neg, neg_smul]
  have hz : (∑ p, F p ⊗ₖ V p) = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [orderMatter_input_sub, temporalInput_unit, clockedMatter_product ctx A S hω,
      orderMatter_liftA_unit, ← hterm, M] at he ⊢
    exact he
  have hF (p : Qubit × Qubit) := spectator_summands_zero F V hS hz p
  have h0 := hF (c,0)
  have h1 := hF (c,1)
  simp only [F, if_pos rfl] at h0
  simp only [F, if_neg (by decide : (1 : Qubit) ≠ 0)] at h1
  exact ⟨pow_conj_zero (ctx.hLA_unit c).1 m ((smul_eq_zero.mp h0).resolve_left hEdge.1),
    pow_conj_zero (ctx.hLA_unit c).1 m ((smul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr hEdge.2))⟩

section PreparationControls

/-- Active Site-A matter controls implemented without a mediator action. -/
def siteAMatterControls (ctx : QuantumContext B) : Set QMat :=
  {U | localLiftA (U ⊗ₖ (1 : CMatrix (Label B) (Label B))) ∈ ctx.G}

/-- Active Site-B matter controls implemented without a mediator action. -/
def siteBMatterControls (ctx : QuantumContext B) : Set QMat :=
  {U | localLiftB (U ⊗ₖ (1 : CMatrix (Label B) (Label B))) ∈ ctx.G}

/-- The complex span of preparations reached by the specified matter controls. -/
def localPreparationSpan (K : Set QMat) (S : QMat) : Submodule ℂ QMat :=
  Submodule.span ℂ {Y | ∃ U ∈ K, Y = U * S * Uᴴ}

/-- The identity makes the original density an accessible preparation. -/
theorem localPreparationSpan_contains_preparation (K : Set QMat) (hOne : (1 : QMat) ∈ K)
    (S : QMat) : S ∈ localPreparationSpan K S :=
  Submodule.subset_span ⟨1,hOne,by simp⟩

theorem one_mem_siteAMatterControls (ctx : QuantumContext B) :
    (1 : QMat) ∈ siteAMatterControls ctx := by
  change localLiftA ((1 : QMat) ⊗ₖ (1 : CMatrix (Label B) (Label B))) ∈ ctx.G
  rw [localLiftA_kronecker, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  exact ctx.hG_one

theorem one_mem_siteBMatterControls (ctx : QuantumContext B) :
    (1 : QMat) ∈ siteBMatterControls ctx := by
  change localLiftB ((1 : QMat) ⊗ₖ (1 : CMatrix (Label B) (Label B))) ∈ ctx.G
  rw [localLiftB_kronecker, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  exact ctx.hG_one

/-- The two biased mixtures related by a matter exchange resolve their two
components. This uses only the initial preparation and the admitted exchange. -/
theorem localPreparationSpan_of_biased_exchange (K : Set QMat) (hOne : (1 : QMat) ∈ K)
    (P Q U : QMat) (hU : U ∈ K)
    (p q : ℝ) (hSum : p + q = 1) (hNe : p ≠ q)
    (hExchange : U * (p • P + q • Q) * Uᴴ = p • Q + q • P) :
    P ∈ localPreparationSpan K (p • P + q • Q) ∧
      Q ∈ localPreparationSpan K (p • P + q • Q) := by
  let V := localPreparationSpan K (p • P + q • Q)
  have h0 : p • P + q • Q ∈ V :=
    Submodule.subset_span ⟨1,hOne,by simp⟩
  have h1 : p • Q + q • P ∈ V :=
    Submodule.subset_span ⟨U,hU,hExchange.symm⟩
  let z : ℂ := (p : ℂ) * (p : ℂ) - (q : ℂ) * (q : ℂ)
  have hz : z ≠ 0 := by
    have he : p * p - q * q = p - q := by nlinarith [congrArg (fun x : ℝ => (p - q) * x) hSum]
    have hreal : p * p - q * q ≠ 0 := he ▸ sub_ne_zero.mpr hNe
    intro h
    apply hreal
    change (p : ℂ) * (p : ℂ) - (q : ℂ) * (q : ℂ) = 0 at h
    exact_mod_cast h
  have hX (F T : QMat) :
      (p : ℂ) • (p • F + q • T) - (q : ℂ) • (p • T + q • F) = z • F := by
    ext a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
      Complex.real_smul, smul_eq_mul, z]
    ring
  have hx := V.sub_mem (V.smul_mem (p : ℂ) h0) (V.smul_mem (q : ℂ) h1)
  have hy := V.sub_mem (V.smul_mem (p : ℂ) h1) (V.smul_mem (q : ℂ) h0)
  rw [hX P Q] at hx
  rw [hX Q P] at hy
  exact ⟨by simpa only [inv_smul_smul₀ hz] using V.smul_mem z⁻¹ hx,
    by simpa only [inv_smul_smul₀ hz] using V.smul_mem z⁻¹ hy⟩

/-- For a two-component source the supported slices are accessible
either from the identity in the pure case or from a biased exchange. -/
theorem localPreparationSpan_of_pure_or_exchange (K : Set QMat) (hOne : (1 : QMat) ∈ K)
    (P : Qubit → QMat) (p : Qubit → ℝ) (hSum : p 0 + p 1 = 1)
    (hCase : p 0 = 0 ∨ p 1 = 0 ∨ (p 0 ≠ p 1 ∧ ∃ U ∈ K,
      U * (p 0 • P 0 + p 1 • P 1) * Uᴴ = p 0 • P 1 + p 1 • P 0))
    (i : Qubit) (hi : p i ≠ 0) :
    P i ∈ localPreparationSpan K (∑ j, p j • P j) := by
  rw [Fin.sum_univ_two]
  rcases hCase with h0 | h1 | ⟨hne,U,hU,hEx⟩
  · have h : p 1 = 1 := by simpa only [h0, zero_add] using hSum
    rw [h0, h, zero_smul, one_smul, zero_add]
    fin_cases i
    · exact (hi h0).elim
    · exact localPreparationSpan_contains_preparation K hOne _
  · have h : p 0 = 1 := by simpa only [h1, add_zero] using hSum
    rw [h1, h, zero_smul, one_smul, add_zero]
    fin_cases i
    · exact localPreparationSpan_contains_preparation K hOne _
    · exact (hi h1).elim
  · have he := localPreparationSpan_of_biased_exchange K hOne (P 0) (P 1) U hU
      (p 0) (p 1) hSum hne hEx
    fin_cases i
    · exact he.1
    · exact he.2

/-- Independently accessible local preparation slices combine to give an
actual signed-group kernel-orbit probe on the original mediator carrier. -/
theorem ctx_product_preparation_slices_mem_kernelOrbitG (ctx : QuantumContext B)
    (A S : QMat) (hω : ctx.ω.matrix = A ⊗ₖ S)
    (P Q : QMat) (hP : P ∈ localPreparationSpan (siteAMatterControls ctx) A)
    (hQ : Q ∈ localPreparationSpan (siteBMatterControls ctx) S)
    (X : CMatrix (Label B) (Label B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    (P ⊗ₖ Q) ⊗ₖ X ∈ kernelOrbitG ctx := by
  let O := kernelOrbitG ctx
  have hSeed (U V : QMat) (hU : U ∈ siteAMatterControls ctx) (hV : V ∈ siteBMatterControls ctx) :
      (((U * A * Uᴴ) ⊗ₖ (V * S * Vᴴ)) ⊗ₖ X) ∈ O := by
    let J : CMatrix (Label B) (Label B) := 1
    have hW : localLiftA (U ⊗ₖ J) * localLiftB (V ⊗ₖ J) ∈ ctx.G := ctx.hG_mul _ hU _ hV
    apply Submodule.subset_span
    refine ⟨_, hW, X, hX, ?_⟩
    rw [hω, localLiftA_kronecker, localLiftB_kronecker]
    simp only [← Matrix.mul_kronecker_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, J, Matrix.one_mul, Matrix.mul_one]
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨U,hU,rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hQ
    · rintro _ ⟨V,hV,rfl⟩
      exact hSeed U V hU hV
    · simp only [Matrix.kronecker_zero, Matrix.zero_kronecker, Submodule.zero_mem]
    · intro Y Z _ _ hY hZ
      simpa only [Matrix.kronecker_add, Matrix.add_kronecker] using O.add_mem hY hZ
    · intro z Y _ hY
      simpa only [Matrix.kronecker_smul, Matrix.smul_kronecker] using O.smul_mem z hY
  · simp only [Matrix.zero_kronecker, Submodule.zero_mem]
  · intro Y Z _ _ hY hZ
    simpa only [Matrix.add_kronecker] using O.add_mem hY hZ
  · intro z Y _ hY
    simpa only [Matrix.smul_kronecker] using O.smul_mem z hY

private abbrev qubitProjector (u : Qubit → ℂ) : QMat :=
  Matrix.vecMulVec u (star u)

private theorem product_projector_tensor (u v : Qubit → ℂ) :
    Matrix.vecMulVec (fun p : Path => u p.1 * v p.2) (star (fun p : Path => u p.1 * v p.2)) =
      qubitProjector u ⊗ₖ qubitProjector v := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, star_mul', Matrix.kroneckerMap_apply]
  ring

private theorem factored_readout_sep {C N : Type} [Fintype C] [DecidableEq C] [Fintype N]
    (a b : C → Qubit → ℂ) (E : CMatrix C N) (hE : E * Eᴴ = 1)
    (X : CMatrix C C) (hX : X.PosSemidef) :
    let V := factoredColumns (fun j p => a j p.1 * b j p.2) E
    IsPSDProductSum (partialTraceRight (V * X * Vᴴ)) := by
  let u (j : C) (p : Path) := a j p.1 * b j p.2
  let V := factoredColumns u E
  change IsPSDProductSum (partialTraceRight (V * X * Vᴴ))
  refine ⟨C, inferInstance, fun j => X j j • qubitProjector (a j), fun j => qubitProjector (b j),
    fun j => (Matrix.posSemidef_vecMulVec_self_star _).smul (hX.diag_nonneg (i := j)),
    fun j => Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  have he (i j : C) : (∑ k, E i k * star (E j k)) = (1 : CMatrix C C) i j :=
    congrFun (congrFun hE i) j
  ext p q
  have hsum : (partialTraceRight (V * X * Vᴴ)) p q =
      ∑ j : C, ∑ i : C, (u i p * X i j * star (u j q)) * ∑ k, E i k * star (E j k) := by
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

private theorem product_component_sep (ctx : QuantumContext B) (α β : Qubit → ℂ)
    (ψ : Path → ℂ) (hProd : ψ = fun p => α p.1 * β p.2) (hψ : ψ ≠ 0)
    (H : CMatrix (Label B) (Label B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hAnn : ∀ W ∈ ctx.G, ∀ X, (∀ i, X i i = 0) → (H * X).trace = 0 →
      nativeMatterReadout W (Matrix.vecMulVec ψ (star ψ)) X = 0)
    (c : GraphComp H hH) (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρ : CMatrix (Label B) (Label B)) (hρ : ρ.PosSemidef) :
    IsPSDProductSum (nativeMatterReadout (localCircuit word) (Matrix.vecMulVec ψ (star ψ))
      (componentBlock (compOf H hH) c ρ)) := by
  obtain ⟨T,_,_,E,hE,a,b,hV⟩ :=
    product_component_prefix ctx α β ψ hProd hψ H hH hDiag hAnn c word hWord
  rw [component_readout_eq_columns ψ _ H hH c ρ, hV]
  let C := {i // compOf H hH i = c}
  let X : CMatrix C C := ρ.submatrix Subtype.val Subtype.val
  have hX : X.PosSemidef := hρ.submatrix _
  have he := factored_readout_sep a b E hE (T * X * Tᴴ) (hX.mul_mul_conjTranspose_same T)
  simpa only [X, Matrix.conjTranspose_mul, Matrix.mul_assoc] using he

private theorem product_sum_terminal_sep (ctx : QuantumContext B)
    {I : Type} [Fintype I] (u v : I → Qubit → ℂ)
    (hKet : ∀ i, (fun p : Path => u i p.1 * v i p.2) ≠ 0)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hω : ctx.ω.matrix = ∑ i, w i • (qubitProjector (u i) ⊗ₖ qubitProjector (v i)))
    (H : CMatrix (Label B) (Label B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hOrbit : ∀ i, w i ≠ 0 → ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X →
      (qubitProjector (u i) ⊗ₖ qubitProjector (v i)) ⊗ₖ X ∈ kernelOrbitG ctx)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) (ρ : Density (Label B)) :
    IsPSDProductSum (terminalMatter ctx ρ.matrix) := by
  rw [(ctx_terminalMatter_componentPinch ctx H hH hKer ρ).2]
  refine Finset.sum_induction _ IsPSDProductSum (fun _ _ => isPSDProductSum_add)
    isPSDProductSum_zero fun c _ => ?_
  let Z := componentBlock (compOf H hH) c ρ.matrix
  let Ω (i : I) : CMatrix Path Path := qubitProjector (u i) ⊗ₖ qubitProjector (v i)
  let F : CMatrix Path Path →ₗ[ℂ] CMatrix Path Path :=
    { toFun := fun Y => partialTraceRightLinear (Label B) (ctx.T * (Y ⊗ₖ Z) * ctx.Tᴴ)
      map_add' := fun Y T => by
        simp only [Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul, map_add]
      map_smul' := fun z Y => by
        simp only [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, map_smul, RingHom.id_apply] }
  change IsPSDProductSum (F ctx.ω.matrix)
  have he : F ctx.ω.matrix = ∑ i, (w i : ℂ) • F (Ω i) := by
    have hwc : ctx.ω.matrix = ∑ i, (w i : ℂ) • Ω i := by
      rw [hω]
      ext a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Ω]
    rw [hwc, map_sum]
    simp only [map_smul]
  rw [he]
  refine Finset.sum_induction _ IsPSDProductSum (fun _ _ => isPSDProductSum_add)
    isPSDProductSum_zero fun i _ => ?_
  by_cases hwi : w i = 0
  · simpa only [hwi, Complex.ofReal_zero, zero_smul] using isPSDProductSum_zero
  apply isPSDProductSum_smul (hw i)
  let ψ (p : Path) := u i p.1 * v i p.2
  have hψ : Matrix.vecMulVec ψ (star ψ) = Ω i := product_projector_tensor _ _
  have hs := product_component_sep ctx (u i) (v i) ψ rfl (hKet i) H hH hDiag
    (fun W hW X hd ht => by
      rw [hψ]
      exact readout_kernelOrbitG_zero ctx W hW _ (hOrbit i hwi X ((hKer X).mpr ⟨hd,ht⟩)))
    c word hWord ρ.matrix ρ.positive
  rw [hT, hψ] at hs
  exact hs

/-- Product preparations with locally accessible pure slices give separability for
the original terminal word. Every admitted letter can be an arbitrary
local unitary. The span hypotheses concern additional admitted matter
controls and the pure slices of the two preparation factors. -/
theorem ctx_product_terminal_sep_of_preparation_controls (ctx : QuantumContext B)
    {I J : Type} [Fintype I] [Fintype J] (u : I → Qubit → ℂ) (v : J → Qubit → ℂ)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0)
    (p : I → ℝ) (q : J → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hω : ctx.ω.matrix = (∑ i, p i • qubitProjector (u i)) ⊗ₖ (∑ j, q j • qubitProjector (v j)))
    (hA : ∀ i, p i ≠ 0 → qubitProjector (u i) ∈
      localPreparationSpan (siteAMatterControls ctx) (∑ i, p i • qubitProjector (u i)))
    (hB : ∀ j, q j ≠ 0 → qubitProjector (v j) ∈
      localPreparationSpan (siteBMatterControls ctx) (∑ j, q j • qubitProjector (v j)))
    (H : CMatrix (Label B) (Label B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) (ρ : Density (Label B)) :
    IsPSDProductSum (terminalMatter ctx ρ.matrix) := by
  refine product_sum_terminal_sep ctx
    (fun t : I × J => u t.1) (fun t => v t.2) ?_ (fun t => p t.1 * q t.2)
    (fun t => mul_nonneg (hp t.1) (hq t.2)) ?_ H hH hDiag hKer ?_ word hWord hT ρ
  · intro t h
    have ha : ∃ a, u t.1 a ≠ 0 := by
      by_contra! hn
      exact hu t.1 (funext hn)
    have hb : ∃ b, v t.2 b ≠ 0 := by
      by_contra! hn
      exact hv t.2 (funext hn)
    obtain ⟨a,ha⟩ := ha
    obtain ⟨b,hb⟩ := hb
    exact mul_ne_zero ha hb (congrFun h (a,b))
  · rw [hω, Fintype.sum_prod_type]
    ext ⟨a,b⟩ ⟨c,d⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
      Complex.real_smul, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · intro t ht X hX
    change p t.1 * q t.2 ≠ 0 at ht
    exact ctx_product_preparation_slices_mem_kernelOrbitG ctx _ _ hω _ _
      (hA t.1 fun he => ht (by rw [he, zero_mul]))
      (hB t.2 fun he => ht (by rw [he, mul_zero])) X hX

/-- The reached native output is PPT and excludes the literal positive
GIE threshold when both local source factors have accessible pure slices. -/
theorem quantum_model_product_ppt_not_gie_of_preparation_controls
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    {I J : Type} [Fintype I] [Fintype J] (u : I → Qubit → ℂ) (v : J → Qubit → ℂ)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0)
    (p : I → ℝ) (q : J → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hω : ctx.ω.matrix = (∑ i, p i • qubitProjector (u i)) ⊗ₖ (∑ j, q j • qubitProjector (v j)))
    (hA : ∀ i, p i ≠ 0 → qubitProjector (u i) ∈
      localPreparationSpan (siteAMatterControls ctx) (∑ i, p i • qubitProjector (u i)))
    (hB : ∀ j, q j ≠ 0 → qubitProjector (v j) ∈
      localPreparationSpan (siteBMatterControls ctx) (∑ j, q j • qubitProjector (v j)))
    (H : CMatrix (Label B) (Label B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) (ρ : Density (Label B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix) :
    (Classification.partialTranspose
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix).PosSemidef ∧
      ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  have hPPT : (Classification.partialTranspose
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix).PosSemidef := by
    rw [hOut]
    exact isPSDProductSum_ppt (ctx_product_terminal_sep_of_preparation_controls ctx u v hu hv
      p q hp hq hω hA hB H hH hDiag hKer word hWord hT ρ)
  exact ⟨hPPT, not_gie_of_ppt_return m hPPT⟩

/-- Arbitrary-depth separability, including Type I and mixed-mixed sources,
when each mixed factor admits its own mediator-independent exchange.
A pure factor needs only the identity. -/
theorem ctx_product_terminal_sep_of_pure_or_exchanged_factors (ctx : QuantumContext B)
    (u v : Qubit → Qubit → ℂ) (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (p q : Qubit → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hpsum : p 0 + p 1 = 1) (hqsum : q 0 + q 1 = 1)
    (hω : ctx.ω.matrix = (∑ i, p i • qubitProjector (u i)) ⊗ₖ (∑ j, q j • qubitProjector (v j)))
    (hA : p 0 = 0 ∨ p 1 = 0 ∨ (p 0 ≠ p 1 ∧ ∃ U ∈ siteAMatterControls ctx,
      U * (p 0 • qubitProjector (u 0) + p 1 • qubitProjector (u 1)) * Uᴴ =
        p 0 • qubitProjector (u 1) + p 1 • qubitProjector (u 0)))
    (hB : q 0 = 0 ∨ q 1 = 0 ∨ (q 0 ≠ q 1 ∧ ∃ U ∈ siteBMatterControls ctx,
      U * (q 0 • qubitProjector (v 0) + q 1 • qubitProjector (v 1)) * Uᴴ =
        q 0 • qubitProjector (v 1) + q 1 • qubitProjector (v 0)))
    (H : CMatrix (Label B) (Label B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) (ρ : Density (Label B)) :
    IsPSDProductSum (terminalMatter ctx ρ.matrix) :=
  ctx_product_terminal_sep_of_preparation_controls ctx u v hu hv p q hp hq hω
    (localPreparationSpan_of_pure_or_exchange _ (one_mem_siteAMatterControls ctx) _ p hpsum hA)
    (localPreparationSpan_of_pure_or_exchange _ (one_mem_siteBMatterControls ctx) _ q hqsum hB)
    H hH hDiag hKer word hWord hT ρ

end PreparationControls

section PhaseOrientations

/-- The forward orientation and its reverse share one invisible phase probe
in the strict kernel. -/
def phaseProbe (H : CMatrix (Label B) (Label B)) (i j : Label B) :
    CMatrix (Label B) (Label B) :=
  H i j • unit i j - H j i • unit j i

theorem ctx_phaseProbe_mem_kernel (ctx : QuantumContext B)
    (H : CMatrix (Label B) (Label B))
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i j : Label B) (hij : i ≠ j) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (phaseProbe H i j) :=
  phase_probe_kernel ctx H hKer i j hij

/-- The population at an individual destination from one oriented matrix unit
after the right clock. -/
def unitPopulation (ctx : QuantumContext B) (W : WholeMat B) (i j k : Label B) (n : ℕ) : ℂ :=
  (matterBlock W k i * clockedMatter ctx i.1 j.1 n * (matterBlock W k j)ᴴ).trace

private def temporalBlockLinear (ctx : QuantumContext B) (W : WholeMat B) (n : ℕ) (k : Label B) :
    CMatrix (Label B) (Label B) →ₗ[ℂ] CMatrix Path Path where
  toFun X := matterBlock (W * temporalInput ctx n X * Wᴴ) k k
  map_add' X Y := by
    ext p q
    simp only [temporalInput, Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul,
      matterBlock, Matrix.submatrix_apply, Matrix.add_apply]
  map_smul' z X := by
    ext p q
    simp only [temporalInput, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul,
      matterBlock, Matrix.submatrix_apply, Matrix.smul_apply, RingHom.id_apply]

private theorem temporalBlockLinear_unit (ctx : QuantumContext B)
    (W : WholeMat B) (n : ℕ) (i j k : Label B) :
    temporalBlockLinear ctx W n k (unit i j) =
      matterBlock W k i * clockedMatter ctx i.1 j.1 n * (matterBlock W k j)ᴴ := by
  change matterBlock (W * temporalInput ctx n (unit i j) * Wᴴ) k k = _
  rw [temporalInput_unit, matterBlock_single_conjugation]

/-- The two orientations of a phase have matching weighted population at
every destination of an arbitrary admitted word, at every right power. -/
theorem ctx_phase_population_equation (ctx : QuantumContext B)
    (H : CMatrix (Label B) (Label B))
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (W : WholeMat B) (hW : W ∈ ctx.G)
    (i j k : Label B) (hij : i ≠ j) (n : ℕ) :
    H i j * unitPopulation ctx W i j k n = H j i * unitPopulation ctx W j i k n := by
  have he := ctx_right_temporal_label_population_zero ctx W hW _
    (ctx_phaseProbe_mem_kernel ctx H hKer i j hij) n k
  change (temporalBlockLinear ctx W n k (phaseProbe H i j)).trace = 0 at he
  simpa only [phaseProbe, map_sub, map_smul, temporalBlockLinear_unit, Matrix.trace_sub,
    Matrix.trace_smul, smul_eq_mul, sub_eq_zero, unitPopulation] using he

private abbrev factorAt (K : Qubit → QMat) (A : QMat) (a b : Qubit) (n : ℕ) : QMat :=
  K a ^ n * A * (K b ^ n)ᴴ

private abbrev conjugateAt (K : Qubit → QMat) (a : Qubit) (n : ℕ) (A : QMat) : QMat :=
  K a ^ n * A * (K a ^ n)ᴴ

/-- The paired active source matrices seen by a one-site population probe.
Tracing the spectator weights each temporal orientation before projection. -/
def phasePopulationSource (KA KS : Qubit → QMat) (A S : QMat)
    (a b : Qubit) (n : ℕ) : QMat × QMat :=
  ((factorAt KS S a b n).trace • factorAt KA A a b n,
    (factorAt KS S b a n).trace • factorAt KA A b a n)

/-- A source-only span for the population orientation test. -/
def phasePopulationSpan (KA KS : Qubit → QMat) (A S : QMat) (a b : Qubit) :
    Submodule ℂ (QMat × QMat) :=
  Submodule.span ℂ (Set.range (phasePopulationSource KA KS A S a b))

private theorem paired_functionals_split {E : Type*} [AddCommGroup E] [Module ℂ E]
    (src : ℕ → E × E) (u : E) (l r : E →ₗ[ℂ] ℂ)
    (x y : ℂ) (hx : x ≠ 0)
    (hEq : ∀ n, x * l (src n).1 = y * r (src n).2)
    (hSpan : (u, 0) ∈ Submodule.span ℂ (Set.range src)) :
    l u = 0 := by
  let P := (LinearMap.fst ℂ E E)
  let Q := (LinearMap.snd ℂ E E)
  let F : E × E →ₗ[ℂ] ℂ := x • (l.comp P) - y • (r.comp Q)
  have hF : Submodule.span ℂ (Set.range src) ≤ LinearMap.ker F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    apply LinearMap.mem_ker.mpr
    exact sub_eq_zero.mpr (hEq n)
  have hk := LinearMap.mem_ker.mp (hF hSpan)
  have he : x * l u = 0 := by
    change x * l u - y * r 0 = 0 at hk
    simpa only [map_zero, mul_zero, sub_zero] using hk
  exact (mul_eq_zero.mp he).resolve_left hx

private theorem phase_population_functionals_split
    (KA KS : Qubit → QMat) (A S : QMat) (a b : Qubit) (l r : QMat →ₗ[ℂ] ℂ)
    (x y : ℂ) (hx : x ≠ 0)
    (hEq : ∀ n, x * l (phasePopulationSource KA KS A S a b n).1 =
      y * r (phasePopulationSource KA KS A S a b n).2)
    (hSpan : (S.trace • A, 0) ∈ phasePopulationSpan KA KS A S a b) :
    l (S.trace • A) = 0 :=
  paired_functionals_split (phasePopulationSource KA KS A S a b) _ l r x y hx hEq hSpan

private def activePopulationLinear {M : Type*} [Fintype M] (U V : CMatrix M M) :
    CMatrix M M →ₗ[ℂ] ℂ where
  toFun X := (U * X * Vᴴ).trace
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
  map_smul' z X := by simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, RingHom.id_apply]

private theorem siteA_unitPopulation_eq (ctx : QuantumContext B)
    (A S : QMat) (hω : ctx.ω.matrix = A ⊗ₖ S) (g : Gate B)
    (i j k : Label B) (n : ℕ) :
    unitPopulation ctx (localLiftA g) i j k n =
      activePopulationLinear (localLetterBlock g k i) (localLetterBlock g k j)
        (phasePopulationSource ctx.LA ctx.LB A S i.1 j.1 n).1 := by
  change unitPopulation ctx (localLiftA g) i j k n =
    (localLetterBlock g k i *
      ((factorAt ctx.LB S i.1 j.1 n).trace • factorAt ctx.LA A i.1 j.1 n) *
      (localLetterBlock g k j)ᴴ).trace
  simp only [unitPopulation, liftA_matterBlock, clockedMatter_product ctx A S hω,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.trace_kronecker, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_comm]

/-- If the paired source span contains the forward trace-weighted input
with zero reverse component, the reached population on that edge must
vanish at every destination of an admitted Site-A letter. -/
theorem ctx_product_siteA_phase_population_split (ctx : QuantumContext B)
    (A S : QMat) (hω : ctx.ω.matrix = A ⊗ₖ S)
    (H : CMatrix (Label B) (Label B))
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : Gate B) (hg : localLiftA g ∈ ctx.G)
    (i j k : Label B) (hij : i ≠ j) (he : H i j ≠ 0)
    (hSpan : (S.trace • A, 0) ∈ phasePopulationSpan ctx.LA ctx.LB A S i.1 j.1) :
    unitPopulation ctx (localLiftA g) i j k 0 = 0 := by
  let l := activePopulationLinear (localLetterBlock g k i) (localLetterBlock g k j)
  let r := activePopulationLinear (localLetterBlock g k j) (localLetterBlock g k i)
  have hTest (n : ℕ) :
      H i j * l (phasePopulationSource ctx.LA ctx.LB A S i.1 j.1 n).1 =
        H j i * r (phasePopulationSource ctx.LA ctx.LB A S i.1 j.1 n).2 := by
    have hh := ctx_phase_population_equation ctx H hKer _ hg i j k hij n
    rw [siteA_unitPopulation_eq ctx A S hω, siteA_unitPopulation_eq ctx A S hω] at hh
    exact hh
  have hz := phase_population_functionals_split ctx.LA ctx.LB A S i.1 j.1 l r
    (H i j) (H j i) he hTest hSpan
  rw [siteA_unitPopulation_eq ctx A S hω]
  simpa only [phasePopulationSource, factorAt, pow_zero, Matrix.conjTranspose_one, Matrix.one_mul,
    Matrix.mul_one, l] using hz

private theorem unitPopulation_zero_power_eq_effect (ctx : QuantumContext B)
    (W : WholeMat B) (i j k : Label B) :
    unitPopulation ctx W i j k 0 = (compressedEffect ctx.ω.matrix W k * unit i j).trace := by
  rw [compressedEffect_trace_eq_diag_sum]
  have he := matterBlock_single_conjugation W ctx.ω.matrix i j k
  rw [unitPopulation, clockedMatter, pow_zero, pow_zero, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one, ← he]
  rfl

/-- A single-side terminal reproduces neither a strict phase edge nor its
required population when the clock source span isolates that edge. The
local matrix can itself be an arbitrarily long same-site circuit. -/
theorem ctx_product_siteA_terminal_no_phase_edge_of_population_span (ctx : QuantumContext B)
    (A S : QMat) (hω : ctx.ω.matrix = A ⊗ₖ S)
    (H : CMatrix (Label B) (Label B)) (hH : H.IsHermitian)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : Gate B) (hT : ctx.T = localLiftA g) (i j : Label B) (hij : i ≠ j)
    (hSpan : (S.trace • A, 0) ∈ phasePopulationSpan ctx.LA ctx.LB A S i.1 j.1) :
    H i j = 0 := by
  by_contra he
  have hg : localLiftA g ∈ ctx.G := hT ▸ ctx.hT_mem
  have hk : InQuantumShadowKernel ctx.ω.matrix ctx.T (unit i j) := by
    constructor
    · intro k
      rw [hT, ← unitPopulation_zero_power_eq_effect]
      exact ctx_product_siteA_phase_population_split ctx A S hω H hKer g hg i j k hij he hSpan
    · intro c
      rw [trace_orderProj_mul]
      exact Finset.sum_eq_zero fun k _ =>
        Matrix.single_apply_of_ne i j 1 (c,k) (c,k) (fun e => hij (e.1.trans e.2.symm))
  have hz := (hKer _).mp hk |>.2
  rw [trace_mul_unit] at hz
  apply he
  have hr := congrFun (congrFun hH.eq i) j
  simpa only [Matrix.conjTranspose_apply, hz, star_zero] using hr.symm

/-- The four population equations are identical under exchange of sites.
This returns the Site-B terminal exclusion on the original mediator labels. -/
theorem ctx_product_siteB_terminal_no_phase_edge_of_population_span (ctx : QuantumContext B)
    (A S : QMat) (hω : ctx.ω.matrix = A ⊗ₖ S)
    (H : CMatrix (Label B) (Label B)) (hH : H.IsHermitian)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : Gate B) (hT : ctx.T = localLiftB g) (i j : Label B) (hij : i ≠ j)
    (hSpan : (A.trace • S, 0) ∈ phasePopulationSpan ctx.LB ctx.LA S A i.1 j.1) :
    H i j = 0 := by
  have hω' : ctx.swap.ω.matrix = S ⊗ₖ A := by
    change swapPathMatrix ctx.ω.matrix = _
    rw [hω, swapPathMatrix_kronecker]
  have hT' : ctx.swap.T = localLiftA g := by
    change swapWholeMatrix ctx.T = _
    rw [hT, ← swapWholeMatrix_localLiftA, swapWholeMatrix_involutive]
  exact ctx_product_siteA_terminal_no_phase_edge_of_population_span ctx.swap S A hω' H hH
    (fun X => (inQuantumShadowKernel_swap_iff ctx X).trans (hKer X)) g hT' i j hij hSpan

end PhaseOrientations

section ReducedPhase

private theorem kronecker_sub_qubit (A S T : QMat) :
    A ⊗ₖ (S - T) = A ⊗ₖ S - A ⊗ₖ T := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, mul_sub]

private theorem sub_kronecker_qubit (S T A : QMat) :
    (S - T) ⊗ₖ A = S ⊗ₖ A - T ⊗ₖ A := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, sub_mul]

private theorem neg_kronecker_qubit (A S : QMat) : (-A) ⊗ₖ S = -(A ⊗ₖ S) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.neg_apply, neg_mul]

/-- The active residual on one orientation, including its coefficient in
the strict phase probe. The reverse orientation is obtained by exchanging
the source labels. -/
def weightedPhaseOrder (ctx : QuantumContext B) (A : QMat)
    (H : CMatrix (Label B) (Label B)) (g : Gate B) (i j : Label B) (n : ℕ) (c : Qubit) :
    QMat :=
  H i j • orderUnitReadout g (factorAt ctx.LA A i.1 j.1 n) i j c

private theorem phase_unit_tensor_conjugation (KA KS : Qubit → QMat) (c : Qubit)
    (m : ℕ) (P Q : QMat) :
    (KA c ⊗ₖ KS c) ^ m * (P ⊗ₖ Q) * ((KA c ⊗ₖ KS c) ^ m)ᴴ =
      conjugateAt KA c m P ⊗ₖ conjugateAt KS c m Q := by
  simp only [two_qubit_kronecker_pow, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]

/-- The exact four-term order and orientation equation at any pair of
clock powers for a one-site letter. -/
theorem ctx_product_siteA_weighted_phase_equation (ctx : QuantumContext B)
    (A S : QMat) (hω : ctx.ω.matrix = A ⊗ₖ S)
    (H : CMatrix (Label B) (Label B))
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : Gate B) (hg : localLiftA g ∈ ctx.G)
    (i j : Label B) (hij : i ≠ j) (m n : ℕ) :
    (∑ c : Qubit,
      ((conjugateAt ctx.LA c m (weightedPhaseOrder ctx A H g i j n c) ⊗ₖ
        phaseSpectator ctx S i j m n (c,0)) -
       (conjugateAt ctx.LA c m (weightedPhaseOrder ctx A H g j i n c) ⊗ₖ
        phaseSpectator ctx S i j m n (c,1)))) = 0 := by
  have he := ctx_two_sided_order_sum ctx _ hg _ (phase_probe_kernel ctx H hKer i j hij) m n
  simp only [orderMatter_input_sub, temporalInput_unit, clockedMatter_product ctx A S hω,
    orderMatter_liftA_unit, ← Matrix.smul_kronecker, Matrix.mul_sub, Matrix.sub_mul,
    phase_unit_tensor_conjugation] at he
  simpa only [weightedPhaseOrder, phaseSpectator, if_pos rfl,
    if_neg (by decide : (1 : Qubit) ≠ 0)] using he

/-- Independent forward and reverse input spectators already give zero
sum over the two output orders for each orientation separately. -/
theorem ctx_product_siteA_phase_order_sums_zero (ctx : QuantumContext B)
    (A S : QMat) (hω : ctx.ω.matrix = A ⊗ₖ S)
    (H : CMatrix (Label B) (Label B))
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : Gate B) (hg : localLiftA g ∈ ctx.G)
    (i j : Label B) (hij : i ≠ j) (n : ℕ)
    (hInd : LinearIndependent ℂ (![factorAt ctx.LB S i.1 j.1 n,
      factorAt ctx.LB S j.1 i.1 n] : Qubit → QMat)) :
    weightedPhaseOrder ctx A H g i j n 1 = -weightedPhaseOrder ctx A H g i j n 0 ∧
      weightedPhaseOrder ctx A H g j i n 1 = -weightedPhaseOrder ctx A H g j i n 0 := by
  let F := weightedPhaseOrder ctx A H g i j n
  let R := weightedPhaseOrder ctx A H g j i n
  let V := (![factorAt ctx.LB S i.1 j.1 n, factorAt ctx.LB S j.1 i.1 n] : Qubit → QMat)
  let P := (![F 0 + F 1,-(R 0 + R 1)] : Qubit → QMat)
  have he := ctx_product_siteA_weighted_phase_equation ctx A S hω H hKer g hg i j hij 0 n
  simp only [Fin.sum_univ_two, phaseSpectator, if_true, if_neg (by decide : (1 : Qubit) ≠ 0),
    conjugateAt, pow_zero, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at he
  have hz : (∑ o, P o ⊗ₖ V o) = 0 := by
    simp only [P, V, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.add_kronecker, neg_kronecker_qubit, F, R, factorAt, ← he]
    abel
  have hF := spectator_summands_zero P V hInd hz 0
  have hR := spectator_summands_zero P V hInd hz 1
  change F 0 + F 1 = 0 at hF
  change -(R 0 + R 1) = 0 at hR
  exact ⟨eq_neg_of_add_eq_zero_right hF, eq_neg_of_add_eq_zero_right (neg_eq_zero.mp hR)⟩

/-- The remaining phase test after the zero-left-power equations. The
two matrix arguments are the weighted forward and reverse residuals in
output order zero. -/
def reducedPhaseMatter (K : Qubit → QMat) (V : Qubit × Qubit → QMat) :
    (QMat × QMat) →ₗ[ℂ] CMatrix Path Path where
  toFun p :=
    ((K 0 * p.1 * (K 0)ᴴ) ⊗ₖ V (0,0) - (K 0 * p.2 * (K 0)ᴴ) ⊗ₖ V (0,1)) -
    ((K 1 * p.1 * (K 1)ᴴ) ⊗ₖ V (1,0) - (K 1 * p.2 * (K 1)ᴴ) ⊗ₖ V (1,1))
  map_add' p q := by
    ext a b
    simp only [Prod.fst_add, Prod.snd_add, Matrix.mul_add, Matrix.add_mul,
      Matrix.add_kronecker, Matrix.sub_apply, Matrix.add_apply]
    abel
  map_smul' z p := by
    ext a b
    simp only [show (z • p).1 = z • p.1 from rfl, show (z • p).2 = z • p.2 from rfl,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_kronecker, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      RingHom.id_apply, mul_sub]

/-- The coupled rank-eight test only needs injectivity of the reduced
matrix map. Independent output spectators are one way to obtain it. -/
theorem ctx_product_siteA_phase_reduced_zero (ctx : QuantumContext B)
    (A S : QMat) (hω : ctx.ω.matrix = A ⊗ₖ S)
    (H : CMatrix (Label B) (Label B))
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : Gate B) (hg : localLiftA g ∈ ctx.G)
    (i j : Label B) (hij : i ≠ j) (m n : ℕ)
    (hInd : LinearIndependent ℂ (![factorAt ctx.LB S i.1 j.1 n,
      factorAt ctx.LB S j.1 i.1 n] : Qubit → QMat)) :
    reducedPhaseMatter (fun a => ctx.LA a ^ m) (phaseSpectator ctx S i j m n)
      (weightedPhaseOrder ctx A H g i j n 0, weightedPhaseOrder ctx A H g j i n 0) = 0 := by
  obtain ⟨hF,hR⟩ := ctx_product_siteA_phase_order_sums_zero ctx A S hω H hKer g hg i j hij n hInd
  have he := ctx_product_siteA_weighted_phase_equation ctx A S hω H hKer g hg i j hij m n
  rw [Fin.sum_univ_two, hF, hR] at he
  simpa only [reducedPhaseMatter, LinearMap.coe_mk, AddHom.coe_mk, conjugateAt,
    mul_neg, neg_mul, neg_kronecker_qubit, neg_sub_neg, sub_eq_add_neg, neg_add, neg_neg] using he

/-- Injectivity on the two residuals separates both orientations in
each output order for an arbitrary admitted Site-A gate. -/
theorem ctx_product_siteA_phase_split_of_reduced_injective (ctx : QuantumContext B)
    (A S : QMat) (hω : ctx.ω.matrix = A ⊗ₖ S)
    (H : CMatrix (Label B) (Label B))
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : Gate B) (hg : localLiftA g ∈ ctx.G)
    (i j : Label B) (hij : i ≠ j) (m n : ℕ)
    (hInd : LinearIndependent ℂ (![factorAt ctx.LB S i.1 j.1 n,
      factorAt ctx.LB S j.1 i.1 n] : Qubit → QMat))
    (hInj : Function.Injective (reducedPhaseMatter (fun a => ctx.LA a ^ m)
      (phaseSpectator ctx S i j m n))) (c : Qubit) :
    weightedPhaseOrder ctx A H g i j n c = 0 ∧ weightedPhaseOrder ctx A H g j i n c = 0 := by
  let M := reducedPhaseMatter (fun a => ctx.LA a ^ m) (phaseSpectator ctx S i j m n)
  have he := hInj ((ctx_product_siteA_phase_reduced_zero ctx A S hω H hKer g hg i j hij m n hInd).trans
    (M.map_zero).symm)
  have hF : weightedPhaseOrder ctx A H g i j n 0 = 0 := congrArg Prod.fst he
  have hR : weightedPhaseOrder ctx A H g j i n 0 = 0 := congrArg Prod.snd he
  fin_cases c
  · exact ⟨hF,hR⟩
  · change weightedPhaseOrder ctx A H g i j n 1 = 0 ∧ weightedPhaseOrder ctx A H g j i n 1 = 0
    obtain ⟨h0,h1⟩ := ctx_product_siteA_phase_order_sums_zero ctx A S hω H hKer g hg i j hij n hInd
    rw [h0, h1, hF, hR, neg_zero]
    exact ⟨rfl,rfl⟩

/-- When the opposite input orientations share the spectator, the
two output-order tests yield equality of the weighted active terms in
each output order. At the original input power the native guard
supplies the needed independence for a positive product source. -/
theorem ctx_product_siteA_untwisted_weighted_phase_equal (ctx : QuantumContext B)
    (A S : QMat) (hA : A.PosSemidef) (hS : S.PosSemidef) (hω : ctx.ω.matrix = A ⊗ₖ S)
    (H : CMatrix (Label B) (Label B))
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : Gate B) (hg : localLiftA g ∈ ctx.G) (i j : Label B) (hij : i ≠ j) (c : Qubit) :
    weightedPhaseOrder ctx A H g i j 0 c = weightedPhaseOrder ctx A H g j i 0 c := by
  let F (k : Qubit) := conjugateAt ctx.LA k 1
    (weightedPhaseOrder ctx A H g i j 0 k - weightedPhaseOrder ctx A H g j i 0 k)
  let V (k : Qubit) := ctx.LB k * S * (ctx.LB k)ᴴ
  have h := ctx_product_siteA_weighted_phase_equation ctx A S hω H hKer g hg i j hij 1 0
  have hz : (∑ k, F k ⊗ₖ V k) = 0 := by
    simpa only [F, V, conjugateAt, phaseSpectator, pow_zero, pow_one, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one, if_pos rfl, if_neg (by decide : (1 : Qubit) ≠ 0),
      Matrix.mul_sub, Matrix.sub_mul, sub_kronecker_qubit] using h
  have hc := spectator_summands_zero F V (product_spectator_independent ctx A S hA hS hω) hz c
  exact sub_eq_zero.mp (pow_conj_zero (ctx.hLA_unit c).1 1 hc)

end ReducedPhase

section ClockInterpolation

private theorem clockFactor_recurrence (K : Qubit → QMat)
    (hUnit : (K 0)ᴴ * K 0 = 1 ∧ K 0 * (K 0)ᴴ = 1)
    (hSim : ∃ U : QMat, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ K 1 = U * K 0 * Uᴴ)
    (hNonProp : ∀ z : ℂ, K 0 ≠ z • K 1) (A : QMat) (a b : Qubit) :
    ∃ x y : ℂ, ∀ n : ℕ,
      factorAt K A a b (n + 3) = x • factorAt K A a b (n + 2) -
        y • factorAt K A a b (n + 1) + factorAt K A a b n := by
  obtain ⟨V,e,hV,hK⟩ := paired_clock_eigenframe K hUnit.1 hSim hNonProp
  have he := frame_eigenvalues_unit _ _ (hV 0) hUnit.2 e (hK 0)
  let r := clockMatterRatios e
  have hprod : r 0 * r 1 * r 2 = 1 := by
    change 1 * (e 0 * star (e 1)) * (e 1 * star (e 0)) = 1
    rw [one_mul, mul_mul_mul_comm, mul_comm (star (e 1)) (star (e 0)), ← mul_mul_mul_comm,
      he 0, he 1, one_mul]
  refine ⟨r 0 + r 1 + r 2, r 0 * r 1 + r 0 * r 2 + r 1 * r 2, fun n => ?_⟩
  simpa only [hprod, one_smul] using three_frequency_recurrence r _
    (factorAt K A a b) (clock_matter_frame_formula K a b A V hV e he hK) n

private def orderUnitLinear (g : Gate B) (i j : Label B) (c : Qubit) : QMat →ₗ[ℂ] QMat where
  toFun A := orderUnitReadout g A i j c
  map_add' A S := by
    ext a b
    simp only [orderUnitReadout, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply,
      Matrix.sum_apply, Finset.sum_add_distrib]
  map_smul' z A := by
    ext a b
    simp only [orderUnitReadout, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
      Matrix.sum_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]

private theorem orderUnit_zero_at_all_powers (ctx : QuantumContext B) (A : QMat)
    (g : Gate B) (i j : Label B) (c : Qubit)
    (hTest : ∀ t : Fin 3, orderUnitReadout g (factorAt ctx.LA A i.1 j.1 (t.val + 1)) i j c = 0)
    (n : ℕ) :
    orderUnitReadout g (factorAt ctx.LA A i.1 j.1 n) i j c = 0 := by
  obtain ⟨x,y,hrec⟩ := clockFactor_recurrence ctx.LA (ctx.hLA_unit 0)
    ctx.hLA_sim ctx.hTO_not_prop.1 A i.1 j.1
  let R := orderUnitLinear g i j c
  have hR (n : ℕ) :
      R (factorAt ctx.LA A i.1 j.1 (n + 3)) =
        x • R (factorAt ctx.LA A i.1 j.1 (n + 2)) -
        y • R (factorAt ctx.LA A i.1 j.1 (n + 1)) + R (factorAt ctx.LA A i.1 j.1 n) := by
    rw [hrec, map_add, map_sub, map_smul, map_smul]
  have hz (t : Fin 3) : R (factorAt ctx.LA A i.1 j.1 (t.val + 1)) = 0 := hTest t
  have h₁ := hz 0
  have h₂ := hz 1
  have h₃ := hz 2
  have h₀ : R (factorAt ctx.LA A i.1 j.1 0) = 0 := by
    have hh := hR 0
    change R (factorAt ctx.LA A i.1 j.1 3) = x • R (factorAt ctx.LA A i.1 j.1 2) -
      y • R (factorAt ctx.LA A i.1 j.1 1) + R (factorAt ctx.LA A i.1 j.1 0) at hh
    have h₁' : R (factorAt ctx.LA A i.1 j.1 1) = 0 := h₁
    have h₂' : R (factorAt ctx.LA A i.1 j.1 2) = 0 := h₂
    have h₃' : R (factorAt ctx.LA A i.1 j.1 3) = 0 := h₃
    rw [h₁', h₂', h₃', smul_zero, smul_zero, sub_self, zero_add] at hh
    exact hh.symm
  change R (factorAt ctx.LA A i.1 j.1 n) = 0
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact h₀
    | 1 => exact h₁
    | 2 => exact h₂
    | k + 3 =>
      rw [hR, ih (k + 2) (by omega), ih (k + 1) (by omega), ih k (by omega)]
      simp

/-- Three tested positive input powers split a phase edge at every
right power, including the original untwisted seed. This uses only the
three-frequency recurrence of two unitarily similar qubit branches. -/
theorem ctx_product_siteA_phase_split_all_right_powers (ctx : QuantumContext B)
    (A S : QMat) (hω : ctx.ω.matrix = A ⊗ₖ S)
    (H : CMatrix (Label B) (Label B))
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : Gate B) (hg : localLiftA g ∈ ctx.G)
    (i j : Label B) (hij : i ≠ j) (he : H i j ≠ 0 ∧ H j i ≠ 0)
    (hTest : ∀ t : Fin 3, ∃ m, LinearIndependent ℂ (phaseSpectator ctx S i j m (t.val + 1)))
    (n : ℕ) (c : Qubit) :
    orderUnitReadout g (factorAt ctx.LA A i.1 j.1 n) i j c = 0 ∧
      orderUnitReadout g (factorAt ctx.LA A j.1 i.1 n) j i c = 0 := by
  have h (t : Fin 3) :
      orderUnitReadout g (factorAt ctx.LA A i.1 j.1 (t.val + 1)) i j c = 0 ∧
        orderUnitReadout g (factorAt ctx.LA A j.1 i.1 (t.val + 1)) j i c = 0 := by
    obtain ⟨m,hm⟩ := hTest t
    exact ctx_product_siteA_phase_order_split ctx A S hω H hKer g hg i j hij he m (t.val + 1) hm c
  exact ⟨orderUnit_zero_at_all_powers ctx A g i j c (fun t => (h t).1) n,
    orderUnit_zero_at_all_powers ctx A g j i c (fun t => (h t).2) n⟩

/-- The three-power phase test returns the same all-power orientation
split for Site B, with Site A as its spectator. -/
theorem ctx_product_siteB_phase_split_all_right_powers (ctx : QuantumContext B)
    (A S : QMat) (hω : ctx.ω.matrix = A ⊗ₖ S)
    (H : CMatrix (Label B) (Label B))
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : Gate B) (hg : localLiftB g ∈ ctx.G)
    (i j : Label B) (hij : i ≠ j) (he : H i j ≠ 0 ∧ H j i ≠ 0)
    (hTest : ∀ t : Fin 3, ∃ m, LinearIndependent ℂ (phaseSpectator ctx.swap A i j m (t.val + 1)))
    (n : ℕ) (c : Qubit) :
    orderUnitReadout g (factorAt ctx.LB S i.1 j.1 n) i j c = 0 ∧
      orderUnitReadout g (factorAt ctx.LB S j.1 i.1 n) j i c = 0 := by
  have hω' : ctx.swap.ω.matrix = S ⊗ₖ A := by
    change swapPathMatrix ctx.ω.matrix = _
    rw [hω, swapPathMatrix_kronecker]
  have hg' : localLiftA g ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftA g) ∈ ctx.G
    rwa [swapWholeMatrix_localLiftA]
  exact ctx_product_siteA_phase_split_all_right_powers ctx.swap S A hω' H
    (fun X => (inQuantumShadowKernel_swap_iff ctx X).trans (hKer X)) g hg' i j hij he hTest n c

end ClockInterpolation

section InvolutionPhase

private theorem adjoint_of_common_square (U : QMat) (z : ℂ) (hz : z * star z = 1)
    (hU : Uᴴ * U = 1) (hSq : U ^ 2 = z • (1 : QMat)) : Uᴴ = star z • U := by
  have h : z • Uᴴ = U := by
    calc
      _ = Uᴴ * U ^ 2 := by rw [hSq, Matrix.mul_smul, Matrix.mul_one]
      _ = _ := by rw [pow_two, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  have he := congrArg (fun T : QMat => star z • T) h
  simpa only [smul_smul, mul_comm (star z) z, hz, one_smul] using he

private theorem square_transport_same (U V S : QMat) (z : ℂ)
    (hz : z * star z = 1) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hUs : U ^ 2 = z • (1 : QMat)) (hVs : V ^ 2 = z • (1 : QMat)) :
    U * (U * S * Vᴴ) * Uᴴ = S * (Vᴴ * U) := by
  have hUa := adjoint_of_common_square U z hz hU hUs
  have hVa := adjoint_of_common_square V z hz hV hVs
  have hVback : z • Vᴴ = V := by rw [hVa, smul_smul, hz, one_smul]
  calc
    _ = (U ^ 2) * S * Vᴴ * Uᴴ := by rw [pow_two]; simp only [Matrix.mul_assoc]
    _ = S * (z • Vᴴ) * Uᴴ := by
      rw [hUs, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul]
    _ = _ := by
      rw [hVback, hUa, hVa, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

private theorem square_transport_reverse (U V S : QMat) (z : ℂ)
    (hz : z * star z = 1) (hU : Uᴴ * U = 1)
    (hUs : U ^ 2 = z • (1 : QMat)) :
    U * (V * S * Uᴴ) * Uᴴ = (Uᴴ * V) * S := by
  have hUa := adjoint_of_common_square U z hz hU hUs
  have hSa : Uᴴ * Uᴴ = star z • (1 : QMat) := by
    have hh := congrArg Matrix.conjTranspose hUs
    simpa only [pow_two, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one] using hh
  calc
    _ = (U * V) * S * (Uᴴ * Uᴴ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hSa, hUa, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul]

private theorem relative_qubit_add_adjoint (U V : QMat)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hDet : U.det = V.det) :
    let R := Vᴴ * U
    R + Rᴴ = R.trace • (1 : QMat) := by
  intro R
  have hR : R.det = 1 := by
    change (Vᴴ * U).det = 1
    rw [Matrix.det_mul, hDet, ← Matrix.det_mul, hV, Matrix.det_one]
  have hRR : R * Rᴴ = 1 := by
    simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, mul_eq_one_comm.mp hU, Matrix.one_mul, hV]
  have hq := qubit_sq_trace_identity R
  have hc : R 0 1 * R 1 0 - R 0 0 * R 1 1 = -1 := by
    rw [Matrix.det_fin_two] at hR
    linear_combination -hR
  rw [hc, neg_one_smul] at hq
  have hpow : R * R * Rᴴ = R := by rw [Matrix.mul_assoc, hRR, Matrix.mul_one]
  have hf := congrArg (fun T : QMat => T * Rᴴ) hq
  change R * R * Rᴴ = (R.trace • R + -1) * Rᴴ at hf
  rw [hpow, Matrix.add_mul, Matrix.smul_mul, hRR, neg_mul, Matrix.one_mul] at hf
  calc
    R + Rᴴ = (R.trace • (1 : QMat) + -Rᴴ) + Rᴴ := congrArg (· + Rᴴ) hf
    _ = _ := by abel

/-- With common projective squares, the four spectators at odd powers
satisfy the signed relation responsible for the missing two complex ranks. -/
theorem phaseSpectator_involution_relation (ctx : QuantumContext B) (S : QMat)
    (i j : Label B) (hi : i.1 = 0) (hj : j.1 = 1)
    (z : ℂ) (hz : z * star z = 1) (hSq : ∀ a, ctx.LB a ^ 2 = z • (1 : QMat)) :
    phaseSpectator ctx S i j 1 1 (0,0) + phaseSpectator ctx S i j 1 1 (1,1) =
      phaseSpectator ctx S i j 1 1 (0,1) + phaseSpectator ctx S i j 1 1 (1,0) := by
  let U := ctx.LB 0
  let V := ctx.LB 1
  let R := Vᴴ * U
  let W := phaseSpectator ctx S i j 1 1
  have hU : Uᴴ * U = 1 := (ctx.hLB_unit 0).1
  have hV : Vᴴ * V = 1 := (ctx.hLB_unit 1).1
  have hDet : U.det = V.det := by
    obtain ⟨T,hT,_,he⟩ := ctx.hLB_sim
    change V = T * U * Tᴴ at he
    rw [he, Matrix.det_mul, Matrix.det_mul, mul_comm (T.det * U.det),
      ← mul_assoc, ← Matrix.det_mul, hT, Matrix.det_one, one_mul]
  have hA : Rᴴ = Uᴴ * V := by simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have h00 : W (0,0) = S * R := by
    simpa only [W, phaseSpectator, hi, hj, if_pos rfl, pow_one] using
      square_transport_same U V S z hz hU hV (hSq 0) (hSq 1)
  have h11 : W (1,1) = S * Rᴴ := by
    rw [hA]
    simpa only [W, phaseSpectator, hi, hj, if_neg (by decide : (1 : Qubit) ≠ 0), pow_one] using
      square_transport_same V U S z hz hV hU (hSq 1) (hSq 0)
  have h01 : W (0,1) = Rᴴ * S := by
    rw [hA]
    simpa only [W, phaseSpectator, hi, hj, if_neg (by decide : (1 : Qubit) ≠ 0), pow_one] using
      square_transport_reverse U V S z hz hU (hSq 0)
  have h10 : W (1,0) = R * S := by
    simpa only [W, phaseSpectator, hi, hj, if_pos rfl, pow_one] using
      square_transport_reverse V U S z hz hV (hSq 1)
  have hRel : R + Rᴴ = R.trace • (1 : QMat) := relative_qubit_add_adjoint U V hU hV hDet
  change W (0,0) + W (1,1) = W (0,1) + W (1,0)
  rw [h00,h11,h01,h10, add_comm (Rᴴ * S), ← Matrix.mul_add, ← Matrix.add_mul, hRel,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

/-- When the spectator relation has precisely one dependency, the
reduced test leaves exactly the pair of equal residuals in the relative
active centralizer. The statement applies to complex residual matrices. -/
theorem reducedPhaseMatter_kernel_of_three_spectators (K : Qubit → QMat)
    (hK : ∀ a, (K a)ᴴ * K a = 1)
    (V : Qubit × Qubit → QMat)
    (hRel : V (0,0) + V (1,1) = V (0,1) + V (1,0))
    (hInd : LinearIndependent ℂ (![V (0,0), V (0,1), V (1,0)] : Fin 3 → QMat))
    (X Y : QMat) :
    reducedPhaseMatter K V (X,Y) = 0 ↔
      X = Y ∧ K 0 * X * (K 0)ᴴ = K 1 * X * (K 1)ᴴ := by
  let U := K 0 * X * (K 0)ᴴ
  let U' := K 1 * X * (K 1)ᴴ
  let T := K 0 * Y * (K 0)ᴴ
  let T' := K 1 * Y * (K 1)ᴴ
  let P : Fin 3 → QMat := ![U - T', T' - T, T' - U']
  let S : Fin 3 → QMat := ![V (0,0), V (0,1), V (1,0)]
  have hlast : V (1,1) = (V (0,1) + V (1,0)) - V (0,0) := by
    rw [← hRel]
    abel
  have hEq : reducedPhaseMatter K V (X,Y) = ∑ t, P t ⊗ₖ S t := by
    change ((U ⊗ₖ V (0,0) - T ⊗ₖ V (0,1)) -
      (U' ⊗ₖ V (1,0) - T' ⊗ₖ V (1,1))) = _
    rw [Fin.sum_univ_three]
    change ((U ⊗ₖ V (0,0) - T ⊗ₖ V (0,1)) -
      (U' ⊗ₖ V (1,0) - T' ⊗ₖ V (1,1))) =
      (U - T') ⊗ₖ V (0,0) + (T' - T) ⊗ₖ V (0,1) + (T' - U') ⊗ₖ V (1,0)
    simp only [hlast, kronecker_sub_qubit, sub_kronecker_qubit, Matrix.kronecker_add]
    abel
  constructor
  · intro hz
    rw [hEq] at hz
    have h0 := spectator_summands_zero P S hInd hz 0
    have h2 := spectator_summands_zero P S hInd hz 2
    change U - T' = 0 at h0
    change T' - U' = 0 at h2
    have hf := sub_eq_zero.mp h2
    have hxy : Y = X := unitary_transport_injective _ _ (hK 1) (hK 1) hf
    exact ⟨hxy.symm, (sub_eq_zero.mp h0).trans hf⟩
  · rintro ⟨rfl,hx⟩
    rw [hEq]
    rw [Fin.sum_univ_three]
    change (U - U') ⊗ₖ V (0,0) + (U' - U) ⊗ₖ V (0,1) + (U' - U') ⊗ₖ V (1,0) = 0
    have hU : U = U' := hx
    rw [hU]
    simp only [sub_self, Matrix.zero_kronecker, add_zero]

/-- An involution phase surviving the matter equations has equal weighted
orientations in each output order. Its order-zero active residual commutes
with the relative active clock, and unequal spectator traces remove its
scalar trace. -/
theorem ctx_product_siteA_involution_phase_residual (ctx : QuantumContext B)
    (A S : QMat) (hω : ctx.ω.matrix = A ⊗ₖ S)
    (H : CMatrix (Label B) (Label B))
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : Gate B) (hg : localLiftA g ∈ ctx.G)
    (i j : Label B) (hi : i.1 = 0) (hj : j.1 = 1)
    (z : ℂ) (hz : z * star z = 1) (hSq : ∀ a, ctx.LB a ^ 2 = z • (1 : QMat))
    (hIn : LinearIndependent ℂ (![factorAt ctx.LB S i.1 j.1 1,
      factorAt ctx.LB S j.1 i.1 1] : Qubit → QMat))
    (hOut : let V := phaseSpectator ctx S i j 1 1
      LinearIndependent ℂ (![V (0,0), V (0,1), V (1,0)] : Fin 3 → QMat)) :
    let F := weightedPhaseOrder ctx A H g i j 1
    let R := weightedPhaseOrder ctx A H g j i 1
    (∀ c, F c = R c) ∧ F 1 = -F 0 ∧ Commute (F 0) ((ctx.LA 1)ᴴ * ctx.LA 0) ∧
      ((factorAt ctx.LB S i.1 j.1 1).trace ≠ (factorAt ctx.LB S j.1 i.1 1).trace →
        (F 0).trace = 0) := by
  intro F R
  have hij : i ≠ j := fun h => (by decide : (0 : Qubit) ≠ 1) (hi.symm.trans ((congrArg Prod.fst h).trans hj))
  obtain ⟨hF,hR⟩ := ctx_product_siteA_phase_order_sums_zero ctx A S hω H hKer g hg i j hij 1 hIn
  change F 1 = -F 0 at hF
  change R 1 = -R 0 at hR
  have h := ctx_product_siteA_phase_reduced_zero ctx A S hω H hKer g hg i j hij 1 1 hIn
  have he : reducedPhaseMatter ctx.LA (phaseSpectator ctx S i j 1 1) (F 0,R 0) = 0 := by
    have hK : (fun a => ctx.LA a ^ (1 : ℕ)) = ctx.LA := by funext a; exact pow_one _
    rwa [hK] at h
  obtain ⟨hEq,hAd⟩ := (reducedPhaseMatter_kernel_of_three_spectators ctx.LA
    (fun a => (ctx.hLA_unit a).1) _ (phaseSpectator_involution_relation ctx S i j hi hj z hz hSq)
    hOut _ _).mp he
  refine ⟨fun c => ?_, hF, unitary_relative_commute_of_conjugation _ _ _
    (ctx.hLA_unit 1).1 (ctx.hLA_unit 0).1 hAd.symm, ?_⟩
  · fin_cases c
    · exact hEq
    · change F 1 = R 1
      rw [hF,hR,hEq]
  · intro hTr
    have h := ctx_two_sided_order_trace ctx _ hg _ (ctx_phaseProbe_mem_kernel ctx H hKer i j hij) 1 0
    simp only [phaseProbe, orderMatter_input_sub, temporalInput_unit, clockedMatter_product ctx A S hω,
      orderMatter_liftA_unit, ← Matrix.smul_kronecker, Matrix.trace_sub, Matrix.trace_kronecker] at h
    change (F 0).trace * (factorAt ctx.LB S i.1 j.1 1).trace -
      (R 0).trace * (factorAt ctx.LB S j.1 i.1 1).trace = 0 at h
    rw [← hEq, ← mul_sub] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hTr)

private theorem traceless_qubit_commutant_is_line (R X : QMat)
    (hNS : ∀ z : ℂ, R ≠ z • (1 : QMat)) (hComm : Commute X R) (hTrace : X.trace = 0) :
    ∃ b : ℂ, X = b • (R - (R.trace / 2) • (1 : QMat)) := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (qubit_centralizer_le_span R hNS X hComm)
  have he : X = c 0 • 1 + c 1 • R := by
    simpa [Fin.sum_univ_two] using hc.symm
  rw [he, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, smul_eq_mul] at hTrace
  have hc0 : c 0 = -(c 1 * (R.trace / 2)) := by
    linear_combination hTrace / 2
  refine ⟨c 1, ?_⟩
  rw [he, hc0, smul_sub, smul_smul, neg_smul, sub_eq_add_neg, add_comm]

/-- When the population trace distinguishes the orientations, the surviving
involution residual is a multiple of the traceless relative active clock. -/
theorem ctx_involution_phase_residual_line (ctx : QuantumContext B) (X : QMat)
    (hComm : Commute X ((ctx.LA 1)ᴴ * ctx.LA 0)) (hTrace : X.trace = 0) :
    let R := (ctx.LA 1)ᴴ * ctx.LA 0
    ∃ b : ℂ, X = b • (R - (R.trace / 2) • (1 : QMat)) := by
  apply traceless_qubit_commutant_is_line _ X ?_ hComm hTrace
  intro z he
  apply ctx.hTO_not_prop.1 z
  have h := congrArg (fun Y : QMat => ctx.LA 1 * Y) he
  change ctx.LA 1 * ((ctx.LA 1)ᴴ * ctx.LA 0) = ctx.LA 1 * (z • (1 : QMat)) at h
  rwa [← Matrix.mul_assoc, (ctx.hLA_unit 1).2, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h

end InvolutionPhase

section MixedOrientationSeparation

private def spectatorMap (P : QMat →ₗ[ℂ] QMat) :
    CMatrix Path Path →ₗ[ℂ] CMatrix Path Path where
  toFun Ω := fun p q => P (Ω.submatrix (fun u => (p.1,u)) (fun v => (q.1,v))) p.2 q.2
  map_add' Ω Ψ := by
    ext p q
    let f (u : Qubit) : Path := (p.1,u)
    let g (v : Qubit) : Path := (q.1,v)
    change P ((Ω + Ψ).submatrix f g) p.2 q.2 =
      (P (Ω.submatrix f g)) p.2 q.2 + (P (Ψ.submatrix f g)) p.2 q.2
    rw [show (Ω + Ψ).submatrix f g = Ω.submatrix f g + Ψ.submatrix f g from rfl,
      map_add, Matrix.add_apply]
  map_smul' z Ω := by
    ext p q
    let f (u : Qubit) : Path := (p.1,u)
    let g (v : Qubit) : Path := (q.1,v)
    change P ((z • Ω).submatrix f g) p.2 q.2 = z • P (Ω.submatrix f g) p.2 q.2
    rw [show (z • Ω).submatrix f g = z • Ω.submatrix f g from rfl, map_smul, Matrix.smul_apply]

private theorem spectatorMap_tensor (P : QMat →ₗ[ℂ] QMat) (A S : QMat) :
    spectatorMap P (A ⊗ₖ S) = A ⊗ₖ P S := by
  ext ⟨a,b⟩ ⟨c,d⟩
  change P ((A ⊗ₖ S).submatrix (fun u => (a,u)) (fun v => (c,v))) b d = _
  have he : (A ⊗ₖ S).submatrix (fun u => (a,u)) (fun v => (c,v)) = A a c • S := rfl
  rw [he, map_smul]
  rfl

/-- The spectator factors after the second, arbitrary Site-B gate, indexed
by output order, input orientation and the two intermediate labels. -/
def mixedPhaseSpectator (ctx : QuantumContext B) (S : QMat) (h : Gate B)
    (i j : Label B) (m n : ℕ) (p : Qubit × Qubit) (b : B) (k l : Label B) : QMat :=
  conjugateAt ctx.LB p.1 m (localLetterBlock h (p.1,b) k *
    (if p.2 = 0 then factorAt ctx.LB S i.1 j.1 n else factorAt ctx.LB S j.1 i.1 n) *
    (localLetterBlock h (p.1,b) l)ᴴ)

private theorem mixed_order_tensor_transport (ctx : QuantumContext B)
    (A S : QMat) (hω : ctx.ω.matrix = A ⊗ₖ S)
    (g h : Gate B) (i j : Label B) (m n : ℕ) (c : Qubit) (z : ℂ) :
    L ctx c ^ m * (z • mixedOrderUnit ctx g h i j n c) * (L ctx c ^ m)ᴴ =
      ∑ b : B, ∑ k : Label B, ∑ l : Label B,
        (z • conjugateAt ctx.LA c m
          (localLetterBlock g k i * factorAt ctx.LA A i.1 j.1 n * (localLetterBlock g l j)ᴴ)) ⊗ₖ
          conjugateAt ctx.LB c m
            (localLetterBlock h (c,b) k * factorAt ctx.LB S i.1 j.1 n *
              (localLetterBlock h (c,b) l)ᴴ) := by
  rw [mixedOrderUnit_product ctx A S hω]
  simp only [Finset.smul_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, phase_unit_tensor_conjugation, Matrix.smul_kronecker]

private theorem path_conj_zero (U X : CMatrix Path Path) (hU : Uᴴ * U = 1)
    (h : U * X * Uᴴ = 0) : X = 0 := by
  calc
    X = (Uᴴ * U) * X * (Uᴴ * U) := by rw [hU, Matrix.one_mul, Matrix.mul_one]
    _ = Uᴴ * (U * X * Uᴴ) * U := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]

/-- Separate spectator subspaces decouple the orientations for two
arbitrary opposite-site letters. The projections act on the actual
spectator factors, including both intermediate labels of the mixed word. -/
theorem ctx_product_mixed_phase_split_of_spectator_projections (ctx : QuantumContext B)
    (A S : QMat) (hω : ctx.ω.matrix = A ⊗ₖ S)
    (H : CMatrix (Label B) (Label B))
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g h : Gate B) (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (i j : Label B) (hij : i ≠ j) (he : H i j ≠ 0 ∧ H j i ≠ 0) (m n : ℕ)
    (hProject : ∀ p : Qubit × Qubit, ∃ P : QMat →ₗ[ℂ] QMat,
      ∀ (q : Qubit × Qubit) (b : B) (k l : Label B),
        P (mixedPhaseSpectator ctx S h i j m n q b k l) =
          if p = q then mixedPhaseSpectator ctx S h i j m n q b k l else 0)
    (c : Qubit) :
    mixedOrderUnit ctx g h i j n c = 0 ∧ mixedOrderUnit ctx g h j i n c = 0 := by
  let E (p : Qubit × Qubit) : CMatrix Path Path :=
    L ctx p.1 ^ m * (if p.2 = 0 then H i j • mixedOrderUnit ctx g h i j n p.1
      else (-H j i) • mixedOrderUnit ctx g h j i n p.1) * (L ctx p.1 ^ m)ᴴ
  have hSum : (∑ p, E p) = 0 := by
    rw [Fintype.sum_prod_type]
    have hRaw := ctx_mixed_word_phase_order_equation ctx H hKer g h hg hh i j hij m n
    simp only [Matrix.mul_sub, Matrix.sub_mul] at hRaw
    simpa only [Fin.sum_univ_two, E, if_true, if_neg (by decide : (1 : Qubit) ≠ 0),
      neg_smul, mul_neg, neg_mul, ← sub_eq_add_neg] using hRaw
  have hZero (p : Qubit × Qubit) : E p = 0 := by
    obtain ⟨P,hP⟩ := hProject p
    have hUse (q : Qubit × Qubit) : spectatorMap P (E q) = if p = q then E q else 0 := by
      rcases q with ⟨d,o⟩
      fin_cases o
      · have hAct (b : B) (k l : Label B) :
            P (conjugateAt ctx.LB d m (localLetterBlock h (d,b) k *
              factorAt ctx.LB S i.1 j.1 n * (localLetterBlock h (d,b) l)ᴴ)) =
            if p = (d,0) then conjugateAt ctx.LB d m (localLetterBlock h (d,b) k *
              factorAt ctx.LB S i.1 j.1 n * (localLetterBlock h (d,b) l)ᴴ) else 0 := by
          simpa only [mixedPhaseSpectator, if_pos rfl] using hP (d,0) b k l
        change spectatorMap P (E (d,0)) = if p = (d,0) then E (d,0) else 0
        simp only [E, if_true, mixed_order_tensor_transport ctx A S hω, map_sum,
          spectatorMap_tensor, hAct]
        by_cases hp : p = (d,0)
        · simp only [hp, if_true]
        · simp only [hp, if_false, Matrix.kronecker_zero, Finset.sum_const_zero]
      · have hAct (b : B) (k l : Label B) :
            P (conjugateAt ctx.LB d m (localLetterBlock h (d,b) k *
              factorAt ctx.LB S j.1 i.1 n * (localLetterBlock h (d,b) l)ᴴ)) =
            if p = (d,1) then conjugateAt ctx.LB d m (localLetterBlock h (d,b) k *
              factorAt ctx.LB S j.1 i.1 n * (localLetterBlock h (d,b) l)ᴴ) else 0 := by
          simpa only [mixedPhaseSpectator, if_neg (by decide : (1 : Qubit) ≠ 0)] using hP (d,1) b k l
        change spectatorMap P (E (d,1)) = if p = (d,1) then E (d,1) else 0
        simp only [E, if_neg (by decide : (1 : Qubit) ≠ 0), mixed_order_tensor_transport ctx A S hω,
          map_sum, spectatorMap_tensor, hAct]
        by_cases hp : p = (d,1)
        · simp only [hp, if_true]
        · simp only [hp, if_false, Matrix.kronecker_zero, Finset.sum_const_zero]
    have hz := congrArg (spectatorMap P) hSum
    simp only [map_sum, hUse, map_zero] at hz
    simpa only [eq_comm (a := p), Finset.sum_ite_eq', Finset.mem_univ, if_true] using hz
  have h0 := hZero (c,0)
  have h1 := hZero (c,1)
  simp only [E, if_true] at h0
  simp only [E, if_neg (by decide : (1 : Qubit) ≠ 0)] at h1
  exact ⟨(smul_eq_zero.mp (path_conj_zero _ _ (temporal_branch_unitary ctx c m).1 h0)).resolve_left he.1,
    (smul_eq_zero.mp (path_conj_zero _ _ (temporal_branch_unitary ctx c m).1 h1)).resolve_left
      (neg_ne_zero.mpr he.2)⟩

/-- A rank-four basis of spectator lines is a sufficient mixed-word
separation certificate when every intermediate spectator factor belongs
to its indicated order and orientation line. -/
theorem ctx_product_mixed_phase_split_of_independent_spectator_lines (ctx : QuantumContext B)
    (A S : QMat) (hω : ctx.ω.matrix = A ⊗ₖ S)
    (H : CMatrix (Label B) (Label B))
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g h : Gate B) (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (i j : Label B) (hij : i ≠ j) (he : H i j ≠ 0 ∧ H j i ≠ 0) (m n : ℕ)
    (R : Qubit × Qubit → QMat) (hRank : LinearIndependent ℂ R)
    (hLines : ∀ p b k l, ∃ z : ℂ, mixedPhaseSpectator ctx S h i j m n p b k l = z • R p)
    (c : Qubit) :
    mixedOrderUnit ctx g h i j n c = 0 ∧ mixedOrderUnit ctx g h j i n c = 0 := by
  apply ctx_product_mixed_phase_split_of_spectator_projections
    ctx A S hω H hKer g h hg hh i j hij he m n ?_ c
  have hSpan : Submodule.span ℂ (Set.range R) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hRank]
    simp [QMat, Module.finrank_matrix, Fintype.card_prod]
  let T := Module.Basis.mk hRank hSpan.ge
  have hT (p : Qubit × Qubit) : T p = R p := Module.Basis.mk_apply _ _ _
  intro p
  refine ⟨(T.coord p).smulRight (R p), fun q b k l => ?_⟩
  obtain ⟨z,hz⟩ := hLines q b k l
  rw [hz, map_smul, LinearMap.smulRight_apply, ← hT q, Module.Basis.coord_apply, Module.Basis.repr_self, hT q]
  by_cases hEq : p = q
  · subst q
    simp
  · simp [hEq]

end MixedOrientationSeparation

section TerminalPhaseObstructions

private def traceMulLinear (C : QMat) : QMat →ₗ[ℂ] ℂ where
  toFun X := (C * X).trace
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.trace_add]
  map_smul' z X := by simp only [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply]

private theorem unitPopulation_of_factored_gram (ctx : QuantumContext B)
    (A S : QMat) (hω : ctx.ω.matrix = A ⊗ₖ S) (W : WholeMat B)
    (i j k : Label B) (C : QMat)
    (hGram : (matterBlock W k j)ᴴ * matterBlock W k i =
      C ⊗ₖ (1 : QMat)) (n : ℕ) :
    unitPopulation ctx W i j k n =
      traceMulLinear C (phasePopulationSource ctx.LA ctx.LB A S i.1 j.1 n).1 := by
  change unitPopulation ctx W i j k n =
    (C * ((factorAt ctx.LB S i.1 j.1 n).trace • factorAt ctx.LA A i.1 j.1 n)).trace
  rw [unitPopulation, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hGram,
    clockedMatter_product ctx A S hω, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.trace_kronecker, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm]

/-- Separation of a terminal population orientation is impossible on an
actual phase edge because order traces also vanish on that input unit. -/
theorem ctx_phase_edge_zero_of_terminal_populations (ctx : QuantumContext B)
    (H : CMatrix (Label B) (Label B)) (hH : H.IsHermitian)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i j : Label B) (hij : i ≠ j) (hPop : ∀ k, unitPopulation ctx ctx.T i j k 0 = 0) :
    H i j = 0 := by
  have hk : InQuantumShadowKernel ctx.ω.matrix ctx.T (unit i j) := by
    constructor
    · intro k
      rw [← unitPopulation_zero_power_eq_effect]
      exact hPop k
    · intro c
      rw [trace_orderProj_mul]
      exact Finset.sum_eq_zero fun k _ =>
        Matrix.single_apply_of_ne i j 1 (c,k) (c,k) (fun e => hij (e.1.trans e.2.symm))
  have hz := (hKer _).mp hk |>.2
  rw [trace_mul_unit] at hz
  have hr := congrFun (congrFun hH.eq i) j
  simpa only [Matrix.conjTranspose_apply, hz, star_zero] using hr.symm

/-- The population separation also works at arbitrary depth if the
terminal population Gram blocks along the tested edge are spectator
identities times active matrices. This condition is on the terminal
blocks and permits opposite-site gates within the word. -/
theorem ctx_terminal_no_phase_edge_of_factored_population_span (ctx : QuantumContext B)
    (A S : QMat) (hω : ctx.ω.matrix = A ⊗ₖ S)
    (H : CMatrix (Label B) (Label B)) (hH : H.IsHermitian)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i j : Label B) (hij : i ≠ j)
    (hSpan : (S.trace • A, 0) ∈ phasePopulationSpan ctx.LA ctx.LB A S i.1 j.1)
    (hFact : ∀ k, ∃ C : QMat, (matterBlock ctx.T k j)ᴴ * matterBlock ctx.T k i =
      C ⊗ₖ (1 : QMat)) :
    H i j = 0 := by
  by_contra he
  apply he (ctx_phase_edge_zero_of_terminal_populations ctx H hH hKer i j hij ?_)
  intro k
  obtain ⟨C,hC⟩ := hFact k
  have hC' : (matterBlock ctx.T k i)ᴴ * matterBlock ctx.T k j =
      Cᴴ ⊗ₖ (1 : QMat) := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      using congrArg Matrix.conjTranspose hC
  have heq (n : ℕ) := ctx_phase_population_equation ctx H hKer ctx.T ctx.hT_mem i j k hij n
  have hTest (n : ℕ) :
      H i j * traceMulLinear C (phasePopulationSource ctx.LA ctx.LB A S i.1 j.1 n).1 =
        H j i * traceMulLinear Cᴴ (phasePopulationSource ctx.LA ctx.LB A S i.1 j.1 n).2 := by
    simpa only [unitPopulation_of_factored_gram ctx A S hω _ i j k C hC,
      unitPopulation_of_factored_gram ctx A S hω _ j i k Cᴴ hC'] using heq n
  have hz := phase_population_functionals_split ctx.LA ctx.LB A S i.1 j.1
    (traceMulLinear C) (traceMulLinear Cᴴ) (H i j) (H j i) he hTest hSpan
  rw [unitPopulation_of_factored_gram ctx A S hω _ i j k C hC]
  simpa only [phasePopulationSource, factorAt, pow_zero, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one] using hz

/-- A whole-order transporter can act arbitrarily inside either physical
output order. Its permutation on the two orders is common to all bus
labels and matter entries. -/
def TransportsWholeOrders (W : WholeMat B) : Prop :=
  ∃ π : Equiv.Perm Qubit, ∀ p q : Whole (Label B), W p q ≠ 0 → p.2.1 = π q.2.1

omit [Fintype B] [Nonempty B] in
private theorem transportsWholeOrders_one : TransportsWholeOrders (1 : WholeMat B) := by
  refine ⟨Equiv.refl _, fun p q h => ?_⟩
  by_contra hne
  exact h (Matrix.one_apply_ne fun he => hne (congrArg (fun x : Whole (Label B) => x.2.1) he))

omit [DecidableEq B] [Nonempty B] in
private theorem transportsWholeOrders_mul {W V : WholeMat B}
    (hW : TransportsWholeOrders W) (hV : TransportsWholeOrders V) :
    TransportsWholeOrders (W * V) := by
  obtain ⟨π,hπ⟩ := hW
  obtain ⟨θ,hθ⟩ := hV
  refine ⟨θ.trans π, fun p q hp => ?_⟩
  by_contra he
  apply hp
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : W p k = 0 ∨ V k q = 0
  · rcases h with h | h <;> simp [h]
  · push_neg at h
    exact (he ((hπ p k h.1).trans (congrArg π (hθ k q h.2)))).elim

/-- If the actual terminal sends whole physical orders to whole physical
orders, the shadow is diagonal on every finite bus. -/
theorem ctx_isDiagonalB1_of_whole_order_transport (ctx : QuantumContext B)
    (hT : TransportsWholeOrders ctx.T) : IsDiagonalB1 ctx := by
  obtain ⟨π,hπ⟩ := hT
  let S : Finset (Label B) := Finset.univ.filter (fun i => i.1 = π 0)
  let P := (1 : CMatrix Path Path) ⊗ₖ diagProj S
  let Q := (1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) 0
  have hp : P = Matrix.diagonal (fun i : Whole (Label B) => if i.2.1 = π 0 then 1 else 0) := by
    ext ⟨p,i⟩ ⟨q,j⟩
    by_cases h : i = j <;> by_cases he : p = q <;>
      simp [P, diagProj, S, Matrix.kroneckerMap_apply, h, he]
  have hq : Q = Matrix.diagonal (fun i : Whole (Label B) => if i.2.1 = 0 then 1 else 0) := by
    ext ⟨p,i⟩ ⟨q,j⟩
    by_cases h : i = j <;> by_cases he : p = q <;>
      simp [Q, orderProj, Matrix.kroneckerMap_apply, h, he]
  apply orderPreserving_implies_diagonalB1 ctx S
  have he : P * ctx.T = ctx.T * Q := by
    rw [hp,hq]
    ext p q
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases ht : ctx.T p q = 0
    · rw [ht, zero_mul, mul_zero]
    · have he : p.2.1 = π 0 ↔ q.2.1 = 0 := by
        rw [hπ p q ht]
        exact π.injective.eq_iff
      simp only [he]
      split <;> simp
  change ctx.Tᴴ * P * ctx.T = Q
  rw [Matrix.mul_assoc, he, ← Matrix.mul_assoc, (ctx.hG_unit _ ctx.hT_mem).1, Matrix.one_mul]

/-- An arbitrary-depth alphabet of whole-order transporters cannot
realize the strict kernel of a nonzero phase. -/
theorem ctx_no_strict_phase_of_whole_order_word (ctx : QuantumContext B)
    (word : List (LocalLetter B)) (hT : localCircuit word = ctx.T)
    (hWord : ∀ l ∈ word, TransportsWholeOrders l.toMatrix)
    (H : CMatrix (Label B) (Label B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    H = 0 := by
  have hWhole : TransportsWholeOrders (localCircuit word) := by
    clear hT
    induction word with
    | nil => exact transportsWholeOrders_one
    | cons l tail ih =>
      exact transportsWholeOrders_mul (ih (fun k hk => hWord k (List.mem_cons_of_mem _ hk)))
        (hWord l (List.mem_cons_self ..))
  have hB1 := ctx_isDiagonalB1_of_whole_order_transport ctx (hT ▸ hWhole)
  ext i j
  by_cases hij : i = j
  · subst j
    exact hDiag i
  · exact ctx_phase_edge_zero_of_terminal_populations ctx H hH hKer i j hij (fun k => by
      rw [unitPopulation_zero_power_eq_effect, trace_mul_unit]
      exact (isDiagonalB1_iff_effects_diag ctx).mp hB1 k j i (Ne.symm hij))

end TerminalPhaseObstructions

section PopulationSpectralSeparation

private theorem weighted_mode_sum (r s : Fin 3 → ℂ) (x : Fin 3 → ℂ)
    (A : Fin 3 → QMat) (n : ℕ) :
    (∑ j, s j ^ n * x j) • (∑ i, r i ^ n • A i) =
      ∑ p : Fin 3 × Fin 3, (r p.1 * s p.2) ^ n • (x p.2 • A p.1) := by
  rw [Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_smul, mul_pow]
  congr 1
  ring

/-- Distinct joint frequencies separate the nine mode coefficients.
Two independent spectator trace coefficient pairs then isolate the
untwisted forward population input for every active preparation. -/
theorem phasePopulationSpan_of_spectral_coefficients
    (KA KS : Qubit → QMat) (A S : QMat) (a b : Qubit)
    (r s : Fin 3 → ℂ) (U V : Fin 3 → QMat) (x y : Fin 3 → ℂ)
    (hA : ∀ n : ℕ, factorAt KA A a b n = ∑ i, r i ^ n • U i)
    (hAr : ∀ n : ℕ, factorAt KA A b a n = ∑ i, r i ^ n • V i)
    (hS : ∀ n : ℕ, (factorAt KS S a b n).trace = ∑ j, s j ^ n * x j)
    (hSr : ∀ n : ℕ, (factorAt KS S b a n).trace = ∑ j, s j ^ n * y j)
    (hFreq : Function.Injective (fun p : Fin 3 × Fin 3 => r p.1 * s p.2))
    (j k : Fin 3) (hDet : x j * y k - x k * y j ≠ 0) :
    (S.trace • A, 0) ∈ phasePopulationSpan KA KS A S a b := by
  let M (p : Fin 3 × Fin 3) := (x p.2 • U p.1, y p.2 • V p.1)
  let f (p : Fin 3 × Fin 3) := r p.1 * s p.2
  let C := phasePopulationSource KA KS A S a b
  let W := phasePopulationSpan KA KS A S a b
  have hC (n : ℕ) : C n = ∑ p, f p ^ n • M p := by
    apply Prod.ext
    · change (factorAt KS S a b n).trace • factorAt KA A a b n = _
      rw [hS,hA, weighted_mode_sum]
      let P := LinearMap.fst ℂ QMat QMat
      exact (map_sum P (fun p => f p ^ n • M p) Finset.univ).symm
    · change (factorAt KS S b a n).trace • factorAt KA A b a n = _
      rw [hSr,hAr, weighted_mode_sum]
      let P := LinearMap.snd ℂ QMat QMat
      exact (map_sum P (fun p => f p ^ n • M p) Finset.univ).symm
  let e := Fintype.equivFin (Fin 3 × Fin 3)
  have hE (n : ℕ) : C n = ∑ t, f (e.symm t) ^ n • M (e.symm t) := by
    rw [hC]
    exact (Equiv.sum_comp e.symm (fun p => f p ^ n • M p)).symm
  have hSpan : W = Submodule.span ℂ (Set.range (fun t => M (e.symm t))) :=
    span_of_distinct_frequency_modes _ (hFreq.comp e.symm.injective) _ C hE
  have hM (p : Fin 3 × Fin 3) : M p ∈ W := by
    rw [hSpan]
    apply Submodule.subset_span
    exact ⟨e p, congrArg M (e.symm_apply_apply p)⟩
  let d := x j * y k - x k * y j
  have hOne (i : Fin 3) : (U i, 0) ∈ W := by
    have he : y k • M (i,j) - y j • M (i,k) = d • (U i,0) := by
      apply Prod.ext
      · change y k • (x j • U i) - y j • (x k • U i) = d • U i
        simp only [smul_smul, ← sub_smul, d, mul_comm]
      · change y k • (y j • V i) - y j • (y k • V i) = d • (0 : QMat)
        simp only [smul_smul, mul_comm (y k), sub_self, smul_zero]
    have hm : d • (U i,0) ∈ W := by
      rw [← he]
      exact W.sub_mem (W.smul_mem _ (hM (i,j))) (W.smul_mem _ (hM (i,k)))
    have hd : d ≠ 0 := hDet
    simpa only [inv_smul_smul₀ hd] using W.smul_mem d⁻¹ hm
  have hUntwisted : (A, (0 : QMat)) = ∑ i, (U i, (0 : QMat)) := by
    have h := hA 0
    simp only [factorAt, pow_zero, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, one_smul] at h
    apply Prod.ext
    · change A = (∑ i, (U i, (0 : QMat))).1
      rw [h]
      let P := LinearMap.fst ℂ QMat QMat
      exact (map_sum P (fun i => (U i, (0 : QMat))) Finset.univ).symm
    · let P := LinearMap.snd ℂ QMat QMat
      change 0 = P (∑ i, (U i, (0 : QMat)))
      rw [map_sum]
      exact (Finset.sum_eq_zero fun _ _ => rfl).symm
  have hMem : (A,(0 : QMat)) ∈ W := by
    rw [hUntwisted]
    exact Submodule.sum_mem W fun i _ => hOne i
  have hScaled := W.smul_mem S.trace hMem
  change (S.trace • A,S.trace • (0 : QMat)) ∈ W at hScaled
  simpa only [smul_zero] using hScaled

/-- The three frequency matrices of a single clock cut in its two
branch eigenframes. The diagonal coordinates share frequency one. -/
def populationCutMode (F : Qubit → QMat) (A : QMat) (a b : Qubit) (t : Fin 3) : QMat :=
  F a * clockMatterModes ((F a)ᴴ * A * F b) t * (F b)ᴴ

/-- An eigenframe form of the population criterion. The conditions
refer only to the nine clock frequencies and a two-by-two determinant
of spectator mode traces. -/
theorem phasePopulationSpan_of_clock_eigenframes
    (KA KS : Qubit → QMat) (A S : QMat) (a b : Qubit)
    (FA FS : Qubit → QMat) (ea es : Qubit → ℂ)
    (hFA : ∀ c, (FA c)ᴴ * FA c = 1) (hFS : ∀ c, (FS c)ᴴ * FS c = 1)
    (hEa : ∀ i, ea i * star (ea i) = 1) (hEs : ∀ i, es i * star (es i) = 1)
    (hKA : ∀ c, KA c = FA c * Matrix.diagonal ea * (FA c)ᴴ)
    (hKS : ∀ c, KS c = FS c * Matrix.diagonal es * (FS c)ᴴ)
    (hNine : Function.Injective (fun p : Fin 3 × Fin 3 =>
      clockMatterRatios ea p.1 * clockMatterRatios es p.2))
    (j k : Fin 3)
    (hDet : (populationCutMode FS S a b j).trace * (populationCutMode FS S b a k).trace -
      (populationCutMode FS S a b k).trace * (populationCutMode FS S b a j).trace ≠ 0) :
    (S.trace • A, 0) ∈ phasePopulationSpan KA KS A S a b := by
  apply phasePopulationSpan_of_spectral_coefficients KA KS A S a b
    (clockMatterRatios ea) (clockMatterRatios es)
    (populationCutMode FA A a b) (populationCutMode FA A b a)
    (fun n => (populationCutMode FS S a b n).trace) (fun n => (populationCutMode FS S b a n).trace)
    (clock_matter_frame_formula KA a b A FA hFA ea hEa hKA)
    (clock_matter_frame_formula KA b a A FA hFA ea hEa hKA) _ _ hNine j k hDet
  · intro n
    have h := congrArg Matrix.trace (clock_matter_frame_formula KS a b S FS hFS es hEs hKS n)
    simpa only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, populationCutMode] using h
  · intro n
    have h := congrArg Matrix.trace (clock_matter_frame_formula KS b a S FS hFS es hEs hKS n)
    simpa only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, populationCutMode] using h

end PopulationSpectralSeparation

section NonproductPhaseEquations

/-- Spectator matrix obtained by fixing the active input row and column.
This slices the actual matter preparation without a product assumption. -/
def phaseMatterSlice (Ω : CMatrix Path Path) (p : Qubit × Qubit) : QMat :=
  Ω.submatrix (fun x => (p.1,x)) (fun y => (p.2,y))

private theorem matter_eq_phase_slice_sum (Ω : CMatrix Path Path) :
    Ω = ∑ p : Qubit × Qubit, (Matrix.single p.1 p.2 (1 : ℂ)) ⊗ₖ phaseMatterSlice Ω p := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.sum_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.single_apply, phaseMatterSlice, Matrix.submatrix_apply, ite_and, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

private def orderMatter_sourceLinear (W : WholeMat B) (i j : Label B) (c : Qubit) :
    CMatrix Path Path →ₗ[ℂ] CMatrix Path Path where
  toFun Ω := orderMatter (W * (Ω ⊗ₖ unit i j) * Wᴴ) c
  map_add' Ω Ψ := by
    ext a b
    simp only [orderMatter, Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul, matterBlock,
      Matrix.submatrix_apply, Matrix.sum_apply, Matrix.add_apply, Finset.sum_add_distrib]
  map_smul' z Ω := by
    ext a b
    simp only [orderMatter, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, matterBlock,
      Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, RingHom.id_apply,
      smul_eq_mul, Finset.mul_sum]

omit [Nonempty B] in
private theorem orderMatter_liftA_unit_slices (g : Gate B) (Ω : CMatrix Path Path)
    (i j : Label B) (c : Qubit) :
    orderMatter (localLiftA g * (Ω ⊗ₖ unit i j) * (localLiftA g)ᴴ) c =
      ∑ p : Qubit × Qubit, orderUnitReadout g (Matrix.single p.1 p.2 1) i j c ⊗ₖ phaseMatterSlice Ω p := by
  let F := orderMatter_sourceLinear (localLiftA g) i j c
  change F Ω = _
  conv_lhs => rw [matter_eq_phase_slice_sum Ω]
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => orderMatter_liftA_unit g _ _ i j c

/-- The arbitrary-source one-site phase test in active matrix-unit
coordinates. For common-square involutions the four choices of left
and right parity test these same per-order active maps. -/
theorem ctx_siteA_phase_slice_equation (ctx : QuantumContext B)
    (H : CMatrix (Label B) (Label B))
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : Gate B) (hg : localLiftA g ∈ ctx.G)
    (i j : Label B) (hij : i ≠ j) (m n : ℕ) :
    let term (i j : Label B) (c : Qubit) (p : Qubit × Qubit) : CMatrix Path Path :=
      (H i j • conjugateAt ctx.LA c m (orderUnitReadout g (Matrix.single p.1 p.2 1) i j c)) ⊗ₖ
        conjugateAt ctx.LB c m (phaseMatterSlice (clockedMatter ctx i.1 j.1 n) p)
    (∑ c : Qubit, ∑ p : Qubit × Qubit, (term i j c p - term j i c p)) = 0 := by
  intro term
  have h := ctx_two_sided_order_sum ctx _ hg _ (phase_probe_kernel ctx H hKer i j hij) m n
  simpa only [orderMatter_input_sub, temporalInput_unit, orderMatter_liftA_unit_slices,
    Matrix.mul_sub, Matrix.sub_mul, Finset.smul_sum, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, phase_unit_tensor_conjugation, Matrix.smul_kronecker,
    ← Finset.sum_sub_distrib, term] using h

end NonproductPhaseEquations

section ReachedComparisonSectors

/-- The matter sector selected by a sign of the reached comparison. -/
def comparisonMatterSector (K : CMatrix Path Path) (s : ℂ) : CMatrix Path Path :=
  (1 / 2 : ℂ) • (1 + s • K)

/-- The two clock orientations compressed inside a fixed matter sector. -/
def comparisonSectorSource (ctx : QuantumContext B) (P : CMatrix Path Path)
    (a b : Qubit) (n : ℕ) : CMatrix Path Path × CMatrix Path Path :=
  (P * clockedMatter ctx a b n * P,P * clockedMatter ctx b a n * P)

/-- A source-only condition which isolates a crossed unit after selecting
one comparison sector. -/
def ComparisonSectorSeparates (ctx : QuantumContext B) (P : CMatrix Path Path)
    (a b : Qubit) : Prop :=
  (P * ctx.ω.matrix * P,0) ∈ Submodule.span ℂ (Set.range (comparisonSectorSource ctx P a b))

/-- For Hermitian sector projectors, adjoint transports a forward
source certificate to the reverse cut. -/
theorem comparisonSectorSeparates_flip (ctx : QuantumContext B)
    (P : CMatrix Path Path) (hP : P.IsHermitian) (a b : Qubit)
    (h : ComparisonSectorSeparates ctx P a b) : ComparisonSectorSeparates ctx P b a := by
  let F := Submodule.span ℂ (Set.range (comparisonSectorSource ctx P a b))
  let R := Submodule.span ℂ (Set.range (comparisonSectorSource ctx P b a))
  have hTwist (c d : Qubit) (n : ℕ) :
      (P * clockedMatter ctx c d n * P)ᴴ = P * clockedMatter ctx d c n * P := by
    simp only [clockedMatter, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hP.eq, ctx.ω.positive.isHermitian.eq, Matrix.mul_assoc]
  have hMap (v : CMatrix Path Path × CMatrix Path Path) (hv : v ∈ F) :
      (v.1ᴴ,v.2ᴴ) ∈ R := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨n,rfl⟩
      exact Submodule.subset_span ⟨n, by
        simp only [comparisonSectorSource, hTwist]⟩
    · change ((0 : CMatrix Path Path)ᴴ,(0 : CMatrix Path Path)ᴴ) ∈ R
      simpa only [Matrix.conjTranspose_zero] using R.zero_mem
    · intro v w _ _ hv hw
      change ((v.1 + w.1)ᴴ,(v.2 + w.2)ᴴ) ∈ R
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_add]
      exact R.add_mem hv hw
    · intro z v _ hv
      change ((z • v.1)ᴴ,(z • v.2)ᴴ) ∈ R
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_smul]
      exact R.smul_mem (star z) hv
  have ht := hMap (P * ctx.ω.matrix * P,0) h
  simpa only [ComparisonSectorSeparates, Matrix.conjTranspose_mul, hP.eq,
    ctx.ω.positive.isHermitian.eq, Matrix.mul_assoc, Matrix.conjTranspose_zero, R] using ht

/-- A finite column-rank certificate suffices for the sector test.
The extra column is the untwisted forward source with zero reverse. -/
theorem comparisonSectorSeparates_of_finite_rank (ctx : QuantumContext B)
    (P : CMatrix Path Path) (a b : Qubit) (d : ℕ)
    (hRank : let F := Set.range (fun n : Fin d => comparisonSectorSource ctx P a b n.val)
      let v : CMatrix Path Path × CMatrix Path Path := (P * ctx.ω.matrix * P,0)
      Module.finrank ℂ (Submodule.span ℂ (insert v F)) =
        Module.finrank ℂ (Submodule.span ℂ F)) :
    ComparisonSectorSeparates ctx P a b := by
  let F := Set.range (fun n : Fin d => comparisonSectorSource ctx P a b n.val)
  let v : CMatrix Path Path × CMatrix Path Path := (P * ctx.ω.matrix * P,0)
  have hLe : Submodule.span ℂ F ≤ Submodule.span ℂ (insert v F) :=
    Submodule.span_mono (Set.subset_insert _ _)
  have hEq := Submodule.eq_of_le_of_finrank_eq hLe hRank.symm
  have hMem : v ∈ Submodule.span ℂ F := by
    rw [hEq]
    exact Submodule.subset_span (Set.mem_insert _ _)
  apply (Submodule.span_mono ?_) hMem
  rintro _ ⟨n,rfl⟩
  exact Set.mem_range_self (f := comparisonSectorSource ctx P a b) n.val

private theorem reached_comparison_unweighted (ctx : QuantumContext B)
    (hInv : IsUnit ctx.ω.matrix) (K : CMatrix Path Path) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Label B) (Label B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) :
    reachedOrderReflection ctx = K ⊗ₖ Matrix.diagonal f := by
  have hu : IsUnit (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Label B) (Label B))) := Matrix.IsUnit.kronecker hInv isUnit_one
  apply hu.mul_right_cancel
  rw [hCompare, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

private abbrev orderSign (c : Qubit) : ℂ := if c = 0 then 1 else -1

private theorem comparison_sign_sq (s : ℂ) (hs : s = 1 ∨ s = -1) : s * s = 1 := by
  rcases hs with rfl | rfl <;> norm_num

private theorem comparison_row_sector (ctx : QuantumContext B)
    (K : CMatrix Path Path) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hCompare : reachedOrderReflection ctx = K ⊗ₖ Matrix.diagonal f) (i k : Label B) :
    matterBlock ctx.T k i * comparisonMatterSector K (orderSign k.1 * f i) =
      matterBlock ctx.T k i := by
  let Z : WholeMat B := outputOrderSign Prod.fst
  let D := Matrix.diagonal f
  have hComm : Z * ctx.T = ctx.T * (K ⊗ₖ D) := by
    rw [← hCompare, reachedOrderReflection, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      (ctx.hG_unit _ ctx.hT_mem).2, Matrix.one_mul]
  have hLeft : matterBlock (Z * ctx.T) k i = orderSign k.1 • matterBlock ctx.T k i := by
    ext p q
    change (Z * ctx.T) (p,k) (q,i) = _
    simp only [Z, outputOrderSign, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    rfl
  have hRight : matterBlock (ctx.T * (K ⊗ₖ D)) k i =
      f i • (matterBlock ctx.T k i * K) := by
    rw [matterBlock_mul, Finset.sum_eq_single i]
    · simp only [matterBlock_kronecker, D, Matrix.diagonal_apply_eq, Matrix.mul_smul]
    · intro l _ hl
      simp only [matterBlock_kronecker, D, Matrix.diagonal_apply_ne _ hl, zero_smul, Matrix.mul_zero]
    · simp
  have h : matterBlock (Z * ctx.T) k i = matterBlock (ctx.T * (K ⊗ₖ D)) k i :=
    congrArg (fun W => matterBlock W k i) hComm
  rw [hLeft,hRight] at h
  let V := matterBlock ctx.T k i
  let s := orderSign k.1 * f i
  have hs : s = 1 ∨ s = -1 := by
    rcases hf i with hh | hh <;> by_cases hk : k.1 = 0 <;> simp [s, hh, hk]
  have h0 : V * K = s • V := by
    have h1 := congrArg (fun X : CMatrix Path Path => f i • X) h.symm
    change f i • (f i • (V * K)) = f i • (orderSign k.1 • V) at h1
    simpa only [smul_smul, comparison_sign_sq _ (hf i), one_smul,
      mul_comm (f i) (orderSign k.1), s] using h1
  change V * comparisonMatterSector K s = V
  rw [comparisonMatterSector, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
    h0, smul_smul, comparison_sign_sq _ hs, one_smul, ← two_smul ℂ V, smul_smul]
  norm_num

private theorem comparison_sector_hermitian (K : CMatrix Path Path) (hK : K.IsHermitian)
    (s : ℂ) (hs : s = 1 ∨ s = -1) :
    (comparisonMatterSector K s).IsHermitian := by
  show (comparisonMatterSector K s)ᴴ = comparisonMatterSector K s
  rcases hs with rfl | rfl <;>
    simp [comparisonMatterSector, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, hK.eq]

/-- The reached comparison fixes the matter sector before a population
is taken. The paired source test then decouples that population at
arbitrary circuit depth, with no condition on its local alphabet. -/
theorem ctx_terminal_comparison_sector_population_split (ctx : QuantumContext B)
    (K : CMatrix Path Path) (hK : K.IsHermitian) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hCompare : reachedOrderReflection ctx = K ⊗ₖ Matrix.diagonal f)
    (H : CMatrix (Label B) (Label B))
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i j k : Label B) (hij : i ≠ j) (he : H i j ≠ 0) (hSign : f i = f j)
    (hSpan : ComparisonSectorSeparates ctx (comparisonMatterSector K (orderSign k.1 * f i)) i.1 j.1) :
    unitPopulation ctx ctx.T i j k 0 = 0 := by
  let s := orderSign k.1 * f i
  let P := comparisonMatterSector K s
  let U := matterBlock ctx.T k i
  let V := matterBlock ctx.T k j
  have hs : s = 1 ∨ s = -1 := by
    rcases hf i with hh | hh <;> by_cases hk : k.1 = 0 <;> simp [s, hh, hk]
  have hP : Pᴴ = P := (comparison_sector_hermitian K hK s hs).eq
  have hU : U * P = U := comparison_row_sector ctx K f hf hCompare i k
  have hV : V * P = V := by
    have h := comparison_row_sector ctx K f hf hCompare j k
    rwa [← hSign] at h
  have hU' : P * Uᴴ = Uᴴ := by
    simpa only [Matrix.conjTranspose_mul, hP] using congrArg Matrix.conjTranspose hU
  have hV' : P * Vᴴ = Vᴴ := by
    simpa only [Matrix.conjTranspose_mul, hP] using congrArg Matrix.conjTranspose hV
  have hCut (X : CMatrix Path Path) : U * (P * X * P) * Vᴴ = U * X * Vᴴ := by
    calc
      _ = (U * P) * X * (P * Vᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU,hV']
  have hRev (X : CMatrix Path Path) : V * (P * X * P) * Uᴴ = V * X * Uᴴ := by
    calc
      _ = (V * P) * X * (P * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV,hU']
  have hTest (n : ℕ) :
      H i j * activePopulationLinear U V (comparisonSectorSource ctx P i.1 j.1 n).1 =
        H j i * activePopulationLinear V U (comparisonSectorSource ctx P i.1 j.1 n).2 := by
    change H i j * (U * (P * clockedMatter ctx i.1 j.1 n * P) * Vᴴ).trace =
      H j i * (V * (P * clockedMatter ctx j.1 i.1 n * P) * Uᴴ).trace
    rw [hCut,hRev]
    exact ctx_phase_population_equation ctx H hKer ctx.T ctx.hT_mem i j k hij n
  have hz := paired_functionals_split (comparisonSectorSource ctx P i.1 j.1) (P * ctx.ω.matrix * P)
    (activePopulationLinear U V) (activePopulationLinear V U) (H i j) (H j i)
    he hTest hSpan
  change (U * (P * ctx.ω.matrix * P) * Vᴴ).trace = 0 at hz
  rw [hCut] at hz
  simpa only [unitPopulation, clockedMatter, pow_zero, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one, U, V] using hz

/-- If both reached matter sectors separate the cross-order sources,
a full-rank strict phase can have only same-order edges. -/
theorem ctx_full_rank_no_cross_phase_of_comparison_sector_spans (ctx : QuantumContext B)
    (hInv : IsUnit ctx.ω.matrix)
    (K : CMatrix Path Path) (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K = 1) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Label B) (Label B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hSpan : ∀ (a b : Qubit), a ≠ b → ∀ s : ℂ, (s = 1 ∨ s = -1) →
      ComparisonSectorSeparates ctx (comparisonMatterSector K s) a b)
    (H : CMatrix (Label B) (Label B)) (hH : H.IsHermitian)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i j : Label B) (hCross : i.1 ≠ j.1) :
    H i j = 0 := by
  by_contra he
  have hij : i ≠ j := fun e => hCross (congrArg Prod.fst e)
  have hj := reached_comparison_unweighted ctx hInv K f hCompare
  have hFactor (X : CMatrix (Label B) (Label B)) :
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ X) * reachedOrderReflection ctx =
        ctx.ω.matrix ⊗ₖ (Matrix.diagonal f * X * Matrix.diagonal f) := by
    rw [hj, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      hComm.eq, Matrix.mul_assoc ctx.ω.matrix, hSq, Matrix.mul_one]
  have hD := compressedEffect_commutes_of_reflection ctx f hf hFactor
  apply he
  apply ctx_phase_edge_zero_of_terminal_populations ctx H hH hKer i j hij
  intro k
  by_cases hSign : f i = f j
  · let s := orderSign k.1 * f i
    have hs : s = 1 ∨ s = -1 := by
      rcases hf i with hh | hh <;> by_cases hk : k.1 = 0 <;> simp [s, hh, hk]
    exact ctx_terminal_comparison_sector_population_split ctx K hK f hf hj H hKer i j k hij he hSign
      (hSpan i.1 j.1 hCross s hs)
  · rw [unitPopulation_zero_power_eq_effect, trace_mul_unit]
    by_contra hNonzero
    exact hSign (diagonal_commute_entry (hD k) hNonzero).symm

/-- At four labels the literal comparison forces every strict edge to
cross orders. Thus the two-sector source test excludes the strict branch
for arbitrary terminal depth and an unrestricted local alphabet. -/
theorem quantum_model_two_bus_no_strict_phase_of_comparison_sector_spans
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin 2) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext (Fin 2)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (hInv : IsUnit ctx.ω.matrix)
    (K : CMatrix Path Path) (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K = 1) (f : Qubit × Fin 2 → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin 2) (Qubit × Fin 2))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hSpan : ∀ (a b : Qubit), a ≠ b → ∀ s : ℂ, (s = 1 ∨ s = -1) →
      ComparisonSectorSeparates ctx (comparisonMatterSector K s) a b)
    (H : CMatrix (Qubit × Fin 2) (Qubit × Fin 2)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) : False := by
  have hCross := quantum_model_strict_two_bus_only_cross_order_edges kappa m hB hG hBg
    e hOrder ctx hω hT H hDiag hNe hKer
  apply hNe
  ext i j
  by_contra he
  exact he (ctx_full_rank_no_cross_phase_of_comparison_sector_spans ctx hInv K hK hComm hSq f hf
    hCompare hSpan H hH hKer i j (hCross i j he))

end ReachedComparisonSectors

section BalancedComparison

/-- In a simple preparation eigenframe, a traceless comparison reflection
selects exactly two preparation eigenlines for either sign. -/
theorem comparisonMatterSector_eq_two_eigenline_projection
    (Ω K U : CMatrix Path Path) (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1)
    (d : Path → ℂ) (hDistinct : Function.Injective d) (hΩ : Uᴴ * Ω * U = Matrix.diagonal d)
    (hComm : Commute K Ω) (hSq : K * K = 1) (hTrace : K.trace = 0)
    (s : ℂ) (hs : s = 1 ∨ s = -1) :
    ∃ S : Finset Path, S.card = 2 ∧ comparisonMatterSector K s = U * diagProj S * Uᴴ := by
  let u : unitary (CMatrix Path Path) := ⟨U,hU⟩
  let F := Unitary.conjStarAlgAut ℂ _ (star u)
  have hF (X : CMatrix Path Path) : F X = Uᴴ * X * U := by
    simp only [F, Unitary.conjStarAlgAut_apply, Unitary.coe_star,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, u]
  let R := F K
  have hFO : F Ω = Matrix.diagonal d := (hF Ω).trans hΩ
  have hRComm : Commute R (Matrix.diagonal d) := by
    rw [← hFO]
    exact hComm.map F.toRingHom
  let k (i : Path) := R i i
  have hDiag : R = Matrix.diagonal k := by
    ext i j
    by_cases h : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq, k]
    · rw [Matrix.diagonal_apply_ne _ h]
      have hh := congrFun (congrFun hRComm.eq i) j
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hh
      apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr (fun e => h (hDistinct e)))
      linear_combination -hh
  have hR2 : R * R = 1 := by
    change F K * F K = 1
    rw [← map_mul, hSq, map_one]
  have hk (i : Path) : k i = 1 ∨ k i = -1 := by
    rw [hDiag, Matrix.diagonal_mul_diagonal] at hR2
    have he := congrFun (congrFun hR2 i) i
    exact mul_self_eq_one_iff.mp
      (by simpa only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] using he)
  let S : Finset Path := Finset.univ.filter (fun i => k i = s)
  have hSec : comparisonMatterSector R s = diagProj S := by
    rw [hDiag]
    ext i j
    by_cases hij : i = j
    · subst j
      rcases hs with rfl | rfl <;> rcases hk i with hi | hi <;>
        norm_num [comparisonMatterSector, diagProj, S, hi]
    · simp [comparisonMatterSector, diagProj, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hTrR : R.trace = 0 := by
    change (F K).trace = 0
    rw [hF, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU.2, Matrix.one_mul, hTrace]
  have hCardTrace : (diagProj S).trace = (S.card : ℂ) := by
    rw [diagProj, Matrix.trace_diagonal, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hPath : (Fintype.card Path : ℂ) = 4 := by
    change (Fintype.card (Qubit × Qubit) : ℂ) = 4
    norm_num [Fintype.card_prod]
  have hCard : (S.card : ℂ) = 2 := by
    rw [← hCardTrace, ← hSec, comparisonMatterSector, Matrix.trace_smul, Matrix.trace_add,
      Matrix.trace_one, Matrix.trace_smul, hPath, hTrR, smul_zero, add_zero]
    norm_num [smul_eq_mul]
  refine ⟨S,by exact_mod_cast hCard, F.injective ?_⟩
  have hLeft : F (comparisonMatterSector K s) = comparisonMatterSector R s := by
    simp only [comparisonMatterSector, map_smul, map_add, map_one, R]
  change F (comparisonMatterSector K s) = F (U * diagProj S * Uᴴ)
  rw [hLeft, hSec, hF]
  calc
    _ = (Uᴴ * U) * diagProj S * (Uᴴ * U) := by rw [hU.1, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- For a balanced reached reflection, source certificates for the six
two-eigenline compressions exclude the literal four-label strict branch.
The terminal circuit and its local alphabet can be arbitrary. -/
theorem quantum_model_two_bus_no_strict_phase_of_balanced_comparison
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin 2) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext (Fin 2)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (hInv : IsUnit ctx.ω.matrix)
    (K : CMatrix Path Path) (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K = 1) (hTrace : K.trace = 0)
    (f : Qubit × Fin 2 → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin 2) (Qubit × Fin 2))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (U : CMatrix Path Path) (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1)
    (d : Path → ℂ) (hDistinct : Function.Injective d) (hDiagΩ : Uᴴ * ctx.ω.matrix * U = Matrix.diagonal d)
    (hSource : ∀ S : Finset Path, S.card = 2 →
      ComparisonSectorSeparates ctx (U * diagProj S * Uᴴ) 0 1)
    (H : CMatrix (Qubit × Fin 2) (Qubit × Fin 2)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) : False := by
  refine quantum_model_two_bus_no_strict_phase_of_comparison_sector_spans
    kappa m hB hG hBg e hOrder ctx hω hT hInv K hK hComm hSq f hf hCompare ?_ H hH hDiag hNe hKer
  intro a b hab s hs
  obtain ⟨S,hCard,hS⟩ := comparisonMatterSector_eq_two_eigenline_projection
    ctx.ω.matrix K U hU d hDistinct hDiagΩ hComm hSq hTrace s hs
  rw [hS]
  have hP : (U * diagProj S * Uᴴ).IsHermitian := by
    show (U * diagProj S * Uᴴ)ᴴ = _
    have hD : (diagProj S)ᴴ = diagProj S := by
      rw [diagProj, Matrix.diagonal_conjTranspose]
      congr 1
      funext i
      by_cases hi : i ∈ S <;> simp [hi]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD, Matrix.mul_assoc]
  fin_cases a <;> fin_cases b
  · exact (hab rfl).elim
  · exact hSource S hCard
  · exact comparisonSectorSeparates_flip ctx _ hP 0 1 (hSource S hCard)
  · exact (hab rfl).elim

end BalancedComparison

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedClose
