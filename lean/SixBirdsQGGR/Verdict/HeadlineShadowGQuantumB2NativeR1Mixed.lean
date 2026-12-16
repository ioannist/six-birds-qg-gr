import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close

/-!
# Reduced clock slices for the mixed Strict-B2 frontier

The mixed-word test varies the output observable before taking the trace.
Its unknown is a relative qubit unitary. The trace tests place the clock
slices in its centralizer, whose dimension is at most two for a nonscalar
qubit matrix. This replaces the full-span premise in the mixed-word step.
The arbitrary-depth return still requires diagonal one-site orbits.

Independent and simultaneous clock spans use distinct observations. The
finite spectral formulas below group repeated frequencies before taking
either span. In particular a product preparation contributes one seed, up
to scalar, on each independent rectangle.

## Exact source-clock controls

The ranks were computed in SymPy 1.14.0 over Gaussian rationals. Set
`R(c,s) = [[c,-s],[s,c]]`. The frames at A are
`R(4/5,3/5), R(5/13,12/13)` and those at B are
`R(12/13,5/13), R(3/5,4/5)`. The clocks are
`V_a diag(1,z) V_aᴴ`, with `z = (3+4i)/5` at A
and `z = (5+12i)/13` at B. Replace the second frame by the first
with columns reversed for the commuting case. Use `z = -1` on
both branches at both sites for the involutions.

The mixed factors are
`σ = [[2/3,i/7],[-i/7,1/3]]` and
`τ = [[3/5,1/7+i/11],[1/7-i/11,2/5]]`.
For Type I replace σ by the projector on `x = (3/5,4/5)`.
The rank-two controls are mixtures with weights 2/3 and 1/3
of the projectors on the two vectors `|00⟩, |11⟩` or on
`|00⟩, x ⊗ y` with `y = (5/13,12/13)`.

For each cut and each power `n = 0, …, 8`, transport the whole
matrix by the left and right joint clocks of the cut. Vectorize its
four active slices to obtain the columns. For coupled ranks, stack
the selected cuts using the same power and spectator entries.
Individual ranks below are ordered (00,11,01,10). Coupled ranks
are ordered (all,same,cross).

* Both product controls, at both sites, give (3,3,3,3) and (12,6,6)
  for the generic and commuting clocks, and (2,2,2,2) and (5,3,3)
  for the involutions.
* The rank-two classical and nonorthogonal controls have (4,4,4,4)
  at both sites for the generic clocks, with coupled ranks (15,7,8)
  and (16,8,8), respectively. Under the involutions both have
  (3,3,4,4), with coupled ranks (6,4,5) and (6,5,5). In these
  involution controls the same-order modes have two diagonal
  directions and one jointly transported off-diagonal direction.
* With equatorial frames at A, the classical control gives
  (3,3,3,3)/(12,6,6) at A and (4,4,4,4)/(14,7,7) at B.
  With equatorial frames at both sites it gives the A profile at
  both. The first equatorial frame has columns (1,i) and (1,-i)
  divided by √2, and the other reverses the columns.
* For the ray-aligned nonorthogonal control take frames
  ((I,R(4/5,3/5))) and ((I,R(5/13,12/13))) at A and B.
  The ranks are (4,4,4,4)/(16,8,8) at A and (4,4,3,3)/(14,8,6)
  at B.

In each product sample the zeroth and first active slices fail
to commute on all four cuts at both sites. The Type I spectator
rays at power one have nonzero determinant in each clock profile.

For the unequal-weight unitary control, enumerate the eight basis
vectors e₀ through e₇ in qubit-major order with mediator labels
00, 01, 10, 11. Use the columns
e₀, (3e₄+4e₅)/5, e₁, (-4e₄+3e₅)/5,
e₂, (-4e₆+3e₇)/5, e₃, (-3e₆-4e₇)/5.
On both same-order cuts, the two off-diagonal active entries vanish
for every matrix-unit test. The weights (4/7,3/7) cancel the
diagonal active entries. For the upper off-diagonal observable
and the forward within-order label pair those entries are
(3/5,-4/5). The equal-weight signed swap is proved below and has
zero uncontracted entries on every cross-order cut.

These computations concern the source-clock geometry. The circuit
theorems explicitly state the remaining one-site hypotheses.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1Mixed

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGQuantumContext HeadlineShadowGDecision HeadlineShadowGQFTExclusion
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR12Master HeadlineShadowGQuantumB2NativeR12Close

open private siteBSlice siteB_slice_temporal_action paired_clock_eigenframe
  frame_eigenvalues_unit clock_matter_frame_formula clockMatterRatios clockMatterModes
  span_of_distinct_frequency_modes power_filter frame_pow clock_ratios_distinct
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Master
open private clockSlicePairing_spectator siteBSlice_spectator siteBSlice_active
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close
open private two_qubit_kronecker_pow local_power_adjoint_mul
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose

/-- Commutator tests for all output observables are exactly centralizer tests
for the active input slices, even on a nonsymmetric source rectangle. -/
theorem trace_commutator_tests_iff_commute (S M : CMatrix Qubit Qubit) :
    (∀ O : CMatrix Qubit Qubit, (S * (O * M - M * O)).trace = 0) ↔ Commute S M := by
  have hTrace (O : CMatrix Qubit Qubit) :
      (S * (O * M - M * O)).trace = (O * (M * S - S * M)).trace := by
    simp only [Matrix.mul_sub, Matrix.trace_sub]
    have hLeft : (S * (O * M)).trace = (O * (M * S)).trace := by
      calc
        _ = (M * (S * O)).trace := by rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = ((M * S) * O).trace := by rw [Matrix.mul_assoc]
        _ = _ := Matrix.trace_mul_comm _ _
    rw [hLeft, ← Matrix.mul_assoc S M O, Matrix.trace_mul_comm (S * M) O]
  constructor
  · intro h
    have hZero : M * S - S * M = 0 := by
      ext i j
      simpa only [hTrace, Matrix.trace_single_mul, one_smul, Matrix.zero_apply] using
        h (Matrix.single j i (1 : ℂ))
    exact (sub_eq_zero.mp hZero).symm
  · intro h O
    rw [hTrace, h.symm.eq, sub_self, Matrix.mul_zero, Matrix.trace_zero]

/-- The two off-diagonal matrix units generate every traceless
direction by commutation with arbitrary qubit observables. -/
theorem span_slice_commutators_eq_trace_ker
    (W : Submodule ℂ (CMatrix Qubit Qubit))
    (h01 : Matrix.single 0 1 (1 : ℂ) ∈ W) (h10 : Matrix.single 1 0 (1 : ℂ) ∈ W) :
    Submodule.span ℂ {C | ∃ S ∈ W, ∃ O : CMatrix Qubit Qubit, C = S * O - O * S} =
      (Matrix.traceLinearMap (n := Qubit) (R := ℂ) ℂ).ker := by
  let L := Submodule.span ℂ {C | ∃ S ∈ W, ∃ O : CMatrix Qubit Qubit, C = S * O - O * S}
  let E (i j : Qubit) := Matrix.single i j (1 : ℂ)
  let Z := E 0 0 - E 1 1
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨S,_,O,rfl⟩
    apply LinearMap.mem_ker.mpr
    change (S * O - O * S).trace = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm S O, sub_self]
  · intro C hC
    have hTrace : C 0 0 + C 1 1 = 0 := by
      simpa only [LinearMap.mem_ker, Matrix.traceLinearMap_apply, Matrix.trace_fin_two] using hC
    have hZ : Z ∈ L := by
      apply Submodule.subset_span
      refine ⟨E 0 1,h01,E 1 0,?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [E,Z]
    have hE01 : E 0 1 ∈ L := by
      apply Submodule.subset_span
      refine ⟨E 0 1,h01,E 1 1,?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [E]
    have hE10 : E 1 0 ∈ L := by
      apply Submodule.subset_span
      refine ⟨E 1 0,h10,E 0 0,?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [E]
    have hEq : C = C 0 0 • Z + C 0 1 • E 0 1 + C 1 0 • E 1 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [E,Z]
      linear_combination hTrace
    rw [hEq]
    exact Submodule.add_mem L (Submodule.add_mem L (Submodule.smul_mem L _ hZ)
      (Submodule.smul_mem L _ hE01)) (Submodule.smul_mem L _ hE10)

private theorem qubit_centralizer_le_span (M : CMatrix Qubit Qubit)
    (hNS : ∀ μ : ℂ, M ≠ μ • (1 : CMatrix Qubit Qubit)) :
    ∀ S : CMatrix Qubit Qubit, Commute S M →
      S ∈ Submodule.span ℂ (Set.range (![1, M] : Fin 2 → CMatrix Qubit Qubit)) := by
  intro S hSM
  let F := Submodule.span ℂ (Set.range (![1, M] : Fin 2 → CMatrix Qubit Qubit))
  have hI : (1 : CMatrix Qubit Qubit) ∈ F := Submodule.subset_span ⟨0, rfl⟩
  have hM : M ∈ F := Submodule.subset_span ⟨1, rfl⟩
  have he (i j : Qubit) := congrFun (congrFun hSM.eq i) j
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at he
  have represent (c : ℂ) (h01 : S 0 1 = c * M 0 1)
      (h10 : S 1 0 = c * M 1 0)
      (hDiff : S 0 0 - S 1 1 = c * (M 0 0 - M 1 1)) : S ∈ F := by
    let d := S 0 0 - c * M 0 0
    have hEq : S = d • 1 + c • M := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp
      · dsimp [d]; ring
      · exact h01
      · exact h10
      · dsimp [d]; linear_combination -hDiff
    rw [hEq]
    exact Submodule.add_mem F (Submodule.smul_mem F d hI) (Submodule.smul_mem F c hM)
  by_cases h01 : M 0 1 = 0
  · by_cases h10 : M 1 0 = 0
    · have hD : M 0 0 - M 1 1 ≠ 0 := by
        intro hz
        apply hNS (M 0 0)
        have hd := sub_eq_zero.mp hz
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h01, h10, hd]
      have e01 : S 0 1 = 0 := by
        apply (mul_eq_zero.mp (show S 0 1 * (M 0 0 - M 1 1) = 0 by
          have h := he 0 1
          rw [h01] at h
          linear_combination -h)).resolve_right hD
      have e10 : S 1 0 = 0 := by
        apply (mul_eq_zero.mp (show S 1 0 * (M 0 0 - M 1 1) = 0 by
          have h := he 1 0
          rw [h10] at h
          linear_combination h)).resolve_right hD
      refine represent ((S 0 0 - S 1 1) / (M 0 0 - M 1 1))
        (by simp [h01, e01]) (by simp [h10, e10]) ?_
      exact (div_mul_cancel₀ _ hD).symm
    · let c := S 1 0 / M 1 0
      have hc : c * M 1 0 = S 1 0 := div_mul_cancel₀ _ h10
      have e01 : S 0 1 = 0 := by
        apply (mul_eq_zero.mp (show S 0 1 * M 1 0 = 0 by
          have h := he 0 0
          rw [h01] at h
          linear_combination h)).resolve_right h10
      refine represent c (by simp [h01, e01]) hc.symm ?_
      apply mul_right_cancel₀ h10
      calc
        (S 0 0 - S 1 1) * M 1 0 = S 1 0 * (M 0 0 - M 1 1) := by
          linear_combination -(he 1 0)
        _ = (c * (M 0 0 - M 1 1)) * M 1 0 := by rw [mul_right_comm, hc]
  · let c := S 0 1 / M 0 1
    have hc : c * M 0 1 = S 0 1 := div_mul_cancel₀ _ h01
    refine represent c hc.symm ?_ ?_
    · apply mul_right_cancel₀ h01
      calc
        S 1 0 * M 0 1 = S 0 1 * M 1 0 := by linear_combination -(he 0 0)
        _ = (c * M 1 0) * M 0 1 := by rw [mul_right_comm, hc]
    · apply mul_right_cancel₀ h01
      calc
        (S 0 0 - S 1 1) * M 0 1 = S 0 1 * (M 0 0 - M 1 1) := by
          linear_combination he 0 1
        _ = (c * (M 0 0 - M 1 1)) * M 0 1 := by rw [mul_right_comm, hc]

/-- Three linearly independent active clock slices suffice to make a qubit
matrix scalar when every slice annihilates every commutator against it. -/
theorem qubit_scalar_of_trace_commutator_finrank_ge_three
    (W : Submodule ℂ (CMatrix Qubit Qubit)) (hRank : 3 ≤ Module.finrank ℂ W)
    (M : CMatrix Qubit Qubit)
    (hTest : ∀ S ∈ W, ∀ O : CMatrix Qubit Qubit, (S * (O * M - M * O)).trace = 0) :
    ∃ μ : ℂ, M = μ • (1 : CMatrix Qubit Qubit) := by
  by_contra h
  push_neg at h
  have hBound := Submodule.finrank_mono (show W ≤ Submodule.span ℂ
      (Set.range (![1, M] : Fin 2 → CMatrix Qubit Qubit)) from
    fun S hS => qubit_centralizer_le_span M h S
      ((trace_commutator_tests_iff_commute S M).mp (hTest S hS)))
  have hTwo : Module.finrank ℂ (Submodule.span ℂ
      (Set.range (![1, M] : Fin 2 → CMatrix Qubit Qubit))) ≤ 2 := by
    simpa only [Fintype.card_fin] using finrank_range_le_card (R := ℂ) (![1, M] : Fin 2 → CMatrix Qubit Qubit)
  omega

/-- A pair of noncommuting tested slices already suffices. This includes the
two off-diagonal matrix units in a common eigenbasis. -/
theorem qubit_scalar_of_two_trace_commutator_tests
    (S T M : CMatrix Qubit Qubit) (hST : ¬ Commute S T)
    (hS : ∀ O : CMatrix Qubit Qubit, (S * (O * M - M * O)).trace = 0)
    (hT : ∀ O : CMatrix Qubit Qubit, (T * (O * M - M * O)).trace = 0) :
    ∃ μ : ℂ, M = μ • (1 : CMatrix Qubit Qubit) := by
  by_contra h
  push_neg at h
  apply hST
  have hSM := (trace_commutator_tests_iff_commute S M).mp hS
  have hTM := (trace_commutator_tests_iff_commute T M).mp hT
  have hSub : Submodule.span ℂ (Set.range (![1, M] : Fin 2 → CMatrix Qubit Qubit)) ≤
      ((LinearMap.mulLeft ℂ S) - (LinearMap.mulRight ℂ S)).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    fin_cases i
    · change S * 1 - 1 * S = 0
      simp
    · exact sub_eq_zero.mpr hSM.eq
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hSub (qubit_centralizer_le_span M h T hTM)))

/-- On a product preparation, including a rank-one factor, all spectator
slices of an independent rectangle use the same active seed. -/
theorem matterClockSliceSubspace_eq_productOrbit
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B] (ctx : QuantumContext B)
    (σ τ : CMatrix Qubit Qubit) (hσ : σ ≠ 0) (hω : ctx.ω.matrix = σ ⊗ₖ τ) (a b : Qubit) :
    matterClockSliceSubspace ctx a b = clockSliceSubspace ctx.LB a b τ := by
  have hSlice (i j : Qubit) : siteBSlice ctx.ω.matrix i j = σ i j • τ := by
    ext u v
    simp only [siteBSlice, hω, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  obtain ⟨i,j,hn⟩ : ∃ i j, σ i j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hσ (Matrix.ext h)
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨⟨n,u,v⟩,rfl⟩
    change ctx.LB a ^ n * siteBSlice ctx.ω.matrix u v * (ctx.LB b ^ n)ᴴ ∈ _
    rw [hSlice, Matrix.mul_smul, Matrix.smul_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n,rfl⟩)
  · rintro _ ⟨n,rfl⟩
    have hz := Submodule.subset_span (R := ℂ)
      (Set.mem_range_self (f := fun t : ℕ × (Qubit × Qubit) =>
        ctx.LB a ^ t.1 * siteBSlice ctx.ω.matrix t.2.1 t.2.2 * (ctx.LB b ^ t.1)ᴴ) (n,i,j))
    rw [hSlice, Matrix.mul_smul, Matrix.smul_mul] at hz
    exact (Submodule.smul_mem_iff _ hn).mp hz

/-- Both same-order and cross-order product ranks are at most three
under the actual similarity hypotheses on the two clock branches. -/
theorem matterClockSliceSubspace_product_finrank_le_three
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B] (ctx : QuantumContext B)
    (σ τ : CMatrix Qubit Qubit) (hσ : σ ≠ 0) (hω : ctx.ω.matrix = σ ⊗ₖ τ) (a b : Qubit) :
    Module.finrank ℂ (matterClockSliceSubspace ctx a b) ≤ 3 := by
  rw [matterClockSliceSubspace_eq_productOrbit ctx σ τ hσ hω a b]
  exact ctx_clockSliceSubspace_finrank_le_three ctx a b τ

section ClockModes

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- The shared diagonal frequency and the two relative qubit frequencies. -/
abbrev pairedClockRatios (e : Qubit → ℂ) : Fin 3 → ℂ := clockMatterRatios e

/-- Spectral components with the same frequency contribute one sum. -/
def groupedMode {ι E : Type*} [Fintype ι] [AddCommMonoid E]
    (r : ι → ℂ) (A : ι → E) (z : ℂ) : E :=
  ∑ i ∈ Finset.univ.filter (fun i => r i = z), A i

private theorem grouped_mode_expansion {ι E : Type*} [Fintype ι] [AddCommMonoid E] [Module ℂ E]
    (r : ι → ℂ) (A : ι → E) (n : ℕ) :
    ∑ i, r i ^ n • A i =
      ∑ z ∈ Finset.univ.image r, z ^ n • groupedMode r A z := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem r (Finset.mem_univ i))]
  apply Finset.sum_congr rfl
  intro z _
  rw [groupedMode, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

private theorem span_family_clock_modes {ι J E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℂ E]
    (r : ι → ℂ) (A : J → ι → E) (orbit : ℕ → J → E)
    (hOrbit : ∀ n j, orbit n j = ∑ i, r i ^ n • A j i) :
    Submodule.span ℂ (Set.range fun t : ℕ × J => orbit t.1 t.2) =
      Submodule.span ℂ (Set.range fun t : ↥(Finset.univ.image r : Finset ℂ) × J =>
        groupedMode r (A t.2) t.1) := by
  let F := (Finset.univ.image r : Finset ℂ)
  let e := Fintype.equivFin (↥F)
  have hSpan (j : J) : Submodule.span ℂ (Set.range fun n : ℕ => orbit n j) =
      Submodule.span ℂ (Set.range fun z : ↥F => groupedMode r (A j) z) := by
    have he : Function.Injective (fun k => ((e.symm k : ↥F) : ℂ)) :=
      Subtype.val_injective.comp e.symm.injective
    have hPow (n : ℕ) : orbit n j = ∑ k, ((e.symm k : ↥F) : ℂ) ^ n •
        groupedMode r (A j) (e.symm k : ↥F) := by
      rw [hOrbit, grouped_mode_expansion]
      calc
        _ = ∑ z : ↥F, (z : ℂ) ^ n • groupedMode r (A j) z :=
          (Finset.sum_attach F _).symm
        _ = _ := (Equiv.sum_comp e.symm (fun z : ↥F =>
            (z : ℂ) ^ n • groupedMode r (A j) z)).symm
    rw [span_of_distinct_frequency_modes _ he _ _ hPow]
    congr 1
    ext x
    constructor
    · rintro ⟨k,rfl⟩
      exact ⟨e.symm k,rfl⟩
    · rintro ⟨z,rfl⟩
      exact ⟨e z,by simp⟩
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨⟨n,j⟩,rfl⟩
    have hm : orbit n j ∈ Submodule.span ℂ (Set.range fun z : ↥F => groupedMode r (A j) z) := by
      rw [← hSpan]
      exact Submodule.subset_span ⟨n,rfl⟩
    refine (Submodule.span_le.mpr ?_) hm
    rintro _ ⟨z,rfl⟩
    exact Submodule.subset_span ⟨(z,j),rfl⟩
  · rintro _ ⟨⟨z,j⟩,rfl⟩
    have hm : groupedMode r (A j) z ∈ Submodule.span ℂ (Set.range fun n : ℕ => orbit n j) := by
      rw [hSpan]
      exact Submodule.subset_span ⟨z,rfl⟩
    refine (Submodule.span_le.mpr ?_) hm
    rintro _ ⟨n,rfl⟩
    exact Submodule.subset_span ⟨(n,j),rfl⟩

private theorem span_family_clock_first_powers {ι J E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℂ E]
    (r : ι → ℂ) (A : J → ι → E) (orbit : ℕ → J → E)
    (hOrbit : ∀ n j, orbit n j = ∑ i, r i ^ n • A j i)
    (N : ℕ) (hN : Fintype.card ι ≤ N) :
    Submodule.span ℂ (Set.range fun t : ℕ × J => orbit t.1 t.2) =
      Submodule.span ℂ (Set.range fun t : Fin N × J => orbit t.1.val t.2) := by
  apply le_antisymm
  · rw [span_family_clock_modes r A orbit hOrbit]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨z,j⟩,rfl⟩
    let F := (Finset.univ.image r : Finset ℂ)
    let e := Fintype.equivFin (↥F)
    have hCard : Fintype.card ↥F ≤ N := by
      calc
        _ = F.card := Fintype.card_coe F
        _ ≤ (Finset.univ : Finset ι).card := Finset.card_image_le
        _ ≤ N := by simpa only [Finset.card_univ] using hN
    let μ (k : Fin (Fintype.card ↥F)) : ℂ := (e.symm k : ↥F)
    have hm : Function.Injective μ := Subtype.val_injective.comp e.symm.injective
    have hPow (n : ℕ) : orbit n j = ∑ k, μ k ^ n • groupedMode r (A j) (μ k) := by
      rw [hOrbit, grouped_mode_expansion]
      calc
        _ = ∑ w : ↥F, (w : ℂ) ^ n • groupedMode r (A j) w :=
          (Finset.sum_attach F _).symm
        _ = _ := (Equiv.sum_comp e.symm (fun w : ↥F =>
            (w : ℂ) ^ n • groupedMode r (A j) w)).symm
    obtain ⟨c,hc⟩ := power_filter μ hm (e z)
    have hf : (∑ n : Fin (Fintype.card ↥F), c n • orbit n.val j) =
        groupedMode r (A j) z := by
      simp_rw [hPow, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul,hc]
      simp [μ]
    change groupedMode r (A j) z ∈ _
    rw [← hf]
    exact Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨(⟨n.val,n.isLt.trans_le hCard⟩,j),rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨n,j⟩,rfl⟩
    exact Submodule.subset_span ⟨(n.val,j),rfl⟩

/-- A single active frequency in paired clock frames. -/
def sliceMode
    (V : Qubit → CMatrix Qubit Qubit) (a b : Qubit) (S : CMatrix Qubit Qubit) (k : Fin 3) :
    CMatrix Qubit Qubit :=
  V a * clockMatterModes ((V a)ᴴ * S * V b) k * (V b)ᴴ

/-- Exact independent rectangle geometry in the paired eigenframes. Each
mode sums all entries with the same frequency prior to taking the span.
In the projective involution case the two off-diagonal modes merge. -/
theorem matterClockSliceSubspace_eq_grouped_modes (ctx : QuantumContext B)
    (a b : Qubit) (V : Qubit → CMatrix Qubit Qubit)
    (hv : ∀ c, (V c)ᴴ * V c = 1) (e : Qubit → ℂ)
    (he : ∀ i, e i * star (e i) = 1)
    (hL : ∀ c, ctx.LB c = V c * Matrix.diagonal e * (V c)ᴴ) :
    matterClockSliceSubspace ctx a b =
      Submodule.span ℂ (Set.range fun t :
          ↥(Finset.univ.image (pairedClockRatios e) : Finset ℂ) × (Qubit × Qubit) =>
        groupedMode (pairedClockRatios e)
          (sliceMode V a b (siteBSlice ctx.ω.matrix t.2.1 t.2.2)) t.1) := by
  exact span_family_clock_modes (pairedClockRatios e)
    (fun s : Qubit × Qubit => sliceMode V a b (siteBSlice ctx.ω.matrix s.1 s.2))
    (fun n (s : Qubit × Qubit) => ctx.LB a ^ n * siteBSlice ctx.ω.matrix s.1 s.2 * (ctx.LB b ^ n)ᴴ)
    (fun n s => clock_matter_frame_formula ctx.LB a b (siteBSlice ctx.ω.matrix s.1 s.2) V hv e he hL n)

/-- One product seed with three nonzero paired-frame modes has rank exactly
three on the specified rectangle, including cross-order rectangles. -/
theorem matterClockSliceSubspace_product_finrank_three_of_frame (ctx : QuantumContext B)
    (σ τ : CMatrix Qubit Qubit) (hσ : σ ≠ 0) (hω : ctx.ω.matrix = σ ⊗ₖ τ)
    (a b : Qubit) (V : Qubit → CMatrix Qubit Qubit) (hv : ∀ c, (V c)ᴴ * V c = 1)
    (e : Qubit → ℂ) (he : ∀ i, e i * star (e i) = 1)
    (hL : ∀ c, ctx.LB c = V c * Matrix.diagonal e * (V c)ᴴ)
    (hRatios : Function.Injective (pairedClockRatios e))
    (hDiag : ∃ i, ((V a)ᴴ * τ * V b) i i ≠ 0)
    (h01 : ((V a)ᴴ * τ * V b) 0 1 ≠ 0) (h10 : ((V a)ᴴ * τ * V b) 1 0 ≠ 0) :
    Module.finrank ℂ (matterClockSliceSubspace ctx a b) = 3 := by
  rw [matterClockSliceSubspace_eq_productOrbit ctx σ τ hσ hω]
  exact clockSliceSubspace_finrank_three_of_frame ctx.LB a b τ V hv e he hL hRatios hDiag h01 h10

/-- With two nonzero off-diagonal seed entries, the product space in
paired frames consists of arbitrary off-diagonals and one diagonal line.
When the seed diagonal is nonzero this is a hyperplane of (M_2(mathbb C)). -/
theorem matterClockSliceSubspace_product_eq_framed_hyperplane (ctx : QuantumContext B)
    (σ τ : CMatrix Qubit Qubit) (hσ : σ ≠ 0) (hω : ctx.ω.matrix = σ ⊗ₖ τ)
    (a b : Qubit) (V : Qubit → CMatrix Qubit Qubit) (hv : ∀ c, (V c)ᴴ * V c = 1)
    (e : Qubit → ℂ) (he : ∀ i, e i * star (e i) = 1)
    (hL : ∀ c, ctx.LB c = V c * Matrix.diagonal e * (V c)ᴴ)
    (hRatios : Function.Injective (pairedClockRatios e))
    (hDiag : ∃ i, ((V a)ᴴ * τ * V b) i i ≠ 0)
    (h01 : ((V a)ᴴ * τ * V b) 0 1 ≠ 0) (h10 : ((V a)ᴴ * τ * V b) 1 0 ≠ 0) :
    Module.finrank ℂ (matterClockSliceSubspace ctx a b) = 3 ∧
    matterClockSliceSubspace ctx a b =
      Submodule.span ℂ (Set.range (fun k : Fin 3 =>
        V a * (![Matrix.diagonal (fun i => ((V a)ᴴ * τ * V b) i i),
          Matrix.single 0 1 1, Matrix.single 1 0 1] : Fin 3 → CMatrix Qubit Qubit) k * (V b)ᴴ)) := by
  refine ⟨matterClockSliceSubspace_product_finrank_three_of_frame ctx σ τ hσ hω
    a b V hv e he hL hRatios hDiag h01 h10, ?_⟩
  let Z := (V a)ᴴ * τ * V b
  let C (k : Fin 3) := V a * (![Matrix.diagonal (fun i => Z i i),
    Matrix.single 0 1 1, Matrix.single 1 0 1] : Fin 3 → CMatrix Qubit Qubit) k * (V b)ᴴ
  change matterClockSliceSubspace ctx a b = Submodule.span ℂ (Set.range C)
  rw [matterClockSliceSubspace_eq_productOrbit ctx σ τ hσ hω, clockSliceSubspace,
    span_of_distinct_frequency_modes (pairedClockRatios e) hRatios _ _
      (clock_matter_frame_formula ctx.LB a b τ V hv e he hL)]
  let D := sliceMode V a b τ
  change Submodule.span ℂ (Set.range D) = Submodule.span ℂ (Set.range C)
  have h0 : D 0 = C 0 := rfl
  have h1 : D 1 = Z 0 1 • C 1 := by
    change V a * (Z 0 1 • Matrix.single 0 1 (1 : ℂ)) * (V b)ᴴ = _
    rw [Matrix.mul_smul, Matrix.smul_mul]
    rfl
  have h2 : D 2 = Z 1 0 • C 2 := by
    change V a * (Z 1 0 • Matrix.single 1 0 (1 : ℂ)) * (V b)ᴴ = _
    rw [Matrix.mul_smul, Matrix.smul_mul]
    rfl
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨k,rfl⟩
    fin_cases k
    · change D 0 ∈ _
      rw [h0]
      exact Submodule.subset_span ⟨0,rfl⟩
    · change D 1 ∈ _
      rw [h1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1,rfl⟩)
    · change D 2 ∈ _
      rw [h2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2,rfl⟩)
  · rintro _ ⟨k,rfl⟩
    fin_cases k
    · change C 0 ∈ _
      rw [← h0]
      exact Submodule.subset_span ⟨0,rfl⟩
    · apply (Submodule.smul_mem_iff _ h01).mp
      change Z 0 1 • C 1 ∈ _
      rw [← h1]
      exact Submodule.subset_span ⟨1,rfl⟩
    · apply (Submodule.smul_mem_iff _ h10).mp
      change Z 1 0 • C 2 ∈ _
      rw [← h2]
      exact Submodule.subset_span ⟨2,rfl⟩

/-- When the one-site spectrum is nonresonant, the individual
off-diagonal modes of any slice are accessible. -/
theorem framed_offdiag_mem_matterClockSliceSubspace (ctx : QuantumContext B)
    (a b : Qubit) (V : Qubit → CMatrix Qubit Qubit) (hv : ∀ c, (V c)ᴴ * V c = 1)
    (e : Qubit → ℂ) (he : ∀ i, e i * star (e i) = 1)
    (hL : ∀ c, ctx.LB c = V c * Matrix.diagonal e * (V c)ᴴ)
    (hRatios : Function.Injective (pairedClockRatios e))
    (i j u v : Qubit) (huv : u ≠ v)
    (hEntry : ((V a)ᴴ * siteBSlice ctx.ω.matrix i j * V b) u v ≠ 0) :
    V a * Matrix.single u v (1 : ℂ) * (V b)ᴴ ∈ matterClockSliceSubspace ctx a b := by
  let S := siteBSlice ctx.ω.matrix i j
  have hOrbit : Submodule.span ℂ (Set.range fun n : ℕ =>
      ctx.LB a ^ n * S * (ctx.LB b ^ n)ᴴ) ≤ matterClockSliceSubspace ctx a b := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    exact Submodule.subset_span ⟨(n,i,j),rfl⟩
  rw [span_of_distinct_frequency_modes (pairedClockRatios e) hRatios _ _
    (clock_matter_frame_formula ctx.LB a b S V hv e he hL)] at hOrbit
  have hMode : ∀ k, sliceMode V a b S k ∈ matterClockSliceSubspace ctx a b :=
    fun k => hOrbit (Submodule.subset_span ⟨k,rfl⟩)
  apply (Submodule.smul_mem_iff _ hEntry).mp
  fin_cases u <;> fin_cases v
  · exact (huv rfl).elim
  · change ((V a)ᴴ * S * V b) 0 1 • (V a * Matrix.single 0 1 1 * (V b)ᴴ) ∈ _
    have hm := hMode 1
    change V a * ((((V a)ᴴ * S * V b) 0 1) • Matrix.single 0 1 1) * (V b)ᴴ ∈ _ at hm
    rwa [Matrix.mul_smul, Matrix.smul_mul] at hm
  · change ((V a)ᴴ * S * V b) 1 0 • (V a * Matrix.single 1 0 1 * (V b)ᴴ) ∈ _
    have hm := hMode 2
    change V a * ((((V a)ᴴ * S * V b) 1 0) • Matrix.single 1 0 1) * (V b)ᴴ ∈ _ at hm
    rwa [Matrix.mul_smul, Matrix.smul_mul] at hm
  · exact (huv rfl).elim


private theorem sum_swap_pairs {I J K L E : Type*}
    [Fintype I] [Fintype J] [Fintype K] [Fintype L] [AddCommMonoid E]
    (f : I → J → K → L → E) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  have he : (∑ p : I × J, ∑ q : K × L, f p.1 p.2 q.1 q.2) =
      ∑ q : K × L, ∑ p : I × J, f p.1 p.2 q.1 q.2 := Finset.sum_comm
  simpa only [Fintype.sum_prod_type] using he

def coupledMode (ctx : QuantumContext B)
    (U V : Qubit → CMatrix Qubit Qubit) (s : Qubit × Qubit) (k : Fin 3 × Fin 3)
    (p : Qubit × Qubit) : CMatrix Qubit Qubit :=
  ∑ x : Qubit, ∑ y : Qubit,
    sliceMode U p.1 p.2 (Matrix.single x y 1) k.1 s.1 s.2 •
      sliceMode V p.1 p.2 (siteBSlice ctx.ω.matrix x y) k.2

private theorem coupled_mode_expansion (ctx : QuantumContext B)
    (U V : Qubit → CMatrix Qubit Qubit)
    (hu : ∀ c, (U c)ᴴ * U c = 1) (hv : ∀ c, (V c)ᴴ * V c = 1)
    (d e : Qubit → ℂ) (hd : ∀ i, d i * star (d i) = 1) (he : ∀ i, e i * star (e i) = 1)
    (hA : ∀ c, ctx.LA c = U c * Matrix.diagonal d * (U c)ᴴ)
    (hB : ∀ c, ctx.LB c = V c * Matrix.diagonal e * (V c)ᴴ)
    (n : ℕ) (s p : Qubit × Qubit) :
    siteBSlice (clockedMatter ctx p.1 p.2 n) s.1 s.2 =
      ∑ k : Fin 3 × Fin 3, (pairedClockRatios d k.1 * pairedClockRatios e k.2) ^ n •
        coupledMode ctx U V s k p := by
  let a := p.1
  let b := p.2
  let i := s.1
  let j := s.2
  change siteBSlice (clockedMatter ctx a b n) i j = _
  rw [clockedMatter, two_qubit_kronecker_pow, two_qubit_kronecker_pow,
    Matrix.conjTranspose_kronecker, siteB_slice_temporal_action, siteBSlice_spectator]
  simp only [siteBSlice_active]
  have hCoeff (x y : Qubit) :
      (ctx.LA a ^ n) i x * (ctx.LA b ^ n)ᴴ y j =
        ∑ k : Fin 3, pairedClockRatios d k ^ n •
          sliceMode U a b (Matrix.single x y 1) k i j := by
    have hx : (ctx.LA a ^ n * Matrix.single x y (1 : ℂ) * (ctx.LA b ^ n)ᴴ) i j =
        (ctx.LA a ^ n) i x * (ctx.LA b ^ n)ᴴ y j := by
      fin_cases x <;> fin_cases y <;>
        simp [Matrix.mul_apply, Matrix.single_apply, -Matrix.conjTranspose_pow]
    rw [← hx, clock_matter_frame_formula ctx.LA a b _ U hu d hd hA n]
    simp only [Matrix.sum_apply, Matrix.smul_apply, sliceMode]
  simp_rw [hCoeff, clock_matter_frame_formula ctx.LB a b _ V hv e he hB n,
    Finset.sum_smul, Finset.smul_sum]
  simp only [Fintype.sum_prod_type, coupledMode, sliceMode, a, b, i, j]
  simp_rw [Finset.smul_sum]
  rw [sum_swap_pairs]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [smul_smul, smul_eq_mul, mul_pow]
  congr 1
  ring

/-- Exact simultaneous geometry, including collisions between the two
sites' frequencies. The order and spectator entry remain shared by
all four coordinate slices. -/
theorem coupledClockSliceSubspace_eq_grouped_modes (ctx : QuantumContext B)
    (U V : Qubit → CMatrix Qubit Qubit)
    (hu : ∀ c, (U c)ᴴ * U c = 1) (hv : ∀ c, (V c)ᴴ * V c = 1)
    (d e : Qubit → ℂ) (hd : ∀ i, d i * star (d i) = 1) (he : ∀ i, e i * star (e i) = 1)
    (hA : ∀ c, ctx.LA c = U c * Matrix.diagonal d * (U c)ᴴ)
    (hB : ∀ c, ctx.LB c = V c * Matrix.diagonal e * (V c)ᴴ) :
    let r (k : Fin 3 × Fin 3) := pairedClockRatios d k.1 * pairedClockRatios e k.2
    coupledClockSliceSubspace ctx =
      Submodule.span ℂ (Set.range fun t :
          ↥(Finset.univ.image r : Finset ℂ) × (Qubit × Qubit) =>
        groupedMode r (coupledMode ctx U V t.2) t.1) := by
  intro r
  exact span_family_clock_modes r (coupledMode ctx U V)
    (fun n (s : Qubit × Qubit) (p : Qubit × Qubit) =>
      siteBSlice (clockedMatter ctx p.1 p.2 n) s.1 s.2) (fun n s => by
    funext p
    simp only [Finset.sum_apply, Pi.smul_apply]
    exact coupled_mode_expansion ctx U V hu hv d e hd he hA hB n s p)

/-- All coupled ranks are determined by the first nine powers.
The same cutoff applies after projecting onto any subset of rectangles. -/
theorem coupledClockSliceSubspace_eq_span_first_nine (ctx : QuantumContext B) :
    coupledClockSliceSubspace ctx =
      Submodule.span ℂ (Set.range fun t : Fin 9 × (Qubit × Qubit) => fun p : Qubit × Qubit =>
        siteBSlice (clockedMatter ctx p.1 p.2 t.1.val) t.2.1 t.2.2) := by
  obtain ⟨U,d,hu,hA⟩ := paired_clock_eigenframe ctx.LA (ctx.hLA_unit 0).1 ctx.hLA_sim ctx.hTO_not_prop.1
  obtain ⟨V,e,hv,hB⟩ := paired_clock_eigenframe ctx.LB (ctx.hLB_unit 0).1 ctx.hLB_sim ctx.hTO_not_prop.2
  have hd := frame_eigenvalues_unit _ _ (hu 0) (ctx.hLA_unit 0).2 d (hA 0)
  have he := frame_eigenvalues_unit _ _ (hv 0) (ctx.hLB_unit 0).2 e (hB 0)
  let r (k : Fin 3 × Fin 3) := pairedClockRatios d k.1 * pairedClockRatios e k.2
  refine span_family_clock_first_powers r (coupledMode ctx U V)
    (fun n (s : Qubit × Qubit) (p : Qubit × Qubit) =>
      siteBSlice (clockedMatter ctx p.1 p.2 n) s.1 s.2) (fun n s => ?_) 9 (by decide)
  funext p
  simp only [Finset.sum_apply, Pi.smul_apply]
  exact coupled_mode_expansion ctx U V hu hv d e hd he hA hB n s p

/-- Nonzero trace supplies the diagonal mode for any Hermitian factor.
This extends the same-order rank-three check to a pure factor. -/
theorem clockSliceSubspace_finrank_three_of_hermitian_trace (ctx : QuantumContext B)
    (c : Qubit) (τ : CMatrix Qubit Qubit) (hτ : τ.IsHermitian) (hTrace : τ.trace ≠ 0)
    (hComm : ¬ Commute τ (ctx.LB c))
    (hSquare : ∀ z : ℂ, ctx.LB c ^ 2 ≠ z • (1 : CMatrix Qubit Qubit)) :
    Module.finrank ℂ (clockSliceSubspace ctx.LB c c τ) = 3 := by
  obtain ⟨V,e,hv,hL⟩ := paired_clock_eigenframe ctx.LB (ctx.hLB_unit 0).1 ctx.hLB_sim ctx.hTO_not_prop.2
  have he := frame_eigenvalues_unit _ _ (hv 0) (ctx.hLB_unit 0).2 e (hL 0)
  have hr (i : Qubit) := mul_eq_one_comm.mp (hv i)
  have hSq : e 0 ^ 2 ≠ e 1 ^ 2 := by
    intro heq
    apply hSquare (e 0 ^ 2)
    rw [frame_pow _ _ (hv c) e (hL c)]
    have hs : (fun i : Qubit => e i ^ 2) = fun _ => e 0 ^ 2 := by
      funext i
      fin_cases i
      · rfl
      · exact heq.symm
    rw [hs, show Matrix.diagonal (fun _ : Qubit => e 0 ^ 2) =
      e 0 ^ 2 • (1 : CMatrix Qubit Qubit) by rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul]; congr; ext; simp, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hr c]
  let Z := (V c)ᴴ * τ * V c
  have hZ : Z.IsHermitian := by
    unfold Matrix.IsHermitian
    simp only [Z,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hτ.eq,
      Matrix.mul_assoc]
  have hZTrace : Z.trace = τ.trace := by
    rw [show Z = ((V c)ᴴ * τ) * V c from rfl, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hr c,
      Matrix.one_mul]
  have hDiag : ∃ i, Z i i ≠ 0 := by
    by_contra! hz
    have hZero : Z.trace = 0 := Finset.sum_eq_zero fun i _ => hz i
    exact hTrace (hZTrace.symm.trans hZero)
  have hSymm (i j : Qubit) : star (Z j i) = Z i j := congrFun (congrFun hZ.eq i) j
  have hOff : Z 0 1 ≠ 0 := by
    intro hz
    have hz' : Z 1 0 = 0 := by simpa [hz] using (hSymm 1 0).symm
    have hD : Z = Matrix.diagonal (fun i => Z i i) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hz,hz']
    have hRecover : τ = V c * Z * (V c)ᴴ := by
      calc
        _ = (V c * (V c)ᴴ) * τ * (V c * (V c)ᴴ) := by rw [hr c, Matrix.one_mul, Matrix.mul_one]
        _ = _ := by simp only [Z, Matrix.mul_assoc]
    apply hComm
    show τ * ctx.LB c = ctx.LB c * τ
    rw [hL c]
    conv_lhs => arg 1; rw [hRecover, hD]
    conv_rhs => arg 2; rw [hRecover, hD]
    calc
      _ = V c * (Matrix.diagonal (fun i => Z i i) * ((V c)ᴴ * V c) * Matrix.diagonal e) *
          (V c)ᴴ := by simp only [Matrix.mul_assoc]
      _ = V c * (Matrix.diagonal e * ((V c)ᴴ * V c) * Matrix.diagonal (fun i => Z i i)) *
          (V c)ᴴ := by rw [hv c]; simp [Matrix.diagonal_mul_diagonal,mul_comm]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hOff' : Z 1 0 ≠ 0 := by
    intro hz
    exact hOff (by simpa [hz] using (hSymm 0 1).symm)
  exact clockSliceSubspace_finrank_three_of_frame ctx.LB c c τ V hv e he hL
    (clock_ratios_distinct e he hSq) hDiag hOff hOff'

/-- A same-order product slice is exactly rank three when its active
factor fails to commute with a clock of nonscalar square. -/
theorem ctx_product_same_clock_finrank_three (ctx : QuantumContext B)
    (σ τ : CMatrix Qubit Qubit) (hτ : τ.IsHermitian) (hω : ctx.ω.matrix = σ ⊗ₖ τ)
    (a : Qubit) (hComm : ¬ Commute τ (ctx.LB a))
    (hSquare : ∀ z : ℂ, ctx.LB a ^ 2 ≠ z • (1 : CMatrix Qubit Qubit)) :
    Module.finrank ℂ (matterClockSliceSubspace ctx a a) = 3 := by
  have htr : σ.trace * τ.trace = 1 := by
    simpa only [hω, Matrix.trace_kronecker] using ctx.ω.trace_one
  have hσ : σ ≠ 0 := by
    intro hs
    rw [hs, Matrix.trace_zero, zero_mul] at htr
    exact zero_ne_one htr
  have hτ' : τ.trace ≠ 0 := by
    intro ht
    rw [ht,mul_zero] at htr
    exact zero_ne_one htr
  rw [matterClockSliceSubspace_eq_productOrbit ctx σ τ hσ hω]
  exact clockSliceSubspace_finrank_three_of_hermitian_trace ctx a τ hτ hτ' hComm hSquare

/-- With a common projective square at each site, the joint clock
action on every rectangle has period two. -/
theorem coupledClockSliceSubspace_eq_span_first_two_of_scalar_squares (ctx : QuantumContext B)
    (zA zB : ℂ) (hzA : zA * star zA = 1) (hzB : zB * star zB = 1)
    (hA : ∀ a, ctx.LA a ^ 2 = zA • (1 : CMatrix Qubit Qubit))
    (hB : ∀ b, ctx.LB b ^ 2 = zB • (1 : CMatrix Qubit Qubit)) :
    coupledClockSliceSubspace ctx =
      Submodule.span ℂ (Set.range fun t : Fin 2 × (Qubit × Qubit) => fun p : Qubit × Qubit =>
        siteBSlice (clockedMatter ctx p.1 p.2 t.1.val) t.2.1 t.2.2) := by
  let D (a : Qubit) := ctx.LA a ⊗ₖ ctx.LB a
  let z := zA * zB
  have hz : z * star z = 1 := by
    change zA * zB * star (zA * zB) = 1
    rw [star_mul', mul_mul_mul_comm, hzA, hzB, mul_one]
  have hSq (a : Qubit) : D a ^ 2 = z • (1 : CMatrix Path Path) := by
    change (ctx.LA a ⊗ₖ ctx.LB a) ^ 2 = _
    rw [two_qubit_kronecker_pow, hA, hB, Matrix.smul_kronecker, Matrix.kronecker_smul,
      Matrix.one_kronecker_one,smul_smul]
  have hPeriod (a b : Qubit) (n : ℕ) : clockedMatter ctx a b (n + 2) = clockedMatter ctx a b n := by
    change D a ^ (n + 2) * ctx.ω.matrix * (D b ^ (n + 2))ᴴ =
      D a ^ n * ctx.ω.matrix * (D b ^ n)ᴴ
    rw [pow_add, pow_add, hSq a, hSq b, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.mul_one, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hz, one_smul]
  let f (n : ℕ) (s : Qubit × Qubit) (p : Qubit × Qubit) :=
    siteBSlice (clockedMatter ctx p.1 p.2 n) s.1 s.2
  let F := Submodule.span ℂ (Set.range fun t : Fin 2 × (Qubit × Qubit) => f t.1.val t.2)
  have hMem (s : Qubit × Qubit) (n : ℕ) : f n s ∈ F := by
    induction n using Nat.twoStepInduction with
    | zero => exact Submodule.subset_span ⟨(0,s),rfl⟩
    | one => exact Submodule.subset_span ⟨(1,s),rfl⟩
    | more n hn _ =>
      have h : f (n + 2) s = f n s := funext fun p => by simp only [f,hPeriod]
      simpa only [h] using hn
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨⟨n,s⟩,rfl⟩
    exact hMem s n
  · rintro _ ⟨⟨n,s⟩,rfl⟩
    exact Submodule.subset_span ⟨(n.val,s),rfl⟩

/-- Both sites using common-square projective involutions gives at
most eight simultaneous modes before any projection. -/
theorem coupledClockSliceSubspace_finrank_le_eight_of_scalar_squares (ctx : QuantumContext B)
    (zA zB : ℂ) (hzA : zA * star zA = 1) (hzB : zB * star zB = 1)
    (hA : ∀ a, ctx.LA a ^ 2 = zA • (1 : CMatrix Qubit Qubit))
    (hB : ∀ b, ctx.LB b ^ 2 = zB • (1 : CMatrix Qubit Qubit)) :
    Module.finrank ℂ (coupledClockSliceSubspace ctx) ≤ 8 := by
  rw [coupledClockSliceSubspace_eq_span_first_two_of_scalar_squares ctx zA zB hzA hzB hA hB]
  exact (finrank_range_le_card (R := ℂ) _).trans (by decide)

/-- Project the simultaneous clock observation onto a specified pair
of source rectangles. The same clock powers are used on both. -/
def clockRectanglePair (p q : Qubit × Qubit) :
    ((Qubit × Qubit) → CMatrix Qubit Qubit) →ₗ[ℂ]
      (CMatrix Qubit Qubit × CMatrix Qubit Qubit) :=
  (LinearMap.proj p).prod (LinearMap.proj q)

/-- A product preparation has coupled rank at most six on two
rectangles, in particular on the pair of cross-order rectangles. -/
theorem coupledClockSliceSubspace_product_pair_finrank_le_six (ctx : QuantumContext B)
    (σ τ : CMatrix Qubit Qubit) (hσ : σ ≠ 0) (hω : ctx.ω.matrix = σ ⊗ₖ τ)
    (p q : Qubit × Qubit) :
    Module.finrank ℂ ((coupledClockSliceSubspace ctx).map (clockRectanglePair p q)) ≤ 6 := by
  let P := (coupledClockSliceSubspace ctx).map (clockRectanglePair p q)
  let W₁ := matterClockSliceSubspace ctx p.1 p.2
  let W₂ := matterClockSliceSubspace ctx q.1 q.2
  have hSub : P ≤ W₁.prod W₂ := by
    rintro _ ⟨S,hS,rfl⟩
    exact ⟨coupledClockSlice_mem_matterClockSliceSubspace ctx S hS p.1 p.2,
      coupledClockSlice_mem_matterClockSliceSubspace ctx S hS q.1 q.2⟩
  let f : P →ₗ[ℂ] W₁ × W₂ :=
    { toFun := fun x => (⟨x.val.1,(hSub x.prop).1⟩,⟨x.val.2,(hSub x.prop).2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact Prod.ext (congrArg (fun z : W₁ × W₂ => z.1.val) h)
      (congrArg (fun z : W₁ × W₂ => z.2.val) h)
  have hDim := LinearMap.finrank_le_finrank_of_injective hf
  rw [Module.finrank_prod] at hDim
  have h₁ := matterClockSliceSubspace_product_finrank_le_three ctx σ τ hσ hω p.1 p.2
  have h₂ := matterClockSliceSubspace_product_finrank_le_three ctx σ τ hσ hω q.1 q.2
  change Module.finrank ℂ W₁ ≤ 3 at h₁
  change Module.finrank ℂ W₂ ≤ 3 at h₂
  change Module.finrank ℂ P ≤ 6
  omega

end ClockModes

section DiagonalityControl

private def signedSwapIndex (x : Qubit × (Qubit × Qubit)) : Qubit × (Qubit × Qubit) :=
  (x.2.2, x.2.1, x.1)

private def signedSwapSign (x : Qubit × (Qubit × Qubit)) : ℂ :=
  if x.1 = 1 ∧ x.2.2 = 1 then -1 else 1

private def signedSwap : CMatrix (Qubit × (Qubit × Qubit)) (Qubit × (Qubit × Qubit)) :=
  fun x y => if x = signedSwapIndex y then signedSwapSign y else 0

private theorem signedSwap_heisenberg (O : CMatrix Qubit Qubit) (u v : Qubit)
    (i j : Qubit × Qubit) :
    activeHeisenbergBlock signedSwap O u v i j =
      if i.1 = j.1 ∧ u = v then
        signedSwapSign (u,i) * O i.2 j.2 * signedSwapSign (v,j) else 0 := by
  simp only [activeHeisenbergBlock, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single (signedSwapIndex (v,j))]
  · rw [Finset.sum_eq_single (signedSwapIndex (u,i))]
    · have hs : star (signedSwapSign (u,i)) = signedSwapSign (u,i) := by
        unfold signedSwapSign
        split <;> simp
      simp only [signedSwap, signedSwapIndex, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Prod.mk.injEq]
      split <;> simp_all
    · intro x _ hx
      simp [signedSwap,hx]
    · simp
  · intro x _ hx
    simp [signedSwap,hx]
  · simp

/-- The three-slice unitary implication fails even on four physical
labels with all cross-order Heisenberg entries zero. The signed swap
preserves physical order and exchanges the active and bus qubits. -/
theorem exists_unitary_equal_diagonal_slice_counterexample :
    ∃ g : CMatrix (Qubit × (Qubit × Qubit)) (Qubit × (Qubit × Qubit)),
      (gᴴ * g = 1 ∧ g * gᴴ = 1) ∧
      (∀ (O : CMatrix Qubit Qubit) u v (i j : Qubit × Qubit), i.1 ≠ j.1 →
        activeHeisenbergBlock g O u v i j = 0) ∧
      (∀ (S O : CMatrix Qubit Qubit) (i j : Qubit × Qubit), i ≠ j → S 0 0 = S 1 1 →
        clockHeisenbergSlice g S O i j = 0) ∧
      activeHeisenbergBlock g (Matrix.single 0 1 1) 0 0 (0,0) (0,1) ≠ 0 := by
  have hUn : signedSwapᴴ * signedSwap = 1 := by
    ext ⟨u,i⟩ ⟨v,j⟩
    have hh := signedSwap_heisenberg (1 : CMatrix Qubit Qubit) u v i j
    rw [activeHeisenbergBlock, Matrix.one_kronecker_one, Matrix.mul_one] at hh
    rw [hh]
    by_cases e : i.1 = j.1 ∧ u = v
    · have hEq : ((u,i) = (v,j)) ↔ i.2 = j.2 := by
        constructor
        · exact fun h => congrArg (fun x : Qubit × (Qubit × Qubit) => x.2.2) h
        · exact fun h => Prod.ext e.2 (Prod.ext e.1 h)
      rw [if_pos e]
      by_cases h : i.2 = j.2
      · have hij : i = j := Prod.ext e.1 h
        subst j
        rw [e.2]
        simp only [Matrix.one_apply_eq, mul_one]
        unfold signedSwapSign
        split <;> simp
      · simp only [Matrix.one_apply_ne h, Matrix.one_apply_ne (fun q => h (hEq.mp q)),
          mul_zero, zero_mul]
    · have hne : (u,i) ≠ (v,j) := fun h =>
        e ⟨congrArg (fun x : Qubit × (Qubit × Qubit) => x.2.1) h, congrArg Prod.fst h⟩
      simp [e,hne]
  refine ⟨signedSwap,⟨hUn,mul_eq_one_comm.mp hUn⟩,?_,?_,?_⟩
  · intro O u v i j hne
    rw [signedSwap_heisenberg, if_neg (fun h => hne h.1)]
  · intro S O i j hij hS
    change ∑ u : Qubit, ∑ v : Qubit, S v u * activeHeisenbergBlock signedSwap O u v i j = 0
    simp_rw [signedSwap_heisenberg]
    rcases i with ⟨a,b⟩
    rcases j with ⟨c,d⟩
    by_cases e : a = c
    · subst c
      have hbd : b ≠ d := fun h => hij (congrArg (Prod.mk a) h)
      fin_cases b <;> fin_cases d
      · exact (hbd rfl).elim
      · simp [Fin.sum_univ_two,signedSwapSign,hS]
      · simp [Fin.sum_univ_two,signedSwapSign,hS]
      · exact (hbd rfl).elim
    · simp [e]
  · rw [signedSwap_heisenberg]
    norm_num [signedSwapSign, Matrix.single_apply]

end DiagonalityControl

/-- The active clock slices have scalar common commutant. -/
def ClockSlicesScalarCommutant (W : Submodule ℂ (CMatrix Qubit Qubit)) : Prop :=
  ∀ M : CMatrix Qubit Qubit, (∀ S ∈ W, Commute S M) →
    ∃ μ : ℂ, M = μ • (1 : CMatrix Qubit Qubit)

theorem clockSlicesScalarCommutant_of_finrank_ge_three
    (W : Submodule ℂ (CMatrix Qubit Qubit)) (hRank : 3 ≤ Module.finrank ℂ W) :
    ClockSlicesScalarCommutant W :=
  fun M h => qubit_scalar_of_trace_commutator_finrank_ge_three W hRank M
    (fun S hS => (trace_commutator_tests_iff_commute S M).mpr (h S hS))

theorem clockSlicesScalarCommutant_of_noncommuting
    (W : Submodule ℂ (CMatrix Qubit Qubit))
    (S T : CMatrix Qubit Qubit) (hS : S ∈ W) (hT : T ∈ W) (hST : ¬ Commute S T) :
    ClockSlicesScalarCommutant W :=
  fun M h => qubit_scalar_of_two_trace_commutator_tests S T M hST
    ((trace_commutator_tests_iff_commute S M).mpr (h S hS))
    ((trace_commutator_tests_iff_commute T M).mpr (h T hT))

section ProductCommutants

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private theorem product_relative_clock_not_commute (ctx : QuantumContext B)
    (σ τ : CMatrix Qubit Qubit) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hNS : ∀ z : ℂ, τ ≠ z • (1 : CMatrix Qubit Qubit))
    (hω : ctx.ω.matrix = σ ⊗ₖ τ) :
    ¬ Commute τ ((ctx.LB 1)ᴴ * ctx.LB 0) := by
  intro hComm
  let R := (ctx.LB 1)ᴴ * ctx.LB 0
  let V : CMatrix Qubit Qubit := hτ.isHermitian.eigenvectorUnitary
  let F := Unitary.conjStarAlgAut ℂ _ (star hτ.isHermitian.eigenvectorUnitary)
  let d (i : Qubit) := (hτ.isHermitian.eigenvalues i : ℂ)
  have hD : F τ = Matrix.diagonal d := hτ.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hV : V * Vᴴ = 1 := Unitary.coe_mul_star_self hτ.isHermitian.eigenvectorUnitary
  have hDistinct : d 0 ≠ d 1 := by
    intro h
    apply hNS (d 0)
    apply F.injective
    change F τ = F (d 0 • 1)
    rw [hD, map_smul, map_one, ← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    congr 1
    funext i
    fin_cases i
    · simp
    · simpa using h.symm
  have hDist (i j : Qubit) (hij : i ≠ j) : d i ≠ d j := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hDistinct
    · exact hDistinct.symm
    · exact (hij rfl).elim
  let μ (i : Qubit) := F R i i
  have hDiag : F R = Matrix.diagonal μ := by
    have hE : Matrix.diagonal d * F R = F R * Matrix.diagonal d := by
      calc
        _ = F τ * F R := congrArg (· * F R) hD.symm
        _ = F (τ * R) := (map_mul F τ R).symm
        _ = F (R * τ) := congrArg F hComm.eq
        _ = F R * F τ := map_mul F R τ
        _ = _ := congrArg (F R * ·) hD
    ext i j
    by_cases hij : i = j
    · subst j
      simp [μ]
    · rw [Matrix.diagonal_apply_ne _ hij]
      have he := congrFun (congrFun hE i) j
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at he
      exact (mul_eq_zero.mp
        (show (d i - d j) * F R i j = 0 by linear_combination he)).resolve_left
          (sub_ne_zero.mpr (hDist i j hij))
  let u (i : Qubit) : Qubit → ℂ := Matrix.col V i
  have hRV : R * V = V * Matrix.diagonal μ := by
    have h : Vᴴ * R * V = Matrix.diagonal μ := by
      simpa only [F, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] using hDiag
    rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  have hRay (i : Qubit) : R *ᵥ u i = μ i • u i := by
    funext k
    have he := congrFun (congrFun hRV k) i
    rw [Matrix.mul_diagonal] at he
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col, Matrix.transpose_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm, u] using he
  have hExpand : τ = ∑ i : Qubit, (hτ.isHermitian.eigenvalues i) •
      Matrix.vecMulVec (u i) (star (u i)) := by
    have hs : τ = V * Matrix.diagonal d * Vᴴ := by
      simpa only [V, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
        using hτ.isHermitian.spectral_theorem
    refine hs.trans ?_
    ext i j
    rw [Matrix.mul_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.mul_diagonal, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.col,
      Pi.star_apply, Complex.real_smul, Matrix.conjTranspose_apply, Matrix.transpose_apply, u, d]
    ring
  apply ctx.hTO_not_same_ray_B (fun i => (hτ.isHermitian.eigenvalues i) • σ) u
    (fun i => hσ.smul (hτ.eigenvalues_nonneg i))
  · refine hω.trans ((congrArg (fun D => σ ⊗ₖ D) hExpand).trans ?_)
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Matrix.kronecker_add,
      Matrix.kronecker_smul, Matrix.kronecker_smul, Matrix.smul_kronecker,
      Matrix.smul_kronecker]
  · intro i
    refine ⟨μ i, ?_⟩
    have he : ctx.LB 1 *ᵥ (R *ᵥ u i) = ctx.LB 1 *ᵥ (μ i • u i) :=
      congrArg (fun x => ctx.LB 1 *ᵥ x) (hRay i)
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec] at he
    simpa only [R, ← Matrix.mul_assoc, (ctx.hLB_unit 1).2, Matrix.one_mul] using he

private theorem qubit_sq_trace_identity (A : CMatrix Qubit Qubit) :
    A * A = A.trace • A + (A 0 1 * A 1 0 - A 0 0 * A 1 1) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two] <;> ring

private theorem relative_commutes_of_commuting_cross_slice
    (τ U V : CMatrix Qubit Qubit) (hτ : τ.IsHermitian) (ht : τ.trace ≠ 0)
    (hNS : ∀ z : ℂ, τ ≠ z • (1 : CMatrix Qubit Qubit))
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1)
    (hComm : Commute τ (U * τ * Vᴴ)) :
    Commute τ (Vᴴ * U) := by
  let T := U * τ * Vᴴ
  have hm := qubit_centralizer_le_span τ hNS T hComm.symm
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hm
  change ∑ i : Fin 2, c i • (![1, τ] : Fin 2 → CMatrix Qubit Qubit) i = T at hc
  have hRep : T = c 0 • 1 + c 1 • τ := by
    simpa [Fin.sum_univ_two] using hc.symm
  have hAdj : Tᴴ = star (c 0) • (1 : CMatrix Qubit Qubit) + star (c 1) • τ := by
    rw [hRep, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hτ.eq]
  have hNormal : T * Tᴴ = Tᴴ * T := by
    have hcT : Commute T τ := hComm.symm
    rw [hAdj]
    exact (((Commute.one_right T).smul_right (star (c 0))).add_right
      (hcT.smul_right (star (c 1)))).eq
  have hLeft : T * Tᴴ = U * (τ * τ) * Uᴴ := by
    simp only [T, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hτ.eq,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, hV.1, Matrix.one_mul]
  have hRight : Tᴴ * T = V * (τ * τ) * Vᴴ := by
    simp only [T, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hτ.eq,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU.1, Matrix.one_mul]
  have hEq : V * (τ * τ) * Vᴴ = U * (τ * τ) * Uᴴ :=
    hRight.symm.trans (hNormal.symm.trans hLeft)
  have hSq : (τ * τ) * (Vᴴ * U) = (Vᴴ * U) * (τ * τ) := by
    calc
      _ = Vᴴ * (V * (τ * τ) * Vᴴ) * U := by
        simp only [← Matrix.mul_assoc, hV.1, Matrix.one_mul]
      _ = Vᴴ * (U * (τ * τ) * Uᴴ) * U := by rw [hEq]
      _ = _ := by
        simp only [Matrix.mul_assoc]
        rw [hU.1, Matrix.mul_one]
  rw [qubit_sq_trace_identity τ, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one] at hSq
  show τ * (Vᴴ * U) = (Vᴴ * U) * τ
  exact (smul_right_injective _ ht) (add_right_cancel hSq)

/-- The native same-ray guard makes the first two cross-order product
slices noncommuting. This holds for pure and mixed nonscalar factors,
even for projective involutions and rank-two active clock spans. -/
theorem ctx_product_cross_clock_noncommuting (ctx : QuantumContext B)
    (σ τ : CMatrix Qubit Qubit) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hNS : ∀ z : ℂ, τ ≠ z • (1 : CMatrix Qubit Qubit))
    (hω : ctx.ω.matrix = σ ⊗ₖ τ) (a b : Qubit) (hab : a ≠ b) :
    ¬ Commute τ (ctx.LB a * τ * (ctx.LB b)ᴴ) := by
  have ht : τ.trace ≠ 0 := by
    intro h0
    have he := ctx.ω.trace_one
    rw [hω, Matrix.trace_kronecker, h0, mul_zero] at he
    exact zero_ne_one he
  have h01 : ¬ Commute τ (ctx.LB 0 * τ * (ctx.LB 1)ᴴ) := fun h =>
    product_relative_clock_not_commute ctx σ τ hσ hτ hNS hω
      (relative_commutes_of_commuting_cross_slice τ _ _ hτ.isHermitian ht hNS
        (ctx.hLB_unit 0) (ctx.hLB_unit 1) h)
  intro h
  fin_cases a <;> fin_cases b
  · exact hab rfl
  · exact h01 h
  · apply h01
    show τ * (ctx.LB 0 * τ * (ctx.LB 1)ᴴ) = (ctx.LB 0 * τ * (ctx.LB 1)ᴴ) * τ
    have he := congrArg Matrix.conjTranspose h.eq
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hτ.isHermitian.eq, Matrix.mul_assoc] using he.symm
  · exact hab rfl

/-- Any product rectangle whose first two slices fail to commute already
has enough clock probes for the mixed-word commutator argument. -/
theorem ctx_product_clock_scalarCommutant (ctx : QuantumContext B)
    (σ τ : CMatrix Qubit Qubit) (hσ : σ ≠ 0) (hω : ctx.ω.matrix = σ ⊗ₖ τ)
    (a b : Qubit) (hNC : ¬ Commute τ (ctx.LB a * τ * (ctx.LB b)ᴴ)) :
    ClockSlicesScalarCommutant (matterClockSliceSubspace ctx a b) := by
  rw [matterClockSliceSubspace_eq_productOrbit ctx σ τ hσ hω]
  apply clockSlicesScalarCommutant_of_noncommuting _ τ _ _ _ hNC
  · exact Submodule.subset_span ⟨0,by simp⟩
  · exact Submodule.subset_span ⟨1,by simp⟩

/-- The maximal common commutant on every cross-order product cut is
scalar under the native guard, including on the pure side of Type I. -/
theorem ctx_product_cross_clock_scalarCommutant (ctx : QuantumContext B)
    (σ τ : CMatrix Qubit Qubit) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hNS : ∀ z : ℂ, τ ≠ z • (1 : CMatrix Qubit Qubit))
    (hω : ctx.ω.matrix = σ ⊗ₖ τ) (a b : Qubit) (hab : a ≠ b) :
    ClockSlicesScalarCommutant (matterClockSliceSubspace ctx a b) := by
  have hσ' : σ ≠ 0 := by
    intro h
    have he := ctx.ω.trace_one
    rw [hω, h, Matrix.zero_kronecker, Matrix.trace_zero] at he
    exact zero_ne_one he
  exact ctx_product_clock_scalarCommutant ctx σ τ hσ' hω a b
    (ctx_product_cross_clock_noncommuting ctx σ τ hσ hτ hNS hω a b hab)

/-- Every nonscalar product factor has exactly two cross-order clock
modes when the two branches are projective involutions. -/
theorem ctx_product_involution_cross_clock_finrank_two (ctx : QuantumContext B)
    (σ τ : CMatrix Qubit Qubit) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hNS : ∀ z : ℂ, τ ≠ z • (1 : CMatrix Qubit Qubit))
    (hω : ctx.ω.matrix = σ ⊗ₖ τ) (a b : Qubit) (hab : a ≠ b)
    (z : ℂ) (hz : z * star z = 1)
    (ha : ctx.LB a ^ 2 = z • (1 : CMatrix Qubit Qubit))
    (hb : ctx.LB b ^ 2 = z • (1 : CMatrix Qubit Qubit)) :
    Module.finrank ℂ (matterClockSliceSubspace ctx a b) = 2 := by
  have hNC := ctx_product_cross_clock_noncommuting ctx σ τ hσ hτ hNS hω a b hab
  have hσ' : σ ≠ 0 := by
    intro h
    have he := ctx.ω.trace_one
    rw [hω, h, Matrix.zero_kronecker, Matrix.trace_zero] at he
    exact zero_ne_one he
  rw [matterClockSliceSubspace_eq_productOrbit ctx σ τ hσ' hω]
  apply le_antisymm (clockSliceSubspace_finrank_le_two_of_scalar_squares ctx.LB a b τ z hz ha hb)
  let T := ctx.LB a * τ * (ctx.LB b)ᴴ
  let f : Fin 2 → CMatrix Qubit Qubit := ![τ,T]
  have hf : LinearIndependent ℂ f := by
    apply linearIndependent_fin2.mpr
    constructor
    · intro h
      apply hNC
      change T = 0 at h
      change Commute τ T
      rw [h]
      exact Commute.zero_right τ
    intro c hc
    change c • T = τ at hc
    apply hNC
    change Commute τ T
    rw [← hc]
    exact (Commute.refl T).smul_left c
  have hSub : Submodule.span ℂ (Set.range f) ≤ clockSliceSubspace ctx.LB a b τ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact Submodule.subset_span ⟨0,by simp [f]⟩
    · exact Submodule.subset_span ⟨1,by simp [f,T]⟩
  simpa only [finrank_span_eq_card hf, Fintype.card_fin] using Submodule.finrank_mono hSub

end ProductCommutants

/-- Removing the invertible spectator factors preserves all trace tests
on the native independent rectangle. -/
theorem trace_mul_eq_zero_of_clockSlicePairing
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (a b : Qubit)
    (C : CMatrix Qubit Qubit) (hClock : ∀ n, clockSlicePairing (clockedMatter ctx a b n) C = 0)
    (S : CMatrix Qubit Qubit) (hS : S ∈ matterClockSliceSubspace ctx a b) :
    (S * C).trace = 0 := by
  let L : CMatrix Qubit Qubit →ₗ[ℂ] ℂ := (Matrix.traceLinearMap (n := Qubit) (R := ℂ) ℂ).comp
    (LinearMap.mulRight ℂ C)
  have hSpan : matterClockSliceSubspace ctx a b ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨n,i,j⟩,rfl⟩
    apply LinearMap.mem_ker.mpr
    change (ctx.LB a ^ n * siteBSlice ctx.ω.matrix i j * (ctx.LB b ^ n)ᴴ * C).trace = 0
    have h := hClock n
    rw [clockedMatter, two_qubit_kronecker_pow, two_qubit_kronecker_pow,
      Matrix.conjTranspose_kronecker, siteB_slice_temporal_action, clockSlicePairing_spectator] at h
    have hA := local_power_adjoint_mul _ (ctx.hLA_unit a).1 n
    have hB := local_power_adjoint_mul _ (ctx.hLA_unit b).1 n
    let Z := ((1 : CMatrix Qubit Qubit) ⊗ₖ (ctx.LB a ^ n)) * ctx.ω.matrix *
      ((1 : CMatrix Qubit Qubit) ⊗ₖ (ctx.LB b ^ n)ᴴ)
    have h0 : clockSlicePairing Z C = 0 := by
      calc clockSlicePairing Z C =
          (ctx.LA a ^ n)ᴴ * (ctx.LA a ^ n * clockSlicePairing Z C * (ctx.LA b ^ n)ᴴ) *
            ctx.LA b ^ n := by
            symm
            calc _ = ((ctx.LA a ^ n)ᴴ * ctx.LA a ^ n) * clockSlicePairing Z C *
                      ((ctx.LA b ^ n)ᴴ * ctx.LA b ^ n) := by simp only [Matrix.mul_assoc]
                 _ = _ := by rw [hA, Matrix.one_mul, hB, Matrix.mul_one]
        _ = 0 := by rw [show ctx.LA a ^ n * clockSlicePairing Z C * (ctx.LA b ^ n)ᴴ = 0
                            from h, Matrix.mul_zero, Matrix.zero_mul]
    have hz := siteBSlice_active (ctx.LB a ^ n) (ctx.LB b ^ n)ᴴ ctx.ω.matrix i j
    change siteBSlice Z i j = _ at hz
    have he := congrFun (congrFun h0 i) j
    simpa only [clockSlicePairing,hz,Matrix.zero_apply] using he
  exact LinearMap.mem_ker.mp (hSpan hS)

/-- Input-side clock insertion forces the relative gate to be scalar
as soon as the accessible slices have scalar common commutant. -/
theorem clockSlicePairing_commutator_scalar
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (a b : Qubit)
    (hComm : ClockSlicesScalarCommutant (matterClockSliceSubspace ctx a b))
    (M : CMatrix Qubit Qubit)
    (hClock : ∀ (O : CMatrix Qubit Qubit) n,
      clockSlicePairing (clockedMatter ctx a b n) (O * M - M * O) = 0) :
    ∃ μ : ℂ, M = μ • (1 : CMatrix Qubit Qubit) := by
  apply hComm M
  intro S hS
  exact (trace_commutator_tests_iff_commute S M).mp fun O =>
    trace_mul_eq_zero_of_clockSlicePairing ctx a b _ (hClock O) S hS


open private diagonal_orbit_factorization localLiftB_unitary_of_mem localLiftA_unitary_of_mem
  inQuantumShadowKernel_swap_iff swapWholeMatrix_localLiftA
  nonmonomial_Vg_forces_single_edge nonmonomial_preserves_unique_edge_A
  diagFactor_apply compressedEffect_diagFactor_adj localLiftA_entry matterBlock_adjoint matterBlock_single_conjugation
  nativeMatterReadout_single trace_smul_kron_sandwich trace_single_kron_eq_slice
  trace_kron_sandwich localCircuit_block_decoupled_of_letters
  isPSDProductSum_of_block_decoupled_circuit
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close
open private matterBlock matterBlock_mul
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents

/- The following circuit argument reuses the block-decomposition proof
of NativeR12Close, with its sole full-span use replaced at the relative
gate step by clockSlicePairing_commutator_scalar. -/

private lemma b_preserves_unique_edge_of_scalar_commutant {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (hSlices : ∀ a b, ClockSlicesScalarCommutant (matterClockSliceSubspace ctx a b))
    (H : CMatrix (Qubit × B) (Qubit × B))
    (hH_herm : H.IsHermitian) (hH_diag : ∀ i, H i i = 0) (hH_ne : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hDiagB : ∀ h, localLiftB h ∈ ctx.G → ∀ (O : CMatrix Qubit Qubit) (b1 b2 : Qubit)
      (i j : Qubit × B), i ≠ j →
      (hᴴ * (O ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * h) (b1, i) (b2, j) = 0)
    (u v : Qubit × B) (huv : u ≠ v)
    (hOnlyEdge : ∀ i j : Qubit × B, i ≠ j → (H i j ≠ 0 ↔ (i = u ∧ j = v) ∨ (i = v ∧ j = u)))
    (g1 : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg1_mem : localLiftA g1 ∈ ctx.G)
    (V1 : CMatrix (Qubit × B) (Qubit × B)) (A1 : CMatrix Qubit Qubit)
    (hV1_unit : V1ᴴ * V1 = 1 ∧ V1 * V1ᴴ = 1)
    (hA1_unit : A1ᴴ * A1 = 1 ∧ A1 * A1ᴴ = 1)
    (hV1_all4 : V1 u u ≠ 0 ∧ V1 u v ≠ 0 ∧ V1 v u ≠ 0 ∧ V1 v v ≠ 0)
    (hV1_pres : ∀ i j : Qubit × B, ((i = u ∨ i = v) ↔ ¬ (j = u ∨ j = v)) → V1 i j = 0)
    (hg1_column : ∀ (a1 a2 : Qubit) (i j : Qubit × B), (j = u ∨ j = v) →
      g1 (a1, i) (a2, j) = V1 i j * A1 a1 a2)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hh_mem : localLiftB h ∈ ctx.G) :
    ∃ (Vh : CMatrix (Qubit × B) (Qubit × B)) (Bh : (Qubit × B) → CMatrix Qubit Qubit),
      (Vhᴴ * Vh = 1 ∧ Vh * Vhᴴ = 1) ∧
      (∀ i, (Bh i)ᴴ * Bh i = 1 ∧ Bh i * (Bh i)ᴴ = 1) ∧
      h = ((1 : CMatrix Qubit Qubit) ⊗ₖ Vh) * diagControlledA Bh ∧
      (∀ i j : Qubit × B, ((i = u ∨ i = v) ↔ ¬ (j = u ∨ j = v)) → Vh i j = 0) ∧
      (∀ k : Qubit × B, k ≠ u → k ≠ v → ∃! r : Qubit × B, Vh r k ≠ 0) := by
  have hh_unit := localLiftB_unitary_of_mem ctx h hh_mem
  obtain ⟨Vh, Bh, ⟨hVhL, hVhR⟩, hBh, hh_eq⟩ :=
    diagonal_orbit_factorization h hh_unit (hDiagB h hh_mem)
  -- Symmetric column bound on site `B` via `ctx.swap`:
  have hKer' : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0 := fun X =>
    (inQuantumShadowKernel_swap_iff ctx X).trans (hKer X)
  have hColBoundB : ∀ h0, localLiftA h0 ∈ ctx.swap.G →
      ∀ (V0 : CMatrix (Qubit × B) (Qubit × B)) (B0 : (Qubit × B) → CMatrix Qubit Qubit),
      (∀ i, B0 i * (B0 i)ᴴ = 1) →
      h0 = ((1 : CMatrix Qubit Qubit) ⊗ₖ V0) * diagControlledA B0 →
      ∀ k i j : Qubit × B, i ≠ j → V0 i k ≠ 0 → V0 j k ≠ 0 →
        (i = u ∧ j = v) ∨ (i = v ∧ j = u) := by
    intro h0 hh0 V0 B0 hB0 hh0_eq k i j hij hVi hVj
    have hh0Adj : localLiftA h0ᴴ ∈ ctx.swap.G := by
      rw [← localLiftA_conjTranspose]; exact ctx.swap.hG_adj _ hh0
    obtain ⟨Dk, ck, hEq⟩ := compressedEffect_in_L_real ctx.swap H hH_herm hH_diag hH_ne hKer'
      (localLiftA h0ᴴ) hh0Adj k
    have hEntry : V0 i k * star (V0 j k) = (ck : ℂ) * H i j := by
      rw [← compressedEffect_diagFactor_adj ctx.swap h0 V0 B0 hB0 hh0_eq k i j, hEq]
      simp [hij]
    have hHne : H i j ≠ 0 := by
      have hprod : V0 i k * star (V0 j k) ≠ 0 := mul_ne_zero hVi (star_ne_zero.mpr hVj)
      rw [hEntry] at hprod; exact right_ne_zero_of_mul hprod
    exact (hOnlyEdge i j hij).mp hHne
  have hDiagA_swap : ∀ h0, localLiftA h0 ∈ ctx.swap.G → ∀ (O : CMatrix Qubit Qubit) (b1 b2 : Qubit)
      (i j : Qubit × B), i ≠ j →
      (h0ᴴ * (O ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * h0) (b1, i) (b2, j) = 0 := by
    intro h0 hh0; apply hDiagB h0
    change swapWholeMatrix (localLiftA h0) ∈ ctx.G at hh0
    rwa [swapWholeMatrix_localLiftA] at hh0
  by_cases hNM : ∃ k : Qubit × B, Vh u k ≠ 0 ∧ Vh v k ≠ 0
  · obtain ⟨k, huk, hvk⟩ := hNM
    have hh_swap : localLiftA h ∈ ctx.swap.G := by
      change swapWholeMatrix (localLiftA h) ∈ ctx.G
      rw [swapWholeMatrix_localLiftA]; exact hh_mem
    have hLock := nonmonomial_preserves_unique_edge_A ctx.swap hDiagA_swap u v huv hColBoundB
      h hh_swap Vh Bh ⟨hVhL, hVhR⟩ hBh hh_eq k huk hvk
    obtain ⟨Vh', Bh', hVh'_u, hBh', hh'_eq, hPres', _, hMono'⟩ := hLock.2 h hh_swap
    exact ⟨Vh', Bh', hVh'_u, hBh', hh'_eq, hPres', hMono'⟩
  · push_neg at hNM
    have hh_swap : localLiftA h ∈ ctx.swap.G := by
      change swapWholeMatrix (localLiftA h) ∈ ctx.G
      rw [swapWholeMatrix_localLiftA]; exact hh_mem
    have hMonoAll : ∀ k : Qubit × B, ∃! r : Qubit × B, Vh r k ≠ 0 := by
      intro k
      have hEx : ∃ r : Qubit × B, Vh r k ≠ 0 := by
        by_contra hAll; push_neg at hAll
        have h1 := congrFun (congrFun hVhL k) k
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
        have h0 : ∑ r : Qubit × B, star (Vh r k) * Vh r k = 0 :=
          Finset.sum_eq_zero fun r _ => by rw [hAll r]; simp
        rw [h0] at h1; exact zero_ne_one h1
      obtain ⟨r, hr⟩ := hEx
      refine ⟨r, hr, fun r' hr' => ?_⟩
      by_contra hne
      rcases hColBoundB h hh_swap Vh Bh (fun x => (hBh x).2) hh_eq k r r' (Ne.symm hne) hr hr' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hr' (hNM k hr)
      · exact hr (hNM k hr')
    choose π hπ_nz hπ_uniq using hMonoAll
    have hπ_inj : Function.Injective π := by
      intro k1 k2 hEq
      by_contra hne
      have h1 := congrFun (congrFun hVhL k1) k2
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, if_neg hne] at h1
      rw [Finset.sum_eq_single (π k1)] at h1
      · rw [hEq] at h1
        exact mul_ne_zero (star_ne_zero.mpr (hEq ▸ hπ_nz k1)) (hπ_nz k2) h1
      · intro r _ hr
        have h0 : Vh r k1 = 0 := by by_contra h0'; exact hr (hπ_uniq k1 r h0')
        rw [h0]; simp
      · intro h0; exact (h0 (Finset.mem_univ (π k1))).elim
    have hη_unit : ∀ k : Qubit × B, star (Vh (π k) k) * Vh (π k) k = 1 := by
      intro k
      have h1 := congrFun (congrFun hVhL k) k
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
      rw [Finset.sum_eq_single (π k)] at h1
      · exact h1
      · intro r _ hr
        have h0 : Vh r k = 0 := by by_contra h0'; exact hr (hπ_uniq k r h0')
        rw [h0]; simp
      · intro h0; exact (h0 (Finset.mem_univ (π k))).elim
    -- Prove `{π u, π v} = {u, v}` by contradiction using `W = h g1 hᴴ` and `g1 hᴴ`!
    have hπUV : (π u = u ∧ π v = v) ∨ (π u = v ∧ π v = u) := by
      by_contra hNotUV
      have hπuv_ne : π u ≠ π v := fun h0 => huv (hπ_inj h0)
      have hH_zero : H (π u) (π v) = 0 := by
        by_contra hne; exact hNotUV ((hOnlyEdge (π u) (π v) hπuv_ne).mp hne)
      -- `X := Matrix.single (π v) (π u) 1` lies in `InQuantumShadowKernel`!
      let X : CMatrix (Qubit × B) (Qubit × B) := Matrix.single (π v) (π u) (1 : ℂ)
      have hX_ker : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
        rw [hKer]
        refine ⟨fun i => ?_, ?_⟩
        · simp [X, Matrix.single_apply]
          intro h1 h2; exact hπuv_ne (h2.trans h1.symm)
        · simp only [X, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
          rw [Finset.sum_eq_single (π u)]
          · rw [Finset.sum_eq_single (π v)]
            · simp [hH_zero]
            · intro j _ hj; simp [Ne.symm hj]
            · intro h0; exact (h0 (Finset.mem_univ (π v))).elim
          · intro i _ hi
            refine Finset.sum_eq_zero fun j _ => ?_
            simp [Ne.symm hi]
          · intro h0; exact (h0 (Finset.mem_univ (π u))).elim
      let σ : Equiv.Perm (Qubit × B) :=
        Equiv.ofBijective π ⟨hπ_inj,Finite.surjective_of_injective hπ_inj⟩
      let η (x : Qubit × B) := Vh (π x) x
      let G := localLiftA g1
      let F := localLiftB h
      let W1 := G * Fᴴ
      let W := F * W1
      let V := V1
      have hη (x : Qubit × B) : η x * star (η x) = 1 := by
        rw [mul_comm]; exact hη_unit x
      have hF (k x : Qubit × B) :
          matterBlock F (π k) x =
            if k = x then η x • ((1 : CMatrix Qubit Qubit) ⊗ₖ Bh x) else 0 := by
        by_cases e : k = x
        · subst x
          rw [if_pos rfl]
          ext ⟨a,b⟩ ⟨c,d⟩
          simp only [matterBlock,Matrix.submatrix_apply,F,
            HeadlineShadowGQFTExclusion.localLiftB_apply,hh_eq,diagFactor_apply,
            Matrix.kroneckerMap_apply,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,η]
          ring
        · have hz : Vh (π k) x = 0 := by
            by_contra hn
            exact e (hπ_inj (hπ_uniq x (π k) hn))
          rw [if_neg e]
          ext ⟨a,b⟩ ⟨c,d⟩
          simp only [matterBlock,Matrix.submatrix_apply,F,
            HeadlineShadowGQFTExclusion.localLiftB_apply,hh_eq,diagFactor_apply,
            hz,zero_mul,mul_zero,Matrix.zero_apply]
      have hG (k x : Qubit × B) (hx : x = u ∨ x = v) :
          matterBlock G k x = V k x • (A1 ⊗ₖ (1 : CMatrix Qubit Qubit)) := by
        ext ⟨a,b⟩ ⟨c,d⟩
        simp only [matterBlock,Matrix.submatrix_apply,G,localLiftA_entry,hg1_column a c k x hx,
          Matrix.smul_apply,smul_eq_mul,Matrix.kroneckerMap_apply,Matrix.one_apply,V]
        split <;> simp
      have hW1 (k x : Qubit × B) (hx : x = u ∨ x = v) :
          matterBlock W1 k (π x) = (V k x * star (η x)) • (A1 ⊗ₖ (Bh x)ᴴ) := by
        rw [matterBlock_mul,Finset.sum_eq_single x]
        · rw [matterBlock_adjoint,hF,if_pos rfl,hG k x hx,Matrix.conjTranspose_smul,
            Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,Matrix.smul_mul,Matrix.mul_smul,
            smul_smul,← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
        · intro r _ hr
          rw [matterBlock_adjoint,hF,if_neg hr.symm,Matrix.conjTranspose_zero,Matrix.mul_zero]
        · simp
      have hW (k x : Qubit × B) (hx : x = u ∨ x = v) :
          matterBlock W (π k) (π x) =
            (η k * (V k x * star (η x))) • (A1 ⊗ₖ (Bh k * (Bh x)ᴴ)) := by
        rw [matterBlock_mul,Finset.sum_eq_single k]
        · rw [hF,if_pos rfl,hW1 k x hx,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
            ← Matrix.mul_kronecker_mul,Matrix.one_mul]
        · intro r _ hr; rw [hF,if_neg hr.symm,Matrix.zero_mul]
        · simp
      have hW1_mem : W1 ∈ ctx.G := ctx.hG_mul _ hg1_mem _ (ctx.hG_adj _ hh_mem)
      have hW_mem : W ∈ ctx.G := ctx.hG_mul _ hh_mem _ hW1_mem
      have hOnlyCut : ∀ i j, X i j ≠ 0 → i.1 = (π v).1 ∧ j.1 = (π u).1 := by
        intro i j hne
        by_cases e : π v = i ∧ π u = j
        · exact ⟨congrArg Prod.fst e.1.symm,congrArg Prod.fst e.2.symm⟩
        · exact (hne (Matrix.single_apply_of_ne (π v) (π u) 1 i j e)).elim
      have hTwo (ω : CMatrix Path Path) :
          nativeMatterReadout W ω X =
            matterBlock W (π u) (π v) * ω * (matterBlock W (π u) (π u))ᴴ +
            matterBlock W (π v) (π v) * ω * (matterBlock W (π v) (π u))ᴴ := by
        rw [show X = Matrix.single (π v) (π u) 1 from rfl,nativeMatterReadout_single,
          ← Equiv.sum_comp σ]
        change (∑ k, matterBlock W (π k) (π v) * ω * (matterBlock W (π k) (π u))ᴴ) = _
        rw [← Finset.sum_subset (Finset.subset_univ ({u,v} : Finset (Qubit × B)))]
        · rw [Finset.sum_pair huv]
        · intro k _ hk
          have hk' : ¬ (k = u ∨ k = v) := by simpa using hk
          have hz : V k v = 0 := hV1_pres k v (by simp [hk'])
          rw [hW k v (Or.inr rfl),hz,zero_mul,mul_zero,zero_smul,Matrix.zero_mul,Matrix.zero_mul]
      have hOrth : V v v * star (V v u) = -(V u v * star (V u u)) := by
        have he := congrFun (congrFun hV1_unit.1 u) v
        simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,if_neg huv] at he
        rw [← Finset.sum_subset (Finset.subset_univ ({u,v} : Finset (Qubit × B)))] at he
        · rw [Finset.sum_pair huv] at he; linear_combination he
        · intro k _ hk
          have hk' : ¬ (k = u ∨ k = v) := by simpa using hk
          rw [hV1_pres k u (by simp [hk']),star_zero,zero_mul]
      let z := V u v * star (V u u) * η u * star (η v)
      have hz : z ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hV1_all4.2.1 (star_ne_zero.mpr hV1_all4.1))
          (hπ_nz u)) (star_ne_zero.mpr (hπ_nz v))
      have hScal (k : Qubit × B) :
          star (η k * (V k u * star (η u))) * (η k * (V k v * star (η v))) =
            V k v * star (V k u) * η u * star (η v) := by
        simp only [star_mul',star_star]
        calc _ = (V k v * star (V k u) * η u * star (η v)) * (η k * star (η k)) := by ring
             _ = _ := by rw [hη,mul_one]
      have hTrace (ω : CMatrix Path Path) (OA OB : CMatrix Qubit Qubit) :
          ((OA ⊗ₖ OB) * nativeMatterReadout W ω X).trace =
            z * (ω * ((A1ᴴ * OA * A1) ⊗ₖ (OB * (Bh u * (Bh v)ᴴ) -
              (Bh u * (Bh v)ᴴ) * OB))).trace := by
        rw [hTwo,Matrix.mul_add,Matrix.trace_add,hW u v (Or.inr rfl), hW u u (Or.inl rfl),
          hW v v (Or.inr rfl),hW v u (Or.inl rfl)]
        rw [trace_smul_kron_sandwich,trace_smul_kron_sandwich,hScal u,hScal v,hOrth]
        let K := A1ᴴ * OA * A1
        let R := Bh u * (Bh v)ᴴ
        have hsplit : K ⊗ₖ (OB * R - R * OB) = (K ⊗ₖ (OB * R)) - (K ⊗ₖ (R * OB)) := by
          ext ⟨a,b⟩ ⟨c,d⟩
          simp only [Matrix.kroneckerMap_apply,Matrix.sub_apply,mul_sub]
        change _ = z * (ω * (K ⊗ₖ (OB * R - R * OB))).trace
        rw [hsplit,Matrix.mul_sub,Matrix.trace_sub]
        simp only [(hBh u).2,(hBh v).2,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one,
          Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,z,K,R]
        ring
      let M := Bh u * (Bh v)ᴴ
      obtain ⟨μ, hBuv_eq⟩ := clockSlicePairing_commutator_scalar ctx
        (π v).1 (π u).1 (hSlices _ _) M (by
        intro OB n
        let ω := clockedMatter ctx (π v).1 (π u).1 n
        have hAnn : nativeMatterReadout W ω X = 0 :=
          ctx_clock_right_supported_annihilation ctx W hW_mem X hX_ker _ _ hOnlyCut n
        ext a b
        let E := Matrix.single b a (1 : ℂ)
        let OA := A1 * E * A1ᴴ
        have hOA : A1ᴴ * OA * A1 = E := by
          calc _ = (A1ᴴ * A1) * E * (A1ᴴ * A1) := by simp only [OA,Matrix.mul_assoc]
               _ = _ := by rw [hA1_unit.1,Matrix.one_mul,Matrix.mul_one]
        have he := hTrace ω OA OB
        rw [hAnn,Matrix.mul_zero,Matrix.trace_zero,hOA,trace_single_kron_eq_slice] at he
        exact (mul_eq_zero.mp he.symm).resolve_left hz)
      have hμ_ne : μ ≠ 0 := by
        have hM_unit : Mᴴ * M = 1 := by
          calc Mᴴ * M = Bh v * ((Bh u)ᴴ * Bh u) * (Bh v)ᴴ := by
                  simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
            _ = 1 := by rw [(hBh u).1, Matrix.mul_one, (hBh v).2]
        intro h0
        rw [h0, zero_smul] at hBuv_eq
        rw [hBuv_eq, Matrix.mul_zero] at hM_unit
        exact zero_ne_one (congrFun (congrFun hM_unit 0) 0)
      -- Contradiction from `compressedEffect ctx.ω.matrix W1 u (π u) (π v) ≠ 0` vs `H (π u) (π v) = 0`!
      have hPop0 := (ctx.hAnn W1 hW1_mem X hX_ker).2 u
      rw [compressedEffect_trace_eq_diag_sum] at hPop0
      change (matterBlock (W1 * (ctx.ω.matrix ⊗ₖ X) * W1ᴴ) u u).trace = 0 at hPop0
      rw [show X = Matrix.single (π v) (π u) 1 from rfl,matterBlock_single_conjugation,
        hW1 u v (Or.inr rfl),hW1 u u (Or.inl rfl)] at hPop0
      have hTr : (((A1 ⊗ₖ (Bh v)ᴴ) * ctx.ω.matrix * (A1 ⊗ₖ (Bh u)ᴴ)ᴴ)).trace = μ := by
        have he := trace_kron_sandwich ctx.ω.matrix A1 (Bh v)ᴴ (Bh u)ᴴ 1 1
        change Bh u * (Bh v)ᴴ = μ • (1 : CMatrix Qubit Qubit) at hBuv_eq
        rw [Matrix.one_kronecker_one,Matrix.one_mul,Matrix.mul_one,Matrix.mul_one,
          hA1_unit.1,Matrix.conjTranspose_conjTranspose,hBuv_eq,Matrix.kronecker_smul,
          Matrix.one_kronecker_one,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_smul,
          ctx.ω.trace_one,smul_eq_mul,mul_one] at he
        exact he
      simp only [Matrix.conjTranspose_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,
        smul_eq_mul,hTr] at hPop0
      exact mul_ne_zero
        (star_ne_zero.mpr (mul_ne_zero hV1_all4.1 (star_ne_zero.mpr (hπ_nz u))))
        (mul_ne_zero (mul_ne_zero hV1_all4.2.1 (star_ne_zero.mpr (hπ_nz v))) hμ_ne) hPop0
    refine ⟨Vh, Bh, ⟨hVhL, hVhR⟩, hBh, hh_eq, ?_, fun k _ _ => ⟨π k, hπ_nz k, hπ_uniq k⟩⟩
    intro i j hCross
    by_contra hne
    have hir : i = π j := hπ_uniq j i hne
    subst hir
    by_cases hj : j = u ∨ j = v
    · have hi : ¬ (π j = u ∨ π j = v) := fun h0 => hCross.mp h0 hj
      rcases hj with rfl | rfl <;> rcases hπUV with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2] at hi
    · have hi : π j = u ∨ π j = v := hCross.mpr hj
      rcases hi with h0 | h0 <;> rcases hπUV with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hj (Or.inl (hπ_inj (h0.trans h1.symm)))
      · exact hj (Or.inr (hπ_inj (h0.trans h2.symm)))
      · exact hj (Or.inr (hπ_inj (h0.trans h2.symm)))
      · exact hj (Or.inl (hπ_inj (h0.trans h1.symm)))

/-- Helper: complete `IsPSDProductSum` for the diagonal one-site branch when NO `B`-only
non-monomial symmetry swap is needed (either all `g ∈ G_A, h ∈ G_B` are monomial, OR some
`g1 ∈ G_A` is non-monomial on the unique edge `{u, v}` of `H`). -/
private lemma diagonal_onesite_sep_one_sided_of_scalar_commutant {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (hSlices : ∀ a b, ClockSlicesScalarCommutant (matterClockSliceSubspace ctx a b))
    (H : CMatrix (Qubit × B) (Qubit × B))
    (hH_herm : H.IsHermitian) (hH_diag : ∀ i, H i i = 0) (hH_ne : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hDiagA : ∀ g, localLiftA g ∈ ctx.G → ∀ (O : CMatrix Qubit Qubit) (a1 a2 : Qubit)
      (i j : Qubit × B), i ≠ j →
      (gᴴ * (O ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * g) (a1, i) (a2, j) = 0)
    (hDiagB : ∀ h, localLiftB h ∈ ctx.G → ∀ (O : CMatrix Qubit Qubit) (b1 b2 : Qubit)
      (i j : Qubit × B), i ≠ j →
      (hᴴ * (O ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * h) (b1, i) (b2, j) = 0)
    (word : List (LocalLetter B))
    (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : Density (Qubit × B))
    (hCase : (∃ (g1 : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
        (V1 : CMatrix (Qubit × B) (Qubit × B)) (A1 : (Qubit × B) → CMatrix Qubit Qubit)
        (k1 u v : Qubit × B),
        localLiftA g1 ∈ ctx.G ∧ (V1ᴴ * V1 = 1 ∧ V1 * V1ᴴ = 1) ∧
        (∀ i, (A1 i)ᴴ * A1 i = 1 ∧ A1 i * (A1 i)ᴴ = 1) ∧
        g1 = ((1 : CMatrix Qubit Qubit) ⊗ₖ V1) * diagControlledA A1 ∧
        u ≠ v ∧ V1 u k1 ≠ 0 ∧ V1 v k1 ≠ 0) ∨
      (∀ l ∈ word, match l with
        | .siteA g => ∃ (Vg : CMatrix (Qubit × B) (Qubit × B)) (Ag : (Qubit × B) → CMatrix Qubit Qubit),
            (Vgᴴ * Vg = 1 ∧ Vg * Vgᴴ = 1) ∧ g = ((1 : CMatrix Qubit Qubit) ⊗ₖ Vg) * diagControlledA Ag ∧
            ∀ k, ∃! r, Vg r k ≠ 0
        | .siteB h => ∃ (Vh : CMatrix (Qubit × B) (Qubit × B)) (Bh : (Qubit × B) → CMatrix Qubit Qubit),
            (Vhᴴ * Vh = 1 ∧ Vh * Vhᴴ = 1) ∧ h = ((1 : CMatrix Qubit Qubit) ⊗ₖ Vh) * diagControlledA Bh ∧
            ∀ k, ∃! r, Vh r k ≠ 0)) :
    IsPSDProductSum (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ)) := by
  rcases hCase with ⟨g1, V1, A1, k1, u, v, hg1_mem, hV1_u, hA1_u, hg1_eq, huv, hu1, hv1⟩ | hAllMono
  · -- Non-monomial `g1 ∈ G_A` on unique edge `S = {u, v}`!
    obtain ⟨hOnlyEdge, hColBound⟩ :=
      nonmonomial_Vg_forces_single_edge ctx H hH_herm hH_diag hH_ne hKer
        g1 hg1_mem V1 A1 hV1_u.2 (fun i => (hA1_u i).2) hg1_eq k1 u v huv hu1 hv1
    obtain ⟨hG1, hAllA⟩ :=
      nonmonomial_preserves_unique_edge_A ctx hDiagA u v huv hColBound
        g1 hg1_mem V1 A1 hV1_u hA1_u hg1_eq k1 hu1 hv1
    obtain ⟨μ1, hμ1_unit, hA1v⟩ := hG1.2.2.2.2.2
    -- Absorb `μ1` into column `v` of `V1` so `g1` acts literally as `V1' i j * A1 u a1 a2` on `{u, v}`!
    let d1 : (Qubit × B) → ℂ := fun j => if j = v then μ1 else 1
    let V1' : CMatrix (Qubit × B) (Qubit × B) := V1 * Matrix.diagonal d1
    have hd1_unit : ∀ j, star (d1 j) * d1 j = 1 ∧ d1 j ≠ 0 := by
      intro j
      by_cases hj : j = v
      · subst hj; refine ⟨by simpa [d1] using hμ1_unit, ?_⟩
        intro h0; simp only [d1, if_pos rfl] at h0; rw [h0, mul_zero] at hμ1_unit; exact zero_ne_one hμ1_unit
      · simp [d1, hj]
    have hV1'_unit : V1'ᴴ * V1' = 1 ∧ V1' * V1'ᴴ = 1 := by
      have hD : (Matrix.diagonal d1)ᴴ * Matrix.diagonal d1 = 1 := by
        ext i j; simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
        by_cases hij : i = j
        · subst hij; simpa using (hd1_unit i).1
        · simp [hij]
      have hL : V1'ᴴ * V1' = 1 := by
        calc V1'ᴴ * V1' = (Matrix.diagonal d1)ᴴ * (V1ᴴ * V1) * Matrix.diagonal d1 := by
                simp only [V1', Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = 1 := by rw [hV1_u.1, Matrix.mul_one, hD]
      exact ⟨hL, mul_eq_one_comm.mp hL⟩
    have hV1'_all4 : V1' u u ≠ 0 ∧ V1' u v ≠ 0 ∧ V1' v u ≠ 0 ∧ V1' v v ≠ 0 := by
      simp only [V1', Matrix.mul_diagonal, d1, if_neg huv, mul_one]
      exact ⟨hG1.1, mul_ne_zero hG1.2.1 (by simpa [d1] using (hd1_unit v).2),
        hG1.2.2.1, mul_ne_zero hG1.2.2.2.1 (by simpa [d1] using (hd1_unit v).2)⟩
    have hV1'_pres : ∀ i j : Qubit × B, ((i = u ∨ i = v) ↔ ¬ (j = u ∨ j = v)) → V1' i j = 0 := by
      intro i j hC; simp only [V1', Matrix.mul_diagonal, hG1.2.2.2.2.1 i j hC, zero_mul]
    have hg1_on_J : ∀ (a1 a2 : Qubit) (i j : Qubit × B), (j = u ∨ j = v) →
        g1 (a1, i) (a2, j) = V1' i j * A1 u a1 a2 := by
      intro a1 a2 i j hj
      rw [hg1_eq, diagFactor_apply]
      rcases hj with rfl | rfl
      · simp [V1', Matrix.mul_diagonal, d1, huv]
      · simp [V1', Matrix.mul_diagonal, d1, hA1v]; ring
    let S : Finset (Qubit × B) := {u, v}
    have hS_iff : ∀ i : Qubit × B, i ∈ S ↔ i = u ∨ i = v := fun i => by simp [S]
    -- Verify EVERY letter in `word` satisfies the block-decoupled + monomial contract on `S`!
    obtain ⟨UA_S, UBM_S, π, UA_out, UB_out, hPres, hOnS, hπ_inj, hπ_out, hOnOut⟩ :=
      localCircuit_block_decoupled_of_letters S word (by
        intro l hl
        have hl_mem := hWord l hl
        cases l with
        | siteA g =>
          obtain ⟨Vg, Ag, hVg_u, hAg_u, hg_eq, hPresg, ⟨μg, hμg_u, hAgv⟩, hMonoOut⟩ := hAllA g hl_mem
          let dg : (Qubit × B) → ℂ := fun j => if j = v then μg else 1
          let Vg' : CMatrix (Qubit × B) (Qubit × B) := Vg * Matrix.diagonal dg
          let Ag' : (Qubit × B) → CMatrix Qubit Qubit := fun j => if j = v then Ag u else Ag j
          have hdg_nz : ∀ j, dg j ≠ 0 := fun j => by
            by_cases hj : j = v
            · subst hj; simp only [dg, if_pos rfl]
              intro h0; rw [h0, mul_zero] at hμg_u; exact zero_ne_one hμg_u
            · simp [dg, hj]
          have hg_eq' : g = ((1 : CMatrix Qubit Qubit) ⊗ₖ Vg') * diagControlledA Ag' := by
            ext ⟨a1, i⟩ ⟨a2, j⟩
            rw [hg_eq, diagFactor_apply, diagFactor_apply]
            by_cases hj : j = v
            · subst hj; simp [Vg', Ag', dg, Matrix.mul_diagonal, hAgv]; ring
            · simp [Vg', Ag', dg, Matrix.mul_diagonal, hj]
          have hVg'_pres : ∀ i j, (i ∈ S ↔ j ∉ S) → Vg' i j = 0 := by
            intro i j hC
            simp only [Vg', Matrix.mul_diagonal, hPresg i j (by simpa [hS_iff] using hC), zero_mul]
          let πg : (Qubit × B) → (Qubit × B) := fun k =>
            if hk : k ≠ u ∧ k ≠ v then (hMonoOut k hk.1 hk.2).choose else k
          have hπg_nz : ∀ k, k ∉ S → Vg (πg k) k ≠ 0 := by
            intro k hk
            have hk' : k ≠ u ∧ k ≠ v := not_or.mp (by simpa [hS_iff] using hk)
            simpa [πg, hk'] using (hMonoOut k hk'.1 hk'.2).choose_spec.1
          have hπg_uniq : ∀ k r, k ∉ S → Vg r k ≠ 0 → r = πg k := by
            intro k r hk hr
            have hk' : k ≠ u ∧ k ≠ v := not_or.mp (by simpa [hS_iff] using hk)
            simpa [πg, hk'] using (hMonoOut k hk'.1 hk'.2).choose_spec.2 r hr
          refine ⟨Vg', Ag', Ag u, πg, hg_eq', hVg'_pres, ?_, ?_, ?_, ?_⟩
          · intro a1 a2 i j _ hj
            rw [hg_eq', diagFactor_apply]
            rcases (hS_iff j).mp hj with rfl | rfl
            · simp [Ag']; ring
            · simp [Ag']; ring
          · intro i j hi hj hEq
            by_contra hne
            have h1 := congrFun (congrFun hVg_u.1 i) j
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, if_neg hne] at h1
            rw [Finset.sum_eq_single (πg i)] at h1
            · rw [hEq] at h1
              exact mul_ne_zero (star_ne_zero.mpr (hEq ▸ hπg_nz i hi)) (hπg_nz j hj) h1
            · intro r _ hr
              have h0 : Vg r i = 0 := by by_contra h0'; exact hr (hπg_uniq i r hi h0')
              rw [h0]; simp
            · intro h0; exact (h0 (Finset.mem_univ (πg i))).elim
          · intro i hi hInS
            exact hπg_nz i hi (hPresg (πg i) i (by simpa [hS_iff] using Iff.intro (fun _ => hi) (fun _ => hInS)))
          · intro a1 a2 i j hi hj
            rw [hg_eq', diagFactor_apply]
            by_cases hEq : i = πg j
            · subst hEq; simp
            · have h0 : Vg i j = 0 := by by_contra h0'; exact hEq (hπg_uniq j i hj h0')
              simp [hEq, Vg', Matrix.mul_diagonal, h0]
        | siteB h =>
          obtain ⟨Vh, Bh, hVh_u, _hBh_u, hh_eq, hPresh, hMonoOut⟩ :=
            b_preserves_unique_edge_of_scalar_commutant ctx hSlices H hH_herm hH_diag hH_ne hKer hDiagB u v huv
              hOnlyEdge g1 hg1_mem V1' (A1 u) hV1'_unit (hA1_u u) hV1'_all4 hV1'_pres hg1_on_J h hl_mem
          let πh : (Qubit × B) → (Qubit × B) := fun k =>
            if hk : k ≠ u ∧ k ≠ v then (hMonoOut k hk.1 hk.2).choose else k
          have hπh_nz : ∀ k, k ∉ S → Vh (πh k) k ≠ 0 := by
            intro k hk
            have hk' : k ≠ u ∧ k ≠ v := not_or.mp (by simpa [hS_iff] using hk)
            simpa [πh, hk'] using (hMonoOut k hk'.1 hk'.2).choose_spec.1
          have hπh_uniq : ∀ k r, k ∉ S → Vh r k ≠ 0 → r = πh k := by
            intro k r hk hr
            have hk' : k ≠ u ∧ k ≠ v := not_or.mp (by simpa [hS_iff] using hk)
            simpa [πh, hk'] using (hMonoOut k hk'.1 hk'.2).choose_spec.2 r hr
          refine ⟨Vh, Bh, πh, hh_eq, fun i j hC => hPresh i j (by simpa [hS_iff] using hC), ?_, ?_, ?_⟩
          · intro i j hi hj hEq
            by_contra hne
            have h1 := congrFun (congrFun hVh_u.1 i) j
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, if_neg hne] at h1
            rw [Finset.sum_eq_single (πh i)] at h1
            · rw [hEq] at h1
              exact mul_ne_zero (star_ne_zero.mpr (hEq ▸ hπh_nz i hi)) (hπh_nz j hj) h1
            · intro r _ hr
              have h0 : Vh r i = 0 := by by_contra h0'; exact hr (hπh_uniq i r hi h0')
              rw [h0]; simp
            · intro h0; exact (h0 (Finset.mem_univ (πh i))).elim
          · intro i hi hInS
            exact hπh_nz i hi (hPresh (πh i) i (by simpa [hS_iff] using Iff.intro (fun _ => hi) (fun _ => hInS)))
          · intro b1 b2 i j hi hj
            rw [hh_eq, diagFactor_apply]
            by_cases hEq : i = πh j
            · subst hEq; simp
            · have h0 : Vh i j = 0 := by by_contra h0'; exact hEq (hπh_uniq j i hj h0')
              simp [hEq, h0])
    exact isPSDProductSum_of_block_decoupled_circuit ctx.ω.matrix ctx.hSep ρM.matrix ρM.positive
      (localCircuit word) S hPres UA_S UBM_S hOnS π hπ_inj hπ_out UA_out UB_out hOnOut
  · -- Purely monomial case: apply `localCircuit_block_decoupled_of_letters` with `S = ∅`!
    obtain ⟨UA_S, UBM_S, π, UA_out, UB_out, hPres, hOnS, hπ_inj, hπ_out, hOnOut⟩ :=
      localCircuit_block_decoupled_of_letters (∅ : Finset (Qubit × B)) word (by
        intro l hl
        have hM := hAllMono l hl
        cases l with
        | siteA g =>
          obtain ⟨Vg, Ag, hVg_u, hg_eq, hMono⟩ := hM
          choose πg hπg_nz hπg_uniq using hMono
          refine ⟨Vg, Ag, 1, πg, hg_eq, by simp, by simp, ?_, by simp, ?_⟩
          · intro i j _ _ hEq
            by_contra hne
            have h1 := congrFun (congrFun hVg_u.1 i) j
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, if_neg hne] at h1
            rw [Finset.sum_eq_single (πg i)] at h1
            · rw [hEq] at h1
              exact mul_ne_zero (star_ne_zero.mpr (hEq ▸ hπg_nz i)) (hπg_nz j) h1
            · intro r _ hr
              have h0 : Vg r i = 0 := by by_contra h0'; exact hr (hπg_uniq i r h0')
              rw [h0]; simp
            · intro h0; exact (h0 (Finset.mem_univ (πg i))).elim
          · intro a1 a2 i j _ _
            rw [hg_eq, diagFactor_apply]
            by_cases hEq : i = πg j
            · subst hEq; simp
            · have h0 : Vg i j = 0 := by by_contra h0'; exact hEq (hπg_uniq j i h0')
              simp [hEq, h0]
        | siteB h =>
          obtain ⟨Vh, Bh, hVh_u, hh_eq, hMono⟩ := hM
          choose πh hπh_nz hπh_uniq using hMono
          refine ⟨Vh, Bh, πh, hh_eq, by simp, ?_, by simp, ?_⟩
          · intro i j _ _ hEq
            by_contra hne
            have h1 := congrFun (congrFun hVh_u.1 i) j
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, if_neg hne] at h1
            rw [Finset.sum_eq_single (πh i)] at h1
            · rw [hEq] at h1
              exact mul_ne_zero (star_ne_zero.mpr (hEq ▸ hπh_nz i)) (hπh_nz j) h1
            · intro r _ hr
              have h0 : Vh r i = 0 := by by_contra h0'; exact hr (hπh_uniq i r h0')
              rw [h0]; simp
            · intro h0; exact (h0 (Finset.mem_univ (πh i))).elim
          · intro b1 b2 i j _ _
            rw [hh_eq, diagFactor_apply]
            by_cases hEq : i = πh j
            · subst hEq; simp
            · have h0 : Vh i j = 0 := by by_contra h0'; exact hEq (hπh_uniq j i h0')
              simp [hEq, h0])
    exact isPSDProductSum_of_block_decoupled_circuit ctx.ω.matrix ctx.hSep ρM.matrix ρM.positive
      (localCircuit word) ∅ hPres UA_S UBM_S hOnS π hπ_inj hπ_out UA_out UB_out hOnOut

/-- Arbitrary-depth separability for diagonal one-site orbits. The
relative-gate tests need scalar common commutants on the clock slices
at both sites. Each rectangle can use a different sufficient criterion. -/
theorem ctx_clock_diagonal_onesite_sep_of_scalar_commutant {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (hSlicesB : ∀ a b, ClockSlicesScalarCommutant (matterClockSliceSubspace ctx a b))
    (hSlicesA : ∀ a b, ClockSlicesScalarCommutant (matterClockSliceSubspace ctx.swap a b))
    (H : CMatrix (Qubit × B) (Qubit × B))
    (hH_herm : H.IsHermitian) (hH_diag : ∀ i, H i i = 0) (hH_ne : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hDiagA : ∀ g, localLiftA g ∈ ctx.G → ∀ (O : CMatrix Qubit Qubit) (a1 a2 : Qubit)
      (i j : Qubit × B), i ≠ j →
      activeHeisenbergBlock g O a1 a2 i j = 0)
    (hDiagB : ∀ h, localLiftB h ∈ ctx.G → ∀ (O : CMatrix Qubit Qubit) (b1 b2 : Qubit)
      (i j : Qubit × B), i ≠ j →
      activeHeisenbergBlock h O b1 b2 i j = 0)
    (word : List (LocalLetter B))
    (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : Density (Qubit × B)) :
    IsPSDProductSum (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ)) := by
  by_cases hExA : ∃ (g1 : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
      (V1 : CMatrix (Qubit × B) (Qubit × B)) (A1 : (Qubit × B) → CMatrix Qubit Qubit)
      (k1 u v : Qubit × B),
      localLiftA g1 ∈ ctx.G ∧ (V1ᴴ * V1 = 1 ∧ V1 * V1ᴴ = 1) ∧
      (∀ i, (A1 i)ᴴ * A1 i = 1 ∧ A1 i * (A1 i)ᴴ = 1) ∧
      g1 = ((1 : CMatrix Qubit Qubit) ⊗ₖ V1) * diagControlledA A1 ∧
      u ≠ v ∧ V1 u k1 ≠ 0 ∧ V1 v k1 ≠ 0
  · exact diagonal_onesite_sep_one_sided_of_scalar_commutant ctx hSlicesB H hH_herm hH_diag hH_ne hKer hDiagA hDiagB word hWord ρM (Or.inl hExA)
  · by_cases hExB : ∃ (h1 : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
        (V1 : CMatrix (Qubit × B) (Qubit × B)) (B1 : (Qubit × B) → CMatrix Qubit Qubit)
        (k1 u v : Qubit × B),
        localLiftB h1 ∈ ctx.G ∧ (V1ᴴ * V1 = 1 ∧ V1 * V1ᴴ = 1) ∧
        (∀ i, (B1 i)ᴴ * B1 i = 1 ∧ B1 i * (B1 i)ᴴ = 1) ∧
        h1 = ((1 : CMatrix Qubit Qubit) ⊗ₖ V1) * diagControlledA B1 ∧
        u ≠ v ∧ V1 u k1 ≠ 0 ∧ V1 v k1 ≠ 0
    · -- Symmetric site `B` non-monomial case via `ctx.swap` + `isPSDProductSum_swap`!
      have hKer' : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
          (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0 := fun X =>
        (inQuantumShadowKernel_swap_iff ctx X).trans (hKer X)
      have hDiagA' : ∀ g, localLiftA g ∈ ctx.swap.G → ∀ (O : CMatrix Qubit Qubit) (a1 a2 : Qubit)
          (i j : Qubit × B), i ≠ j →
          activeHeisenbergBlock g O a1 a2 i j = 0 := by
        intro g hg; apply hDiagB g
        change swapWholeMatrix (localLiftA g) ∈ ctx.G at hg
        rwa [swapWholeMatrix_localLiftA] at hg
      have hDiagB' : ∀ h, localLiftB h ∈ ctx.swap.G → ∀ (O : CMatrix Qubit Qubit) (b1 b2 : Qubit)
          (i j : Qubit × B), i ≠ j →
          activeHeisenbergBlock h O b1 b2 i j = 0 := by
        intro h hh; apply hDiagA h
        change swapWholeMatrix (localLiftB h) ∈ ctx.G at hh
        rwa [← swapWholeMatrix_localLiftA, swapWholeMatrix_involutive] at hh
      let word' : List (LocalLetter B) := word.map LocalLetter.swap
      have hWord' : ∀ l ∈ word', l.toMatrix ∈ ctx.swap.G := by
        intro l hl
        obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
        have h0 := hWord l0 hl0
        cases l0 with
        | siteA g =>
          change swapWholeMatrix (localLiftB g) ∈ ctx.G
          rwa [← swapWholeMatrix_localLiftA, swapWholeMatrix_involutive]
        | siteB h =>
          change swapWholeMatrix (localLiftA h) ∈ ctx.G
          rwa [swapWholeMatrix_localLiftA]
      have hExA' : ∃ (g1 : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
          (V1 : CMatrix (Qubit × B) (Qubit × B)) (A1 : (Qubit × B) → CMatrix Qubit Qubit)
          (k1 u v : Qubit × B),
          localLiftA g1 ∈ ctx.swap.G ∧ (V1ᴴ * V1 = 1 ∧ V1 * V1ᴴ = 1) ∧
          (∀ i, (A1 i)ᴴ * A1 i = 1 ∧ A1 i * (A1 i)ᴴ = 1) ∧
          g1 = ((1 : CMatrix Qubit Qubit) ⊗ₖ V1) * diagControlledA A1 ∧
          u ≠ v ∧ V1 u k1 ≠ 0 ∧ V1 v k1 ≠ 0 := by
        obtain ⟨h1, V1, B1, k1, u, v, hh1, hrest⟩ := hExB
        refine ⟨h1, V1, B1, k1, u, v, ?_, hrest⟩
        change swapWholeMatrix (localLiftA h1) ∈ ctx.G
        rwa [swapWholeMatrix_localLiftA]
      have hSep' := diagonal_onesite_sep_one_sided_of_scalar_commutant ctx.swap hSlicesA H hH_herm hH_diag hH_ne hKer'
        hDiagA' hDiagB' word' hWord' ρM (Or.inl hExA')
      have hSwapOut : partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ) =
          swapPathMatrix (partialTraceRight (localCircuit word' * (ctx.swap.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word')ᴴ)) := by
        have hCirc : localCircuit word' = swapWholeMatrix (localCircuit word) := (localCircuit_swap word).symm
        rw [hCirc]
        have hKr : ctx.swap.ω.matrix ⊗ₖ ρM.matrix = swapWholeMatrix (ctx.ω.matrix ⊗ₖ ρM.matrix) := rfl
        have hInner : swapWholeMatrix (localCircuit word) * (ctx.swap.ω.matrix ⊗ₖ ρM.matrix) *
            (swapWholeMatrix (localCircuit word))ᴴ =
            swapWholeMatrix (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ) := by
          rw [hKr, ← swapWholeMatrix_conjTranspose, ← swapWholeMatrix_mul, ← swapWholeMatrix_mul]
        rw [hInner]
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        simp [partialTraceRight, swapPathMatrix, swapWholeMatrix, swapWholeEquiv]
      rw [hSwapOut]
      exact isPSDProductSum_swap hSep'
    · -- Neither site has any non-monomial letter: EVERY letter in `word` is monomial!
      refine diagonal_onesite_sep_one_sided_of_scalar_commutant ctx hSlicesB H hH_herm hH_diag hH_ne hKer hDiagA hDiagB word hWord ρM (Or.inr ?_)
      intro l hl
      have hl_mem := hWord l hl
      cases l with
      | siteA g =>
        have hg_u := localLiftA_unitary_of_mem ctx g hl_mem
        obtain ⟨Vg, Ag, ⟨hVgL, hVgR⟩, hAg, hg_eq⟩ :=
          diagonal_orbit_factorization g hg_u (hDiagA g hl_mem)
        refine ⟨Vg, Ag, ⟨hVgL, hVgR⟩, hg_eq, fun k => ?_⟩
        have hEx : ∃ r : Qubit × B, Vg r k ≠ 0 := by
          by_contra hAll; push_neg at hAll
          have h1 := congrFun (congrFun hVgL k) k
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
          have h0 : ∑ r : Qubit × B, star (Vg r k) * Vg r k = 0 :=
            Finset.sum_eq_zero fun r _ => by rw [hAll r]; simp
          rw [h0] at h1; exact zero_ne_one h1
        obtain ⟨r, hr⟩ := hEx
        refine ⟨r, hr, fun r' hr' => ?_⟩
        by_contra hne
        exact hExA ⟨g, Vg, Ag, k, r, r', hl_mem, ⟨hVgL, hVgR⟩, hAg, hg_eq, Ne.symm hne, hr, hr'⟩
      | siteB h =>
        have hh_u := localLiftB_unitary_of_mem ctx h hl_mem
        obtain ⟨Vh, Bh, ⟨hVhL, hVhR⟩, hBh, hh_eq⟩ :=
          diagonal_orbit_factorization h hh_u (hDiagB h hl_mem)
        refine ⟨Vh, Bh, ⟨hVhL, hVhR⟩, hh_eq, fun k => ?_⟩
        have hEx : ∃ r : Qubit × B, Vh r k ≠ 0 := by
          by_contra hAll; push_neg at hAll
          have h1 := congrFun (congrFun hVhL k) k
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
          have h0 : ∑ r : Qubit × B, star (Vh r k) * Vh r k = 0 :=
            Finset.sum_eq_zero fun r _ => by rw [hAll r]; simp
          rw [h0] at h1; exact zero_ne_one h1
        obtain ⟨r, hr⟩ := hEx
        refine ⟨r, hr, fun r' hr' => ?_⟩
        by_contra hne
        exact hExB ⟨h, Vh, Bh, k, r, r', hl_mem, ⟨hVhL, hVhR⟩, hBh, hh_eq, Ne.symm hne, hr, hr'⟩



/-- The arbitrary-depth PPT return of the diagonal one-site branch with
scalar common commutants at both sites. -/
theorem ctx_clock_diagonal_onesite_ppt_of_scalar_commutant {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (hSlicesB : ∀ a b, ClockSlicesScalarCommutant (matterClockSliceSubspace ctx a b))
    (hSlicesA : ∀ a b, ClockSlicesScalarCommutant (matterClockSliceSubspace ctx.swap a b))
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hDiagA : ∀ g, localLiftA g ∈ ctx.G → ∀ O u v i j, i ≠ j →
      activeHeisenbergBlock g O u v i j = 0)
    (hDiagB : ∀ g, localLiftB g ∈ ctx.G → ∀ O u v i j, i ≠ j →
      activeHeisenbergBlock g O u v i j = 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : Density (Qubit × B)) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ))).PosSemidef :=
  isPSDProductSum_ppt
    (ctx_clock_diagonal_onesite_sep_of_scalar_commutant ctx hSlicesB hSlicesA H hH hDiag hNe hKer hDiagA hDiagB word hWord ρM)

/-- The arbitrary-depth diagonal one-site result at the literal GIE threshold. -/
theorem quantum_model_clock_diagonal_onesite_not_gie_of_scalar_commutant
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B] (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (hSlicesB : ∀ a b, ClockSlicesScalarCommutant (matterClockSliceSubspace ctx a b))
    (hSlicesA : ∀ a b, ClockSlicesScalarCommutant (matterClockSliceSubspace ctx.swap a b))
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hDiagA : ∀ g, localLiftA g ∈ ctx.G → ∀ O u v i j, i ≠ j →
      activeHeisenbergBlock g O u v i j = 0)
    (hDiagB : ∀ g, localLiftB g ∈ ctx.G → ∀ O u v i j, i ≠ j →
      activeHeisenbergBlock g O u v i j = 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : Density (Qubit × B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut]
  exact ctx_clock_diagonal_onesite_ppt_of_scalar_commutant ctx hSlicesB hSlicesA H hH hDiag hNe hKer hDiagA hDiagB word hWord ρM


/-- For a nonscalar product at both sites, only the same-order
commutant tests remain to be supplied to the diagonal one-site return.
Pure factors are allowed and the depth and bus size are unrestricted. -/
theorem ctx_clock_product_diagonal_onesite_sep
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B] (ctx : QuantumContext B)
    (σ τ : CMatrix Qubit Qubit) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hNSA : ∀ z : ℂ, σ ≠ z • (1 : CMatrix Qubit Qubit))
    (hNSB : ∀ z : ℂ, τ ≠ z • (1 : CMatrix Qubit Qubit))
    (hω : ctx.ω.matrix = σ ⊗ₖ τ)
    (hSameA : ∀ a, ClockSlicesScalarCommutant (matterClockSliceSubspace ctx.swap a a))
    (hSameB : ∀ a, ClockSlicesScalarCommutant (matterClockSliceSubspace ctx a a))
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hDiagA : ∀ g, localLiftA g ∈ ctx.G → ∀ O u v i j, i ≠ j →
      activeHeisenbergBlock g O u v i j = 0)
    (hDiagB : ∀ g, localLiftB g ∈ ctx.G → ∀ O u v i j, i ≠ j →
      activeHeisenbergBlock g O u v i j = 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : Density (Qubit × B)) :
    IsPSDProductSum (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ)) := by
  have hs : ctx.swap.ω.matrix = τ ⊗ₖ σ := by
    change swapPathMatrix ctx.ω.matrix = _
    rw [hω, swapPathMatrix_kronecker]
  refine ctx_clock_diagonal_onesite_sep_of_scalar_commutant ctx ?_ ?_
    H hH hDiag hNe hKer hDiagA hDiagB word hWord ρM
  · intro a b
    by_cases hab : a = b
    · subst b
      exact hSameB a
    · exact ctx_product_cross_clock_scalarCommutant ctx σ τ hσ hτ hNSB hω a b hab
  · intro a b
    by_cases hab : a = b
    · subst b
      exact hSameA a
    · exact ctx_product_cross_clock_scalarCommutant ctx.swap τ σ hτ hσ hNSA hs a b hab

/-- The product return excludes the literal positive entanglement
threshold once the native output is identified with the admitted word. -/
theorem quantum_model_clock_product_diagonal_onesite_ppt_not_gie
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B] (m : ConcreteSemantics.Model)
    (ctx : QuantumContext B)
    (σ τ : CMatrix Qubit Qubit) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hNSA : ∀ z : ℂ, σ ≠ z • (1 : CMatrix Qubit Qubit))
    (hNSB : ∀ z : ℂ, τ ≠ z • (1 : CMatrix Qubit Qubit))
    (hω : ctx.ω.matrix = σ ⊗ₖ τ)
    (hSameA : ∀ a, ClockSlicesScalarCommutant (matterClockSliceSubspace ctx.swap a a))
    (hSameB : ∀ a, ClockSlicesScalarCommutant (matterClockSliceSubspace ctx a a))
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hDiagA : ∀ g, localLiftA g ∈ ctx.G → ∀ O u v i j, i ≠ j →
      activeHeisenbergBlock g O u v i j = 0)
    (hDiagB : ∀ g, localLiftB g ∈ ctx.G → ∀ O u v i j, i ≠ j →
      activeHeisenbergBlock g O u v i j = 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : Density (Qubit × B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ)) :
    (Classification.partialTranspose
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix).PosSemidef ∧
      ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  have hp : (Classification.partialTranspose
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix).PosSemidef := by
    rw [hOut]
    exact isPSDProductSum_ppt (ctx_clock_product_diagonal_onesite_sep ctx σ τ hσ hτ hNSA hNSB hω
      hSameA hSameB H hH hDiag hNe hKer hDiagA hDiagB word hWord ρM)
  exact ⟨hp,not_gie_of_ppt_return m hp⟩

section JointSignedSwap

private abbrev FourLabel := Qubit × Qubit
private abbrev FourMatrix := CMatrix (Whole FourLabel) (Whole FourLabel)
private abbrev QMatrix := CMatrix Qubit Qubit

/-- The lifted four-label signed swap from the equal-diagonal control. -/
def signedSwapLetter : FourMatrix := localLiftA signedSwap

/-- A site-B gate that routes every input mediator label to a single
output label, with a possibly different active unitary on every input. -/
def routedSiteBGate (π : Equiv.Perm FourLabel) (U : FourLabel → QMatrix) :
    CMatrix (Qubit × FourLabel) (Qubit × FourLabel) :=
  fun p q => if p.2 = π q.2 then U q.2 p.1 q.1 else 0

private def routedMatterGate (π : Equiv.Perm FourLabel) (A U : FourLabel → QMatrix) :
    FourMatrix :=
  fun p q => if p.2 = π q.2 then (A q.2 ⊗ₖ U q.2) p.1 q.1 else 0

private theorem lifted_routedSiteBGate (π : Equiv.Perm FourLabel) (U : FourLabel → QMatrix) :
    localLiftB (routedSiteBGate π U) = routedMatterGate π (fun _ => 1) U := by
  ext ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
  simp only [localLiftB_apply, routedSiteBGate, routedMatterGate, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  split <;> simp

private theorem sharedTemporalOp_entry (LA LB : Qubit → QMatrix) (p q : Whole FourLabel) :
    sharedTemporalOp LA LB p q =
      if p.2 = q.2 then (LA q.2.1 ⊗ₖ LB q.2.1) p.1 q.1 else 0 := by
  rcases p with ⟨p,i⟩
  rcases q with ⟨q,j⟩
  simp only [sharedTemporalOp, Matrix.sum_apply, Matrix.kroneckerMap_apply, orderProj,
    Matrix.diagonal_apply]
  by_cases e : i = j
  · subst j
    simp
  · simp [e]

private theorem clock_mul_routedMatterGate (LA LB : Qubit → QMatrix)
    (π : Equiv.Perm FourLabel) (A U : FourLabel → QMatrix) :
    sharedTemporalOp LA LB * routedMatterGate π A U =
      routedMatterGate π (fun i => LA (π i).1 * A i) (fun i => LB (π i).1 * U i) := by
  ext ⟨p,i⟩ ⟨q,j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [sharedTemporalOp_entry, routedMatterGate]
  by_cases e : i = π j
  · subst i
    rw [if_pos rfl]
    have h := congrFun (congrFun (Matrix.mul_kronecker_mul (LA (π j).1) (A j)
      (LB (π j).1) (U j)) p) q
    rw [Matrix.mul_apply] at h
    rw [h]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single (π j)]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  · rw [if_neg e]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases eb : i = b
    · subst b
      simp [e]
    · simp [eb]

private theorem routedMatterGate_block (π : Equiv.Perm FourLabel) (A U : FourLabel → QMatrix)
    (i j : FourLabel) :
    matterBlock (routedMatterGate π A U) i j =
      if i = π j then A j ⊗ₖ U j else 0 := by
  ext p q
  by_cases e : i = π j <;> simp [routedMatterGate, matterBlock, e]

private abbrev qubitUnit (b u : Qubit) : QMatrix := Matrix.single b u (1 : ℂ)

private theorem signedSwapLetter_block (a b : Qubit) (k : FourLabel) :
    matterBlock signedSwapLetter k (a,b) =
      if k.1 = a then signedSwapSign (k.2,a,b) •
        (qubitUnit b k.2 ⊗ₖ (1 : QMatrix)) else 0 := by
  ext ⟨p,q⟩ ⟨r,s⟩
  rcases k with ⟨c,u⟩
  simp only [signedSwapLetter, matterBlock, Matrix.submatrix_apply, localLiftA_apply,
    signedSwap, signedSwapIndex, Prod.mk.injEq]
  by_cases hc : c = a <;> by_cases hp : p = b <;> by_cases hr : r = u <;>
    by_cases hq : q = s <;> simp_all [qubitUnit,eq_comm]

private theorem routed_signedSwap_block (π : Equiv.Perm FourLabel) (A U : FourLabel → QMatrix)
    (a b : Qubit) (k : FourLabel) :
    matterBlock (routedMatterGate π A U * signedSwapLetter) (π k) (a,b) =
      if k.1 = a then signedSwapSign (k.2,a,b) •
        ((A k * qubitUnit b k.2) ⊗ₖ U k) else 0 := by
  rw [matterBlock_mul, Finset.sum_eq_single k]
  · rw [routedMatterGate_block, if_pos rfl, signedSwapLetter_block]
    split
    · rw [Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    · rw [Matrix.mul_zero]
  · intro i _ hi
    rw [routedMatterGate_block, if_neg (fun e => hi (π.injective e.symm)), Matrix.zero_mul]
  · simp

private theorem siteB_slice_sandwich (ω : CMatrix Path Path) (A U : QMatrix) (u : Qubit) :
    ((A * qubitUnit 0 u) ⊗ₖ U) * ω * ((A * qubitUnit 1 u) ⊗ₖ U)ᴴ =
      (A * qubitUnit 0 1 * Aᴴ) ⊗ₖ (U * siteBSlice ω u u * Uᴴ) := by
  have hCore : (qubitUnit 0 u ⊗ₖ (1 : QMatrix)) * ω *
      (qubitUnit u 1 ⊗ₖ (1 : QMatrix)) = qubitUnit 0 1 ⊗ₖ siteBSlice ω u u := by
    ext ⟨p,q⟩ ⟨r,s⟩
    fin_cases p <;> fin_cases r <;> fin_cases u <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.single_apply,
        Matrix.kroneckerMap_apply, siteBSlice, Matrix.one_apply]
  have hLeft (b : Qubit) : ((A * qubitUnit b u) ⊗ₖ U) =
      (A ⊗ₖ U) * (qubitUnit b u ⊗ₖ (1 : QMatrix)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hAdj : (qubitUnit 1 u)ᴴ = qubitUnit u 1 := by simp
  calc
    _ = (A ⊗ₖ U) * ((qubitUnit 0 u ⊗ₖ (1 : QMatrix)) * ω *
        (qubitUnit u 1 ⊗ₖ (1 : QMatrix))) * (A ⊗ₖ U)ᴴ := by
      rw [hLeft, hLeft, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, hAdj,
        Matrix.conjTranspose_one]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hCore, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul]

private theorem routed_signedSwap_readout (π : Equiv.Perm FourLabel) (A U : FourLabel → QMatrix)
    (ω : CMatrix Path Path) (a : Qubit) :
    nativeMatterReadout (routedMatterGate π A U * signedSwapLetter) ω (Matrix.single (a,0) (a,1) 1) =
      ((A (a,0) * qubitUnit 0 1 * (A (a,0))ᴴ) ⊗ₖ
        (U (a,0) * siteBSlice ω 0 0 * (U (a,0))ᴴ)) -
      ((A (a,1) * qubitUnit 0 1 * (A (a,1))ᴴ) ⊗ₖ
        (U (a,1) * siteBSlice ω 1 1 * (U (a,1))ᴴ)) := by
  classical
  rw [nativeMatterReadout_single, ← Equiv.sum_comp π]
  simp_rw [routed_signedSwap_block]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp only [Fin.sum_univ_two, signedSwapSign, Fin.zero_ne_one,
      false_and, and_false, if_false, one_smul, true_and, if_true,
      neg_smul, Matrix.conjTranspose_neg, Matrix.mul_neg, ← sub_eq_add_neg]
    rw [siteB_slice_sandwich, siteB_slice_sandwich]
  · intro c _ hc
    simp [hc]
  · simp

private theorem routedMatterGate_id :
    routedMatterGate (Equiv.refl FourLabel) (fun _ => 1) (fun _ => 1) = 1 := by
  ext ⟨p,i⟩ ⟨q,j⟩
  simp only [routedMatterGate, Equiv.refl_apply, Matrix.one_kronecker_one,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases e : i = j <;> simp [e]

private theorem same_order_unit_mem (ctx : QuantumContext Qubit)
    (H : CMatrix FourLabel FourLabel)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 = j.1 → H i j = 0) (a : Qubit) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single (a,0) (a,1) 1) := by
  apply (hKer _).mpr
  constructor
  · intro i
    by_cases e : (a,(0 : Qubit)) = i
    · subst i
      simp
    · simp [e]
  · rw [Matrix.trace_mul_comm, Matrix.trace_single_mul]
    simp [hCross]

private theorem same_order_unit_supported (a : Qubit) (i j : FourLabel)
    (h : (Matrix.single (a,0) (a,1) (1 : ℂ) : CMatrix FourLabel FourLabel) i j ≠ 0) :
    i.1 = a ∧ j.1 = a := by
  by_contra he
  apply h
  apply Matrix.single_apply_of_ne
  exact fun q => he ⟨congrArg Prod.fst q.1.symm,congrArg Prod.fst q.2.symm⟩

private theorem signedSwap_balances_siteBSlices (ctx : QuantumContext Qubit)
    (hg : signedSwapLetter ∈ ctx.G) (a : Qubit)
    (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single (a,0) (a,1) 1)) (n : ℕ) :
    siteBSlice (clockedMatter ctx a a n) 0 0 = siteBSlice (clockedMatter ctx a a n) 1 1 := by
  have he := ctx_clock_right_supported_annihilation ctx signedSwapLetter hg _ hX a a
    (same_order_unit_supported a) n
  have hf := routed_signedSwap_readout (Equiv.refl FourLabel) (fun _ => 1) (fun _ => 1)
    (clockedMatter ctx a a n) a
  rw [routedMatterGate_id, Matrix.one_mul] at hf
  rw [he] at hf
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at hf
  ext i j
  have hz := congrFun (congrFun hf (0,i)) (1,j)
  simpa [Matrix.kroneckerMap_apply, Matrix.single_apply] using (sub_eq_zero.mp hz.symm)


/-- A signed swap forces equal active-diagonal spectator slices at
every same-order clock power. -/
theorem signedSwapLetter_forces_clocked_balance (ctx : QuantumContext Qubit)
    (H : CMatrix FourLabel FourLabel)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 = j.1 → H i j = 0)
    (hg : signedSwapLetter ∈ ctx.G) (a : Qubit) (n : ℕ) :
    siteBSlice (clockedMatter ctx a a n) 0 0 = siteBSlice (clockedMatter ctx a a n) 1 1 :=
  signedSwap_balances_siteBSlices ctx hg a (same_order_unit_mem ctx H hKer hCross a) n

private theorem trace_siteB_marginal (ω : CMatrix Path Path) :
    (partialTraceLeftQ ω).trace = ω.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, partialTraceLeftQ, Fintype.sum_prod_type]
  exact Finset.sum_comm

private theorem siteB_marginal_sum (ω : CMatrix Path Path) :
    partialTraceLeftQ ω = siteBSlice ω 0 0 + siteBSlice ω 1 1 := by
  ext i j
  simp [partialTraceLeftQ, siteBSlice, Fin.sum_univ_two]


private theorem trace_unitary_conj (A X : QMatrix) (hA : Aᴴ * A = 1) :
    (A * X * Aᴴ).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hA, Matrix.one_mul]

private theorem partialTraceRight_tensor (A C : QMatrix) :
    partialTraceRight (A ⊗ₖ C) = C.trace • A := by
  ext i j
  simp [partialTraceRight, Matrix.kroneckerMap_apply, Matrix.trace, mul_comm, mul_add]

private theorem unitary_relative_commute_of_conjugation (U V Z : QMatrix)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hEq : U * Z * Uᴴ = V * Z * Vᴴ) :
    Commute Z (Uᴴ * V) := by
  show Z * (Uᴴ * V) = (Uᴴ * V) * Z
  calc
    _ = Uᴴ * (U * Z * Uᴴ) * V := by simp only [← Matrix.mul_assoc, hU, Matrix.one_mul]
    _ = Uᴴ * (V * Z * Vᴴ) * V := by rw [hEq]
    _ = _ := by simp only [Matrix.mul_assoc, hV, Matrix.mul_one]

/-- The clock image of the off-diagonal matrix unit distinguishes
unitary branches up to a scalar. -/
theorem unitary_proportional_of_offdiag_image (U V : QMatrix)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hEq : U * qubitUnit 0 1 * Uᴴ = V * qubitUnit 0 1 * Vᴴ) :
    ∃ μ : ℂ, V = μ • U := by
  have hEq' : U * qubitUnit 1 0 * Uᴴ = V * qubitUnit 1 0 * Vᴴ := by
    have he := congrArg Matrix.conjTranspose hEq
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_single,star_one,Matrix.mul_assoc] using he
  have h01 := unitary_relative_commute_of_conjugation U V _ hU hV hEq
  have h10 := unitary_relative_commute_of_conjugation U V _ hU hV hEq'
  have hNC : ¬ Commute (qubitUnit 0 1) (qubitUnit 1 0) := by
    intro h
    have he := congrFun (congrFun h.eq (0 : Qubit)) (0 : Qubit)
    norm_num [qubitUnit, Matrix.mul_apply, Matrix.single_apply] at he
  obtain ⟨μ,hμ⟩ := qubit_scalar_of_two_trace_commutator_tests _ _ _ hNC
    ((trace_commutator_tests_iff_commute _ _).mpr h01)
    ((trace_commutator_tests_iff_commute _ _).mpr h10)
  refine ⟨μ,?_⟩
  calc
    V = U * (Uᴴ * V) := by rw [← Matrix.mul_assoc, mul_eq_one_comm.mp hU, Matrix.one_mul]
    _ = _ := by rw [hμ,Matrix.mul_smul,Matrix.mul_one]

private theorem clock_offdiag_image_injective (ctx : QuantumContext Qubit) :
    Function.Injective (fun a : Qubit => ctx.LA a * qubitUnit 0 1 * (ctx.LA a)ᴴ) := by
  intro a b h
  fin_cases a <;> fin_cases b
  · rfl
  · obtain ⟨μ,hμ⟩ := unitary_proportional_of_offdiag_image _ _
      (ctx.hLA_unit 1).1 (ctx.hLA_unit 0).1 h.symm
    exact (ctx.hTO_not_prop.1 μ hμ).elim
  · obtain ⟨μ,hμ⟩ := unitary_proportional_of_offdiag_image _ _
      (ctx.hLA_unit 1).1 (ctx.hLA_unit 0).1 h
    exact (ctx.hTO_not_prop.1 μ hμ).elim
  · rfl

/-- The signed swap balances the two slices on a forbidden within-order
input. In the joint word D * h * g, the Site-B trace then retains both
Site-A clock images of the same off-diagonal unit with equal weights.
The clock guard forces the routed partner to preserve the order pair. -/
theorem signedSwapLetter_routed_partner_order (ctx : QuantumContext Qubit)
    (H : CMatrix FourLabel FourLabel)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 = j.1 → H i j = 0)
    (hg : signedSwapLetter ∈ ctx.G) (π : Equiv.Perm FourLabel) (U : FourLabel → QMatrix)
    (hU : ∀ k, (U k)ᴴ * U k = 1 ∧ U k * (U k)ᴴ = 1)
    (hh : localLiftB (routedSiteBGate π U) ∈ ctx.G)
    (a : Qubit) : (π (a,0)).1 = (π (a,1)).1 := by
  let L (k : FourLabel) := ctx.LB (π k).1
  let A (k : FourLabel) := ctx.LA (π k).1
  let V (k : FourLabel) := L k * U k
  let S := siteBSlice ctx.ω.matrix 0 0
  have hX := same_order_unit_mem ctx H hKer hCross a
  have hBal : siteBSlice ctx.ω.matrix 1 1 = S := by
    simpa only [clockedMatter,pow_zero,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one,S]
      using (signedSwap_balances_siteBSlices ctx hg a hX 0).symm
  have ht : S.trace ≠ 0 := by
    intro h
    have he := trace_siteB_marginal ctx.ω.matrix
    rw [siteB_marginal_sum, hBal, Matrix.trace_add, h, add_zero, ctx.ω.trace_one] at he
    exact zero_ne_one he
  have hW := ctx.hG_mul _ hh _ hg
  rw [lifted_routedSiteBGate] at hW
  have hDW := ctx.hG_mul _ ctx.hD_mem _ hW
  rw [← Matrix.mul_assoc, clock_mul_routedMatterGate] at hDW
  simp only [Matrix.mul_one] at hDW
  have hV (k : FourLabel) : (V k)ᴴ * V k = 1 := by
    change (L k * U k)ᴴ * (L k * U k) = 1
    have hL : (L k)ᴴ * L k = 1 := (ctx.hLB_unit (π k).1).1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (L k)ᴴ (L k),
      hL, Matrix.one_mul, (hU k).1]
  have hAnn := (ctx.hAnn _ hDW _ hX).1
  change nativeMatterReadout (routedMatterGate π A V * signedSwapLetter)
    ctx.ω.matrix (Matrix.single (a,0) (a,1) 1) = 0 at hAnn
  rw [routed_signedSwap_readout, sub_eq_zero, hBal] at hAnn
  have hTr := congrArg partialTraceRight hAnn
  apply clock_offdiag_image_injective ctx
  apply smul_right_injective _ ht
  simpa only [partialTraceRight_tensor, trace_unitary_conj _ _ (hV (a,0)),
    trace_unitary_conj _ _ (hV (a,1)), A, S] using hTr


/-- The right-clock word h * g * D^n requires the two routed Site-B
unitaries on the input order to agree on the clocked Site-B marginal.
A discrepancy detects the three-letter escape even for an order-preserving
routed partner. -/
theorem signedSwapLetter_routed_partner_commutes_with_clocked_marginal
    (ctx : QuantumContext Qubit) (H : CMatrix FourLabel FourLabel)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 = j.1 → H i j = 0)
    (hg : signedSwapLetter ∈ ctx.G) (π : Equiv.Perm FourLabel) (U : FourLabel → QMatrix)
    (hU : ∀ k, (U k)ᴴ * U k = 1) (hh : localLiftB (routedSiteBGate π U) ∈ ctx.G)
    (a : Qubit) (n : ℕ) :
    Commute (partialTraceLeftQ (clockedMatter ctx a a n)) ((U (a,0))ᴴ * U (a,1)) := by
  let ω := clockedMatter ctx a a n
  let S := siteBSlice ω 0 0
  have hX := same_order_unit_mem ctx H hKer hCross a
  have hBal : siteBSlice ω 1 1 = S := (signedSwap_balances_siteBSlices ctx hg a hX n).symm
  have hW := ctx.hG_mul _ hh _ hg
  rw [lifted_routedSiteBGate] at hW
  have hAnn := ctx_clock_right_supported_annihilation ctx _ hW _ hX a a
    (same_order_unit_supported a) n
  rw [routed_signedSwap_readout, sub_eq_zero] at hAnn
  simp only [Matrix.one_mul,Matrix.mul_one,Matrix.conjTranspose_one] at hAnn
  change qubitUnit 0 1 ⊗ₖ (U (a,0) * S * (U (a,0))ᴴ) =
    qubitUnit 0 1 ⊗ₖ (U (a,1) * siteBSlice ω 1 1 * (U (a,1))ᴴ) at hAnn
  rw [hBal] at hAnn
  have hConj : U (a,0) * S * (U (a,0))ᴴ = U (a,1) * S * (U (a,1))ᴴ := by
    ext i j
    have he := congrFun (congrFun hAnn (0,i)) (1,j)
    simpa [Matrix.kroneckerMap_apply,qubitUnit,Matrix.single_apply] using he
  have hC := unitary_relative_commute_of_conjugation _ _ S (hU (a,0)) (hU (a,1)) hConj
  change Commute (partialTraceLeftQ ω) _
  rw [siteB_marginal_sum]
  change Commute (S + siteBSlice ω 1 1) _
  rw [hBal]
  exact hC.add_left hC

/-- A labeled whole operation sends the two physical order sectors
to the two physical order sectors according to one permutation. -/
def PermutesPhysicalOrder (W : FourMatrix) : Prop :=
  ∃ π : Equiv.Perm Qubit, ∀ i j, W i j ≠ 0 → i.2.1 = π j.2.1

private theorem permutesPhysicalOrder_one : PermutesPhysicalOrder 1 := by
  refine ⟨Equiv.refl _,fun i j hn => ?_⟩
  by_cases e : i = j
  · subst j
    rfl
  · exact (hn (Matrix.one_apply_ne e)).elim

private theorem permutesPhysicalOrder_mul {V W : FourMatrix}
    (hV : PermutesPhysicalOrder V) (hW : PermutesPhysicalOrder W) :
    PermutesPhysicalOrder (V * W) := by
  obtain ⟨π,hπ⟩ := hV
  obtain ⟨ρ,hρ⟩ := hW
  refine ⟨ρ.trans π,fun i j hn => ?_⟩
  by_contra h
  apply hn
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hVik : V i k = 0
  · rw [hVik,zero_mul]
  · by_cases hWkj : W k j = 0
    · rw [hWkj,mul_zero]
    · exact (h ((hπ _ _ hVik).trans (congrArg π (hρ _ _ hWkj)))).elim

private theorem permutesPhysicalOrder_adj {W : FourMatrix}
    (hW : PermutesPhysicalOrder W) : PermutesPhysicalOrder Wᴴ := by
  obtain ⟨π,hπ⟩ := hW
  refine ⟨π.symm,fun i j hn => ?_⟩
  have h : W j i ≠ 0 := fun e => hn (by simp [Matrix.conjTranspose_apply,e])
  exact (π.symm_apply_eq.mpr (hπ _ _ h)).symm

private theorem signedSwapLetter_permutesPhysicalOrder :
    PermutesPhysicalOrder signedSwapLetter := by
  refine ⟨Equiv.refl _,?_⟩
  rintro ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩ hn
  by_contra he
  apply hn
  have hne : (a,i) ≠ signedSwapIndex (c,j) :=
    fun e => he (congrArg (fun p : Qubit × FourLabel => p.2.1) e)
  simp [signedSwapLetter,signedSwap,hne]

private theorem clock_permutesPhysicalOrder (ctx : QuantumContext Qubit) :
    PermutesPhysicalOrder (sharedTemporalOp ctx.LA ctx.LB) := by
  refine ⟨Equiv.refl _,fun i j hn => ?_⟩
  by_contra he
  exact hn (by rw [sharedTemporalOp_entry, if_neg (fun h => he (congrArg Prod.fst h))])

private theorem routed_permutesPhysicalOrder (π : Equiv.Perm FourLabel) (U : FourLabel → QMatrix)
    (h : ∀ b : Qubit, (π (b,0)).1 = (π (b,1)).1) :
    PermutesPhysicalOrder (localLiftB (routedSiteBGate π U)) := by
  let f (b : Qubit) := (π (b,0)).1
  have hf (j : FourLabel) : (π j).1 = f j.1 := by
    rcases j with ⟨a,b⟩
    fin_cases b
    · rfl
    · exact (h a).symm
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨j,hj⟩ := π.surjective (y,0)
    exact ⟨j.1,(hf j).symm.trans (congrArg Prod.fst hj)⟩
  let ρ := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hs,hs⟩
  refine ⟨ρ,?_⟩
  rw [lifted_routedSiteBGate]
  intro i j hn
  have he : i.2 = π j.2 := by
    by_contra he
    exact hn (by simp [routedMatterGate,he])
  exact (congrArg Prod.fst he).trans (hf j.2)

/-- Every admitted routed partner sends both physical orders as blocks. -/
theorem signedSwapLetter_partner_permutesPhysicalOrder (ctx : QuantumContext Qubit)
    (H : CMatrix FourLabel FourLabel)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 = j.1 → H i j = 0)
    (hg : signedSwapLetter ∈ ctx.G) (π : Equiv.Perm FourLabel) (U : FourLabel → QMatrix)
    (hU : ∀ k, (U k)ᴴ * U k = 1 ∧ U k * (U k)ᴴ = 1)
    (hh : localLiftB (routedSiteBGate π U) ∈ ctx.G) :
    PermutesPhysicalOrder (localLiftB (routedSiteBGate π U)) :=
  routed_permutesPhysicalOrder π U
    (signedSwapLetter_routed_partner_order ctx H hKer hCross hg π U hU hh)

/-- The four-label alphabet containing the signed swap, the shared
clock and arbitrary routed site-B gates, with both orientations. -/
def signedSwapRoutedAlphabet (ctx : QuantumContext Qubit) : Set FourMatrix :=
  let forward : Set FourMatrix :=
    {W | W = signedSwapLetter ∨ W = sharedTemporalOp ctx.LA ctx.LB ∨
      ∃ (π : Equiv.Perm FourLabel) (U : FourLabel → QMatrix),
        (∀ k, (U k)ᴴ * U k = 1 ∧ U k * (U k)ᴴ = 1) ∧
        W = localLiftB (routedSiteBGate π U)}
  forward ∪ {W | Wᴴ ∈ forward}

private theorem signedSwapRoutedAlphabet_order (ctx : QuantumContext Qubit)
    (H : CMatrix FourLabel FourLabel)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 = j.1 → H i j = 0)
    (hg : signedSwapLetter ∈ ctx.G)
    (W : FourMatrix) (hW : W ∈ ctx.G) (hAlphabet : W ∈ signedSwapRoutedAlphabet ctx) :
    PermutesPhysicalOrder W := by
  have forward (V : FourMatrix) (hV : V ∈ ctx.G)
      (h : V = signedSwapLetter ∨ V = sharedTemporalOp ctx.LA ctx.LB ∨
        ∃ (π : Equiv.Perm FourLabel) (U : FourLabel → QMatrix),
          (∀ k, (U k)ᴴ * U k = 1 ∧ U k * (U k)ᴴ = 1) ∧
          V = localLiftB (routedSiteBGate π U)) : PermutesPhysicalOrder V := by
    rcases h with rfl | rfl | ⟨π,U,hU,rfl⟩
    · exact signedSwapLetter_permutesPhysicalOrder
    · exact clock_permutesPhysicalOrder ctx
    · exact signedSwapLetter_partner_permutesPhysicalOrder ctx H hKer hCross hg π U hU hV
  rcases hAlphabet with h | h
  · exact forward W hW h
  · simpa only [Matrix.conjTranspose_conjTranspose] using
      permutesPhysicalOrder_adj (forward Wᴴ (ctx.hG_adj _ hW) h)

/-- Under the pure cross-order kernel, every admitted word in the
signed-swap/routed alphabet transports physical orders as blocks. -/
theorem signedSwapRoutedWord_permutesPhysicalOrder (ctx : QuantumContext Qubit)
    (H : CMatrix FourLabel FourLabel)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 = j.1 → H i j = 0)
    (hg : signedSwapLetter ∈ ctx.G)
    (word : List FourMatrix)
    (hWord : ∀ W ∈ word, W ∈ ctx.G ∧ W ∈ signedSwapRoutedAlphabet ctx) :
    PermutesPhysicalOrder word.prod := by
  induction word with
  | nil => exact permutesPhysicalOrder_one
  | cons W rest ih =>
    have hW := hWord W List.mem_cons_self
    exact permutesPhysicalOrder_mul
      (signedSwapRoutedAlphabet_order ctx H hKer hCross hg W hW.1 hW.2)
      (ih fun V hv => hWord V (List.mem_cons_of_mem W hv))

private theorem order_diagonal_pullback (W : FourMatrix) (hUnit : Wᴴ * W = 1)
    (π : Equiv.Perm Qubit) (hπ : ∀ i j, W i j ≠ 0 → i.2.1 = π j.2.1) (f : Qubit → ℂ) :
    Wᴴ * Matrix.diagonal (fun i : Whole FourLabel => f i.2.1) * W =
      Matrix.diagonal (fun i : Whole FourLabel => f (π i.2.1)) := by
  let P : FourMatrix := Matrix.diagonal (fun i : Whole FourLabel => f i.2.1)
  let Q : FourMatrix := Matrix.diagonal (fun i : Whole FourLabel => f (π i.2.1))
  have he : P * W = W * Q := by
    ext i j
    change (Matrix.diagonal (fun i : Whole FourLabel => f i.2.1) * W) i j =
      (W * Matrix.diagonal (fun i : Whole FourLabel => f (π i.2.1))) i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hz : W i j = 0
    · simp [hz]
    · simp [hπ i j hz,mul_comm]
  change Wᴴ * P * W = Q
  rw [Matrix.mul_assoc,he,← Matrix.mul_assoc,hUnit,Matrix.one_mul]

/-- A reached circuit with whole-order transport has the diagonal-B1
shadow by the native order-preserving collapse. -/
theorem isDiagonalB1_of_permutesPhysicalOrder (ctx : QuantumContext Qubit)
    (hT : PermutesPhysicalOrder ctx.T) : IsDiagonalB1 ctx := by
  obtain ⟨π,hπ⟩ := hT
  let S : Finset FourLabel := Finset.univ.filter (fun i : FourLabel => i.1 = π 0)
  apply orderPreserving_implies_diagonalB1 ctx S
  have he (a : Qubit) : (π a = π 0) ↔ a = 0 := π.injective.eq_iff
  convert order_diagonal_pullback ctx.T (ctx.hG_unit _ ctx.hT_mem).1 π hπ
    (fun a => if a = π 0 then 1 else 0) using 1
  · congr 2
    ext ⟨p,i⟩ ⟨q,j⟩
    by_cases e : i = j <;> by_cases ep : p = q <;>
      simp [diagProj,S,Matrix.kroneckerMap_apply,e,ep]
  · ext ⟨p,i⟩ ⟨q,j⟩
    by_cases e : i = j <;> by_cases ep : p = q <;>
      simp [orderProj,Matrix.kroneckerMap_apply,he,e,ep]

/-- Whole-order transport excludes the literal reached parity comparison
on the original matter density, even when that density is singular. -/
theorem permutesPhysicalOrder_excludes_reached_parity (ctx : QuantumContext Qubit)
    (hT : PermutesPhysicalOrder ctx.T) (K : CMatrix Path Path) (ε : ℂ) :
    reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix FourLabel FourLabel)) ≠
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal
        (fun i : FourLabel => ε * (if i.1 = i.2 then 1 else -1)) := by
  obtain ⟨π,hπ⟩ := hT
  intro h
  have hJ : reachedOrderReflection ctx =
      Matrix.diagonal (fun i : Whole FourLabel => if π i.2.1 = 0 then (1 : ℂ) else -1) :=
    order_diagonal_pullback ctx.T (ctx.hG_unit _ ctx.hT_mem).1 π hπ
      (fun a => if a = 0 then 1 else -1)
  have hZero : ctx.ω.matrix = 0 := by
    ext p q
    have h0 := congrFun (congrFun h (p,(0,0))) (q,(0,0))
    have h1 := congrFun (congrFun h (p,(0,1))) (q,(0,1))
    rw [hJ] at h0 h1
    change ctx.ω.matrix p q = 0
    by_cases e : π 0 = 0
    · simp [Matrix.diagonal_mul,Matrix.kroneckerMap_apply,e] at h0 h1
      linear_combination (h0 + h1) / 2
    · simp [Matrix.diagonal_mul,Matrix.kroneckerMap_apply,e] at h0 h1
      linear_combination (h1 - h0) / 2
  have ht := ctx.ω.trace_one
  rw [hZero,Matrix.trace_zero] at ht
  exact zero_ne_one ht

/-- The signed-swap/routed alphabet reduces to diagonal B1 at arbitrary
depth and excludes the literal reached parity comparison. -/
theorem signedSwapRoutedWord_diagonal_and_no_parity (ctx : QuantumContext Qubit)
    (H : CMatrix FourLabel FourLabel)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 = j.1 → H i j = 0)
    (hg : signedSwapLetter ∈ ctx.G)
    (word : List FourMatrix)
    (hWord : ∀ W ∈ word, W ∈ ctx.G ∧ W ∈ signedSwapRoutedAlphabet ctx)
    (hT : ctx.T = word.prod) :
    IsDiagonalB1 ctx ∧ ∀ (K : CMatrix Path Path) (ε : ℂ),
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix FourLabel FourLabel)) ≠
        (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal
          (fun i : FourLabel => ε * (if i.1 = i.2 then 1 else -1)) := by
  have h : PermutesPhysicalOrder ctx.T := hT ▸
    signedSwapRoutedWord_permutesPhysicalOrder ctx H hKer hCross hg word hWord
  exact ⟨isDiagonalB1_of_permutesPhysicalOrder ctx h,permutesPhysicalOrder_excludes_reached_parity ctx h⟩




/-- The whole-word return applied to the native chronological list
of local letters. -/
theorem signedSwapRoutedLocalWord_diagonal_and_no_parity (ctx : QuantumContext Qubit)
    (H : CMatrix FourLabel FourLabel)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 = j.1 → H i j = 0)
    (hg : signedSwapLetter ∈ ctx.G)
    (word : List (LocalLetter Qubit))
    (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G ∧ l.toMatrix ∈ signedSwapRoutedAlphabet ctx)
    (hT : ctx.T = localCircuit word) :
    IsDiagonalB1 ctx ∧ ∀ (K : CMatrix Path Path) (ε : ℂ),
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix FourLabel FourLabel)) ≠
        (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal
          (fun i : FourLabel => ε * (if i.1 = i.2 then 1 else -1)) := by
  have hList (l : List (LocalLetter Qubit)) : (l.reverse.map LocalLetter.toMatrix).prod =
      localCircuit l := by
    induction l with
    | nil => rfl
    | cons t rest ih =>
      rw [List.reverse_cons,List.map_append,List.prod_append,ih]
      simp [localCircuit]
  refine signedSwapRoutedWord_diagonal_and_no_parity ctx H hKer hCross hg
    (word.reverse.map LocalLetter.toMatrix) ?_ (hT.trans (hList word).symm)
  intro W hW
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hW
  exact hWord l (List.mem_reverse.mp hl)

private def weightedSwapRotation (u : Qubit) : QMatrix :=
  if u = 0 then !![3/5, -4/5; 4/5, 3/5] else !![-4/5, -3/5; 3/5, -4/5]

private def weightedSwap (p q : Qubit × FourLabel) : ℂ :=
  if p.1 = q.2.2 ∧ p.2.1 = q.1 then
    if q.2.2 = 0 then (1 : QMatrix) p.2.2 q.2.1
    else weightedSwapRotation q.1 p.2.2 q.2.1
  else 0

/-- The unequal-weight unitary control in the same four-label basis. -/
def weightedSwapLetter : FourMatrix := localLiftA weightedSwap

private theorem weightedSwapLetter_block (k : FourLabel) (a b : Qubit) :
    matterBlock weightedSwapLetter k (a,b) =
      (if b = 0 then (1 : QMatrix) k.2 a else weightedSwapRotation k.1 k.2 a) •
        (qubitUnit b k.1 ⊗ₖ (1 : QMatrix)) := by
  ext ⟨p,q⟩ ⟨r,s⟩
  by_cases hp : p = b <;> by_cases hr : k.1 = r <;> by_cases hq : q = s <;>
    simp [weightedSwapLetter, weightedSwap, matterBlock, qubitUnit, Matrix.single_apply,
      Matrix.kroneckerMap_apply,Matrix.one_apply,hp,hr,hq,eq_comm]
  exact fun he => (hp he.symm).elim

private theorem weightedSwapLetter_readout (ω : CMatrix Path Path) (a c : Qubit) :
    nativeMatterReadout weightedSwapLetter ω (Matrix.single (a,0) (c,1) 1) =
      qubitUnit 0 1 ⊗ₖ
        (star (weightedSwapRotation 0 a c) • siteBSlice ω 0 0 +
          star (weightedSwapRotation 1 a c) • siteBSlice ω 1 1) := by
  rw [nativeMatterReadout_single, Fintype.sum_prod_type]
  simp_rw [weightedSwapLetter_block]
  simp only [if_true, if_neg (by decide : (1 : Qubit) ≠ 0)]
  have he (u : Qubit) :
      (∑ r : Qubit, ((1 : QMatrix) r a • (qubitUnit 0 u ⊗ₖ (1 : QMatrix))) * ω *
        (weightedSwapRotation u r c • (qubitUnit 1 u ⊗ₖ (1 : QMatrix)))ᴴ) =
      qubitUnit 0 1 ⊗ₖ (star (weightedSwapRotation u a c) • siteBSlice ω u u) := by
    rw [Finset.sum_eq_single a]
    · have hs := siteB_slice_sandwich ω 1 1 u
      simp only [Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one] at hs
      rw [Matrix.one_apply_eq,one_smul,Matrix.conjTranspose_smul,Matrix.mul_smul,hs,
        Matrix.kronecker_smul]
    · intro r _ hr
      rw [Matrix.one_apply_ne hr,zero_smul,Matrix.zero_mul,Matrix.zero_mul]
    · simp
  simp_rw [he]
  rw [Fin.sum_univ_two, Matrix.kronecker_add]

private theorem nativeMatterReadout_adjoint_four (W : FourMatrix) (ω : CMatrix Path Path)
    (hω : ω.IsHermitian) (X : CMatrix FourLabel FourLabel) :
    nativeMatterReadout W ω Xᴴ = (nativeMatterReadout W ω X)ᴴ := by
  let Y := W * (ω ⊗ₖ X) * Wᴴ
  have he : Yᴴ = W * (ω ⊗ₖ Xᴴ) * Wᴴ := by
    simp only [Y,Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_conjTranspose,hω.eq,Matrix.mul_assoc]
  change partialTraceRight (W * (ω ⊗ₖ Xᴴ) * Wᴴ) = (partialTraceRight Y)ᴴ
  rw [← he]
  ext i j
  simp [partialTraceRight, Matrix.conjTranspose_apply, star_sum]

open private nativeMatterReadoutLinear from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents

/-- The unequal-weight control cannot be admitted in any four-label
pure cross-order Strict-B2 presentation. The within-order test fixes
the slice ratio. Forward and reverse cross-order tests then return
independent active matrix units with nonzero coefficients. -/
theorem weightedSwapLetter_not_mem_of_cross_kernel (ctx : QuantumContext Qubit)
    (H : CMatrix FourLabel FourLabel) (hH : H.IsHermitian)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 = j.1 → H i j = 0) :
    weightedSwapLetter ∉ ctx.G := by
  intro hg
  let F := nativeMatterReadoutLinear weightedSwapLetter ctx.ω.matrix
  let S₀ := siteBSlice ctx.ω.matrix 0 0
  let S₁ := siteBSlice ctx.ω.matrix 1 1
  let R := (-4/5 : ℂ) • S₀ + (-3/5 : ℂ) • S₁
  let X : CMatrix FourLabel FourLabel := Matrix.single (0,0) (1,1) 1
  have hSame := (ctx.hAnn _ hg _ (same_order_unit_mem ctx H hKer hCross 0)).1
  change nativeMatterReadout weightedSwapLetter ctx.ω.matrix
    (Matrix.single (0,0) (0,1) 1) = 0 at hSame
  rw [weightedSwapLetter_readout] at hSame
  have hRatio : (3/5 : ℂ) • S₀ + (-4/5 : ℂ) • S₁ = 0 := by
    ext i j
    have he := congrFun (congrFun hSame (0,i)) (1,j)
    norm_num [weightedSwapRotation,Matrix.kroneckerMap_apply,qubitUnit,S₀,S₁,
      Matrix.single_apply] at he
    change (3/5 : ℂ) * S₀ i j + (-4/5 : ℂ) * S₁ i j = 0
    linear_combination he
  have hR : R ≠ 0 := by
    intro hz
    have h1 := congrArg Matrix.trace hRatio
    have h2 := congrArg Matrix.trace hz
    have h3 := trace_siteB_marginal ctx.ω.matrix
    rw [siteB_marginal_sum,ctx.ω.trace_one] at h3
    change (S₀ + S₁).trace = 1 at h3
    simp only [R,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_zero,smul_eq_mul] at h1 h2 h3
    have hbad : (1 : ℂ) = 0 := by linear_combination -h3 - (h1 / 5) - (7 * h2 / 5)
    exact one_ne_zero hbad
  have hForward : F X = qubitUnit 0 1 ⊗ₖ R := by
    change nativeMatterReadout weightedSwapLetter ctx.ω.matrix
      (Matrix.single (0,0) (1,1) 1) = _
    rw [weightedSwapLetter_readout]
    norm_num [weightedSwapRotation,R,S₀,S₁]
  have hReverse : F Xᴴ = qubitUnit 1 0 ⊗ₖ Rᴴ := by
    have he := nativeMatterReadout_adjoint_four weightedSwapLetter ctx.ω.matrix
      ctx.ω.positive.isHermitian X
    change F Xᴴ = (F X)ᴴ at he
    rw [he,hForward,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_single,star_one]
  let x := H (1,1) (0,0)
  let y := H (0,0) (1,1)
  have hX (i : FourLabel) : X i i = 0 := by
    simp [X,Matrix.single_apply]
    intro e
    simp [← e]
  have hX' (i : FourLabel) : Xᴴ i i = 0 := by simp [Matrix.conjTranspose_apply,hX]
  have hx : (H * X).trace = x := by
    rw [Matrix.trace_mul_comm]
    simp [X,x,Matrix.trace_single_mul]
  have hy : (H * Xᴴ).trace = y := by
    rw [Matrix.trace_mul_comm]
    simp [X,y,Matrix.trace_single_mul]
  have hY : InQuantumShadowKernel ctx.ω.matrix ctx.T (y • X - x • Xᴴ) := by
    apply (hKer _).mpr
    constructor
    · intro i
      simp [hX]
    · rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,Matrix.trace_sub,
        Matrix.trace_smul,Matrix.trace_smul,hx,hy]
      simp [mul_comm]
  have hzero := (ctx.hAnn _ hg _ hY).1
  change F (y • X - x • Xᴴ) = 0 at hzero
  rw [map_sub,map_smul,map_smul,hForward,hReverse] at hzero
  have hz : y • R = 0 := by
    ext i j
    have he := congrFun (congrFun hzero (0,i)) (1,j)
    simpa [Matrix.kroneckerMap_apply,qubitUnit,Matrix.single_apply] using he
  have hY0 : y = 0 := (smul_eq_zero.mp hz).resolve_right hR
  have hH0 := congrFun (congrFun hH.eq ((1,1) : FourLabel)) (0,0)
  have hX0 : x = 0 := by simpa [x,← hH0,Matrix.conjTranspose_apply,← show H (0,0) (1,1) = y from rfl,hY0]
  have hKerX := (hKer X).mpr ⟨hX,hx.trans hX0⟩
  have hAnn := (ctx.hAnn _ hg _ hKerX).1
  change F X = 0 at hAnn
  rw [hForward] at hAnn
  apply hR
  ext i j
  have he := congrFun (congrFun hAnn (0,i)) (1,j)
  simpa [Matrix.kroneckerMap_apply,qubitUnit,Matrix.single_apply] using he


private def signedSwapWholeIndex (i : Whole FourLabel) : Whole FourLabel :=
  ((i.2.2,i.1.2),(i.2.1,i.1.1))

private def signedSwapWholeSign (i : Whole FourLabel) : ℂ :=
  signedSwapSign (i.1.1,i.2.1,i.2.2)

private theorem signedSwapWholeIndex_involutive : Function.Involutive signedSwapWholeIndex :=
  fun ⟨⟨_,_⟩,⟨_,_⟩⟩ => rfl

private theorem signedSwapWholeSign_swap (i : Whole FourLabel) :
    signedSwapWholeSign (signedSwapWholeIndex i) = signedSwapWholeSign i := by
  simp [signedSwapWholeSign,signedSwapSign,signedSwapWholeIndex,and_comm]

private theorem signedSwapLetter_entry (i j : Whole FourLabel) :
    signedSwapLetter i j =
      if i = signedSwapWholeIndex j then signedSwapWholeSign j else 0 := by
  rcases i with ⟨⟨u,v⟩,⟨a,b⟩⟩
  rcases j with ⟨⟨x,y⟩,⟨c,d⟩⟩
  by_cases h : v = y <;>
    simp [signedSwapLetter,signedSwap,signedSwapIndex,signedSwapWholeIndex,signedSwapWholeSign,h]

private theorem signedSwap_sandwich_entry (W : FourMatrix) (i j : Whole FourLabel) :
    (signedSwapLetter * W * signedSwapLetter) i j =
      signedSwapWholeSign i * W (signedSwapWholeIndex i) (signedSwapWholeIndex j) *
        signedSwapWholeSign j := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (signedSwapWholeIndex j)]
  · rw [signedSwapLetter_entry,if_pos rfl,Matrix.mul_apply,
      Finset.sum_eq_single (signedSwapWholeIndex i)]
    · rw [signedSwapLetter_entry,if_pos (signedSwapWholeIndex_involutive i).symm,
        signedSwapWholeSign_swap]
    · intro k _ hk
      have hn : i ≠ signedSwapWholeIndex k := fun e =>
        hk (signedSwapWholeIndex_involutive.injective e.symm)
      rw [signedSwapLetter_entry,if_neg hn,zero_mul]
    · simp
  · intro k _ hk
    rw [signedSwapLetter_entry,if_neg hk,mul_zero]
  · simp

private def clockSwapBusCoefficient (L : QMatrix) (a k b u : Qubit) : ℂ :=
  signedSwapSign (u,a,k) * L k b * signedSwapSign (u,a,b)

private theorem signedSwap_clock_sandwich_block (ctx : QuantumContext Qubit)
    (k : FourLabel) (a b : Qubit) :
    matterBlock (signedSwapLetter * sharedTemporalOp ctx.LA ctx.LB * signedSwapLetter) k (a,b) =
      if k.1 = a then
        Matrix.diagonal (fun u => clockSwapBusCoefficient (ctx.LA a) a k.2 b u) ⊗ₖ ctx.LB a
      else 0 := by
  ext ⟨u,v⟩ ⟨x,y⟩
  change ((signedSwapLetter * sharedTemporalOp (B := Qubit) ctx.LA ctx.LB * signedSwapLetter)
    : FourMatrix) ((u,v),k) ((x,y),(a,b)) = _
  rw [signedSwap_sandwich_entry, sharedTemporalOp_entry]
  by_cases hk : k.1 = a <;> by_cases hux : u = x <;>
    simp [signedSwapWholeIndex,signedSwapWholeSign,clockSwapBusCoefficient, hk,hux,
      Matrix.kroneckerMap_apply]; ring

private theorem siteBSlice_trace (ω : CMatrix Path Path) (u v : Qubit) :
    (siteBSlice ω u v).trace = partialTraceRight ω u v := rfl

private theorem partialTraceRight_kronecker_conj_right_unit (A B C : QMatrix)
    (hB : Bᴴ * B = 1) (ω : CMatrix Path Path) :
    partialTraceRight ((A ⊗ₖ B) * ω * (C ⊗ₖ B)ᴴ) =
      A * partialTraceRight ω * Cᴴ := by
  ext u v
  change (siteBSlice ((A ⊗ₖ B) * ω * (C ⊗ₖ B)ᴴ) u v).trace = _
  rw [Matrix.conjTranspose_kronecker,siteB_slice_temporal_action,siteBSlice_spectator]
  simp only [siteBSlice_active,Matrix.trace_sum,Matrix.trace_smul,
    trace_unitary_conj _ _ hB,siteBSlice_trace,smul_eq_mul,Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- A mixing Site-A clock and a nonzero Site-A coherence exclude the
signed swap regardless of its Site-B partners. The forbidden readout
is a same-order probe along the admitted word g * D * g. -/
theorem signedSwapLetter_not_mem_of_mixing_clock (ctx : QuantumContext Qubit)
    (H : CMatrix FourLabel FourLabel)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 = j.1 → H i j = 0) (a : Qubit)
    (hCoh : partialTraceRight ctx.ω.matrix 0 1 ≠ 0)
    (hMix : ctx.LA a 0 0 * star (ctx.LA a 0 1) ≠ 0) :
    signedSwapLetter ∉ ctx.G := by
  intro hg
  let W := signedSwapLetter * sharedTemporalOp ctx.LA ctx.LB * signedSwapLetter
  have hW : W ∈ ctx.G := ctx.hG_mul _ (ctx.hG_mul _ hg _ ctx.hD_mem) _ hg
  let L := ctx.LA a
  let σ := partialTraceRight ctx.ω.matrix
  let c (k b u : Qubit) := clockSwapBusCoefficient L a k b u
  have hAnn := (ctx.hAnn _ hW _ (same_order_unit_mem ctx H hKer hCross a)).1
  change nativeMatterReadout W ctx.ω.matrix (Matrix.single (a,0) (a,1) 1) = 0 at hAnn
  rw [nativeMatterReadout_single,Fintype.sum_prod_type] at hAnn
  simp_rw [show W = signedSwapLetter * sharedTemporalOp ctx.LA ctx.LB * signedSwapLetter from rfl,
    signedSwap_clock_sandwich_block] at hAnn
  rw [Finset.sum_eq_single a] at hAnn
  · let F (k : Qubit) := (Matrix.diagonal (c k 0) ⊗ₖ ctx.LB a) * ctx.ω.matrix *
        (Matrix.diagonal (c k 1) ⊗ₖ ctx.LB a)ᴴ
    have hRead : (∑ k : Qubit, F k) = 0 := by
      simpa only [if_pos rfl] using hAnn
    have ht : partialTraceRight (∑ k : Qubit, F k) 0 1 =
        partialTraceRight (0 : CMatrix Path Path) 0 1 :=
      congrArg (fun Y : CMatrix Path Path => partialTraceRight Y 0 1) hRead
    have hRightSum : partialTraceRight (∑ k : Qubit, F k) 0 1 =
        ∑ k : Qubit, partialTraceRight (F k) 0 1 := by
      simp only [partialTraceRight,Matrix.sum_apply]
      exact Finset.sum_comm
    rw [hRightSum] at ht
    have hTrace : (∑ k : Qubit, partialTraceRight (F k) 0 1) = 0 := by
      simpa only [partialTraceRight,Matrix.zero_apply,Finset.sum_const_zero] using ht
    have hTerm (k : Qubit) :
        partialTraceRight (F k) 0 1 = c k 0 0 * σ 0 1 * star (c k 1 1) := by
      change partialTraceRight ((Matrix.diagonal (c k 0) ⊗ₖ ctx.LB a) * ctx.ω.matrix *
        (Matrix.diagonal (c k 1) ⊗ₖ ctx.LB a)ᴴ) 0 1 = _
      rw [partialTraceRight_kronecker_conj_right_unit _ _ _ (ctx.hLB_unit a).1,
        Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul]
      rfl
    simp_rw [hTerm] at hTrace
    simp [Fin.sum_univ_two, c, clockSwapBusCoefficient, signedSwapSign] at hTrace
    have hz : L 1 0 * star (L 1 1) = -(L 0 0 * star (L 0 1)) := by
      have he := congrFun (congrFun (ctx.hLA_unit a).1 (1 : Qubit)) (0 : Qubit)
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide : (1 : Qubit) ≠ 0),
        Matrix.conjTranspose_apply] at he
      change star (L 0 1) * L 0 0 + star (L 1 1) * L 1 0 = 0 at he
      linear_combination he
    have hZero : L 0 0 * star (L 0 1) * σ 0 1 = 0 := by
      change L 1 0 * σ 0 1 * star (L 1 1) + -(L 0 0 * σ 0 1 * star (L 0 1)) = 0 at hTrace
      linear_combination -(hTrace - hz * σ 0 1) / 2
    exact (mul_ne_zero hMix hCoh) hZero
  · intro b _ hb
    simp [hb]
  · simp


/-- With a nonscalar active reduced state, every mixing Site-A clock
already excludes the signed swap before any choice of Site-B partner. -/
theorem signedSwapLetter_not_mem_of_nonscalar_marginal_and_mixing_clock
    (ctx : QuantumContext Qubit) (H : CMatrix FourLabel FourLabel)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 = j.1 → H i j = 0) (a : Qubit)
    (hNS : ∀ z : ℂ, partialTraceRight ctx.ω.matrix ≠ z • (1 : QMatrix))
    (hMix : ctx.LA a 0 0 * star (ctx.LA a 0 1) ≠ 0) :
    signedSwapLetter ∉ ctx.G := by
  intro hg
  apply signedSwapLetter_not_mem_of_mixing_clock ctx H hKer hCross a ?_ hMix hg
  let σ := partialTraceRight ctx.ω.matrix
  intro h01
  change σ 0 1 = 0 at h01
  have hH := (partialTraceRight_positive ctx.ω.matrix ctx.ω.positive).isHermitian
  have he := congrFun (congrFun hH.eq (1 : Qubit)) (0 : Qubit)
  have h10 : σ 1 0 = 0 := by
    change star (σ 0 1) = σ 1 0 at he
    rw [h01,star_zero] at he
    exact he.symm
  have hBal : siteBSlice ctx.ω.matrix 0 0 = siteBSlice ctx.ω.matrix 1 1 := by
    simpa only [clockedMatter,pow_zero,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
      using signedSwapLetter_forces_clocked_balance ctx H hKer hCross hg a 0
  have hD : σ 0 0 = σ 1 1 := congrArg Matrix.trace hBal
  apply hNS (σ 0 0)
  change σ = σ 0 0 • (1 : QMatrix)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h01,h10,hD]


/-!
## Exact joint orbit tests

The calculation used the full 16 by 16 carrier in matter-major order
with labels 00, 01, 10, 11. Seeds were the four label projections
tensored with the matter identity and a Hermitian basis of the full
matter algebra tensored with the label identity. For each independent
matrix, the queue inserted its Heisenberg conjugates by the two lifted
gates and the shared clock, in both adjoint orientations. Incremental
elimination used SymPy 1.14.0 over Gaussian rationals. A closed queue
certifies the all-word span because every basis element has been
propagated by every generator. Compression takes the matter trace
after right multiplication by the preparation tensored with identity.

The first six sources used the frames and preparations recorded in the
Round 1 controls. Three further sources used the generic clocks and
Site-A densities with diagonal (1/2,1/2), (1/2,1/2), (4/7,3/7),
respectively. The upper off-diagonal entries were i/7, i/2, i/7.
The last two sources used the first two of these densities and
aligned Site-A clock frames I and the exchanged columns of I.
All eleven profiles had nonzero reduced-marginal commutators with
the relative clock at both sites.

The finite search used six Site-A gates and sixteen Site-B gates
per profile. Site A used the signed swap, the weighted swap, and
Givens rotations at qubit-major indices (0,1), (0,3), (1,6),
(2,4) with cosine 3/5, sine 4/5 and lower off-diagonal phase i.
Site B used the signed swap and the following controls, with active
bit u and mediator label (a,b).

* Change order by u*b. Change order by b with phase (-1)^(u*b).
* Flip u by a. Flip u by a and change b by u*a.
* Multiply the Givens rotations at (0,7) and (2,4) with
  cosine/sine 3/5,4/5 and 5/13,12/13, with phases 1 and i.
* Use the two cosine/sine pairs for each rotation on the input
  active-1 arm at labels (0,1), (0,3), (1,2), (0,2), (1,3),
  with phase 1 when the first label is zero and i otherwise.

Of 1056 triples, 1054 have an exact forbidden minor or a cross-sector
leak. Those exclusions used early termination since the violating
observables remain in the stabilized span. The two survivors were
the aligned controls with the signed swap and the active flip
controlled by order. Both stabilized at joint dimension 56 and
compressed dimension 4. Their letters preserve order, so every
terminal word fails the strict parity comparison.

For the routing formula (u,a,b) maps to (u,a xor b,b)
with phase (-1)^(u*b), complete stabilization gave the following
(joint dimension, compressed dimension). The same partner was used
in both columns.

| Source and clocks | Signed swap | Weighted swap |
| --- | --- | --- |
| Mixed-mixed generic | (256,16) | (256,16) |
| Type I generic | (256,16) | (256,16) |
| Mixed-mixed involutions | (255,16) | (256,16) |
| Type I involutions | (255,16) | (256,16) |
| Classical-classical involutions | (255,16) | (256,16) |
| Nonorthogonal Type II involutions | (255,16) | (256,16) |

For the weighted source with diagonal (4/7,3/7), the permitted
oriented positions (00,11) and (11,00) have rows (-3/7,-3/7)
and (-3i/7,3i/7) for the real and imaginary Hermitian matter
flip probes of Site A, tensored with the Site-B zero-bit projector. This gives
the forbidden minor -18i/49 even when the within-order cancellation
holds. The weighted swap exclusion above proves the obstruction
without restricting the source to this control.

A three-letter control uses the aligned Site-A frames and balanced
mixed or pure Site-A density above, with Site B prepared in
diag(3/5,2/5) and with the original generic Site-B clocks. The
second gate is the Site-B controlled sign (-1)^(u*b), with no label
movement. The pair orbits (g,h), (g,D), (h,D) stabilize at
(41,4), (56,4), (57,4). The full orbit stabilizes at (94,8).
The word h*g*D gives the forbidden (00,01) entry
11424/371293 - 144i/2197 for the Hermitian 00-to-11 matter
probe. Comparing the words h*g*D and h*g*Dᴴ also gives the
minor -6580224i/815730721 on the two orientations of this entry.

The reached comparison was checked separately on eleven fixed
short chronological words from each of the signed swap, weighted
swap and first Givens Site-A cases against the parity routing and
order-controlled flip Site-B partners. If the weighted comparison
held, the partial transpose was tested on the six normalized
two-label equal real superpositions by shifting by 11/1000 and
taking the exact determinant. No tested comparison-compatible
output crossed the threshold. The exhaustive conclusions concern
the stabilized orbits for the specified controls and the proved
routed-alphabet branch.
-/

end JointSignedSwap

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1Mixed
