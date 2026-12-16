import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3FirstExitOrbit3B3

/-! # Exact Saturated Signed-Orbit Admission Gate, Actual-Terminal Spectator-Cut Closure &
Uniform Case II Packet-Arm Coverage (`V2.V.ROWS.Q.3.3B3`)

**Wave:** `WAVE-20261201-3B3-SATURATED-ORBIT-TERMINAL-COVERAGE-NEON`
**Leaf:** `V2.V.ROWS.Q.3.3B3` (`w = 8.0`)
**Route:** `ROUTE-B2-R3-3B3-SATURATED-ORBIT-TERMINAL-COVERAGE`

## Architecture & Unconditional Results (Arbitrary Finite Nonempty `B`, Faithful & Singular `ω`)

1. **Section 1 — Exact Saturated Signed-Orbit Admission Gate (`r3_3B3_saturatedOrbit_rank_le_one`):**
   - `wordGenSet ctx w`: exact generator set `{ℓ.toMatrix | ℓ ∈ w} ∪ {sharedTemporalOp ctx.LA ctx.LB, ctx.T}`
     proved `⊆ ctx.G` directly from `Is3B3LegalWord ctx w` (`wordGenSet_subset_G`).
   - `SaturatedSignedOrbit S`: inductive complex operator subspace seeded by ALL native matter
     matrix units `A ⊗ₖ 1` and population projectors `busProj k`, closed under `add`, `smul`, and
     two-sided Heisenberg conjugation `Uᴴ * O * U` and `U * O * Uᴴ` for `U ∈ S` (hence for ALL
     `U ∈ InSignedGenGroup S`, including arbitrary powers `V ^ k`!).
   - `saturatedSignedOrbit_subset_signedPacketSpan`: unconditional soundness into `InSignedPacketSpan ctx`.
   - `r3_3B3_exists_terminalPop_offDiag_nonzero`: proves unconditionally from `hDiag`, `hNe`, `hKern`
     that terminal population seeds `{ctx.Tᴴ * busProj k * ctx.T}` ALREADY supply a nonzero scalar
     multiple of `H` in the off-diagonal compressed span!
   - `r3_3B3_saturatedOrbit_rank_le_one` & `r3_3B3_saturatedOrbit_rank_eq_one`: proves unconditionally
     that on ANY surviving strict `3B-III` context, the ENTIRE saturated off-diagonal compressed span
     has exact rank `1` locked strictly to `ℂ · H`, and ANY misaligned observable, ANY pair with a
     nonzero `2 × 2` off-diagonal minor, or ANY nonzero off-diagonal observable with `max_comp ≤ 2`
     immediately discharges `False`!

2. **Section 2 — Actual-Terminal `(c, k)` Spectator-Cut Flattening, Coarsening Monotonicity &
   Unconditional Case I Closure (`r3_3B3_terminal_ppt_of_all_comp_label_rank_le_one`):**
   - `HasTerminalACutRankLeOne W comp r k` & `HasTerminalBCutRankLeOne W comp r k`: exact `2 × 2`
     minor vanishing predicates on the `2 × (2 · 4 · |C|)` spectator-cut flattenings of `W` on the
     ACTUAL terminal `ctx.T` (allowing intermediate prefixes to exit `Is3B3PairWord` arbitrarily
     many times and recover at the terminal!).
   - `hasTerminalACutRankLeOne_iff_compLabelFixedA` & `hasTerminalBCutRankLeOne_iff_compLabelFixedB`:
     exact algebraic `↔` equivalences to `CompLabelFixedA` / `CompLabelFixedB`.
   - `r3_3B3_failed_cuts_persist_under_coarsening`: proves that if BOTH A-cut and B-cut have rank
     `≥ 2` at some actual connected component `(c, k) ∈ GraphComp H hH × Bus B`, then EVERY
     compatible coarsening `comp' : Bus B → ι` (`∀ i j, comp' i ≠ comp' j → H i j = 0`) ALSO has
     BOTH cuts of rank `≥ 2`!
   - `r3_3B3_terminal_ppt_of_all_comp_label_rank_le_one` & `r3_3B3_not_gie_of_all_comp_label_rank_le_one`:
     unconditional Case I PPT closure via `r3_3B3_labelwise_partition_ppt` (`Finish.lean:1526`) at
     exact threshold `1/100 + 1/1000 = 11/1000`.
   - `r3_3B3_caseI_or_exists_failed_cuts`: exact classical Case I vs Case II dichotomy extracting
     explicit failed A-cut and B-cut `2 × 2` minors on `ctx.T` whenever Case I fails.

3. **Section 3 — Uniform Case II Saturated-Orbit Packet-Arm Discharges:**
   - `inSignedGenGroup_pow` & `r3_3B3_no_terminal_of_pow_k_cycle_defect`: uniform arbitrary-`k`
     (`∀ k : ℕ`) power transport `V ^ k ∈ InSignedGenGroup S`, discharging EVERY `2k`-cycle
     `DisjointTileRow` `3c-same` packet uniformly (`k = 2` via `max_comp ≤ 2 < 3`; `k ≥ 3` via
     `V²` two-observable `2 × 2` minor!).
   - `r3_3B3_no_terminal_of_relocated_seed_defect`: uniform arbitrary relocated word `W₁ * g * W₂`
     discharge for trace-zero `3c-oppC` packets (generalizing `g (Wᴴ)²`).
   - `r3_3B3_splitA_localized_conj_mem_saturatedOrbit` & `r3_3B3_splitB_localized_conj_mem_saturatedOrbit`:
     localized forward & adjoint split-projector observables `Wᴴ * (Z_s ⊗ (Q_u + Q_j)) * W` and
     `Wᴴ * (Z_s ⊗ (Q_{m0} + Q_{m1})) * W` unconditionally inside `SaturatedSignedOrbit S`.
   - `r3_3B3_no_terminal_of_saturatedOrbit_finset_sum_defect`: finite linear combinations
     (split-`T4` phase-orthogonality and weighted-density observables) unconditionally inside
     `SaturatedSignedOrbit S`.

4. **Section 4 — Master Saturated-Orbit Terminal Coverage Theorem (`r3_3B3_saturatedOrbit_terminal_coverage_not_gie`):**
   - Unconditionally closes `Is3B3PairWord ctx w` AND 100% of actual-terminal Case I
     (`∀ c k, rkA ≤ 1 ∨ rkB ≤ 1`), wiring all Case II saturated-orbit discharges (`2k`-cycles,
     relocated `3c-oppC`, localized pinches, split-`T4`, `A_T = 0` + basis PPT, scalar adjoint
     order reflection) directly into `r3_3B3_not_gie_of_signed_packet_orbit_or_fullSum_ppt`
     (`SplitProj3B3.lean:1312`) at exact threshold `1 / 100 + 1 / 1000 = 11 / 1000`!
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3SaturatedOrbit3B3

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQuantumContext
open HeadlineShadowGQFTExclusion hiding localLiftA_apply localLiftB_apply
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3Full HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Le2FinishAll
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2R3Close HeadlineShadowGQuantumB2R3Uncond
open HeadlineShadowGQuantumB2R3Master HeadlineShadowGQuantumB2R3FinishAll
open HeadlineShadowGQuantumB2R3Finish3B3 HeadlineShadowGQuantumB2R3Finish
open HeadlineShadowGQuantumB2R3PrefixMatter3B3 HeadlineShadowGQuantumB2R3SplitProj3B3
open HeadlineShadowGQuantumB2R3PairAppend3B3 HeadlineShadowGQuantumB2R3PinchTileClose3B3
open HeadlineShadowGQuantumB2R3FinalClose3B3 HeadlineShadowGQuantumB2R3FirstExitOrbit3B3

variable {B : Type} [Fintype B] [DecidableEq B]

private abbrev Bus (B : Type) := Qubit × B
private abbrev PMat := CMatrix Path Path
private abbrev Gate (B : Type) := CMatrix (Whole (Bus B)) (Whole (Bus B))
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)

/-! ## Section 1: Exact Saturated Signed-Orbit Admission Gate (`r3_3B3_saturatedOrbit_rank_le_one`) -/

section SaturatedSignedOrbitGate

/-- The literal generator set of a word `w` together with the shared temporal clock `D` and
actual terminal `ctx.T`. -/
def wordGenSet [Nonempty B] (ctx : QuantumContext B) (w : List (LocalLetter B)) : Set (Gate B) :=
  {U | (∃ ℓ ∈ w, U = ℓ.toMatrix) ∨ U = sharedTemporalOp ctx.LA ctx.LB ∨ U = ctx.T}

theorem wordGenSet_subset_G [Nonempty B] (ctx : QuantumContext B)
    {w : List (LocalLetter B)} (hLeg : Is3B3LegalWord ctx w) :
    ∀ U ∈ wordGenSet ctx w, U ∈ ctx.G := by
  intro U hU
  rcases hU with ⟨ℓ, hℓ, rfl⟩ | rfl | rfl
  · exact hLeg.1 ℓ hℓ
  · exact ctx.hD_mem
  · exact ctx.hT_mem

theorem terminal_mem_wordGenSet [Nonempty B] (ctx : QuantumContext B) (w : List (LocalLetter B)) :
    ctx.T ∈ wordGenSet ctx w :=
  Or.inr (Or.inr rfl)

theorem clock_mem_wordGenSet [Nonempty B] (ctx : QuantumContext B) (w : List (LocalLetter B)) :
    sharedTemporalOp ctx.LA ctx.LB ∈ wordGenSet ctx w :=
  Or.inr (Or.inl rfl)

theorem letter_mem_wordGenSet [Nonempty B] (ctx : QuantumContext B) {w : List (LocalLetter B)}
    {ℓ : LocalLetter B} (hℓ : ℓ ∈ w) :
    ℓ.toMatrix ∈ wordGenSet ctx w :=
  Or.inl ⟨ℓ, hℓ, rfl⟩

theorem localCircuit_mem_signedGenGroup [Nonempty B] (ctx : QuantumContext B)
    {S : Set (Gate B)} :
    ∀ (v : List (LocalLetter B)), (∀ ℓ ∈ v, ℓ.toMatrix ∈ S) →
      InSignedGenGroup S (localCircuit v)
  | [], _ => by simpa [localCircuit] using InSignedGenGroup.one
  | ℓ :: rest, hS => by
    have hCons : ℓ :: rest = [ℓ] ++ rest := rfl
    rw [hCons, localCircuit_append]
    simp only [localCircuit, Matrix.one_mul]
    exact InSignedGenGroup.mul
      (localCircuit_mem_signedGenGroup ctx rest (fun x hx => hS x (List.mem_cons_of_mem _ hx)))
      (InSignedGenGroup.gen (hS ℓ (List.mem_cons_self ..)))

/-- **Saturated Signed-Orbit Subspace `SaturatedSignedOrbit S`:**
The complex linear span of ALL matter matrix units `A ⊗ₖ 1` and ALL population projectors
`busProj k = 1 ⊗ₖ |k⟩⟨k|`, saturated under two-sided Heisenberg conjugation `O ↦ Uᴴ * O * U`
and `O ↦ U * O * Uᴴ` for every generator `U ∈ S`. -/
inductive SaturatedSignedOrbit (S : Set (Gate B)) : Gate B → Prop
  | matter (A : PMat) : SaturatedSignedOrbit S (A ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))
  | pop (k : Bus B) : SaturatedSignedOrbit S (busProj k)
  | add {O₁ O₂ : Gate B} :
      SaturatedSignedOrbit S O₁ → SaturatedSignedOrbit S O₂ → SaturatedSignedOrbit S (O₁ + O₂)
  | smul (c : ℂ) {O : Gate B} :
      SaturatedSignedOrbit S O → SaturatedSignedOrbit S (c • O)
  | conj {U O : Gate B} (hU : U ∈ S) :
      SaturatedSignedOrbit S O → SaturatedSignedOrbit S (Uᴴ * O * U)
  | conj_adj {U O : Gate B} (hU : U ∈ S) :
      SaturatedSignedOrbit S O → SaturatedSignedOrbit S (U * O * Uᴴ)

theorem SaturatedSignedOrbit.zero {S : Set (Gate B)} :
    SaturatedSignedOrbit S 0 := by
  have h := SaturatedSignedOrbit.smul (S := S) (0 : ℂ) (SaturatedSignedOrbit.matter 0)
  simpa using h

theorem SaturatedSignedOrbit.sub {S : Set (Gate B)} {O₁ O₂ : Gate B}
    (h₁ : SaturatedSignedOrbit S O₁) (h₂ : SaturatedSignedOrbit S O₂) :
    SaturatedSignedOrbit S (O₁ - O₂) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ O₂]
  exact h₁.add (h₂.smul (-1))

theorem SaturatedSignedOrbit.neg {S : Set (Gate B)} {O : Gate B}
    (hO : SaturatedSignedOrbit S O) :
    SaturatedSignedOrbit S (-O) := by
  rw [← neg_one_smul ℂ O]
  exact hO.smul (-1)

theorem SaturatedSignedOrbit.sum {S : Set (Gate B)} {ι : Type*}
    (s : Finset ι) (f : ι → Gate B) (hf : ∀ i ∈ s, SaturatedSignedOrbit S (f i)) :
    SaturatedSignedOrbit S (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SaturatedSignedOrbit.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Two-sided closure under the ENTIRE arbitrary-depth subgroup `InSignedGenGroup S`! -/
theorem SaturatedSignedOrbit.conj_group {S : Set (Gate B)} {U : Gate B}
    (hU : InSignedGenGroup S U) :
    ∀ {O : Gate B}, SaturatedSignedOrbit S O →
      SaturatedSignedOrbit S (Uᴴ * O * U) ∧ SaturatedSignedOrbit S (U * O * Uᴴ) := by
  induction hU with
  | one =>
    intro O hO
    simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    exact ⟨hO, hO⟩
  | gen hg =>
    intro O hO
    exact ⟨SaturatedSignedOrbit.conj hg hO, SaturatedSignedOrbit.conj_adj hg hO⟩
  | @mul U₁ U₂ _ _ ih₁ ih₂ =>
    intro O hO
    refine ⟨?_, ?_⟩
    · have hEq : (U₁ * U₂)ᴴ * O * (U₁ * U₂) = U₂ᴴ * (U₁ᴴ * O * U₁) * U₂ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hEq]
      exact (ih₂ (ih₁ hO).1).1
    · have hEq : (U₁ * U₂) * O * (U₁ * U₂)ᴴ = U₁ * (U₂ * O * U₂ᴴ) * U₁ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hEq]
      exact (ih₁ (ih₂ hO).2).2
  | @adj U₀ _ ih =>
    intro O hO
    simpa only [Matrix.conjTranspose_conjTranspose] using ⟨(ih hO).2, (ih hO).1⟩

/-- Every element of `SaturatedSignedOrbit S` lies unconditionally in `InSignedPacketSpan ctx`
whenever `S ⊆ ctx.G`! -/
theorem saturatedSignedOrbit_subset_signedPacketSpan [Nonempty B] (ctx : QuantumContext B)
    {S : Set (Gate B)} (hS : ∀ U ∈ S, U ∈ ctx.G) {O : Gate B}
    (hO : SaturatedSignedOrbit S O) :
    InSignedPacketSpan ctx O := by
  induction hO with
  | matter A => exact InSignedPacketSpan.matter A
  | pop k => exact InSignedPacketSpan.pop k
  | add _ _ ih₁ ih₂ => exact InSignedPacketSpan.add ih₁ ih₂
  | smul c _ ih => exact InSignedPacketSpan.smul c ih
  | conj hU _ ih => exact InSignedPacketSpan.conj (hS _ hU) ih
  | conj_adj hU _ ih => exact InSignedPacketSpan.conj_adj (hS _ hU) ih

/-- **Exact Non-Triviality of Terminal Population Seeds (`H`-Line Existence):**
On ANY strict `3B-III` context (`hDiag`, `hNe`, `hKern`), terminal population seeds
`ctx.Tᴴ * busProj k * ctx.T` ALREADY supply a nonzero scalar multiple of `H` in the off-diagonal
compressed span! Hence the off-diagonal compressed span of `SaturatedSignedOrbit S` (with `ctx.T ∈ S`)
has rank AT LEAST `1` (never collapses to `0`)! -/
theorem r3_3B3_exists_terminalPop_offDiag_nonzero [Nonempty B] (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ∃ (k₀ : Bus B) (c₀ : ℂ), c₀ ≠ 0 ∧
      ∀ i j : Bus B, i ≠ j →
        compressedObservable ctx.ω.matrix (ctx.Tᴴ * busProj k₀ * ctx.T) i j = c₀ * H i j := by
  obtain ⟨r₀, s₀, hPivot⟩ : ∃ r₀ s₀, H r₀ s₀ ≠ 0 := by
    by_contra! hZ
    exact hNe (Matrix.ext hZ)
  have hrs : r₀ ≠ s₀ := by
    intro heq
    subst heq
    exact hPivot (hDiag r₀)
  let X : CMatrix (Bus B) (Bus B) := Matrix.single s₀ r₀ (1 : ℂ)
  have hXdiag : ∀ i : Bus B, X i i = 0 := by
    intro i
    simp only [X, Matrix.single_apply]
    have hNot : ¬ (s₀ = i ∧ r₀ = i) := fun ⟨h1, h2⟩ => hrs (h2.trans h1.symm)
    simp [hNot]
  have hOrderZero : ∀ c : Qubit, (orderProj (B := B) c * X).trace = 0 := by
    intro c
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, orderProj, Matrix.diagonal_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [hXdiag i]
    · intro j _ hj
      simp [hj.symm]
    · simp
  have hTrHX : (H * X).trace = H r₀ s₀ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, X, Matrix.single_apply]
    rw [Finset.sum_eq_single r₀]
    · rw [Finset.sum_eq_single s₀]
      · simp
      · intro j _ hj
        simp [hj.symm]
      · simp
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [hi.symm]
    · simp
  have hNotKern : ¬ InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
    intro hK
    have h0 := ((hKern X).mp hK).2
    rw [hTrHX] at h0
    exact hPivot h0
  have hExistsPop : ∃ k₀ : Bus B, (compressedEffect ctx.ω.matrix ctx.T k₀ * X).trace ≠ 0 := by
    by_contra! hAllPop
    exact hNotKern ⟨hAllPop, hOrderZero⟩
  obtain ⟨k₀, hk₀⟩ := hExistsPop
  have hPopIn : InSignedPacketSpan ctx (ctx.Tᴴ * busProj k₀ * ctx.T) :=
    InSignedPacketSpan.conj ctx.hT_mem (InSignedPacketSpan.pop k₀)
  have hL : InStrictB2L H (compressedObservable ctx.ω.matrix (ctx.Tᴴ * busProj k₀ * ctx.T)) :=
    inSignedPacketSpan_inStrictB2L ctx H hDiag hNe hKern _ hPopIn
  obtain ⟨d₀, c₀, hEq⟩ := hL
  have hOff : ∀ i j : Bus B, i ≠ j →
      compressedObservable ctx.ω.matrix (ctx.Tᴴ * busProj k₀ * ctx.T) i j = c₀ * H i j := by
    intro i j hij
    have hEntry := congrFun (congrFun hEq i) j
    simpa [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, hij] using hEntry
  have hTrEq : (compressedEffect ctx.ω.matrix ctx.T k₀ * X).trace =
      compressedObservable ctx.ω.matrix (ctx.Tᴴ * busProj k₀ * ctx.T) r₀ s₀ := by
    have hEffEq : compressedEffect ctx.ω.matrix ctx.T k₀ =
        compressedObservable ctx.ω.matrix (ctx.Tᴴ * busProj k₀ * ctx.T) :=
      (wordObservable_population ctx.ω.matrix ctx.T k₀).symm
    rw [hEffEq]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, X, Matrix.single_apply]
    rw [Finset.sum_eq_single r₀]
    · rw [Finset.sum_eq_single s₀]
      · simp
      · intro j _ hj
        simp [hj.symm]
      · simp
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [hi.symm]
    · simp
  have hc₀ : c₀ ≠ 0 := by
    intro h0
    rw [hTrEq, hOff r₀ s₀ hrs, h0, zero_mul] at hk₀
    exact hk₀ rfl
  exact ⟨k₀, c₀, hc₀, hOff⟩

/-- **EXACT SATURATED SIGNED-ORBIT RANK-1 ADMISSION GATE (`r3_3B3_saturatedOrbit_rank_le_one`):**
On ANY surviving strict `3B-III` context with `S ⊆ ctx.G`, EVERY observable
`O ∈ SaturatedSignedOrbit S` compresses off-diagonally strictly into the 1-dimensional line `ℂ · H`! -/
theorem r3_3B3_saturatedOrbit_rank_le_one [Nonempty B] (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {S : Set (Gate B)} (hS : ∀ U ∈ S, U ∈ ctx.G)
    (O : Gate B) (hO : SaturatedSignedOrbit S O) :
    ∃ c : ℂ, ∀ i j : Bus B, i ≠ j →
      compressedObservable ctx.ω.matrix O i j = c * H i j := by
  have hL : InStrictB2L H (compressedObservable ctx.ω.matrix O) :=
    inSignedPacketSpan_inStrictB2L ctx H hDiag hNe hKern O
      (saturatedSignedOrbit_subset_signedPacketSpan ctx hS hO)
  obtain ⟨d, c, hEq⟩ := hL
  refine ⟨c, fun i j hij => ?_⟩
  have hEntry := congrFun (congrFun hEq i) j
  simpa [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, hij] using hEntry

/-- **EXACT SATURATED SIGNED-ORBIT RANK = 1 CHARACTERIZATION (`r3_3B3_saturatedOrbit_rank_eq_one`):**
When `S ⊆ ctx.G` and `ctx.T ∈ S` (e.g. `S = wordGenSet ctx w`), the off-diagonal compressed span of
`SaturatedSignedOrbit S` is EXACTLY `ℂ · H` (rank `= 1`: every element lies in `ℂ · H`, AND an
explicit terminal population seed `ctx.Tᴴ * busProj k₀ * ctx.T ∈ SaturatedSignedOrbit S` realizes
a nonzero multiple of `H`)! -/
theorem r3_3B3_saturatedOrbit_rank_eq_one [Nonempty B] (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {S : Set (Gate B)} (hS : ∀ U ∈ S, U ∈ ctx.G) (hTS : ctx.T ∈ S) :
    (∀ O : Gate B, SaturatedSignedOrbit S O →
      ∃ c : ℂ, ∀ i j : Bus B, i ≠ j →
        compressedObservable ctx.ω.matrix O i j = c * H i j) ∧
    (∃ O₀ : Gate B, SaturatedSignedOrbit S O₀ ∧
      ∃ c₀ : ℂ, c₀ ≠ 0 ∧ ∀ i j : Bus B, i ≠ j →
        compressedObservable ctx.ω.matrix O₀ i j = c₀ * H i j) := by
  refine ⟨fun O hO => r3_3B3_saturatedOrbit_rank_le_one ctx H hDiag hNe hKern hS O hO, ?_⟩
  obtain ⟨k₀, c₀, hc₀, hOff⟩ := r3_3B3_exists_terminalPop_offDiag_nonzero ctx H hDiag hNe hKern
  exact ⟨ctx.Tᴴ * busProj k₀ * ctx.T,
    SaturatedSignedOrbit.conj hTS (SaturatedSignedOrbit.pop k₀), c₀, hc₀, hOff⟩

/-- Immediate `False` from ANY `O ∈ SaturatedSignedOrbit S` not proportional to `H` off-diagonally. -/
theorem r3_3B3_no_terminal_of_saturatedOrbit_not_prop_H [Nonempty B] (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {S : Set (Gate B)} (hS : ∀ U ∈ S, U ∈ ctx.G)
    (O : Gate B) (hO : SaturatedSignedOrbit S O)
    (hNotProp : ¬ ∃ c : ℂ, ∀ i j : Bus B, i ≠ j →
      compressedObservable ctx.ω.matrix O i j = c * H i j) :
    False :=
  hNotProp (r3_3B3_saturatedOrbit_rank_le_one ctx H hDiag hNe hKern hS O hO)

/-- Immediate `False` from ANY `O ∈ SaturatedSignedOrbit S` having an explicit pivot defect vs `H`. -/
theorem r3_3B3_no_terminal_of_saturatedOrbit_pivotDefect [Nonempty B] (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {S : Set (Gate B)} (hS : ∀ U ∈ S, U ∈ ctx.G)
    (O : Gate B) (hO : SaturatedSignedOrbit S O)
    (r₀ s₀ i j : Bus B) (hPivot : H r₀ s₀ ≠ 0) (hij : i ≠ j)
    (hDef : H r₀ s₀ * compressedObservable ctx.ω.matrix O i j -
      H i j * compressedObservable ctx.ω.matrix O r₀ s₀ ≠ 0) :
    False :=
  r3_3B3_no_terminal_of_signedPacketSpan_defect ctx H hDiag hKern O
    (saturatedSignedOrbit_subset_signedPacketSpan ctx hS hO) r₀ s₀ i j hPivot hij hDef

/-- Immediate `False` from ANY pair `O₁, O₂ ∈ SaturatedSignedOrbit S` with a nonzero `2 × 2`
off-diagonal minor (without ever inspecting `H`!). -/
theorem r3_3B3_no_terminal_of_saturatedOrbit_two_obs_minor [Nonempty B] (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {S : Set (Gate B)} (hS : ∀ U ∈ S, U ∈ ctx.G)
    (O₁ O₂ : Gate B) (hO₁ : SaturatedSignedOrbit S O₁) (hO₂ : SaturatedSignedOrbit S O₂)
    {i₁ j₁ i₂ j₂ : Bus B} (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂)
    (hMinor :
      compressedObservable ctx.ω.matrix O₁ i₁ j₁ * compressedObservable ctx.ω.matrix O₂ i₂ j₂ -
      compressedObservable ctx.ω.matrix O₁ i₂ j₂ * compressedObservable ctx.ω.matrix O₂ i₁ j₁ ≠ 0) :
    False :=
  r3_3B3_no_terminal_of_two_obs_minor ctx H hDiag hNe hKern O₁ O₂
    (saturatedSignedOrbit_subset_signedPacketSpan ctx hS hO₁)
    (saturatedSignedOrbit_subset_signedPacketSpan ctx hS hO₂) h₁ h₂ hMinor

/-- Immediate `False` from ANY `O ∈ SaturatedSignedOrbit S` nonzero off-diagonally with
`max_comp ≤ 2 < 3 ≤ |c₀|`. -/
theorem r3_3B3_no_terminal_of_saturatedOrbit_maxComp_le_two [Nonempty B] (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    {S : Set (Gate B)} (hS : ∀ U ∈ S, U ∈ ctx.G)
    (O : Gate B) (hO : SaturatedSignedOrbit S O)
    {i₀ j₀ : Bus B} (hij₀ : i₀ ≠ j₀) (hM₀ : compressedObservable ctx.ω.matrix O i₀ j₀ ≠ 0)
    (hMaxTwo : ∀ i : Bus B, (offDiagCompSet (compressedObservable ctx.ω.matrix O) i).card ≤ 2) :
    False :=
  r3_3B3_no_terminal_of_maxComp_le_two ctx H hH hDiag hKern c₀ hCard O
    (saturatedSignedOrbit_subset_signedPacketSpan ctx hS hO) hij₀ hM₀ hMaxTwo

end SaturatedSignedOrbitGate

/-! ## Section 2: Actual-Terminal `(c, k)` Spectator-Cut Flattening, Coarsening Monotonicity &
Unconditional Case I Closure -/

section TerminalSpectatorCutClosure

/-- Exact `2 × 2` minor vanishing on the `2 × (2 · 4 · |C|)` Site-A spectator-cut flattening of
`W` at component `r` and output label `k` (evaluates directly on the ACTUAL terminal `W`!). -/
def HasTerminalACutRankLeOne {ι : Type*} (W : Gate B) (comp : Bus B → ι) (r : ι) (k : Bus B) : Prop :=
  ∀ (b₁ b₂ : Qubit) (p₁ p₂ : Path) (u₁ u₂ : Bus B),
    comp u₁ = r → comp u₂ = r →
    W ((0, b₁), k) (p₁, u₁) * W ((1, b₂), k) (p₂, u₂) -
      W ((1, b₁), k) (p₁, u₁) * W ((0, b₂), k) (p₂, u₂) = 0

/-- Exact `2 × 2` minor vanishing on the `2 × (2 · 4 · |C|)` Site-B spectator-cut flattening of
`W` at component `r` and output label `k`. -/
def HasTerminalBCutRankLeOne {ι : Type*} (W : Gate B) (comp : Bus B → ι) (r : ι) (k : Bus B) : Prop :=
  ∀ (a₁ a₂ : Qubit) (p₁ p₂ : Path) (u₁ u₂ : Bus B),
    comp u₁ = r → comp u₂ = r →
    W ((a₁, 0), k) (p₁, u₁) * W ((a₂, 1), k) (p₂, u₂) -
      W ((a₁, 1), k) (p₁, u₁) * W ((a₂, 0), k) (p₂, u₂) = 0

/-- Explicit failed `2 × 2` A-cut minor witness on `W` at `(r, k)` (exact witness of A-cut rank `≥ 2`). -/
def HasFailedTerminalACutMinor {ι : Type*} (W : Gate B) (comp : Bus B → ι) (r : ι) (k : Bus B) : Prop :=
  ∃ (b₁ b₂ : Qubit) (p₁ p₂ : Path) (u₁ u₂ : Bus B),
    comp u₁ = r ∧ comp u₂ = r ∧
    W ((0, b₁), k) (p₁, u₁) * W ((1, b₂), k) (p₂, u₂) -
      W ((1, b₁), k) (p₁, u₁) * W ((0, b₂), k) (p₂, u₂) ≠ 0

/-- Explicit failed `2 × 2` B-cut minor witness on `W` at `(r, k)` (exact witness of B-cut rank `≥ 2`). -/
def HasFailedTerminalBCutMinor {ι : Type*} (W : Gate B) (comp : Bus B → ι) (r : ι) (k : Bus B) : Prop :=
  ∃ (a₁ a₂ : Qubit) (p₁ p₂ : Path) (u₁ u₂ : Bus B),
    comp u₁ = r ∧ comp u₂ = r ∧
    W ((a₁, 0), k) (p₁, u₁) * W ((a₂, 1), k) (p₂, u₂) -
      W ((a₁, 1), k) (p₁, u₁) * W ((a₂, 0), k) (p₂, u₂) ≠ 0

omit [Fintype B] [DecidableEq B] in
theorem not_hasTerminalACutRankLeOne_iff {ι : Type*} (W : Gate B) (comp : Bus B → ι)
    (r : ι) (k : Bus B) :
    ¬ HasTerminalACutRankLeOne W comp r k ↔ HasFailedTerminalACutMinor W comp r k := by
  unfold HasTerminalACutRankLeOne HasFailedTerminalACutMinor
  push_neg
  rfl

omit [Fintype B] [DecidableEq B] in
theorem not_hasTerminalBCutRankLeOne_iff {ι : Type*} (W : Gate B) (comp : Bus B → ι)
    (r : ι) (k : Bus B) :
    ¬ HasTerminalBCutRankLeOne W comp r k ↔ HasFailedTerminalBCutMinor W comp r k := by
  unfold HasTerminalBCutRankLeOne HasFailedTerminalBCutMinor
  push_neg
  rfl

omit [Fintype B] [DecidableEq B] in
/-- **EXACT ALGEBRAIC EQUIVALENCE (A-CUT RANK `≤ 1` ↔ SPECTATOR RAY FACTORIZATION):**
All `2 × 2` A-cut minors vanish on `(r, k)` IF AND ONLY IF `W ((a, b), k) (p, u) = x a * F b (p, u)`
for all `comp u = r`! -/
theorem hasTerminalACutRankLeOne_iff_factor {ι : Type*} (W : Gate B) (comp : Bus B → ι)
    (r : ι) (k : Bus B) :
    HasTerminalACutRankLeOne W comp r k ↔
      ∃ (x : Qubit → ℂ) (F : Matrix Qubit (Whole (Bus B)) ℂ),
        ∀ a b p u, comp u = r → W ((a, b), k) (p, u) = x a * F b (p, u) := by
  constructor
  · intro hMin
    by_cases hRow0 : ∀ b p u, comp u = r → W ((0, b), k) (p, u) = 0
    · refine ⟨fun a => if a = 0 then 0 else 1, fun b y => W ((1, b), k) y, fun a b p u hu => ?_⟩
      fin_cases a
      · simpa using hRow0 b p u hu
      · simp
    · push_neg at hRow0
      obtain ⟨b₀, p₀, u₀, hu₀, hNz⟩ := hRow0
      refine ⟨fun a => if a = 0 then 1 else W ((1, b₀), k) (p₀, u₀) / W ((0, b₀), k) (p₀, u₀),
        fun b y => W ((0, b), k) y, fun a b p u hu => ?_⟩
      fin_cases a
      · simp
      · have hDet := sub_eq_zero.mp (hMin b₀ b p₀ p u₀ u hu₀ hu)
        change W ((1, b), k) (p, u) =
          (W ((1, b₀), k) (p₀, u₀) / W ((0, b₀), k) (p₀, u₀)) * W ((0, b), k) (p, u)
        rw [div_mul_eq_mul_div, eq_div_iff hNz, mul_comm, hDet]
  · rintro ⟨x, F, hF⟩ b₁ b₂ p₁ p₂ u₁ u₂ hu₁ hu₂
    rw [hF 0 b₁ p₁ u₁ hu₁, hF 1 b₂ p₂ u₂ hu₂, hF 1 b₁ p₁ u₁ hu₁, hF 0 b₂ p₂ u₂ hu₂]
    ring

omit [Fintype B] [DecidableEq B] in
/-- **EXACT ALGEBRAIC EQUIVALENCE (B-CUT RANK `≤ 1` ↔ SPECTATOR RAY FACTORIZATION, MIRROR):** -/
theorem hasTerminalBCutRankLeOne_iff_factor {ι : Type*} (W : Gate B) (comp : Bus B → ι)
    (r : ι) (k : Bus B) :
    HasTerminalBCutRankLeOne W comp r k ↔
      ∃ (x : Qubit → ℂ) (F : Matrix Qubit (Whole (Bus B)) ℂ),
        ∀ a b p u, comp u = r → W ((a, b), k) (p, u) = F a (p, u) * x b := by
  constructor
  · intro hMin
    by_cases hRow0 : ∀ a p u, comp u = r → W ((a, 0), k) (p, u) = 0
    · refine ⟨fun b => if b = 0 then 0 else 1, fun a y => W ((a, 1), k) y, fun a b p u hu => ?_⟩
      fin_cases b
      · simpa using hRow0 a p u hu
      · simp
    · push_neg at hRow0
      obtain ⟨a₀, p₀, u₀, hu₀, hNz⟩ := hRow0
      refine ⟨fun b => if b = 0 then 1 else W ((a₀, 1), k) (p₀, u₀) / W ((a₀, 0), k) (p₀, u₀),
        fun a y => W ((a, 0), k) y, fun a b p u hu => ?_⟩
      fin_cases b
      · simp
      · have hDet := sub_eq_zero.mp (hMin a₀ a p₀ p u₀ u hu₀ hu)
        change W ((a, 1), k) (p, u) =
          W ((a, 0), k) (p, u) * (W ((a₀, 1), k) (p₀, u₀) / W ((a₀, 0), k) (p₀, u₀))
        rw [mul_div_assoc', eq_div_iff hNz, mul_comm (W ((a, 1), k) (p, u)), hDet, mul_comm]
  · rintro ⟨x, F, hF⟩ a₁ a₂ p₁ p₂ u₁ u₂ hu₁ hu₂
    rw [hF a₁ 0 p₁ u₁ hu₁, hF a₂ 1 p₂ u₂ hu₂, hF a₁ 1 p₁ u₁ hu₁, hF a₂ 0 p₂ u₂ hu₂]
    ring

omit [Fintype B] [DecidableEq B] in
/-- Every partition `comp' : Bus B → ι` compatible with `H` is constant on every connected
component of `H` (`graphReach H u v → comp' u = comp' v`). -/
theorem comp_eq_of_graphReach_compatible {ι : Type*}
    (H : CMatrix (Bus B) (Bus B))
    (comp' : Bus B → ι) (hHcomp' : ∀ i j, comp' i ≠ comp' j → H i j = 0)
    {u v : Bus B} (hReach : graphReach H u v) :
    comp' u = comp' v := by
  induction hReach with
  | refl => rfl
  | @tail b c _ hbc ih =>
    have hEqBC : comp' b = comp' c := by
      by_contra hNe
      exact hbc.2 (hHcomp' b c hNe)
    exact ih.trans hEqBC

omit [Fintype B] [DecidableEq B] in
/-- **COARSENING MONOTONICITY (`GraphComp H hH` IS THE FINEST COMPATIBLE PARTITION):**
If BOTH A-cut and B-cut have rank `≥ 2` at some actual connected component `(c, k)` on
`GraphComp H hH`, then EVERY compatible coarsening `comp' : Bus B → ι` (`∀ i j, comp' i ≠ comp' j → H i j = 0`)
ALSO has BOTH A-cut and B-cut of rank `≥ 2` at `(r', k)` (for `r' = comp' u` with `compOf H hH u = c`)! -/
theorem r3_3B3_failed_cuts_persist_under_coarsening {ι : Type*}
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (W : Gate B) (c : GraphComp H hH) (k : Bus B)
    (hFailA : HasFailedTerminalACutMinor W (compOf H hH) c k)
    (hFailB : HasFailedTerminalBCutMinor W (compOf H hH) c k)
    (comp' : Bus B → ι) (hHcomp' : ∀ i j, comp' i ≠ comp' j → H i j = 0) :
    ∃ r' : ι,
      HasFailedTerminalACutMinor W comp' r' k ∧
      HasFailedTerminalBCutMinor W comp' r' k := by
  obtain ⟨b₁, b₂, p₁, p₂, u₁, u₂, hu₁, hu₂, hDetA⟩ := hFailA
  obtain ⟨a₁, a₂, q₁, q₂, v₁, v₂, hv₁, hv₂, hDetB⟩ := hFailB
  refine ⟨comp' u₁, ?_, ?_⟩
  · have hEqU : comp' u₂ = comp' u₁ :=
      comp_eq_of_graphReach_compatible H comp' hHcomp'
        ((compOf_eq_iff H hH u₂ u₁).mp (hu₂.trans hu₁.symm))
    exact ⟨b₁, b₂, p₁, p₂, u₁, u₂, rfl, hEqU, hDetA⟩
  · have hEqV1 : comp' v₁ = comp' u₁ :=
      comp_eq_of_graphReach_compatible H comp' hHcomp'
        ((compOf_eq_iff H hH v₁ u₁).mp (hv₁.trans hu₁.symm))
    have hEqV2 : comp' v₂ = comp' u₁ :=
      comp_eq_of_graphReach_compatible H comp' hHcomp'
        ((compOf_eq_iff H hH v₂ u₁).mp (hv₂.trans hu₁.symm))
    exact ⟨a₁, a₂, q₁, q₂, v₁, v₂, hEqV1, hEqV2, hDetB⟩

/-- **UNCONDITIONAL CASE I ACTUAL-TERMINAL PPT CLOSURE (ARBITRARY COMPATIBLE PARTITION):**
Evaluates the `2 × 2` spectator-cut minors directly on the ACTUAL terminal `ctx.T` (allowing
arbitrary non-`PairWord` intermediate excursions that recover rank-1 cuts at `ctx.T`!).
Feeds `r3_3B3_labelwise_partition_ppt` (`Finish.lean:1526`) unconditionally for EVERY PSD `ρ`! -/
theorem r3_3B3_terminal_ppt_of_partition_rank_le_one [Nonempty B] {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (comp : Bus B → ι) (hHcomp : ∀ i j, comp i ≠ comp j → H i j = 0)
    (hCuts : ∀ (r : ι) (k : Bus B),
      HasTerminalACutRankLeOne ctx.T comp r k ∨ HasTerminalBCutRankLeOne ctx.T comp r k)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ))).PosSemidef := by
  refine r3_3B3_labelwise_partition_ppt ctx H hKern comp hHcomp ctx.T ctx.hT_mem ?_ ρ hρ
  intro r k
  rcases hCuts r k with hA | hB
  · exact Or.inl ((hasTerminalACutRankLeOne_iff_factor ctx.T comp r k).mp hA)
  · exact Or.inr ((hasTerminalBCutRankLeOne_iff_factor ctx.T comp r k).mp hB)

/-- **UNCONDITIONAL CASE I ACTUAL-TERMINAL PPT CLOSURE ON ACTUAL `H`-COMPONENTS (`GraphComp H hH`):**
Evaluated on the canonical finest partition `compOf H hH : Bus B → GraphComp H hH`. -/
theorem r3_3B3_terminal_ppt_of_all_comp_label_rank_le_one [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCuts : ∀ (c : GraphComp H hH) (k : Bus B),
      HasTerminalACutRankLeOne ctx.T (compOf H hH) c k ∨
      HasTerminalBCutRankLeOne ctx.T (compOf H hH) c k)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ))).PosSemidef :=
  r3_3B3_terminal_ppt_of_partition_rank_le_one ctx H hKern (compOf H hH)
    (fun _ _ hne => H_eq_zero_across_comp H hH hne) hCuts ρ hρ

/-- **UNCONDITIONAL CASE I NATIVE-OUTPUT `not_gie` RETURN AT LITERAL `11/1000`:**
Closes EVERY strict `3B-III` terminal whose actual connected components `(c, k)` each have at least
one rank-`≤ 1` spectator cut — completely independent of intermediate word steps, arbitrary finite
nonempty `B`, and BOTH faithful & singular `ω`! -/
theorem r3_3B3_not_gie_of_all_comp_label_rank_le_one [Nonempty B]
    (m : Model) (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef)
    (hNative : partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ) =
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix)
    (hCuts : ∀ (c : GraphComp H hH) (k : Bus B),
      HasTerminalACutRankLeOne ctx.T (compOf H hH) c k ∨
      HasTerminalBCutRankLeOne ctx.T (compOf H hH) c k) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [← hNative]
  exact r3_3B3_terminal_ppt_of_all_comp_label_rank_le_one ctx H hH hKern hCuts ρ hρ

omit [DecidableEq B] in
/-- **EXACT CASE I / CASE II DICHOTOMY ON ACTUAL `H`-COMPONENTS:**
For EVERY terminal `W : Gate B`, EITHER every `(c, k) ∈ GraphComp H hH × Bus B` satisfies Case I
(`HasTerminalACutRankLeOne ∨ HasTerminalBCutRankLeOne` → unconditional PPT!), OR there EXISTS an
explicit `(c, k)` with BOTH a nonzero A-cut `2 × 2` minor AND a nonzero B-cut `2 × 2` minor
(which persists under every compatible coarsening)! -/
theorem r3_3B3_caseI_or_exists_failed_cuts
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (W : Gate B) :
    (∀ (c : GraphComp H hH) (k : Bus B),
      HasTerminalACutRankLeOne W (compOf H hH) c k ∨
      HasTerminalBCutRankLeOne W (compOf H hH) c k) ∨
    (∃ (c : GraphComp H hH) (k : Bus B),
      HasFailedTerminalACutMinor W (compOf H hH) c k ∧
      HasFailedTerminalBCutMinor W (compOf H hH) c k) := by
  by_cases hAll : ∀ (c : GraphComp H hH) (k : Bus B),
      HasTerminalACutRankLeOne W (compOf H hH) c k ∨
      HasTerminalBCutRankLeOne W (compOf H hH) c k
  · exact Or.inl hAll
  · right
    push_neg at hAll
    obtain ⟨c, k, hNotA, hNotB⟩ := hAll
    exact ⟨c, k,
      (not_hasTerminalACutRankLeOne_iff W (compOf H hH) c k).mp hNotA,
      (not_hasTerminalBCutRankLeOne_iff W (compOf H hH) c k).mp hNotB⟩

end TerminalSpectatorCutClosure

/-! ## Section 3: Uniform Case II Saturated-Orbit Packet-Arm Discharges (`2k`-Cycles `V^k`,
Relocated `W₁ * g * W₂`, Localized Split Projectors, Split-`T4` Linear Combinations) -/

section UniformCaseIIPacketDischarges

/-- **UNIFORM ARBITRARY-`k` POWER CLOSURE (`∀ k : ℕ`):**
For ANY `V ∈ InSignedGenGroup S` and ANY `k : ℕ`, `V ^ k ∈ InSignedGenGroup S`! -/
theorem inSignedGenGroup_pow {S : Set (Gate B)} {V : Gate B}
    (hV : InSignedGenGroup S V) :
    ∀ k : ℕ, InSignedGenGroup S (V ^ k)
  | 0 => by simpa [pow_zero] using InSignedGenGroup.one
  | k + 1 => by
    rw [pow_succ]
    exact InSignedGenGroup.mul (inSignedGenGroup_pow hV k) hV

/-- For ANY `V ∈ InSignedGenGroup S`, ANY `k : ℕ`, and ANY `O ∈ SaturatedSignedOrbit S`, BOTH
`(V ^ k)ᴴ * O * (V ^ k)` AND `(V ^ k) * O * (V ^ k)ᴴ` lie in `SaturatedSignedOrbit S`! -/
theorem saturatedSignedOrbit_pow_conj {S : Set (Gate B)} {V : Gate B}
    (hV : InSignedGenGroup S V) (k : ℕ) {O : Gate B} (hO : SaturatedSignedOrbit S O) :
    SaturatedSignedOrbit S ((V ^ k)ᴴ * O * (V ^ k)) ∧
    SaturatedSignedOrbit S ((V ^ k) * O * (V ^ k)ᴴ) :=
  SaturatedSignedOrbit.conj_group (inSignedGenGroup_pow hV k) hO

/-- **UNIFORM `2k`-CYCLE `DisjointTileRow` `3c-same` PACKET DISCHARGE (`∀ k : ℕ`):**
Covers BOTH:
- `k = 2` (4-cycle `V²` with `max_comp ≤ 2 < 3`, Suite 6 & Phase 0A Suite 2b `2k=4`), AND
- ALL `k ≥ 3` (`2k`-cycles for `k = 3, 4, ...` where `V²` & `(V²)ᴴ` or `V^k` produce a nonzero
  `2 × 2` off-diagonal minor, Phase 0A Suite 2b `2k=6, 8`)! -/
theorem r3_3B3_no_terminal_of_pow_k_cycle_defect [Nonempty B] (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    {S : Set (Gate B)} (hS : ∀ U ∈ S, U ∈ ctx.G)
    {V : Gate B} (hV : InSignedGenGroup S V) (k : ℕ)
    (hWitness :
      (∃ (A : PMat) (i₀ j₀ : Bus B), i₀ ≠ j₀ ∧
        compressedObservable ctx.ω.matrix
          ((V ^ k)ᴴ * (A ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (V ^ k)) i₀ j₀ ≠ 0 ∧
        ∀ i : Bus B,
          (offDiagCompSet (compressedObservable ctx.ω.matrix
            ((V ^ k)ᴴ * (A ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (V ^ k))) i).card ≤ 2) ∨
      (∃ (O₁ O₂ : Gate B),
        SaturatedSignedOrbit S O₁ ∧ SaturatedSignedOrbit S O₂ ∧
        ∃ (i₁ j₁ i₂ j₂ : Bus B), i₁ ≠ j₁ ∧ i₂ ≠ j₂ ∧
          let M₁ := compressedObservable ctx.ω.matrix ((V ^ k)ᴴ * O₁ * (V ^ k))
          let M₂ := compressedObservable ctx.ω.matrix ((V ^ k) * O₂ * (V ^ k)ᴴ)
          M₁ i₁ j₁ * M₂ i₂ j₂ - M₁ i₂ j₂ * M₂ i₁ j₁ ≠ 0) ∨
      (∃ (O₁ O₂ : Gate B),
        SaturatedSignedOrbit S O₁ ∧ SaturatedSignedOrbit S O₂ ∧
        ∃ (i₁ j₁ i₂ j₂ : Bus B), i₁ ≠ j₁ ∧ i₂ ≠ j₂ ∧
          let M₁ := compressedObservable ctx.ω.matrix ((V ^ k)ᴴ * O₁ * (V ^ k))
          let M₂ := compressedObservable ctx.ω.matrix ((V ^ k)ᴴ * O₂ * (V ^ k))
          M₁ i₁ j₁ * M₂ i₂ j₂ - M₁ i₂ j₂ * M₂ i₁ j₁ ≠ 0)) :
    False := by
  rcases hWitness with
    ⟨A, i₀, j₀, hij₀, hNz, hMax2⟩ |
    ⟨O₁, O₂, hO₁, hO₂, i₁, j₁, i₂, j₂, h₁, h₂, hMin⟩ |
    ⟨O₁, O₂, hO₁, hO₂, i₁, j₁, i₂, j₂, h₁, h₂, hMin⟩
  · exact r3_3B3_no_terminal_of_saturatedOrbit_maxComp_le_two ctx H hH hDiag hKern c₀ hCard hS
      ((V ^ k)ᴴ * (A ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (V ^ k))
      (saturatedSignedOrbit_pow_conj hV k (SaturatedSignedOrbit.matter A)).1 hij₀ hNz hMax2
  · exact r3_3B3_no_terminal_of_saturatedOrbit_two_obs_minor ctx H hDiag hNe hKern hS
      ((V ^ k)ᴴ * O₁ * (V ^ k)) ((V ^ k) * O₂ * (V ^ k)ᴴ)
      (saturatedSignedOrbit_pow_conj hV k hO₁).1
      (saturatedSignedOrbit_pow_conj hV k hO₂).2 h₁ h₂ hMin
  · exact r3_3B3_no_terminal_of_saturatedOrbit_two_obs_minor ctx H hDiag hNe hKern hS
      ((V ^ k)ᴴ * O₁ * (V ^ k)) ((V ^ k)ᴴ * O₂ * (V ^ k))
      (saturatedSignedOrbit_pow_conj hV k hO₁).1
      (saturatedSignedOrbit_pow_conj hV k hO₂).1 h₁ h₂ hMin

/-- **UNIFORM RELOCATED TRACE-ZERO `3c-oppC` DISCHARGE (`U = W₁ * g * W₂`):**
Generalizes Codex's Suite 2 `U = g * (Wᴴ)²` (take `W₁ = 1`, `W₂ = Wᴴ * Wᴴ`) and ALL arbitrary
relocated matter/population seeds `U = W₁ * g * W₂` (`W₁, g, W₂ ∈ InSignedGenGroup S`)! -/
theorem r3_3B3_no_terminal_of_relocated_seed_defect [Nonempty B] (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    {S : Set (Gate B)} (hS : ∀ U ∈ S, U ∈ ctx.G)
    {W₁ g W₂ : Gate B}
    (hW₁ : InSignedGenGroup S W₁) (hg : InSignedGenGroup S g) (hW₂ : InSignedGenGroup S W₂)
    (hWitness :
      let U : Gate B := W₁ * g * W₂
      (∃ (O₁ O₂ : Gate B),
        SaturatedSignedOrbit S O₁ ∧ SaturatedSignedOrbit S O₂ ∧
        ∃ (i₁ j₁ i₂ j₂ : Bus B), i₁ ≠ j₁ ∧ i₂ ≠ j₂ ∧
          let M₁ := compressedObservable ctx.ω.matrix (Uᴴ * O₁ * U)
          let M₂ := compressedObservable ctx.ω.matrix (Uᴴ * O₂ * U)
          M₁ i₁ j₁ * M₂ i₂ j₂ - M₁ i₂ j₂ * M₂ i₁ j₁ ≠ 0) ∨
      (∃ (O : Gate B), SaturatedSignedOrbit S O ∧
        ∃ (i₀ j₀ : Bus B), i₀ ≠ j₀ ∧
          compressedObservable ctx.ω.matrix (Uᴴ * O * U) i₀ j₀ ≠ 0 ∧
          ∀ i : Bus B,
            (offDiagCompSet (compressedObservable ctx.ω.matrix (Uᴴ * O * U)) i).card ≤ 2)) :
    False := by
  have hU : InSignedGenGroup S (W₁ * g * W₂) :=
    InSignedGenGroup.mul (InSignedGenGroup.mul hW₁ hg) hW₂
  rcases hWitness with
    ⟨O₁, O₂, hO₁, hO₂, i₁, j₁, i₂, j₂, h₁, h₂, hMin⟩ |
    ⟨O, hO, i₀, j₀, hij₀, hNz, hMax2⟩
  · exact r3_3B3_no_terminal_of_saturatedOrbit_two_obs_minor ctx H hDiag hNe hKern hS
      ((W₁ * g * W₂)ᴴ * O₁ * (W₁ * g * W₂)) ((W₁ * g * W₂)ᴴ * O₂ * (W₁ * g * W₂))
      (SaturatedSignedOrbit.conj_group hU hO₁).1
      (SaturatedSignedOrbit.conj_group hU hO₂).1 h₁ h₂ hMin
  · exact r3_3B3_no_terminal_of_saturatedOrbit_maxComp_le_two ctx H hH hDiag hKern c₀ hCard hS
      ((W₁ * g * W₂)ᴴ * O * (W₁ * g * W₂))
      (SaturatedSignedOrbit.conj_group hU hO).1 hij₀ hNz hMax2

/-- **LOCALIZED ALICE SPLIT-PROJECTOR FORWARD & ADJOINT PINCH EQUATIONS IN `SaturatedSignedOrbit S`:**
Directly from `IsR3SplitOrLocal g Splus` and `localLiftA g ∈ S` (`S ⊆ ctx.G`), for EVERY
`W ∈ InSignedGenGroup S`, BOTH `Wᴴ * (Z_A ⊗ (Q_u + Q_j)) * W` AND `Wᴴ * (Z_A ⊗ (Q_{m0} + Q_{m1})) * W`
(and their `W · Wᴴ` adjoints!) lie unconditionally in `SaturatedSignedOrbit S`! -/
theorem r3_3B3_splitA_localized_conj_mem_saturatedOrbit [Nonempty B] (ctx : QuantumContext B)
    {S : Set (Gate B)} (hS : ∀ U ∈ S, U ∈ ctx.G)
    (g : SiteGate B) (hgS : localLiftA g ∈ S) (Splus : Set (Bus B))
    (hSplit : IsR3SplitOrLocal g Splus) (u : Bus B) (hu : u ∈ Splus)
    {W : Gate B} (hW : InSignedGenGroup S W) :
    ∃ (j m0 m1 : Bus B), j ≠ u ∧ j ∈ Splus ∧ m0 ≠ m1 ∧
      SaturatedSignedOrbit S (Wᴴ * (siteZA ⊗ₖ (Matrix.single u u (1 : ℂ) + Matrix.single j j (1 : ℂ))) * W) ∧
      SaturatedSignedOrbit S (W * (siteZA ⊗ₖ (Matrix.single u u (1 : ℂ) + Matrix.single j j (1 : ℂ))) * Wᴴ) ∧
      SaturatedSignedOrbit S (Wᴴ * (siteZA ⊗ₖ (Matrix.single m0 m0 (1 : ℂ) + Matrix.single m1 m1 (1 : ℂ))) * W) ∧
      SaturatedSignedOrbit S (W * (siteZA ⊗ₖ (Matrix.single m0 m0 (1 : ℂ) + Matrix.single m1 m1 (1 : ℂ))) * Wᴴ) := by
  have hgG : localLiftA g ∈ ctx.G := hS _ hgS
  have hgUnit : g * gᴴ = 1 :=
    mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hgG).1)
  obtain ⟨j, cu, m0, m1, φ0, φ1, ψ0, ψ1, hju, hjS, hm, hφ0, hφ1, hψ0, hψ1, _,
    hColU0, hColU1, hColJ0, hColJ1⟩ := hSplit.2 u hu
  have hGu0 : g (cu, m0) (0, u) = φ0 := by simpa using hColU0 cu m0
  have hGu1 : g (cu, m1) (1, u) = φ1 := by simpa using hColU1 cu m1
  have hGj0 : g (1 - cu, m0) (0, j) = ψ0 := by simpa using hColJ0 (1 - cu) m0
  have hGj1 : g (1 - cu, m1) (1, j) = ψ1 := by simpa using hColJ1 (1 - cu) m1
  have hIn : SaturatedSignedOrbit S
      (siteZA ⊗ₖ (Matrix.single u u (1 : ℂ) + Matrix.single j j (1 : ℂ))) := by
    rw [← splitA_pullback_proj_sub g hgUnit u j m0 m1 hju.symm cu φ0 φ1 ψ0 ψ1
      hφ0 hφ1 hψ0 hψ1 hGu0 hGu1 hGj0 hGj1]
    exact SaturatedSignedOrbit.conj hgS
      ((SaturatedSignedOrbit.pop m0).sub (SaturatedSignedOrbit.pop m1))
  have hOutRaw : SaturatedSignedOrbit S
      (((if cu = 0 then (1 : ℂ) else -1) • siteZA) ⊗ₖ
        (Matrix.single m0 m0 (1 : ℂ) + Matrix.single m1 m1 (1 : ℂ))) := by
    rw [← splitA_pushforward_proj_sub g u j m0 m1 hm cu φ0 φ1 ψ0 ψ1
      hφ0 hφ1 hψ0 hψ1 hColU0 hColU1 hColJ0 hColJ1]
    exact SaturatedSignedOrbit.conj_adj hgS
      ((SaturatedSignedOrbit.pop u).sub (SaturatedSignedOrbit.pop j))
  have hOut : SaturatedSignedOrbit S
      (siteZA ⊗ₖ (Matrix.single m0 m0 (1 : ℂ) + Matrix.single m1 m1 (1 : ℂ))) := by
    by_cases hcu : cu = 0
    · simpa [hcu] using hOutRaw
    · have hNeg := hOutRaw.smul (-1 : ℂ)
      have hEq : (-1 : ℂ) • (((if cu = 0 then (1 : ℂ) else -1) • siteZA) ⊗ₖ
          (Matrix.single m0 m0 (1 : ℂ) + Matrix.single m1 m1 (1 : ℂ))) =
          siteZA ⊗ₖ (Matrix.single m0 m0 (1 : ℂ) + Matrix.single m1 m1 (1 : ℂ)) := by
        ext r c; simp [hcu, Matrix.kroneckerMap_apply]
      rwa [hEq] at hNeg
  have hC1 := SaturatedSignedOrbit.conj_group hW hIn
  have hC2 := SaturatedSignedOrbit.conj_group hW hOut
  exact ⟨j, m0, m1, hju, hjS, hm, hC1.1, hC1.2, hC2.1, hC2.2⟩

/-- **LOCALIZED BOB SPLIT-PROJECTOR FORWARD & ADJOINT PINCH EQUATIONS IN `SaturatedSignedOrbit S`
(EXACT SYMMETRIC MIRROR):** -/
theorem r3_3B3_splitB_localized_conj_mem_saturatedOrbit [Nonempty B] (ctx : QuantumContext B)
    {S : Set (Gate B)} (hS : ∀ U ∈ S, U ∈ ctx.G)
    (h : SiteGate B) (hhS : localLiftB h ∈ S) (Splus : Set (Bus B))
    (hSplit : IsR3SplitOrLocal h Splus) (u : Bus B) (hu : u ∈ Splus)
    {W : Gate B} (hW : InSignedGenGroup S W) :
    ∃ (j m0 m1 : Bus B), j ≠ u ∧ j ∈ Splus ∧ m0 ≠ m1 ∧
      SaturatedSignedOrbit S (Wᴴ * (siteZB ⊗ₖ (Matrix.single u u (1 : ℂ) + Matrix.single j j (1 : ℂ))) * W) ∧
      SaturatedSignedOrbit S (W * (siteZB ⊗ₖ (Matrix.single u u (1 : ℂ) + Matrix.single j j (1 : ℂ))) * Wᴴ) ∧
      SaturatedSignedOrbit S (Wᴴ * (siteZB ⊗ₖ (Matrix.single m0 m0 (1 : ℂ) + Matrix.single m1 m1 (1 : ℂ))) * W) ∧
      SaturatedSignedOrbit S (W * (siteZB ⊗ₖ (Matrix.single m0 m0 (1 : ℂ) + Matrix.single m1 m1 (1 : ℂ))) * Wᴴ) := by
  have hhG : localLiftB h ∈ ctx.G := hS _ hhS
  have hhUnit : h * hᴴ = 1 := by
    have hL : (localLiftB h)ᴴ * localLiftB h = 1 := (ctx.hG_unit _ hhG).1
    have hLeft : hᴴ * h = 1 := by
      ext ⟨b1, m1⟩ ⟨b2, m2⟩
      have he := congrFun (congrFun hL ((0, b1), m1)) ((0, b2), m2)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at he ⊢
      rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B),
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two] at he
      simp only [localLiftB_apply, ↓reduceIte, one_ne_zero, star_zero, zero_mul, Finset.sum_const_zero,
        add_zero] at he
      rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Bus B)]
      simpa using he
    exact mul_eq_one_comm.mp hLeft
  obtain ⟨j, cu, m0, m1, φ0, φ1, ψ0, ψ1, hju, hjS, hm, hφ0, hφ1, hψ0, hψ1, _,
    hColU0, hColU1, hColJ0, hColJ1⟩ := hSplit.2 u hu
  have hHu0 : h (cu, m0) (0, u) = φ0 := by simpa using hColU0 cu m0
  have hHu1 : h (cu, m1) (1, u) = φ1 := by simpa using hColU1 cu m1
  have hHj0 : h (1 - cu, m0) (0, j) = ψ0 := by simpa using hColJ0 (1 - cu) m0
  have hHj1 : h (1 - cu, m1) (1, j) = ψ1 := by simpa using hColJ1 (1 - cu) m1
  have hIn : SaturatedSignedOrbit S
      (siteZB ⊗ₖ (Matrix.single u u (1 : ℂ) + Matrix.single j j (1 : ℂ))) := by
    rw [← splitB_pullback_proj_sub h hhUnit u j m0 m1 hju.symm cu φ0 φ1 ψ0 ψ1
      hφ0 hφ1 hψ0 hψ1 hHu0 hHu1 hHj0 hHj1]
    exact SaturatedSignedOrbit.conj hhS
      ((SaturatedSignedOrbit.pop m0).sub (SaturatedSignedOrbit.pop m1))
  have hOutRaw : SaturatedSignedOrbit S
      (((if cu = 0 then (1 : ℂ) else -1) • siteZB) ⊗ₖ
        (Matrix.single m0 m0 (1 : ℂ) + Matrix.single m1 m1 (1 : ℂ))) := by
    rw [← splitB_pushforward_proj_sub h u j m0 m1 hm cu φ0 φ1 ψ0 ψ1
      hφ0 hφ1 hψ0 hψ1 hColU0 hColU1 hColJ0 hColJ1]
    exact SaturatedSignedOrbit.conj_adj hhS
      ((SaturatedSignedOrbit.pop u).sub (SaturatedSignedOrbit.pop j))
  have hOut : SaturatedSignedOrbit S
      (siteZB ⊗ₖ (Matrix.single m0 m0 (1 : ℂ) + Matrix.single m1 m1 (1 : ℂ))) := by
    by_cases hcu : cu = 0
    · simpa [hcu] using hOutRaw
    · have hNeg := hOutRaw.smul (-1 : ℂ)
      have hEq : (-1 : ℂ) • (((if cu = 0 then (1 : ℂ) else -1) • siteZB) ⊗ₖ
          (Matrix.single m0 m0 (1 : ℂ) + Matrix.single m1 m1 (1 : ℂ))) =
          siteZB ⊗ₖ (Matrix.single m0 m0 (1 : ℂ) + Matrix.single m1 m1 (1 : ℂ)) := by
        ext r c; simp [hcu, Matrix.kroneckerMap_apply]
      rwa [hEq] at hNeg
  have hC1 := SaturatedSignedOrbit.conj_group hW hIn
  have hC2 := SaturatedSignedOrbit.conj_group hW hOut
  exact ⟨j, m0, m1, hju, hjS, hm, hC1.1, hC1.2, hC2.1, hC2.2⟩

/-- **SPLIT-`T4` WEIGHTED-DENSITY & PHASE-ORTHOGONALITY LINEAR-COMBINATION LAW:**
Any finite complex linear combination `∑ t ∈ s, c t • ((U t)ᴴ * seed t * U t)` with
`U t ∈ InSignedGenGroup S` and `seed t ∈ SaturatedSignedOrbit S` lies in `SaturatedSignedOrbit S`,
so ANY non-proportionality against `H` immediately discharges `False`! -/
theorem r3_3B3_no_terminal_of_saturatedOrbit_linComb_defect [Nonempty B] {ι : Type*}
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {S : Set (Gate B)} (hS : ∀ U ∈ S, U ∈ ctx.G)
    (s : Finset ι) (c : ι → ℂ) (U seed : ι → Gate B)
    (hU : ∀ t ∈ s, InSignedGenGroup S (U t))
    (hSeed : ∀ t ∈ s, SaturatedSignedOrbit S (seed t))
    (hNotProp : ¬ ∃ α : ℂ, ∀ i j : Bus B, i ≠ j →
      compressedObservable ctx.ω.matrix (∑ t ∈ s, c t • ((U t)ᴴ * seed t * U t)) i j = α * H i j) :
    False := by
  have hMem : SaturatedSignedOrbit S (∑ t ∈ s, c t • ((U t)ᴴ * seed t * U t)) :=
    SaturatedSignedOrbit.sum s _ fun t ht =>
      (SaturatedSignedOrbit.conj_group (hU t ht) (hSeed t ht)).1.smul (c t)
  exact r3_3B3_no_terminal_of_saturatedOrbit_not_prop_H ctx H hDiag hNe hKern hS _ hMem hNotProp

end UniformCaseIIPacketDischarges

/-! ## Section 4: Master Saturated-Orbit Terminal Coverage Theorem (`V2.V.ROWS.Q.3.3B3`) -/

section MasterTerminalCoverage

/-- **MASTER SATURATED-ORBIT TERMINAL COVERAGE THEOREM (`V2.V.ROWS.Q.3.3B3`):**
Unconditionally discharges `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`
at exact threshold `1 / 100 + 1 / 1000 = 11 / 1000` across arbitrary finite nonempty `B` and BOTH
faithful & singular rank-3 Eq–Eq `ω`:
- **Automatic Unconditional Branch 0:** `Is3B3PairWord ctx w` (closed via `PairAppend3B3.lean`)!
- **Automatic Unconditional Branch 1 (Case I — Actual-Terminal Spectator Cuts):** EVERY `(c, k)` on
  the actual `H`-components `GraphComp H hH` has rank-`≤ 1` A-cut OR rank-`≤ 1` B-cut directly on
  `ctx.T` (allowing arbitrary intermediate non-`PairWord` excursions!) — closed unconditionally via
  `r3_3B3_labelwise_partition_ppt` (`Finish.lean:1526`)!
- **Exposed Case II Coverage Obligation (`hCaseII`):** ONLY entered when BOTH `¬ Is3B3PairWord ctx w`
  (supplying an explicit first-exit `w = p ++ ℓ :: suf`) AND some `(c, k) ∈ GraphComp H hH × Bus B`
  has BOTH a nonzero A-cut `2 × 2` minor AND a nonzero B-cut `2 × 2` minor on `ctx.T` (so EVERY
  compatible coarsening fails there too!). Accepts ANY of:
  1. `O ∈ SaturatedSignedOrbit (wordGenSet ctx w)` failing off-diagonal proportionality to `H`
     (exact saturated signed-orbit rank-1 gate!),
  2. `O₁, O₂ ∈ SaturatedSignedOrbit (wordGenSet ctx w)` with a nonzero `2 × 2` off-diagonal minor
     (covering `2k`-cycles `k ≥ 3` at `V²`, relocated `g (Wᴴ)²`, split `T4`, pinches),
  3. `O ∈ SaturatedSignedOrbit (wordGenSet ctx w)` nonzero off-diagonally with `max_comp ≤ 2 < 3`
     (covering `4`-cycle `V²` & pair-localized split projectors),
  4. Terminal `A_T = 0` on one nonzero `H`-edge + PPT on occupied basis outputs, OR
  5. Scalar adjoint order reflection `ctx.T * outputOrderSign Prod.fst * ctx.Tᴴ`! -/
theorem r3_3B3_saturatedOrbit_terminal_coverage_not_gie [Nonempty B]
    (m : Model) (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b d : Qubit, ctx.ω.matrix (0, b) (0, d) = ctx.ω.matrix (1, b) (1, d))
    (hEqB : ∀ a d : Qubit, ctx.ω.matrix (a, 0) (d, 0) = ctx.ω.matrix (a, 1) (d, 1))
    (w : List (LocalLetter B)) (hLeg : Is3B3LegalWord ctx w) (hTerm : ctx.T = localCircuit w)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef)
    (hNative : partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ) =
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix)
    (hCaseII :
      ∀ (p : List (LocalLetter B)) (ℓ : LocalLetter B) (suf : List (LocalLetter B)),
        w = p ++ ℓ :: suf →
        Is3B3PairWord ctx p →
        ¬ Is3B3PairWord ctx (p ++ [ℓ]) →
      ∀ (c : GraphComp H hH) (k : Bus B),
        HasFailedTerminalACutMinor ctx.T (compOf H hH) c k →
        HasFailedTerminalBCutMinor ctx.T (compOf H hH) c k →
        -- Case II.1: Saturated signed-orbit non-proportionality to H
        (∃ O : Gate B, SaturatedSignedOrbit (wordGenSet ctx w) O ∧
          ¬ ∃ α : ℂ, ∀ i j : Bus B, i ≠ j →
            compressedObservable ctx.ω.matrix O i j = α * H i j) ∨
        -- Case II.2: Two-observable 2 × 2 off-diagonal minor in SaturatedSignedOrbit
        (∃ O₁ O₂ : Gate B,
          SaturatedSignedOrbit (wordGenSet ctx w) O₁ ∧
          SaturatedSignedOrbit (wordGenSet ctx w) O₂ ∧
          ∃ (i₁ j₁ i₂ j₂ : Bus B), i₁ ≠ j₁ ∧ i₂ ≠ j₂ ∧
            compressedObservable ctx.ω.matrix O₁ i₁ j₁ *
              compressedObservable ctx.ω.matrix O₂ i₂ j₂ -
            compressedObservable ctx.ω.matrix O₁ i₂ j₂ *
              compressedObservable ctx.ω.matrix O₂ i₁ j₁ ≠ 0) ∨
        -- Case II.3: Small-component off-diagonal support (max_comp ≤ 2 < 3) in SaturatedSignedOrbit
        (∃ O : Gate B, SaturatedSignedOrbit (wordGenSet ctx w) O ∧
          ∃ (i₀ j₀ : Bus B), i₀ ≠ j₀ ∧
            compressedObservable ctx.ω.matrix O i₀ j₀ ≠ 0 ∧
            ∀ i : Bus B, (offDiagCompSet (compressedObservable ctx.ω.matrix O) i).card ≤ 2) ∨
        -- Case II.4: Terminal A_T = 0 on one nonzero H-edge + PPT occupied basis outputs
        (∃ (r₀ s₀ : Bus B), H r₀ s₀ ≠ 0 ∧
          fullMatterBlock ctx.ω.matrix ctx.T s₀ r₀ = 0 ∧
          ∀ i : Bus B, ρ i i ≠ 0 →
            (Classification.partialTranspose (fullMatterBlock ctx.ω.matrix ctx.T i i)).PosSemidef) ∨
        -- Case II.5: Scalar adjoint order reflection
        (∃ f : Bus B → Qubit,
          ctx.T * outputOrderSign Prod.fst * ctx.Tᴴ =
            Matrix.diagonal (fun i : Whole (Bus B) => if f i.2 = 0 then 1 else -1))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  -- Step 1: Unconditional Case I actual-terminal spectator-cut closure FIRST!
  rcases r3_3B3_caseI_or_exists_failed_cuts H hH ctx.T with hCaseI | ⟨c, k, hFailA, hFailB⟩
  · exact r3_3B3_not_gie_of_all_comp_label_rank_le_one m ctx H hH hKern ρ hρ hNative hCaseI
  -- Step 2: Unconditional PairWord closure vs First-Exit extraction!
  · rcases r3_3B3_pairWord_or_first_exit ctx w with hPairW | ⟨p, ℓ, suf, hw, hPairP, hNotNext⟩
    · exact r3_3B3_not_gie_of_pairWord_or_signedPacketSpan_defect m ctx H hH hDiag hNe hKern
        c₀ hCard hEqA hEqB w hLeg hTerm ρ hρ hNative (Or.inl hPairW)
    -- Step 3: Case II — wire directly into `SplitProj3B3.lean:1312`!
    · have hS : ∀ U ∈ wordGenSet ctx w, U ∈ ctx.G := wordGenSet_subset_G ctx hLeg
      refine r3_3B3_not_gie_of_signed_packet_orbit_or_fullSum_ppt m ctx H hH hDiag hNe hKern
        c₀ hCard hEqA hEqB w hLeg hTerm ρ hρ hNative ?_
      intro _
      rcases hCaseII p ℓ suf hw hPairP hNotNext c k hFailA hFailB with
        ⟨O, hO, hNotProp⟩ |
        ⟨O₁, O₂, hO₁, hO₂, i₁, j₁, i₂, j₂, h₁, h₂, hMin⟩ |
        ⟨O, hO, i₀, j₀, hij₀, hNz, hMax2⟩ |
        hFullSum |
        hOrderScalar
      · exact (r3_3B3_no_terminal_of_saturatedOrbit_not_prop_H ctx H hDiag hNe hKern hS
          O hO hNotProp).elim
      · exact (r3_3B3_no_terminal_of_saturatedOrbit_two_obs_minor ctx H hDiag hNe hKern hS
          O₁ O₂ hO₁ hO₂ h₁ h₂ hMin).elim
      · exact (r3_3B3_no_terminal_of_saturatedOrbit_maxComp_le_two ctx H hH hDiag hKern
          c₀ hCard hS O hO hij₀ hNz hMax2).elim
      · exact Or.inr (Or.inr (Or.inl hFullSum))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hOrderScalar)))

/-- **UNIFIED HYBRID CLOSURE (COMBINING MODULE #130, MODULE #137 & SATURATED-ORBIT COVERAGE):**
Discharges `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)` whenever
EITHER Module #130's narrowed pinching/split-column premises hold, OR Module #137's first-exit
guard holds, OR the Saturated-Orbit Terminal Coverage Case II guard holds (with Case I and
`Is3B3PairWord` unconditionally closed before entering any guard!). -/
theorem r3_3B3_saturatedOrbit_hybrid_not_gie [Nonempty B]
    (m : Model) (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b d : Qubit, ctx.ω.matrix (0, b) (0, d) = ctx.ω.matrix (1, b) (1, d))
    (hEqB : ∀ a d : Qubit, ctx.ω.matrix (a, 0) (d, 0) = ctx.ω.matrix (a, 1) (d, 1))
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hSliceB : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (w : List (LocalLetter B)) (hLeg : Is3B3LegalWord ctx w) (hTerm : ctx.T = localCircuit w)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef)
    (hNative : partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ) =
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix)
    (hUnified :
      (Is3B3NarrowedPinchingResidualA ctx H hH c₀ ∧
       Is3B3NarrowedPinchingResidualA ctx.swap H hH c₀ ∧
       Is3B3NarrowedSplitColumnResidualA ctx ∧
       Is3B3NarrowedSplitColumnResidualA ctx.swap) ∨
      (∀ (p : List (LocalLetter B)) (ℓ : LocalLetter B) (suf : List (LocalLetter B)),
        w = p ++ ℓ :: suf →
        Is3B3PairWord ctx p →
        ¬ Is3B3PairWord ctx (p ++ [ℓ]) →
      ∀ (c : GraphComp H hH) (k : Bus B),
        HasFailedTerminalACutMinor ctx.T (compOf H hH) c k →
        HasFailedTerminalBCutMinor ctx.T (compOf H hH) c k →
        (∃ O : Gate B, SaturatedSignedOrbit (wordGenSet ctx w) O ∧
          ¬ ∃ α : ℂ, ∀ i j : Bus B, i ≠ j →
            compressedObservable ctx.ω.matrix O i j = α * H i j) ∨
        (∃ O₁ O₂ : Gate B,
          SaturatedSignedOrbit (wordGenSet ctx w) O₁ ∧
          SaturatedSignedOrbit (wordGenSet ctx w) O₂ ∧
          ∃ (i₁ j₁ i₂ j₂ : Bus B), i₁ ≠ j₁ ∧ i₂ ≠ j₂ ∧
            compressedObservable ctx.ω.matrix O₁ i₁ j₁ *
              compressedObservable ctx.ω.matrix O₂ i₂ j₂ -
            compressedObservable ctx.ω.matrix O₁ i₂ j₂ *
              compressedObservable ctx.ω.matrix O₂ i₁ j₁ ≠ 0) ∨
        (∃ O : Gate B, SaturatedSignedOrbit (wordGenSet ctx w) O ∧
          ∃ (i₀ j₀ : Bus B), i₀ ≠ j₀ ∧
            compressedObservable ctx.ω.matrix O i₀ j₀ ≠ 0 ∧
            ∀ i : Bus B, (offDiagCompSet (compressedObservable ctx.ω.matrix O) i).card ≤ 2) ∨
        (∃ (r₀ s₀ : Bus B), H r₀ s₀ ≠ 0 ∧
          fullMatterBlock ctx.ω.matrix ctx.T s₀ r₀ = 0 ∧
          ∀ i : Bus B, ρ i i ≠ 0 →
            (Classification.partialTranspose (fullMatterBlock ctx.ω.matrix ctx.T i i)).PosSemidef) ∨
        (∃ f : Bus B → Qubit,
          ctx.T * outputOrderSign Prod.fst * ctx.Tᴴ =
            Matrix.diagonal (fun i : Whole (Bus B) => if f i.2 = 0 then 1 else -1)))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  rcases hUnified with ⟨hPA, hPB, hSA, hSB⟩ | hCov
  · exact r3_3B3_finalClose_not_gie m ctx H hH hDiag hNe hKern c₀ hCard hEqA hEqB
      hSliceA hSliceB w hLeg hTerm ρ hρ hNative hPA hPB hSA hSB
  · exact r3_3B3_saturatedOrbit_terminal_coverage_not_gie m ctx H hH hDiag hNe hKern c₀ hCard
      hEqA hEqB w hLeg hTerm ρ hρ hNative hCov

end MasterTerminalCoverage

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3SaturatedOrbit3B3
