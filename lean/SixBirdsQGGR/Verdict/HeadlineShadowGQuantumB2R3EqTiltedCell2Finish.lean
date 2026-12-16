import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell2Close

/-!
# `V2.V.ROWS.Q.3.EQ_TILTED` — `C2_REGIME2_V2` Callback 1a + `3 ≤ edgeCount` `hAllZ` Closure & Callback 1b Alice Locking

Strictly additive child module importing already-compiled, independently verified
`HeadlineShadowGQuantumB2R3EqTiltedCell2Close` (ZERO edits to any frozen file).

## Main Architecture
1. **Section 1 (`hAllZ` Universal Classification — ZERO `ZeroOffPhase`!):**
   - `hAllZ_psi_not_prop_adj`: for any unitary `g : SiteGate B` satisfying `hAllZ` and any `u ≠ v`
     with nonzero `(u, v)` off-diagonal block, `ψ_{vu}` is never a scalar multiple of `ψ_{uv}`.
   - `hAllZ_diag_scalar`: every active vertex `u` of an `hAllZ` unitary has scalar diagonal block
     `siteBlock (mgMat g O) u u = α_u(O) • 1`.
   - `hAllZ_psi_rank1_pure`: every active vertex `u` has pure rank-1 Alice state `|em⟩⟨em|`,
     forcing `(|ep⟩⟨ep|) * siteBlock g x u = 0` for every `x` (`rank ≤ 1`, never `c • unitary`).
2. **Section 2 (Callback 1a & `3 ≤ edgeCount` `hAllZ` Closure):**
   - `c2_callback1a_false`: shortest-word `Good`/`Bad` trajectory proof discharging 100% of
     Callback 1a (`ZeroOffPhaseOnOrder c0 + ∃ c0-edge + 2 ≤ edgeCount + Inactive Bob + hAllZ`)
     uniformly across all `2 ≤ h.edgeCount ≤ 16` and arbitrary-depth words.
   - `hAllZ_deg_le_one_of_ge3`: ZERO-`ZeroOffPhase` degree-≤-1 theorem for every `hAllZ` Alice
     gate at `3 ≤ h.edgeCount` via `bus_pop` (`compressedEffect`) + `strictB2L_proj_t_zero_of_trace_lt_edgeCount`.
   - `c2_ge3_inactB_hAllZ_false`: ZERO-`ZeroOffPhaseOnOrder c0` closure of `(3 ≤ h.edgeCount ∧
     Inactive Bob ∧ hAllZ)` uniformly across all `3 ≤ h.edgeCount ≤ 16` and arbitrary-depth words.
3. **Section 3 (Callback 1b Exact Alice Isolated-Vertex Monomiality):**
   - `c2_edge1_c0_alice_preserves_iso`: under `h.edgeCount = 1 + {u0, v0} ⊆ ord c0 + ZeroOffPhaseOnOrder c0 +
     ∃ non-PureChoiA gA₀`, every `gA ∈ ctx.G` maps every isolated vertex `x ∉ {u0, v0}` monomially
     to an isolated vertex `y ∉ {u0, v0}` (and locks `{u0, v0}`).
4. **Section 4 (`SixBirdsQGGR.Verdict.eq_tilted_c2_reduction_v2`):**
   - Plugs `c2_callback1a_false` and `c2_ge3_inactB_hAllZ_false` into frozen `eq_tilted_c2_reduction`,
     strictly shrinking the remaining open obligations of `C2_REGIME2_V2`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell2Finish

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB1 HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full
open HeadlineShadowGQuantumB2R3G16AndLe2 HeadlineShadowGQuantumB2R3Le2Close
open HeadlineShadowGQuantumB2R3Le2Master HeadlineShadowGQuantumB2R3Le2FinishAll
open HeadlineShadowGQuantumB2R3EqMatchCloseAll HeadlineShadowGQuantumB2R3EqMatchComplete
open HeadlineShadowGQuantumB2R3EqMatchFinal HeadlineShadowGQuantumB2R3EqMatchFinish
open HeadlineShadowGQuantumB2R3EqTiltedSignedOrbit HeadlineShadowGQuantumB2R3EqTiltedTemporalCapture
open HeadlineShadowGQuantumB2R3EqTiltedNonAllZAndRegime2Close
open HeadlineShadowGQuantumB2R3EqTiltedOrderProjClose
open HeadlineShadowGQuantumB2R3EqTiltedOrderProjSpanClose
open HeadlineShadowGQuantumB2R3EqTiltedLetterListClose
open HeadlineShadowGQuantumB2R3EqTiltedUniformOrbitClose
open HeadlineShadowGQuantumB2R3EqTiltedRegimeClose
open HeadlineShadowGQuantumB2R3EqTiltedRegimeFinish
open HeadlineShadowGQuantumB2R3EqTiltedEdgeGram
open HeadlineShadowGQuantumB2R3EqTiltedFinitePartition
open HeadlineShadowGQuantumB2R3EqTiltedCell1Close
open HeadlineShadowGQuantumB2R3EqTiltedCell4Close
open HeadlineShadowGQuantumB2R3EqTiltedCell4Finish
open HeadlineShadowGQuantumB2R3EqTiltedCell4BClose
open HeadlineShadowGQuantumB2R3EqTiltedCell4BFinish
open HeadlineShadowGQuantumB2R3EqTiltedCell2Close
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private siteBlock siteSupport kron_one_left_injective support_injective three_edges_have_two
  MovesMatchingComponents word_moves_whole_supports from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master
open private siteA_monomial_of_two_edges from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close
open private small_component_vertices swap_kernel liftA_mem_swap_iff monomial_columns_of_empty_split from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private unique_edge_data from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchCloseAll
open private onSite from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2FinishAll
open private kronecker_sub eq_tilted_subset_comm_gives_strictB2L_proj
  strictB2L_proj_t_zero_of_trace_lt_edgeCount diag_proj_eq_mediatorSupportProj from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedNonAllZAndRegime2Close
open private siteSupport_singleton_eq_implies_monomial_column from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedTemporalCapture
open private mgMat from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell4Close
open private c4b_m2_mul_ker_rank1 from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell4BClose
open private pauliZ_sq pauliZ_trace pauliZ_conjTranspose qubit_eq_zero_or_one
  sliceB sliceB_add sliceB_sub sliceB_smul sliceB_conjTranspose sliceB_eq_zero_iff
  sharedTemporalOp_conjTranspose_eq from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell1Close
open private c2_matching_unique_neighbor from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell2Close

private abbrev QMat := CMatrix Qubit Qubit
private abbrev Matter := CMatrix Path Path
private abbrev Bus (B : Type) := Qubit × B
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)
private abbrev Gate (M : Type) := CMatrix (Path × M) (Path × M)

private lemma q_eq (a : Qubit) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ## Section 1: Universal `hAllZ` Unitary Classification (ZERO `ZeroOffPhase`!) -/

section Section1HAllZClassification

variable {B : Type} [Fintype B] [DecidableEq B]

private lemma mgMat_mul_eq (g : SiteGate B) (hgU : gᴴ * g = 1) (O₁ O₂ : QMat) :
    mgMat g (O₁ * O₂) = mgMat g O₁ * mgMat g O₂ := by
  have hgR : g * gᴴ = 1 := mul_eq_one_comm.mp hgU
  calc mgMat g (O₁ * O₂)
      = gᴴ * ((O₁ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (O₂ ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) * g := by
          simp only [mgMat, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    _ = gᴴ * (O₁ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (g * gᴴ) *
          (O₂ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g := by
          rw [hgR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = mgMat g O₁ * mgMat g O₂ := by simp only [mgMat, Matrix.mul_assoc]

private lemma mgMat_conjTranspose_eq (g : SiteGate B) (O : QMat) :
    (mgMat g O)ᴴ = mgMat g Oᴴ := by
  simp only [mgMat, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc]

private lemma mgMat_one_eq (g : SiteGate B) (hgU : gᴴ * g = 1) :
    mgMat g 1 = 1 := by
  simp only [mgMat, Matrix.one_kronecker_one, Matrix.mul_one, hgU]

private lemma mgMat_add_eq (g : SiteGate B) (O₁ O₂ : QMat) :
    mgMat g (O₁ + O₂) = mgMat g O₁ + mgMat g O₂ := by
  simp only [mgMat, Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul]

private lemma mgMat_smul_eq (g : SiteGate B) (c : ℂ) (O : QMat) :
    mgMat g (c • O) = c • mgMat g O := by
  simp only [mgMat, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul]

private lemma hAllZ_block_eq (g : SiteGate B)
    (hAllZ : ∀ (O : QMat) (u v : Bus B), u ≠ v → ∃ z : ℂ, siteBlock (mgMat g O) u v = z • pauliZ)
    (O : QMat) (u v : Bus B) (huv : u ≠ v) :
    siteBlock (mgMat g O) u v = (mgMat g O (0, u) (0, v)) • pauliZ := by
  obtain ⟨z, hz⟩ := hAllZ O u v huv
  have h00 := congrFun (congrFun hz 0) 0
  simp only [siteBlock, Matrix.smul_apply, smul_eq_mul, pauliZ, Matrix.of_apply,
    Matrix.cons_val_zero, mul_one] at h00
  rw [hz, h00]

private lemma hAllZ_entry_01 (g : SiteGate B)
    (hAllZ : ∀ (O : QMat) (u v : Bus B), u ≠ v → ∃ z : ℂ, siteBlock (mgMat g O) u v = z • pauliZ)
    (O : QMat) (u v : Bus B) (huv : u ≠ v) :
    mgMat g O (0, u) (1, v) = 0 ∧ mgMat g O (1, u) (0, v) = 0 ∧
    mgMat g O (1, u) (1, v) = - mgMat g O (0, u) (0, v) := by
  have hB := hAllZ_block_eq g hAllZ O u v huv
  have h01 := congrFun (congrFun hB 0) 1
  have h10 := congrFun (congrFun hB 1) 0
  have h11 := congrFun (congrFun hB 1) 1
  simp only [siteBlock, Matrix.smul_apply, smul_eq_mul, pauliZ, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_neg, mul_one] at h01 h10 h11
  exact ⟨h01, h10, h11⟩

private lemma hAllZ_mul_off_01 (g : SiteGate B) (hgU : gᴴ * g = 1)
    (hAllZ : ∀ (O : QMat) (u v : Bus B), u ≠ v → ∃ z : ℂ, siteBlock (mgMat g O) u v = z • pauliZ)
    (u v : Bus B) (huv : u ≠ v) (O₁ O₂ : QMat) :
    mgMat g O₁ (0, u) (0, v) * mgMat g O₂ (0, v) (1, v) =
      mgMat g O₁ (0, u) (1, u) * mgMat g O₂ (0, u) (0, v) ∧
    mgMat g O₁ (0, u) (0, v) * mgMat g O₂ (1, v) (0, v) =
      mgMat g O₁ (1, u) (0, u) * mgMat g O₂ (0, u) (0, v) := by
  have hM := mgMat_mul_eq g hgU O₁ O₂
  have h01 : mgMat g (O₁ * O₂) (0, u) (1, v) = 0 := (hAllZ_entry_01 g hAllZ (O₁ * O₂) u v huv).1
  rw [hM, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm] at h01
  rw [Finset.sum_eq_add u v huv] at h01
  · simp only [Fin.sum_univ_two] at h01
    have h1 := (hAllZ_entry_01 g hAllZ O₂ u v huv).1
    have h2 := (hAllZ_entry_01 g hAllZ O₂ u v huv).2.2
    have h3 := (hAllZ_entry_01 g hAllZ O₁ u v huv).1
    rw [h1, h2, h3] at h01
    have hEq1 : mgMat g O₁ (0, u) (0, v) * mgMat g O₂ (0, v) (1, v) =
        mgMat g O₁ (0, u) (1, u) * mgMat g O₂ (0, u) (0, v) := by linear_combination h01
    have h10 : mgMat g (O₁ * O₂) (1, u) (0, v) = 0 := (hAllZ_entry_01 g hAllZ (O₁ * O₂) u v huv).2.1
    rw [hM, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm] at h10
    rw [Finset.sum_eq_add u v huv] at h10
    · simp only [Fin.sum_univ_two] at h10
      have h1' := (hAllZ_entry_01 g hAllZ O₂ u v huv).2.1
      have h2' := (hAllZ_entry_01 g hAllZ O₁ u v huv).2.1
      have h3' := (hAllZ_entry_01 g hAllZ O₁ u v huv).2.2
      rw [h1', h2', h3'] at h10
      exact ⟨hEq1, by linear_combination -h10⟩
    · intro k _ hk
      simp only [Fin.sum_univ_two, (hAllZ_entry_01 g hAllZ O₁ u k hk.1.symm).2.1,
        (hAllZ_entry_01 g hAllZ O₂ k v hk.2).2.1, zero_mul, mul_zero, add_zero]
    · intro hu; exact (hu (Finset.mem_univ u)).elim
    · intro hv; exact (hv (Finset.mem_univ v)).elim
  · intro k _ hk
    simp only [Fin.sum_univ_two, (hAllZ_entry_01 g hAllZ O₂ k v hk.2).1,
      (hAllZ_entry_01 g hAllZ O₁ u k hk.1.symm).1, mul_zero, zero_mul, add_zero]
  · intro hu; exact (hu (Finset.mem_univ u)).elim
  · intro hv; exact (hv (Finset.mem_univ v)).elim

/-- **UNIVERSAL `hAllZ` ADJOINT NON-PROPORTIONALITY (ZERO `ZeroOffPhase`!):**
For ANY unitary `g : SiteGate B` satisfying `hAllZ` and ANY `u ≠ v` with a nonzero `(u, v)`
block, `ψ_{vu}` is NEVER a scalar multiple of `ψ_{uv}`! -/
theorem hAllZ_psi_not_prop_adj (g : SiteGate B) (hgU : gᴴ * g = 1)
    (hAllZ : ∀ (O : QMat) (u v : Bus B), u ≠ v → ∃ z : ℂ, siteBlock (mgMat g O) u v = z • pauliZ)
    (u v : Bus B) (huv : u ≠ v)
    (O₀ : QMat) (hNe : mgMat g O₀ (0, u) (0, v) ≠ 0) :
    ∀ c : ℂ, ∃ O : QMat, mgMat g O (0, v) (0, u) ≠ c * mgMat g O (0, u) (0, v) := by
  intro c
  by_contra hProp
  push_neg at hProp
  let ψ : QMat → ℂ := fun O => mgMat g O (0, u) (0, v)
  have hψAdj (O : QMat) : mgMat g O (0, v) (0, u) = star (ψ Oᴴ) := by
    have hC := congrFun (congrFun (mgMat_conjTranspose_eq g Oᴴ) (0, v)) (0, u)
    simpa [ψ, Matrix.conjTranspose_apply, Matrix.conjTranspose_conjTranspose] using hC.symm
  by_cases hKerMul : ∀ O₁ O₂ : QMat, ψ O₁ = 0 → ψ O₂ = 0 → ψ (O₁ * O₂) = 0
  · have hAdd : ∀ O₁ O₂, ψ (O₁ + O₂) = ψ O₁ + ψ O₂ := fun O₁ O₂ => by simp [ψ, mgMat_add_eq]
    have hSmul : ∀ a O₁, ψ (a • O₁) = a * ψ O₁ := fun a O₁ => by simp [ψ, mgMat_smul_eq]
    have hOne : ψ 1 = 0 := by
      simp [ψ, mgMat_one_eq g hgU, huv]
    obtain ⟨em, ep, α, hem, hep, hOrth, hα, hRepr⟩ :=
      c4b_m2_mul_ker_rank1 ψ hAdd hSmul hOne hKerMul ⟨O₀, hNe⟩
    let E : QMat := fun a b => em a * star (ep b)
    have hψE : ψ E ≠ 0 := by
      rw [hRepr E]
      have hSum : (∑ a : Qubit, ∑ b : Qubit, star (em a) * (em a * star (ep b)) * ep b) = 1 := by
        calc ∑ a : Qubit, ∑ b : Qubit, star (em a) * (em a * star (ep b)) * ep b
            = (∑ a : Qubit, star (em a) * em a) * (∑ b : Qubit, star (ep b) * ep b) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
          _ = 1 := by rw [hem, hep, mul_one]
      rw [hSum, mul_one]; exact hα
    have hψEH : ψ Eᴴ = 0 := by
      rw [hRepr Eᴴ]
      have hOrth' : ∑ a : Qubit, star (ep a) * em a = 0 := by
        simpa [star_sum, star_mul', star_star, mul_comm] using congrArg star hOrth
      have hSum : (∑ a : Qubit, ∑ b : Qubit, star (em a) * (Eᴴ a b) * ep b) = 0 := by
        calc ∑ a : Qubit, ∑ b : Qubit, star (em a) * (Eᴴ a b) * ep b
            = (∑ a : Qubit, star (em a) * ep a) * (∑ b : Qubit, star (em b) * ep b) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
                simp only [E, Matrix.conjTranspose_apply, star_mul', star_star]; ring
          _ = 0 := by rw [hOrth, zero_mul]
      rw [hSum, mul_zero]
    have hEprop := hProp E
    rw [hψAdj E, hψEH, star_zero] at hEprop
    have hc0 : c = 0 := by
      rcases mul_eq_zero.mp hEprop.symm with hc | hE0
      · exact hc
      · exact (hψE hE0).elim
    have h0 := hProp O₀ᴴ
    rw [hc0, zero_mul, hψAdj O₀ᴴ, Matrix.conjTranspose_conjTranspose, star_eq_zero] at h0
    exact hNe h0
  · push_neg at hKerMul
    obtain ⟨O₁, O₂, hA0, hB0, hABne⟩ := hKerMul
    have hAu01 : mgMat g O₁ (0, u) (1, u) = 0 := by
      have h1 := (hAllZ_mul_off_01 g hgU hAllZ u v huv O₁ O₀).1
      rw [show mgMat g O₁ (0, u) (0, v) = 0 from hA0, zero_mul] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_right hNe
    have hAu10 : mgMat g O₁ (1, u) (0, u) = 0 := by
      have h1 := (hAllZ_mul_off_01 g hgU hAllZ u v huv O₁ O₀).2
      rw [show mgMat g O₁ (0, u) (0, v) = 0 from hA0, zero_mul] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_right hNe
    have hBv01 : mgMat g O₂ (0, v) (1, v) = 0 := by
      have h1 := (hAllZ_mul_off_01 g hgU hAllZ u v huv O₀ O₂).1
      rw [show mgMat g O₂ (0, u) (0, v) = 0 from hB0, mul_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left hNe
    have hBv10 : mgMat g O₂ (1, v) (0, v) = 0 := by
      have h1 := (hAllZ_mul_off_01 g hgU hAllZ u v huv O₀ O₂).2
      rw [show mgMat g O₂ (0, u) (0, v) = 0 from hB0, mul_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left hNe
    have hM := mgMat_mul_eq g hgU O₁ O₂
    have h00 : mgMat g (O₁ * O₂) (0, u) (0, v) =
        ∑ k ∈ (Finset.univ.erase u).erase v, mgMat g O₁ (0, u) (0, k) * mgMat g O₂ (0, k) (0, v) := by
      rw [hM, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
      have hSplit : ∀ f : Bus B → ℂ, ∑ k : Bus B, f k =
          f u + f v + ∑ k ∈ (Finset.univ.erase u).erase v, f k := by
        intro f
        have hvMem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
            ← Finset.add_sum_erase _ _ hvMem]
        ring
      rw [hSplit]
      simp only [Fin.sum_univ_two, hAu01, hBv10,
        (hAllZ_entry_01 g hAllZ O₁ u v huv).1, (hAllZ_entry_01 g hAllZ O₂ u v huv).2.1,
        show mgMat g O₁ (0, u) (0, v) = 0 from hA0, show mgMat g O₂ (0, u) (0, v) = 0 from hB0,
        mul_zero, zero_mul, add_zero, zero_add]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkv : k ≠ v := (Finset.mem_erase.mp hk).1
      have hku : k ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp only [(hAllZ_entry_01 g hAllZ O₁ u k hku.symm).1, zero_mul, add_zero]
    have h11 : mgMat g (O₁ * O₂) (1, u) (1, v) =
        ∑ k ∈ (Finset.univ.erase u).erase v, mgMat g O₁ (0, u) (0, k) * mgMat g O₂ (0, k) (0, v) := by
      rw [hM, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
      have hSplit : ∀ f : Bus B → ℂ, ∑ k : Bus B, f k =
          f u + f v + ∑ k ∈ (Finset.univ.erase u).erase v, f k := by
        intro f
        have hvMem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
            ← Finset.add_sum_erase _ _ hvMem]
        ring
      rw [hSplit]
      simp only [Fin.sum_univ_two, hAu10, hBv01,
        (hAllZ_entry_01 g hAllZ O₁ u v huv).2.1, (hAllZ_entry_01 g hAllZ O₂ u v huv).1,
        (hAllZ_entry_01 g hAllZ O₁ u v huv).2.2, (hAllZ_entry_01 g hAllZ O₂ u v huv).2.2,
        show mgMat g O₁ (0, u) (0, v) = 0 from hA0, show mgMat g O₂ (0, u) (0, v) = 0 from hB0,
        neg_zero, mul_zero, zero_mul, add_zero, zero_add]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkv : k ≠ v := (Finset.mem_erase.mp hk).1
      have hku : k ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp only [(hAllZ_entry_01 g hAllZ O₁ u k hku.symm).2.1,
        (hAllZ_entry_01 g hAllZ O₁ u k hku.symm).2.2,
        (hAllZ_entry_01 g hAllZ O₂ k v hkv).2.2,
        zero_mul, zero_add, neg_mul_neg]
    have hNeg := (hAllZ_entry_01 g hAllZ (O₁ * O₂) u v huv).2.2
    rw [h00] at hNeg
    have hEq0 : mgMat g (O₁ * O₂) (0, u) (0, v) = 0 := by
      have h1 : mgMat g (O₁ * O₂) (0, u) (0, v) = - mgMat g (O₁ * O₂) (0, u) (0, v) := by
        calc mgMat g (O₁ * O₂) (0, u) (0, v)
            = ∑ k ∈ (Finset.univ.erase u).erase v, mgMat g O₁ (0, u) (0, k) * mgMat g O₂ (0, k) (0, v) := h00
          _ = mgMat g (O₁ * O₂) (1, u) (1, v) := h11.symm
          _ = - ∑ k ∈ (Finset.univ.erase u).erase v, mgMat g O₁ (0, u) (0, k) * mgMat g O₂ (0, k) (0, v) := hNeg
          _ = - mgMat g (O₁ * O₂) (0, u) (0, v) := by rw [← h00]
      linear_combination h1 / 2
    exact hABne hEq0

/-- **UNIVERSAL `hAllZ` SCALAR DIAGONAL BLOCKS (ZERO `ZeroOffPhase`!):**
Every active vertex `u` (`∃ v ≠ u, O₀, mgMat g O₀ (0, u) (0, v) ≠ 0`) of an `hAllZ` unitary `g`
has `siteBlock (mgMat g O) u u = (mgMat g O (0, u) (0, u)) • 1` for ALL `O : QMat`! -/
theorem hAllZ_diag_scalar (g : SiteGate B) (hgU : gᴴ * g = 1)
    (hAllZ : ∀ (O : QMat) (u v : Bus B), u ≠ v → ∃ z : ℂ, siteBlock (mgMat g O) u v = z • pauliZ)
    (u v : Bus B) (huv : u ≠ v)
    (O₀ : QMat) (hNe : mgMat g O₀ (0, u) (0, v) ≠ 0) (O : QMat) :
    siteBlock (mgMat g O) u u = (mgMat g O (0, u) (0, u)) • (1 : QMat) := by
  have hNeAdj : mgMat g O₀ᴴ (0, v) (0, u) ≠ 0 := by
    have hC := congrFun (congrFun (mgMat_conjTranspose_eq g O₀) (0, v)) (0, u)
    rw [Matrix.conjTranspose_apply] at hC
    rw [← hC]; exact star_ne_zero.mpr hNe
  have hOff01 (O' : QMat) : mgMat g O' (0, u) (1, u) = 0 := by
    have h1 (X : QMat) : mgMat g X (0, u) (1, u) =
        (mgMat g O₀ (0, u) (0, v))⁻¹ * mgMat g O₀ (0, u) (1, u) * mgMat g X (0, u) (0, v) := by
      have hE := (hAllZ_mul_off_01 g hgU hAllZ u v huv X O₀).1
      have hE0 := (hAllZ_mul_off_01 g hgU hAllZ u v huv O₀ O₀).1
      have hE2 := (hAllZ_mul_off_01 g hgU hAllZ u v huv O₀ X).1
      -- `ψ_{uv}(X) * D_v(O₀)_{01} = D_u(X)_{01} * ψ_{uv}(O₀)`
      -- `ψ_{uv}(O₀) * D_v(O₀)_{01} = D_u(O₀)_{01} * ψ_{uv}(O₀)` => `D_v(O₀)_{01} = D_u(O₀)_{01}`!
      have hDv : mgMat g O₀ (0, v) (1, v) = mgMat g O₀ (0, u) (1, u) := by
        have hSub : (mgMat g O₀ (0, v) (1, v) - mgMat g O₀ (0, u) (1, u)) * mgMat g O₀ (0, u) (0, v) = 0 := by
          linear_combination hE0
        exact sub_eq_zero.mp ((mul_eq_zero.mp hSub).resolve_right hNe)
      rw [hDv] at hE
      have hMul : mgMat g X (0, u) (1, u) * mgMat g O₀ (0, u) (0, v) =
          mgMat g O₀ (0, u) (1, u) * mgMat g X (0, u) (0, v) := by linear_combination -hE
      calc mgMat g X (0, u) (1, u)
          = (mgMat g O₀ (0, u) (0, v))⁻¹ * (mgMat g X (0, u) (1, u) * mgMat g O₀ (0, u) (0, v)) := by
              rw [mul_comm (mgMat g X _ _), ← mul_assoc, inv_mul_cancel₀ hNe, one_mul]
        _ = (mgMat g O₀ (0, u) (0, v))⁻¹ * (mgMat g O₀ (0, u) (1, u) * mgMat g X (0, u) (0, v)) := by rw [hMul]
        _ = _ := by ring
    have h2 (X : QMat) : mgMat g X (0, u) (1, u) =
        (mgMat g O₀ᴴ (0, v) (0, u))⁻¹ * mgMat g O₀ᴴ (0, u) (1, u) * mgMat g X (0, v) (0, u) := by
      have hE := (hAllZ_mul_off_01 g hgU hAllZ v u huv.symm O₀ᴴ X).1
      have hMul : mgMat g O₀ᴴ (0, v) (0, u) * mgMat g X (0, u) (1, u) =
          mgMat g O₀ᴴ (0, v) (1, v) * mgMat g X (0, v) (0, u) := hE
      have hE0 := (hAllZ_mul_off_01 g hgU hAllZ v u huv.symm O₀ᴴ O₀ᴴ).1
      have hDv : mgMat g O₀ᴴ (0, v) (1, v) = mgMat g O₀ᴴ (0, u) (1, u) := by
        have hSub : (mgMat g O₀ᴴ (0, u) (1, u) - mgMat g O₀ᴴ (0, v) (1, v)) * mgMat g O₀ᴴ (0, v) (0, u) = 0 := by
          linear_combination hE0
        exact (sub_eq_zero.mp ((mul_eq_zero.mp hSub).resolve_right hNeAdj)).symm
      rw [hDv] at hMul
      calc mgMat g X (0, u) (1, u)
          = (mgMat g O₀ᴴ (0, v) (0, u))⁻¹ * (mgMat g O₀ᴴ (0, v) (0, u) * mgMat g X (0, u) (1, u)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hNeAdj, one_mul]
        _ = _ := by rw [hMul]; ring
    set α1 := (mgMat g O₀ (0, u) (0, v))⁻¹ * mgMat g O₀ (0, u) (1, u)
    set β1 := (mgMat g O₀ᴴ (0, v) (0, u))⁻¹ * mgMat g O₀ᴴ (0, u) (1, u)
    by_cases hβ : β1 = 0
    · rw [h2 O', hβ, zero_mul]
    · exfalso
      obtain ⟨X, hX⟩ := hAllZ_psi_not_prop_adj g hgU hAllZ u v huv O₀ hNe (β1⁻¹ * α1)
      have hEq := (h2 X).symm.trans (h1 X)
      apply hX
      calc mgMat g X (0, v) (0, u)
          = β1⁻¹ * (β1 * mgMat g X (0, v) (0, u)) := by rw [← mul_assoc, inv_mul_cancel₀ hβ, one_mul]
        _ = β1⁻¹ * (α1 * mgMat g X (0, u) (0, v)) := by rw [hEq]
        _ = (β1⁻¹ * α1) * mgMat g X (0, u) (0, v) := by ring
  have hOff10 (O' : QMat) : mgMat g O' (1, u) (0, u) = 0 := by
    have hC := congrFun (congrFun (mgMat_conjTranspose_eq g O'ᴴ) (1, u)) (0, u)
    rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_conjTranspose] at hC
    rw [← hC, hOff01 O'ᴴ, star_zero]
  -- Now prove `α(O) = β(O)` via `c4b_m2_mul_ker_rank1` on `δ(O) := α(O) - β(O)`!
  let α : QMat → ℂ := fun X => mgMat g X (0, u) (0, u)
  let β : QMat → ℂ := fun X => mgMat g X (1, u) (1, u)
  let δ : QMat → ℂ := fun X => α X - β X
  have hMulSub (O₁ O₂ : QMat) : δ (O₁ * O₂) = α O₁ * α O₂ - β O₁ * β O₂ := by
    have hM := mgMat_mul_eq g hgU O₁ O₂
    have h0 : α (O₁ * O₂) = α O₁ * α O₂ +
        ∑ k ∈ Finset.univ.erase u, mgMat g O₁ (0, u) (0, k) * mgMat g O₂ (0, k) (0, u) := by
      change mgMat g (O₁ * O₂) (0, u) (0, u) = _
      rw [hM, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      simp only [α, Fin.sum_univ_two, hOff01, zero_mul, add_zero]
      congr 1; refine Finset.sum_congr rfl fun k hk => ?_
      have hku : k ≠ u := (Finset.mem_erase.mp hk).1
      simp only [(hAllZ_entry_01 g hAllZ O₁ u k hku.symm).1, zero_mul, add_zero]
    have h1 : β (O₁ * O₂) = β O₁ * β O₂ +
        ∑ k ∈ Finset.univ.erase u, mgMat g O₁ (0, u) (0, k) * mgMat g O₂ (0, k) (0, u) := by
      change mgMat g (O₁ * O₂) (1, u) (1, u) = _
      rw [hM, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      simp only [β, Fin.sum_univ_two, hOff10, zero_mul, zero_add]
      congr 1; refine Finset.sum_congr rfl fun k hk => ?_
      have hku : k ≠ u := (Finset.mem_erase.mp hk).1
      simp only [(hAllZ_entry_01 g hAllZ O₁ u k hku.symm).2.1,
        (hAllZ_entry_01 g hAllZ O₁ u k hku.symm).2.2,
        (hAllZ_entry_01 g hAllZ O₂ k u hku).2.2, zero_mul, zero_add, neg_mul_neg]
    show α (O₁ * O₂) - β (O₁ * O₂) = α O₁ * α O₂ - β O₁ * β O₂
    rw [h0, h1]; ring
  have hδZero : ∀ X : QMat, δ X = 0 := by
    by_contra hEx
    push_neg at hEx
    obtain ⟨X₀, hX₀⟩ := hEx
    have hAdd : ∀ A B, δ (A + B) = δ A + δ B := fun A B => by simp [δ, α, β, mgMat_add_eq]; ring
    have hSmul : ∀ a A, δ (a • A) = a * δ A := fun a A => by simp [δ, α, β, mgMat_smul_eq]; ring
    have hOne : δ 1 = 0 := by simp [δ, α, β, mgMat_one_eq g hgU]
    have hKerMul : ∀ A B, δ A = 0 → δ B = 0 → δ (A * B) = 0 := by
      intro A B hA hB
      have hA' : α A = β A := sub_eq_zero.mp hA
      have hB' : α B = β B := sub_eq_zero.mp hB
      rw [hMulSub, hA', hB', sub_self]
    obtain ⟨em, ep, c, hem, hep, hOrth, hc, hRepr⟩ :=
      c4b_m2_mul_ker_rank1 δ hAdd hSmul hOne hKerMul ⟨X₀, hX₀⟩
    let E : QMat := fun a b => em a * star (ep b)
    have hδE : δ E ≠ 0 := by
      rw [hRepr E]
      have hSum : (∑ a : Qubit, ∑ b : Qubit, star (em a) * (em a * star (ep b)) * ep b) = 1 := by
        calc ∑ a : Qubit, ∑ b : Qubit, star (em a) * (em a * star (ep b)) * ep b
            = (∑ a : Qubit, star (em a) * em a) * (∑ b : Qubit, star (ep b) * ep b) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
          _ = 1 := by rw [hem, hep, mul_one]
      rw [hSum, mul_one]; exact hc
    have hδEH : δ Eᴴ = 0 := by
      rw [hRepr Eᴴ]
      have hSum : (∑ a : Qubit, ∑ b : Qubit, star (em a) * (Eᴴ a b) * ep b) = 0 := by
        calc ∑ a : Qubit, ∑ b : Qubit, star (em a) * (Eᴴ a b) * ep b
            = (∑ a : Qubit, star (em a) * ep a) * (∑ b : Qubit, star (em b) * ep b) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
                simp only [E, Matrix.conjTranspose_apply, star_mul', star_star]; ring
          _ = 0 := by rw [hOrth, zero_mul]
      rw [hSum, mul_zero]
    have hConj : δ Eᴴ = star (δ E) := by
      have h0 := congrFun (congrFun (mgMat_conjTranspose_eq g E) (0, u)) (0, u)
      have h1 := congrFun (congrFun (mgMat_conjTranspose_eq g E) (1, u)) (1, u)
      simp only [Matrix.conjTranspose_apply] at h0 h1
      simp only [δ, α, β, star_sub, ← h0, ← h1]
    rw [hδEH] at hConj
    exact hδE (star_eq_zero.mp hConj.symm)
  ext a b
  have hEqDiag : mgMat g O (1, u) (1, u) = mgMat g O (0, u) (0, u) :=
    (sub_eq_zero.mp (hδZero O)).symm
  rcases q_eq a with rfl | rfl <;> rcases q_eq b with rfl | rfl
  · simp [siteBlock]
  · simp [siteBlock, hOff01 O]
  · simp [siteBlock, hOff10 O]
  · simp [siteBlock, hEqDiag]

/-- **UNIVERSAL `hAllZ` PURE RANK-1 ALICE STATE & `rank(siteBlock g x u) ≤ 1` (ZERO `ZeroOffPhase`!):**
For ANY `hAllZ` unitary `g` and ANY active vertex `u` (`∃ v ≠ u, O₀, mgMat g O₀ (0, u) (0, v) ≠ 0`),
there exists a unit vector `ep : Qubit → ℂ` such that for EVERY `x : Bus B`,
`ep` annihilates the image of `siteBlock g x u` (so `siteBlock g x u` can NEVER equal `c • U`
for `c ≠ 0` and unitary `U`!). -/
theorem hAllZ_psi_rank1_pure (g : SiteGate B) (hgU : gᴴ * g = 1)
    (hAllZ : ∀ (O : QMat) (u v : Bus B), u ≠ v → ∃ z : ℂ, siteBlock (mgMat g O) u v = z • pauliZ)
    (u v : Bus B) (huv : u ≠ v)
    (O₀ : QMat) (hNe : mgMat g O₀ (0, u) (0, v) ≠ 0) :
    ∃ ep : Qubit → ℂ, (∑ a : Qubit, star (ep a) * ep a) = 1 ∧
      ∀ (x : Bus B) (b : Qubit), (∑ a : Qubit, star (ep a) * g (a, x) (b, u)) = 0 := by
  have hNeAdj : mgMat g O₀ᴴ (0, v) (0, u) ≠ 0 := by
    have hC := congrFun (congrFun (mgMat_conjTranspose_eq g O₀) (0, v)) (0, u)
    rw [Matrix.conjTranspose_apply] at hC
    rw [← hC]; exact star_ne_zero.mpr hNe
  have hDu (O : QMat) := hAllZ_diag_scalar g hgU hAllZ u v huv O₀ hNe O
  have hDv (O : QMat) := hAllZ_diag_scalar g hgU hAllZ v u huv.symm O₀ᴴ hNeAdj O
  let ψ : QMat → ℂ := fun O => mgMat g O (0, u) (0, v)
  let αu : QMat → ℂ := fun O => mgMat g O (0, u) (0, u)
  let αv : QMat → ℂ := fun O => mgMat g O (0, v) (0, v)
  have hMulPsi (O₁ O₂ : QMat) : ψ (O₁ * O₂) = αu O₁ * ψ O₂ + ψ O₁ * αv O₂ := by
    have hM := mgMat_mul_eq g hgU O₁ O₂
    have hSplit : ∀ f : Bus B → ℂ, ∑ k : Bus B, f k =
        f u + f v + ∑ k ∈ (Finset.univ.erase u).erase v, f k := by
      intro f
      have hvMem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
          ← Finset.add_sum_erase _ _ hvMem]
      ring
    have hDu01 (O : QMat) : mgMat g O (0, u) (1, u) = 0 := by
      simpa [siteBlock] using congrFun (congrFun (hDu O) 0) 1
    have hDu10 (O : QMat) : mgMat g O (1, u) (0, u) = 0 := by
      simpa [siteBlock] using congrFun (congrFun (hDu O) 1) 0
    have hDu11 (O : QMat) : mgMat g O (1, u) (1, u) = αu O := by
      simpa [siteBlock, αu] using congrFun (congrFun (hDu O) 1) 1
    have hDv01 (O : QMat) : mgMat g O (0, v) (1, v) = 0 := by
      simpa [siteBlock] using congrFun (congrFun (hDv O) 0) 1
    have hDv10 (O : QMat) : mgMat g O (1, v) (0, v) = 0 := by
      simpa [siteBlock] using congrFun (congrFun (hDv O) 1) 0
    have hDv11 (O : QMat) : mgMat g O (1, v) (1, v) = αv O := by
      simpa [siteBlock, αv] using congrFun (congrFun (hDv O) 1) 1
    have h00 : ψ (O₁ * O₂) = αu O₁ * ψ O₂ + ψ O₁ * αv O₂ +
        ∑ k ∈ (Finset.univ.erase u).erase v, mgMat g O₁ (0, u) (0, k) * mgMat g O₂ (0, k) (0, v) := by
      change mgMat g (O₁ * O₂) (0, u) (0, v) = _
      rw [hM, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
      rw [hSplit]
      simp only [Fin.sum_univ_two, hDu01, hDv10,
        (hAllZ_entry_01 g hAllZ O₁ u v huv).1, (hAllZ_entry_01 g hAllZ O₂ u v huv).2.1,
        mul_zero, add_zero]
      congr 1; refine Finset.sum_congr rfl fun k hk => ?_
      have hku : k ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp only [(hAllZ_entry_01 g hAllZ O₁ u k hku.symm).1, zero_mul, add_zero]
    have h11 : - ψ (O₁ * O₂) = - αu O₁ * ψ O₂ - ψ O₁ * αv O₂ +
        ∑ k ∈ (Finset.univ.erase u).erase v, mgMat g O₁ (0, u) (0, k) * mgMat g O₂ (0, k) (0, v) := by
      have hNeg := (hAllZ_entry_01 g hAllZ (O₁ * O₂) u v huv).2.2
      rw [← hNeg, hM, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
      rw [hSplit]
      simp only [Fin.sum_univ_two, hDu10, hDv01, hDu11, hDv11,
        (hAllZ_entry_01 g hAllZ O₁ u v huv).2.1, (hAllZ_entry_01 g hAllZ O₂ u v huv).1,
        (hAllZ_entry_01 g hAllZ O₁ u v huv).2.2, (hAllZ_entry_01 g hAllZ O₂ u v huv).2.2,
        mul_zero, zero_add]
      have hSum : ∑ k ∈ (Finset.univ.erase u).erase v,
            (mgMat g O₁ (1, u) (0, k) * mgMat g O₂ (0, k) (1, v) +
             mgMat g O₁ (1, u) (1, k) * mgMat g O₂ (1, k) (1, v)) =
          ∑ k ∈ (Finset.univ.erase u).erase v, mgMat g O₁ (0, u) (0, k) * mgMat g O₂ (0, k) (0, v) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkv : k ≠ v := (Finset.mem_erase.mp hk).1
        have hku : k ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp only [(hAllZ_entry_01 g hAllZ O₁ u k hku.symm).2.1,
          (hAllZ_entry_01 g hAllZ O₁ u k hku.symm).2.2,
          (hAllZ_entry_01 g hAllZ O₂ k v hkv).2.2, zero_mul, zero_add, neg_mul_neg]
      rw [hSum]; simp only [ψ]; ring
    linear_combination (h00 - h11) / 2
  have hAdd : ∀ A B, ψ (A + B) = ψ A + ψ B := fun A B => by simp [ψ, mgMat_add_eq]
  have hSmul : ∀ a A, ψ (a • A) = a * ψ A := fun a A => by simp [ψ, mgMat_smul_eq]
  have hOne : ψ 1 = 0 := by simp [ψ, mgMat_one_eq g hgU, huv]
  have hKerMul : ∀ A B, ψ A = 0 → ψ B = 0 → ψ (A * B) = 0 := by
    intro A B hA hB; rw [hMulPsi, hA, hB, mul_zero, zero_mul, add_zero]
  obtain ⟨em, ep, c, hem, hep, hOrth, hc, hRepr⟩ :=
    c4b_m2_mul_ker_rank1 ψ hAdd hSmul hOne hKerMul ⟨O₀, hNe⟩
  let P_em : QMat := fun a b => em a * star (em b)
  let P_ep : QMat := fun a b => ep a * star (ep b)
  let E : QMat := fun a b => em a * star (ep b)
  have hPemE : P_em * E = E := by
    ext a b; simp only [Matrix.mul_apply, P_em, E]
    calc ∑ k : Qubit, em a * star (em k) * (em k * star (ep b))
        = em a * star (ep b) * (∑ k : Qubit, star (em k) * em k) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = em a * star (ep b) := by rw [hem, mul_one]
  have hψPem : ψ P_em = 0 := by
    rw [hRepr P_em]
    have hSum : (∑ a : Qubit, ∑ b : Qubit, star (em a) * (em a * star (em b)) * ep b) = 0 := by
      calc ∑ a : Qubit, ∑ b : Qubit, star (em a) * (em a * star (em b)) * ep b
          = (∑ a : Qubit, star (em a) * em a) * (∑ b : Qubit, star (em b) * ep b) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        _ = 0 := by rw [hOrth, mul_zero]
    rw [hSum, mul_zero]
  have hψE : ψ E = c := by
    rw [hRepr E]
    have hSum : (∑ a : Qubit, ∑ b : Qubit, star (em a) * (em a * star (ep b)) * ep b) = 1 := by
      calc ∑ a : Qubit, ∑ b : Qubit, star (em a) * (em a * star (ep b)) * ep b
          = (∑ a : Qubit, star (em a) * em a) * (∑ b : Qubit, star (ep b) * ep b) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        _ = 1 := by rw [hem, hep, mul_one]
    rw [hSum, mul_one]
  have hαPem : αu P_em = 1 := by
    have hM := hMulPsi P_em E
    rw [hPemE, hψPem, hψE, zero_mul, add_zero] at hM
    have hSub : (αu P_em - 1) * c = 0 := by linear_combination -hM
    exact sub_eq_zero.mp ((mul_eq_zero.mp hSub).resolve_right hc)
  have hSumProj : P_em + P_ep = 1 := by
    -- Orthonormal basis `{em, ep}` of `ℂ²` satisfies `|em⟩⟨em| + |ep⟩⟨ep| = 1`!
    let U : QMat := fun a b => if b = 0 then em a else ep a
    have hU : Uᴴ * U = 1 := by
      ext a b
      rcases q_eq a with rfl | rfl <;> rcases q_eq b with rfl | rfl
      · simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply] using hem
      · simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply] using hOrth
      · have hO' : ∑ k : Qubit, star (ep k) * em k = 0 := by
          simpa [star_sum, star_mul', star_star, mul_comm] using congrArg star hOrth
        simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply] using hO'
      · simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply] using hep
    have hUR : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
    ext a b
    have hEntry := congrFun (congrFun hUR a) b
    simpa [U, P_em, P_ep, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using hEntry
  have hαPep : αu P_ep = 0 := by
    have h1 : αu P_em + αu P_ep = αu 1 := by
      rw [← hSumProj]; simp only [αu, mgMat_add_eq, Matrix.add_apply]
    have hOne : αu 1 = 1 := by simp [αu, mgMat_one_eq g hgU]
    rw [hαPem, hOne] at h1
    linear_combination h1
  refine ⟨ep, hep, ?_⟩
  intro x b
  have hEntry0 : mgMat g P_ep (b, u) (b, u) = 0 := by
    have hD := congrFun (congrFun (hDu P_ep) b) b
    simpa [siteBlock, αu, hαPep] using hD
  have hExpand : mgMat g P_ep (b, u) (b, u) =
      ∑ y : Bus B,
        star (∑ a : Qubit, star (ep a) * g (a, y) (b, u)) *
        (∑ a : Qubit, star (ep a) * g (a, y) (b, u)) := by
    change (gᴴ * (P_ep ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (b, u) (b, u) = _
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hL :
        (∑ a1 : Qubit, (gᴴ * (P_ep ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (b, u) (a1, y) * g (a1, y) (b, u)) =
        ∑ a1 : Qubit, ∑ a2 : Qubit,
          star (g (a2, y) (b, u)) * (ep a2 * star (ep a1)) * g (a1, y) (b, u) := by
      refine Finset.sum_congr rfl fun a1 _ => ?_
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have hS1 : ∀ a2 : Qubit,
          (∑ y2 : Bus B, gᴴ (b, u) (a2, y2) * (P_ep ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) (a2, y2) (a1, y)) =
          star (g (a2, y) (b, u)) * (ep a2 * star (ep a1)) := by
        intro a2
        rw [Finset.sum_eq_single y]
        · simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, P_ep]
        · intro y2 _ hy2; simp [Matrix.kroneckerMap_apply, hy2]
        · intro hy; exact (hy (Finset.mem_univ y)).elim
      simp_rw [hS1]; rw [Finset.sum_mul]
    rw [hL, star_sum, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a2 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    simp only [star_mul', star_star]; ring
  rw [hExpand] at hEntry0
  have hRe : (∑ y : Bus B, Complex.normSq (∑ a : Qubit, star (ep a) * g (a, y) (b, u))) = 0 := by
    have h1 := congrArg Complex.re hEntry0
    rw [Complex.zero_re, Complex.re_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hx0 : Complex.normSq (∑ a : Qubit, star (ep a) * g (a, x) (b, u)) = 0 := by
    have hAll := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => Complex.normSq_nonneg _)).mp hRe
    exact hAll x (Finset.mem_univ x)
  exact Complex.normSq_eq_zero.mp hx0

end Section1HAllZClassification

/-! ## Section 2: Callback 1a Complete Closure (`ZeroOffPhaseOnOrder c0 + 2 ≤ edgeCount + Inactive Bob + hAllZ`) -/

section Section2Callback1a

variable {B : Type} [Fintype B] [DecidableEq B]

/-- Column-monomial product action of a global gate `W` on vertex `v ↦ y` with product unitary `UA ⊗ UB`. -/
private def ColMonomial (W : Gate (Bus B)) (v y : Bus B) (UA UB : QMat) : Prop :=
  UAᴴ * UA = 1 ∧ UBᴴ * UB = 1 ∧
  ∀ (a1 b1 a2 b2 : Qubit) (m : Bus B),
    W ((a1, b1), m) ((a2, b2), v) = if m = y then UA a1 a2 * UB b1 b2 else 0

omit [Fintype B] in
private lemma colMonomial_one (v : Bus B) :
    ColMonomial (1 : Gate (Bus B)) v v 1 1 := by
  refine ⟨by simp, by simp, fun a1 b1 a2 b2 m => ?_⟩
  by_cases hm : m = v <;> by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;>
    simp [Matrix.one_apply, hm, ha, hb]

private lemma colMonomial_mul_liftA (W : Gate (Bus B)) (gA : SiteGate B)
    (v y y' : Bus B) (UA UB Ay : QMat)
    (hW : ColMonomial W v y UA UB)
    (hAyU : Ayᴴ * Ay = 1)
    (hColA : ∀ a m b, gA (a, m) (b, y) = if m = y' then Ay a b else 0) :
    ColMonomial (localLiftA gA * W) v y' (Ay * UA) UB := by
  refine ⟨?_, hW.2.1, ?_⟩
  · calc (Ay * UA)ᴴ * (Ay * UA) = UAᴴ * (Ayᴴ * Ay) * UA := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hAyU, Matrix.mul_one, hW.1]
  · intro a1 b1 a2 b2 m
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y]
    · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b1]
      · simp only [localLiftA_apply, ↓reduceIte, one_mul, hColA, hW.2.2]
        by_cases hm : m = y'
        · subst hm; simp only [↓reduceIte, Matrix.mul_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by ring
        · simp [hm]
      · intro b _ hb
        refine Finset.sum_eq_zero fun a _ => by simp [localLiftA_apply, Ne.symm hb]
      · intro hb; exact (hb (Finset.mem_univ b1)).elim
    · intro k _ hk
      refine Finset.sum_eq_zero fun p _ => ?_
      rcases p with ⟨a, b⟩
      rw [hW.2.2 a b a2 b2 k, if_neg hk, mul_zero]
    · intro hy; exact (hy (Finset.mem_univ y)).elim

private lemma colMonomial_mul_liftB (W : Gate (Bus B)) (gB : SiteGate B)
    (v y : Bus B) (UA UB : QMat)
    (hW : ColMonomial W v y UA UB)
    (π : Bus B ≃ Bus B) (V : Bus B → QMat) (hV : ∀ i, (V i)ᴴ * V i = 1)
    (hForm : ∀ b' j b i, gB (b', j) (b, i) = if j = π i then V i b' b else 0) :
    ColMonomial (localLiftB gB * W) v (π y) UA (V y * UB) := by
  refine ⟨hW.1, ?_, ?_⟩
  · calc (V y * UB)ᴴ * (V y * UB) = UBᴴ * ((V y)ᴴ * V y) * UB := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hV y, Matrix.mul_one, hW.2.1]
  · intro a1 b1 a2 b2 m
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single a1]
      · simp only [localLiftB_apply, ↓reduceIte, one_mul, hForm, hW.2.2]
        by_cases hm : m = π y
        · subst hm; simp only [↓reduceIte, Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
        · simp [hm]
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => by simp [localLiftB_apply, Ne.symm ha]
      · intro ha; exact (ha (Finset.mem_univ a1)).elim
    · intro k _ hk
      refine Finset.sum_eq_zero fun p _ => ?_
      rcases p with ⟨a, b⟩
      rw [hW.2.2 a b a2 b2 k, if_neg hk, mul_zero]
    · intro hy; exact (hy (Finset.mem_univ y)).elim

private lemma colMonomial_wholeCompProj (W : Gate (Bus B))
    (S : Finset (Bus B)) (f : Bus B → Bus B)
    (hfInj : ∀ v1 ∈ S, ∀ v2 ∈ S, f v1 = f v2 → v1 = v2)
    (hCol : ∀ v ∈ S, ∃ UA UB : QMat, ColMonomial W v (f v) UA UB) :
    W * wholeCompProj S * Wᴴ = wholeCompProj (S.image f) := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hInner :
      (∑ p : Path, ∑ v : Bus B,
        (W * wholeCompProj S) ((a1, b1), m1) (p, v) * Wᴴ (p, v) ((a2, b2), m2)) =
      ∑ v ∈ S, ∑ a : Qubit, ∑ b : Qubit,
        W ((a1, b1), m1) ((a, b), v) * star (W ((a2, b2), m2) ((a, b), v)) := by
    rw [Finset.sum_comm, ← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun v hv => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hWS : (W * wholeCompProj S) ((a1, b1), m1) ((a, b), v) = W ((a1, b1), m1) ((a, b), v) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (a, b)]
        · rw [Finset.sum_eq_single v]
          · simp [wholeCompProj, mediatorSupportProj, Matrix.kroneckerMap_apply, hv]
          · intro k _ hk; simp [wholeCompProj, mediatorSupportProj, Matrix.kroneckerMap_apply, hk]
          · intro hvu; exact (hvu (Finset.mem_univ v)).elim
        · intro q _ hq
          refine Finset.sum_eq_zero fun k _ => by
            simp [wholeCompProj, mediatorSupportProj, Matrix.kroneckerMap_apply, hq]
        · intro hq; exact (hq (Finset.mem_univ (a, b))).elim
      rw [hWS, Matrix.conjTranspose_apply]
    · intro v _ hvNot
      refine Finset.sum_eq_zero fun p _ => ?_
      have hWS0 : (W * wholeCompProj S) ((a1, b1), m1) (p, v) = 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : k = v
        · subst hk; simp [wholeCompProj, mediatorSupportProj, Matrix.kroneckerMap_apply, hvNot]
        · simp [wholeCompProj, mediatorSupportProj, Matrix.kroneckerMap_apply, hk]
      rw [hWS0, zero_mul]
  rw [hInner]
  have hTerm (v : Bus B) (hv : v ∈ S) :
      (∑ a : Qubit, ∑ b : Qubit,
        W ((a1, b1), m1) ((a, b), v) * star (W ((a2, b2), m2) ((a, b), v))) =
      if m1 = f v ∧ m2 = f v ∧ a1 = a2 ∧ b1 = b2 then 1 else 0 := by
    obtain ⟨UA, UB, hUA, hUB, hW⟩ := hCol v hv
    have hUAR : UA * UAᴴ = 1 := mul_eq_one_comm.mp hUA
    have hUBR : UB * UBᴴ = 1 := mul_eq_one_comm.mp hUB
    by_cases hm1 : m1 = f v
    · by_cases hm2 : m2 = f v
      · simp only [hW, hm1, hm2, ↓reduceIte, true_and]
        have hFac :
            (∑ a : Qubit, ∑ b : Qubit, UA a1 a * UB b1 b * star (UA a2 a * UB b2 b)) =
            (UA * UAᴴ) a1 a2 * (UB * UBᴴ) b1 b2 := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, star_mul']; ring
        rw [hFac, hUAR, hUBR]
        by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [Matrix.one_apply, ha, hb]
      · simp only [hW, hm1, hm2, ↓reduceIte, false_and, and_false, star_zero, mul_zero, Finset.sum_const_zero]
    · simp only [hW, hm1, ↓reduceIte, false_and, zero_mul, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl hTerm]
  by_cases hMem : m1 ∈ S.image f
  · obtain ⟨v0, hv0S, hv0Eq⟩ := Finset.mem_image.mp hMem
    rw [Finset.sum_eq_single v0]
    · by_cases hm : m1 = m2
      · subst hm
        by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;>
          simp only [wholeCompProj, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.one_apply,
            Matrix.diagonal_apply, Prod.mk.injEq, hMem, hv0Eq, ha, hb, ↓reduceIte, mul_one,
            and_self, and_true, and_false]
      · have hne2 : m2 ≠ f v0 := fun eq => hm (hv0Eq.symm.trans eq.symm)
        simp [wholeCompProj, mediatorSupportProj, Matrix.kroneckerMap_apply, hm, hne2]
    · intro v hvS hvv0
      have hne1 : m1 ≠ f v := fun eq => hvv0 (hfInj v hvS v0 hv0S (eq.symm.trans hv0Eq.symm))
      simp [hne1]
    · intro hNot; exact (hNot hv0S).elim
  · have hSum0 : (∑ v ∈ S, if m1 = f v ∧ m2 = f v ∧ a1 = a2 ∧ b1 = b2 then (1 : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      have hne1 : m1 ≠ f v := fun eq => hMem (Finset.mem_image.mpr ⟨v, hv, eq.symm⟩)
      simp [hne1]
    rw [hSum0]
    by_cases hm : m1 = m2
    · subst hm
      by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;>
        simp only [wholeCompProj, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Matrix.diagonal_apply, Prod.mk.injEq, hMem, ha, hb, ↓reduceIte, mul_zero,
          and_self, and_true, and_false]
    · simp only [wholeCompProj, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
        hm, ↓reduceIte, mul_zero]

private lemma localCircuit_append_singleton (L : List (LocalLetter B)) (l : LocalLetter B) :
    localCircuit (L ++ [l]) = l.toMatrix * localCircuit L := by
  induction L with
  | nil => simp [localCircuit]
  | cons a tl ih =>
    simp only [List.cons_append, localCircuit, ih, Matrix.mul_assoc]

private lemma localCircuit_mem_G [Nonempty B] (ctx : QuantumContext B)
    (L : List (LocalLetter B)) (hL : ∀ l ∈ L, l.toMatrix ∈ ctx.G) :
    localCircuit L ∈ ctx.G := by
  induction L with
  | nil =>
    have h1 : (1 : Gate (Bus B)) ∈ ctx.G := by
      have hU := (ctx.hG_unit _ ctx.hD_mem).1
      rw [← hU]
      exact ctx.hG_mul _ (ctx.hG_adj _ ctx.hD_mem) _ ctx.hD_mem
    simpa [localCircuit] using h1
  | cons a tl ih =>
    simp only [localCircuit]
    exact ctx.hG_mul _ (ih (fun x hx => hL x (List.mem_cons_of_mem a hx))) _ (hL a (List.mem_cons_self ..))

/-- Trace evaluation of `((OA ⊗ OB) * partialTraceRight (U * (ω ⊗ Matrix.single w v 1) * Uᴴ)).trace`. -/
private lemma trace_partialTraceRight_single [Nonempty B] (ctx : QuantumContext B)
    (U : Gate (Bus B)) (OA OB : QMat) (v w : Bus B) :
    ((OA ⊗ₖ OB) * partialTraceRight (U * (ctx.ω.matrix ⊗ₖ Matrix.single w v (1 : ℂ)) * Uᴴ)).trace =
    ∑ p1 : Path, ∑ p2 : Path,
      ctx.ω.matrix p1 p2 *
        (Uᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * U) (p2, v) (p1, w) := by
  have h1 :
      ((OA ⊗ₖ OB) * partialTraceRight (U * (ctx.ω.matrix ⊗ₖ Matrix.single w v (1 : ℂ)) * Uᴴ)).trace =
      ∑ p2 : Path, ∑ p1 : Path, ∑ m : Bus B,
        (OA ⊗ₖ OB) p2 p1 * (U * (ctx.ω.matrix ⊗ₖ Matrix.single w v (1 : ℂ)) * Uᴴ) (p1, m) (p2, m) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, partialTraceRight]
    refine Finset.sum_congr rfl fun p2 _ => Finset.sum_congr rfl fun p1 _ => by rw [Finset.mul_sum]
  rw [h1]
  have hEntry (p1 p2 : Path) (m : Bus B) :
      (U * (ctx.ω.matrix ⊗ₖ Matrix.single w v (1 : ℂ)) * Uᴴ) (p1, m) (p2, m) =
      ∑ q1 : Path, ∑ q2 : Path,
        U (p1, m) (q1, w) * ctx.ω.matrix q1 q2 * Uᴴ (q2, v) (p2, m) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hR :
        (∑ q2 : Path, ∑ k : Bus B,
          (U * (ctx.ω.matrix ⊗ₖ Matrix.single w v (1 : ℂ))) (p1, m) (q2, k) * Uᴴ (q2, k) (p2, m)) =
        ∑ q2 : Path,
          (U * (ctx.ω.matrix ⊗ₖ Matrix.single w v (1 : ℂ))) (p1, m) (q2, v) * Uᴴ (q2, v) (p2, m) := by
      refine Finset.sum_congr rfl fun q2 _ => ?_
      rw [Finset.sum_eq_single v]
      · intro k _ hk
        have h0 : (U * (ctx.ω.matrix ⊗ₖ Matrix.single w v (1 : ℂ))) (p1, m) (q2, k) = 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun q1 _ => Finset.sum_eq_zero fun k1 _ => by
            simp [Matrix.kroneckerMap_apply, Ne.symm hk]
        rw [h0, zero_mul]
      · intro hv; exact (hv (Finset.mem_univ v)).elim
    rw [hR]
    have hL (q2 : Path) :
        (U * (ctx.ω.matrix ⊗ₖ Matrix.single w v (1 : ℂ))) (p1, m) (q2, v) =
        ∑ q1 : Path, U (p1, m) (q1, w) * ctx.ω.matrix q1 q2 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun q1 _ => ?_
      rw [Finset.sum_eq_single w]
      · simp [Matrix.kroneckerMap_apply]
      · intro k1 _ hk1; simp [Matrix.kroneckerMap_apply, Ne.symm hk1]
      · intro hw; exact (hw (Finset.mem_univ w)).elim
    simp_rw [hL, Finset.sum_mul]
    rw [Finset.sum_comm]
  simp_rw [hEntry]
  have hRHS (q1 q2 : Path) :
      (Uᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * U) (q2, v) (q1, w) =
      ∑ p2 : Path, ∑ p1 : Path, ∑ m : Bus B,
        Uᴴ (q2, v) (p2, m) * (OA ⊗ₖ OB) p2 p1 * U (p1, m) (q1, w) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hMid (p1 : Path) (m : Bus B) :
        (Uᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (q2, v) (p1, m) =
        ∑ p2 : Path, Uᴴ (q2, v) (p2, m) * (OA ⊗ₖ OB) p2 p1 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p2 _ => ?_
      rw [Finset.sum_eq_single m]
      · simp [Matrix.kroneckerMap_apply]
      · intro m2 _ hm2; simp [Matrix.kroneckerMap_apply, hm2]
      · intro hm; exact (hm (Finset.mem_univ m)).elim
    simp_rw [hMid, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc ∑ m : Bus B, ∑ p1 : Path, ∑ p2 : Path,
            Uᴴ (q2, v) (p2, m) * (OA ⊗ₖ OB) p2 p1 * U (p1, m) (q1, w)
        = ∑ m : Bus B, ∑ p2 : Path, ∑ p1 : Path,
            Uᴴ (q2, v) (p2, m) * (OA ⊗ₖ OB) p2 p1 * U (p1, m) (q1, w) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p2 : Path, ∑ m : Bus B, ∑ p1 : Path,
            Uᴴ (q2, v) (p2, m) * (OA ⊗ₖ OB) p2 p1 * U (p1, m) (q1, w) := Finset.sum_comm
      _ = ∑ p2 : Path, ∑ p1 : Path, ∑ m : Bus B,
            Uᴴ (q2, v) (p2, m) * (OA ⊗ₖ OB) p2 p1 * U (p1, m) (q1, w) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hRAll :
      (∑ p1 : Path, ∑ p2 : Path,
        ctx.ω.matrix p1 p2 * (Uᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * U) (p2, v) (p1, w)) =
      ∑ q1 : Path, ∑ q2 : Path, ∑ p2 : Path, ∑ p1 : Path, ∑ m : Bus B,
        ctx.ω.matrix q1 q2 * (Uᴴ (q2, v) (p2, m) * (OA ⊗ₖ OB) p2 p1 * U (p1, m) (q1, w)) := by
    simp_rw [hRHS, Finset.mul_sum]
  rw [hRAll]
  calc ∑ p2 : Path, ∑ p1 : Path, ∑ m : Bus B,
          (OA ⊗ₖ OB) p2 p1 *
            ∑ q1 : Path, ∑ q2 : Path, U (p1, m) (q1, w) * ctx.ω.matrix q1 q2 * Uᴴ (q2, v) (p2, m)
      = ∑ p2 : Path, ∑ p1 : Path, ∑ m : Bus B, ∑ q1 : Path, ∑ q2 : Path,
          ctx.ω.matrix q1 q2 * (Uᴴ (q2, v) (p2, m) * (OA ⊗ₖ OB) p2 p1 * U (p1, m) (q1, w)) := by
        refine Finset.sum_congr rfl fun p2 _ => Finset.sum_congr rfl fun p1 _ =>
          Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q1 _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q2 _ => by ring
    _ = ∑ p2 : Path, ∑ p1 : Path, ∑ q1 : Path, ∑ m : Bus B, ∑ q2 : Path,
          ctx.ω.matrix q1 q2 * (Uᴴ (q2, v) (p2, m) * (OA ⊗ₖ OB) p2 p1 * U (p1, m) (q1, w)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ p2 : Path, ∑ q1 : Path, ∑ p1 : Path, ∑ q2 : Path, ∑ m : Bus B,
          ctx.ω.matrix q1 q2 * (Uᴴ (q2, v) (p2, m) * (OA ⊗ₖ OB) p2 p1 * U (p1, m) (q1, w)) :=
        Finset.sum_congr rfl fun _ _ => by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ q1 : Path, ∑ p2 : Path, ∑ q2 : Path, ∑ p1 : Path, ∑ m : Bus B,
          ctx.ω.matrix q1 q2 * (Uᴴ (q2, v) (p2, m) * (OA ⊗ₖ OB) p2 p1 * U (p1, m) (q1, w)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ q1 : Path, ∑ q2 : Path, ∑ p2 : Path, ∑ p1 : Path, ∑ m : Bus B,
          ctx.ω.matrix q1 q2 * (Uᴴ (q2, v) (p2, m) * (OA ⊗ₖ OB) p2 p1 * U (p1, m) (q1, w)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma sum_omega_tensor_eq_trace_sliceB [Nonempty B] (ctx : QuantumContext B) (A Bmat : QMat) :
    (∑ p1 : Path, ∑ p2 : Path, ctx.ω.matrix p1 p2 * (A p2.1 p1.1 * Bmat p2.2 p1.2)) =
    (Bmat * sliceB ctx A).trace := by
  simp only [Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    sliceB, sliceA_r3, QuantumContext.swap, Density.reindex, Matrix.submatrix_apply,
    Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, Fin.sum_univ_two]
  ring

/-- Mediator block of `(localLiftA gA)ᴴ * ((OA ⊗ OB) ⊗ 1) * localLiftA gA`. -/
private lemma liftA_conj_tensor_entry (gA : SiteGate B) (OA OB : QMat)
    (z u : Bus B) (a1 b1 a2 b2 : Qubit) :
    ((localLiftA gA)ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA gA)
      ((a1, b1), z) ((a2, b2), u) =
    siteBlock (mgMat gA OA) z u a1 a2 * OB b1 b2 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hMid (q : Path) (m : Bus B) :
      ((localLiftA gA)ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) ((a1, b1), z) (q, m) =
      ∑ a3 : Qubit, star (gA (a3, m) (a1, z)) * (OA a3 q.1 * OB b1 q.2) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m]
    · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b1]
      · refine Finset.sum_congr rfl fun a3 _ => by
          simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
      · intro b3 _ hb3; refine Finset.sum_eq_zero fun a3 _ => by
          simp [Matrix.conjTranspose_apply, hb3]
      · intro hb; exact (hb (Finset.mem_univ b1)).elim
    · intro m3 _ hm3; refine Finset.sum_eq_zero fun q3 _ => by simp [Matrix.kroneckerMap_apply, hm3]
    · intro hm; exact (hm (Finset.mem_univ m)).elim
  simp_rw [hMid]; rw [Finset.sum_comm]
  have hS (m : Bus B) :
      (∑ q : Path,
        (∑ a3 : Qubit, star (gA (a3, m) (a1, z)) * (OA a3 q.1 * OB b1 q.2)) *
          localLiftA gA (q, m) ((a2, b2), u)) =
      (∑ a4 : Qubit, ∑ a3 : Qubit, star (gA (a3, m) (a1, z)) * OA a3 a4 * gA (a4, m) (a2, u)) *
        OB b1 b2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b2]
    · simp only [HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply, ↓reduceIte, Fin.sum_univ_two]; ring
    · intro b4 _ hb4; refine Finset.sum_eq_zero fun a4 _ => by simp [hb4]
    · intro hb; exact (hb (Finset.mem_univ b2)).elim
  simp_rw [hS, ← Finset.sum_mul]
  congr 1
  simp only [siteBlock, mgMat]
  symm
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a4 _ => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m]
  · rw [Finset.sum_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a3 _ => by
      simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
  · intro m3 _ hm3; refine Finset.sum_eq_zero fun a3 _ => by simp [Matrix.kroneckerMap_apply, hm3]
  · intro hm; exact (hm (Finset.mem_univ m)).elim

/-- Mediator block `(v, w)` of `(localLiftA gA * W)ᴴ * ((OA ⊗ OB) ⊗ 1) * (localLiftA gA * W)` when
`W` is column-monomial on both `v ↦ z` and `w ↦ u`. -/
private lemma conj_liftA_mul_colMonomial_entry (gA : SiteGate B) (W : Gate (Bus B))
    (v w z u : Bus B) (UA UB UA' UB' OA OB : QMat)
    (hv : ColMonomial W v z UA UB) (hw : ColMonomial W w u UA' UB')
    (p2 p1 : Path) :
    ((localLiftA gA * W)ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (localLiftA gA * W))
      (p2, v) (p1, w) =
    (UAᴴ * siteBlock (mgMat gA OA) z u * UA') p2.1 p1.1 * (UBᴴ * OB * UB') p2.2 p1.2 := by
  have hAssoc :
      (localLiftA gA * W)ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (localLiftA gA * W) =
      Wᴴ * ((localLiftA gA)ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA gA) * W := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hAssoc, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single u]
  · rw [Fintype.sum_prod_type]
    have hLeft (a4 b4 : Qubit) :
        (Wᴴ * ((localLiftA gA)ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA gA))
          (p2, v) ((a4, b4), u) =
        ∑ a3 : Qubit, ∑ b3 : Qubit,
          star (UA a3 p2.1 * UB b3 p2.2) * (siteBlock (mgMat gA OA) z u a3 a4 * OB b3 b4) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single z]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a3 _ => Finset.sum_congr rfl fun b3 _ => ?_
        rw [Matrix.conjTranspose_apply, hv.2.2 a3 b3 p2.1 p2.2 z, if_pos rfl, liftA_conj_tensor_entry]
      · intro k _ hk; refine Finset.sum_eq_zero fun q _ => ?_
        rcases q with ⟨a3, b3⟩
        rw [Matrix.conjTranspose_apply, hv.2.2 a3 b3 p2.1 p2.2 k, if_neg hk, star_zero, zero_mul]
      · intro hz; exact (hz (Finset.mem_univ z)).elim
    simp_rw [hLeft]
    simp only [hw.2.2, ↓reduceIte, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, star_mul']; ring
  · intro k _ hk; refine Finset.sum_eq_zero fun q _ => ?_
    rcases q with ⟨a4, b4⟩
    rw [hw.2.2 a4 b4 p1.1 p1.2 k, if_neg hk, mul_zero]
  · intro hu; exact (hu (Finset.mem_univ u)).elim

private lemma colMonomial_mul_D [Nonempty B] (ctx : QuantumContext B) (W : Gate (Bus B))
    (v z : Bus B) (UA UB : QMat) (hW : ColMonomial W v z UA UB) :
    ColMonomial (W * sharedTemporalOp ctx.LA ctx.LB) v z (UA * ctx.LA v.1) (UB * ctx.LB v.1) := by
  refine ⟨?_, ?_, ?_⟩
  · calc (UA * ctx.LA v.1)ᴴ * (UA * ctx.LA v.1)
        = (ctx.LA v.1)ᴴ * (UAᴴ * UA) * ctx.LA v.1 := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hW.1, Matrix.mul_one, (ctx.hLA_unit v.1).1]
  · calc (UB * ctx.LB v.1)ᴴ * (UB * ctx.LB v.1)
        = (ctx.LB v.1)ᴴ * (UBᴴ * UB) * ctx.LB v.1 := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hW.2.1, Matrix.mul_one, (ctx.hLB_unit v.1).1]
  · intro a1 b1 a2 b2 m
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single v]
    · rw [Fintype.sum_prod_type]
      simp_rw [hW.2.2 _ _ _ _ m]
      by_cases hm : m = z
      · subst hm
        rcases q_eq v.1 with hv0 | hv1
        · simp only [↓reduceIte, sharedTemporalOp, orderProj, Matrix.add_apply, Matrix.kroneckerMap_apply,
            Matrix.diagonal_apply, hv0, Fin.zero_ne_one, mul_one, mul_zero, add_zero,
            Matrix.mul_apply, Fin.sum_univ_two]; ring
        · simp only [↓reduceIte, sharedTemporalOp, orderProj, Matrix.add_apply, Matrix.kroneckerMap_apply,
            Matrix.diagonal_apply, hv1, Fin.zero_ne_one.symm, mul_one, mul_zero, zero_add,
            Matrix.mul_apply, Fin.sum_univ_two]; ring
      · simp [hm]
    · intro k _ hk; refine Finset.sum_eq_zero fun q _ => by
        simp [sharedTemporalOp, orderProj, Matrix.kroneckerMap_apply, hk]
    · intro hv; exact (hv (Finset.mem_univ v)).elim

omit [Fintype B] [DecidableEq B] in
private lemma rank1_ep_not_mul_adj_scalar (Bx : QMat) (c : ℂ) (hcNe : c ≠ 0)
    (hBxBxH : Bx * Bxᴴ = c • (1 : QMat))
    (ep : Qubit → ℂ) (hep : (∑ a : Qubit, star (ep a) * ep a) = 1)
    (hAnnEp : ∀ b : Qubit, (∑ a : Qubit, star (ep a) * Bx a b) = 0) : False := by
  have hQuad0 : (∑ a : Qubit, ∑ a' : Qubit, star (ep a) * (Bx * Bxᴴ) a a' * ep a') = 0 := by
    have h0 := hAnnEp 0
    have h1 := hAnnEp 1
    simp only [Fin.sum_univ_two] at h0 h1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    linear_combination (star (Bx 0 0) * ep 0 + star (Bx 1 0) * ep 1) * h0 +
      (star (Bx 0 1) * ep 0 + star (Bx 1 1) * ep 1) * h1
  rw [hBxBxH] at hQuad0
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.sum_univ_two, ↓reduceIte,
    Fin.zero_ne_one, Fin.zero_ne_one.symm, mul_one, mul_zero] at hQuad0
  simp only [Fin.sum_univ_two] at hep
  have hc0 : c = 0 := by linear_combination hQuad0 - c * hep
  exact hcNe hc0

/-- **KILL LEMMA A (`c2_hAllZ_colMonomial_pair_ordC1_false`):**
If `W ∈ ctx.G` is column-monomial on `v ↦ z` (`v.1 = c1`) AND `w ↦ u` (`v ≠ w`), and `gA₂ ∈ ctx.G`
is an `hAllZ` gate with nonzero `(z, u)` block (`z ≠ u`), then `False`! -/
private lemma c2_hAllZ_colMonomial_pair_ordC1_false [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (c0 c1 : Qubit) (hc01 : c0 ≠ c1)
    (hPc0 : ∃ w : ℂ, (ctx.LA c0)ᴴ * pauliZ * ctx.LA c0 = w • pauliZ)
    (hNotPc1 : ∀ w : ℂ, (ctx.LA c1)ᴴ * pauliZ * ctx.LA c1 ≠ w • pauliZ)
    (hAllZ : ∀ (g : SiteGate B) (O : QMat) (x y : Bus B),
      localLiftA g ∈ ctx.G → x ≠ y → ∃ z : ℂ, siteBlock (mgMat g O) x y = z • pauliZ)
    (W : Gate (Bus B)) (hWmem : W ∈ ctx.G)
    (v w z u : Bus B) (hv1 : v.1 = c1) (hvw : v ≠ w) (hzu : z ≠ u)
    (UA UB UA' UB' : QMat) (hv : ColMonomial W v z UA UB) (hw : ColMonomial W w u UA' UB')
    (gA₂ : SiteGate B) (hgA₂ : localLiftA gA₂ ∈ ctx.G)
    (O₀ : QMat) (hNe : mgMat gA₂ O₀ (0, z) (0, u) ≠ 0) :
    False := by
  have hgA₂U : gA₂ᴴ * gA₂ = 1 := localLiftA_unitary_left gA₂ (ctx.hG_unit _ hgA₂).1
  have hP : (∃ a : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = a • pauliZ) ∨
            (∃ a : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 = a • pauliZ) := by
    rcases q_eq c0 with rfl | rfl
    · exact Or.inl hPc0
    · exact Or.inr hPc0
  have hNotP01 : ∀ a : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ a • pauliZ :=
    eq_tilted_not_P01_of_P00_or_P11 ctx hP
  have hNotP10 : ∀ a : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 0 ≠ a • pauliZ := by
    intro a ha
    have hAdj := congrArg Matrix.conjTranspose ha
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_smul, pauliZ_conjTranspose, Matrix.mul_assoc] at hAdj
    exact hNotP01 (star a) (by simpa only [Matrix.mul_assoc] using hAdj)
  have hNotClockVW : ∀ a : ℂ, (ctx.LA v.1)ᴴ * pauliZ * ctx.LA w.1 ≠ a • pauliZ := by
    rw [hv1]
    by_cases hw1 : w.1 = c1
    · rw [hw1]; exact hNotPc1
    · have hw0 : w.1 = c0 := by
        rcases q_eq c0 with rfl | rfl <;> rcases q_eq c1 with rfl | rfl <;>
          rcases q_eq w.1 with hw' | hw' <;>
          first | exact (hc01 rfl).elim | exact (hw1 hw').elim | exact hw'
      rw [hw0]
      rcases q_eq c0 with rfl | rfl <;> rcases q_eq c1 with rfl | rfl <;>
        first | exact (hc01 rfl).elim | exact hNotP01 | exact hNotP10
  have hU1mem : localLiftA gA₂ * W ∈ ctx.G := ctx.hG_mul _ hgA₂ _ hWmem
  have hU2mem : localLiftA gA₂ * (W * sharedTemporalOp ctx.LA ctx.LB) ∈ ctx.G :=
    ctx.hG_mul _ hgA₂ _ (ctx.hG_mul _ hWmem _ ctx.hD_mem)
  have hvD := colMonomial_mul_D ctx W v z UA UB hv
  have hwD := colMonomial_mul_D ctx W w u UA' UB' hw
  have hSBzu (O : QMat) : siteBlock (mgMat gA₂ O) z u = (mgMat gA₂ O (0, z) (0, u)) • pauliZ :=
    hAllZ_block_eq gA₂ (fun O' x y hxy => hAllZ gA₂ O' x y hgA₂ hxy) O z u hzu
  have hSBuz (O : QMat) : siteBlock (mgMat gA₂ O) u z = (mgMat gA₂ O (0, u) (0, z)) • pauliZ :=
    hAllZ_block_eq gA₂ (fun O' x y hxy => hAllZ gA₂ O' x y hgA₂ hxy) O u z hzu.symm
  by_cases hOff : h.H v w = 0
  · have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single w v (1 : ℂ)) := by
      rw [h.kernel]
      refine ⟨fun k => ?_, ?_⟩
      · simp only [Matrix.single_apply]
        by_cases hk : w = k
        · subst hk; simp [hvw]
        · simp [hk]
      · simp [Matrix.trace_mul_single, hOff]
    have hM1Z : ∃ α : ℂ, UAᴴ * pauliZ * UA' = α • pauliZ := by
      rw [← sliceB_eq_zero_iff ctx h]
      ext b1 b2
      have hAnn := (ctx.hAnn _ hU1mem _ hKer).1
      let OB : QMat := UB * Matrix.single b2 b1 (1 : ℂ) * UB'ᴴ
      have hOB : UBᴴ * OB * UB' = Matrix.single b2 b1 (1 : ℂ) := by
        calc UBᴴ * (UB * Matrix.single b2 b1 (1 : ℂ) * UB'ᴴ) * UB'
            = (UBᴴ * UB) * Matrix.single b2 b1 (1 : ℂ) * (UB'ᴴ * UB') := by simp only [Matrix.mul_assoc]
          _ = Matrix.single b2 b1 (1 : ℂ) := by rw [hv.2.1, hw.2.1, Matrix.one_mul, Matrix.mul_one]
      have hTr0 : ((O₀ ⊗ₖ OB) * partialTraceRight
          ((localLiftA gA₂ * W) * (ctx.ω.matrix ⊗ₖ Matrix.single w v (1 : ℂ)) *
            (localLiftA gA₂ * W)ᴴ)).trace = 0 := by rw [hAnn, Matrix.mul_zero, Matrix.trace_zero]
      rw [trace_partialTraceRight_single] at hTr0
      simp_rw [conj_liftA_mul_colMonomial_entry gA₂ W v w z u UA UB UA' UB' O₀ OB hv hw, hSBzu, hOB,
        Matrix.mul_smul, Matrix.smul_mul] at hTr0
      rw [sum_omega_tensor_eq_trace_sliceB, sliceB_smul, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, Matrix.trace_mul_comm, Matrix.trace_mul_single, MulOpposite.op_one, one_smul] at hTr0
      exact (mul_eq_zero.mp hTr0).resolve_left hNe
    obtain ⟨α, hαEq⟩ := hM1Z
    have hαNe : α ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hαEq
      have hZ0 : (pauliZ : QMat) = 0 := by
        calc (pauliZ : QMat) = (UA * UAᴴ) * pauliZ * (UA' * UA'ᴴ) := by
                rw [mul_eq_one_comm.mp hv.1, mul_eq_one_comm.mp hw.1, Matrix.one_mul, Matrix.mul_one]
          _ = UA * (UAᴴ * pauliZ * UA') * UA'ᴴ := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hαEq, Matrix.mul_zero, Matrix.zero_mul]
      have h00 := congrFun (congrFun hZ0 0) 0; simp [pauliZ] at h00
    have hM2Z : ∃ β : ℂ, (ctx.LA v.1)ᴴ * (UAᴴ * pauliZ * UA') * ctx.LA w.1 = β • pauliZ := by
      rw [← sliceB_eq_zero_iff ctx h]
      ext b1 b2
      have hAnn := (ctx.hAnn _ hU2mem _ hKer).1
      let OB : QMat := (UB * ctx.LB v.1) * Matrix.single b2 b1 (1 : ℂ) * (UB' * ctx.LB w.1)ᴴ
      have hOB : (UB * ctx.LB v.1)ᴴ * OB * (UB' * ctx.LB w.1) = Matrix.single b2 b1 (1 : ℂ) := by
        calc (UB * ctx.LB v.1)ᴴ * ((UB * ctx.LB v.1) * Matrix.single b2 b1 (1 : ℂ) *
                (UB' * ctx.LB w.1)ᴴ) * (UB' * ctx.LB w.1)
            = ((UB * ctx.LB v.1)ᴴ * (UB * ctx.LB v.1)) * Matrix.single b2 b1 (1 : ℂ) *
                ((UB' * ctx.LB w.1)ᴴ * (UB' * ctx.LB w.1)) := by simp only [Matrix.mul_assoc]
          _ = Matrix.single b2 b1 (1 : ℂ) := by rw [hvD.2.1, hwD.2.1, Matrix.one_mul, Matrix.mul_one]
      have hTr0 : ((O₀ ⊗ₖ OB) * partialTraceRight
          ((localLiftA gA₂ * (W * sharedTemporalOp ctx.LA ctx.LB)) *
            (ctx.ω.matrix ⊗ₖ Matrix.single w v (1 : ℂ)) *
            (localLiftA gA₂ * (W * sharedTemporalOp ctx.LA ctx.LB))ᴴ)).trace = 0 := by
        rw [hAnn, Matrix.mul_zero, Matrix.trace_zero]
      rw [trace_partialTraceRight_single] at hTr0
      simp_rw [conj_liftA_mul_colMonomial_entry gA₂ (W * sharedTemporalOp ctx.LA ctx.LB) v w z u
        (UA * ctx.LA v.1) (UB * ctx.LB v.1) (UA' * ctx.LA w.1) (UB' * ctx.LB w.1) O₀ OB hvD hwD,
        hSBzu, hOB, Matrix.mul_smul, Matrix.smul_mul] at hTr0
      rw [sum_omega_tensor_eq_trace_sliceB, sliceB_smul, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, Matrix.trace_mul_comm, Matrix.trace_mul_single, MulOpposite.op_one, one_smul] at hTr0
      have hEqA : (UA * ctx.LA v.1)ᴴ * pauliZ * (UA' * ctx.LA w.1) =
          (ctx.LA v.1)ᴴ * (UAᴴ * pauliZ * UA') * ctx.LA w.1 := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hEqA] at hTr0
      exact (mul_eq_zero.mp hTr0).resolve_left hNe
    obtain ⟨β, hβEq⟩ := hM2Z
    rw [hαEq, Matrix.mul_smul, Matrix.smul_mul] at hβEq
    apply hNotClockVW (α⁻¹ * β)
    calc (ctx.LA v.1)ᴴ * pauliZ * ctx.LA w.1
        = α⁻¹ • (α • ((ctx.LA v.1)ᴴ * pauliZ * ctx.LA w.1)) := by
            rw [smul_smul, inv_mul_cancel₀ hαNe, one_smul]
      _ = α⁻¹ • (β • pauliZ) := by rw [hβEq]
      _ = (α⁻¹ * β) • pauliZ := by rw [smul_smul]
  · have hHvw : h.H v w ≠ 0 := hOff
    have hHwv : h.H w v ≠ 0 := by
      have hEq := congrFun (congrFun h.hermitian.eq w) v
      simp only [Matrix.conjTranspose_apply] at hEq
      rw [← hEq]; exact star_ne_zero.mpr hHvw
    let X : CMatrix (Bus B) (Bus B) :=
      h.H w v • Matrix.single w v (1 : ℂ) - h.H v w • Matrix.single v w (1 : ℂ)
    have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
      rw [h.kernel]
      refine ⟨fun k => ?_, ?_⟩
      · simp only [X, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
        by_cases h1 : w = k
        · subst h1; simp [hvw]
        · by_cases h2 : v = k
          · subst h2; simp [Ne.symm hvw]
          · simp [h1, h2]
      · simp only [X, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
          smul_eq_mul, Matrix.trace_mul_single, MulOpposite.op_one, one_smul]
        ring
    have hEdgeKill : ∀ (W₁ : Gate (Bus B)) (A1 B1 A2 B2 : QMat),
        W₁ ∈ ctx.G → ColMonomial W₁ v z A1 B1 → ColMonomial W₁ w u A2 B2 →
        (∀ c : ℂ, A1ᴴ * pauliZ * A2 ≠ c • pauliZ) → False := by
      intro W₁ A1 B1 A2 B2 hW₁ hv₁ hw₁ hNotZ
      have hUmem : localLiftA gA₂ * W₁ ∈ ctx.G := ctx.hG_mul _ hgA₂ _ hW₁
      have hS1Ne : sliceB ctx (A1ᴴ * pauliZ * A2) ≠ 0 := by
        intro h0; exact (sliceB_eq_zero_iff ctx h _).mp h0 |>.elim hNotZ
      have hExEntry : ∃ b1 b2 : Qubit, sliceB ctx (A1ᴴ * pauliZ * A2) b1 b2 ≠ 0 := by
        by_contra hAll0; push_neg at hAll0
        exact hS1Ne (Matrix.ext fun b1 b2 => hAll0 b1 b2)
      obtain ⟨b1, b2, hbNe⟩ := hExEntry
      let OB : QMat := B1 * Matrix.single b2 b1 (1 : ℂ) * B2ᴴ
      have hOB1 : B1ᴴ * OB * B2 = Matrix.single b2 b1 (1 : ℂ) := by
        calc B1ᴴ * (B1 * Matrix.single b2 b1 (1 : ℂ) * B2ᴴ) * B2
            = (B1ᴴ * B1) * Matrix.single b2 b1 (1 : ℂ) * (B2ᴴ * B2) := by simp only [Matrix.mul_assoc]
          _ = Matrix.single b2 b1 (1 : ℂ) := by rw [hv₁.2.1, hw₁.2.1, Matrix.one_mul, Matrix.mul_one]
      let K2 : ℂ := ((B2ᴴ * OB * B1) * sliceB ctx (A2ᴴ * pauliZ * A1)).trace
      have hProp (O : QMat) :
          h.H w v * mgMat gA₂ O (0, z) (0, u) * sliceB ctx (A1ᴴ * pauliZ * A2) b1 b2 =
          h.H v w * mgMat gA₂ O (0, u) (0, z) * K2 := by
        have hAnn := (ctx.hAnn _ hUmem _ hKer).1
        have hTr0 : ((O ⊗ₖ OB) * partialTraceRight
            ((localLiftA gA₂ * W₁) * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gA₂ * W₁)ᴴ)).trace = 0 := by
          rw [hAnn, Matrix.mul_zero, Matrix.trace_zero]
        have hLin :
            ((O ⊗ₖ OB) * partialTraceRight
              ((localLiftA gA₂ * W₁) * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gA₂ * W₁)ᴴ)).trace =
            h.H w v * ((O ⊗ₖ OB) * partialTraceRight
              ((localLiftA gA₂ * W₁) * (ctx.ω.matrix ⊗ₖ Matrix.single w v (1 : ℂ)) *
                (localLiftA gA₂ * W₁)ᴴ)).trace -
            h.H v w * ((O ⊗ₖ OB) * partialTraceRight
              ((localLiftA gA₂ * W₁) * (ctx.ω.matrix ⊗ₖ Matrix.single v w (1 : ℂ)) *
                (localLiftA gA₂ * W₁)ᴴ)).trace := by
          have hPT : partialTraceRight ((localLiftA gA₂ * W₁) * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gA₂ * W₁)ᴴ) =
              h.H w v • partialTraceRight ((localLiftA gA₂ * W₁) * (ctx.ω.matrix ⊗ₖ Matrix.single w v (1 : ℂ)) * (localLiftA gA₂ * W₁)ᴴ) -
              h.H v w • partialTraceRight ((localLiftA gA₂ * W₁) * (ctx.ω.matrix ⊗ₖ Matrix.single v w (1 : ℂ)) * (localLiftA gA₂ * W₁)ᴴ) := by
            ext p1 p2
            simp only [X, kronecker_sub, Matrix.kronecker_smul, Matrix.mul_sub, Matrix.sub_mul,
              Matrix.mul_smul, Matrix.smul_mul, partialTraceRight, Matrix.sub_apply,
              Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [hPT, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub,
            Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
        rw [hLin, trace_partialTraceRight_single, trace_partialTraceRight_single] at hTr0
        simp_rw [conj_liftA_mul_colMonomial_entry gA₂ W₁ v w z u A1 B1 A2 B2 O OB hv₁ hw₁,
          conj_liftA_mul_colMonomial_entry gA₂ W₁ w v u z A2 B2 A1 B1 O OB hw₁ hv₁,
          hSBzu, hSBuz, hOB1, Matrix.mul_smul, Matrix.smul_mul] at hTr0
        rw [sum_omega_tensor_eq_trace_sliceB, sum_omega_tensor_eq_trace_sliceB,
          sliceB_smul, sliceB_smul, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
          Matrix.trace_mul_comm (Matrix.single b2 b1 (1 : ℂ)), Matrix.trace_mul_single,
          MulOpposite.op_one, one_smul] at hTr0
        linear_combination hTr0
      have hK2Ne : K2 ≠ 0 := by
        intro h0
        have h1 := hProp O₀
        rw [h0, mul_zero] at h1
        exact hbNe ((mul_eq_zero.mp h1).resolve_left (mul_ne_zero hHwv hNe))
      have hDenNe : h.H v w * K2 ≠ 0 := mul_ne_zero hHvw hK2Ne
      obtain ⟨O, hO⟩ := hAllZ_psi_not_prop_adj gA₂ hgA₂U
        (fun O' x y hxy => hAllZ gA₂ O' x y hgA₂ hxy) z u hzu O₀ hNe
        ((h.H v w * K2)⁻¹ * (h.H w v * sliceB ctx (A1ᴴ * pauliZ * A2) b1 b2))
      apply hO
      have h1 := hProp O
      have hEq : (h.H v w * K2) * mgMat gA₂ O (0, u) (0, z) =
          (h.H w v * sliceB ctx (A1ᴴ * pauliZ * A2) b1 b2) * mgMat gA₂ O (0, z) (0, u) := by
        linear_combination -h1
      calc mgMat gA₂ O (0, u) (0, z)
          = (h.H v w * K2)⁻¹ * ((h.H v w * K2) * mgMat gA₂ O (0, u) (0, z)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hDenNe, one_mul]
        _ = (h.H v w * K2)⁻¹ * ((h.H w v * sliceB ctx (A1ᴴ * pauliZ * A2) b1 b2) *
              mgMat gA₂ O (0, z) (0, u)) := by rw [hEq]
        _ = ((h.H v w * K2)⁻¹ * (h.H w v * sliceB ctx (A1ᴴ * pauliZ * A2) b1 b2)) *
              mgMat gA₂ O (0, z) (0, u) := by ring
    by_cases hM1 : ∃ c : ℂ, UAᴴ * pauliZ * UA' = c • pauliZ
    · obtain ⟨α, hαEq⟩ := hM1
      have hαNe : α ≠ 0 := by
        intro h0; rw [h0, zero_smul] at hαEq
        have hZ0 : (pauliZ : QMat) = 0 := by
          calc (pauliZ : QMat) = (UA * UAᴴ) * pauliZ * (UA' * UA'ᴴ) := by
                  rw [mul_eq_one_comm.mp hv.1, mul_eq_one_comm.mp hw.1, Matrix.one_mul, Matrix.mul_one]
            _ = UA * (UAᴴ * pauliZ * UA') * UA'ᴴ := by simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hαEq, Matrix.mul_zero, Matrix.zero_mul]
        have h00 := congrFun (congrFun hZ0 0) 0; simp [pauliZ] at h00
      refine hEdgeKill (W * sharedTemporalOp ctx.LA ctx.LB)
        (UA * ctx.LA v.1) (UB * ctx.LB v.1) (UA' * ctx.LA w.1) (UB' * ctx.LB w.1)
        (ctx.hG_mul _ hWmem _ ctx.hD_mem) hvD hwD ?_
      intro c hc
      have hEqA : (UA * ctx.LA v.1)ᴴ * pauliZ * (UA' * ctx.LA w.1) =
          α • ((ctx.LA v.1)ᴴ * pauliZ * ctx.LA w.1) := by
        calc (UA * ctx.LA v.1)ᴴ * pauliZ * (UA' * ctx.LA w.1)
            = (ctx.LA v.1)ᴴ * (UAᴴ * pauliZ * UA') * ctx.LA w.1 := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = α • ((ctx.LA v.1)ᴴ * pauliZ * ctx.LA w.1) := by
                rw [hαEq, Matrix.mul_smul, Matrix.smul_mul]
      rw [hEqA] at hc
      apply hNotClockVW (α⁻¹ * c)
      calc (ctx.LA v.1)ᴴ * pauliZ * ctx.LA w.1
          = α⁻¹ • (α • ((ctx.LA v.1)ᴴ * pauliZ * ctx.LA w.1)) := by
              rw [smul_smul, inv_mul_cancel₀ hαNe, one_smul]
        _ = α⁻¹ • (c • pauliZ) := by rw [hc]
        _ = (α⁻¹ * c) • pauliZ := by rw [smul_smul]
    · push_neg at hM1
      exact hEdgeKill W UA UB UA' UB' hWmem hv hw hM1

/-- **KILL LEMMA B (`c2_hAllZ_colMonomial_overlap_bad_false`):**
Under `ZeroOffPhaseA + hAllZ`, if `W_suf ∈ ctx.G` is column-monomial on `y ↦ z` (`y` good) AND
`u_j ↦ u` (`u_j` bad), where `gA₂` has unique active neighbor `u` of `z` (`ψ_{zu}(O₀) ≠ 0`) and
`gA₃` has active vertex `u_j` (`ψ_{u_j w_j}(O₁) ≠ 0`), then `False` (via `hAllZ_psi_rank1_pure`)! -/
private lemma c2_hAllZ_colMonomial_overlap_bad_false [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hZeroAll : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g)
    (hAllZ : ∀ (g : SiteGate B) (O : QMat) (x y : Bus B),
      localLiftA g ∈ ctx.G → x ≠ y → ∃ z : ℂ, siteBlock (mgMat g O) x y = z • pauliZ)
    (W_suf : Gate (Bus B)) (hWmem : W_suf ∈ ctx.G)
    (y u_j z u : Bus B) (hzu : z ≠ u) (hyu : y ≠ u_j)
    (UA UB UA' UB' : QMat) (hy : ColMonomial W_suf y z UA UB) (hu_j : ColMonomial W_suf u_j u UA' UB')
    (gA₂ : SiteGate B) (hgA₂ : localLiftA gA₂ ∈ ctx.G)
    (O₀ : QMat) (hNe₂ : mgMat gA₂ O₀ (0, z) (0, u) ≠ 0)
    (gA₃ : SiteGate B) (hgA₃ : localLiftA gA₃ ∈ ctx.G)
    (w_j : Bus B) (huw : u_j ≠ w_j) (O₁ : QMat) (hNe₃ : mgMat gA₃ O₁ (0, u_j) (0, w_j) ≠ 0)
    (y' : Bus B) (Ay : QMat) (hAyU : Ayᴴ * Ay = 1)
    (hColA₃_y : ∀ a m b, gA₃ (a, m) (b, y) = if m = y' then Ay a b else 0)
    (hGood_y' : ∀ (gA : SiteGate B) (O : QMat) (k : Bus B),
      localLiftA gA ∈ ctx.G → k ≠ y' → siteBlock (mgMat gA O) y' k = 0) :
    False := by
  have hgA₃U : gA₃ᴴ * gA₃ = 1 := localLiftA_unitary_left gA₃ (ctx.hG_unit _ hgA₃).1
  have hgA₃H : localLiftA gA₃ᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ hgA₃
  have hExX : ∃ x : Bus B, siteBlock gA₃ x u_j ≠ 0 := by
    by_contra hAll0; push_neg at hAll0
    have h1 := congrFun (congrFun hgA₃U (0, u_j)) (0, u_j)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at h1
    have h0 : (∑ a : Qubit, ∑ x : Bus B, gA₃ᴴ (0, u_j) (a, x) * gA₃ (a, x) (0, u_j)) = 0 := by
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun x _ => ?_
      have hx := congrFun (congrFun (hAll0 x) a) 0
      simp only [siteBlock, Matrix.zero_apply] at hx
      rw [hx, mul_zero]
    rw [h0] at h1; simp at h1
  obtain ⟨x, hxNe⟩ := hExX
  have hxy' : x ≠ y' := by
    intro hEq; subst hEq
    apply hxNe; ext a b
    have hOrth (b' : Qubit) : (gA₃ᴴ * gA₃) (b', y) (b, u_j) = 0 := by
      rw [hgA₃U, Matrix.one_apply, if_neg (by intro hEq; exact hyu (congrArg Prod.snd hEq))]
    have hAyM (b' : Qubit) : ∑ a' : Qubit, star (Ay a' b') * gA₃ (a', x) (b, u_j) = 0 := by
      have h1 := hOrth b'
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single x] at h1
      · simpa [Matrix.conjTranspose_apply, hColA₃_y] using h1
      · intro m _ hm
        refine Finset.sum_eq_zero fun a' _ => by
          rw [Matrix.conjTranspose_apply, hColA₃_y a' m b', if_neg hm, star_zero, zero_mul]
      · intro hx; exact (hx (Finset.mem_univ x)).elim
    have hAyR : Ay * Ayᴴ = 1 := mul_eq_one_comm.mp hAyU
    have hSum : gA₃ (a, x) (b, u_j) =
        ∑ b' : Qubit, Ay a b' * (∑ a' : Qubit, star (Ay a' b') * gA₃ (a', x) (b, u_j)) := by
      calc gA₃ (a, x) (b, u_j)
          = ∑ a' : Qubit, (Ay * Ayᴴ) a a' * gA₃ (a', x) (b, u_j) := by
              rw [hAyR, Finset.sum_eq_single a]
              · simp
              · intro a' _ ha'; simp [Ne.symm ha']
              · intro ha; exact (ha (Finset.mem_univ a)).elim
        _ = _ := by
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]; ring
    simp only [siteBlock, Matrix.zero_apply]
    rw [hSum]; refine Finset.sum_eq_zero fun b' _ => by rw [hAyM b', mul_zero]
  have hHy'x0 : h.H y' x = 0 := by
    by_contra hHy'x
    have hExK : ∃ (O : QMat) (k : Bus B), k ≠ x ∧ siteBlock (mgMat gA₃ᴴ O) x k ≠ 0 := by
      by_contra hNoK; push_neg at hNoK
      have hComm (O : QMat) :
          (gA₃ᴴ * siteSupport ({x} : Finset (Bus B)) * gA₃) * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
          (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (gA₃ᴴ * siteSupport ({x} : Finset (Bus B)) * gA₃) := by
        have h1 : siteSupport ({x} : Finset (Bus B)) * mgMat gA₃ᴴ O =
            mgMat gA₃ᴴ O * siteSupport ({x} : Finset (Bus B)) := by
          ext ⟨a1, m1⟩ ⟨a2, m2⟩
          have hSup (p q : Qubit × Bus B) :
              siteSupport ({x} : Finset (Bus B)) p q = if p.1 = q.1 ∧ p.2 = q.2 ∧ p.2 = x then 1 else 0 := by
            simp only [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.one_apply,
              Matrix.diagonal_apply, Finset.mem_singleton]
            by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> by_cases h3 : p.2 = x <;>
              simp [h1, h2, h3]
          have hL : (siteSupport ({x} : Finset (Bus B)) * mgMat gA₃ᴴ O) (a1, m1) (a2, m2) =
              if m1 = x then mgMat gA₃ᴴ O (a1, m1) (a2, m2) else 0 := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a1]
            · rw [Finset.sum_eq_single m1]
              · rw [hSup]; simp
              · intro k _ hk; rw [hSup]; simp [Ne.symm hk]
              · intro hm; exact (hm (Finset.mem_univ m1)).elim
            · intro a _ ha; refine Finset.sum_eq_zero fun k _ => by rw [hSup]; simp [Ne.symm ha]
            · intro ha; exact (ha (Finset.mem_univ a1)).elim
          have hR : (mgMat gA₃ᴴ O * siteSupport ({x} : Finset (Bus B))) (a1, m1) (a2, m2) =
              if m2 = x then mgMat gA₃ᴴ O (a1, m1) (a2, m2) else 0 := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a2]
            · rw [Finset.sum_eq_single m2]
              · rw [hSup]; simp
              · intro k _ hk; rw [hSup]; simp [hk]
              · intro hm; exact (hm (Finset.mem_univ m2)).elim
            · intro a _ ha; refine Finset.sum_eq_zero fun k _ => by rw [hSup]; simp [ha]
            · intro ha; exact (ha (Finset.mem_univ a2)).elim
          rw [hL, hR]
          by_cases hm1 : m1 = x <;> by_cases hm2 : m2 = x
          · simp [hm1, hm2]
          · subst hm1; simp only [↓reduceIte, hm2]
            simpa [siteBlock] using congrFun (congrFun (hNoK O m2 hm2) a1) a2
          · subst hm2; simp only [hm1, ↓reduceIte]
            have hAdj := congrFun (congrFun (hNoK Oᴴ m1 hm1) a2) a1
            have hC := congrFun (congrFun (mgMat_conjTranspose_eq gA₃ᴴ Oᴴ) (a1, m1)) (a2, m2)
            simp only [siteBlock, Matrix.zero_apply] at hAdj
            simp only [Matrix.conjTranspose_apply, Matrix.conjTranspose_conjTranspose] at hC
            rw [← hC, hAdj, star_zero]
          · simp [hm1, hm2]
        have hMg : mgMat gA₃ᴴ O = gA₃ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA₃ᴴ := by simp [mgMat]
        rw [hMg] at h1
        have hL1 : gA₃ᴴ * siteSupport ({x} : Finset (Bus B)) * gA₃ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
            gA₃ᴴ * (siteSupport ({x} : Finset (Bus B)) * (gA₃ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA₃ᴴ)) * gA₃ := by
          calc _ = gA₃ᴴ * siteSupport ({x} : Finset (Bus B)) * gA₃ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (gA₃ᴴ * gA₃) := by
                  rw [hgA₃U, Matrix.mul_one]
            _ = _ := by simp only [Matrix.mul_assoc]
        have hR1 : (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (gA₃ᴴ * siteSupport ({x} : Finset (Bus B)) * gA₃) =
            gA₃ᴴ * ((gA₃ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA₃ᴴ) * siteSupport ({x} : Finset (Bus B))) * gA₃ := by
          calc _ = (gA₃ᴴ * gA₃) * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (gA₃ᴴ * siteSupport ({x} : Finset (Bus B)) * gA₃) := by
                  rw [hgA₃U, Matrix.one_mul]
            _ = _ := by simp only [Matrix.mul_assoc]
        rw [hL1, h1, ← hR1]
      let Bx : QMat := siteBlock gA₃ x u_j
      have hPuj (a b : Qubit) : (gA₃ᴴ * siteSupport ({x} : Finset (Bus B)) * gA₃) (a, u_j) (b, u_j) =
          (Bxᴴ * Bx) a b := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single x]
        · rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a']
          · rw [Finset.sum_eq_single x]
            · simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply,
                Matrix.conjTranspose_apply, Bx, siteBlock]
            · intro k _ hk; simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, hk]
            · intro hx; exact (hx (Finset.mem_univ x)).elim
          · intro q _ hq; refine Finset.sum_eq_zero fun k _ => by
              simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, hq]
          · intro ha; exact (ha (Finset.mem_univ a')).elim
        · intro k _ hk; refine Finset.sum_eq_zero fun a' _ => ?_
          have h0 : (gA₃ᴴ * siteSupport ({x} : Finset (Bus B))) (a, u_j) (a', k) = 0 := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type]
            refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun m _ => by
              simp only [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
                Finset.mem_singleton]
              by_cases hmk : m = k
              · subst hmk; simp [hk]
              · simp [hmk]
          rw [h0, zero_mul]
        · intro hx; exact (hx (Finset.mem_univ x)).elim
      have hCommBx (O : QMat) : (Bxᴴ * Bx) * O = O * (Bxᴴ * Bx) := by
        ext a b
        have h1 := congrFun (congrFun (hComm O) (a, u_j)) (b, u_j)
        have hL : ((gA₃ᴴ * siteSupport ({x} : Finset (Bus B)) * gA₃) *
            (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (a, u_j) (b, u_j) = ((Bxᴴ * Bx) * O) a b := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single u_j]
          · simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, ↓reduceIte,
              mul_one, hPuj]
          · intro k _ hk; refine Finset.sum_eq_zero fun a' _ => by
              simp [Matrix.kroneckerMap_apply, hk]
          · intro hu; exact (hu (Finset.mem_univ u_j)).elim
        have hR : ((O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
            (gA₃ᴴ * siteSupport ({x} : Finset (Bus B)) * gA₃)) (a, u_j) (b, u_j) = (O * (Bxᴴ * Bx)) a b := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single u_j]
          · simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, ↓reduceIte,
              mul_one, hPuj]
          · intro k _ hk; refine Finset.sum_eq_zero fun a' _ => by
              simp [Matrix.kroneckerMap_apply, Ne.symm hk]
          · intro hu; exact (hu (Finset.mem_univ u_j)).elim
        rw [← hL, ← hR]; exact h1
      have hScalar : Bxᴴ * Bx = ((Bxᴴ * Bx) 0 0) • (1 : QMat) := by
        set M : QMat := Bxᴴ * Bx
        have h01 := congrFun (congrFun (hCommBx (Matrix.single 0 0 1)) 0) 1
        have h10 := congrFun (congrFun (hCommBx (Matrix.single 0 0 1)) 1) 0
        have h0011 := congrFun (congrFun (hCommBx (Matrix.single 0 1 1)) 0) 1
        simp only [Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two, ↓reduceIte,
          Fin.zero_ne_one, Fin.zero_ne_one.symm, mul_one, mul_zero, zero_mul, one_mul,
          add_zero, zero_add, and_self, and_false, false_and] at h01 h10 h0011
        ext a b
        rcases q_eq a with rfl | rfl <;> rcases q_eq b with rfl | rfl
        · simp
        · simp [h01.symm]
        · simp [h10]
        · simp [h0011.symm]
      set c : ℂ := (Bxᴴ * Bx) 0 0
      have hcNe : c ≠ 0 := by
        intro hc0; rw [hc0, zero_smul] at hScalar
        apply hxNe; ext a b
        have hTr := congrFun (congrFun hScalar b) b
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply, Fin.sum_univ_two] at hTr
        have hRe := congrArg Complex.re hTr
        simp only [Complex.add_re, Complex.zero_re] at hRe
        have hN (q : Qubit) : (star (Bx q b) * Bx q b).re = Complex.normSq (Bx q b) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        rw [hN 0, hN 1] at hRe
        have hq0 : Complex.normSq (Bx a b) = 0 := by
          rcases q_eq a with rfl | rfl <;> linarith [Complex.normSq_nonneg (Bx 0 b), Complex.normSq_nonneg (Bx 1 b)]
        exact Complex.normSq_eq_zero.mp hq0
      have hBxBxH : Bx * Bxᴴ = c • (1 : QMat) := by
        have hL : (c⁻¹ • Bxᴴ) * Bx = 1 := by
          rw [Matrix.smul_mul, hScalar, smul_smul, inv_mul_cancel₀ hcNe, one_smul]
        have hR : Bx * (c⁻¹ • Bxᴴ) = 1 := mul_eq_one_comm.mp hL
        calc Bx * Bxᴴ = c • (Bx * (c⁻¹ • Bxᴴ)) := by
                rw [Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hcNe, one_smul]
          _ = c • 1 := by rw [hR]
      obtain ⟨ep, hep, hAnnEp⟩ := hAllZ_psi_rank1_pure gA₃ hgA₃U
        (fun O' x' y'' hxy'' => hAllZ gA₃ O' x' y'' hgA₃ hxy'') u_j w_j huw O₁ hNe₃
      exact rank1_ep_not_mul_adj_scalar Bx c hcNe hBxBxH ep hep (hAnnEp x)
    obtain ⟨O₄, k, hkx, hxkNe⟩ := hExK
    have hHxk : h.H x k ≠ 0 := by
      intro h0; exact hxkNe (hZeroAll gA₃ᴴ hgA₃H O₄ x k hkx.symm h0)
    have hky' : k ≠ y' := by
      intro hEq; rw [hEq] at hxkNe
      have h0 := hGood_y' gA₃ᴴ O₄ᴴ x hgA₃H hxy'
      apply hxkNe; ext a b
      have hC := congrFun (congrFun (mgMat_conjTranspose_eq gA₃ᴴ O₄ᴴ) (a, x)) (b, y')
      simp only [Matrix.conjTranspose_apply, Matrix.conjTranspose_conjTranspose] at hC
      have hEntry := congrFun (congrFun h0 b) a
      simp only [siteBlock, Matrix.zero_apply] at hEntry ⊢
      rw [← hC, hEntry, star_zero]
    exact hHxk (c2_matching_unique_neighbor h hHy'x hky')
  have hUmem : localLiftA gA₂ * W_suf * localLiftA gA₃ᴴ ∈ ctx.G :=
    ctx.hG_mul _ (ctx.hG_mul _ hgA₂ _ hWmem) _ hgA₃H
  have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single x y' (1 : ℂ)) := by
    rw [h.kernel]
    refine ⟨fun k => ?_, ?_⟩
    · simp only [Matrix.single_apply]
      by_cases hk : x = k
      · subst hk; simp [hxy'.symm]
      · simp [hk]
    · simp [Matrix.trace_mul_single, hHy'x0]
  have hColA₃H_y' : ∀ a m b, gA₃ᴴ (a, m) (b, y') = if m = y then Ayᴴ a b else 0 := by
    intro a m b
    by_cases hm : m = y
    · subst hm; simp [Matrix.conjTranspose_apply, hColA₃_y b y' a]
    · rw [if_neg hm]
      have hOrth (b' : Qubit) : (gA₃ᴴ * gA₃) (b', y) (a, m) = 0 := by
        rw [hgA₃U, Matrix.one_apply, if_neg (by intro hEq; exact hm (congrArg Prod.snd hEq).symm)]
      have hAyM (b' : Qubit) : ∑ a' : Qubit, star (Ay a' b') * gA₃ (a', y') (a, m) = 0 := by
        have h1 := hOrth b'
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y'] at h1
        · simpa [Matrix.conjTranspose_apply, hColA₃_y] using h1
        · intro k _ hk; refine Finset.sum_eq_zero fun a' _ => by
            rw [Matrix.conjTranspose_apply, hColA₃_y a' k b', if_neg hk, star_zero, zero_mul]
        · intro hy'; exact (hy' (Finset.mem_univ y')).elim
      have hZero : gA₃ (b, y') (a, m) = 0 := by
        have hAyR : Ay * Ayᴴ = 1 := mul_eq_one_comm.mp hAyU
        calc gA₃ (b, y') (a, m)
            = ∑ a' : Qubit, (Ay * Ayᴴ) b a' * gA₃ (a', y') (a, m) := by
                rw [hAyR, Finset.sum_eq_single b]
                · simp
                · intro a' _ ha'; simp [Ne.symm ha']
                · intro hb; exact (hb (Finset.mem_univ b)).elim
          _ = ∑ b' : Qubit, Ay b b' * (∑ a' : Qubit, star (Ay a' b') * gA₃ (a', y') (a, m)) := by
                simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]; ring
          _ = 0 := Finset.sum_eq_zero fun b' _ => by rw [hAyM b', mul_zero]
      rw [Matrix.conjTranspose_apply, hZero, star_zero]
  have hHzu : h.H z u ≠ 0 := by
    intro h0
    have hSB0 := hZeroAll gA₂ hgA₂ O₀ z u hzu h0
    exact hNe₂ (by simpa [siteBlock] using congrFun (congrFun hSB0 0) 0)
  have hZonly (k : Bus B) (hkz : k ≠ z) (hku : k ≠ u) :
      siteBlock (mgMat gA₂ O₀) z k = 0 := by
    have hHzk : h.H z k = 0 := by
      have hHuz : h.H u z ≠ 0 := by
        have hEq := congrFun (congrFun h.hermitian.eq u) z
        simp only [Matrix.conjTranspose_apply] at hEq
        rw [← hEq]; exact star_ne_zero.mpr hHzu
      exact c2_matching_unique_neighbor h hHuz hku
    exact hZeroAll gA₂ hgA₂ O₀ z k hkz.symm hHzk
  let Bx : QMat := siteBlock gA₃ x u_j
  have hUentry (OB : QMat) (p2 p1 : Path) :
      ((localLiftA gA₂ * W_suf * localLiftA gA₃ᴴ)ᴴ *
        ((O₀ ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
        (localLiftA gA₂ * W_suf * localLiftA gA₃ᴴ)) (p2, y') (p1, x) =
      (mgMat gA₂ O₀ (0, z) (0, u) • (Ay * UAᴴ * pauliZ * UA' * Bxᴴ)) p2.1 p1.1 *
        (UBᴴ * OB * UB') p2.2 p1.2 := by
    have hColW : ColMonomial (W_suf * localLiftA gA₃ᴴ) y' z (UA * Ayᴴ) UB := by
      refine ⟨?_, hy.2.1, ?_⟩
      · calc (UA * Ayᴴ)ᴴ * (UA * Ayᴴ) = Ay * (UAᴴ * UA) * Ayᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = 1 := by rw [hy.1, Matrix.mul_one, mul_eq_one_comm.mp hAyU]
      · intro a1 b1 a2 b2 m
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y]
        · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b2]
          · simp only [hy.2.2, HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply, ↓reduceIte, hColA₃H_y']
            by_cases hm : m = z
            · subst hm; simp only [↓reduceIte, Matrix.mul_apply, Fin.sum_univ_two]; ring
            · simp [hm]
          · intro b _ hb; refine Finset.sum_eq_zero fun a _ => by simp [hb]
          · intro hb; exact (hb (Finset.mem_univ b2)).elim
        · intro k _ hk; refine Finset.sum_eq_zero fun q _ => ?_
          rcases q with ⟨a, b⟩
          rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply, hColA₃H_y' a k a2, if_neg hk]
          simp
        · intro hy0; exact (hy0 (Finset.mem_univ y)).elim
    have hAssoc :
        (localLiftA gA₂ * W_suf * localLiftA gA₃ᴴ)ᴴ *
          ((O₀ ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
          (localLiftA gA₂ * W_suf * localLiftA gA₃ᴴ) =
        (W_suf * localLiftA gA₃ᴴ)ᴴ *
          ((localLiftA gA₂)ᴴ * ((O₀ ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA gA₂) *
          (W_suf * localLiftA gA₃ᴴ) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hAssoc]
    have hRz0 (q : Path) : (W_suf * localLiftA gA₃ᴴ) (q, z) (p1, x) = 0 := by
      have hWUnit : (W_suf * localLiftA gA₃ᴴ)ᴴ * (W_suf * localLiftA gA₃ᴴ) = 1 :=
        (ctx.hG_unit _ (ctx.hG_mul _ hWmem _ hgA₃H)).1
      have hOrth (q' : Path) :
          ((W_suf * localLiftA gA₃ᴴ)ᴴ * (W_suf * localLiftA gA₃ᴴ)) (q', y') (p1, x) = 0 := by
        rw [hWUnit, Matrix.one_apply, if_neg (by intro hEq; exact hxy'.symm (congrArg Prod.snd hEq))]
      have hU4 (a' b' : Qubit) :
          ∑ a0 : Qubit, ∑ b0 : Qubit,
            star ((UA * Ayᴴ) a0 a' * UB b0 b') * (W_suf * localLiftA gA₃ᴴ) ((a0, b0), z) (p1, x) = 0 := by
        have h1 := hOrth (a', b')
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single z] at h1
        · rw [Fintype.sum_prod_type] at h1
          simpa [Matrix.conjTranspose_apply, hColW.2.2] using h1
        · intro k _ hk; refine Finset.sum_eq_zero fun r _ => ?_
          rcases r with ⟨a0, b0⟩
          rw [Matrix.conjTranspose_apply, hColW.2.2 a0 b0 a' b' k, if_neg hk, star_zero, zero_mul]
        · intro hz; exact (hz (Finset.mem_univ z)).elim
      rcases q with ⟨qa, qb⟩
      have hUAyR : (UA * Ayᴴ) * (UA * Ayᴴ)ᴴ = 1 := mul_eq_one_comm.mp hColW.1
      have hUBR : UB * UBᴴ = 1 := mul_eq_one_comm.mp hColW.2.1
      calc (W_suf * localLiftA gA₃ᴴ) ((qa, qb), z) (p1, x)
          = ∑ a0 : Qubit, ∑ b0 : Qubit,
              ((UA * Ayᴴ) * (UA * Ayᴴ)ᴴ) qa a0 * (UB * UBᴴ) qb b0 *
                (W_suf * localLiftA gA₃ᴴ) ((a0, b0), z) (p1, x) := by
              rw [hUAyR, hUBR, Finset.sum_eq_single qa]
              · rw [Finset.sum_eq_single qb]
                · simp
                · intro b0 _ hb0; simp [Ne.symm hb0]
                · intro hb; exact (hb (Finset.mem_univ qb)).elim
              · intro a0 _ ha0; refine Finset.sum_eq_zero fun b0 _ => by simp [Matrix.one_apply, Ne.symm ha0]
              · intro ha; exact (ha (Finset.mem_univ qa)).elim
        _ = ∑ a' : Qubit, ∑ b' : Qubit, (UA * Ayᴴ) qa a' * UB qb b' *
              (∑ a0 : Qubit, ∑ b0 : Qubit,
                star ((UA * Ayᴴ) a0 a' * UB b0 b') * (W_suf * localLiftA gA₃ᴴ) ((a0, b0), z) (p1, x)) := by
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, star_mul']; ring
        _ = 0 := Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b' _ => by rw [hU4 a' b', mul_zero]
    have hWrow_u (a4 b4 a5 b5 : Qubit) (k : Bus B) :
        W_suf ((a4, b4), u) ((a5, b5), k) = if k = u_j then UA' a4 a5 * UB' b4 b5 else 0 := by
      by_cases hk : k = u_j
      · subst hk; rw [if_pos rfl, hu_j.2.2 a4 b4 a5 b5 u, if_pos rfl]
      · rw [if_neg hk]
        have hWUnit : W_sufᴴ * W_suf = 1 := (ctx.hG_unit _ hWmem).1
        have hOrth (a' b' : Qubit) : (W_sufᴴ * W_suf) ((a', b'), u_j) ((a5, b5), k) = 0 := by
          rw [hWUnit, Matrix.one_apply, if_neg (by intro hEq; exact hk (congrArg Prod.snd hEq).symm)]
        have hU4 (a' b' : Qubit) :
            ∑ a0 : Qubit, ∑ b0 : Qubit,
              star (UA' a0 a' * UB' b0 b') * W_suf ((a0, b0), u) ((a5, b5), k) = 0 := by
          have h1 := hOrth a' b'
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single u] at h1
          · rw [Fintype.sum_prod_type] at h1
            simpa [Matrix.conjTranspose_apply, hu_j.2.2] using h1
          · intro m _ hm; refine Finset.sum_eq_zero fun r _ => ?_
            rcases r with ⟨a0, b0⟩
            rw [Matrix.conjTranspose_apply, hu_j.2.2 a0 b0 a' b' m, if_neg hm, star_zero, zero_mul]
          · intro hu; exact (hu (Finset.mem_univ u)).elim
        have hUA'R : UA' * UA'ᴴ = 1 := mul_eq_one_comm.mp hu_j.1
        have hUB'R : UB' * UB'ᴴ = 1 := mul_eq_one_comm.mp hu_j.2.1
        calc W_suf ((a4, b4), u) ((a5, b5), k)
            = ∑ a0 : Qubit, ∑ b0 : Qubit,
                (UA' * UA'ᴴ) a4 a0 * (UB' * UB'ᴴ) b4 b0 * W_suf ((a0, b0), u) ((a5, b5), k) := by
                rw [hUA'R, hUB'R, Finset.sum_eq_single a4]
                · rw [Finset.sum_eq_single b4]
                  · simp
                  · intro b0 _ hb0; simp [Ne.symm hb0]
                  · intro hb; exact (hb (Finset.mem_univ b4)).elim
                · intro a0 _ ha0; refine Finset.sum_eq_zero fun b0 _ => by simp [Matrix.one_apply, Ne.symm ha0]
                · intro ha; exact (ha (Finset.mem_univ a4)).elim
          _ = ∑ a' : Qubit, ∑ b' : Qubit, UA' a4 a' * UB' b4 b' *
                (∑ a0 : Qubit, ∑ b0 : Qubit,
                  star (UA' a0 a' * UB' b0 b') * W_suf ((a0, b0), u) ((a5, b5), k)) := by
                simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, star_mul']; ring
          _ = 0 := Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b' _ => by rw [hU4 a' b', mul_zero]
    have hRu (a4 b4 : Qubit) :
        (W_suf * localLiftA gA₃ᴴ) ((a4, b4), u) (p1, x) =
        (UA' * Bxᴴ) a4 p1.1 * UB' b4 p1.2 := by
      rcases p1 with ⟨pa, pb⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single u_j]
      · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single pb]
        · simp only [hWrow_u _ _ _ _ u_j, ↓reduceIte, HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply,
            Matrix.mul_apply, Matrix.conjTranspose_apply, Bx, siteBlock, Fin.sum_univ_two]; ring
        · intro b5 _ hb5; refine Finset.sum_eq_zero fun a5 _ => by simp [hb5]
        · intro hb; exact (hb (Finset.mem_univ pb)).elim
      · intro k _ hk; refine Finset.sum_eq_zero fun r _ => ?_
        rcases r with ⟨a5, b5⟩; rw [hWrow_u a4 b4 a5 b5 k, if_neg hk, zero_mul]
      · intro hu; exact (hu (Finset.mem_univ u_j)).elim
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single u]
    · rw [Fintype.sum_prod_type]
      have hLeft (a4 b4 : Qubit) :
          ((W_suf * localLiftA gA₃ᴴ)ᴴ *
            ((localLiftA gA₂)ᴴ * ((O₀ ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA gA₂))
            (p2, y') ((a4, b4), u) =
          ∑ a3 : Qubit, ∑ b3 : Qubit,
            star ((UA * Ayᴴ) a3 p2.1 * UB b3 p2.2) *
              (siteBlock (mgMat gA₂ O₀) z u a3 a4 * OB b3 b4) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single z]
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a3 _ => Finset.sum_congr rfl fun b3 _ => ?_
          rw [Matrix.conjTranspose_apply, hColW.2.2 a3 b3 p2.1 p2.2 z, if_pos rfl, liftA_conj_tensor_entry]
        · intro k _ hk; refine Finset.sum_eq_zero fun r _ => ?_
          rcases r with ⟨a3, b3⟩
          rw [Matrix.conjTranspose_apply, hColW.2.2 a3 b3 p2.1 p2.2 k, if_neg hk, star_zero, zero_mul]
        · intro hz; exact (hz (Finset.mem_univ z)).elim
      simp_rw [hLeft, hRu]
      have hSBzu : siteBlock (mgMat gA₂ O₀) z u = (mgMat gA₂ O₀ (0, z) (0, u)) • pauliZ :=
        hAllZ_block_eq gA₂ (fun O' x' y'' hxy'' => hAllZ gA₂ O' x' y'' hgA₂ hxy'') O₀ z u hzu
      rw [hSBzu]
      have hUAy : Ay * UAᴴ = (UA * Ayᴴ)ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [hUAy]
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, star_mul']; ring
    · intro k _ hku
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hkz : k = z
      · subst hkz; rw [hRz0 r, mul_zero]
      · rcases r with ⟨a4, b4⟩
        have hL0 :
            ((W_suf * localLiftA gA₃ᴴ)ᴴ *
              ((localLiftA gA₂)ᴴ * ((O₀ ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA gA₂))
              (p2, y') ((a4, b4), k) = 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single z]
          · rw [Fintype.sum_prod_type]
            refine Finset.sum_eq_zero fun a3 _ => Finset.sum_eq_zero fun b3 _ => ?_
            rw [Matrix.conjTranspose_apply, hColW.2.2 a3 b3 p2.1 p2.2 z, if_pos rfl,
              liftA_conj_tensor_entry, hZonly k hkz hku]
            simp
          · intro m _ hm; refine Finset.sum_eq_zero fun q _ => ?_
            rcases q with ⟨a3, b3⟩
            rw [Matrix.conjTranspose_apply, hColW.2.2 a3 b3 p2.1 p2.2 m, if_neg hm, star_zero, zero_mul]
          · intro hz; exact (hz (Finset.mem_univ z)).elim
        rw [hL0, zero_mul]
    · intro hu; exact (hu (Finset.mem_univ u)).elim
  have hPropZ : ∃ γ : ℂ, Ay * UAᴴ * pauliZ * UA' * Bxᴴ = γ • pauliZ := by
    rw [← sliceB_eq_zero_iff ctx h]
    ext b1 b2
    have hAnn := (ctx.hAnn _ hUmem _ hKer).1
    let OB : QMat := UB * Matrix.single b2 b1 (1 : ℂ) * UB'ᴴ
    have hOB : UBᴴ * OB * UB' = Matrix.single b2 b1 (1 : ℂ) := by
      calc UBᴴ * (UB * Matrix.single b2 b1 (1 : ℂ) * UB'ᴴ) * UB'
          = (UBᴴ * UB) * Matrix.single b2 b1 (1 : ℂ) * (UB'ᴴ * UB') := by simp only [Matrix.mul_assoc]
        _ = Matrix.single b2 b1 (1 : ℂ) := by rw [hy.2.1, hu_j.2.1, Matrix.one_mul, Matrix.mul_one]
    have hTr0 : ((O₀ ⊗ₖ OB) * partialTraceRight
        ((localLiftA gA₂ * W_suf * localLiftA gA₃ᴴ) *
          (ctx.ω.matrix ⊗ₖ Matrix.single x y' (1 : ℂ)) *
          (localLiftA gA₂ * W_suf * localLiftA gA₃ᴴ)ᴴ)).trace = 0 := by
      rw [hAnn, Matrix.mul_zero, Matrix.trace_zero]
    rw [trace_partialTraceRight_single] at hTr0
    simp_rw [hUentry OB, hOB] at hTr0
    rw [sum_omega_tensor_eq_trace_sliceB, sliceB_smul, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, Matrix.trace_mul_comm, Matrix.trace_mul_single, MulOpposite.op_one, one_smul] at hTr0
    exact (mul_eq_zero.mp hTr0).resolve_left hNe₂
  obtain ⟨γ, hγEq⟩ := hPropZ
  let V : QMat := Ay * UAᴴ * pauliZ * UA'
  have hVU : Vᴴ * V = 1 := by
    calc Vᴴ * V = UA'ᴴ * (pauliZᴴ * ((UA * (Ayᴴ * Ay) * UAᴴ) * pauliZ)) * UA' := by
            simp only [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by
            rw [hAyU, Matrix.mul_one, mul_eq_one_comm.mp hy.1, Matrix.one_mul, pauliZ_conjTranspose,
              pauliZ_sq, Matrix.mul_one, hu_j.1]
  have hγNe : γ ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hγEq
    apply hxNe
    have hBxH0 : Bxᴴ = 0 := by
      calc Bxᴴ = (Vᴴ * V) * Bxᴴ := by rw [hVU, Matrix.one_mul]
        _ = Vᴴ * (V * Bxᴴ) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hγEq, Matrix.mul_zero]
    have h1 := congrArg Matrix.conjTranspose hBxH0
    simpa only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] using h1
  have hBxEq : Bx = (star γ) • (pauliZ * V) := by
    have h1 : Bxᴴ = γ • (Vᴴ * pauliZ) := by
      calc Bxᴴ = (Vᴴ * V) * Bxᴴ := by rw [hVU, Matrix.one_mul]
        _ = Vᴴ * (V * Bxᴴ) := by simp only [Matrix.mul_assoc]
        _ = γ • (Vᴴ * pauliZ) := by rw [hγEq, Matrix.mul_smul]
    have h2 := congrArg Matrix.conjTranspose h1
    simpa only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, pauliZ_conjTranspose] using h2
  obtain ⟨ep, hep, hAnnEp⟩ := hAllZ_psi_rank1_pure gA₃ hgA₃U
    (fun O' x' y'' hxy'' => hAllZ gA₃ O' x' y'' hgA₃ hxy'') u_j w_j huw O₁ hNe₃
  have hBxBxH : Bx * Bxᴴ = (star γ * γ) • (1 : QMat) := by
    rw [hBxEq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.conjTranspose_mul, pauliZ_conjTranspose]
    calc (star γ * star (star γ)) • ((pauliZ * V) * (Vᴴ * pauliZ))
        = (star γ * γ) • (pauliZ * (V * Vᴴ) * pauliZ) := by simp only [star_star, Matrix.mul_assoc]
      _ = (star γ * γ) • 1 := by rw [mul_eq_one_comm.mp hVU, Matrix.mul_one, pauliZ_sq]
  exact rank1_ep_not_mul_adj_scalar Bx (star γ * γ) (mul_ne_zero (star_ne_zero.mpr hγNe) hγNe)
    hBxBxH ep hep (hAnnEp x)

/-- **CALLBACK 1a COMPLETE CLOSURE (`c2_callback1a_false`):**
Closes 100% of `ZeroOffPhaseOnOrder c0 + 2 ≤ h.edgeCount + Inactive Bob + hAllZ` uniformly across
ALL `2 ≤ h.edgeCount ≤ 16` and ALL arbitrary-depth words `wordLetters`! -/
theorem c2_callback1a_false [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (wordLetters : List (LocalLetter B))
    (hWordMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hWordT : localCircuit wordLetters = ctx.T)
    (hCount2 : 2 ≤ h.edgeCount)
    (c0 c1 : Qubit) (hc01 : c0 ≠ c1)
    (hPc0 : ∃ w : ℂ, (ctx.LA c0)ᴴ * pauliZ * ctx.LA c0 = w • pauliZ)
    (hNotPc1 : ∀ w : ℂ, (ctx.LA c1)ᴴ * pauliZ * ctx.LA c1 ≠ w • pauliZ)
    (hZeroOnC0 : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseOnOrder ctx h c0 g)
    (hInactB : ∀ gB : SiteGate B, localLiftB gB ∈ ctx.G → HasDiagonalMediatorOrbit gB)
    (hAllZ : ∀ (gA : SiteGate B) (O : QMat) (u v : Bus B),
      localLiftA gA ∈ ctx.G → u ≠ v → ∃ z : ℂ, siteBlock (mgMat gA O) u v = z • pauliZ) :
    False := by
  have hZeroAll : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g :=
    fun g hg => eq_tilted_regime2_zeroOffPhase_of_P_order ctx h c0 c1 hc01 hPc0 hNotPc1 g hg (hZeroOnC0 g hg)
  have hCount2' : 2 ≤ ((Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
      (fun x => (compSet h.H h.hermitian x).card = 2)).card := hCount2
  obtain ⟨i1, j1, i2, j2, he1, he2, hDiff⟩ := three_edges_have_two h.H h.hermitian hCount2'
  have hKswap : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ k, X k k = 0) ∧ (h.H * X).trace = 0 :=
    fun X => (swap_kernel ctx X).trans (h.kernel X)
  have hMonB : ∀ (gB : SiteGate B), localLiftB gB ∈ ctx.G →
      ∃ (π : Bus B ≃ Bus B) (V : Bus B → QMat),
        (∀ i, (V i)ᴴ * V i = 1) ∧
        (∀ b' j b i, gB (b', j) (b, i) = if j = π i then V i b' b else 0) := by
    intro gB hgB
    have hgB_swap : localLiftA gB ∈ ctx.swap.G := (liftA_mem_swap_iff ctx gB).mpr hgB
    have hgBU : gBᴴ * gB = 1 := localLiftA_unitary_left gB (ctx.swap.hG_unit _ hgB_swap).1
    exact monomial_columns_of_empty_split gB hgBU
      (siteA_monomial_of_two_edges ctx.swap h.H h.hermitian h.diagonal_zero h.nonzero hKswap
        i1 j1 i2 j2 he1 he2 hDiff gB hgB_swap (hInactB gB hgB))
  let IsGood : Bus B → Prop := fun v =>
    ∀ (gA : SiteGate B) (O : QMat) (w : Bus B), localLiftA gA ∈ ctx.G → w ≠ v →
      siteBlock (mgMat gA O) v w = 0
  have hOrdC1Good (v : Bus B) (hv1 : v.1 = c1) : IsGood v := by
    intro gA O w hgA hwv
    exact (c2_hAllZ_ord_notP_zero ctx h c0 c1 hc01 hPc0 hNotPc1 hAllZ gA hgA O v w hv1 hwv.symm).1
  have hGoodAlice (gA : SiteGate B) (hgA : localLiftA gA ∈ ctx.G) (v : Bus B) (hv : IsGood v) :
      ∃ (y : Bus B) (Ay : QMat), IsGood y ∧ Ayᴴ * Ay = 1 ∧
        (∀ a m b, gA (a, m) (b, v) = if m = y then Ay a b else 0) := by
    have hgAU : gAᴴ * gA = 1 := localLiftA_unitary_left gA (ctx.hG_unit _ hgA).1
    have hgAR : gA * gAᴴ = 1 := mul_eq_one_comm.mp hgAU
    have hCut : ∀ (O : QMat) (m1 m2 : Bus B),
        (m1 ∈ ({v} : Finset (Bus B)) ∧ m2 ∉ ({v} : Finset (Bus B)) ∨
         m1 ∉ ({v} : Finset (Bus B)) ∧ m2 ∈ ({v} : Finset (Bus B))) →
        siteBlock (mgMat gA O) m1 m2 = 0 := by
      intro O m1 m2 hSide
      rcases hSide with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Finset.mem_singleton] at h1 h2; subst h1
        exact hv gA O m2 hgA h2
      · rw [Finset.mem_singleton] at h1 h2; subst h2
        have hAdj := hv gA Oᴴ m1 hgA h1
        ext a b
        have hC := congrFun (congrFun (mgMat_conjTranspose_eq gA Oᴴ) (a, m1)) (b, m2)
        simp only [Matrix.conjTranspose_apply, Matrix.conjTranspose_conjTranspose] at hC
        have h0 := congrFun (congrFun hAdj b) a
        simp only [siteBlock, Matrix.zero_apply] at h0 ⊢
        rw [← hC, h0, star_zero]
    obtain ⟨Q, d, t, hQH, hQI, hQT, hQmap, hQForm⟩ :=
      eq_tilted_subset_comm_gives_strictB2L_proj ctx h gA hgA ({v} : Finset (Bus B)) hCut
    rw [Finset.card_singleton] at hQT
    have ht0 := strictB2L_proj_t_zero_of_trace_lt_edgeCount ctx h Q d t hQH hQI hQForm 1 hQT (by omega)
    obtain ⟨S, hSc, hSeq⟩ := diag_proj_eq_mediatorSupportProj Q d hQI (by simpa [ht0] using hQForm) 1 hQT
    obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hSc
    have hMap : gA * siteSupport ({v} : Finset (Bus B)) * gAᴴ = siteSupport ({y} : Finset (Bus B)) := by
      simpa only [hSeq] using hQmap
    obtain ⟨hCol, hAyU⟩ := siteSupport_singleton_eq_implies_monomial_column gA hgAU v y hMap
    have hyGood : IsGood y := by
      intro gA₂ O w hgA₂ hwy
      have hProdMem : localLiftA (gA₂ * gA) ∈ ctx.G := by
        rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]; exact ctx.hG_mul _ hgA₂ _ hgA
      have hCommV : mgMat (gA₂ * gA) O * siteSupport ({v} : Finset (Bus B)) =
          siteSupport ({v} : Finset (Bus B)) * mgMat (gA₂ * gA) O := by
        ext ⟨a1, m1⟩ ⟨a2, m2⟩
        have hSup (p q : Qubit × Bus B) :
            siteSupport ({v} : Finset (Bus B)) p q = if p.1 = q.1 ∧ p.2 = q.2 ∧ p.2 = v then 1 else 0 := by
          simp only [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.one_apply,
            Matrix.diagonal_apply, Finset.mem_singleton]
          by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> by_cases h3 : p.2 = v <;>
            simp [h1, h2, h3]
        have hL : (mgMat (gA₂ * gA) O * siteSupport ({v} : Finset (Bus B))) (a1, m1) (a2, m2) =
            if m2 = v then mgMat (gA₂ * gA) O (a1, m1) (a2, m2) else 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a2]
          · rw [Finset.sum_eq_single m2]
            · rw [hSup]; simp
            · intro k _ hk; rw [hSup]; simp [hk]
            · intro hm; exact (hm (Finset.mem_univ m2)).elim
          · intro a _ ha; refine Finset.sum_eq_zero fun k _ => by rw [hSup]; simp [ha]
          · intro ha; exact (ha (Finset.mem_univ a2)).elim
        have hR : (siteSupport ({v} : Finset (Bus B)) * mgMat (gA₂ * gA) O) (a1, m1) (a2, m2) =
            if m1 = v then mgMat (gA₂ * gA) O (a1, m1) (a2, m2) else 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a1]
          · rw [Finset.sum_eq_single m1]
            · rw [hSup]; simp
            · intro k _ hk; rw [hSup]; simp [Ne.symm hk]
            · intro hm; exact (hm (Finset.mem_univ m1)).elim
          · intro a _ ha; refine Finset.sum_eq_zero fun k _ => by rw [hSup]; simp [Ne.symm ha]
          · intro ha; exact (ha (Finset.mem_univ a1)).elim
        rw [hL, hR]
        by_cases hm1 : m1 = v <;> by_cases hm2 : m2 = v
        · simp [hm1, hm2]
        · subst hm1; simp only [↓reduceIte, hm2]
          have h0 := congrFun (congrFun (hv (gA₂ * gA) O m2 hProdMem hm2) a1) a2
          simpa [siteBlock] using h0.symm
        · subst hm2; simp only [hm1, ↓reduceIte]
          have hAdj := congrFun (congrFun (hv (gA₂ * gA) Oᴴ m1 hProdMem hm1) a2) a1
          have hC := congrFun (congrFun (mgMat_conjTranspose_eq (gA₂ * gA) Oᴴ) (a1, m1)) (a2, m2)
          simp only [siteBlock, Matrix.zero_apply] at hAdj
          simp only [Matrix.conjTranspose_apply, Matrix.conjTranspose_conjTranspose] at hC
          rw [← hC, hAdj, star_zero]
        · simp [hm1, hm2]
      have hMgProd : mgMat (gA₂ * gA) O = gAᴴ * mgMat gA₂ O * gA := by
        simp only [mgMat, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hMgProd] at hCommV
      have hCommY : mgMat gA₂ O * siteSupport ({y} : Finset (Bus B)) =
          siteSupport ({y} : Finset (Bus B)) * mgMat gA₂ O := by
        calc mgMat gA₂ O * siteSupport ({y} : Finset (Bus B))
            = (gA * gAᴴ) * mgMat gA₂ O * (gA * siteSupport ({v} : Finset (Bus B)) * gAᴴ) := by
                rw [hgAR, Matrix.one_mul, hMap]
          _ = gA * ((gAᴴ * mgMat gA₂ O * gA) * siteSupport ({v} : Finset (Bus B))) * gAᴴ := by
                simp only [Matrix.mul_assoc]
          _ = gA * (siteSupport ({v} : Finset (Bus B)) * (gAᴴ * mgMat gA₂ O * gA)) * gAᴴ := by rw [hCommV]
          _ = (gA * siteSupport ({v} : Finset (Bus B)) * gAᴴ) * mgMat gA₂ O * (gA * gAᴴ) := by
                simp only [Matrix.mul_assoc]
          _ = siteSupport ({y} : Finset (Bus B)) * mgMat gA₂ O := by rw [hMap, hgAR, Matrix.mul_one]
      ext a b
      have hEntry := congrFun (congrFun hCommY (a, y)) (b, w)
      have hL : (mgMat gA₂ O * siteSupport ({y} : Finset (Bus B))) (a, y) (b, w) = 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun k _ => by
          simp only [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
            Finset.mem_singleton]
          by_cases hkw : k = w
          · subst hkw; simp [hwy]
          · simp [hkw]
      have hR : (siteSupport ({y} : Finset (Bus B)) * mgMat gA₂ O) (a, y) (b, w) = mgMat gA₂ O (a, y) (b, w) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single y]
          · simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply]
          · intro k _ hk; simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, Ne.symm hk]
          · intro hy0; exact (hy0 (Finset.mem_univ y)).elim
        · intro a' _ ha'; refine Finset.sum_eq_zero fun k _ => by
            simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, Ne.symm ha']
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      rw [hL, hR] at hEntry
      simpa [siteBlock] using hEntry.symm
    exact ⟨y, fun a b => gA (a, y) (b, v), hyGood, hAyU, hCol⟩
  have hBwdGood (l : LocalLetter B) (hl : l.toMatrix ∈ ctx.G) (t : Bus B) (ht : IsGood t) :
      ∃ (s : Bus B) (UA UB : QMat), ColMonomial l.toMatrix s t UA UB := by
    cases l with
    | siteA gA =>
      have hgAH : localLiftA gAᴴ ∈ ctx.G := by
        rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ hl
      obtain ⟨s, As, _, hAsU, hColH⟩ := hGoodAlice gAᴴ hgAH t ht
      have hgAU : gAᴴ * gA = 1 := localLiftA_unitary_left gA (ctx.hG_unit _ hl).1
      have hCol : ∀ a m b, gA (a, m) (b, s) = if m = t then Asᴴ a b else 0 := by
        intro a m b
        by_cases hm : m = t
        · subst hm; simp only [↓reduceIte, Matrix.conjTranspose_apply]
          have h1 := hColH b s a
          rw [if_pos rfl, Matrix.conjTranspose_apply] at h1
          have h2 := congrArg star h1; simpa using h2
        · rw [if_neg hm]
          have hOrth (b' : Qubit) : (gA * gAᴴ) (a, m) (b', t) = 0 := by
            rw [mul_eq_one_comm.mp hgAU, Matrix.one_apply,
              if_neg (by intro hEq; exact hm (congrArg Prod.snd hEq))]
          have hM (b' : Qubit) : ∑ a' : Qubit, gA (a, m) (a', s) * As a' b' = 0 := by
            have h1 := hOrth b'
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single s] at h1
            · rw [Finset.sum_congr rfl fun a' _ => by rw [hColH a' s b', if_pos rfl]] at h1
              exact h1
            · intro k _ hk; refine Finset.sum_eq_zero fun a' _ => by rw [hColH a' k b', if_neg hk, mul_zero]
            · intro hs; exact (hs (Finset.mem_univ s)).elim
          calc gA (a, m) (b, s)
              = ∑ a' : Qubit, gA (a, m) (a', s) * (As * Asᴴ) a' b := by
                  rw [mul_eq_one_comm.mp hAsU, Finset.sum_eq_single b]
                  · simp
                  · intro a' _ ha'; simp [ha']
                  · intro hb; exact (hb (Finset.mem_univ b)).elim
            _ = ∑ b' : Qubit, (∑ a' : Qubit, gA (a, m) (a', s) * As a' b') * star (As b b') := by
                  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]; ring
            _ = 0 := Finset.sum_eq_zero fun b' _ => by rw [hM b', zero_mul]
      refine ⟨s, Asᴴ, 1, ?_⟩
      simpa only [Matrix.mul_one] using colMonomial_mul_liftA 1 gA s s t 1 1 Asᴴ (colMonomial_one s)
        (by simpa only [Matrix.conjTranspose_conjTranspose] using mul_eq_one_comm.mp hAsU) hCol
    | siteB gB =>
      obtain ⟨π, V, hV, hForm⟩ := hMonB gB hl
      refine ⟨π.symm t, 1, V (π.symm t), ?_⟩
      simpa only [Equiv.apply_symm_apply, Matrix.mul_one] using
        colMonomial_mul_liftB 1 gB (π.symm t) (π.symm t) 1 1 (colMonomial_one (π.symm t)) π V hV hForm
  have hColComp : ∀ (W₁ W₂ : Gate (Bus B)) (a b c : Bus B) (UA₁ UB₁ UA₂ UB₂ : QMat),
      ColMonomial W₁ b c UA₁ UB₁ → ColMonomial W₂ a b UA₂ UB₂ →
      ColMonomial (W₁ * W₂) a c (UA₁ * UA₂) (UB₁ * UB₂) := by
    intro W₁ W₂ a b c UA₁ UB₁ UA₂ UB₂ h1 h2
    refine ⟨?_, ?_, ?_⟩
    · calc (UA₁ * UA₂)ᴴ * (UA₁ * UA₂) = UA₂ᴴ * (UA₁ᴴ * UA₁) * UA₂ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [h1.1, Matrix.mul_one, h2.1]
    · calc (UB₁ * UB₂)ᴴ * (UB₁ * UB₂) = UB₂ᴴ * (UB₁ᴴ * UB₁) * UB₂ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [h1.2.1, Matrix.mul_one, h2.2.1]
    · intro a1 b1 a2 b2 m
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b]
      · rw [Fintype.sum_prod_type]
        simp_rw [h1.2.2 _ _ _ _ m, h2.2.2 _ _ _ _ b]
        by_cases hm : m = c
        · subst hm; simp only [↓reduceIte, Matrix.mul_apply, Fin.sum_univ_two]; ring
        · simp [hm]
      · intro k _ hk; refine Finset.sum_eq_zero fun q _ => ?_
        rcases q with ⟨x, y⟩; rw [h2.2.2 x y a2 b2 k, if_neg hk, mul_zero]
      · intro hb; exact (hb (Finset.mem_univ b)).elim
  have hBwdSplit : ∀ (L : List (LocalLetter B)), (∀ l ∈ L, l.toMatrix ∈ ctx.G) →
      ∀ (t : Bus B), IsGood t →
        (∃ (w : Bus B) (UA UB : QMat), ColMonomial (localCircuit L) w t UA UB) ∨
        (∃ (L₁ L₂ : List (LocalLetter B)) (u_j : Bus B) (UA UB : QMat),
          L = L₁ ++ L₂ ∧ ¬ IsGood u_j ∧ ColMonomial (localCircuit L₂) u_j t UA UB) := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
      intro _ t _
      exact Or.inl ⟨t, 1, 1, by simpa [localCircuit] using colMonomial_one t⟩
    | append_singleton pref l ih =>
      intro hL t ht
      have hPrefMem : ∀ x ∈ pref, x.toMatrix ∈ ctx.G :=
        fun x hx => hL x (List.mem_append_left _ hx)
      have hlMem : l.toMatrix ∈ ctx.G := hL l (List.mem_append_right _ (List.mem_singleton_self l))
      obtain ⟨s, UAl, UBl, hCol_l⟩ := hBwdGood l hlMem t ht
      by_cases hsGood : IsGood s
      · rcases ih hPrefMem s hsGood with ⟨w, UAp, UBp, hCol_p⟩ | ⟨L₁, L₂, u_j, UAp, UBp, hEq, hBad, hCol_2⟩
        · left
          refine ⟨w, UAl * UAp, UBl * UBp, ?_⟩
          rw [localCircuit_append_singleton]
          exact hColComp l.toMatrix (localCircuit pref) w s t UAl UBl UAp UBp hCol_l hCol_p
        · right
          refine ⟨L₁, L₂ ++ [l], u_j, UAl * UAp, UBl * UBp, ?_, hBad, ?_⟩
          · rw [hEq, List.append_assoc]
          · rw [localCircuit_append_singleton]
            exact hColComp l.toMatrix (localCircuit L₂) u_j s t UAl UBl UAp UBp hCol_l hCol_2
      · right
        refine ⟨pref, [l], s, UAl, UBl, rfl, hsGood, ?_⟩
        simpa [localCircuit] using hCol_l
  have hMain : ∀ (L : List (LocalLetter B)), (∀ l ∈ L, l.toMatrix ∈ ctx.G) →
      ∀ (v : Bus B), v.1 = c1 →
        ∃ (y : Bus B) (UA UB : QMat), IsGood y ∧ ColMonomial (localCircuit L) v y UA UB ∧
          ∀ (L₁ L₂ : List (LocalLetter B)), L = L₁ ++ L₂ →
            ∃ (y₁ : Bus B) (UA₁ UB₁ UA₂ UB₂ : QMat),
              IsGood y₁ ∧ ColMonomial (localCircuit L₁) v y₁ UA₁ UB₁ ∧
              ColMonomial (localCircuit L₂) y₁ y UA₂ UB₂ := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
      intro _ v hv1
      refine ⟨v, 1, 1, hOrdC1Good v hv1, by simpa [localCircuit] using colMonomial_one v, ?_⟩
      intro L₁ L₂ hEq
      have h12 : L₁ = [] ∧ L₂ = [] := List.append_eq_nil_iff.mp hEq.symm
      rcases h12 with ⟨rfl, rfl⟩
      exact ⟨v, 1, 1, 1, 1, hOrdC1Good v hv1, by simpa [localCircuit] using colMonomial_one v,
        by simpa [localCircuit] using colMonomial_one v⟩
    | append_singleton pref l ih =>
      intro hL v hv1
      have hPrefMem : ∀ x ∈ pref, x.toMatrix ∈ ctx.G :=
        fun x hx => hL x (List.mem_append_left _ hx)
      have hlMem : l.toMatrix ∈ ctx.G := hL l (List.mem_append_right _ (List.mem_singleton_self l))
      obtain ⟨y, UAp, UBp, hyGood, hCol_p, hSplits_p⟩ := ih hPrefMem v hv1
      have hLiftSplits : ∀ (y_new : Bus B) (UAl UBl : QMat),
          IsGood y_new → ColMonomial l.toMatrix y y_new UAl UBl →
          ∀ (L₁ L₂ : List (LocalLetter B)), pref ++ [l] = L₁ ++ L₂ →
            ∃ (y₁ : Bus B) (UA₁ UB₁ UA₂ UB₂ : QMat),
              IsGood y₁ ∧ ColMonomial (localCircuit L₁) v y₁ UA₁ UB₁ ∧
              ColMonomial (localCircuit L₂) y₁ y_new UA₂ UB₂ := by
        intro y_new UAl UBl hyNewGood hCol_l L₁ L₂ hEq
        rcases List.eq_nil_or_concat L₂ with rfl | ⟨L₂', l', rfl⟩
        · rw [List.append_nil] at hEq; subst hEq
          refine ⟨y_new, UAl * UAp, UBl * UBp, 1, 1, hyNewGood, ?_, by simpa [localCircuit] using colMonomial_one y_new⟩
          rw [localCircuit_append_singleton]
          exact hColComp l.toMatrix (localCircuit pref) v y y_new UAl UBl UAp UBp hCol_l hCol_p
        · rw [List.concat_eq_append, ← List.append_assoc] at hEq
          obtain ⟨hPrefEq, hlEq⟩ := List.append_inj' hEq rfl
          have hlEq' : l = l' := List.singleton_inj.mp hlEq
          subst hlEq'
          obtain ⟨y₁, UA₁, UB₁, UA₂, UB₂, hy₁Good, hC1, hC2⟩ := hSplits_p L₁ L₂' hPrefEq
          refine ⟨y₁, UA₁, UB₁, UAl * UA₂, UBl * UB₂, hy₁Good, hC1, ?_⟩
          rw [List.concat_eq_append, localCircuit_append_singleton]
          exact hColComp l.toMatrix (localCircuit L₂') y₁ y y_new UAl UBl UA₂ UB₂ hCol_l hC2
      cases l with
      | siteA gA =>
        obtain ⟨y', Ay, hy'Good, hAyU, hColA⟩ := hGoodAlice gA hlMem y hyGood
        have hCol_l : ColMonomial (LocalLetter.siteA gA).toMatrix y y' Ay 1 := by
          simpa only [Matrix.mul_one] using
            colMonomial_mul_liftA 1 gA y y y' 1 1 Ay (colMonomial_one y) hAyU hColA
        refine ⟨y', Ay * UAp, UBp, hy'Good, ?_, hLiftSplits y' Ay 1 hy'Good hCol_l⟩
        rw [localCircuit_append_singleton]
        exact colMonomial_mul_liftA (localCircuit pref) gA v y y' UAp UBp Ay hCol_p hAyU hColA
      | siteB gB =>
        obtain ⟨π, V, hV, hForm⟩ := hMonB gB hlMem
        have hCol_b_y : ColMonomial (LocalLetter.siteB gB).toMatrix y (π y) 1 (V y) := by
          simpa only [Matrix.mul_one] using
            colMonomial_mul_liftB 1 gB y y 1 1 (colMonomial_one y) π V hV hForm
        have hCol_all : ColMonomial (localCircuit (pref ++ [LocalLetter.siteB gB])) v (π y) UAp (V y * UBp) := by
          rw [localCircuit_append_singleton]
          exact colMonomial_mul_liftB (localCircuit pref) gB v y UAp UBp hCol_p π V hV hForm
        by_cases hzGood : IsGood (π y)
        · exact ⟨π y, UAp, V y * UBp, hzGood, hCol_all, hLiftSplits (π y) 1 (V y) hzGood hCol_b_y⟩
        · exfalso
          have hzBad : ∃ (gA₂ : SiteGate B) (O₀ : QMat) (u : Bus B),
              localLiftA gA₂ ∈ ctx.G ∧ u ≠ π y ∧ siteBlock (mgMat gA₂ O₀) (π y) u ≠ 0 := by
            by_contra hNo; push_neg at hNo; exact hzGood hNo
          obtain ⟨gA₂, O₀, u, hgA₂, huz, hSBne⟩ := hzBad
          have hNe₂ : mgMat gA₂ O₀ (0, π y) (0, u) ≠ 0 := by
            intro h0
            have hEq := hAllZ_block_eq gA₂ (fun O' x' y' hxy' => hAllZ gA₂ O' x' y' hgA₂ hxy') O₀ (π y) u huz.symm
            rw [h0, zero_smul] at hEq; exact hSBne hEq
          let u' := π.symm u
          have hu'y : u' ≠ y := fun eq => huz (by rw [← eq, Equiv.apply_symm_apply])
          have hCol_b_u : ColMonomial (LocalLetter.siteB gB).toMatrix u' u 1 (V u') := by
            simpa only [u', Equiv.apply_symm_apply, Matrix.mul_one] using
              colMonomial_mul_liftB 1 gB u' u' 1 1 (colMonomial_one u') π V hV hForm
          by_cases hu'Good : IsGood u'
          · rcases hBwdSplit pref hPrefMem u' hu'Good with
              ⟨w, UAw, UBw, hCol_w⟩ | ⟨L₁, L₂, u_j, UA₂, UB₂, hSplit, hu_jBad, hCol_u2⟩
            · have hCol_w_all : ColMonomial (localCircuit (pref ++ [LocalLetter.siteB gB])) w u UAw (V u' * UBw) := by
                rw [localCircuit_append_singleton]
                simpa only [Matrix.one_mul] using
                  hColComp (LocalLetter.siteB gB).toMatrix (localCircuit pref) w u' u 1 (V u') UAw UBw hCol_b_u hCol_w
              have hvw : v ≠ w := by
                intro hEq; subst hEq
                have hSum1 : ∑ a1 : Qubit, ∑ b1 : Qubit,
                    star (localCircuit (pref ++ [LocalLetter.siteB gB]) ((a1, b1), π y) ((0, 0), v)) *
                    localCircuit (pref ++ [LocalLetter.siteB gB]) ((a1, b1), π y) ((0, 0), v) = 1 := by
                  have hEnt (a1 b1 : Qubit) :
                      localCircuit (pref ++ [LocalLetter.siteB gB]) ((a1, b1), π y) ((0, 0), v) =
                      UAp a1 0 * (V y * UBp) b1 0 := by
                    simpa only [↓reduceIte] using hCol_all.2.2 a1 b1 0 0 (π y)
                  simp_rw [hEnt]
                  have h1 : (UApᴴ * UAp) 0 0 * ((V y * UBp)ᴴ * (V y * UBp)) 0 0 = 1 := by
                    rw [hCol_all.1, hCol_all.2.1]; simp
                  rw [← h1]
                  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, star_mul']; ring
                have hSum0 : ∑ a1 : Qubit, ∑ b1 : Qubit,
                    star (localCircuit (pref ++ [LocalLetter.siteB gB]) ((a1, b1), π y) ((0, 0), v)) *
                    localCircuit (pref ++ [LocalLetter.siteB gB]) ((a1, b1), π y) ((0, 0), v) = 0 := by
                  refine Finset.sum_eq_zero fun a1 _ => Finset.sum_eq_zero fun b1 _ => ?_
                  rw [hCol_w_all.2.2 a1 b1 0 0 (π y), if_neg huz.symm, mul_zero]
                rw [hSum0] at hSum1; exact zero_ne_one hSum1
              exact c2_hAllZ_colMonomial_pair_ordC1_false ctx h c0 c1 hc01 hPc0 hNotPc1 hAllZ
                (localCircuit (pref ++ [LocalLetter.siteB gB])) (localCircuit_mem_G ctx _ hL)
                v w (π y) u hv1 hvw huz.symm UAp (V y * UBp) UAw (V u' * UBw) hCol_all hCol_w_all
                gA₂ hgA₂ O₀ hNe₂
            · obtain ⟨y₁, _, _, UA_s, UB_s, hy₁Good, _, hCol_y2⟩ := hSplits_p L₁ L₂ hSplit
              have hSufMem : ∀ x ∈ L₂ ++ [LocalLetter.siteB gB], x.toMatrix ∈ ctx.G := by
                intro x hx
                rcases List.mem_append.mp hx with hx2 | hxB
                · exact hPrefMem x (hSplit ▸ List.mem_append_right _ hx2)
                · rw [List.mem_singleton.mp hxB]; exact hlMem
              have hCol_suf_y : ColMonomial (localCircuit (L₂ ++ [LocalLetter.siteB gB])) y₁ (π y) UA_s (V y * UB_s) := by
                rw [localCircuit_append_singleton]
                simpa only [Matrix.one_mul] using
                  hColComp (LocalLetter.siteB gB).toMatrix (localCircuit L₂) y₁ y (π y) 1 (V y) UA_s UB_s hCol_b_y hCol_y2
              have hCol_suf_u : ColMonomial (localCircuit (L₂ ++ [LocalLetter.siteB gB])) u_j u UA₂ (V u' * UB₂) := by
                rw [localCircuit_append_singleton]
                simpa only [Matrix.one_mul] using
                  hColComp (LocalLetter.siteB gB).toMatrix (localCircuit L₂) u_j u' u 1 (V u') UA₂ UB₂ hCol_b_u hCol_u2
              have hy₁u_j : y₁ ≠ u_j := fun eq => hu_jBad (eq ▸ hy₁Good)
              have hu_jBad' : ∃ (gA₃ : SiteGate B) (O₁ : QMat) (w_j : Bus B),
                  localLiftA gA₃ ∈ ctx.G ∧ w_j ≠ u_j ∧ siteBlock (mgMat gA₃ O₁) u_j w_j ≠ 0 := by
                by_contra hNo; push_neg at hNo; exact hu_jBad hNo
              obtain ⟨gA₃, O₁, w_j, hgA₃, hwu_j, hSB3ne⟩ := hu_jBad'
              have hNe₃ : mgMat gA₃ O₁ (0, u_j) (0, w_j) ≠ 0 := by
                intro h0
                have hEq := hAllZ_block_eq gA₃ (fun O' x' y' hxy' => hAllZ gA₃ O' x' y' hgA₃ hxy') O₁ u_j w_j hwu_j.symm
                rw [h0, zero_smul] at hEq; exact hSB3ne hEq
              obtain ⟨y', Ay, hy'Good, hAyU, hColA₃_y⟩ := hGoodAlice gA₃ hgA₃ y₁ hy₁Good
              exact c2_hAllZ_colMonomial_overlap_bad_false ctx h hZeroAll hAllZ
                (localCircuit (L₂ ++ [LocalLetter.siteB gB])) (localCircuit_mem_G ctx _ hSufMem)
                y₁ u_j (π y) u huz.symm hy₁u_j UA_s (V y * UB_s) UA₂ (V u' * UB₂)
                hCol_suf_y hCol_suf_u gA₂ hgA₂ O₀ hNe₂ gA₃ hgA₃ w_j hwu_j.symm O₁ hNe₃
                y' Ay hAyU hColA₃_y hy'Good
          · have hu'Bad : ∃ (gA₃ : SiteGate B) (O₁ : QMat) (w_j : Bus B),
                localLiftA gA₃ ∈ ctx.G ∧ w_j ≠ u' ∧ siteBlock (mgMat gA₃ O₁) u' w_j ≠ 0 := by
              by_contra hNo; push_neg at hNo; exact hu'Good hNo
            obtain ⟨gA₃, O₁, w_j, hgA₃, hwu', hSB3ne⟩ := hu'Bad
            have hNe₃ : mgMat gA₃ O₁ (0, u') (0, w_j) ≠ 0 := by
              intro h0
              have hEq := hAllZ_block_eq gA₃ (fun O' x' y' hxy' => hAllZ gA₃ O' x' y' hgA₃ hxy') O₁ u' w_j hwu'.symm
              rw [h0, zero_smul] at hEq; exact hSB3ne hEq
            obtain ⟨y', Ay, hy'Good, hAyU, hColA₃_y⟩ := hGoodAlice gA₃ hgA₃ y hyGood
            exact c2_hAllZ_colMonomial_overlap_bad_false ctx h hZeroAll hAllZ
              (LocalLetter.siteB gB).toMatrix hlMem y u' (π y) u huz.symm hu'y.symm
              1 (V y) 1 (V u') hCol_b_y hCol_b_u gA₂ hgA₂ O₀ hNe₂ gA₃ hgA₃ w_j hwu'.symm O₁ hNe₃
              y' Ay hAyU hColA₃_y hy'Good
  let ordC1 : Finset (Bus B) := Finset.univ.filter (fun x : Bus B => x.1 = c1)
  have hWordAll : ∀ v ∈ ordC1, ∃ (y : Bus B) (UA UB : QMat), ColMonomial ctx.T v y UA UB := by
    intro v hv
    obtain ⟨y, UA, UB, _, hCol, _⟩ := hMain wordLetters hWordMem v (Finset.mem_filter.mp hv).2
    exact ⟨y, UA, UB, hWordT ▸ hCol⟩
  choose f hf using hWordAll
  have hfInj : ∀ (v1 : Bus B) (hv1 : v1 ∈ ordC1) (v2 : Bus B) (hv2 : v2 ∈ ordC1),
      f v1 hv1 = f v2 hv2 → v1 = v2 := by
    intro v1 hv1 v2 hv2 hEq
    by_contra hne
    obtain ⟨UA1, UB1, hC1⟩ := hf v1 hv1
    obtain ⟨UA2, UB2, hC2⟩ := hf v2 hv2
    rw [hEq] at hC1
    have hTUnit : ctx.Tᴴ * ctx.T = 1 := (ctx.hG_unit _ ctx.hT_mem).1
    have hOrth (a2 b2 : Qubit) : (ctx.Tᴴ * ctx.T) ((a2, b2), v1) ((0, 0), v2) = 0 := by
      rw [hTUnit, Matrix.one_apply, if_neg (by intro hE; exact hne (congrArg Prod.snd hE))]
    have hSum0 : ∑ a2 : Qubit, ∑ b2 : Qubit,
        star (ctx.T ((a2, b2), f v2 hv2) ((0, 0), v2)) * ctx.T ((a2, b2), f v2 hv2) ((0, 0), v2) = 0 := by
      have hCol1 (a1 b1 : Qubit) :
          ∑ a0 : Qubit, ∑ b0 : Qubit,
            star (UA1 a0 a1 * UB1 b0 b1) * ctx.T ((a0, b0), f v2 hv2) ((0, 0), v2) = 0 := by
        have h1 := hOrth a1 b1
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single (f v2 hv2)] at h1
        · rw [Fintype.sum_prod_type] at h1
          have hStep : ∑ a0 : Qubit, ∑ b0 : Qubit,
              ctx.Tᴴ ((a1, b1), v1) ((a0, b0), f v2 hv2) * ctx.T ((a0, b0), f v2 hv2) ((0, 0), v2) =
              ∑ a0 : Qubit, ∑ b0 : Qubit,
              star (UA1 a0 a1 * UB1 b0 b1) * ctx.T ((a0, b0), f v2 hv2) ((0, 0), v2) := by
            refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun b0 _ => ?_
            rw [Matrix.conjTranspose_apply, hC1.2.2 a0 b0 a1 b1 (f v2 hv2), if_pos rfl]
          rw [← hStep]; exact h1
        · intro k _ hk; refine Finset.sum_eq_zero fun q _ => ?_
          rcases q with ⟨a0, b0⟩
          rw [Matrix.conjTranspose_apply, hC1.2.2 a0 b0 a1 b1 k, if_neg hk, star_zero, zero_mul]
        · intro hf2; exact (hf2 (Finset.mem_univ _)).elim
      refine Finset.sum_eq_zero fun a2 _ => Finset.sum_eq_zero fun b2 _ => ?_
      have hZero : ctx.T ((a2, b2), f v2 hv2) ((0, 0), v2) = 0 := by
        have hUA1R : UA1 * UA1ᴴ = 1 := mul_eq_one_comm.mp hC1.1
        have hUB1R : UB1 * UB1ᴴ = 1 := mul_eq_one_comm.mp hC1.2.1
        calc ctx.T ((a2, b2), f v2 hv2) ((0, 0), v2)
            = ∑ a0 : Qubit, ∑ b0 : Qubit,
                (UA1 * UA1ᴴ) a2 a0 * (UB1 * UB1ᴴ) b2 b0 * ctx.T ((a0, b0), f v2 hv2) ((0, 0), v2) := by
                rw [hUA1R, hUB1R, Finset.sum_eq_single a2]
                · rw [Finset.sum_eq_single b2]
                  · simp
                  · intro b0 _ hb0; simp [Ne.symm hb0]
                  · intro hb; exact (hb (Finset.mem_univ b2)).elim
                · intro a0 _ ha0; refine Finset.sum_eq_zero fun b0 _ => by simp [Matrix.one_apply, Ne.symm ha0]
                · intro ha; exact (ha (Finset.mem_univ a2)).elim
          _ = ∑ a1 : Qubit, ∑ b1 : Qubit, UA1 a2 a1 * UB1 b2 b1 *
                (∑ a0 : Qubit, ∑ b0 : Qubit,
                  star (UA1 a0 a1 * UB1 b0 b1) * ctx.T ((a0, b0), f v2 hv2) ((0, 0), v2)) := by
                simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, star_mul']; ring
          _ = 0 := Finset.sum_eq_zero fun a1 _ => Finset.sum_eq_zero fun b1 _ => by rw [hCol1 a1 b1, mul_zero]
      rw [hZero, mul_zero]
    have hSum1 : ∑ a2 : Qubit, ∑ b2 : Qubit,
        star (ctx.T ((a2, b2), f v2 hv2) ((0, 0), v2)) * ctx.T ((a2, b2), f v2 hv2) ((0, 0), v2) = 1 := by
      have hEnt (a2 b2 : Qubit) : ctx.T ((a2, b2), f v2 hv2) ((0, 0), v2) = UA2 a2 0 * UB2 b2 0 := by
        simpa only [↓reduceIte] using hC2.2.2 a2 b2 0 0 (f v2 hv2)
      simp_rw [hEnt]
      have h1 : (UA2ᴴ * UA2) 0 0 * (UB2ᴴ * UB2) 0 0 = 1 := by rw [hC2.1, hC2.2.1]; simp
      rw [← h1]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, star_mul']; ring
    rw [hSum0] at hSum1; exact zero_ne_one hSum1
  let fTotal : Bus B → Bus B := fun v => if hv : v ∈ ordC1 then f v hv else v
  have hMapOrd : ctx.T * wholeCompProj ordC1 * ctx.Tᴴ = wholeCompProj (ordC1.image fTotal) := by
    refine colMonomial_wholeCompProj ctx.T ordC1 fTotal ?_ ?_
    · intro v1 hv1 v2 hv2 hEq
      simp only [fTotal, dif_pos hv1, dif_pos hv2] at hEq
      exact hfInj v1 hv1 v2 hv2 hEq
    · intro v hv
      simp only [fTotal, dif_pos hv]
      exact hf v hv
  rcases q_eq c1 with rfl | rfl
  · have hOrd0 : ordC1 = orderZeroSet B := by ext x; simp [ordC1, orderZeroSet]
    rw [hOrd0] at hMapOrd
    exact false_of_strict_b2_orderProj0_bare_bus_image ctx h.H h.diagonal_zero h.nonzero h.kernel _ hMapOrd
  · have hComp : wholeCompProj (orderZeroSet B) = 1 - wholeCompProj ordC1 := by
      ext ⟨p1, m1⟩ ⟨p2, m2⟩
      simp only [wholeCompProj, mediatorSupportProj, Matrix.sub_apply, Matrix.one_apply,
        Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Prod.mk.injEq, orderZeroSet, ordC1,
        Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hp : p1 = p2 <;> by_cases hm : m1 = m2
      · subst hp; subst hm; rcases q_eq m1.1 with h0 | h1
        · simp [h0]
        · simp [h1]
      · simp [hm]
      · simp [hp]
      · simp [hp]
    have hCompS : 1 - wholeCompProj (ordC1.image fTotal) = wholeCompProj (ordC1.image fTotal)ᶜ := by
      ext ⟨p1, m1⟩ ⟨p2, m2⟩
      simp only [wholeCompProj, mediatorSupportProj, Matrix.sub_apply, Matrix.one_apply,
        Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Prod.mk.injEq, Finset.mem_compl]
      by_cases hp : p1 = p2 <;> by_cases hm : m1 = m2
      · subst hp; subst hm; by_cases hs : m1 ∈ ordC1.image fTotal <;> simp [hs]
      · simp [hm]
      · simp [hp]
      · simp [hp]
    have hT0 : ctx.T * wholeCompProj (orderZeroSet B) * ctx.Tᴴ = wholeCompProj (ordC1.image fTotal)ᶜ := by
      have hTR : ctx.T * ctx.Tᴴ = 1 := (ctx.hG_unit _ ctx.hT_mem).2
      rw [hComp, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hTR, hMapOrd, hCompS]
    exact false_of_strict_b2_orderProj0_bare_bus_image ctx h.H h.diagonal_zero h.nonzero h.kernel _ hT0

/-! ### Section 2B: ZERO-`ZeroOffPhase` `hAllZ` Degree-≤-1 (`3 ≤ h.edgeCount`) & Callback 2a (`3 ≤ edgeCount`) Closure -/

/-- For any unit vector `em : Qubit → ℂ`, the rank-1 projector `P = |em⟩⟨em|` has nonzero trace
against `ctx.ω` (`(sliceB ctx P).trace ≠ 0`), because `ctx.ω ≥ 0` and `P ∉ ℂ • pauliZ`. -/
private lemma sliceB_rank1_trace_ne_zero [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (em : Qubit → ℂ) (hem : (∑ a : Qubit, star (em a) * em a) = 1) :
    (sliceB ctx (Matrix.of fun a b => em a * star (em b))).trace ≠ 0 := by
  let P : QMat := Matrix.of fun a b => em a * star (em b)
  intro hTr0
  have hQuad (w : Qubit → ℂ) :
      0 ≤ (∑ b1 : Qubit, ∑ b2 : Qubit, star (w b1) * sliceB ctx P b1 b2 * w b2).re ∧
      (∑ b1 : Qubit, ∑ b2 : Qubit, star (w b1) * sliceB ctx P b1 b2 * w b2).im = 0 := by
    let v : Path → ℂ := fun p => em p.1 * w p.2
    have hEq : (∑ b1 : Qubit, ∑ b2 : Qubit, star (w b1) * sliceB ctx P b1 b2 * w b2) =
        star v ⬝ᵥ ctx.ω.matrix.mulVec v := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, v, sliceB, sliceA_r3,
        QuantumContext.swap, Density.reindex, Matrix.submatrix_apply, Equiv.prodComm_symm,
        Equiv.prodComm_apply, Prod.swap_prod_mk, P, Matrix.of_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, star_mul']
      ring
    rw [hEq]
    have hPSD := ctx.ω.positive
    have hNonneg : 0 ≤ star v ⬝ᵥ ctx.ω.matrix.mulVec v := by
      have h1 := hPSD.2 (Finsupp.equivFunOnFinite.symm v)
      have hEqF :
          ((Finsupp.equivFunOnFinite.symm v).sum fun i xi =>
            (Finsupp.equivFunOnFinite.symm v).sum fun j xj =>
              (starRingEnd ℂ) xi * ctx.ω.matrix i j * xj) =
          star v ⬝ᵥ (ctx.ω.matrix *ᵥ v) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        change (starRingEnd ℂ) (v i) * ctx.ω.matrix i j * v j = star (v i) * (ctx.ω.matrix i j * v j)
        simp only [Complex.star_def]; ring
      simpa [hEqF] using h1
    have hReal : star (star v ⬝ᵥ ctx.ω.matrix.mulVec v) = star v ⬝ᵥ ctx.ω.matrix.mulVec v := by
      have hH := hPSD.1
      calc star (star v ⬝ᵥ ctx.ω.matrix.mulVec v)
          = ∑ p : Path, ∑ q : Path, star (star (v p) * (ctx.ω.matrix p q * v q)) := by
              simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, Finset.mul_sum]
        _ = ∑ q : Path, ∑ p : Path, star (v q) * (ctx.ω.matrix q p * v p) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
              have hqp : star (ctx.ω.matrix p q) = ctx.ω.matrix q p := by
                simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq q) p
              simp only [star_mul', star_star, hqp]; ring
        _ = star v ⬝ᵥ ctx.ω.matrix.mulVec v := by
              simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    have hIm : (star v ⬝ᵥ ctx.ω.matrix.mulVec v).im = 0 := by
      have h1 := congrArg Complex.im hReal
      simp only [Complex.star_def, Complex.conj_im] at h1; linarith
    exact ⟨(Complex.le_def.mp hNonneg).1, hIm⟩
  have hS00 := hQuad (fun b => if b = 0 then 1 else 0)
  have hS11 := hQuad (fun b => if b = 1 then 1 else 0)
  simp only [Fin.sum_univ_two, ↓reduceIte, Fin.zero_ne_one, Fin.zero_ne_one.symm,
    star_one, star_zero, one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add] at hS00 hS11
  have hTrEq : sliceB ctx P 0 0 + sliceB ctx P 1 1 = 0 := by
    simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hTr0
  have h00_re : (sliceB ctx P 0 0).re = 0 := by
    have h1 := congrArg Complex.re hTrEq
    simp only [Complex.add_re, Complex.zero_re] at h1
    linarith [hS00.1, hS11.1]
  have h11_re : (sliceB ctx P 1 1).re = 0 := by
    have h1 := congrArg Complex.re hTrEq
    simp only [Complex.add_re, Complex.zero_re] at h1
    linarith [hS00.1, hS11.1]
  have h00 : sliceB ctx P 0 0 = 0 := Complex.ext h00_re hS00.2
  have h11 : sliceB ctx P 1 1 = 0 := Complex.ext h11_re hS11.2
  have hHerm : (sliceB ctx P)ᴴ = sliceB ctx P := by
    have hPH : Pᴴ = P := by
      ext a b; simp [P, Matrix.conjTranspose_apply, mul_comm]
    rw [sliceB_conjTranspose ctx P, hPH]
  have h10 : sliceB ctx P 1 0 = star (sliceB ctx P 0 1) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hHerm 1) 0).symm
  have h01 : sliceB ctx P 0 1 = 0 := by
    have hQ := (hQuad (fun b => if b = 0 then 1 else -(sliceB ctx P 1 0))).1
    simp only [Fin.sum_univ_two, ↓reduceIte, Fin.zero_ne_one.symm,
      h00, h11, h10, star_one, star_neg, star_star, one_mul, mul_one, zero_mul, mul_zero,
      zero_add, neg_mul, mul_neg, neg_zero, add_zero] at hQ
    have hNorm : (-(sliceB ctx P 0 1 * star (sliceB ctx P 0 1)) +
        -(sliceB ctx P 0 1 * star (sliceB ctx P 0 1))).re =
        -2 * Complex.normSq (sliceB ctx P 0 1) := by
      simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.normSq_apply]; ring
    rw [hNorm] at hQ
    exact Complex.normSq_eq_zero.mp (by linarith [Complex.normSq_nonneg (sliceB ctx P 0 1)])
  have hS0 : sliceB ctx P = 0 := by
    ext a b
    rcases q_eq a with rfl | rfl <;> rcases q_eq b with rfl | rfl
    · exact h00
    · exact h01
    · rw [h10, h01, star_zero]; rfl
    · exact h11
  obtain ⟨c, hc⟩ := (sliceB_eq_zero_iff ctx h P).mp hS0
  have hTrP : P.trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, P, Matrix.of_apply]
    simpa only [mul_comm] using hem
  have hTrZ : (c • pauliZ).trace = 0 := by
    rw [Matrix.trace_smul, pauliZ_trace, smul_zero]
  rw [hc, hTrZ] at hTrP
  exact zero_ne_one hTrP

/-- **ZERO-`ZeroOffPhase` `hAllZ` DEGREE-≤-1 THEOREM AT `3 ≤ h.edgeCount` (`hAllZ_deg_le_one_of_ge3`):**
For ANY `3 ≤ h.edgeCount` and ANY `hAllZ` Alice gate `gA ∈ ctx.G` (ZERO `ZeroOffPhaseOnOrder c0`!),
if `z ≠ u` has nonzero `(z, u)` block in `mgMat gA O₀`, then `siteBlock (mgMat gA O) z k = 0` for
every `k ≠ z, u` and every `O : QMat`. -/
private lemma hAllZ_deg_le_one_of_ge3 [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hCount3 : 3 ≤ h.edgeCount)
    (gA : SiteGate B) (hgA : localLiftA gA ∈ ctx.G)
    (hAllZ : ∀ (O : QMat) (x y : Bus B), x ≠ y → ∃ z : ℂ, siteBlock (mgMat gA O) x y = z • pauliZ)
    (z u : Bus B) (hzu : z ≠ u) (O₀ : QMat) (hNe : mgMat gA O₀ (0, z) (0, u) ≠ 0) :
    ∀ (O : QMat) (k : Bus B), k ≠ z → k ≠ u → siteBlock (mgMat gA O) z k = 0 := by
  have hgAU : gAᴴ * gA = 1 := localLiftA_unitary_left gA (ctx.hG_unit _ hgA).1
  have hgAH : localLiftA gAᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ hgA
  -- Helper: any active vertex `v` with neighbor `w` yields a pure Alice ray `em` and a rank-2
  -- diagonal bare bus subset `S_v` (`|S_v| = 2`) with `gA * siteSupport {v} * gAᴴ = |em⟩⟨em| ⊗ S_v`.
  have hActiveSupp : ∀ (v w : Bus B) (hvw : v ≠ w) (O₁ : QMat), mgMat gA O₁ (0, v) (0, w) ≠ 0 →
      ∃ (em : Qubit → ℂ) (p : Qubit → Bus B → ℂ) (Sv : Finset (Bus B)),
        (∑ a : Qubit, star (em a) * em a) = 1 ∧
        (∀ a x b, gA (a, x) (b, v) = em a * p b x) ∧
        (∀ b1 b2 : Qubit, (∑ x : Bus B, star (p b1 x) * p b2 x) = if b1 = b2 then 1 else 0) ∧
        Sv.card = 2 ∧
        (∀ x y : Bus B, p 0 x * star (p 0 y) + p 1 x * star (p 1 y) = mediatorSupportProj Sv x y) := by
    intro v w hvw O₁ hNe1
    obtain ⟨ep, hep, hAnnEp⟩ := hAllZ_psi_rank1_pure gA hgAU hAllZ v w hvw O₁ hNe1
    let em : Qubit → ℂ := fun a => if a = 0 then star (ep 1) else -(star (ep 0))
    have hem : (∑ a : Qubit, star (em a) * em a) = 1 := by
      simp only [Fin.sum_univ_two, em, ↓reduceIte, Fin.zero_ne_one.symm, star_neg, star_star, neg_mul,
        mul_neg, neg_neg]
      simp only [Fin.sum_univ_two] at hep
      linear_combination hep
    have hOrthEmEp : (∑ a : Qubit, star (ep a) * em a) = 0 := by
      simp only [Fin.sum_univ_two, em, ↓reduceIte, Fin.zero_ne_one.symm]; ring
    have hComp (a a' : Qubit) : em a * star (em a') + ep a * star (ep a') = if a = a' then 1 else 0 := by
      simp only [Fin.sum_univ_two] at hep
      rcases q_eq a with rfl | rfl <;> rcases q_eq a' with rfl | rfl
      · simp only [em, ↓reduceIte, star_star]; linear_combination hep
      · simp only [em, ↓reduceIte, Fin.zero_ne_one, Fin.zero_ne_one.symm, star_neg, star_star]; ring
      · simp only [em, ↓reduceIte, Fin.zero_ne_one.symm, star_star]; ring
      · simp only [em, ↓reduceIte, Fin.zero_ne_one.symm, star_neg, star_star, neg_mul, mul_neg, neg_neg]
        linear_combination hep
    let p : Qubit → Bus B → ℂ := fun b x => ∑ a' : Qubit, star (em a') * gA (a', x) (b, v)
    have hFac (a : Qubit) (x : Bus B) (b : Qubit) : gA (a, x) (b, v) = em a * p b x := by
      have h0 := hAnnEp x b
      have h1 : gA (a, x) (b, v) = ∑ a' : Qubit, (em a * star (em a') + ep a * star (ep a')) * gA (a', x) (b, v) := by
        rw [Finset.sum_eq_single a]
        · rw [hComp a a, if_pos rfl, one_mul]
        · intro a' _ ha'; rw [hComp a a', if_neg ha'.symm, zero_mul]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      rw [h1]
      simp only [p, Fin.sum_univ_two] at h0 ⊢
      linear_combination ep a * h0
    have hPorth (b1 b2 : Qubit) :
        (∑ x : Bus B, star (p b1 x) * p b2 x) = if b1 = b2 then 1 else 0 := by
      have hU := congrFun (congrFun hgAU (b1, v)) (b2, v)
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at hU
      have hLHS : ∑ a : Qubit, ∑ x : Bus B, gAᴴ (b1, v) (a, x) * gA (a, x) (b2, v) =
          (∑ a : Qubit, star (em a) * em a) * (∑ x : Bus B, star (p b1 x) * p b2 x) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Matrix.conjTranspose_apply, hFac a x b1, hFac a x b2, star_mul']; ring
      rw [hLHS, hem, one_mul] at hU
      simpa [Matrix.one_apply] using hU
    let Pv : CMatrix (Bus B) (Bus B) := Matrix.of fun x y => p 0 x * star (p 0 y) + p 1 x * star (p 1 y)
    have hPvH : Pv.IsHermitian := by
      ext x y; simp [Pv, Matrix.conjTranspose_apply, star_mul', mul_comm]
    have hPvI : Pv * Pv = Pv := by
      ext x y
      rw [Matrix.mul_apply]
      have h00 := hPorth 0 0; have h01 := hPorth 0 1; have h10 := hPorth 1 0; have h11 := hPorth 1 1
      simp only [↓reduceIte, Fin.zero_ne_one, Fin.zero_ne_one.symm] at h00 h01 h10 h11
      have hExp : ∑ m : Bus B, Pv x m * Pv m y =
          p 0 x * star (p 0 y) * (∑ m : Bus B, star (p 0 m) * p 0 m) +
          p 0 x * star (p 1 y) * (∑ m : Bus B, star (p 0 m) * p 1 m) +
          p 1 x * star (p 0 y) * (∑ m : Bus B, star (p 1 m) * p 0 m) +
          p 1 x * star (p 1 y) * (∑ m : Bus B, star (p 1 m) * p 1 m) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Pv, Matrix.of_apply]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hExp, h00, h01, h10, h11]; simp [Pv]
    have hPvTr : Pv.trace = (2 : ℂ) := by
      have h00 := hPorth 0 0; have h11 := hPorth 1 1
      simp only [↓reduceIte] at h00 h11
      calc Pv.trace = ∑ x : Bus B, (p 0 x * star (p 0 x) + p 1 x * star (p 1 x)) := rfl
        _ = (∑ x : Bus B, star (p 0 x) * p 0 x) + (∑ x : Bus B, star (p 1 x) * p 1 x) := by
            rw [Finset.sum_add_distrib]
            congr 1 <;> refine Finset.sum_congr rfl fun x _ => mul_comm _ _
        _ = 1 + 1 := by rw [h00, h11]
        _ = 2 := by norm_num
    -- Prove `(Pv * X).trace = 0` for all `X ∈ ker(h.H)` from `ctx.hAnn (localLiftA gAᴴ)`!
    let Em : QMat := Matrix.of fun a b => em a * star (em b)
    have hEmTrNe : (sliceB ctx Em).trace ≠ 0 := sliceB_rank1_trace_ne_zero ctx h em hem
    have hOrth (X : CMatrix (Bus B) (Bus B)) (hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
        (Pv * X).trace = 0 := by
      have hCE := (ctx.hAnn _ hgAH X hKer).2 v
      rw [compressedEffect_trace_eq_diag_sum] at hCE
      have hEval : (∑ q : Path, (localLiftA gAᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gAᴴ)ᴴ) (q, v) (q, v)) =
          (sliceB ctx Em).trace * (Pv * X).trace := by
        have hTerm (a b : Qubit) :
            (localLiftA gAᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gAᴴ)ᴴ) ((a, b), v) ((a, b), v) =
            ∑ a1 : Qubit, ∑ a2 : Qubit, ∑ x : Bus B, ∑ y : Bus B,
              star (em a1) * star (p a x) * (ctx.ω.matrix (a1, b) (a2, b) * X x y) * (em a2 * p a y) := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          have hL (q2 : Path) (y : Bus B) :
              (localLiftA gAᴴ * (ctx.ω.matrix ⊗ₖ X)) ((a, b), v) (q2, y) =
              ∑ a1 : Qubit, ∑ x : Bus B, star (em a1) * star (p a x) * (ctx.ω.matrix (a1, b) q2 * X x y) := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm,
              Finset.sum_eq_single b]
            · refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun x _ => ?_
              rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply, if_pos rfl,
                Matrix.conjTranspose_apply, hFac a1 x a, star_mul', Matrix.kroneckerMap_apply]
            · intro b1 _ hb1; refine Finset.sum_eq_zero fun a1 _ => Finset.sum_eq_zero fun x _ => by
                simp [hb1.symm]
            · intro hb; exact (hb (Finset.mem_univ b)).elim
          simp_rw [hL]
          rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b]
          · have hR (a2 : Qubit) (y : Bus B) :
                (localLiftA gAᴴ)ᴴ ((a2, b), y) ((a, b), v) = em a2 * p a y := by
              rw [Matrix.conjTranspose_apply, HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply,
                if_pos rfl, Matrix.conjTranspose_apply, star_star, hFac a2 y a]
            simp_rw [hR, Finset.sum_mul]
            calc ∑ a2 : Qubit, ∑ y : Bus B, ∑ a1 : Qubit, ∑ x : Bus B,
                    star (em a1) * star (p a x) * (ctx.ω.matrix (a1, b) (a2, b) * X x y) * (em a2 * p a y)
                = ∑ a2 : Qubit, ∑ a1 : Qubit, ∑ y : Bus B, ∑ x : Bus B,
                    star (em a1) * star (p a x) * (ctx.ω.matrix (a1, b) (a2, b) * X x y) * (em a2 * p a y) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ a1 : Qubit, ∑ a2 : Qubit, ∑ y : Bus B, ∑ x : Bus B,
                    star (em a1) * star (p a x) * (ctx.ω.matrix (a1, b) (a2, b) * X x y) * (em a2 * p a y) :=
                  Finset.sum_comm
              _ = ∑ a1 : Qubit, ∑ a2 : Qubit, ∑ x : Bus B, ∑ y : Bus B,
                    star (em a1) * star (p a x) * (ctx.ω.matrix (a1, b) (a2, b) * X x y) * (em a2 * p a y) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · intro b2 _ hb2; refine Finset.sum_eq_zero fun a2 _ => Finset.sum_eq_zero fun y _ => by
              rw [Matrix.conjTranspose_apply, HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply,
                if_neg hb2.symm, star_zero, mul_zero]
          · intro hb; exact (hb (Finset.mem_univ b)).elim
        rw [Fintype.sum_prod_type]
        simp_rw [hTerm]
        have hTrEm : (sliceB ctx Em).trace =
            ∑ b : Qubit, ∑ a1 : Qubit, ∑ a2 : Qubit, ctx.ω.matrix (a1, b) (a2, b) * (em a2 * star (em a1)) := by
          simp only [Matrix.trace, Matrix.diag_apply, sliceB, sliceA_r3, QuantumContext.swap,
            Density.reindex, Matrix.submatrix_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
            Prod.swap_prod_mk, Em, Matrix.of_apply, Fin.sum_univ_two]
        have hTrPvX : (Pv * X).trace =
            ∑ x : Bus B, ∑ y : Bus B, (p 0 y * star (p 0 x) + p 1 y * star (p 1 x)) * X x y := by
          rw [Matrix.trace_mul_comm]
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Pv, Matrix.of_apply]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
        rw [hTrEm, hTrPvX, Finset.sum_mul]
        calc ∑ a : Qubit, ∑ b : Qubit, ∑ a1 : Qubit, ∑ a2 : Qubit, ∑ x : Bus B, ∑ y : Bus B,
                star (em a1) * star (p a x) * (ctx.ω.matrix (a1, b) (a2, b) * X x y) * (em a2 * p a y)
            = ∑ b : Qubit, ∑ a1 : Qubit, ∑ a2 : Qubit, ∑ x : Bus B, ∑ y : Bus B,
                ctx.ω.matrix (a1, b) (a2, b) * (em a2 * star (em a1)) *
                  ((p 0 y * star (p 0 x) + p 1 y * star (p 1 x)) * X x y) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a1 _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a2 _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => by simp only [Fin.sum_univ_two]; ring
          _ = ∑ b : Qubit, (∑ a1 : Qubit, ∑ a2 : Qubit, ctx.ω.matrix (a1, b) (a2, b) * (em a2 * star (em a1))) *
                (∑ x : Bus B, ∑ y : Bus B, (p 0 y * star (p 0 x) + p 1 y * star (p 1 x)) * X x y) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a1 _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a2 _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]
      rw [hEval] at hCE
      exact (mul_eq_zero.mp hCE).resolve_left hEmTrNe
    -- Extract `Pv = diag(d) + t • h.H` with real `d, t`, then apply `strictB2L_proj_t_zero_of_trace_lt_edgeCount`!
    have hExEdge : ∃ u₀ v₀ : Bus B, h.H u₀ v₀ ≠ 0 := by
      by_contra hAll0; push_neg at hAll0
      exact h.nonzero (by ext i j; exact hAll0 i j)
    obtain ⟨u₀, v₀, hH0⟩ := hExEdge
    have huv₀ : u₀ ≠ v₀ := fun eq => hH0 (eq ▸ h.diagonal_zero u₀)
    let tC : ℂ := Pv u₀ v₀ / h.H u₀ v₀
    have hOffEq (i j : Bus B) (hij : i ≠ j) : Pv i j = tC * h.H i j := by
      by_cases hHij : h.H i j = 0
      · have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single j i (1 : ℂ)) := by
          apply (h.kernel _).mpr
          refine ⟨fun k => ?_, ?_⟩
          · have hne : ¬ (j = k ∧ i = k) := fun ⟨a, b⟩ => hij (b.trans a.symm)
            simp [hne]
          · simpa only [Matrix.trace_mul_single, one_smul, MulOpposite.op_one] using hHij
        have hO := hOrth _ hKer
        simp only [Matrix.trace_mul_single, one_smul, MulOpposite.op_one] at hO
        rw [hO, hHij, mul_zero]
      · let Xd : CMatrix (Bus B) (Bus B) :=
          h.H u₀ v₀ • Matrix.single j i (1 : ℂ) - h.H i j • Matrix.single v₀ u₀ (1 : ℂ)
        have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T Xd := by
          apply (h.kernel Xd).mpr
          refine ⟨fun k => ?_, ?_⟩
          · simp only [Xd, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
            have h1 : ¬ (j = k ∧ i = k) := fun ⟨a, b⟩ => hij (b.trans a.symm)
            have h2 : ¬ (v₀ = k ∧ u₀ = k) := fun ⟨a, b⟩ => huv₀ (b.trans a.symm)
            simp [h1, h2]
          · simp only [Xd, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
              Matrix.trace_mul_single, smul_eq_mul, MulOpposite.op_one, one_smul]
            ring
        have hO := hOrth Xd hKer
        simp only [Xd, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
          Matrix.trace_mul_single, smul_eq_mul, MulOpposite.op_one, one_smul] at hO
        dsimp only [tC]; field_simp [hH0]; linear_combination hO
    have htReal : star tC = tC := by
      have hQvu : Pv v₀ u₀ = star (Pv u₀ v₀) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hPvH.eq v₀) u₀).symm
      have hHvu : h.H v₀ u₀ = star (h.H u₀ v₀) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun h.hermitian.eq v₀) u₀).symm
      have hEq := hOffEq v₀ u₀ huv₀.symm
      rw [hQvu, hHvu] at hEq
      have hStar : star tC * star (h.H u₀ v₀) = star (Pv u₀ v₀) := by
        rw [mul_comm (star tC), ← star_mul']
        dsimp only [tC]; rw [mul_div_cancel₀ _ hH0]
      exact mul_right_cancel₀ (star_ne_zero.mpr hH0) (hStar.trans hEq)
    have hdReal (x : Bus B) : star (Pv x x) = Pv x x := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hPvH.eq x) x
    have hPvForm : Pv = Matrix.diagonal (fun x => ((Pv x x).re : ℂ)) + (tC.re : ℂ) • h.H := by
      have htC_eq : (tC.re : ℂ) = tC := by
        have hIm : tC.im = 0 := by
          have h1 := congrArg Complex.im htReal
          simp only [Complex.star_def, Complex.conj_im] at h1; linarith
        exact Complex.ext rfl (by simp [hIm])
      ext i j
      simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        have hIm : (Pv i i).im = 0 := by
          have h1 := congrArg Complex.im (hdReal i)
          simp only [Complex.star_def, Complex.conj_im] at h1; linarith
        rw [if_pos rfl, h.diagonal_zero, mul_zero, add_zero]
        exact Complex.ext rfl (by simp [hIm])
      · rw [if_neg hij, zero_add, htC_eq]; exact hOffEq i j hij
    have ht0 : tC.re = 0 :=
      strictB2L_proj_t_zero_of_trace_lt_edgeCount ctx h Pv (fun x => (Pv x x).re) tC.re
        hPvH hPvI hPvForm 2 (by simpa using hPvTr) (by omega)
    obtain ⟨Sv, hSvc, hSvEq⟩ := diag_proj_eq_mediatorSupportProj Pv (fun x => (Pv x x).re) hPvI
      (by simpa [ht0] using hPvForm) 2 (by simpa using hPvTr)
    exact ⟨em, p, Sv, hem, hFac, hPorth, hSvc, fun x y => congrFun (congrFun hSvEq x) y⟩
  obtain ⟨emZ, pZ, Sz, hemZ, hFacZ, hPorthZ, hSzc, hSzEq⟩ := hActiveSupp z u hzu O₀ hNe
  have hNeAdj : mgMat gA O₀ᴴ (0, u) (0, z) ≠ 0 := by
    have hC := congrFun (congrFun (mgMat_conjTranspose_eq gA O₀) (0, u)) (0, z)
    simp only [Matrix.conjTranspose_apply] at hC
    rw [← hC]; exact star_ne_zero.mpr hNe
  obtain ⟨emU, pU, Su, hemU, hFacU, hPorthU, hSuc, hSuEq⟩ := hActiveSupp u z hzu.symm O₀ᴴ hNeAdj
  -- Compute `(mgMat gA O) (b1, z) (b2, u) = (∑ a1 a2, star(emZ a1) * O a1 a2 * emU a2) * M b1 b2`!
  let M : QMat := Matrix.of fun b1 b2 => ∑ x : Bus B, star (pZ b1 x) * pU b2 x
  let α : QMat → ℂ := fun O => ∑ a1 : Qubit, ∑ a2 : Qubit, star (emZ a1) * O a1 a2 * emU a2
  have hEntryZU (O : QMat) (b1 b2 : Qubit) : mgMat gA O (b1, z) (b2, u) = α O * M b1 b2 := by
    simp only [mgMat]
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hMid (a2 : Qubit) (x : Bus B) :
        (gAᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (b1, z) (a2, x) =
        (∑ a1 : Qubit, star (emZ a1) * O a1 a2) * star (pZ b1 x) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single x]
      · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [Matrix.conjTranspose_apply, hFacZ a1 x b1, star_mul', Matrix.kroneckerMap_apply,
          Matrix.one_apply_eq, mul_one]; ring
      · intro m _ hm; refine Finset.sum_eq_zero fun a1 _ => by simp [Matrix.kroneckerMap_apply, hm]
      · intro hx; exact (hx (Finset.mem_univ x)).elim
    simp_rw [hMid, hFacU]
    simp only [α, M, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => by ring
  have hα0Ne : α O₀ ≠ 0 := by
    intro h0; exact hNe (by rw [hEntryZU O₀ 0 0, h0, zero_mul])
  have hM00Ne : M 0 0 ≠ 0 := by
    intro h0; exact hNe (by rw [hEntryZU O₀ 0 0, h0, mul_zero])
  have hMEq : M = M 0 0 • pauliZ := by
    have hZ0 := hAllZ_block_eq gA hAllZ O₀ z u hzu
    ext b1 b2
    have h1 := congrFun (congrFun hZ0 b1) b2
    simp only [siteBlock, Matrix.smul_apply, smul_eq_mul, hEntryZU] at h1
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact mul_left_cancel₀ hα0Ne (by linear_combination h1)
  -- `M = c • pauliZ` implies `(Su * Sz * Su) = |c|² • Su`, so `Su ⊆ Sz`, hence `Su = Sz`!
  have hSuSubSz : Su ⊆ Sz := by
    intro x hx
    have hProd : (mediatorSupportProj Su * mediatorSupportProj Sz * mediatorSupportProj Su) x x =
        (star (M 0 0) * M 0 0) * mediatorSupportProj Su x x := by
      have hL : (mediatorSupportProj Su * mediatorSupportProj Sz * mediatorSupportProj Su) x x =
          ∑ m1 : Bus B, ∑ m2 : Bus B,
            (pU 0 x * star (pU 0 m1) + pU 1 x * star (pU 1 m1)) *
            (pZ 0 m1 * star (pZ 0 m2) + pZ 1 m1 * star (pZ 1 m2)) *
            (pU 0 m2 * star (pU 0 x) + pU 1 m2 * star (pU 1 x)) := by
        simp only [Matrix.mul_apply, Finset.sum_mul, ← hSuEq, ← hSzEq]
        rw [Finset.sum_comm]
      rw [hL, ← hSuEq x x]
      have hM00 : ∑ m : Bus B, star (pZ 0 m) * pU 0 m = M 0 0 := rfl
      have hM01 : ∑ m : Bus B, star (pZ 0 m) * pU 1 m = 0 := by
        have h1 := congrFun (congrFun hMEq 0) 1; simp [pauliZ] at h1; exact h1
      have hM10 : ∑ m : Bus B, star (pZ 1 m) * pU 0 m = 0 := by
        have h1 := congrFun (congrFun hMEq 1) 0; simp [pauliZ] at h1; exact h1
      have hM11 : ∑ m : Bus B, star (pZ 1 m) * pU 1 m = -(M 0 0) := by
        have h1 := congrFun (congrFun hMEq 1) 1; simp [pauliZ] at h1; exact h1
      have hM00s : ∑ m : Bus B, star (pU 0 m) * pZ 0 m = star (M 0 0) := by
        rw [← hM00, star_sum]; refine Finset.sum_congr rfl fun m _ => by rw [star_mul', star_star, mul_comm]
      have hM01s : ∑ m : Bus B, star (pU 1 m) * pZ 0 m = 0 := by
        have h1 := congrArg star hM01; rw [star_sum, star_zero] at h1
        rw [← h1]; refine Finset.sum_congr rfl fun m _ => by rw [star_mul', star_star, mul_comm]
      have hM10s : ∑ m : Bus B, star (pU 0 m) * pZ 1 m = 0 := by
        have h1 := congrArg star hM10; rw [star_sum, star_zero] at h1
        rw [← h1]; refine Finset.sum_congr rfl fun m _ => by rw [star_mul', star_star, mul_comm]
      have hM11s : ∑ m : Bus B, star (pU 1 m) * pZ 1 m = -(star (M 0 0)) := by
        have h1 := congrArg star hM11; rw [star_sum, star_neg] at h1
        rw [← h1]; refine Finset.sum_congr rfl fun m _ => by rw [star_mul', star_star, mul_comm]
      have hSplit :
          (∑ m1 : Bus B, ∑ m2 : Bus B,
            (pU 0 x * star (pU 0 m1) + pU 1 x * star (pU 1 m1)) *
            (pZ 0 m1 * star (pZ 0 m2) + pZ 1 m1 * star (pZ 1 m2)) *
            (pU 0 m2 * star (pU 0 x) + pU 1 m2 * star (pU 1 x))) =
          (pU 0 x * (∑ m1, star (pU 0 m1) * pZ 0 m1) + pU 1 x * (∑ m1, star (pU 1 m1) * pZ 0 m1)) *
            (star (pU 0 x) * (∑ m2, star (pZ 0 m2) * pU 0 m2) + star (pU 1 x) * (∑ m2, star (pZ 0 m2) * pU 1 m2)) +
          (pU 0 x * (∑ m1, star (pU 0 m1) * pZ 1 m1) + pU 1 x * (∑ m1, star (pU 1 m1) * pZ 1 m1)) *
            (star (pU 0 x) * (∑ m2, star (pZ 1 m2) * pU 0 m2) + star (pU 1 x) * (∑ m2, star (pZ 1 m2) * pU 1 m2)) := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m1 _ => Finset.sum_congr rfl fun m2 _ => by ring
      rw [hSplit, hM00, hM01, hM10, hM11, hM00s, hM01s, hM10s, hM11s]; ring
    have hLHS : (mediatorSupportProj Su * mediatorSupportProj Sz * mediatorSupportProj Su) x x =
        if x ∈ Sz then 1 else 0 := by
      simp [mediatorSupportProj, Matrix.diagonal_mul_diagonal, hx]
    rw [hLHS] at hProd
    have hRHS : (star (M 0 0) * M 0 0) * mediatorSupportProj Su x x = star (M 0 0) * M 0 0 := by
      simp [mediatorSupportProj, hx]
    rw [hRHS] at hProd
    by_contra hxNot
    rw [if_neg hxNot] at hProd
    exact mul_ne_zero (star_ne_zero.mpr hM00Ne) hM00Ne hProd.symm
  have hSuEqSz : Su = Sz := Finset.eq_of_subset_of_card_le hSuSubSz (by omega)
  -- `mgMat gA 1 = 1` at `(z, u)` gives `α 1 = 0`, i.e., `emZ ⊥ emU`, so `|emZ⟩⟨emZ| + |emU⟩⟨emU| = 1`!
  have hOrthZU : (∑ a : Qubit, star (emZ a) * emU a) = 0 := by
    have h1 := hEntryZU 1 0 0
    have hK1 : ((1 : QMat) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) = 1 := by
      ext ⟨a1, x1⟩ ⟨a2, x2⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases ha : a1 = a2 <;> by_cases hx : x1 = x2 <;> simp [ha, hx]
    have hMg1 : mgMat gA 1 (0, z) (0, u) = 0 := by
      rw [mgMat, hK1, Matrix.mul_one, hgAU, Matrix.one_apply,
        if_neg (by intro hEq; exact hzu (congrArg Prod.snd hEq))]
    rw [hMg1] at h1
    have hα1 : α 1 = 0 := (mul_eq_zero.mp h1.symm).resolve_right hM00Ne
    simpa only [α, Matrix.one_apply, Fin.sum_univ_two, ↓reduceIte, Fin.zero_ne_one,
      Fin.zero_ne_one.symm, mul_one, mul_zero, zero_mul, add_zero, zero_add] using hα1
  have hCompA (a1 a2 : Qubit) :
      emZ a1 * star (emZ a2) + emU a1 * star (emU a2) = if a1 = a2 then 1 else 0 := by
    let U : QMat := Matrix.of fun a b => if b = 0 then emZ a else emU a
    have hUU : Uᴴ * U = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply, Matrix.one_apply]
      rcases q_eq i with rfl | rfl <;> rcases q_eq j with rfl | rfl
      · simpa using hemZ
      · simpa using hOrthZU
      · have h1 := congrArg star hOrthZU; rw [star_sum, star_zero] at h1
        rw [← h1]; refine Finset.sum_congr rfl fun a _ => by
          simp only [↓reduceIte, Fin.zero_ne_one.symm, star_mul', star_star, mul_comm]
      · simpa using hemU
    have hUR : U * Uᴴ = 1 := mul_eq_one_comm.mp hUU
    have hE := congrFun (congrFun hUR a1) a2
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply, Fin.sum_univ_two,
      Matrix.one_apply] using hE
  -- Therefore `gA * siteSupport {z, u} * gAᴴ = siteSupport Sz`, so `mgMat gA O` commutes with `siteSupport {z, u}`!
  have hMapZU : gA * siteSupport ({z, u} : Finset (Bus B)) * gAᴴ = siteSupport Sz := by
    ext ⟨a1, x⟩ ⟨a2, y⟩
    have hLHS : (gA * siteSupport ({z, u} : Finset (Bus B)) * gAᴴ) (a1, x) (a2, y) =
        ∑ m ∈ ({z, u} : Finset (Bus B)), ∑ b : Qubit, gA (a1, x) (b, m) * star (gA (a2, y) (b, m)) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
      have hMid (b : Qubit) (m : Bus B) :
          (gA * siteSupport ({z, u} : Finset (Bus B))) (a1, x) (b, m) =
          if m ∈ ({z, u} : Finset (Bus B)) then gA (a1, x) (b, m) else 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single m]
          · simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply]
          · intro k _ hk; simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, hk]
          · intro hm; exact (hm (Finset.mem_univ m)).elim
        · intro a' _ ha'; refine Finset.sum_eq_zero fun k _ => by
            simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, ha']
        · intro hb; exact (hb (Finset.mem_univ b)).elim
      simp_rw [hMid, Matrix.conjTranspose_apply]
      have hTerm (m : Bus B) :
          (∑ b : Qubit, (if m ∈ ({z, u} : Finset (Bus B)) then gA (a1, x) (b, m) else 0) *
            star (gA (a2, y) (b, m))) =
          if m ∈ ({z, u} : Finset (Bus B)) then
            ∑ b : Qubit, gA (a1, x) (b, m) * star (gA (a2, y) (b, m))
          else 0 := by
        by_cases hm : m ∈ ({z, u} : Finset (Bus B)) <;> simp [hm]
      simp_rw [hTerm]
      rw [← Finset.sum_filter]
      have hFilt : (Finset.univ.filter fun m : Bus B => m ∈ ({z, u} : Finset (Bus B))) = {z, u} := by
        ext m; simp
      rw [hFilt]
    rw [hLHS, Finset.sum_pair hzu]
    simp only [Fin.sum_univ_two, hFacZ, hFacU, star_mul']
    have hFac : emZ a1 * pZ 0 x * (star (emZ a2) * star (pZ 0 y)) +
        emZ a1 * pZ 1 x * (star (emZ a2) * star (pZ 1 y)) +
        (emU a1 * pU 0 x * (star (emU a2) * star (pU 0 y)) +
         emU a1 * pU 1 x * (star (emU a2) * star (pU 1 y))) =
        (emZ a1 * star (emZ a2)) * (pZ 0 x * star (pZ 0 y) + pZ 1 x * star (pZ 1 y)) +
        (emU a1 * star (emU a2)) * (pU 0 x * star (pU 0 y) + pU 1 x * star (pU 1 y)) := by ring
    rw [hFac, hSzEq x y, hSuEq x y, hSuEqSz, ← add_mul, hCompA a1 a2]
    simp [siteSupport, Matrix.kroneckerMap_apply, Matrix.one_apply]
  intro O k hkz hku
  have hComm : mgMat gA O * siteSupport ({z, u} : Finset (Bus B)) =
      siteSupport ({z, u} : Finset (Bus B)) * mgMat gA O := by
    have hCommSz : (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * siteSupport Sz =
        siteSupport Sz * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by
      simp only [siteSupport, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    calc mgMat gA O * siteSupport ({z, u} : Finset (Bus B))
        = gAᴴ * ((O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (gA * siteSupport ({z, u} : Finset (Bus B)) * gAᴴ)) * gA := by
            simp only [mgMat, Matrix.mul_assoc]; rw [hgAU, Matrix.mul_one]
      _ = gAᴴ * (siteSupport Sz * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) * gA := by rw [hMapZU, hCommSz]
      _ = (gAᴴ * (gA * siteSupport ({z, u} : Finset (Bus B)) * gAᴴ)) * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gA := by
            rw [← hMapZU]; simp only [Matrix.mul_assoc]
      _ = siteSupport ({z, u} : Finset (Bus B)) * mgMat gA O := by
            rw [mgMat]
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc gAᴴ gA, hgAU, Matrix.one_mul]
  ext a b
  have hE := congrFun (congrFun hComm (a, z)) (b, k)
  have hL : (mgMat gA O * siteSupport ({z, u} : Finset (Bus B))) (a, z) (b, k) = 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun m _ => ?_
    simp only [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
      Finset.mem_insert, Finset.mem_singleton]
    by_cases hmk : m = k
    · subst hmk; simp [hkz, hku]
    · simp [hmk]
  have hR : (siteSupport ({z, u} : Finset (Bus B)) * mgMat gA O) (a, z) (b, k) = mgMat gA O (a, z) (b, k) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single z]
      · simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply]
      · intro m _ hm; simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, Ne.symm hm]
      · intro hz; exact (hz (Finset.mem_univ z)).elim
    · intro a' _ ha'; refine Finset.sum_eq_zero fun m _ => by
        simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, Ne.symm ha']
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  rw [hL, hR] at hE
  simpa [siteBlock] using hE.symm

/-- **ZERO-`ZeroOffPhase` KILL LEMMA B AT `3 ≤ h.edgeCount` (`c2_hAllZ_colMonomial_overlap_bad_false_ge3`):**
Upgrades `c2_hAllZ_colMonomial_overlap_bad_false` by replacing `hZeroAll` with `hAllZ_deg_le_one_of_ge3`
and handling BOTH `h.H y' x = 0` AND `h.H y' x ≠ 0` (via `hAllZ_psi_not_prop_adj`). -/
private lemma c2_hAllZ_colMonomial_overlap_bad_false_ge3 [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hCount3 : 3 ≤ h.edgeCount)
    (hAllZ : ∀ (g : SiteGate B) (O : QMat) (x y : Bus B),
      localLiftA g ∈ ctx.G → x ≠ y → ∃ z : ℂ, siteBlock (mgMat g O) x y = z • pauliZ)
    (W_suf : Gate (Bus B)) (hWmem : W_suf ∈ ctx.G)
    (y u_j z u : Bus B) (hzu : z ≠ u) (hyu : y ≠ u_j)
    (UA UB UA' UB' : QMat)
    (hy : ColMonomial W_suf y z UA UB) (hu_j : ColMonomial W_suf u_j u UA' UB')
    (gA₂ : SiteGate B) (hgA₂ : localLiftA gA₂ ∈ ctx.G)
    (O₀ : QMat) (hNe₂ : mgMat gA₂ O₀ (0, z) (0, u) ≠ 0)
    (gA₃ : SiteGate B) (hgA₃ : localLiftA gA₃ ∈ ctx.G)
    (w_j : Bus B) (huw : u_j ≠ w_j)
    (O₁ : QMat) (hNe₃ : mgMat gA₃ O₁ (0, u_j) (0, w_j) ≠ 0)
    (y' : Bus B) (Ay : QMat) (hAyU : Ayᴴ * Ay = 1)
    (hColA₃_y : ∀ a m b, gA₃ (a, m) (b, y) = if m = y' then Ay a b else 0) : False := by
  have hgA₃U : gA₃ᴴ * gA₃ = 1 := localLiftA_unitary_left gA₃ (ctx.hG_unit _ hgA₃).1
  have hgA₃H : localLiftA gA₃ᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ hgA₃
  have hgA₂U : gA₂ᴴ * gA₂ = 1 := localLiftA_unitary_left gA₂ (ctx.hG_unit _ hgA₂).1
  have hExX : ∃ x : Bus B, siteBlock gA₃ x u_j ≠ 0 := by
    by_contra hAll0; push_neg at hAll0
    have h1 := congrFun (congrFun hgA₃U (0, u_j)) (0, u_j)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at h1
    have h0 : ∑ a : Qubit, ∑ x : Bus B, gA₃ᴴ (0, u_j) (a, x) * gA₃ (a, x) (0, u_j) = 0 := by
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun x _ => ?_
      have hx := congrFun (congrFun (hAll0 x) a) 0
      simp only [siteBlock, Matrix.zero_apply] at hx
      rw [hx, mul_zero]
    rw [h0] at h1; simp at h1
  obtain ⟨x, hxNe⟩ := hExX
  have hxy' : x ≠ y' := by
    intro hEq; subst hEq; apply hxNe; ext a b
    have hOrth (b' : Qubit) : (gA₃ᴴ * gA₃) (b', y) (b, u_j) = 0 := by
      rw [hgA₃U, Matrix.one_apply, if_neg (by intro hE; exact hyu (congrArg Prod.snd hE))]
    have hAyM (b' : Qubit) : ∑ a' : Qubit, star (Ay a' b') * gA₃ (a', x) (b, u_j) = 0 := by
      have h1 := hOrth b'
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single x] at h1
      · simpa [Matrix.conjTranspose_apply, hColA₃_y] using h1
      · intro k _ hk; refine Finset.sum_eq_zero fun a' _ => by
          rw [Matrix.conjTranspose_apply, hColA₃_y a' k b', if_neg hk, star_zero, zero_mul]
      · intro hx; exact (hx (Finset.mem_univ x)).elim
    have hAyR : Ay * Ayᴴ = 1 := mul_eq_one_comm.mp hAyU
    have hSum : gA₃ (a, x) (b, u_j) =
        ∑ b' : Qubit, Ay a b' * (∑ a' : Qubit, star (Ay a' b') * gA₃ (a', x) (b, u_j)) := by
      calc gA₃ (a, x) (b, u_j)
          = ∑ a' : Qubit, (Ay * Ayᴴ) a a' * gA₃ (a', x) (b, u_j) := by
              rw [hAyR, Finset.sum_eq_single a]
              · simp
              · intro a' _ ha'; simp [Ne.symm ha']
              · intro ha; exact (ha (Finset.mem_univ a)).elim
        _ = _ := by
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]; ring
    simp only [siteBlock, Matrix.zero_apply]
    rw [hSum]; refine Finset.sum_eq_zero fun b' _ => by rw [hAyM b', mul_zero]
  have hUmem : localLiftA gA₂ * W_suf * localLiftA gA₃ᴴ ∈ ctx.G :=
    ctx.hG_mul _ (ctx.hG_mul _ hgA₂ _ hWmem) _ hgA₃H
  have hColA₃H_y' : ∀ a m b, gA₃ᴴ (a, m) (b, y') = if m = y then Ayᴴ a b else 0 := by
    intro a m b
    by_cases hm : m = y
    · subst hm; simp [Matrix.conjTranspose_apply, hColA₃_y b y' a]
    · rw [if_neg hm]
      have hOrth (b' : Qubit) : (gA₃ᴴ * gA₃) (b', y) (a, m) = 0 := by
        rw [hgA₃U, Matrix.one_apply, if_neg (by intro hEq; exact hm (congrArg Prod.snd hEq).symm)]
      have hAyM (b' : Qubit) : ∑ a' : Qubit, star (Ay a' b') * gA₃ (a', y') (a, m) = 0 := by
        have h1 := hOrth b'
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y'] at h1
        · simpa [Matrix.conjTranspose_apply, hColA₃_y] using h1
        · intro k _ hk; refine Finset.sum_eq_zero fun a' _ => by
            rw [Matrix.conjTranspose_apply, hColA₃_y a' k b', if_neg hk, star_zero, zero_mul]
        · intro hy'; exact (hy' (Finset.mem_univ y')).elim
      have hZero : gA₃ (b, y') (a, m) = 0 := by
        have hAyR : Ay * Ayᴴ = 1 := mul_eq_one_comm.mp hAyU
        calc gA₃ (b, y') (a, m)
            = ∑ a' : Qubit, (Ay * Ayᴴ) b a' * gA₃ (a', y') (a, m) := by
                rw [hAyR, Finset.sum_eq_single b]
                · simp
                · intro a' _ ha'; simp [Ne.symm ha']
                · intro hb; exact (hb (Finset.mem_univ b)).elim
          _ = ∑ b' : Qubit, Ay b b' * (∑ a' : Qubit, star (Ay a' b') * gA₃ (a', y') (a, m)) := by
                simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]; ring
          _ = 0 := Finset.sum_eq_zero fun b' _ => by rw [hAyM b', mul_zero]
      rw [Matrix.conjTranspose_apply, hZero, star_zero]
  have hZonly (O : QMat) (k : Bus B) (hkz : k ≠ z) (hku : k ≠ u) :
      siteBlock (mgMat gA₂ O) z k = 0 :=
    hAllZ_deg_le_one_of_ge3 ctx h hCount3 gA₂ hgA₂
      (fun O' x' y'' hxy'' => hAllZ gA₂ O' x' y'' hgA₂ hxy'') z u hzu O₀ hNe₂ O k hkz hku
  have hZonlyAdj (O : QMat) (k : Bus B) (hkz : k ≠ z) (hku : k ≠ u) :
      siteBlock (mgMat gA₂ O) k z = 0 := by
    have h0 := hZonly Oᴴ k hkz hku
    ext a b
    have hC := congrFun (congrFun (mgMat_conjTranspose_eq gA₂ Oᴴ) (a, k)) (b, z)
    simp only [Matrix.conjTranspose_apply, Matrix.conjTranspose_conjTranspose] at hC
    have h1 := congrFun (congrFun h0 b) a
    simp only [siteBlock, Matrix.zero_apply] at h1 ⊢
    rw [← hC, h1, star_zero]
  let Bx : QMat := siteBlock gA₃ x u_j
  have hColW : ColMonomial (W_suf * localLiftA gA₃ᴴ) y' z (UA * Ayᴴ) UB := by
    refine ⟨?_, hy.2.1, ?_⟩
    · calc (UA * Ayᴴ)ᴴ * (UA * Ayᴴ) = Ay * (UAᴴ * UA) * Ayᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = 1 := by rw [hy.1, Matrix.mul_one, mul_eq_one_comm.mp hAyU]
    · intro a1 b1 a2 b2 m
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y]
      · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b2]
        · simp only [hy.2.2, HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply, ↓reduceIte, hColA₃H_y']
          by_cases hm : m = z
          · subst hm; simp only [↓reduceIte, Matrix.mul_apply, Fin.sum_univ_two]; ring
          · simp [hm]
        · intro b _ hb; refine Finset.sum_eq_zero fun a _ => by simp [hb]
        · intro hb; exact (hb (Finset.mem_univ b2)).elim
      · intro k _ hk; refine Finset.sum_eq_zero fun q _ => ?_
        rcases q with ⟨a, b⟩
        rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply, hColA₃H_y' a k a2, if_neg hk]
        simp
      · intro hy0; exact (hy0 (Finset.mem_univ y)).elim
  have hRz0 (q : Path) (p1 : Path) : (W_suf * localLiftA gA₃ᴴ) (q, z) (p1, x) = 0 := by
    have hWUnit : (W_suf * localLiftA gA₃ᴴ)ᴴ * (W_suf * localLiftA gA₃ᴴ) = 1 :=
      (ctx.hG_unit _ (ctx.hG_mul _ hWmem _ hgA₃H)).1
    have hOrth (q' : Path) :
        ((W_suf * localLiftA gA₃ᴴ)ᴴ * (W_suf * localLiftA gA₃ᴴ)) (q', y') (p1, x) = 0 := by
      rw [hWUnit, Matrix.one_apply, if_neg (by intro hEq; exact hxy'.symm (congrArg Prod.snd hEq))]
    have hU4 (a' b' : Qubit) :
        ∑ a0 : Qubit, ∑ b0 : Qubit,
          star ((UA * Ayᴴ) a0 a' * UB b0 b') * (W_suf * localLiftA gA₃ᴴ) ((a0, b0), z) (p1, x) = 0 := by
      have h1 := hOrth (a', b')
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single z] at h1
      · rw [Fintype.sum_prod_type] at h1
        simpa [Matrix.conjTranspose_apply, hColW.2.2] using h1
      · intro k _ hk; refine Finset.sum_eq_zero fun r _ => ?_
        rcases r with ⟨a0, b0⟩
        rw [Matrix.conjTranspose_apply, hColW.2.2 a0 b0 a' b' k, if_neg hk, star_zero, zero_mul]
      · intro hz; exact (hz (Finset.mem_univ z)).elim
    rcases q with ⟨qa, qb⟩
    have hUAyR : (UA * Ayᴴ) * (UA * Ayᴴ)ᴴ = 1 := mul_eq_one_comm.mp hColW.1
    have hUBR : UB * UBᴴ = 1 := mul_eq_one_comm.mp hColW.2.1
    calc (W_suf * localLiftA gA₃ᴴ) ((qa, qb), z) (p1, x)
        = ∑ a0 : Qubit, ∑ b0 : Qubit,
            ((UA * Ayᴴ) * (UA * Ayᴴ)ᴴ) qa a0 * (UB * UBᴴ) qb b0 *
              (W_suf * localLiftA gA₃ᴴ) ((a0, b0), z) (p1, x) := by
            rw [hUAyR, hUBR, Finset.sum_eq_single qa]
            · rw [Finset.sum_eq_single qb]
              · simp
              · intro b0 _ hb0; simp [Ne.symm hb0]
              · intro hb; exact (hb (Finset.mem_univ qb)).elim
            · intro a0 _ ha0; refine Finset.sum_eq_zero fun b0 _ => by simp [Matrix.one_apply, Ne.symm ha0]
            · intro ha; exact (ha (Finset.mem_univ qa)).elim
      _ = ∑ a' : Qubit, ∑ b' : Qubit, (UA * Ayᴴ) qa a' * UB qb b' *
            (∑ a0 : Qubit, ∑ b0 : Qubit,
              star ((UA * Ayᴴ) a0 a' * UB b0 b') * (W_suf * localLiftA gA₃ᴴ) ((a0, b0), z) (p1, x)) := by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, star_mul']; ring
      _ = 0 := Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b' _ => by rw [hU4 a' b', mul_zero]
  have hWrow_u (a4 b4 a5 b5 : Qubit) (k : Bus B) :
      W_suf ((a4, b4), u) ((a5, b5), k) = if k = u_j then UA' a4 a5 * UB' b4 b5 else 0 := by
    by_cases hk : k = u_j
    · subst hk; rw [if_pos rfl, hu_j.2.2 a4 b4 a5 b5 u, if_pos rfl]
    · rw [if_neg hk]
      have hWUnit : W_sufᴴ * W_suf = 1 := (ctx.hG_unit _ hWmem).1
      have hOrth (a' b' : Qubit) : (W_sufᴴ * W_suf) ((a', b'), u_j) ((a5, b5), k) = 0 := by
        rw [hWUnit, Matrix.one_apply, if_neg (by intro hEq; exact hk (congrArg Prod.snd hEq).symm)]
      have hU4 (a' b' : Qubit) :
          ∑ a0 : Qubit, ∑ b0 : Qubit,
            star (UA' a0 a' * UB' b0 b') * W_suf ((a0, b0), u) ((a5, b5), k) = 0 := by
        have h1 := hOrth a' b'
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single u] at h1
        · rw [Fintype.sum_prod_type] at h1
          simpa [Matrix.conjTranspose_apply, hu_j.2.2] using h1
        · intro m _ hm; refine Finset.sum_eq_zero fun r _ => ?_
          rcases r with ⟨a0, b0⟩
          rw [Matrix.conjTranspose_apply, hu_j.2.2 a0 b0 a' b' m, if_neg hm, star_zero, zero_mul]
        · intro hu; exact (hu (Finset.mem_univ u)).elim
      have hUA'R : UA' * UA'ᴴ = 1 := mul_eq_one_comm.mp hu_j.1
      have hUB'R : UB' * UB'ᴴ = 1 := mul_eq_one_comm.mp hu_j.2.1
      calc W_suf ((a4, b4), u) ((a5, b5), k)
          = ∑ a0 : Qubit, ∑ b0 : Qubit,
              (UA' * UA'ᴴ) a4 a0 * (UB' * UB'ᴴ) b4 b0 * W_suf ((a0, b0), u) ((a5, b5), k) := by
              rw [hUA'R, hUB'R, Finset.sum_eq_single a4]
              · rw [Finset.sum_eq_single b4]
                · simp
                · intro b0 _ hb0; simp [Ne.symm hb0]
                · intro hb; exact (hb (Finset.mem_univ b4)).elim
              · intro a0 _ ha0; refine Finset.sum_eq_zero fun b0 _ => by simp [Matrix.one_apply, Ne.symm ha0]
              · intro ha; exact (ha (Finset.mem_univ a4)).elim
        _ = ∑ a' : Qubit, ∑ b' : Qubit, UA' a4 a' * UB' b4 b' *
              (∑ a0 : Qubit, ∑ b0 : Qubit,
                star (UA' a0 a' * UB' b0 b') * W_suf ((a0, b0), u) ((a5, b5), k)) := by
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, star_mul']; ring
        _ = 0 := Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b' _ => by rw [hU4 a' b', mul_zero]
  have hRu (a4 b4 : Qubit) (p1 : Path) :
      (W_suf * localLiftA gA₃ᴴ) ((a4, b4), u) (p1, x) = (UA' * Bxᴴ) a4 p1.1 * UB' b4 p1.2 := by
    rcases p1 with ⟨pa, pb⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single u_j]
    · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single pb]
      · simp only [hWrow_u _ _ _ _ u_j, ↓reduceIte, HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply,
          Matrix.mul_apply, Matrix.conjTranspose_apply, Bx, siteBlock, Fin.sum_univ_two]; ring
      · intro b5 _ hb5; refine Finset.sum_eq_zero fun a5 _ => by simp [hb5]
      · intro hb; exact (hb (Finset.mem_univ pb)).elim
    · intro k _ hk; refine Finset.sum_eq_zero fun r _ => ?_
      rcases r with ⟨a5, b5⟩; rw [hWrow_u a4 b4 a5 b5 k, if_neg hk, zero_mul]
    · intro hu; exact (hu (Finset.mem_univ u_j)).elim
  have hUentry (O OB : QMat) (p2 p1 : Path) :
      ((localLiftA gA₂ * W_suf * localLiftA gA₃ᴴ)ᴴ *
        ((O ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
        (localLiftA gA₂ * W_suf * localLiftA gA₃ᴴ)) (p2, y') (p1, x) =
      (mgMat gA₂ O (0, z) (0, u) • (Ay * UAᴴ * pauliZ * UA' * Bxᴴ)) p2.1 p1.1 *
        (UBᴴ * OB * UB') p2.2 p1.2 := by
    have hAssoc :
        (localLiftA gA₂ * W_suf * localLiftA gA₃ᴴ)ᴴ *
          ((O ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
          (localLiftA gA₂ * W_suf * localLiftA gA₃ᴴ) =
        (W_suf * localLiftA gA₃ᴴ)ᴴ *
          ((localLiftA gA₂)ᴴ * ((O ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA gA₂) *
          (W_suf * localLiftA gA₃ᴴ) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hAssoc, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single u]
    · rw [Fintype.sum_prod_type]
      have hLeft (a4 b4 : Qubit) :
          ((W_suf * localLiftA gA₃ᴴ)ᴴ *
            ((localLiftA gA₂)ᴴ * ((O ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA gA₂))
            (p2, y') ((a4, b4), u) =
          ∑ a3 : Qubit, ∑ b3 : Qubit,
            star ((UA * Ayᴴ) a3 p2.1 * UB b3 p2.2) *
              (siteBlock (mgMat gA₂ O) z u a3 a4 * OB b3 b4) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single z]
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a3 _ => Finset.sum_congr rfl fun b3 _ => ?_
          rw [Matrix.conjTranspose_apply, hColW.2.2 a3 b3 p2.1 p2.2 z, if_pos rfl, liftA_conj_tensor_entry]
        · intro k _ hk; refine Finset.sum_eq_zero fun r _ => ?_
          rcases r with ⟨a3, b3⟩
          rw [Matrix.conjTranspose_apply, hColW.2.2 a3 b3 p2.1 p2.2 k, if_neg hk, star_zero, zero_mul]
        · intro hz; exact (hz (Finset.mem_univ z)).elim
      have hSBzu := hAllZ_block_eq gA₂ (fun O' x' y'' hxy'' => hAllZ gA₂ O' x' y'' hgA₂ hxy'') O z u hzu
      have hLeft' (a4 b4 : Qubit) :
          ((W_suf * localLiftA gA₃ᴴ)ᴴ *
            ((localLiftA gA₂)ᴴ * ((O ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA gA₂))
            (p2, y') ((a4, b4), u) =
          ∑ a3 : Qubit, ∑ b3 : Qubit,
            star ((UA * Ayᴴ) a3 p2.1 * UB b3 p2.2) *
              ((mgMat gA₂ O (0, z) (0, u) * pauliZ a3 a4) * OB b3 b4) := by
        rw [hLeft a4 b4, hSBzu]; rfl
      simp_rw [hLeft', hRu]
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, star_mul', star_add, star_star]; ring
    · intro k _ hku
      by_cases hkz : k = z
      · subst hkz; refine Finset.sum_eq_zero fun r _ => by rw [hRz0 r p1, mul_zero]
      · refine Finset.sum_eq_zero fun r _ => ?_
        rcases r with ⟨a4, b4⟩
        have hLeft0 : ((W_suf * localLiftA gA₃ᴴ)ᴴ *
            ((localLiftA gA₂)ᴴ * ((O ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA gA₂))
            (p2, y') ((a4, b4), k) = 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single z]
          · rw [Fintype.sum_prod_type]
            refine Finset.sum_eq_zero fun a3 _ => Finset.sum_eq_zero fun b3 _ => ?_
            rw [Matrix.conjTranspose_apply, hColW.2.2 a3 b3 p2.1 p2.2 z, if_pos rfl,
              liftA_conj_tensor_entry, hZonly O k hkz hku]
            simp
          · intro m _ hm; refine Finset.sum_eq_zero fun s _ => ?_
            rcases s with ⟨a3, b3⟩
            rw [Matrix.conjTranspose_apply, hColW.2.2 a3 b3 p2.1 p2.2 m, if_neg hm, star_zero, zero_mul]
          · intro hz; exact (hz (Finset.mem_univ z)).elim
        rw [hLeft0, zero_mul]
    · intro hu; exact (hu (Finset.mem_univ u)).elim
  -- Rank-1 obstruction: `M := Ay * UAᴴ * pauliZ * UA' * Bxᴴ` cannot be `c • pauliZ`!
  let M : QMat := Ay * UAᴴ * pauliZ * UA' * Bxᴴ
  have hMNotZ : ∀ c : ℂ, M ≠ c • pauliZ := by
    intro c hc
    have hMNe : M ≠ 0 := by
      intro h0
      apply hxNe
      have hBxH0 : Bxᴴ = 0 := by
        calc Bxᴴ = (UA'ᴴ * pauliZ * UA * Ayᴴ) * (Ay * UAᴴ * pauliZ * UA' * Bxᴴ) := by
                have h1 : (UA'ᴴ * pauliZ * UA * Ayᴴ) * (Ay * UAᴴ * pauliZ * UA') = 1 := by
                  calc _ = UA'ᴴ * pauliZ * UA * (Ayᴴ * Ay) * UAᴴ * pauliZ * UA' := by simp only [Matrix.mul_assoc]
                    _ = UA'ᴴ * pauliZ * (UA * UAᴴ) * pauliZ * UA' := by rw [hAyU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
                    _ = UA'ᴴ * (pauliZ * pauliZ) * UA' := by rw [mul_eq_one_comm.mp hy.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
                    _ = 1 := by rw [pauliZ_sq, Matrix.mul_one, hu_j.1]
                calc Bxᴴ = 1 * Bxᴴ := (Matrix.one_mul _).symm
                  _ = _ := by rw [← h1]; simp only [Matrix.mul_assoc]
          _ = 0 := by rw [show Ay * UAᴴ * pauliZ * UA' * Bxᴴ = M from rfl, h0, Matrix.mul_zero]
      change Bx = 0
      rw [← Matrix.conjTranspose_conjTranspose Bx, hBxH0, Matrix.conjTranspose_zero]
    have hcNe : c ≠ 0 := fun h0 => hMNe (by rw [hc, h0, zero_smul])
    have hBxBxH : Bx * Bxᴴ = (c * star c) • (1 : QMat) := by
      let W0 : QMat := Ay * UAᴴ * pauliZ * UA'
      have hW0U : W0ᴴ * W0 = 1 := by
        calc W0ᴴ * W0 = UA'ᴴ * pauliZ * UA * (Ayᴴ * Ay) * UAᴴ * pauliZ * UA' := by
                simp only [W0, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                  pauliZ_conjTranspose, Matrix.mul_assoc]
          _ = UA'ᴴ * pauliZ * (UA * UAᴴ) * pauliZ * UA' := by rw [hAyU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = UA'ᴴ * (pauliZ * pauliZ) * UA' := by rw [mul_eq_one_comm.mp hy.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [pauliZ_sq, Matrix.mul_one, hu_j.1]
      calc Bx * Bxᴴ = Bx * (W0ᴴ * W0) * Bxᴴ := by rw [hW0U, Matrix.mul_one]
        _ = (W0 * Bxᴴ)ᴴ * (W0 * Bxᴴ) := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = Mᴴ * M := rfl
        _ = (c * star c) • (1 : QMat) := by
              rw [hc, Matrix.conjTranspose_smul, pauliZ_conjTranspose, Matrix.smul_mul, Matrix.mul_smul,
                smul_smul, pauliZ_sq, mul_comm]
    obtain ⟨ep, hep, hAnnEp⟩ := hAllZ_psi_rank1_pure gA₃ hgA₃U
      (fun O' x' y'' hxy'' => hAllZ gA₃ O' x' y'' hgA₃ hxy'') u_j w_j huw O₁ hNe₃
    exact rank1_ep_not_mul_adj_scalar Bx (c * star c) (mul_ne_zero hcNe (star_ne_zero.mpr hcNe))
      hBxBxH ep hep (hAnnEp x)
  have hSNe : sliceB ctx M ≠ 0 := fun h0 => (sliceB_eq_zero_iff ctx h M).mp h0 |>.elim hMNotZ
  have hExB : ∃ b1 b2 : Qubit, sliceB ctx M b1 b2 ≠ 0 := by
    by_contra hAll0; push_neg at hAll0
    exact hSNe (Matrix.ext fun b1 b2 => hAll0 b1 b2)
  obtain ⟨b1, b2, hbNe⟩ := hExB
  let OB : QMat := UB * Matrix.single b2 b1 (1 : ℂ) * UB'ᴴ
  have hOB : UBᴴ * OB * UB' = Matrix.single b2 b1 (1 : ℂ) := by
    calc UBᴴ * (UB * Matrix.single b2 b1 (1 : ℂ) * UB'ᴴ) * UB'
        = (UBᴴ * UB) * Matrix.single b2 b1 (1 : ℂ) * (UB'ᴴ * UB') := by simp only [Matrix.mul_assoc]
      _ = Matrix.single b2 b1 (1 : ℂ) := by rw [hy.2.1, hu_j.2.1, Matrix.one_mul, Matrix.mul_one]
  by_cases hHy'x : h.H y' x = 0
  · have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single x y' (1 : ℂ)) := by
      rw [h.kernel]
      refine ⟨fun k => ?_, ?_⟩
      · simp only [Matrix.single_apply]
        by_cases hk : x = k
        · subst hk; simp [hxy'.symm]
        · simp [hk]
      · simp [Matrix.trace_mul_single, hHy'x]
    have hAnn := (ctx.hAnn _ hUmem _ hKer).1
    have hTr0 : ((O₀ ⊗ₖ OB) * partialTraceRight
        ((localLiftA gA₂ * W_suf * localLiftA gA₃ᴴ) *
          (ctx.ω.matrix ⊗ₖ Matrix.single x y' (1 : ℂ)) *
          (localLiftA gA₂ * W_suf * localLiftA gA₃ᴴ)ᴴ)).trace = 0 := by
      rw [hAnn, Matrix.mul_zero, Matrix.trace_zero]
    rw [trace_partialTraceRight_single] at hTr0
    simp_rw [hUentry O₀ OB, hOB] at hTr0
    rw [sum_omega_tensor_eq_trace_sliceB, sliceB_smul, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, Matrix.trace_mul_comm (Matrix.single b2 b1 (1 : ℂ)), Matrix.trace_mul_single,
      MulOpposite.op_one, one_smul] at hTr0
    exact (mul_ne_zero hNe₂ hbNe) hTr0
  · -- Edge case `h.H y' x ≠ 0`: use `X := h.H x y' • single x y' 1 - h.H y' x • single y' x 1 ∈ ker`
    -- + `hAllZ_psi_not_prop_adj` (exact analog of Kill Lemma A)!
    have hHxy' : h.H x y' ≠ 0 := by
      have hEq := congrFun (congrFun h.hermitian.eq x) y'
      simp only [Matrix.conjTranspose_apply] at hEq
      rw [← hEq]; exact star_ne_zero.mpr hHy'x
    have hUentryRev (O : QMat) (p2 p1 : Path) :
        ((localLiftA gA₂ * W_suf * localLiftA gA₃ᴴ)ᴴ *
          ((O ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
          (localLiftA gA₂ * W_suf * localLiftA gA₃ᴴ)) (p2, x) (p1, y') =
        (mgMat gA₂ O (0, u) (0, z) • (Bx * UA'ᴴ * pauliZ * UA * Ayᴴ)) p2.1 p1.1 *
          (UB'ᴴ * OB * UB) p2.2 p1.2 := by
      have hAssoc :
          (localLiftA gA₂ * W_suf * localLiftA gA₃ᴴ)ᴴ *
            ((O ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
            (localLiftA gA₂ * W_suf * localLiftA gA₃ᴴ) =
          (W_suf * localLiftA gA₃ᴴ)ᴴ *
            ((localLiftA gA₂)ᴴ * ((O ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA gA₂) *
            (W_suf * localLiftA gA₃ᴴ) := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hAssoc, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single z]
      · rw [Fintype.sum_prod_type]
        have hLeft (a4 b4 : Qubit) :
            ((W_suf * localLiftA gA₃ᴴ)ᴴ *
              ((localLiftA gA₂)ᴴ * ((O ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA gA₂))
              (p2, x) ((a4, b4), z) =
            ∑ a3 : Qubit, ∑ b3 : Qubit,
              star ((UA' * Bxᴴ) a3 p2.1 * UB' b3 p2.2) *
                (siteBlock (mgMat gA₂ O) u z a3 a4 * OB b3 b4) := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single u]
          · rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a3 _ => Finset.sum_congr rfl fun b3 _ => ?_
            rw [Matrix.conjTranspose_apply, hRu a3 b3 p2, liftA_conj_tensor_entry]
          · intro k _ hku
            by_cases hkz : k = z
            · subst hkz; refine Finset.sum_eq_zero fun r _ => by
                rw [Matrix.conjTranspose_apply, hRz0 r p2, star_zero, zero_mul]
            · refine Finset.sum_eq_zero fun r _ => ?_
              rcases r with ⟨a3, b3⟩
              rw [liftA_conj_tensor_entry, hZonlyAdj O k hkz hku]; simp
          · intro hu; exact (hu (Finset.mem_univ u)).elim
        have hSBuz := hAllZ_block_eq gA₂ (fun O' x' y'' hxy'' => hAllZ gA₂ O' x' y'' hgA₂ hxy'') O u z hzu.symm
        have hLeft' (a4 b4 : Qubit) :
            ((W_suf * localLiftA gA₃ᴴ)ᴴ *
              ((localLiftA gA₂)ᴴ * ((O ⊗ₖ OB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA gA₂))
              (p2, x) ((a4, b4), z) =
            ∑ a3 : Qubit, ∑ b3 : Qubit,
              star ((UA' * Bxᴴ) a3 p2.1 * UB' b3 p2.2) *
                ((mgMat gA₂ O (0, u) (0, z) * pauliZ a3 a4) * OB b3 b4) := by
          rw [hLeft a4 b4, hSBuz]; rfl
        simp_rw [hLeft']
        simp only [hColW.2.2, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Fin.sum_univ_two, star_mul', star_add, star_star]; ring
      · intro k _ hkz; refine Finset.sum_eq_zero fun r _ => ?_
        rcases r with ⟨a4, b4⟩
        rw [hColW.2.2 a4 b4 p1.1 p1.2 k, if_neg hkz, mul_zero]
      · intro hz; exact (hz (Finset.mem_univ z)).elim
    let X : CMatrix (Bus B) (Bus B) :=
      h.H x y' • Matrix.single x y' (1 : ℂ) - h.H y' x • Matrix.single y' x (1 : ℂ)
    have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
      rw [h.kernel]
      refine ⟨fun k => ?_, ?_⟩
      · simp only [X, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
        by_cases h1 : x = k
        · subst h1; simp [hxy'.symm]
        · by_cases h2 : y' = k
          · subst h2; simp [hxy']
          · simp [h1, h2]
      · simp only [X, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
          smul_eq_mul, Matrix.trace_mul_single, MulOpposite.op_one, one_smul]
        ring
    let K2 : ℂ := ((UB'ᴴ * OB * UB) * sliceB ctx (Bx * UA'ᴴ * pauliZ * UA * Ayᴴ)).trace
    have hProp (O : QMat) :
        h.H x y' * mgMat gA₂ O (0, z) (0, u) * sliceB ctx M b1 b2 =
        h.H y' x * mgMat gA₂ O (0, u) (0, z) * K2 := by
      have hAnn := (ctx.hAnn _ hUmem _ hKer).1
      have hTr0 : ((O ⊗ₖ OB) * partialTraceRight
          ((localLiftA gA₂ * W_suf * localLiftA gA₃ᴴ) * (ctx.ω.matrix ⊗ₖ X) *
            (localLiftA gA₂ * W_suf * localLiftA gA₃ᴴ)ᴴ)).trace = 0 := by
        rw [hAnn, Matrix.mul_zero, Matrix.trace_zero]
      have hPT : partialTraceRight ((localLiftA gA₂ * W_suf * localLiftA gA₃ᴴ) * (ctx.ω.matrix ⊗ₖ X) *
            (localLiftA gA₂ * W_suf * localLiftA gA₃ᴴ)ᴴ) =
          h.H x y' • partialTraceRight ((localLiftA gA₂ * W_suf * localLiftA gA₃ᴴ) *
            (ctx.ω.matrix ⊗ₖ Matrix.single x y' (1 : ℂ)) * (localLiftA gA₂ * W_suf * localLiftA gA₃ᴴ)ᴴ) -
          h.H y' x • partialTraceRight ((localLiftA gA₂ * W_suf * localLiftA gA₃ᴴ) *
            (ctx.ω.matrix ⊗ₖ Matrix.single y' x (1 : ℂ)) * (localLiftA gA₂ * W_suf * localLiftA gA₃ᴴ)ᴴ) := by
        ext p1 p2
        simp only [X, kronecker_sub, Matrix.kronecker_smul, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_smul, Matrix.smul_mul, partialTraceRight, Matrix.sub_apply,
          Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hPT, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
        trace_partialTraceRight_single, trace_partialTraceRight_single] at hTr0
      simp_rw [hUentry O OB, hUentryRev O, hOB] at hTr0
      rw [sum_omega_tensor_eq_trace_sliceB, sum_omega_tensor_eq_trace_sliceB,
        sliceB_smul, sliceB_smul, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
        Matrix.trace_mul_comm (Matrix.single b2 b1 (1 : ℂ)), Matrix.trace_mul_single,
        MulOpposite.op_one, one_smul] at hTr0
      linear_combination hTr0
    have hK2Ne : K2 ≠ 0 := by
      intro h0
      have h1 := hProp O₀
      rw [h0, mul_zero] at h1
      exact hbNe ((mul_eq_zero.mp h1).resolve_left (mul_ne_zero hHxy' hNe₂))
    have hDenNe : h.H y' x * K2 ≠ 0 := mul_ne_zero hHy'x hK2Ne
    obtain ⟨O, hO⟩ := hAllZ_psi_not_prop_adj gA₂ hgA₂U
      (fun O' x' y'' hxy'' => hAllZ gA₂ O' x' y'' hgA₂ hxy'') z u hzu O₀ hNe₂
      ((h.H y' x * K2)⁻¹ * (h.H x y' * sliceB ctx M b1 b2))
    apply hO
    have h1 := hProp O
    have hEq : (h.H y' x * K2) * mgMat gA₂ O (0, u) (0, z) =
        (h.H x y' * sliceB ctx M b1 b2) * mgMat gA₂ O (0, z) (0, u) := by
      linear_combination -h1
    calc mgMat gA₂ O (0, u) (0, z)
        = (h.H y' x * K2)⁻¹ * ((h.H y' x * K2) * mgMat gA₂ O (0, u) (0, z)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hDenNe, one_mul]
      _ = (h.H y' x * K2)⁻¹ * ((h.H x y' * sliceB ctx M b1 b2) * mgMat gA₂ O (0, z) (0, u)) := by rw [hEq]
      _ = ((h.H y' x * K2)⁻¹ * (h.H x y' * sliceB ctx M b1 b2)) * mgMat gA₂ O (0, z) (0, u) := by ring

/-- **ZERO-`ZeroOffPhaseOnOrder c0` CLOSURE OF `(3 ≤ h.edgeCount ∧ Inactive Bob ∧ hAllZ)` (`c2_ge3_inactB_hAllZ_false`):**
Closes 100% of `(3 ≤ h.edgeCount ∧ Inactive Bob ∧ hAllZ)` in `C2_REGIME2_V2` uniformly across
arbitrary-depth words with ZERO `ZeroOffPhaseOnOrder c0` hypothesis! -/
theorem c2_ge3_inactB_hAllZ_false [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (wordLetters : List (LocalLetter B))
    (hWordMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hWordT : localCircuit wordLetters = ctx.T)
    (hCount3 : 3 ≤ h.edgeCount)
    (c0 c1 : Qubit) (hc01 : c0 ≠ c1)
    (hPc0 : ∃ w : ℂ, (ctx.LA c0)ᴴ * pauliZ * ctx.LA c0 = w • pauliZ)
    (hNotPc1 : ∀ w : ℂ, (ctx.LA c1)ᴴ * pauliZ * ctx.LA c1 ≠ w • pauliZ)
    (hInactB : ∀ gB : SiteGate B, localLiftB gB ∈ ctx.G → HasDiagonalMediatorOrbit gB)
    (hAllZ : ∀ (gA : SiteGate B) (O : QMat) (u v : Bus B),
      localLiftA gA ∈ ctx.G → u ≠ v → ∃ z : ℂ, siteBlock (mgMat gA O) u v = z • pauliZ) :
    False := by
  have hCount2 : 2 ≤ h.edgeCount := by omega
  have hCount2' : 2 ≤ ((Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
      (fun c => (compSet h.H h.hermitian c).card = 2)).card := by
    simpa only [EquatorialTiltedMatchingContext.edgeCount] using hCount2
  obtain ⟨i1, j1, i2, j2, he1, he2, hDiff⟩ := three_edges_have_two h.H h.hermitian hCount2'
  have hKswap : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ k, X k k = 0) ∧ (h.H * X).trace = 0 :=
    fun X => (swap_kernel ctx X).trans (h.kernel X)
  have hMonB (gB : SiteGate B) (hgB : localLiftB gB ∈ ctx.G) :
      ∃ (π : Bus B ≃ Bus B) (V : Bus B → QMat),
        (∀ i : Bus B, (V i)ᴴ * V i = 1) ∧
        ∀ b' j b i, gB (b', j) (b, i) = if j = π i then V i b' b else 0 := by
    have hgB_swap : localLiftA gB ∈ ctx.swap.G := (liftA_mem_swap_iff ctx gB).mpr hgB
    exact monomial_columns_of_empty_split gB
      (localLiftA_unitary_left gB (ctx.swap.hG_unit _ hgB_swap).1)
      (siteA_monomial_of_two_edges ctx.swap h.H h.hermitian h.diagonal_zero h.nonzero hKswap
        i1 j1 i2 j2 he1 he2 hDiff gB hgB_swap (hInactB gB hgB))
  let IsGood : Bus B → Prop := fun v =>
    ∀ (gA : SiteGate B) (O : QMat) (w : Bus B), localLiftA gA ∈ ctx.G → w ≠ v →
      siteBlock (mgMat gA O) v w = 0
  have hGoodAlice (gA : SiteGate B) (hgA : localLiftA gA ∈ ctx.G) (v : Bus B) (hv : IsGood v) :
      ∃ (y : Bus B) (Ay : QMat), IsGood y ∧ Ayᴴ * Ay = 1 ∧
        ∀ a m b, gA (a, m) (b, v) = if m = y then Ay a b else 0 := by
    have hgAU : gAᴴ * gA = 1 := localLiftA_unitary_left gA (ctx.hG_unit _ hgA).1
    have hgAR : gA * gAᴴ = 1 := mul_eq_one_comm.mp hgAU
    have hCut : ∀ (O : QMat) (m1 m2 : Bus B),
        ((m1 ∈ ({v} : Finset (Bus B)) ∧ m2 ∉ ({v} : Finset (Bus B))) ∨
         (m1 ∉ ({v} : Finset (Bus B)) ∧ m2 ∈ ({v} : Finset (Bus B)))) →
        siteBlock (mgMat gA O) m1 m2 = 0 := by
      intro O m1 m2 hCut
      rcases hCut with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Finset.mem_singleton] at h1 h2; rw [h1]; exact hv gA O m2 hgA h2
      · rw [Finset.mem_singleton] at h1 h2; rw [h2]
        have hAdj := hv gA Oᴴ m1 hgA h1
        ext a b
        have hC := congrFun (congrFun (mgMat_conjTranspose_eq gA Oᴴ) (a, m1)) (b, v)
        simp only [Matrix.conjTranspose_apply, Matrix.conjTranspose_conjTranspose] at hC
        have hEntry := congrFun (congrFun hAdj b) a
        simp only [siteBlock, Matrix.zero_apply] at hEntry ⊢
        rw [← hC, hEntry, star_zero]
    obtain ⟨Q, dQ, tQ, hQH, hQI, hQtr, hQmap, hQform⟩ :=
      eq_tilted_subset_comm_gives_strictB2L_proj ctx h gA hgA ({v} : Finset (Bus B)) hCut
    have ht0 : tQ = 0 :=
      strictB2L_proj_t_zero_of_trace_lt_edgeCount ctx h Q dQ tQ hQH hQI hQform
        1 (by simpa using hQtr) (by omega)
    obtain ⟨S, hSc, hSeq⟩ := diag_proj_eq_mediatorSupportProj Q dQ hQI
      (by simpa [ht0] using hQform) 1 (by simpa using hQtr)
    obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hSc
    have hMap : gA * siteSupport ({v} : Finset (Bus B)) * gAᴴ = siteSupport ({y} : Finset (Bus B)) := by
      simpa only [hSeq] using hQmap
    obtain ⟨hCol, hAyU⟩ := siteSupport_singleton_eq_implies_monomial_column gA hgAU v y hMap
    have hyGood : IsGood y := by
      intro gA₂ O w hgA₂ hwy
      have hProdMem : localLiftA (gA₂ * gA) ∈ ctx.G := by
        rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]; exact ctx.hG_mul _ hgA₂ _ hgA
      have hCommV : mgMat (gA₂ * gA) O * siteSupport ({v} : Finset (Bus B)) =
          siteSupport ({v} : Finset (Bus B)) * mgMat (gA₂ * gA) O := by
        ext ⟨a1, m1⟩ ⟨a2, m2⟩
        have hSup (p q : Qubit × Bus B) :
            siteSupport ({v} : Finset (Bus B)) p q = if p.1 = q.1 ∧ p.2 = q.2 ∧ p.2 = v then 1 else 0 := by
          simp only [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.one_apply,
            Matrix.diagonal_apply, Finset.mem_singleton]
          by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> by_cases h3 : p.2 = v <;>
            simp [h1, h2, h3]
        have hL : (mgMat (gA₂ * gA) O * siteSupport ({v} : Finset (Bus B))) (a1, m1) (a2, m2) =
            if m2 = v then mgMat (gA₂ * gA) O (a1, m1) (a2, m2) else 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a2]
          · rw [Finset.sum_eq_single m2]
            · rw [hSup]; simp
            · intro k _ hk; rw [hSup]; simp [hk]
            · intro hm; exact (hm (Finset.mem_univ m2)).elim
          · intro a _ ha; refine Finset.sum_eq_zero fun k _ => by rw [hSup]; simp [ha]
          · intro ha; exact (ha (Finset.mem_univ a2)).elim
        have hR : (siteSupport ({v} : Finset (Bus B)) * mgMat (gA₂ * gA) O) (a1, m1) (a2, m2) =
            if m1 = v then mgMat (gA₂ * gA) O (a1, m1) (a2, m2) else 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a1]
          · rw [Finset.sum_eq_single m1]
            · rw [hSup]; simp
            · intro k _ hk; rw [hSup]; simp [Ne.symm hk]
            · intro hm; exact (hm (Finset.mem_univ m1)).elim
          · intro a _ ha; refine Finset.sum_eq_zero fun k _ => by rw [hSup]; simp [Ne.symm ha]
          · intro ha; exact (ha (Finset.mem_univ a1)).elim
        rw [hL, hR]
        by_cases hm1 : m1 = v <;> by_cases hm2 : m2 = v
        · simp [hm1, hm2]
        · subst hm1; simp only [↓reduceIte, hm2]
          have h0 := congrFun (congrFun (hv (gA₂ * gA) O m2 hProdMem hm2) a1) a2
          simpa [siteBlock] using h0.symm
        · subst hm2; simp only [hm1, ↓reduceIte]
          have hAdj := congrFun (congrFun (hv (gA₂ * gA) Oᴴ m1 hProdMem hm1) a2) a1
          have hC := congrFun (congrFun (mgMat_conjTranspose_eq (gA₂ * gA) Oᴴ) (a1, m1)) (a2, m2)
          simp only [siteBlock, Matrix.zero_apply] at hAdj
          simp only [Matrix.conjTranspose_apply, Matrix.conjTranspose_conjTranspose] at hC
          rw [← hC, hAdj, star_zero]
        · simp [hm1, hm2]
      have hMgProd : mgMat (gA₂ * gA) O = gAᴴ * mgMat gA₂ O * gA := by
        simp only [mgMat, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hMgProd] at hCommV
      have hCommY : mgMat gA₂ O * siteSupport ({y} : Finset (Bus B)) =
          siteSupport ({y} : Finset (Bus B)) * mgMat gA₂ O := by
        calc mgMat gA₂ O * siteSupport ({y} : Finset (Bus B))
            = (gA * gAᴴ) * mgMat gA₂ O * (gA * siteSupport ({v} : Finset (Bus B)) * gAᴴ) := by
                rw [hgAR, Matrix.one_mul, hMap]
          _ = gA * ((gAᴴ * mgMat gA₂ O * gA) * siteSupport ({v} : Finset (Bus B))) * gAᴴ := by
                simp only [Matrix.mul_assoc]
          _ = gA * (siteSupport ({v} : Finset (Bus B)) * (gAᴴ * mgMat gA₂ O * gA)) * gAᴴ := by rw [hCommV]
          _ = (gA * siteSupport ({v} : Finset (Bus B)) * gAᴴ) * mgMat gA₂ O * (gA * gAᴴ) := by
                simp only [Matrix.mul_assoc]
          _ = siteSupport ({y} : Finset (Bus B)) * mgMat gA₂ O := by rw [hMap, hgAR, Matrix.mul_one]
      ext a b
      have hEntry := congrFun (congrFun hCommY (a, y)) (b, w)
      have hL : (mgMat gA₂ O * siteSupport ({y} : Finset (Bus B))) (a, y) (b, w) = 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun k _ => by
          simp only [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
            Finset.mem_singleton]
          by_cases hkw : k = w
          · subst hkw; simp [hwy]
          · simp [hkw]
      have hR : (siteSupport ({y} : Finset (Bus B)) * mgMat gA₂ O) (a, y) (b, w) = mgMat gA₂ O (a, y) (b, w) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single y]
          · simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply]
          · intro k _ hk; simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, Ne.symm hk]
          · intro hy0; exact (hy0 (Finset.mem_univ y)).elim
        · intro a' _ ha'; refine Finset.sum_eq_zero fun k _ => by
            simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, Ne.symm ha']
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      rw [hL, hR] at hEntry
      simpa [siteBlock] using hEntry.symm
    exact ⟨y, fun a b => gA (a, y) (b, v), hyGood, hAyU, hCol⟩
  have hBwdGood (l : LocalLetter B) (hl : l.toMatrix ∈ ctx.G) (t : Bus B) (ht : IsGood t) :
      ∃ (s : Bus B) (UA UB : QMat), ColMonomial l.toMatrix s t UA UB := by
    cases l with
    | siteA gA =>
      have hgAH : localLiftA gAᴴ ∈ ctx.G := by
        rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ hl
      obtain ⟨s, As, _, hAsU, hColH⟩ := hGoodAlice gAᴴ hgAH t ht
      have hgAU : gAᴴ * gA = 1 := localLiftA_unitary_left gA (ctx.hG_unit _ hl).1
      have hCol : ∀ a m b, gA (a, m) (b, s) = if m = t then Asᴴ a b else 0 := by
        intro a m b
        by_cases hm : m = t
        · subst hm; simp only [↓reduceIte, Matrix.conjTranspose_apply]
          have h1 := hColH b s a
          rw [if_pos rfl, Matrix.conjTranspose_apply] at h1
          have h2 := congrArg star h1; simpa using h2
        · rw [if_neg hm]
          have hOrth (b' : Qubit) : (gA * gAᴴ) (a, m) (b', t) = 0 := by
            rw [mul_eq_one_comm.mp hgAU, Matrix.one_apply,
              if_neg (by intro hEq; exact hm (congrArg Prod.snd hEq))]
          have hM (b' : Qubit) : ∑ a' : Qubit, gA (a, m) (a', s) * As a' b' = 0 := by
            have h1 := hOrth b'
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single s] at h1
            · rw [Finset.sum_congr rfl fun a' _ => by rw [hColH a' s b', if_pos rfl]] at h1
              exact h1
            · intro k _ hk; refine Finset.sum_eq_zero fun a' _ => by rw [hColH a' k b', if_neg hk, mul_zero]
            · intro hs; exact (hs (Finset.mem_univ s)).elim
          calc gA (a, m) (b, s)
              = ∑ a' : Qubit, gA (a, m) (a', s) * (As * Asᴴ) a' b := by
                  rw [mul_eq_one_comm.mp hAsU, Finset.sum_eq_single b]
                  · simp
                  · intro a' _ ha'; simp [ha']
                  · intro hb; exact (hb (Finset.mem_univ b)).elim
            _ = ∑ b' : Qubit, (∑ a' : Qubit, gA (a, m) (a', s) * As a' b') * star (As b b') := by
                  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]; ring
            _ = 0 := Finset.sum_eq_zero fun b' _ => by rw [hM b', zero_mul]
      refine ⟨s, Asᴴ, 1, ?_⟩
      simpa only [Matrix.mul_one] using colMonomial_mul_liftA 1 gA s s t 1 1 Asᴴ (colMonomial_one s)
        (by simpa only [Matrix.conjTranspose_conjTranspose] using mul_eq_one_comm.mp hAsU) hCol
    | siteB gB =>
      obtain ⟨π, V, hV, hForm⟩ := hMonB gB hl
      refine ⟨π.symm t, 1, V (π.symm t), ?_⟩
      simpa only [Equiv.apply_symm_apply, Matrix.mul_one] using
        colMonomial_mul_liftB 1 gB (π.symm t) (π.symm t) 1 1 (colMonomial_one (π.symm t)) π V hV hForm
  have hColComp : ∀ (W₁ W₂ : Gate (Bus B)) (a b c : Bus B) (UA₁ UB₁ UA₂ UB₂ : QMat),
      ColMonomial W₁ b c UA₁ UB₁ → ColMonomial W₂ a b UA₂ UB₂ →
      ColMonomial (W₁ * W₂) a c (UA₁ * UA₂) (UB₁ * UB₂) := by
    intro W₁ W₂ a b c UA₁ UB₁ UA₂ UB₂ h1 h2
    refine ⟨?_, ?_, ?_⟩
    · calc (UA₁ * UA₂)ᴴ * (UA₁ * UA₂) = UA₂ᴴ * (UA₁ᴴ * UA₁) * UA₂ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [h1.1, Matrix.mul_one, h2.1]
    · calc (UB₁ * UB₂)ᴴ * (UB₁ * UB₂) = UB₂ᴴ * (UB₁ᴴ * UB₁) * UB₂ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [h1.2.1, Matrix.mul_one, h2.2.1]
    · intro a1 b1 a2 b2 m
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b]
      · rw [Fintype.sum_prod_type]
        simp_rw [h1.2.2 _ _ _ _ m, h2.2.2 _ _ _ _ b]
        by_cases hm : m = c
        · subst hm; simp only [↓reduceIte, Matrix.mul_apply, Fin.sum_univ_two]; ring
        · simp [hm]
      · intro k _ hk; refine Finset.sum_eq_zero fun q _ => ?_
        rcases q with ⟨x, y⟩; rw [h2.2.2 x y a2 b2 k, if_neg hk, mul_zero]
      · intro hb; exact (hb (Finset.mem_univ b)).elim
  have hBwdSplit : ∀ (L : List (LocalLetter B)), (∀ l ∈ L, l.toMatrix ∈ ctx.G) →
      ∀ (t : Bus B), IsGood t →
        (∃ (w : Bus B) (UA UB : QMat), ColMonomial (localCircuit L) w t UA UB) ∨
        (∃ (L₁ L₂ : List (LocalLetter B)) (u_j : Bus B) (UA UB : QMat),
          L = L₁ ++ L₂ ∧ ¬ IsGood u_j ∧ ColMonomial (localCircuit L₂) u_j t UA UB) := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
      intro _ t _
      exact Or.inl ⟨t, 1, 1, by simpa [localCircuit] using colMonomial_one t⟩
    | append_singleton pref l ih =>
      intro hL t ht
      have hPrefMem : ∀ x ∈ pref, x.toMatrix ∈ ctx.G :=
        fun x hx => hL x (List.mem_append_left _ hx)
      have hlMem : l.toMatrix ∈ ctx.G := hL l (List.mem_append_right _ (List.mem_singleton_self l))
      obtain ⟨s, UAl, UBl, hCol_l⟩ := hBwdGood l hlMem t ht
      by_cases hsGood : IsGood s
      · rcases ih hPrefMem s hsGood with ⟨w, UAp, UBp, hCol_p⟩ | ⟨L₁, L₂, u_j, UAp, UBp, hEq, hBad, hCol_2⟩
        · left
          refine ⟨w, UAl * UAp, UBl * UBp, ?_⟩
          rw [localCircuit_append_singleton]
          exact hColComp l.toMatrix (localCircuit pref) w s t UAl UBl UAp UBp hCol_l hCol_p
        · right
          refine ⟨L₁, L₂ ++ [l], u_j, UAl * UAp, UBl * UBp, ?_, hBad, ?_⟩
          · rw [hEq, List.append_assoc]
          · rw [localCircuit_append_singleton]
            exact hColComp l.toMatrix (localCircuit L₂) u_j s t UAl UBl UAp UBp hCol_l hCol_2
      · right
        refine ⟨pref, [l], s, UAl, UBl, rfl, hsGood, ?_⟩
        simpa [localCircuit] using hCol_l
  have hOrdC1Good (v : Bus B) (hv1 : v.1 = c1) : IsGood v := fun gA O w hgA hwv =>
    (c2_hAllZ_ord_notP_zero ctx h c0 c1 hc01 hPc0 hNotPc1
      (fun g O' x y hg hxy => hAllZ g O' x y hg hxy) gA hgA O v w hv1 hwv.symm).1
  have hMain : ∀ (L : List (LocalLetter B)), (∀ l ∈ L, l.toMatrix ∈ ctx.G) →
      ∀ (v : Bus B), v.1 = c1 →
        ∃ (y : Bus B) (UA UB : QMat), IsGood y ∧ ColMonomial (localCircuit L) v y UA UB ∧
          ∀ (L₁ L₂ : List (LocalLetter B)), L = L₁ ++ L₂ →
            ∃ (y₁ : Bus B) (UA₁ UB₁ UA₂ UB₂ : QMat),
              IsGood y₁ ∧ ColMonomial (localCircuit L₁) v y₁ UA₁ UB₁ ∧
              ColMonomial (localCircuit L₂) y₁ y UA₂ UB₂ := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
      intro _ v hv1
      refine ⟨v, 1, 1, hOrdC1Good v hv1, by simpa [localCircuit] using colMonomial_one v, ?_⟩
      intro L₁ L₂ hEq
      have h12 : L₁ = [] ∧ L₂ = [] := List.append_eq_nil_iff.mp hEq.symm
      rcases h12 with ⟨rfl, rfl⟩
      exact ⟨v, 1, 1, 1, 1, hOrdC1Good v hv1, by simpa [localCircuit] using colMonomial_one v,
        by simpa [localCircuit] using colMonomial_one v⟩
    | append_singleton pref l ih =>
      intro hL v hv1
      have hPrefMem : ∀ x ∈ pref, x.toMatrix ∈ ctx.G :=
        fun x hx => hL x (List.mem_append_left _ hx)
      have hlMem : l.toMatrix ∈ ctx.G := hL l (List.mem_append_right _ (List.mem_singleton_self l))
      obtain ⟨y, UAp, UBp, hyGood, hCol_p, hSplits_p⟩ := ih hPrefMem v hv1
      have hLiftSplits : ∀ (y_new : Bus B) (UAl UBl : QMat),
          IsGood y_new → ColMonomial l.toMatrix y y_new UAl UBl →
          ∀ (L₁ L₂ : List (LocalLetter B)), pref ++ [l] = L₁ ++ L₂ →
            ∃ (y₁ : Bus B) (UA₁ UB₁ UA₂ UB₂ : QMat),
              IsGood y₁ ∧ ColMonomial (localCircuit L₁) v y₁ UA₁ UB₁ ∧
              ColMonomial (localCircuit L₂) y₁ y_new UA₂ UB₂ := by
        intro y_new UAl UBl hyNewGood hCol_l L₁ L₂ hEq
        rcases List.eq_nil_or_concat L₂ with rfl | ⟨L₂', l', rfl⟩
        · rw [List.append_nil] at hEq; subst hEq
          refine ⟨y_new, UAl * UAp, UBl * UBp, 1, 1, hyNewGood, ?_, by simpa [localCircuit] using colMonomial_one y_new⟩
          rw [localCircuit_append_singleton]
          exact hColComp l.toMatrix (localCircuit pref) v y y_new UAl UBl UAp UBp hCol_l hCol_p
        · rw [List.concat_eq_append, ← List.append_assoc] at hEq
          obtain ⟨hPrefEq, hlEq⟩ := List.append_inj' hEq rfl
          have hlEq' : l = l' := List.singleton_inj.mp hlEq
          subst hlEq'
          obtain ⟨y₁, UA₁, UB₁, UA₂, UB₂, hy₁Good, hC1, hC2⟩ := hSplits_p L₁ L₂' hPrefEq
          refine ⟨y₁, UA₁, UB₁, UAl * UA₂, UBl * UB₂, hy₁Good, hC1, ?_⟩
          rw [List.concat_eq_append, localCircuit_append_singleton]
          exact hColComp l.toMatrix (localCircuit L₂') y₁ y y_new UAl UBl UA₂ UB₂ hCol_l hC2
      cases l with
      | siteA gA =>
        obtain ⟨y', Ay, hy'Good, hAyU, hColA⟩ := hGoodAlice gA hlMem y hyGood
        have hCol_l : ColMonomial (LocalLetter.siteA gA).toMatrix y y' Ay 1 := by
          simpa only [Matrix.mul_one] using
            colMonomial_mul_liftA 1 gA y y y' 1 1 Ay (colMonomial_one y) hAyU hColA
        refine ⟨y', Ay * UAp, UBp, hy'Good, ?_, hLiftSplits y' Ay 1 hy'Good hCol_l⟩
        rw [localCircuit_append_singleton]
        exact colMonomial_mul_liftA (localCircuit pref) gA v y y' UAp UBp Ay hCol_p hAyU hColA
      | siteB gB =>
        obtain ⟨π, V, hV, hForm⟩ := hMonB gB hlMem
        have hCol_b_y : ColMonomial (LocalLetter.siteB gB).toMatrix y (π y) 1 (V y) := by
          simpa only [Matrix.mul_one] using
            colMonomial_mul_liftB 1 gB y y 1 1 (colMonomial_one y) π V hV hForm
        have hCol_all : ColMonomial (localCircuit (pref ++ [LocalLetter.siteB gB])) v (π y) UAp (V y * UBp) := by
          rw [localCircuit_append_singleton]
          exact colMonomial_mul_liftB (localCircuit pref) gB v y UAp UBp hCol_p π V hV hForm
        by_cases hzGood : IsGood (π y)
        · exact ⟨π y, UAp, V y * UBp, hzGood, hCol_all, hLiftSplits (π y) 1 (V y) hzGood hCol_b_y⟩
        · exfalso
          have hzBad : ∃ (gA₂ : SiteGate B) (O₀ : QMat) (u : Bus B),
              localLiftA gA₂ ∈ ctx.G ∧ u ≠ π y ∧ siteBlock (mgMat gA₂ O₀) (π y) u ≠ 0 := by
            by_contra hNo; push_neg at hNo; exact hzGood hNo
          obtain ⟨gA₂, O₀, u, hgA₂, huz, hSBne⟩ := hzBad
          have hNe₂ : mgMat gA₂ O₀ (0, π y) (0, u) ≠ 0 := by
            intro h0
            have hEq := hAllZ_block_eq gA₂ (fun O' x' y' hxy' => hAllZ gA₂ O' x' y' hgA₂ hxy') O₀ (π y) u huz.symm
            rw [h0, zero_smul] at hEq; exact hSBne hEq
          let u' := π.symm u
          have hu'y : u' ≠ y := fun eq => huz (by rw [← eq, Equiv.apply_symm_apply])
          have hCol_b_u : ColMonomial (LocalLetter.siteB gB).toMatrix u' u 1 (V u') := by
            simpa only [u', Equiv.apply_symm_apply, Matrix.mul_one] using
              colMonomial_mul_liftB 1 gB u' u' 1 1 (colMonomial_one u') π V hV hForm
          by_cases hu'Good : IsGood u'
          · rcases hBwdSplit pref hPrefMem u' hu'Good with
              ⟨w, UAw, UBw, hCol_w⟩ | ⟨L₁, L₂, u_j, UA₂, UB₂, hSplit, hu_jBad, hCol_u2⟩
            · have hCol_w_all : ColMonomial (localCircuit (pref ++ [LocalLetter.siteB gB])) w u UAw (V u' * UBw) := by
                rw [localCircuit_append_singleton]
                simpa only [Matrix.one_mul] using
                  hColComp (LocalLetter.siteB gB).toMatrix (localCircuit pref) w u' u 1 (V u') UAw UBw hCol_b_u hCol_w
              have hvw : v ≠ w := by
                intro hEq; subst hEq
                have hSum1 : ∑ a1 : Qubit, ∑ b1 : Qubit,
                    star (localCircuit (pref ++ [LocalLetter.siteB gB]) ((a1, b1), π y) ((0, 0), v)) *
                    localCircuit (pref ++ [LocalLetter.siteB gB]) ((a1, b1), π y) ((0, 0), v) = 1 := by
                  have hEnt (a1 b1 : Qubit) :
                      localCircuit (pref ++ [LocalLetter.siteB gB]) ((a1, b1), π y) ((0, 0), v) =
                      UAp a1 0 * (V y * UBp) b1 0 := by
                    simpa only [↓reduceIte] using hCol_all.2.2 a1 b1 0 0 (π y)
                  simp_rw [hEnt]
                  have h1 : (UApᴴ * UAp) 0 0 * ((V y * UBp)ᴴ * (V y * UBp)) 0 0 = 1 := by
                    rw [hCol_all.1, hCol_all.2.1]; simp
                  rw [← h1]
                  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, star_mul']; ring
                have hSum0 : ∑ a1 : Qubit, ∑ b1 : Qubit,
                    star (localCircuit (pref ++ [LocalLetter.siteB gB]) ((a1, b1), π y) ((0, 0), v)) *
                    localCircuit (pref ++ [LocalLetter.siteB gB]) ((a1, b1), π y) ((0, 0), v) = 0 := by
                  refine Finset.sum_eq_zero fun a1 _ => Finset.sum_eq_zero fun b1 _ => ?_
                  rw [hCol_w_all.2.2 a1 b1 0 0 (π y), if_neg huz.symm, mul_zero]
                rw [hSum0] at hSum1; exact zero_ne_one hSum1
              exact c2_hAllZ_colMonomial_pair_ordC1_false ctx h c0 c1 hc01 hPc0 hNotPc1 hAllZ
                (localCircuit (pref ++ [LocalLetter.siteB gB])) (localCircuit_mem_G ctx _ hL)
                v w (π y) u hv1 hvw huz.symm UAp (V y * UBp) UAw (V u' * UBw) hCol_all hCol_w_all
                gA₂ hgA₂ O₀ hNe₂
            · obtain ⟨y₁, _, _, UA_s, UB_s, hy₁Good, _, hCol_y2⟩ := hSplits_p L₁ L₂ hSplit
              have hSufMem : ∀ x ∈ L₂ ++ [LocalLetter.siteB gB], x.toMatrix ∈ ctx.G := by
                intro x hx
                rcases List.mem_append.mp hx with hx2 | hxB
                · exact hPrefMem x (hSplit ▸ List.mem_append_right _ hx2)
                · rw [List.mem_singleton.mp hxB]; exact hlMem
              have hCol_suf_y : ColMonomial (localCircuit (L₂ ++ [LocalLetter.siteB gB])) y₁ (π y) UA_s (V y * UB_s) := by
                rw [localCircuit_append_singleton]
                simpa only [Matrix.one_mul] using
                  hColComp (LocalLetter.siteB gB).toMatrix (localCircuit L₂) y₁ y (π y) 1 (V y) UA_s UB_s hCol_b_y hCol_y2
              have hCol_suf_u : ColMonomial (localCircuit (L₂ ++ [LocalLetter.siteB gB])) u_j u UA₂ (V u' * UB₂) := by
                rw [localCircuit_append_singleton]
                simpa only [Matrix.one_mul] using
                  hColComp (LocalLetter.siteB gB).toMatrix (localCircuit L₂) u_j u' u 1 (V u') UA₂ UB₂ hCol_b_u hCol_u2
              have hy₁u_j : y₁ ≠ u_j := fun eq => hu_jBad (eq ▸ hy₁Good)
              have hu_jBad' : ∃ (gA₃ : SiteGate B) (O₁ : QMat) (w_j : Bus B),
                  localLiftA gA₃ ∈ ctx.G ∧ w_j ≠ u_j ∧ siteBlock (mgMat gA₃ O₁) u_j w_j ≠ 0 := by
                by_contra hNo; push_neg at hNo; exact hu_jBad hNo
              obtain ⟨gA₃, O₁, w_j, hgA₃, hwu_j, hSB3ne⟩ := hu_jBad'
              have hNe₃ : mgMat gA₃ O₁ (0, u_j) (0, w_j) ≠ 0 := by
                intro h0
                have hEq := hAllZ_block_eq gA₃ (fun O' x' y' hxy' => hAllZ gA₃ O' x' y' hgA₃ hxy') O₁ u_j w_j hwu_j.symm
                rw [h0, zero_smul] at hEq; exact hSB3ne hEq
              obtain ⟨y', Ay, _, hAyU, hColA₃_y⟩ := hGoodAlice gA₃ hgA₃ y₁ hy₁Good
              exact c2_hAllZ_colMonomial_overlap_bad_false_ge3 ctx h hCount3 hAllZ
                (localCircuit (L₂ ++ [LocalLetter.siteB gB])) (localCircuit_mem_G ctx _ hSufMem)
                y₁ u_j (π y) u huz.symm hy₁u_j UA_s (V y * UB_s) UA₂ (V u' * UB₂)
                hCol_suf_y hCol_suf_u gA₂ hgA₂ O₀ hNe₂ gA₃ hgA₃ w_j hwu_j.symm O₁ hNe₃
                y' Ay hAyU hColA₃_y
          · have hu'Bad : ∃ (gA₃ : SiteGate B) (O₁ : QMat) (w_j : Bus B),
                localLiftA gA₃ ∈ ctx.G ∧ w_j ≠ u' ∧ siteBlock (mgMat gA₃ O₁) u' w_j ≠ 0 := by
              by_contra hNo; push_neg at hNo; exact hu'Good hNo
            obtain ⟨gA₃, O₁, w_j, hgA₃, hwu', hSB3ne⟩ := hu'Bad
            have hNe₃ : mgMat gA₃ O₁ (0, u') (0, w_j) ≠ 0 := by
              intro h0
              have hEq := hAllZ_block_eq gA₃ (fun O' x' y' hxy' => hAllZ gA₃ O' x' y' hgA₃ hxy') O₁ u' w_j hwu'.symm
              rw [h0, zero_smul] at hEq; exact hSB3ne hEq
            obtain ⟨y', Ay, _, hAyU, hColA₃_y⟩ := hGoodAlice gA₃ hgA₃ y hyGood
            exact c2_hAllZ_colMonomial_overlap_bad_false_ge3 ctx h hCount3 hAllZ
              (LocalLetter.siteB gB).toMatrix hlMem y u' (π y) u huz.symm hu'y.symm
              1 (V y) 1 (V u') hCol_b_y hCol_b_u gA₂ hgA₂ O₀ hNe₂ gA₃ hgA₃ w_j hwu'.symm O₁ hNe₃
              y' Ay hAyU hColA₃_y
  let ordC1 : Finset (Bus B) := Finset.univ.filter (fun x : Bus B => x.1 = c1)
  have hWordAll : ∀ v ∈ ordC1, ∃ (y : Bus B) (UA UB : QMat), ColMonomial ctx.T v y UA UB := by
    intro v hv
    obtain ⟨y, UA, UB, _, hCol, _⟩ := hMain wordLetters hWordMem v (Finset.mem_filter.mp hv).2
    exact ⟨y, UA, UB, hWordT ▸ hCol⟩
  choose f hf using hWordAll
  have hfInj : ∀ (v1 : Bus B) (hv1 : v1 ∈ ordC1) (v2 : Bus B) (hv2 : v2 ∈ ordC1),
      f v1 hv1 = f v2 hv2 → v1 = v2 := by
    intro v1 hv1 v2 hv2 hEq
    by_contra hne
    obtain ⟨UA1, UB1, hC1⟩ := hf v1 hv1
    obtain ⟨UA2, UB2, hC2⟩ := hf v2 hv2
    rw [hEq] at hC1
    have hTUnit : ctx.Tᴴ * ctx.T = 1 := (ctx.hG_unit _ ctx.hT_mem).1
    have hOrth (a2 b2 : Qubit) : (ctx.Tᴴ * ctx.T) ((a2, b2), v1) ((0, 0), v2) = 0 := by
      rw [hTUnit, Matrix.one_apply, if_neg (by intro hE; exact hne (congrArg Prod.snd hE))]
    have hSum0 : ∑ a2 : Qubit, ∑ b2 : Qubit,
        star (ctx.T ((a2, b2), f v2 hv2) ((0, 0), v2)) * ctx.T ((a2, b2), f v2 hv2) ((0, 0), v2) = 0 := by
      have hCol1 (a1 b1 : Qubit) :
          ∑ a0 : Qubit, ∑ b0 : Qubit,
            star (UA1 a0 a1 * UB1 b0 b1) * ctx.T ((a0, b0), f v2 hv2) ((0, 0), v2) = 0 := by
        have h1 := hOrth a1 b1
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single (f v2 hv2)] at h1
        · rw [Fintype.sum_prod_type] at h1
          have hStep : ∑ a0 : Qubit, ∑ b0 : Qubit,
              ctx.Tᴴ ((a1, b1), v1) ((a0, b0), f v2 hv2) * ctx.T ((a0, b0), f v2 hv2) ((0, 0), v2) =
              ∑ a0 : Qubit, ∑ b0 : Qubit,
              star (UA1 a0 a1 * UB1 b0 b1) * ctx.T ((a0, b0), f v2 hv2) ((0, 0), v2) := by
            refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun b0 _ => ?_
            rw [Matrix.conjTranspose_apply, hC1.2.2 a0 b0 a1 b1 (f v2 hv2), if_pos rfl]
          rw [← hStep]; exact h1
        · intro k _ hk; refine Finset.sum_eq_zero fun q _ => ?_
          rcases q with ⟨a0, b0⟩
          rw [Matrix.conjTranspose_apply, hC1.2.2 a0 b0 a1 b1 k, if_neg hk, star_zero, zero_mul]
        · intro hf2; exact (hf2 (Finset.mem_univ _)).elim
      refine Finset.sum_eq_zero fun a2 _ => Finset.sum_eq_zero fun b2 _ => ?_
      have hZero : ctx.T ((a2, b2), f v2 hv2) ((0, 0), v2) = 0 := by
        have hUA1R : UA1 * UA1ᴴ = 1 := mul_eq_one_comm.mp hC1.1
        have hUB1R : UB1 * UB1ᴴ = 1 := mul_eq_one_comm.mp hC1.2.1
        calc ctx.T ((a2, b2), f v2 hv2) ((0, 0), v2)
            = ∑ a0 : Qubit, ∑ b0 : Qubit,
                (UA1 * UA1ᴴ) a2 a0 * (UB1 * UB1ᴴ) b2 b0 * ctx.T ((a0, b0), f v2 hv2) ((0, 0), v2) := by
                rw [hUA1R, hUB1R, Finset.sum_eq_single a2]
                · rw [Finset.sum_eq_single b2]
                  · simp
                  · intro b0 _ hb0; simp [Ne.symm hb0]
                  · intro hb; exact (hb (Finset.mem_univ b2)).elim
                · intro a0 _ ha0; refine Finset.sum_eq_zero fun b0 _ => by simp [Matrix.one_apply, Ne.symm ha0]
                · intro ha; exact (ha (Finset.mem_univ a2)).elim
          _ = ∑ a1 : Qubit, ∑ b1 : Qubit, UA1 a2 a1 * UB1 b2 b1 *
                (∑ a0 : Qubit, ∑ b0 : Qubit,
                  star (UA1 a0 a1 * UB1 b0 b1) * ctx.T ((a0, b0), f v2 hv2) ((0, 0), v2)) := by
                simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, star_mul']; ring
          _ = 0 := Finset.sum_eq_zero fun a1 _ => Finset.sum_eq_zero fun b1 _ => by rw [hCol1 a1 b1, mul_zero]
      rw [hZero, mul_zero]
    have hSum1 : ∑ a2 : Qubit, ∑ b2 : Qubit,
        star (ctx.T ((a2, b2), f v2 hv2) ((0, 0), v2)) * ctx.T ((a2, b2), f v2 hv2) ((0, 0), v2) = 1 := by
      have hEnt (a2 b2 : Qubit) : ctx.T ((a2, b2), f v2 hv2) ((0, 0), v2) = UA2 a2 0 * UB2 b2 0 := by
        simpa only [↓reduceIte] using hC2.2.2 a2 b2 0 0 (f v2 hv2)
      simp_rw [hEnt]
      have h1 : (UA2ᴴ * UA2) 0 0 * (UB2ᴴ * UB2) 0 0 = 1 := by rw [hC2.1, hC2.2.1]; simp
      rw [← h1]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, star_mul']; ring
    rw [hSum0] at hSum1; exact zero_ne_one hSum1
  let fTotal : Bus B → Bus B := fun v => if hv : v ∈ ordC1 then f v hv else v
  have hMapOrd : ctx.T * wholeCompProj ordC1 * ctx.Tᴴ = wholeCompProj (ordC1.image fTotal) := by
    refine colMonomial_wholeCompProj ctx.T ordC1 fTotal ?_ ?_
    · intro v1 hv1 v2 hv2 hEq
      simp only [fTotal, dif_pos hv1, dif_pos hv2] at hEq
      exact hfInj v1 hv1 v2 hv2 hEq
    · intro v hv
      simp only [fTotal, dif_pos hv]
      exact hf v hv
  rcases q_eq c1 with rfl | rfl
  · have hOrd0 : ordC1 = orderZeroSet B := by ext x; simp [ordC1, orderZeroSet]
    rw [hOrd0] at hMapOrd
    exact false_of_strict_b2_orderProj0_bare_bus_image ctx h.H h.diagonal_zero h.nonzero h.kernel _ hMapOrd
  · have hComp : wholeCompProj (orderZeroSet B) = 1 - wholeCompProj ordC1 := by
      ext ⟨p1, m1⟩ ⟨p2, m2⟩
      simp only [wholeCompProj, mediatorSupportProj, Matrix.sub_apply, Matrix.one_apply,
        Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Prod.mk.injEq, orderZeroSet, ordC1,
        Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hp : p1 = p2 <;> by_cases hm : m1 = m2
      · subst hp; subst hm; rcases q_eq m1.1 with h0 | h1
        · simp [h0]
        · simp [h1]
      · simp [hm]
      · simp [hp]
      · simp [hp]
    have hCompS : 1 - wholeCompProj (ordC1.image fTotal) = wholeCompProj (ordC1.image fTotal)ᶜ := by
      ext ⟨p1, m1⟩ ⟨p2, m2⟩
      simp only [wholeCompProj, mediatorSupportProj, Matrix.sub_apply, Matrix.one_apply,
        Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Prod.mk.injEq, Finset.mem_compl]
      by_cases hp : p1 = p2 <;> by_cases hm : m1 = m2
      · subst hp; subst hm; by_cases hs : m1 ∈ ordC1.image fTotal <;> simp [hs]
      · simp [hm]
      · simp [hp]
      · simp [hp]
    have hT0 : ctx.T * wholeCompProj (orderZeroSet B) * ctx.Tᴴ = wholeCompProj (ordC1.image fTotal)ᶜ := by
      have hTR : ctx.T * ctx.Tᴴ = 1 := (ctx.hG_unit _ ctx.hT_mem).2
      rw [hComp, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hTR, hMapOrd, hCompS]
    exact false_of_strict_b2_orderProj0_bare_bus_image ctx h.H h.diagonal_zero h.nonzero h.kernel _ hT0

end Section2Callback1a

/-! ## Section 3: Callback 1b Exact Alice Isolated-Vertex Monomiality & Edge-Locking -/

section Section3Callback1bAliceLock

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **CALLBACK 1b ALICE ISOLATED-VERTEX MONOMIALITY (`c2_edge1_c0_alice_preserves_iso`):**
Under `h.edgeCount = 1`, unique edge `{u0, v0} ⊆ ord c0`, `ZeroOffPhaseOnOrder c0`, and
`∃ gA₀, localLiftA gA₀ ∈ ctx.G ∧ ¬ IsPureChoiA h.H gA₀`, EVERY Alice gate `gA ∈ ctx.G` maps
every isolated vertex `x ∉ {u0, v0}` monomially to an isolated vertex `y ∉ {u0, v0}`
(`gA * siteSupport {x} * gAᴴ = siteSupport {y}`). -/
theorem c2_edge1_c0_alice_preserves_iso
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hOne : h.edgeCount = 1)
    (c0 c1 : Qubit) (hc01 : c0 ≠ c1)
    (hPc0 : ∃ w : ℂ, (ctx.LA c0)ᴴ * pauliZ * ctx.LA c0 = w • pauliZ)
    (hNotPc1 : ∀ w : ℂ, (ctx.LA c1)ᴴ * pauliZ * ctx.LA c1 ≠ w • pauliZ)
    (hZeroOnC0 : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseOnOrder ctx h c0 g)
    (u0 v0 : Bus B) (hH0 : h.H u0 v0 ≠ 0)
    (gA₀ : SiteGate B) (hgA₀ : localLiftA gA₀ ∈ ctx.G) (hNotPure : ¬ IsPureChoiA h.H gA₀) :
    ∀ (gA : SiteGate B), localLiftA gA ∈ ctx.G →
      ∀ (x : Bus B), x ≠ u0 → x ≠ v0 →
        ∃ (y : Bus B) (Ay : QMat), y ≠ u0 ∧ y ≠ v0 ∧ Ayᴴ * Ay = 1 ∧
          ∀ a m b, gA (a, m) (b, x) = if m = y then Ay a b else 0 := by
  have hZeroAll : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g :=
    fun g hg => eq_tilted_regime2_zeroOffPhase_of_P_order ctx h c0 c1 hc01 hPc0 hNotPc1 g hg (hZeroOnC0 g hg)
  have hu0v0 : u0 ≠ v0 := fun eq => hH0 (eq ▸ h.diagonal_zero u0)
  have hH0' : h.H v0 u0 ≠ 0 := by
    have hEq := congrFun (congrFun h.hermitian.eq v0) u0
    simp only [Matrix.conjTranspose_apply] at hEq
    rw [← hEq]; exact star_ne_zero.mpr hH0
  have hOnly : ∀ i j : Bus B, h.H i j ≠ 0 → (i = u0 ∧ j = v0) ∨ (i = v0 ∧ j = u0) := by
    obtain ⟨a, b, _, _, _, h0Only⟩ := unique_edge_data h hOne
    rcases h0Only u0 v0 hH0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h0Only
    · intro i j hij; rcases h0Only i j hij with h1 | h2
      · exact Or.inr h1
      · exact Or.inl h2
  -- Extract `O₀` where `h.H u0 v0 • B_{v0 u0}(O₀) ≠ h.H v0 u0 • B_{u0 v0}(O₀)` from `¬ IsPureChoiA h.H gA₀`!
  have hSymFail : ∃ O₀ : QMat,
      h.H u0 v0 • siteBlock (mgMat gA₀ O₀) v0 u0 ≠ h.H v0 u0 • siteBlock (mgMat gA₀ O₀) u0 v0 := by
    by_contra hSymAll; push_neg at hSymAll
    apply hNotPure
    intro MA a1 a2
    refine ⟨fun m => mgMat gA₀ MA (a1, m) (a2, m), mgMat gA₀ MA (a1, u0) (a2, v0) / h.H u0 v0, ?_⟩
    ext m1 m2
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hm : m1 = m2
    · subst hm; simp [mgMat, h.diagonal_zero]
    · rw [if_neg hm, zero_add]
      by_cases hH : h.H m1 m2 = 0
      · have h0 := congrFun (congrFun (hZeroAll gA₀ hgA₀ MA m1 m2 hm hH) a1) a2
        change mgMat gA₀ MA (a1, m1) (a2, m2) = 0 at h0
        change mgMat gA₀ MA (a1, m1) (a2, m2) = _
        rw [h0, hH, mul_zero]
      · rcases hOnly m1 m2 hH with ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩
        · rw [hm1, hm2]
          change mgMat gA₀ MA (a1, u0) (a2, v0) = _
          exact (div_mul_cancel₀ _ hH0).symm
        · rw [hm1, hm2]
          have hS := congrFun (congrFun (hSymAll MA) a1) a2
          simp only [Matrix.smul_apply, smul_eq_mul, siteBlock] at hS
          change mgMat gA₀ MA (a1, v0) (a2, u0) = _
          field_simp [hH0]; linear_combination hS
  obtain ⟨O₀, hSymNe⟩ := hSymFail
  intro gA hgA x hxu hxv
  have hgAU : gAᴴ * gA = 1 := localLiftA_unitary_left gA (ctx.hG_unit _ hgA).1
  have hgAR : gA * gAᴴ = 1 := mul_eq_one_comm.mp hgAU
  have hOffX (m : Bus B) : h.H x m = 0 ∧ h.H m x = 0 := by
    constructor
    · by_contra hnz; rcases hOnly x m hnz with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
    · by_contra hnz; rcases hOnly m x hnz with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> contradiction
  have hCut : ∀ (O : QMat) (m1 m2 : Bus B),
      ((m1 ∈ ({x} : Finset (Bus B)) ∧ m2 ∉ ({x} : Finset (Bus B))) ∨
       (m1 ∉ ({x} : Finset (Bus B)) ∧ m2 ∈ ({x} : Finset (Bus B)))) →
      siteBlock (mgMat gA O) m1 m2 = 0 := by
    intro O m1 m2 hC
    rcases hC with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Finset.mem_singleton] at h1 h2; rw [h1]
      exact hZeroAll gA hgA O x m2 (Ne.symm h2) (hOffX m2).1
    · rw [Finset.mem_singleton] at h1 h2; rw [h2]
      exact hZeroAll gA hgA O m1 x h1 (hOffX m1).2
  obtain ⟨Q, dQ, tQ, hQH, hQI, hQtr, hQmap, hQform⟩ :=
    eq_tilted_subset_comm_gives_strictB2L_proj ctx h gA hgA ({x} : Finset (Bus B)) hCut
  -- `gA₀ * gA ∈ ctx.G` also satisfies `hZeroAll`, so `[mgMat gA₀ O, onSite Q] = 0`!
  have hCommQ (O : QMat) : mgMat gA₀ O * onSite Q = onSite Q * mgMat gA₀ O := by
    have hProdMem : localLiftA (gA₀ * gA) ∈ ctx.G := by
      rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]; exact ctx.hG_mul _ hgA₀ _ hgA
    have hCommX : mgMat (gA₀ * gA) O * siteSupport ({x} : Finset (Bus B)) =
        siteSupport ({x} : Finset (Bus B)) * mgMat (gA₀ * gA) O := by
      ext ⟨a1, m1⟩ ⟨a2, m2⟩
      have hSup (p q : Qubit × Bus B) :
          siteSupport ({x} : Finset (Bus B)) p q = if p.1 = q.1 ∧ p.2 = q.2 ∧ p.2 = x then 1 else 0 := by
        simp only [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Matrix.diagonal_apply, Finset.mem_singleton]
        by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> by_cases h3 : p.2 = x <;>
          simp [h1, h2, h3]
      have hL : (mgMat (gA₀ * gA) O * siteSupport ({x} : Finset (Bus B))) (a1, m1) (a2, m2) =
          if m2 = x then mgMat (gA₀ * gA) O (a1, m1) (a2, m2) else 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a2]
        · rw [Finset.sum_eq_single m2]
          · rw [hSup]; simp
          · intro k _ hk; rw [hSup]; simp [hk]
          · intro hm; exact (hm (Finset.mem_univ m2)).elim
        · intro a _ ha; refine Finset.sum_eq_zero fun k _ => by rw [hSup]; simp [ha]
        · intro ha; exact (ha (Finset.mem_univ a2)).elim
      have hR : (siteSupport ({x} : Finset (Bus B)) * mgMat (gA₀ * gA) O) (a1, m1) (a2, m2) =
          if m1 = x then mgMat (gA₀ * gA) O (a1, m1) (a2, m2) else 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a1]
        · rw [Finset.sum_eq_single m1]
          · rw [hSup]; simp
          · intro k _ hk; rw [hSup]; simp [Ne.symm hk]
          · intro hm; exact (hm (Finset.mem_univ m1)).elim
        · intro a _ ha; refine Finset.sum_eq_zero fun k _ => by rw [hSup]; simp [Ne.symm ha]
        · intro ha; exact (ha (Finset.mem_univ a1)).elim
      rw [hL, hR]
      by_cases hm1 : m1 = x <;> by_cases hm2 : m2 = x
      · simp [hm1, hm2]
      · rw [hm1]; simp only [↓reduceIte, hm2]
        have h0 := congrFun (congrFun (hZeroAll (gA₀ * gA) hProdMem O x m2 (Ne.symm hm2) (hOffX m2).1) a1) a2
        simpa [siteBlock, mgMat, Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.zero_apply] using h0.symm
      · rw [hm2]; simp only [hm1, ↓reduceIte]
        have h0 := congrFun (congrFun (hZeroAll (gA₀ * gA) hProdMem O m1 x hm1 (hOffX m1).2) a1) a2
        simpa [siteBlock, mgMat, Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.zero_apply] using h0
      · simp [hm1, hm2]
    have hMgProd : mgMat (gA₀ * gA) O = gAᴴ * mgMat gA₀ O * gA := by
      simp only [mgMat, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hMgProd] at hCommX
    calc mgMat gA₀ O * onSite Q
        = (gA * gAᴴ) * mgMat gA₀ O * (gA * siteSupport ({x} : Finset (Bus B)) * gAᴴ) := by
            rw [hgAR, Matrix.one_mul, hQmap]
      _ = gA * ((gAᴴ * mgMat gA₀ O * gA) * siteSupport ({x} : Finset (Bus B))) * gAᴴ := by
            simp only [Matrix.mul_assoc]
      _ = gA * (siteSupport ({x} : Finset (Bus B)) * (gAᴴ * mgMat gA₀ O * gA)) * gAᴴ := by rw [hCommX]
      _ = (gA * siteSupport ({x} : Finset (Bus B)) * gAᴴ) * mgMat gA₀ O * (gA * gAᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = onSite Q * mgMat gA₀ O := by rw [hQmap, hgAR, Matrix.mul_one]
  -- 3-line diagonal `(u0, u0)` commutator proof of `tQ = 0`!
  have ht0 : tQ = 0 := by
    by_contra htNe
    apply hSymNe
    ext a b
    have hE := congrFun (congrFun (hCommQ O₀) (a, u0)) (b, u0)
    have hQoff (m : Bus B) (hm1 : m ≠ u0) (hm2 : m ≠ v0) : Q m u0 = 0 ∧ Q u0 m = 0 := by
      have hH1 : h.H m u0 = 0 := by
        by_contra hnz; rcases hOnly m u0 hnz with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
      have hH2 : h.H u0 m = 0 := by
        by_contra hnz; rcases hOnly u0 m hnz with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> contradiction
      constructor
      · rw [hQform, Matrix.add_apply, Matrix.diagonal_apply_ne _ hm1, Matrix.smul_apply, hH1]; simp
      · rw [hQform, Matrix.add_apply, Matrix.diagonal_apply_ne _ hm1.symm, Matrix.smul_apply, hH2]; simp
    have hL : (mgMat gA₀ O₀ * onSite Q) (a, u0) (b, u0) =
        mgMat gA₀ O₀ (a, u0) (b, u0) * Q u0 u0 + mgMat gA₀ O₀ (a, u0) (b, v0) * Q v0 u0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b]
      · rw [← Finset.sum_subset (Finset.subset_univ ({u0, v0} : Finset (Bus B)))]
        · rw [Finset.sum_pair hu0v0]; simp [onSite, Matrix.kroneckerMap_apply]
        · intro m _ hm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
          simp [onSite, Matrix.kroneckerMap_apply, (hQoff m hm.1 hm.2).1]
      · intro a' _ ha'; refine Finset.sum_eq_zero fun m _ => by
          simp [onSite, Matrix.kroneckerMap_apply, ha']
      · intro hb; exact (hb (Finset.mem_univ b)).elim
    have hR : (onSite Q * mgMat gA₀ O₀) (a, u0) (b, u0) =
        Q u0 u0 * mgMat gA₀ O₀ (a, u0) (b, u0) + Q u0 v0 * mgMat gA₀ O₀ (a, v0) (b, u0) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
      · rw [← Finset.sum_subset (Finset.subset_univ ({u0, v0} : Finset (Bus B)))]
        · rw [Finset.sum_pair hu0v0]; simp [onSite, Matrix.kroneckerMap_apply]
        · intro m _ hm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
          simp [onSite, Matrix.kroneckerMap_apply, (hQoff m hm.1 hm.2).2]
      · intro a' _ ha'; refine Finset.sum_eq_zero fun m _ => by
          simp [onSite, Matrix.kroneckerMap_apply, ha'.symm]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    rw [hL, hR] at hE
    have hQvu : Q v0 u0 = (tQ : ℂ) * h.H v0 u0 := by
      rw [hQform, Matrix.add_apply, Matrix.diagonal_apply_ne _ hu0v0.symm, Matrix.smul_apply, smul_eq_mul, zero_add]
    have hQuv : Q u0 v0 = (tQ : ℂ) * h.H u0 v0 := by
      rw [hQform, Matrix.add_apply, Matrix.diagonal_apply_ne _ hu0v0, Matrix.smul_apply, smul_eq_mul, zero_add]
    rw [hQvu, hQuv] at hE
    have htCNe : (tQ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htNe
    have hEq : (tQ : ℂ) * (h.H u0 v0 * mgMat gA₀ O₀ (a, v0) (b, u0)) =
        (tQ : ℂ) * (h.H v0 u0 * mgMat gA₀ O₀ (a, u0) (b, v0)) := by linear_combination -hE
    simpa [Matrix.smul_apply, smul_eq_mul, siteBlock] using mul_left_cancel₀ htCNe hEq
  obtain ⟨S, hSc, hSeq⟩ := diag_proj_eq_mediatorSupportProj Q dQ hQI
    (by simpa [ht0] using hQform) 1 (by simpa using hQtr)
  obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hSc
  have hMap : gA * siteSupport ({x} : Finset (Bus B)) * gAᴴ = siteSupport ({y} : Finset (Bus B)) := by
    simpa only [hSeq] using hQmap
  have hNotEdge : y ≠ u0 ∧ y ≠ v0 := by
    have hBlock0 (p q : Bus B) (hpq : p ≠ q) (hpy : y = p) :
        siteBlock (mgMat gA₀ O₀) p q = 0 ∧ siteBlock (mgMat gA₀ O₀) q p = 0 := by
      subst hpy
      have hCommY : mgMat gA₀ O₀ * siteSupport ({y} : Finset (Bus B)) =
          siteSupport ({y} : Finset (Bus B)) * mgMat gA₀ O₀ := by
        simpa only [hSeq] using hCommQ O₀
      constructor
      · ext a b
        have hE := congrFun (congrFun hCommY (a, y)) (b, q)
        have hL : (mgMat gA₀ O₀ * siteSupport ({y} : Finset (Bus B))) (a, y) (b, q) = 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun m _ => ?_
          simp only [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
            Finset.mem_singleton]
          by_cases hmq : m = q
          · subst hmq; simp [hpq.symm]
          · simp [hmq]
        have hR : (siteSupport ({y} : Finset (Bus B)) * mgMat gA₀ O₀) (a, y) (b, q) =
            mgMat gA₀ O₀ (a, y) (b, q) := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single y]
            · simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply]
            · intro m _ hm; simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, hm.symm]
            · intro hy; exact (hy (Finset.mem_univ y)).elim
          · intro a' _ ha'; refine Finset.sum_eq_zero fun m _ => by
              simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, ha'.symm]
          · intro ha; exact (ha (Finset.mem_univ a)).elim
        rw [hL, hR] at hE; simpa [siteBlock] using hE.symm
      · ext a b
        have hE := congrFun (congrFun hCommY (a, q)) (b, y)
        have hL : (mgMat gA₀ O₀ * siteSupport ({y} : Finset (Bus B))) (a, q) (b, y) =
            mgMat gA₀ O₀ (a, q) (b, y) := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b]
          · rw [Finset.sum_eq_single y]
            · simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply]
            · intro m _ hm; simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, hm]
            · intro hy; exact (hy (Finset.mem_univ y)).elim
          · intro a' _ ha'; refine Finset.sum_eq_zero fun m _ => by
              simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, ha']
          · intro hb; exact (hb (Finset.mem_univ b)).elim
        have hR : (siteSupport ({y} : Finset (Bus B)) * mgMat gA₀ O₀) (a, q) (b, y) = 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun m _ => ?_
          simp only [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
            Finset.mem_singleton]
          by_cases hmq : q = m
          · subst hmq; simp [hpq.symm]
          · simp [hmq]
        rw [hL, hR] at hE; simpa [siteBlock] using hE
    refine ⟨fun hyu => ?_, fun hyv => ?_⟩
    · obtain ⟨h1, h2⟩ := hBlock0 u0 v0 hu0v0 hyu
      exact hSymNe (by rw [h1, h2, smul_zero, smul_zero])
    · obtain ⟨h1, h2⟩ := hBlock0 v0 u0 hu0v0.symm hyv
      exact hSymNe (by rw [h1, h2, smul_zero, smul_zero])
  obtain ⟨hCol, hAyU⟩ := siteSupport_singleton_eq_implies_monomial_column gA hgAU x y hMap
  exact ⟨y, fun a b => gA (a, y) (b, x), hNotEdge.1, hNotEdge.2, hAyU, hCol⟩

end Section3Callback1bAliceLock

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell2Finish

/-! ## Section 4: Top-Level `C2_REGIME2_V2` Strengthened Reduction Export -/

namespace SixBirdsQGGR.Verdict

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Le2Master
open HeadlineShadowGQuantumB2R3EqMatchCloseAll HeadlineShadowGQuantumB2R3EqTiltedRegimeClose
open HeadlineShadowGQuantumB2R3EqTiltedFinitePartition
open HeadlineShadowGQuantumB2R3EqTiltedCell4Close
open HeadlineShadowGQuantumB2R3EqTiltedCell2Close
open HeadlineShadowGQuantumB2R3EqTiltedCell2Finish
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open HeadlineShadowGQuantumB2R3EqTiltedOrderProjSpanClose
open HeadlineShadowGQuantumB2R3Le2Close
open private siteBlock from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master

/-- **STRENGTHENED `C2_REGIME2_V2` REDUCTION (`eq_tilted_c2_reduction_v2`):**
Plugs `c2_callback1a_false` (discharging 100% of Callback 1a: `ZeroOffPhaseOnOrder c0 + 2 ≤ edgeCount +
Inactive Bob + hAllZ`) and `c2_ge3_inactB_hAllZ_false` (discharging 100% of `3 ≤ edgeCount + Inactive Bob +
hAllZ` WITH ZERO `ZeroOffPhaseOnOrder c0`!) directly into frozen `eq_tilted_c2_reduction`, reducing
100% of `EqTiltedCell_C2_REGIME2_V2` to ONLY:
1. `hC2_Edge1_C0_NonPure`: `h.edgeCount = 1 ∧ {u, v} ⊆ ord c0 ∧ ZeroOffPhaseOnOrder c0 ∧ ∃ non-PureChoiA gA`
   (with exact Alice isolated-vertex monomiality already proved in `c2_edge1_c0_alice_preserves_iso`),
2. `hC2_NonZeroOnP_Rem`: `∃ gA₀, ¬ ZeroOffPhaseOnOrder ctx h c0 gA₀`, EXCLUDING already-closed
   `(3 ≤ h.edgeCount ∧ Inactive Bob ∧ hAllZ)`. -/
theorem eq_tilted_c2_reduction_v2
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (rest : ℕ) (hrest : 0 < rest) :
    letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
    ∀ (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (ctx : QuantumContext (Fin rest))
      (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
      (h : EquatorialTiltedMatchingContext ctx),
      m.core.order = .shared rest e → ctx.ω = m.point.matter →
      (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
      (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
      localCircuit wordLetters = ctx.T →
      localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
      ctx.T = reindexedCircuit m e m.core.word →
      partialTraceRight
        (ctx.T * (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx.Tᴴ) =
        (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix →
      EqTiltedCell_C2_REGIME2_V2 ctx h →
      (∀ (c0 c1 : Qubit), c0 ≠ c1 →
        (∃ w : ℂ, (ctx.LA c0)ᴴ * pauliZ * ctx.LA c0 = w • pauliZ) →
        (∀ w : ℂ, (ctx.LA c1)ᴴ * pauliZ * ctx.LA c1 ≠ w • pauliZ) →
        (∀ g : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)),
          localLiftA g ∈ ctx.G → ZeroOffPhaseOnOrder ctx h c0 g) →
        (∃ u v : Qubit × Fin rest, h.H u v ≠ 0 ∧ u.1 = c0 ∧ v.1 = c0) →
        h.edgeCount = 1 →
        (∃ gA₀ : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)),
          localLiftA gA₀ ∈ ctx.G ∧ ¬ IsPureChoiA h.H gA₀) →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)) →
      (∀ (c0 c1 : Qubit), c0 ≠ c1 →
        (∃ w : ℂ, (ctx.LA c0)ᴴ * pauliZ * ctx.LA c0 = w • pauliZ) →
        (∀ w : ℂ, (ctx.LA c1)ᴴ * pauliZ * ctx.LA c1 ≠ w • pauliZ) →
        (∃ gA₀ : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)),
          localLiftA gA₀ ∈ ctx.G ∧ ¬ ZeroOffPhaseOnOrder ctx h c0 gA₀) →
        ¬ (3 ≤ h.edgeCount ∧
          (∀ gB : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)),
            localLiftB gB ∈ ctx.G → HasDiagonalMediatorOrbit gB) ∧
          (∀ (gA : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)))
             (O : CMatrix Qubit Qubit) (u v : Qubit × Fin rest),
            localLiftA gA ∈ ctx.G → u ≠ v →
            ∃ z : ℂ, siteBlock (gAᴴ * (O ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) * gA) u v = z • pauliZ)) →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)) →
      ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  intro e ctx wordLetters temporalLetters h hLayout hω hWmem hTmem hWT hTD hCirc hOut hC2
    hC2_Edge1_C0_NonPure hC2_NonZeroOnP_Rem
  refine eq_tilted_c2_reduction kappa m hBase hShadow hBg rest hrest
    e ctx wordLetters temporalLetters h hLayout hω hWmem hTmem hWT hTD hCirc hOut hC2 ?_ ?_
  · intro c0 c1 hc01 hPc0 hNotPc1 hZeroOnC0 hExC0 hAdv
    rcases hAdv with ⟨hGe2, hInactB, hAllZ, _⟩ | ⟨hOne, hNonPure⟩
    · exact (c2_callback1a_false ctx h wordLetters hWmem hWT hGe2 c0 c1 hc01 hPc0 hNotPc1
        hZeroOnC0 hInactB hAllZ).elim
    · exact hC2_Edge1_C0_NonPure c0 c1 hc01 hPc0 hNotPc1 hZeroOnC0 hExC0 hOne hNonPure
  · intro c0 c1 hc01 hPc0 hNotPc1 hNonZero
    by_cases hClosed :
        3 ≤ h.edgeCount ∧
        (∀ gB : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)),
          localLiftB gB ∈ ctx.G → HasDiagonalMediatorOrbit gB) ∧
        (∀ (gA : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)))
           (O : CMatrix Qubit Qubit) (u v : Qubit × Fin rest),
          localLiftA gA ∈ ctx.G → u ≠ v →
          ∃ z : ℂ, siteBlock (gAᴴ * (O ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) * gA) u v = z • pauliZ)
    · exact (c2_ge3_inactB_hAllZ_false ctx h wordLetters hWmem hWT hClosed.1 c0 c1 hc01 hPc0 hNotPc1
        hClosed.2.1 hClosed.2.2).elim
    · exact hC2_NonZeroOnP_Rem c0 c1 hc01 hPc0 hNotPc1 hNonZero hClosed

end SixBirdsQGGR.Verdict
