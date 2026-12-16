import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossBlock

/-!
# Conjugate Coupling Automorphism and Non-Permutation Block Partition for No-Cross `IG`/`GI`

This module mechanizes `ROUTE-B2-R2-IGGI-NOCROSS-CONJUGATE-COUPLING-AUTOMORPHISM` for
`V2.V.ROWS.Q.2.IGGI_NOCROSS`, feeding directly into
`ctx_no_strict_nocross_of_component_block_word` (`HeadlineShadowGQuantumB2NativeR2NoCrossBlock`).

## Proved Theorems
1. **Non-factored Site-B component-projector transport (partial N1 discharge, zero `hEdge`):**
   `ctx_siteB_transports_component_projector_of_full_rectangles` proves that under full Site-B
   clock rectangles (`hFull`), every admitted Site-B gate `g` — whether factored or not —
   transports each `H`-component projector `1 ⊗ compProj c` to a pure-mediator Hermitian projector
   `1 ⊗ Q` with `Q ∈ L_ℝ(H)`.
2. **General non-permutation unitary block partition (closes N2):**
   `ctx_factored_siteB_column_component_partition` proves that for any factored Site-B unitary
   `g = (1 ⊗ V) * diagControlledA U` with arbitrary (possibly non-permutation) unitary `V`,
   every column of `V` lands inside a single `H`-component `φ k`, yielding the exact unitary
   block-partition identities `Vᴴ * compProj c * V = diagProj (S c)` and eliminating summation
   cancellation globally via `unitary_block_sandwich_zero_imp_entry_zero`.
3. **Pure-mediator / phase-controlled automorphism via `ctx.T` (bypasses N3 & N4):**
   `ctx_pure_mediator_routes_components` proves that every admitted pure-mediator unitary
   `(1 : Matter) ⊗ₖ W ∈ ctx.G` permutes `GraphComp H hH` unconditionally (zero `hFull`, zero
   `hEdge`, zero Site-B edge coupler `M`), yielding `ctx_no_strict_nocross_of_phase_factored_word`
   and `quantum_strict_b2_r2_iggi_nocross_not_gie_of_phase_factored_word`.
4. **General distinct-control Site-B conjugation coupling automorphism:**
   `ctx_nocross_conjugate_coupling_automorphism` combines Heisenberg conjugation `g * M * gᴴ`
   (killing distinct controls `U a, U b` via `ctx_forbidden_entry_zero_of_full_rectangle` and
   Schur's lemma on `M_2(ℂ)`) with adjoint product population annihilation `Mᴴ * gᴴ` (which
   cancels arbitrary `U_M` on `M` and kills aligned controls `U a = λ • U b` via
   `trace_reducedB_one`), proving component routing for arbitrary non-permutation `V` and
   arbitrary distinct controls `U`, and returning directly into
   `ctx_no_strict_nocross_of_component_block_word`.
-/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Classical Kronecker Matrix

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossConjugate

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeR12Master HeadlineShadowGQuantumB2NativeR12Close
open HeadlineShadowGQuantumB2NativeR1MixedFinish HeadlineShadowGQuantumB2NativeR1MixedMaster
open HeadlineShadowGQuantumB2NativeR2NoCrossMonomial
open HeadlineShadowGQuantumB2NativeR2NoCrossBlock

open private trace_reducedB_one siteB_population_entry from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Master
open private activeUnitary_of_admitted_lift from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose
open private diagFactor_apply diagControlledA_conjTranspose diagControlledA_conj_kron_one from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close
open private strict_phase_not_diagonal from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12ActiveClose

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Diagonal projector onto the vertex set of a connected component of `H`. -/
def compProj (H : BusMat B) (hH : H.IsHermitian) (c : GraphComp H hH) : BusMat B :=
  diagProj (compSet H hH c)

/-! ### Section 1: Elementary Qubit Commutant & Non-Factored Component-Projector Transport -/

private theorem qubit_commutant_is_scalar (A : QMat) (h : ∀ O : QMat, Commute O A) :
    ∃ z : ℂ, A = z • 1 := by
  have h00 := congrFun (congrFun (h (Matrix.single (0 : Qubit) 0 (1 : ℂ))).eq 0) 1
  have h10 := congrFun (congrFun (h (Matrix.single (0 : Qubit) 0 (1 : ℂ))).eq 1) 0
  have h01 := congrFun (congrFun (h (Matrix.single (0 : Qubit) 1 (1 : ℂ))).eq 0) 1
  have hA01 : A 0 1 = 0 := by
    simpa [Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two] using h00
  have hA10 : A 1 0 = 0 := by
    simpa [Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two] using h10.symm
  have hDiag : A 0 0 = A 1 1 := by
    simpa [Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two, hA01, hA10] using h01.symm
  refine ⟨A 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hA01, hA10, hDiag]

private theorem unitary_conjugation_eq_imp_prop (U V : QMat)
    (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) (hV : Vᴴ * V = 1) (hV' : V * Vᴴ = 1)
    (hConj : ∀ O : QMat, Uᴴ * O * U = Vᴴ * O * V) :
    ∃ lam : ℂ, lam ≠ 0 ∧ U = lam • V := by
  have hComm : ∀ O : QMat, Commute O (U * Vᴴ) := by
    intro O
    change O * (U * Vᴴ) = (U * Vᴴ) * O
    calc
      O * (U * Vᴴ) = (U * Uᴴ) * O * U * Vᴴ := by simp only [hU', Matrix.one_mul, Matrix.mul_assoc]
      _ = U * (Uᴴ * O * U) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (Vᴴ * O * V) * Vᴴ := by rw [hConj O]
      _ = U * Vᴴ * O * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
      _ = (U * Vᴴ) * O := by rw [hV', Matrix.mul_one]
  obtain ⟨lam, hlam⟩ := qubit_commutant_is_scalar (U * Vᴴ) hComm
  have hEq : U = lam • V := by
    calc
      U = (U * Vᴴ) * V := by rw [Matrix.mul_assoc, hV, Matrix.mul_one]
      _ = (lam • 1) * V := by rw [hlam]
      _ = lam • V := by rw [Matrix.smul_mul, Matrix.one_mul]
  have hNe : lam ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at hEq
    have h01 := congrFun (congrFun hU 0) 0
    simp [hEq] at h01
  exact ⟨lam, hNe, hEq⟩

omit [Nonempty B] in
private theorem qubit_tensor_commutant_eq_one_kron (X : SiteGate B)
    (h : ∀ O : QMat, Commute (O ⊗ₖ (1 : BusMat B)) X) :
    ∃ Q : BusMat B, X = (1 : QMat) ⊗ₖ Q := by
  refine ⟨fun i j => X (0, i) (0, j), ?_⟩
  ext ⟨a, i⟩ ⟨b, j⟩
  have hSlice (O : QMat) :
      Commute O (fun u v : Qubit => X (u, i) (v, j)) := by
    ext u v
    have hEntry := congrFun (congrFun (h O).eq (u, i)) (v, j)
    have hL : ((O ⊗ₖ (1 : BusMat B)) * X) (u, i) (v, j) =
        ∑ r : Qubit, O u r * X (r, i) (v, j) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [Matrix.kroneckerMap_apply]
      · intro k _ hki; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hki)]
      · simp
    have hR : (X * (O ⊗ₖ (1 : BusMat B))) (u, i) (v, j) =
        ∑ r : Qubit, X (u, i) (r, j) * O r v := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single j]
      · simp [Matrix.kroneckerMap_apply]
      · intro k _ hkj; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hkj]
      · simp
    rw [hL, hR] at hEntry
    simpa [Matrix.mul_apply] using hEntry
  obtain ⟨z, hz⟩ := qubit_commutant_is_scalar (fun u v : Qubit => X (u, i) (v, j)) hSlice
  have hz0 : X (0, i) (0, j) = z := by
    simpa using congrFun (congrFun hz 0) 0
  have hab := congrFun (congrFun hz a) b
  simpa [Matrix.kroneckerMap_apply, hz0, Matrix.one_apply] using hab

omit [Nonempty B] in
private theorem diagProj_mul_diagProj (S : Finset (Label B)) :
    diagProj S * diagProj S = diagProj S := by
  simp only [diagProj, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hi : i ∈ S <;> simp [hi]

omit [Fintype B] [Nonempty B] in
private theorem diagProj_conjTranspose (S : Finset (Label B)) :
    (diagProj S)ᴴ = diagProj S := by
  ext i j
  simp only [diagProj, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ S <;> simp [hi]
  · simp [hij, Ne.symm hij]

omit [Nonempty B] in
private theorem sum_compressedEffect_siteB_eq_mediator (ω : Density Path)
    (g : SiteGate B) (S : Finset (Label B)) (Q : BusMat B)
    (hQ : g * ((1 : QMat) ⊗ₖ diagProj S) * gᴴ = (1 : QMat) ⊗ₖ Q) :
    ∑ k ∈ S, compressedEffect ω.matrix (localLiftB gᴴ) k = Q := by
  ext i j
  rw [Matrix.sum_apply]
  have hEntry (k : Label B) :
      compressedEffect ω.matrix (localLiftB gᴴ) k i j =
        ∑ a : Qubit, ∑ b : Qubit, partialTraceLeftQ ω.matrix a b *
          (g * ((1 : QMat) ⊗ₖ Matrix.single k k (1 : ℂ)) * gᴴ) (b, i) (a, j) := by
    rw [siteB_population_entry]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hMid (r : Qubit) :
        ∑ l : Label B, (g * ((1 : QMat) ⊗ₖ Matrix.single k k (1 : ℂ))) (b, i) (r, l) *
            gᴴ (r, l) (a, j) =
          g (b, i) (r, k) * gᴴ (r, k) (a, j) := by
      rw [Finset.sum_eq_single k]
      · congr 1
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single k]
          · simp [Matrix.kroneckerMap_apply]
          · intro l _ hlk; simp [Matrix.kroneckerMap_apply, Ne.symm hlk]
          · simp
        · intro r' _ hr'
          refine Finset.sum_eq_zero fun l _ => ?_
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hr']
        · simp
      · intro l _ hlk
        have hZ : (g * ((1 : QMat) ⊗ₖ Matrix.single k k (1 : ℂ))) (b, i) (r, l) = 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun l' _ => ?_
          simp [Matrix.kroneckerMap_apply, Ne.symm hlk]
        rw [hZ, zero_mul]
      · simp
    simp_rw [hMid]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Matrix.conjTranspose_apply, star_star]
  simp_rw [hEntry]
  rw [Finset.sum_comm]
  have hSwap :
      (∑ a : Qubit, ∑ k ∈ S, ∑ b : Qubit, partialTraceLeftQ ω.matrix a b *
        (g * ((1 : QMat) ⊗ₖ Matrix.single k k (1 : ℂ)) * gᴴ) (b, i) (a, j)) =
      ∑ a : Qubit, ∑ b : Qubit, partialTraceLeftQ ω.matrix a b *
        (∑ k ∈ S, (g * ((1 : QMat) ⊗ₖ Matrix.single k k (1 : ℂ)) * gᴴ) (b, i) (a, j)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
  rw [hSwap]
  have hSumProj : (∑ k ∈ S, Matrix.single k k (1 : ℂ)) = diagProj S := by
    ext r s
    rw [Matrix.sum_apply, diagProj, Matrix.diagonal_apply]
    by_cases hrs : r = s
    · subst hrs
      simp only [↓reduceIte]
      by_cases hr : r ∈ S
      · rw [if_pos hr, Finset.sum_eq_single r]
        · simp
        · intro k _ hkr; simp [hkr]
        · intro h; exact (h hr).elim
      · rw [if_neg hr]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkr : k ≠ r := fun h => hr (h ▸ hk)
        simp [hkr]
    · simp only [hrs, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hkr : k = r
      · subst hkr; simp [hrs]
      · simp [hkr]
  have hMatSum (a b : Qubit) :
      (∑ k ∈ S, (g * ((1 : QMat) ⊗ₖ Matrix.single k k (1 : ℂ)) * gᴴ) (b, i) (a, j)) =
        (g * ((1 : QMat) ⊗ₖ diagProj S) * gᴴ) (b, i) (a, j) := by
    have hKron : (1 : QMat) ⊗ₖ diagProj S = ∑ k ∈ S, ((1 : QMat) ⊗ₖ Matrix.single k k (1 : ℂ)) := by
      rw [← hSumProj]
      ext ⟨u, r⟩ ⟨v, s⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
    rw [hKron, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  simp_rw [hMatSum, hQ, Matrix.kroneckerMap_apply]
  have hFinal :
      (∑ a : Qubit, ∑ b : Qubit, partialTraceLeftQ ω.matrix a b * ((1 : QMat) b a * Q i j)) =
        (partialTraceLeftQ ω.matrix).trace * Q i j := by
    rw [Matrix.trace, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp [Matrix.diag_apply]
    · intro b _ hba; simp [Matrix.one_apply_ne hba]
    · simp
  rw [hFinal, trace_reducedB_one, one_mul]

/-- **Non-Factored Component-Projector Transport (Partial N1 Discharge — Zero `hEdge`):**
Under full Site-B clock rectangles, EVERY admitted Site-B unitary `g` (whether factored or not)
transports each `H`-component projector `1 ⊗ compProj c` to a pure-mediator Hermitian projector
`1 ⊗ Q` with `Q ∈ L_ℝ(H)`. -/
theorem ctx_siteB_transports_component_projector_of_full_rectangles (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G) (c : GraphComp H hH) :
    ∃ Q : BusMat B, Qᴴ = Q ∧ Q * Q = Q ∧ InStrictB2LReal H Q ∧
      g * ((1 : QMat) ⊗ₖ compProj H hH c) * gᴴ = (1 : QMat) ⊗ₖ Q := by
  have hgUnit : gᴴ * g = 1 := activeUnitary_of_admitted_lift ctx g (Or.inr hg)
  have hgUnit' : g * gᴴ = 1 := mul_eq_one_comm.mp hgUnit
  have hComm : ∀ O : QMat, Commute (O ⊗ₖ (1 : BusMat B))
      (g * ((1 : QMat) ⊗ₖ compProj H hH c) * gᴴ) := by
    intro O
    have hPull : Commute (gᴴ * (O ⊗ₖ (1 : BusMat B)) * g)
        ((1 : QMat) ⊗ₖ compProj H hH c) := by
      ext ⟨u, i⟩ ⟨v, j⟩
      have hL : ((gᴴ * (O ⊗ₖ (1 : BusMat B)) * g) * ((1 : QMat) ⊗ₖ compProj H hH c)) (u, i) (v, j) =
          if j ∈ compSet H hH c then activeHeisenbergBlock g O u v i j else 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single v]
        · rw [Finset.sum_eq_single j]
          · simp [Matrix.kroneckerMap_apply, compProj, diagProj, activeHeisenbergBlock]
          · intro l _ hlj
            simp [Matrix.kroneckerMap_apply, compProj, diagProj, Matrix.diagonal_apply_ne _ hlj]
          · simp
        · intro r _ hrv
          refine Finset.sum_eq_zero fun l _ => ?_
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hrv]
        · simp
      have hR : (((1 : QMat) ⊗ₖ compProj H hH c) * (gᴴ * (O ⊗ₖ (1 : BusMat B)) * g)) (u, i) (v, j) =
          if i ∈ compSet H hH c then activeHeisenbergBlock g O u v i j else 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single u]
        · rw [Finset.sum_eq_single i]
          · simp [Matrix.kroneckerMap_apply, compProj, diagProj, activeHeisenbergBlock]
          · intro l _ hli
            simp [Matrix.kroneckerMap_apply, compProj, diagProj,
              Matrix.diagonal_apply_ne _ (Ne.symm hli)]
          · simp
        · intro r _ hru
          refine Finset.sum_eq_zero fun l _ => ?_
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hru)]
        · simp
      rw [hL, hR]
      by_cases hi : i ∈ compSet H hH c <;> by_cases hj : j ∈ compSet H hH c
      · simp [hi, hj]
      · simp only [hi, hj, ↓reduceIte]
        have hCompNe : compOf H hH i ≠ compOf H hH j := by
          simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
          exact fun h => hj (h.symm.trans hi)
        have hij : i ≠ j := fun h => hCompNe (congrArg (compOf H hH) h)
        exact (ctx_forbidden_entry_zero_of_full_rectangle ctx H hd hk g hg i j hij
          (H_eq_zero_across_comp H hH hCompNe) (hFull _ _) O u v).symm
      · simp only [hi, hj, ↓reduceIte]
        have hCompNe : compOf H hH i ≠ compOf H hH j := by
          simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
          exact fun h => hi (h.trans hj)
        have hij : i ≠ j := fun h => hCompNe (congrArg (compOf H hH) h)
        exact ctx_forbidden_entry_zero_of_full_rectangle ctx H hd hk g hg i j hij
          (H_eq_zero_across_comp H hH hCompNe) (hFull _ _) O u v
      · simp [hi, hj]
    change _ * _ = _ * _
    calc
      (O ⊗ₖ (1 : BusMat B)) * (g * ((1 : QMat) ⊗ₖ compProj H hH c) * gᴴ)
          = g * ((gᴴ * (O ⊗ₖ (1 : BusMat B)) * g) * ((1 : QMat) ⊗ₖ compProj H hH c)) * gᴴ := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc g gᴴ, hgUnit', Matrix.one_mul]
      _ = g * (((1 : QMat) ⊗ₖ compProj H hH c) * (gᴴ * (O ⊗ₖ (1 : BusMat B)) * g)) * gᴴ := by
            rw [hPull.eq]
      _ = (g * ((1 : QMat) ⊗ₖ compProj H hH c) * gᴴ) * (O ⊗ₖ (1 : BusMat B)) := by
            simp only [Matrix.mul_assoc]
            rw [hgUnit', Matrix.mul_one]
  obtain ⟨Q, hQ⟩ := qubit_tensor_commutant_eq_one_kron _ hComm
  have hQ_herm : Qᴴ = Q := by
    have hEq : ((1 : QMat) ⊗ₖ Q)ᴴ = (1 : QMat) ⊗ₖ Q := by
      rw [← hQ, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, compProj, diagProj_conjTranspose, Matrix.mul_assoc]
    ext i j
    have h := congrFun (congrFun hEq (0, i)) (0, j)
    simpa [Matrix.conjTranspose_kronecker, Matrix.kroneckerMap_apply] using h
  have hQ_idem : Q * Q = Q := by
    have hEq : ((1 : QMat) ⊗ₖ (Q * Q)) = (1 : QMat) ⊗ₖ Q := by
      rw [← Matrix.one_mul (1 : QMat), Matrix.mul_kronecker_mul, Matrix.one_mul, ← hQ]
      calc
        g * ((1 : QMat) ⊗ₖ compProj H hH c) * gᴴ *
            (g * ((1 : QMat) ⊗ₖ compProj H hH c) * gᴴ)
            = g * (((1 : QMat) ⊗ₖ compProj H hH c) * (gᴴ * g) *
              ((1 : QMat) ⊗ₖ compProj H hH c)) * gᴴ := by simp only [Matrix.mul_assoc]
        _ = g * ((1 : QMat) ⊗ₖ (compProj H hH c * compProj H hH c)) * gᴴ := by
              rw [hgUnit, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        _ = g * ((1 : QMat) ⊗ₖ compProj H hH c) * gᴴ := by rw [compProj, diagProj_mul_diagProj]
    ext i j
    have h := congrFun (congrFun hEq (0, i)) (0, j)
    simpa [Matrix.kroneckerMap_apply] using h
  have hQ_L : InStrictB2LReal H Q := by
    have hSum : ∑ k ∈ compSet H hH c, compressedEffect ctx.ω.matrix (localLiftB gᴴ) k = Q :=
      sum_compressedEffect_siteB_eq_mediator ctx.ω g (compSet H hH c) Q hQ
    rw [← hSum]
    have hgAdj : localLiftB gᴴ ∈ ctx.G := by
      rw [← HeadlineShadowGQFTExclusion.localLiftB_conjTranspose]
      exact ctx.hG_adj _ hg
    have hTerm : ∀ k : Label B,
        InStrictB2LReal H (compressedEffect ctx.ω.matrix (localLiftB gᴴ) k) :=
      fun k => compressedEffect_in_L_real ctx H hH hd hn hk _ hgAdj k
    choose d r hdr using hTerm
    refine ⟨fun i => ∑ k ∈ compSet H hH c, d k i, ∑ k ∈ compSet H hH c, r k, ?_⟩
    ext i j
    simp only [Matrix.sum_apply, hdr, Matrix.add_apply, Matrix.diagonal_apply,
      Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sum, Finset.sum_add_distrib]
    congr 1
    · by_cases hij : i = j <;> simp [hij]
    · rw [Finset.sum_mul]
  exact ⟨Q, hQ_herm, hQ_idem, hQ_L, hQ⟩

/-! ### Section 2: General Non-Permutation Unitary Block Partition (Closes N2) -/

omit [Nonempty B] in
private theorem column_component_partition_of_nonedge_col (H : BusMat B) (hH : H.IsHermitian)
    (V : BusMat B) (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1)
    (hCol : ∀ k i j : Label B, i ≠ j → H i j = 0 → V i k = 0 ∨ V j k = 0) :
    ∃ φ : Label B → GraphComp H hH,
      (∀ i k : Label B, V i k ≠ 0 → compOf H hH i = φ k) ∧
      (∀ c : GraphComp H hH,
        compProj H hH c * V = V * diagProj (Finset.univ.filter fun k => φ k = c)) ∧
      (∀ c : GraphComp H hH,
        Vᴴ * compProj H hH c * V = diagProj (Finset.univ.filter fun k => φ k = c)) ∧
      (∀ c : GraphComp H hH,
        V * diagProj (Finset.univ.filter fun k => φ k = c) * Vᴴ = compProj H hH c) := by
  have hColNZ (k : Label B) : ∃ i : Label B, V i k ≠ 0 := by
    by_contra hAll
    push_neg at hAll
    have h1 := congrFun (congrFun hV.1 k) k
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hAll] at h1
  choose rep hRep using hColNZ
  let φ : Label B → GraphComp H hH := fun k => compOf H hH (rep k)
  have hSupp (i k : Label B) (hik : V i k ≠ 0) : compOf H hH i = φ k := by
    by_cases heq : i = rep k
    · subst heq; rfl
    · have hEdge : H i (rep k) ≠ 0 := by
        intro hz
        rcases hCol k i (rep k) heq hz with h1 | h2
        · exact hik h1
        · exact hRep k h2
      exact (compOf_eq_iff H hH i (rep k)).mpr (Relation.ReflTransGen.single ⟨heq, hEdge⟩)
  have hIntertwine (c : GraphComp H hH) :
      compProj H hH c * V = V * diagProj (Finset.univ.filter fun k => φ k = c) := by
    ext i k
    simp only [compProj, diagProj, Matrix.diagonal_mul, Matrix.mul_diagonal,
      compSet, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hik : V i k = 0
    · simp [hik]
    · rw [hSupp i k hik]
      by_cases hc : φ k = c <;> simp [hc]
  refine ⟨φ, hSupp, hIntertwine, fun c => ?_, fun c => ?_⟩
  · calc
      Vᴴ * compProj H hH c * V = Vᴴ * (compProj H hH c * V) := by rw [Matrix.mul_assoc]
      _ = Vᴴ * (V * diagProj (Finset.univ.filter fun k => φ k = c)) := by rw [hIntertwine c]
      _ = (Vᴴ * V) * diagProj (Finset.univ.filter fun k => φ k = c) := by rw [← Matrix.mul_assoc]
      _ = diagProj (Finset.univ.filter fun k => φ k = c) := by rw [hV.1, Matrix.one_mul]
  · calc
      V * diagProj (Finset.univ.filter fun k => φ k = c) * Vᴴ
          = (compProj H hH c * V) * Vᴴ := by rw [← hIntertwine c]
      _ = compProj H hH c * (V * Vᴴ) := by rw [Matrix.mul_assoc]
      _ = compProj H hH c := by rw [hV.2, Matrix.mul_one]

omit [Nonempty B] in
/-- **Unitary-Block Non-Cancellation Law:**
If every column `k` of a unitary `V` lands in `φ k` and the sandwiched matrix `V * E * Vᴴ`
vanishes on the block `compSet (φ a) × compSet (φ b)`, then `E a b = 0` with ZERO summation
cancellation possible, even for arbitrary non-permutation `V`. -/
theorem unitary_block_sandwich_zero_imp_entry_zero (H : BusMat B) (hH : H.IsHermitian)
    (V : BusMat B)
    (φ : Label B → GraphComp H hH)
    (hPart : ∀ c : GraphComp H hH,
      Vᴴ * compProj H hH c * V = diagProj (Finset.univ.filter fun k => φ k = c))
    (E : BusMat B) (a b : Label B)
    (hZero : ∀ i j : Label B, compOf H hH i = φ a → compOf H hH j = φ b →
      (V * E * Vᴴ) i j = 0) :
    E a b = 0 := by
  have hSand : compProj H hH (φ a) * (V * E * Vᴴ) * compProj H hH (φ b) = 0 := by
    ext i j
    simp only [compProj, diagProj, Matrix.diagonal_mul, Matrix.mul_diagonal,
      compSet, Finset.mem_filter, Finset.mem_univ, true_and, Matrix.zero_apply]
    by_cases hi : compOf H hH i = φ a
    · by_cases hj : compOf H hH j = φ b
      · simp [hi, hj, hZero i j hi hj]
      · simp [hj]
    · simp [hi]
  have hDiag :
      diagProj (Finset.univ.filter fun k => φ k = φ a) * E *
        diagProj (Finset.univ.filter fun k => φ k = φ b) = 0 := by
    calc
      diagProj (Finset.univ.filter fun k => φ k = φ a) * E *
          diagProj (Finset.univ.filter fun k => φ k = φ b)
          = (Vᴴ * compProj H hH (φ a) * V) * E * (Vᴴ * compProj H hH (φ b) * V) := by
              rw [hPart (φ a), hPart (φ b)]
      _ = Vᴴ * (compProj H hH (φ a) * (V * E * Vᴴ) * compProj H hH (φ b)) * V := by
              simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hSand, Matrix.mul_zero, Matrix.zero_mul]
  have hEntry := congrFun (congrFun hDiag a) b
  simpa [diagProj, Matrix.diagonal_mul, Matrix.mul_diagonal] using hEntry

omit [Nonempty B] in
private theorem perm_of_edge_const_column_map (H : BusMat B) (hH : H.IsHermitian)
    (V : BusMat B) (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1)
    (φ : Label B → GraphComp H hH)
    (hSupp : ∀ i k : Label B, V i k ≠ 0 → compOf H hH i = φ k)
    (hEdge : ∀ a b : Label B, H a b ≠ 0 → φ a = φ b) :
    ∃ π : Equiv.Perm (GraphComp H hH),
      ∀ i k : Label B, compOf H hH i ≠ π (compOf H hH k) → V i k = 0 := by
  have hReach (a b : Label B) (h : graphReach H a b) : φ a = φ b := by
    induction h with
    | refl => rfl
    | tail _ hStep ih => exact ih.trans (hEdge _ _ hStep.2)
  let f : GraphComp H hH → GraphComp H hH := Quotient.lift φ hReach
  have hSurj : Function.Surjective f := by
    intro c
    obtain ⟨i, hi⟩ := compSet_nonempty H hH c
    have hci : compOf H hH i = c := (Finset.mem_filter.mp hi).2
    have hRowNZ : ∃ k : Label B, V i k ≠ 0 := by
      by_contra hAll
      push_neg at hAll
      have h1 := congrFun (congrFun hV.2 i) i
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hAll] at h1
    obtain ⟨k, hik⟩ := hRowNZ
    refine ⟨compOf H hH k, ?_⟩
    change φ k = c
    exact (hSupp i k hik).symm.trans hci
  have hBij : Function.Bijective f := ⟨Finite.injective_iff_surjective.mpr hSurj, hSurj⟩
  refine ⟨Equiv.ofBijective f hBij, fun i k hne => ?_⟩
  by_contra hik
  apply hne
  exact hSupp i k hik

/-- **General Non-Permutation Unitary Block Partition (Closes N2):**
Every factored admitted Site-B unitary `g = (1 ⊗ V) * diagControlledA U` (with arbitrary
non-permutation `V` and arbitrary controls `U`) induces an exact column-component map `φ`
and unitary block-partition `Vᴴ * compProj c * V = diagProj (S c)`. Moreover, `φ` is constant
on `H`-edges iff `localLiftB g` permutes `GraphComp H hH`. -/
theorem ctx_factored_siteB_column_component_partition (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (V : BusMat B) (U : Label B → QMat)
    (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1)
    (hU : ∀ k, (U k)ᴴ * U k = 1)
    (hg : localLiftB (((1 : QMat) ⊗ₖ V) * diagControlledA U) ∈ ctx.G) :
    ∃ φ : Label B → GraphComp H hH,
      (∀ i k : Label B, V i k ≠ 0 → compOf H hH i = φ k) ∧
      (∀ c : GraphComp H hH,
        Vᴴ * compProj H hH c * V = diagProj (Finset.univ.filter fun k => φ k = c)) ∧
      ((∀ a b : Label B, H a b ≠ 0 → φ a = φ b) →
        ∃ π : Equiv.Perm (GraphComp H hH), ∀ p q : Whole (Label B),
          compOf H hH p.2 ≠ π (compOf H hH q.2) →
            localLiftB (((1 : QMat) ⊗ₖ V) * diagControlledA U) p q = 0) := by
  have hgAdj : localLiftB ((((1 : QMat) ⊗ₖ V) * diagControlledA U)ᴴ) ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftB_conjTranspose]
    exact ctx.hG_adj _ hg
  have hCol : ∀ k i j : Label B, i ≠ j → H i j = 0 → V i k = 0 ∨ V j k = 0 :=
    fun k i j hij he =>
      ctx_factored_siteB_adjoint_nonedge_column ctx H hH hk V U hU hgAdj k i j hij he
  obtain ⟨φ, hSupp, _, hPart, _⟩ := column_component_partition_of_nonedge_col H hH V hV hCol
  refine ⟨φ, hSupp, hPart, fun hEdge => ?_⟩
  obtain ⟨π, hπ⟩ := perm_of_edge_const_column_map H hH V hV φ hSupp hEdge
  refine ⟨π, fun ⟨⟨a, b⟩, i⟩ ⟨⟨c, d⟩, j⟩ hne => ?_⟩
  simp [HeadlineShadowGQFTExclusion.localLiftB_apply, diagFactor_apply, hπ i j hne]

/-! ### Section 3: Pure-Mediator & Phase-Controlled Automorphism via `ctx.T` (Bypasses N3 & N4) -/

omit [Nonempty B] in
private theorem compressedEffect_mul_mediator (ω : Matter) (W : Gate B) (V : BusMat B)
    (k : Label B) :
    compressedEffect ω (W * ((1 : Matter) ⊗ₖ V)) k = Vᴴ * compressedEffect ω W k * V := by
  let P := Wᴴ * ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) * W
  have hProd : (W * ((1 : Matter) ⊗ₖ V))ᴴ * ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) *
      (W * ((1 : Matter) ⊗ₖ V)) = ((1 : Matter) ⊗ₖ Vᴴ) * P * ((1 : Matter) ⊗ₖ V) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    simp only [P, Matrix.mul_assoc]
  ext i j
  change (∑ p : Path, ∑ q : Path, ω p q *
    ((W * ((1 : Matter) ⊗ₖ V))ᴴ * ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) *
      (W * ((1 : Matter) ⊗ₖ V))) (q, i) (p, j)) = _
  rw [hProd]
  have hMid (p q : Path) :
      (((1 : Matter) ⊗ₖ Vᴴ) * P * ((1 : Matter) ⊗ₖ V)) (q, i) (p, j) =
        ∑ x : Label B, ∑ y : Label B, Vᴴ i x * P (q, x) (p, y) * V y j := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single p]
    · have hL (y : Label B) :
          (((1 : Matter) ⊗ₖ Vᴴ) * P) (q, i) (p, y) = ∑ x : Label B, Vᴴ i x * P (q, x) (p, y) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single q]
        · refine Finset.sum_congr rfl fun x _ => ?_
          simp [Matrix.kroneckerMap_apply]
        · intro r _ hrq
          refine Finset.sum_eq_zero fun x _ => ?_
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hrq)]
        · simp
      simp_rw [hL, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
    · intro r _ hrp
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hrp]
    · simp
  simp_rw [hMid]
  have hRHS :
      (Vᴴ * compressedEffect ω W k * V) i j =
        ∑ x : Label B, ∑ y : Label B, Vᴴ i x * (compressedEffect ω W k x y) * V y j := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hRHS]
  simp only [compressedEffect, P]
  simp_rw [Finset.mul_sum]
  conv_lhs =>
    arg 2; ext p
    rw [Finset.sum_comm (s := (Finset.univ : Finset Path)) (t := (Finset.univ : Finset (Label B)))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset Path)) (t := (Finset.univ : Finset (Label B)))]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_lhs =>
    arg 2; ext p
    rw [Finset.sum_comm (s := (Finset.univ : Finset Path)) (t := (Finset.univ : Finset (Label B)))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset Path)) (t := (Finset.univ : Finset (Label B)))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => by ring

omit [Nonempty B] in
private theorem compressedEffect_one_kron (ω : Density Path) (W : BusMat B) (k i j : Label B) :
    compressedEffect ω.matrix ((1 : Matter) ⊗ₖ Wᴴ) k i j = W i k * star (W j k) := by
  have h1 : (1 : Matter) ⊗ₖ Wᴴ = (1 : Gate B) * ((1 : Matter) ⊗ₖ Wᴴ) := by rw [Matrix.one_mul]
  rw [h1, compressedEffect_mul_mediator, Matrix.conjTranspose_conjTranspose]
  have hId : compressedEffect ω.matrix (1 : Gate B) k = Matrix.single k k (1 : ℂ) := by
    ext x y
    simp only [compressedEffect, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
      Matrix.kroneckerMap_apply, Matrix.single_apply]
    by_cases hxy : k = x ∧ k = y
    · rcases hxy with ⟨rfl, rfl⟩
      have hTr : (∑ p : Path, ∑ q : Path, ω.matrix p q * (1 : Matter) q p) = 1 := by
        rw [← ω.trace_one, Matrix.trace]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single p]
        · simp [Matrix.diag_apply]
        · intro q _ hqp; simp [Matrix.one_apply_ne hqp]
        · simp
      simpa using hTr
    · simp [hxy]
  rw [hId]
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single k]
  · rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · simp [Matrix.conjTranspose_apply]
    · intro x _ hxk; simp [Ne.symm hxk]
    · simp
  · intro y _ hyk
    have hZ : (W * Matrix.single k k (1 : ℂ)) i y = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      simp [Ne.symm hyk]
    rw [hZ, zero_mul]
  · simp

/-- **Pure-Mediator Component Automorphism (Bypasses N3 & N4 Completely):**
In any strict `QuantumContext B` (with ZERO clock-rank, ZERO `hEdge`, and ZERO edge-realization
hypotheses), EVERY admitted pure-mediator unitary `(1 : Matter) ⊗ₖ W ∈ ctx.G` permutes the
connected components `GraphComp H hH`. The proof multiplies `ctx.T` directly by `1 ⊗ Wᴴ` and
applies the unitary-block non-cancellation law. -/
theorem ctx_pure_mediator_routes_components (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (W : BusMat B) (hW : Wᴴ * W = 1 ∧ W * Wᴴ = 1)
    (hMem : (1 : Matter) ⊗ₖ W ∈ ctx.G) :
    ∃ π : Equiv.Perm (GraphComp H hH), ∀ p q : Whole (Label B),
      compOf H hH p.2 ≠ π (compOf H hH q.2) → ((1 : Matter) ⊗ₖ W) p q = 0 := by
  have hAdj : (1 : Matter) ⊗ₖ Wᴴ ∈ ctx.G := by
    have h := ctx.hG_adj _ hMem
    rwa [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] at h
  have hCol : ∀ k i j : Label B, i ≠ j → H i j = 0 → W i k = 0 ∨ W j k = 0 := by
    intro k i j hij he
    have hAnn := (ctx_strict_nonedge_unit_ann ctx H hH hk i j hij he).2.2 _ hAdj |>.2 k
    rw [compressedEffect_one_kron ctx.ω W k i j] at hAnn
    exact (mul_eq_zero.mp hAnn).imp id star_eq_zero.mp
  obtain ⟨φ, hSupp, _, hPart, _⟩ := column_component_partition_of_nonedge_col H hH W hW hCol
  have hEdge : ∀ a b : Label B, H a b ≠ 0 → φ a = φ b := by
    intro a b hab
    by_contra hne
    have hTW : ctx.T * ((1 : Matter) ⊗ₖ Wᴴ) ∈ ctx.G := ctx.hG_mul _ ctx.hT_mem _ hAdj
    apply strict_phase_not_diagonal ctx H hd hn hk
    apply ctx_strict_isDiagonalB1_of_edge_coeff_zero ctx H hH hd hk a b hab
    intro k
    apply unitary_block_sandwich_zero_imp_entry_zero H hH W φ hPart
      (compressedEffect ctx.ω.matrix ctx.T k) a b
    intro i j hi hj
    have hCompNe : compOf H hH i ≠ compOf H hH j := fun h => hne (hi.symm.trans (h.trans hj))
    have hij : i ≠ j := fun h => hCompNe (congrArg (compOf H hH) h)
    have hAnn := (ctx_strict_nonedge_unit_ann ctx H hH hk i j hij
      (H_eq_zero_across_comp H hH hCompNe)).2.2 _ hTW |>.2 k
    rwa [compressedEffect_mul_mediator, Matrix.conjTranspose_conjTranspose] at hAnn
  obtain ⟨π, hπ⟩ := perm_of_edge_const_column_map H hH W hW φ hSupp hEdge
  refine ⟨π, fun ⟨p, i⟩ ⟨q, j⟩ hne => ?_⟩
  simp [Matrix.kroneckerMap_apply, hπ i j hne]

omit [Nonempty B] in
private theorem phase_factored_liftA_eq (V : BusMat B) (lam : Label B → ℂ) :
    localLiftA (((1 : QMat) ⊗ₖ V) * diagControlledA (fun i => lam i • 1)) =
      (1 : Matter) ⊗ₖ (V * Matrix.diagonal lam) := by
  ext ⟨⟨a, b⟩, i⟩ ⟨⟨c, d⟩, j⟩
  by_cases hb : b = d
  · subst hb
    by_cases ha : a = c
    · subst ha
      simp [HeadlineShadowGQFTExclusion.localLiftA_apply, diagFactor_apply,
        Matrix.kroneckerMap_apply, Matrix.mul_diagonal]
    · simp [HeadlineShadowGQFTExclusion.localLiftA_apply, diagFactor_apply,
        Matrix.kroneckerMap_apply, ha]
  · simp [HeadlineShadowGQFTExclusion.localLiftA_apply, Matrix.kroneckerMap_apply, hb]

omit [Nonempty B] in
private theorem phase_factored_liftB_eq (V : BusMat B) (lam : Label B → ℂ) :
    localLiftB (((1 : QMat) ⊗ₖ V) * diagControlledA (fun i => lam i • 1)) =
      (1 : Matter) ⊗ₖ (V * Matrix.diagonal lam) := by
  ext ⟨⟨a, b⟩, i⟩ ⟨⟨c, d⟩, j⟩
  by_cases ha : a = c
  · subst ha
    by_cases hb : b = d
    · subst hb
      simp [HeadlineShadowGQFTExclusion.localLiftB_apply, diagFactor_apply,
        Matrix.kroneckerMap_apply, Matrix.mul_diagonal]
    · simp [HeadlineShadowGQFTExclusion.localLiftB_apply, diagFactor_apply,
        Matrix.kroneckerMap_apply, hb]
  · simp [HeadlineShadowGQFTExclusion.localLiftB_apply, Matrix.kroneckerMap_apply, ha]

/-- **Unconditional Return for Phase-Factored Words on Both Sites (Zero N3, Zero N4):**
Any two-site word whose letters (on both sites) are phase-controlled factored gates
`((1 : QMat) ⊗ₖ V) * diagControlledA (fun i => lam i • 1)` with arbitrary non-permutation `V`
cannot realize a strict no-cross phase `H`. -/
theorem ctx_no_strict_nocross_of_phase_factored_word (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (word : List (LocalLetter B)) (hw : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : ctx.T = localCircuit word)
    (hPhase : ∀ l ∈ word, ∃ (V : BusMat B) (lam : Label B → ℂ),
      (Vᴴ * V = 1 ∧ V * Vᴴ = 1) ∧ (∀ i, star (lam i) * lam i = 1) ∧
      (l = LocalLetter.siteA (((1 : QMat) ⊗ₖ V) * diagControlledA (fun i => lam i • 1)) ∨
       l = LocalLetter.siteB (((1 : QMat) ⊗ₖ V) * diagControlledA (fun i => lam i • 1)))) :
    False := by
  apply ctx_no_strict_nocross_of_component_block_word ctx H hH hd hn hk hCross word hT
  intro l hl
  obtain ⟨V, lam, hV, hlam, hForm⟩ := hPhase l hl
  let W : BusMat B := V * Matrix.diagonal lam
  have hW : Wᴴ * W = 1 ∧ W * Wᴴ = 1 := by
    have hD : (Matrix.diagonal lam)ᴴ * Matrix.diagonal lam = 1 := by
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij; simpa using hlam i
      · simp [hij]
    have hD' : Matrix.diagonal lam * (Matrix.diagonal lam)ᴴ = 1 := mul_eq_one_comm.mp hD
    constructor
    · calc
        Wᴴ * W = (Matrix.diagonal lam)ᴴ * (Vᴴ * V) * Matrix.diagonal lam := by
          simp only [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hV.1, Matrix.mul_one, hD]
    · calc
        W * Wᴴ = V * (Matrix.diagonal lam * (Matrix.diagonal lam)ᴴ) * Vᴴ := by
          simp only [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hD', Matrix.mul_one, hV.2]
  have hToMat : l.toMatrix = (1 : Matter) ⊗ₖ W := by
    rcases hForm with rfl | rfl
    · exact phase_factored_liftA_eq V lam
    · exact phase_factored_liftB_eq V lam
  have hMem : (1 : Matter) ⊗ₖ W ∈ ctx.G := hToMat ▸ hw l hl
  obtain ⟨π, hπ⟩ := ctx_pure_mediator_routes_components ctx H hH hd hn hk W hW hMem
  exact ⟨π, fun p q hne => hToMat.symm ▸ hπ p q hne⟩

/-- Native threshold exclusion for strict no-cross phase-factored two-site words. -/
theorem quantum_strict_b2_r2_iggi_nocross_not_gie_of_phase_factored_word
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (word : List (LocalLetter B)) (hw : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : ctx.T = localCircuit word)
    (hPhase : ∀ l ∈ word, ∃ (V : BusMat B) (lam : Label B → ℂ),
      (Vᴴ * V = 1 ∧ V * Vᴴ = 1) ∧ (∀ i, star (lam i) * lam i = 1) ∧
      (l = LocalLetter.siteA (((1 : QMat) ⊗ₖ V) * diagControlledA (fun i => lam i • 1)) ∨
       l = LocalLetter.siteB (((1 : QMat) ⊗ₖ V) * diagControlledA (fun i => lam i • 1)))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (ctx_no_strict_nocross_of_phase_factored_word ctx H hH hd hn hk hCross word hw hT hPhase).elim

/-! ### Section 4: General Distinct-Control Site-B Conjugation Coupling Automorphism -/

/-- A factored Site-B 2-label edge coupler on `{a, b}` with arbitrary controls `U_M` (for example,
any Givens rotation on `(a, b)` decorated by arbitrary per-label qubit unitaries). -/
def IsTwoLabelEdgeCoupler (M : SiteGate B) (a b : Label B) : Prop :=
  ∃ (W : BusMat B) (U_M : Label B → QMat),
    (Wᴴ * W = 1 ∧ W * Wᴴ = 1) ∧
    (∀ k, (U_M k)ᴴ * U_M k = 1 ∧ U_M k * (U_M k)ᴴ = 1) ∧
    M = ((1 : QMat) ⊗ₖ W) * diagControlledA U_M ∧
    W a a ≠ 0 ∧ W a b ≠ 0 ∧ W b a ≠ 0 ∧
    (∀ k : Label B, k ≠ a → k ≠ b → W k a = 0 ∨ W k b = 0)

omit [Nonempty B] in
private theorem activeHeisenberg_conjugation_sandwich (V : BusMat B) (U : Label B → QMat)
    (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1) (M : SiteGate B) (O : QMat) (u v : Qubit) :
    let g := ((1 : QMat) ⊗ₖ V) * diagControlledA U
    let D := diagControlledA U
    let K := D * Mᴴ * diagControlledA (fun k => (U k)ᴴ * O * U k) * M * Dᴴ
    let E : BusMat B := fun x y => K (u, x) (v, y)
    (fun i j => activeHeisenbergBlock (g * M * gᴴ) O u v i j) = V * E * Vᴴ := by
  intro g D K E
  have hgH : gᴴ = Dᴴ * ((1 : QMat) ⊗ₖ Vᴴ) := by
    simp only [g, D, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one]
  have hMid : gᴴ * (O ⊗ₖ (1 : BusMat B)) * g = diagControlledA (fun k => (U k)ᴴ * O * U k) := by
    rw [hgH]
    calc
      Dᴴ * ((1 : QMat) ⊗ₖ Vᴴ) * (O ⊗ₖ (1 : BusMat B)) * (((1 : QMat) ⊗ₖ V) * D)
          = Dᴴ * ((((1 : QMat) ⊗ₖ Vᴴ) * (O ⊗ₖ (1 : BusMat B))) * ((1 : QMat) ⊗ₖ V)) * D := by
              simp only [Matrix.mul_assoc]
      _ = Dᴴ * (O ⊗ₖ (1 : BusMat B)) * D := by
              rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
                Matrix.mul_one, Matrix.mul_one, hV.1]
      _ = diagControlledA (fun k => (U k)ᴴ * O * U k) := by
              simp only [D, diagControlledA_conjTranspose, diagControlledA_conj_kron_one]
  have hConj : (g * M * gᴴ)ᴴ * (O ⊗ₖ (1 : BusMat B)) * (g * M * gᴴ) =
      ((1 : QMat) ⊗ₖ V) * K * ((1 : QMat) ⊗ₖ Vᴴ) := by
    calc
      (g * M * gᴴ)ᴴ * (O ⊗ₖ (1 : BusMat B)) * (g * M * gᴴ)
          = g * Mᴴ * (gᴴ * (O ⊗ₖ (1 : BusMat B)) * g) * M * gᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                Matrix.mul_assoc]
      _ = ((1 : QMat) ⊗ₖ V) * K * ((1 : QMat) ⊗ₖ Vᴴ) := by
              rw [hMid, hgH]
              simp only [g, D, K, Matrix.mul_assoc]
  ext i j
  change ((g * M * gᴴ)ᴴ * (O ⊗ₖ (1 : BusMat B)) * (g * M * gᴴ)) (u, i) (v, j) = _
  rw [hConj]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single v]
  · have hL (y : Label B) :
        (((1 : QMat) ⊗ₖ V) * K) (u, i) (v, y) = ∑ x : Label B, V i x * K (u, x) (v, y) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single u]
      · refine Finset.sum_congr rfl fun x _ => ?_
        simp [Matrix.kroneckerMap_apply]
      · intro r _ hru
        refine Finset.sum_eq_zero fun x _ => ?_
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hru)]
      · simp
    simp_rw [hL, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rfl
  · intro r _ hrv
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hrv]
  · simp

omit [Nonempty B] in
private theorem diag_sandwich_core_block (U : Label B → QMat)
    (W : BusMat B) (U_M : Label B → QMat) (O : QMat) (a b : Label B) :
    let D := diagControlledA U
    let M := ((1 : QMat) ⊗ₖ W) * diagControlledA U_M
    let K := D * Mᴴ * diagControlledA (fun k => (U k)ᴴ * O * U k) * M * Dᴴ
    (fun u v : Qubit => K (u, a) (v, b)) =
      U a * (U_M a)ᴴ *
        (∑ k : Label B, (star (W k a) * W k b) • ((U k)ᴴ * O * U k)) *
        U_M b * (U b)ᴴ := by
  intro D M K
  ext u v
  -- Compute K (u, a) (v, b) directly by expanding the diagonal blocks!
  have hM (r s : Qubit) (x y : Label B) : M (r, x) (s, y) = W x y * U_M y r s :=
    diagFactor_apply W U_M r s x y
  have hMH (r s : Qubit) (x y : Label B) : Mᴴ (r, x) (s, y) = star (W y x) * (U_M x)ᴴ r s := by
    rw [Matrix.conjTranspose_apply, hM, star_mul', Matrix.conjTranspose_apply]
  have hCenter (r s : Qubit) :
      (Mᴴ * diagControlledA (fun k => (U k)ᴴ * O * U k) * M) (r, a) (s, b) =
        ((U_M a)ᴴ * (∑ k : Label B, (star (W k a) * W k b) • ((U k)ᴴ * O * U k)) * U_M b) r s := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hLeft (q : Qubit) (k : Label B) :
        (Mᴴ * diagControlledA (fun l => (U l)ᴴ * O * U l)) (r, a) (q, k) =
          star (W k a) * ((U_M a)ᴴ * ((U k)ᴴ * O * U k)) r q := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp_rw [hMH]
      have hInner (p : Qubit) :
          ∑ l : Label B, (star (W l a) * (U_M a)ᴴ r p) *
              diagControlledA (fun x => (U x)ᴴ * O * U x) (p, l) (q, k) =
            star (W k a) * ((U_M a)ᴴ r p * ((U k)ᴴ * O * U k) p q) := by
        rw [Finset.sum_eq_single k]
        · simp [diagControlledA, mul_assoc]
        · intro l _ hlk; simp [diagControlledA, hlk]
        · simp
      simp_rw [hInner, ← Finset.mul_sum, Matrix.mul_apply]
    simp_rw [hLeft, hM]
    have hRhs :
        ((U_M a)ᴴ * (∑ k : Label B, (star (W k a) * W k b) • ((U k)ᴴ * O * U k)) * U_M b) r s =
          ∑ k : Label B, ∑ q : Qubit,
            (star (W k a) * ((U_M a)ᴴ * ((U k)ᴴ * O * U k)) r q) * (W k b * U_M b q s) := by
      rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ =>
        Finset.sum_congr rfl fun x1 _ =>
          Finset.sum_congr rfl fun x2 _ =>
            Finset.sum_congr rfl fun x3 _ => by ring
    rw [hRhs, Finset.sum_comm]
  -- Now sandwich with D and Dᴴ on the outside!
  have hK : K = D * (Mᴴ * diagControlledA (fun k => (U k)ᴴ * O * U k) * M) * Dᴴ := by
    simp only [K, Matrix.mul_assoc]
  rw [hK, Matrix.mul_apply, Fintype.sum_prod_type]
  have hDH (p q : Qubit) (x y : Label B) :
      Dᴴ (p, x) (q, y) = if x = y then (U y)ᴴ p q else 0 := by
    change (diagControlledA U)ᴴ (p, x) (q, y) = _
    rw [diagControlledA_conjTranspose]
    simp only [diagControlledA]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]
  have hRight (s : Qubit) :
      ∑ y : Label B, (D * (Mᴴ * diagControlledA (fun k => (U k)ᴴ * O * U k) * M)) (u, a) (s, y) *
          Dᴴ (s, y) (v, b) =
        (D * (Mᴴ * diagControlledA (fun k => (U k)ᴴ * O * U k) * M)) (u, a) (s, b) *
          (U b)ᴴ s v := by
    rw [Finset.sum_eq_single b]
    · rw [hDH]; simp
    · intro y _ hyb; rw [hDH]; simp [hyb]
    · simp
  simp_rw [hRight]
  have hLeft2 (s : Qubit) :
      (D * (Mᴴ * diagControlledA (fun k => (U k)ᴴ * O * U k) * M)) (u, a) (s, b) =
        ∑ r : Qubit, U a u r *
          (Mᴴ * diagControlledA (fun k => (U k)ᴴ * O * U k) * M) (r, a) (s, b) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single a]
    · simp [D, diagControlledA]
    · intro x _ hxa; simp [D, diagControlledA, Ne.symm hxa]
    · simp
  simp_rw [hLeft2, hCenter]
  let S : QMat := (U_M a)ᴴ * (∑ k : Label B, (star (W k a) * W k b) • ((U k)ᴴ * O * U k)) * U_M b
  have hAssoc :
      U a * (U_M a)ᴴ * (∑ k : Label B, (star (W k a) * W k b) • ((U k)ᴴ * O * U k)) *
        U_M b * (U b)ᴴ = U a * S * (U b)ᴴ := by
    simp only [S, Matrix.mul_assoc]
  rw [hAssoc]
  change (∑ s : Qubit, (∑ r : Qubit, U a u r * S r s) * (U b)ᴴ s v) = (U a * S * (U b)ᴴ) u v
  simp only [Matrix.mul_apply]

omit [Nonempty B] in
private theorem compressedEffect_adjoint_product_sandwich (ω : Density Path)
    (V : BusMat B) (U : Label B → QMat)
    (W : BusMat B) (U_M : Label B → QMat)
    (hUM : ∀ k, U_M k * (U_M k)ᴴ = 1) (k : Label B) :
    let g := ((1 : QMat) ⊗ₖ V) * diagControlledA U
    let M := ((1 : QMat) ⊗ₖ W) * diagControlledA U_M
    let F : BusMat B := fun x y =>
      (W x k * star (W y k)) * (partialTraceLeftQ ω.matrix * (U x * (U y)ᴴ)).trace
    compressedEffect ω.matrix (localLiftB (Mᴴ * gᴴ)) k = V * F * Vᴴ := by
  intro g M F
  ext i j
  rw [siteB_population_entry]
  -- Simplify `(Mᴴ * gᴴ) (r, k) (b, i)` via `star ((g * M) (b, i) (r, k))`!
  have hGM (b r : Qubit) (x : Label B) :
      (g * M) (b, x) (r, k) = ∑ y : Label B, V x y * W y k * (U y * U_M k) b r := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp_rw [g, M, diagFactor_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring
  have hInner (a b : Qubit) :
      (∑ r : Qubit, star ((Mᴴ * gᴴ) (r, k) (b, i)) * (Mᴴ * gᴴ) (r, k) (a, j)) =
        ∑ x : Label B, ∑ y : Label B,
          V i x * (W x k * star (W y k) * (U x * (U y)ᴴ) b a) * Vᴴ y j := by
    have hAdjEntry (q r : Qubit) (l : Label B) :
        (Mᴴ * gᴴ) (r, k) (q, l) = star ((g * M) (q, l) (r, k)) := by
      have h := congrFun (congrFun (Matrix.conjTranspose_mul g M).symm (r, k)) (q, l)
      simpa [Matrix.conjTranspose_apply] using h
    simp_rw [hAdjEntry, star_star, hGM, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext x
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hQubitSum :
        (∑ r : Qubit, (U x * U_M k) b r * star ((U y * U_M k) a r)) = (U x * (U y)ᴴ) b a := by
      have hEq : (U x * U_M k) * (U y * U_M k)ᴴ = U x * (U y)ᴴ := by
        calc
          (U x * U_M k) * (U y * U_M k)ᴴ = U x * (U_M k * (U_M k)ᴴ) * (U y)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = U x * (U y)ᴴ := by rw [hUM k, Matrix.mul_one]
      have h := congrFun (congrFun hEq b) a
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
    calc
      (∑ r : Qubit, V i x * W x k * (U x * U_M k) b r *
          (star (V j y) * star (W y k) * star ((U y * U_M k) a r)))
          = V i x * (W x k * star (W y k)) * Vᴴ y j *
              (∑ r : Qubit, (U x * U_M k) b r * star ((U y * U_M k) a r)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by
              simp only [Matrix.conjTranspose_apply]; ring
      _ = V i x * (W x k * star (W y k) * (U x * (U y)ᴴ) b a) * Vᴴ y j := by
            rw [hQubitSum]; ring
  simp_rw [hInner]
  have hRHS : (V * F * Vᴴ) i j = ∑ x : Label B, ∑ y : Label B, V i x * F x y * Vᴴ y j := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hRHS]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset Qubit)) (t := (Finset.univ : Finset Qubit))]
  conv_lhs =>
    arg 2; ext b
    rw [Finset.sum_comm (s := (Finset.univ : Finset Qubit)) (t := (Finset.univ : Finset (Label B)))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset Qubit)) (t := (Finset.univ : Finset (Label B)))]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_lhs =>
    arg 2; ext b
    rw [Finset.sum_comm (s := (Finset.univ : Finset Qubit)) (t := (Finset.univ : Finset (Label B)))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset Qubit)) (t := (Finset.univ : Finset (Label B)))]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [F, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset Qubit)) (t := (Finset.univ : Finset Qubit))]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun t _ => by ring

/-- **Conjugate Coupling Automorphism (Core Law of
`ROUTE-B2-R2-IGGI-NOCROSS-CONJUGATE-COUPLING-AUTOMORPHISM`):**
Under full Site-B clock rectangles (`hFull`), for ANY factored admitted Site-B unitary
`g = ((1 : QMat) ⊗ₖ V) * diagControlledA U` (with arbitrary non-permutation `V` and arbitrary
distinct controls `U`), if every `H`-edge `(a, b)` admits a Site-B 2-label edge coupler `M`
(with completely arbitrary controls `U_M`), then `localLiftB g` permutes the connected components
`GraphComp H hH` (killing the `1↔2` swap and every component-splitting unitary). -/
theorem ctx_nocross_conjugate_coupling_automorphism (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (V : BusMat B) (U : Label B → QMat)
    (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1)
    (hU : ∀ k, (U k)ᴴ * U k = 1 ∧ U k * (U k)ᴴ = 1)
    (hg : localLiftB (((1 : QMat) ⊗ₖ V) * diagControlledA U) ∈ ctx.G)
    (hCouplers : ∀ a b : Label B, H a b ≠ 0 →
      ∃ M : SiteGate B, localLiftB M ∈ ctx.G ∧ IsTwoLabelEdgeCoupler M a b) :
    ∃ π : Equiv.Perm (GraphComp H hH), ∀ p q : Whole (Label B),
      compOf H hH p.2 ≠ π (compOf H hH q.2) →
        localLiftB (((1 : QMat) ⊗ₖ V) * diagControlledA U) p q = 0 := by
  let g := ((1 : QMat) ⊗ₖ V) * diagControlledA U
  obtain ⟨φ, _, hPart, hToPerm⟩ :=
    ctx_factored_siteB_column_component_partition ctx H hH hk V U hV (fun k => (hU k).1) hg
  apply hToPerm
  intro a b hab
  by_contra hne
  have hab_ne : a ≠ b := fun h => hab (h ▸ hd b)
  obtain ⟨M, hM_mem, W, U_M, hW, hUM, rfl, hWaa, hWab, hWba, hW2⟩ := hCouplers a b hab
  have hgAdj : localLiftB gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftB_conjTranspose]
    exact ctx.hG_adj _ hg
  have hConjMem : localLiftB (g * (((1 : QMat) ⊗ₖ W) * diagControlledA U_M) * gᴴ) ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftB_mul, ← HeadlineShadowGQFTExclusion.localLiftB_mul]
    exact ctx.hG_mul _ (ctx.hG_mul _ hg _ hM_mem) _ hgAdj
  -- Step 1: Heisenberg conjugation `g * M * gᴴ` forces `U a = lam • U b` (`lam ≠ 0`)!
  have hConjEq : ∀ O : QMat, (U a)ᴴ * O * U a = (U b)ᴴ * O * U b := by
    intro O
    let D := diagControlledA U
    let M0 := ((1 : QMat) ⊗ₖ W) * diagControlledA U_M
    let K := D * M0ᴴ * diagControlledA (fun k => (U k)ᴴ * O * U k) * M0 * Dᴴ
    have hK0 : (fun u v : Qubit => K (u, a) (v, b)) = 0 := by
      ext u v
      apply unitary_block_sandwich_zero_imp_entry_zero H hH V φ hPart
        (fun x y => K (u, x) (v, y)) a b
      intro i j hi hj
      have hCompNe : compOf H hH i ≠ compOf H hH j := fun h => hne (hi.symm.trans (h.trans hj))
      have hij : i ≠ j := fun h => hCompNe (congrArg (compOf H hH) h)
      have hSand := congrFun (congrFun
        (activeHeisenberg_conjugation_sandwich V U hV M0 O u v) i) j
      rw [← hSand]
      exact ctx_forbidden_entry_zero_of_full_rectangle ctx H hd hk
        (g * M0 * gᴴ) hConjMem i j hij (H_eq_zero_across_comp H hH hCompNe) (hFull _ _) O u v
    rw [diag_sandwich_core_block U W U_M O a b] at hK0
    have hSum0 : (∑ k : Label B, (star (W k a) * W k b) • ((U k)ᴴ * O * U k)) = 0 := by
      have h1 := congrArg (fun X : QMat => U_M a * (U a)ᴴ * X * U b * (U_M b)ᴴ) hK0
      dsimp only at h1
      rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul] at h1
      calc
        (∑ k : Label B, (star (W k a) * W k b) • ((U k)ᴴ * O * U k))
            = (U_M a * ((U a)ᴴ * U a) * (U_M a)ᴴ) *
                (∑ k : Label B, (star (W k a) * W k b) • ((U k)ᴴ * O * U k)) *
                (U_M b * ((U b)ᴴ * U b) * (U_M b)ᴴ) := by
              rw [(hU a).1, (hU b).1, Matrix.mul_one, Matrix.mul_one, (hUM a).2, (hUM b).2,
                Matrix.one_mul, Matrix.mul_one]
        _ = U_M a * (U a)ᴴ *
              (U a * (U_M a)ᴴ *
                (∑ k : Label B, (star (W k a) * W k b) • ((U k)ᴴ * O * U k)) *
                U_M b * (U b)ᴴ) *
              U b * (U_M b)ᴴ := by simp only [Matrix.mul_assoc]
        _ = 0 := h1
    have hTwoTerm :
        (star (W a a) * W a b) • ((U a)ᴴ * O * U a) +
          (star (W b a) * W b b) • ((U b)ᴴ * O * U b) = 0 := by
      have hColSum :
          (∑ k : Label B, (star (W k a) * W k b) • ((U k)ᴴ * O * U k)) =
            (star (W a a) * W a b) • ((U a)ᴴ * O * U a) +
              (star (W b a) * W b b) • ((U b)ᴴ * O * U b) := by
        rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Label B)))]
        · rw [Finset.sum_pair hab_ne]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          rcases hW2 k hk.1 hk.2 with h1 | h2
          · simp [h1]
          · simp [h2]
      rwa [← hColSum]
    have hOrth : star (W a a) * W a b + star (W b a) * W b b = 0 := by
      have h1 := congrFun (congrFun hW.1 a) b
      rw [Matrix.one_apply_ne hab_ne, Matrix.mul_apply] at h1
      have hRed : (∑ k : Label B, Wᴴ a k * W k b) =
          star (W a a) * W a b + star (W b a) * W b b := by
        rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Label B)))]
        · rw [Finset.sum_pair hab_ne]
          simp [Matrix.conjTranspose_apply]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          rcases hW2 k hk.1 hk.2 with h1 | h2
          · simp [Matrix.conjTranspose_apply, h1]
          · simp [Matrix.conjTranspose_apply, h2]
      exact hRed.symm.trans h1
    have hNeg : star (W b a) * W b b = -(star (W a a) * W a b) := eq_neg_of_add_eq_zero_right hOrth
    rw [hNeg, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hTwoTerm
    have hCoeffNZ : star (W a a) * W a b ≠ 0 := mul_ne_zero (star_ne_zero.mpr hWaa) hWab
    exact sub_eq_zero.mp ((smul_eq_zero.mp hTwoTerm).resolve_left hCoeffNZ)
  obtain ⟨lam, hlam_ne, hUeq⟩ :=
    unitary_conjugation_eq_imp_prop (U a) (U b) (hU a).1 (hU a).2 (hU b).1 (hU b).2 hConjEq
  -- Step 2: Adjoint product `Mᴴ * gᴴ` cancels `U_M` and kills `U a = lam • U b` via `trace_reducedB_one`!
  have hMAdj : localLiftB ((((1 : QMat) ⊗ₖ W) * diagControlledA U_M)ᴴ) ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftB_conjTranspose]
    exact ctx.hG_adj _ hM_mem
  have hProdMem :
      localLiftB ((((1 : QMat) ⊗ₖ W) * diagControlledA U_M)ᴴ * gᴴ) ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftB_mul]
    exact ctx.hG_mul _ hMAdj _ hgAdj
  let F : BusMat B := fun x y =>
    (W x a * star (W y a)) * (partialTraceLeftQ ctx.ω.matrix * (U x * (U y)ᴴ)).trace
  have hFab : F a b = 0 := by
    apply unitary_block_sandwich_zero_imp_entry_zero H hH V φ hPart F a b
    intro i j hi hj
    have hCompNe : compOf H hH i ≠ compOf H hH j := fun h => hne (hi.symm.trans (h.trans hj))
    have hij : i ≠ j := fun h => hCompNe (congrArg (compOf H hH) h)
    have hAnn := (ctx_strict_nonedge_unit_ann ctx H hH hk i j hij
      (H_eq_zero_across_comp H hH hCompNe)).2.2 _ hProdMem |>.2 a
    rwa [compressedEffect_adjoint_product_sandwich ctx.ω V U W U_M (fun k => (hUM k).2) a] at hAnn
  have hTrLam : (partialTraceLeftQ ctx.ω.matrix * (U a * (U b)ᴴ)).trace = lam := by
    rw [hUeq, Matrix.smul_mul, (hU b).2, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_smul, trace_reducedB_one, smul_eq_mul, mul_one]
  change (W a a * star (W b a)) * (partialTraceLeftQ ctx.ω.matrix * (U a * (U b)ᴴ)).trace = 0 at hFab
  rw [hTrLam] at hFab
  exact mul_ne_zero (mul_ne_zero hWaa (star_ne_zero.mpr hWba)) hlam_ne hFab

/-- **Conditional Return to `ctx_no_strict_nocross_of_component_block_word`:**
Under full Site-B clock rectangles (`hFull`), if every `H`-edge admits a Site-B 2-label edge
coupler, every Site-B letter in `word` is factored (arbitrary non-permutation `V`, arbitrary
distinct controls `U`), and every Site-A (thin-site) letter routes `H`-components, then no strict
no-cross phase `H` can be realized. -/
theorem ctx_no_strict_nocross_of_conjugate_coupled_word (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (hFull : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (hCouplers : ∀ a b : Label B, H a b ≠ 0 →
      ∃ M : SiteGate B, localLiftB M ∈ ctx.G ∧ IsTwoLabelEdgeCoupler M a b)
    (word : List (LocalLetter B)) (hw : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : ctx.T = localCircuit word)
    (hSiteB_factored : ∀ g : SiteGate B, LocalLetter.siteB g ∈ word →
      ∃ (V : BusMat B) (U : Label B → QMat),
        (Vᴴ * V = 1 ∧ V * Vᴴ = 1) ∧
        (∀ k, (U k)ᴴ * U k = 1 ∧ U k * (U k)ᴴ = 1) ∧
        g = ((1 : QMat) ⊗ₖ V) * diagControlledA U)
    (hSiteA_route : ∀ f : SiteGate B, LocalLetter.siteA f ∈ word →
      ∃ π : Equiv.Perm (GraphComp H hH), ∀ p q : Whole (Label B),
        compOf H hH p.2 ≠ π (compOf H hH q.2) → localLiftA f p q = 0) :
    False := by
  apply ctx_no_strict_nocross_of_component_block_word ctx H hH hd hn hk hCross word hT
  intro l hl
  cases l with
  | siteA f => exact hSiteA_route f hl
  | siteB g =>
    obtain ⟨V, U, hV, hU, rfl⟩ := hSiteB_factored g hl
    exact ctx_nocross_conjugate_coupling_automorphism ctx H hH hd hk hFull V U hV hU
      (hw _ hl) hCouplers

/-- Native threshold exclusion from `ctx_no_strict_nocross_of_conjugate_coupled_word`. -/
theorem quantum_strict_b2_r2_iggi_nocross_not_gie_of_conjugate_coupled_word
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (hFull : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (hCouplers : ∀ a b : Label B, H a b ≠ 0 →
      ∃ M : SiteGate B, localLiftB M ∈ ctx.G ∧ IsTwoLabelEdgeCoupler M a b)
    (word : List (LocalLetter B)) (hw : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : ctx.T = localCircuit word)
    (hSiteB_factored : ∀ g : SiteGate B, LocalLetter.siteB g ∈ word →
      ∃ (V : BusMat B) (U : Label B → QMat),
        (Vᴴ * V = 1 ∧ V * Vᴴ = 1) ∧
        (∀ k, (U k)ᴴ * U k = 1 ∧ U k * (U k)ᴴ = 1) ∧
        g = ((1 : QMat) ⊗ₖ V) * diagControlledA U)
    (hSiteA_route : ∀ f : SiteGate B, LocalLetter.siteA f ∈ word →
      ∃ π : Equiv.Perm (GraphComp H hH), ∀ p q : Whole (Label B),
        compOf H hH p.2 ≠ π (compOf H hH q.2) → localLiftA f p q = 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (ctx_no_strict_nocross_of_conjugate_coupled_word ctx H hH hd hn hk hCross hFull hCouplers
    word hw hT hSiteB_factored hSiteA_route).elim

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossConjugate
