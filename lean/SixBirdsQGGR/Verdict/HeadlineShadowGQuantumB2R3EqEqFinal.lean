import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqComplete

/-! Clocked matter/population obstructions for rank-three Eq–Eq matching words. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators Matrix Kronecker Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqFinal

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB1 HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponents
open HeadlineShadowGQuantumB2R3Le2Close HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2R3EqEqMatchCloseAll HeadlineShadowGQuantumB2R3EqEqFinish
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Le2FinishAll
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private eqeq_source_uniform_diagonal equatorial_diagonal_pair from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqFinish
open private onWhole RestrictsToEdge.mul RestrictsToEdge.adj RestrictsToEdge.entry RestrictsToEdge.outside
  edge_incidence_kronecker edge_restricted_readout embed_single embedMatrix embedMatrix_image
  incidence mul_incidence_apply incidence_mul_image from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close

open private swap_kernel from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2

private abbrev Bus (B : Type) := Qubit × B
private abbrev Gate (M : Type) := CMatrix (Whole M) (Whole M)
private abbrev QMat := CMatrix Qubit Qubit

private def clockOnPair (U : Qubit → CMatrix Path Path) : Gate Qubit :=
  ∑ r : Qubit, U r ⊗ₖ Matrix.single r r 1

private theorem clockOnPair_entry (U : Qubit → CMatrix Path Path) (p q : Path) (i j : Qubit) :
    clockOnPair U (p,i) (q,j) = if i = j then U i p q else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [clockOnPair, Fin.sum_univ_two, Matrix.kroneckerMap_apply]

private abbrev unit01 : QMat := Matrix.single 0 1 1

private theorem clockOnPair_cross (U : Qubit → CMatrix Path Path) (ω : CMatrix Path Path) :
    clockOnPair U * (ω ⊗ₖ unit01) * (clockOnPair U)ᴴ =
      (U 0 * ω * (U 1)ᴴ) ⊗ₖ unit01 := by
  have hL : clockOnPair U * (ω ⊗ₖ unit01) = (U 0 * ω) ⊗ₖ unit01 := by
    unfold clockOnPair
    rw [Matrix.sum_mul, Fin.sum_univ_two, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    have h0 : (Matrix.single 0 0 (1 : ℂ) : QMat) * unit01 = unit01 := by
      rw [Matrix.single_mul_single_same, one_mul]
    have h1 : (Matrix.single 1 1 (1 : ℂ) : QMat) * unit01 = 0 :=
      by rw [Matrix.single_mul_single_of_ne _ _ _ _ (by decide)]
    rw [h0, h1, Matrix.kronecker_zero, add_zero]
  rw [hL]
  unfold clockOnPair
  rw [Matrix.conjTranspose_sum, Matrix.mul_sum, Fin.sum_univ_two,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_single, Matrix.conjTranspose_single,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  have h0 : unit01 * (Matrix.single 0 0 (star (1 : ℂ)) : QMat) = 0 :=
    by rw [Matrix.single_mul_single_of_ne _ _ _ _ (by decide)]
  have h1 : unit01 * (Matrix.single 1 1 (star (1 : ℂ)) : QMat) = unit01 := by
    rw [Matrix.single_mul_single_same, star_one, mul_one]
  rw [h0, h1, Matrix.kronecker_zero, zero_add]

private def phaseExchange (η : Qubit → Qubit → ℂ) : Gate Qubit :=
  localLiftA (phasedEdgeSwap η)

private theorem phaseExchange_entry (η : Qubit → Qubit → ℂ) (a b r c d s : Qubit) :
    phaseExchange η ((a,b),r) ((c,d),s) =
      if a = s ∧ r = c ∧ b = d then η c s else 0 := by
  by_cases h₁ : a = s <;> by_cases h₂ : r = c <;> by_cases h₃ : b = d <;>
    simp [phaseExchange, phasedEdgeSwap, h₁, h₂, h₃]

private theorem phaseExchange_unitary (η : Qubit → Qubit → ℂ)
    (hη : ∀ a m, η a m * star (η a m) = 1) :
    phaseExchange η * (phaseExchange η)ᴴ = 1 := by
  ext ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
  fin_cases a <;> fin_cases i <;> fin_cases c <;> fin_cases j <;> fin_cases b <;> fin_cases d <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      phaseExchange_entry] <;> exact hη _ _

set_option maxHeartbeats 4000000 in
private theorem phaseExchange_cross_readout (η : Qubit → Qubit → ℂ) (ω : CMatrix Path Path)
    (b d : Qubit) :
    partialTraceRight (phaseExchange η * (ω ⊗ₖ unit01) * (phaseExchange η)ᴴ) (0,b) (1,d) =
      η 0 0 * star (η 0 1) * ω (0,b) (0,d) +
        η 1 0 * star (η 1 1) * ω (1,b) (1,d) := by
  change (∑ k : Qubit, (phaseExchange η * (ω ⊗ₖ unit01) * (phaseExchange η)ᴴ)
    ((0,b),k) ((1,d),k)) = _
  fin_cases b <;> fin_cases d <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.kroneckerMap_apply, Matrix.single_apply, phaseExchange_entry] <;> ring

private theorem slice_cross (ω : CMatrix Path Path) (A0 A1 B0 B1 O : QMat) :
    sliceA_r3 ((A0 ⊗ₖ B0) * ω * (A1 ⊗ₖ B1)ᴴ) O =
      A0 * sliceA_r3 ω (B1ᴴ * O * B0) * A1ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [sliceA_r3, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.kroneckerMap_apply, star_mul'] <;> ring

private theorem clock_relation_of_equal_diagonal (ω : CMatrix Path Path)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ω ↔ Y 0 0 = Y 1 1)
    (A0 A1 B0 B1 : QMat)
    (hA0 : A0 * A0ᴴ = 1) (hA1 : A1 * A1ᴴ = 1)
    (hB0 : B0ᴴ * B0 = 1) (hB1 : B1ᴴ * B1 = 1)
    (hEq : ∀ b d, ((A0 ⊗ₖ B0) * ω * (A1 ⊗ₖ B1)ᴴ) (0,b) (0,d) =
      ((A0 ⊗ₖ B0) * ω * (A1 ⊗ₖ B1)ᴴ) (1,b) (1,d)) :
    ∃ zeta : ℂ, zeta * star zeta = 1 ∧ A0 = zeta • (pauliZ * A1 * pauliZ) := by
  have hAll (Y : QMat) (hY : Y 0 0 = Y 1 1) :
      (A0 * Y * A1ᴴ) 0 0 = (A0 * Y * A1ᴴ) 1 1 := by
    obtain ⟨O,hO⟩ := (hSlice Y).mpr hY
    have hBack : B1ᴴ * (B1 * O * B0ᴴ) * B0 = O := by
      calc
        _ = (B1ᴴ * B1) * O * (B0ᴴ * B0) := by simp only [Matrix.mul_assoc]
        _ = O := by rw [hB1,hB0,Matrix.one_mul,Matrix.mul_one]
    change sliceA_r3 ω O = Y at hO
    have hv := slice_cross ω A0 A1 B0 B1 (B1 * O * B0ᴴ)
    rw [hBack, hO] at hv
    rw [← hv]
    simp only [sliceA_r3, hEq]
  let K := A1ᴴ * pauliZ * A0
  have hEntry (i j : Qubit) :
      (A0 * (Matrix.single i j 1 : QMat) * A1ᴴ) 0 0 - (A0 * (Matrix.single i j 1 : QMat) * A1ᴴ) 1 1 =
        K j i := by
    fin_cases i <;> fin_cases j <;>
      simp [K, pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  have h01 : K 0 1 = 0 := by
    rw [← hEntry, sub_eq_zero]
    exact hAll _ (by simp)
  have h10 : K 1 0 = 0 := by
    rw [← hEntry, sub_eq_zero]
    exact hAll _ (by simp)
  have hTr : K 1 1 = - K 0 0 := by
    have hh := hAll 1 (by simp)
    simp [K, pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] at hh ⊢
    linear_combination hh
  let zeta : ℂ := K 0 0
  have hK : K = zeta • pauliZ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliZ, zeta, h01, h10, hTr]
  have hZ : pauliZ * pauliZ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pauliZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hZH : pauliZᴴ = pauliZ := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [pauliZ, Matrix.conjTranspose_apply]
  have hKU : K * Kᴴ = 1 := by
    dsimp only [K]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hZH]
    calc
      _ = A1ᴴ * (pauliZ * (A0 * A0ᴴ) * pauliZ) * A1 := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hA0, Matrix.mul_one, hZ, Matrix.mul_one, mul_eq_one_comm.mp hA1]
  have hLam : zeta * star zeta = 1 := by
    rw [hK, Matrix.conjTranspose_smul, hZH, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hZ] at hKU
    simpa using congrFun (congrFun hKU (0 : Qubit)) (0 : Qubit)
  refine ⟨zeta, hLam, ?_⟩
  have hPull : pauliZ * A1 * K = A0 := by
    dsimp only [K]
    calc
      _ = pauliZ * (A1 * A1ᴴ) * pauliZ * A0 := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hA1, Matrix.mul_one, hZ, Matrix.one_mul]
  rw [← hPull, hK, Matrix.mul_smul]

private theorem phaseExchange_clock_sandwich_entry (η : Qubit → Qubit → ℂ)
    (A F : Qubit → QMat) (a b r c d s : Qubit) :
    (phaseExchange η * clockOnPair (fun i => A i ⊗ₖ F i) * (phaseExchange η)ᴴ)
      ((a,b),r) ((c,d),s) =
      if a = c then η r a * star (η s a) * A a r s * F a b d else 0 := by
  have hL (p : Path) (i : Qubit) :
      (phaseExchange η * clockOnPair (fun i => A i ⊗ₖ F i)) ((a,b),r) (p,i) =
      η r a * clockOnPair (fun i => A i ⊗ₖ F i) ((r,b),a) (p,i) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (((r,b),a) : Whole Qubit)]
    · simp [phaseExchange_entry]
    · rintro ⟨⟨x,y⟩,j⟩ _ hn
      rw [phaseExchange_entry, if_neg, zero_mul]
      exact fun he => hn (by rcases he with ⟨rfl,rfl,rfl⟩; rfl)
    · simp
  rw [Matrix.mul_apply, Finset.sum_eq_single (((s,d),c) : Whole Qubit)]
  · rw [hL, Matrix.conjTranspose_apply, phaseExchange_entry, clockOnPair_entry]
    by_cases h : a = c
    · simp [h, Matrix.kroneckerMap_apply]
      ring
    · simp [h]
  · rintro ⟨⟨x,y⟩,j⟩ _ hn
    rw [Matrix.conjTranspose_apply, phaseExchange_entry, if_neg, star_zero, mul_zero]
    exact fun he => hn (by rcases he with ⟨rfl,rfl,rfl⟩; rfl)
  · simp

private theorem phaseExchange_clock_population (η : Qubit → Qubit → ℂ)
    (hη : ∀ a m, η a m * star (η a m) = 1)
    (A F : Qubit → QMat) (hF : ∀ a, (F a)ᴴ * F a = 1)
    (ω : CMatrix Path Path) (hω : ∀ p, ω p p = 1 / 4) (r : Qubit) :
    let V := phaseExchange η * clockOnPair (fun i => A i ⊗ₖ F i) * (phaseExchange η)ᴴ
    (∑ p : Path, (V * (ω ⊗ₖ unit01) * Vᴴ) (p,r) (p,r)) =
      (1/2 : ℂ) * ∑ a : Qubit, star (η 0 a) * η 1 a * A a r 0 * star (A a r 1) := by
  intro V
  let R (a : Qubit) : QMat := fun b d => ω (a,b) (a,d)
  let c (a : Qubit) : ℂ := star (η 0 a) * η 1 a * A a r 0 * star (A a r 1)
  have he (a b : Qubit) :
      (V * (ω ⊗ₖ unit01) * Vᴴ) ((a,b),r) ((a,b),r) =
      (η r a * star (η r a)) * (c a * ((F a) * R a * (F a)ᴴ) b b) := by
    have hVentry (x y k z w l : Qubit) :
        V ((x,y),k) ((z,w),l) =
          if x = z then η k x * star (η l x) * A x k l * F x y w else 0 :=
      phaseExchange_clock_sandwich_entry η A F x y k z w l
    fin_cases a <;>
      simp [R, c, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Matrix.kroneckerMap_apply, hVentry] <;> ring
  have htrace (a : Qubit) : (F a * R a * (F a)ᴴ).trace = 1/2 := by
    rw [Matrix.trace_mul_cycle, hF a, Matrix.one_mul]
    norm_num [R, Matrix.trace, Fin.sum_univ_two, hω]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [he, hη, one_mul, ← Finset.mul_sum]
  change c a * (F a * R a * (F a)ᴴ).trace = (1/2 : ℂ) * c a
  rw [htrace, mul_comm]

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private theorem pair_clock_restricts (ctx : QuantumContext B) (e : Qubit ↪ Bus B) :
    RestrictsToEdge e (sharedTemporalOp ctx.LA ctx.LB)
      (clockOnPair fun i => ctx.LA (e i).1 ⊗ₖ ctx.LB (e i).1) := by
  let C := clockOnPair fun i => ctx.LA (e i).1 ⊗ₖ ctx.LB (e i).1
  change _ * incidence (onWhole e) = incidence (onWhole e) * C
  ext ⟨p,k⟩ ⟨q,i⟩
  rw [mul_incidence_apply]
  change sharedTemporalOp ctx.LA ctx.LB (p,k) (q,e i) = _
  by_cases hk : k ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hk
    change _ = (incidence (onWhole e) * C) (onWhole e (p,j)) (q,i)
    rw [incidence_mul_image]
    dsimp only [C]
    rw [clockOnPair_entry]
    by_cases h : j = i
    · subst j
      generalize ho : (e i).1 = o
      fin_cases o <;>
        simp [sharedTemporalOp, orderProj, Fin.sum_univ_two, Matrix.kroneckerMap_apply, ho]
    · simp [sharedTemporalOp, orderProj, Matrix.kroneckerMap_apply, h, e.injective.ne h]
  · have hki : k ≠ e i := fun h => hk ⟨i,h.symm⟩
    have hz (x : Whole Qubit) : incidence (onWhole e) (p,k) x = 0 := by
      exact if_neg (fun h => hk ⟨x.2, (congrArg Prod.snd h).symm⟩)
    simp [sharedTemporalOp, orderProj, Matrix.kroneckerMap_apply, hki, Matrix.mul_apply, hz]

private theorem the_pair_unit_in_shadow
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx) (e : Qubit ↪ Bus B)
    (hz : h.H (e 1) (e 0) = 0) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single (e 0) (e 1) 1) := by
  refine (h.kernel _).mpr ⟨fun i => ?_, by simp [Matrix.trace_mul_single, hz]⟩
  have hn := e.injective.ne (by decide : (0 : Qubit) ≠ 1)
  simp [show ¬(e 0 = i ∧ e 1 = i) from fun he => hn (he.1.trans he.2.symm)]

private theorem population_on_pair
    (ctx : QuantumContext B) (e : Qubit ↪ Bus B)
    (W : Gate (Bus B)) (V : Gate Qubit) (hV : RestrictsToEdge e W V) (r : Qubit) :
    Matrix.trace (compressedEffect ctx.ω.matrix W (e r) * Matrix.single (e 0) (e 1) 1) =
      ∑ p : Path, (V * (ctx.ω.matrix ⊗ₖ unit01) * Vᴴ) (p,r) (p,r) := by
  let J := incidence (onWhole e)
  have hTensor : ctx.ω.matrix ⊗ₖ Matrix.single (e 0) (e 1) 1 =
      J * (ctx.ω.matrix ⊗ₖ unit01) * Jᴴ := by
    rw [show J = _ from edge_incidence_kronecker e, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
    exact congrArg (fun X => ctx.ω.matrix ⊗ₖ X) (embed_single e 0 1 1).symm
  have hProduct : W * (ctx.ω.matrix ⊗ₖ Matrix.single (e 0) (e 1) 1) * Wᴴ =
      embedMatrix (onWhole e) (V * (ctx.ω.matrix ⊗ₖ unit01) * Vᴴ) := by
    rw [hTensor]
    calc
      _ = (W * J) * (ctx.ω.matrix ⊗ₖ unit01) * (W * J)ᴴ := by
        simp only [Matrix.mul_assoc, Matrix.conjTranspose_mul]
      _ = _ := by
        rw [show W * J = J * V from hV]
        simp only [embedMatrix, J, Matrix.mul_assoc, Matrix.conjTranspose_mul]
  rw [compressedEffect_trace_eq_diag_sum, hProduct]
  exact Finset.sum_congr rfl fun p _ =>
    embedMatrix_image (onWhole e) _ (p,r) (p,r)

private theorem monomial_of_top_row_overlap (U : QMat) (hU : Uᴴ * U = 1)
    (h : U 0 0 * star (U 0 1) = 0) :
    (U 0 0 = 0 ∧ U 1 1 = 0) ∨ (U 0 1 = 0 ∧ U 1 0 = 0) := by
  have hu (i j : Qubit) := congrFun (congrFun hU i) j
  rcases mul_eq_zero.mp h with h00 | h01
  · have h10 : U 1 0 ≠ 0 := by
      intro hz
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h00, hz] using hu 0 0
    left
    refine ⟨h00, ?_⟩
    have hc : star (U 1 0) * U 1 1 = 0 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h00] using hu 0 1
    exact (mul_eq_zero.mp hc).resolve_left (star_ne_zero.mpr h10)
  · have hz := star_eq_zero.mp h01
    have h11 : U 1 1 ≠ 0 := by
      intro hn
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hz, hn] using hu 1 1
    right
    refine ⟨hz, ?_⟩
    have hc : star (U 1 1) * U 1 0 = 0 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hz] using hu 1 0
    exact (mul_eq_zero.mp hc).resolve_left (star_ne_zero.mpr h11)

/-- An admitted phased exchange of Alice with two opposite-order labels
cannot be supported off the strict phase. The bare swap may annihilate the
kernel. Its right-clocked matter readout and its conjugated-clock population
readout jointly force proportional temporal branches at A. -/
theorem eqeq_cross_order_off_phase_exchangeA_excluded
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (e : Qubit ↪ Bus B) (hOrder : (e 0).1 ≠ (e 1).1)
    (hOff : h.H (e 0) (e 1) = 0)
    (S : Gate (Bus B)) (hS : S ∈ ctx.G)
    (η : Qubit → Qubit → ℂ) (hη : ∀ a m, η a m * star (η a m) = 1)
    (hSform : RestrictsToEdge e S (phaseExchange η)) : False := by
  have hOff' : h.H (e 1) (e 0) = 0 := by
    have he := congrFun (congrFun h.hermitian.eq (e 0)) (e 1)
    exact star_eq_zero.mp (by simpa only [Matrix.conjTranspose_apply, hOff] using he)
  have hSigns := r3_phased_edge_swap_relative_signs ctx h.H h.kernel e
    (hOff.trans hOff'.symm) S hS η hSform
    (fun b d => (equatorial_diagonal_pair ctx.ω.matrix h.sliceA b d).symm)
  have hη0 (a m : Qubit) : η a m ≠ 0 := by
    intro hz
    simpa [hz] using hη a m
  let A (i : Qubit) := ctx.LA (e i).1
  let F (i : Qubit) := ctx.LB (e i).1
  let D : Gate (Bus B) := sharedTemporalOp ctx.LA ctx.LB
  let C := clockOnPair fun i => A i ⊗ₖ F i
  have hD : RestrictsToEdge e D C := pair_clock_restricts ctx e
  have hx := the_pair_unit_in_shadow ctx h e hOff'
  have hm := (ctx.hAnn (S * D) (ctx.hG_mul _ hS _ ctx.hD_mem) _ hx).1
  rw [← embed_single e 0 1 1] at hm
  have hRead := edge_restricted_readout e ctx.ω.matrix (S * D) (phaseExchange η * C)
    (RestrictsToEdge.mul hSform hD) unit01
  change partialTraceRight ((S * D) * (ctx.ω.matrix ⊗ₖ embedMatrix e unit01) * (S * D)ᴴ) =
    _ at hRead
  rw [hRead] at hm
  have hRot :
      (phaseExchange η * C) * (ctx.ω.matrix ⊗ₖ unit01) * (phaseExchange η * C)ᴴ =
      phaseExchange η * (((A 0 ⊗ₖ F 0) * ctx.ω.matrix * (A 1 ⊗ₖ F 1)ᴴ) ⊗ₖ unit01) *
        (phaseExchange η)ᴴ := by
    rw [← clockOnPair_cross (fun i => A i ⊗ₖ F i) ctx.ω.matrix]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, C]
  rw [hRot] at hm
  have hEq (b d : Qubit) :
      ((A 0 ⊗ₖ F 0) * ctx.ω.matrix * (A 1 ⊗ₖ F 1)ᴴ) (0,b) (0,d) =
      ((A 0 ⊗ₖ F 0) * ctx.ω.matrix * (A 1 ⊗ₖ F 1)ᴴ) (1,b) (1,d) := by
    have he := congrFun (congrFun hm (0,b)) (1,d)
    rw [phaseExchange_cross_readout, hSigns, neg_mul, ← sub_eq_add_neg, ← mul_sub,
      Matrix.zero_apply] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
      (mul_ne_zero (hη0 _ _) (star_ne_zero.mpr (hη0 _ _))))
  obtain ⟨zeta,hzeta,hRel⟩ := clock_relation_of_equal_diagonal ctx.ω.matrix h.sliceA
    (A 0) (A 1) (F 0) (F 1) (ctx.hLA_unit _).2 (ctx.hLA_unit _).2
    (ctx.hLB_unit _).1 (ctx.hLB_unit _).1 hEq
  have hsC := RestrictsToEdge.mul (RestrictsToEdge.mul hSform hD)
    (RestrictsToEdge.adj hSform (ctx.hG_unit _ hS).1 (phaseExchange_unitary η hη))
  have hp := (ctx.hAnn (S * D * Sᴴ) (ctx.hG_mul _ (ctx.hG_mul _ hS _ ctx.hD_mem)
    _ (ctx.hG_adj _ hS)) _ hx).2 (e 0)
  rw [population_on_pair ctx e _ _ hsC 0,
    phaseExchange_clock_population η hη A F (fun a => (ctx.hLB_unit _).1)
      ctx.ω.matrix (eqeq_source_uniform_diagonal ctx h)] at hp
  have hZconj (U : QMat) (i j : Qubit) :
      (pauliZ * U * pauliZ) i j = if i = j then U i j else -U i j := by
    have hZ : pauliZ = Matrix.diagonal (fun a : Qubit => if a = 0 then 1 else -1) := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [pauliZ]
    rw [hZ, Matrix.mul_diagonal, Matrix.diagonal_mul]
    fin_cases i <;> fin_cases j <;> simp
  have hAngle : A 0 0 0 * star (A 0 0 1) = -(A 1 0 0 * star (A 1 0 1)) := by
    have ha := congrFun (congrFun hRel (0 : Qubit)) (0 : Qubit)
    have hb := congrFun (congrFun hRel (0 : Qubit)) (1 : Qubit)
    simp [hZconj] at ha hb
    calc
      _ = -(zeta * star zeta) * (A 1 0 0 * star (A 1 0 1)) := by
        rw [ha,hb, star_neg, star_mul']
        ring
      _ = _ := by rw [hzeta, neg_one_mul]
  have hPhase : star (η 0 1) * η 1 1 = -(star (η 0 0) * η 1 0) := by
    have he := congrArg (fun z : ℂ => z * η 1 1 * star (η 0 0)) hSigns
    linear_combination he - (η 1 0 * star (η 0 0)) * (hη 1 1) -
      (η 1 1 * star (η 0 1)) * (hη 0 0)
  simp only [Fin.sum_univ_two, hPhase] at hp
  have hZero : (star (η 0 0) * η 1 0) * (A 0 0 0 * star (A 0 0 1)) = 0 := by
    linear_combination hp + (star (η 0 0) * η 1 0) * hAngle / 2
  have hmRow := (mul_eq_zero.mp hZero).resolve_left
    (mul_ne_zero (star_ne_zero.mpr (hη0 _ _)) (hη0 _ _))
  have hNorm := monomial_of_top_row_overlap (A 0) (ctx.hLA_unit _).1 hmRow
  have hNorm' : (A 1 0 0 = 0 ∧ A 1 1 1 = 0) ∨ (A 1 0 1 = 0 ∧ A 1 1 0 = 0) := by
    have hc (i j : Qubit) (hz : A 0 i j = 0) : A 1 i j = 0 := by
      have hh := congrFun (congrFun hRel i) j
      rw [hz, Matrix.smul_apply, smul_eq_mul, hZconj] at hh
      have hzeta0 : zeta ≠ 0 := by intro hf; simp [hf] at hzeta
      have hz' := (mul_eq_zero.mp hh.symm).resolve_left hzeta0
      by_cases he : i = j <;> simpa [he] using hz'
    rcases hNorm with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact Or.inl ⟨hc _ _ ha,hc _ _ hb⟩
    · exact Or.inr ⟨hc _ _ ha,hc _ _ hb⟩
  have hProp : ∃ mu : ℂ, A 0 = mu • A 1 := by
    rcases hNorm' with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · refine ⟨-zeta,hRel.trans ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hZconj, ha, hb]
    · refine ⟨zeta,hRel.trans ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hZconj, ha, hb]
  obtain ⟨mu,hmu⟩ := hProp
  change ctx.LA (e 0).1 = mu • ctx.LA (e 1).1 at hmu
  rcases (show ∀ i : Qubit, i = 0 ∨ i = 1 by intro i; fin_cases i <;> decide) ((e 0).1) with he | he
  · have he' : (e 1).1 = 1 := by
      rcases (show ∀ i : Qubit, i = 0 ∨ i = 1 by intro i; fin_cases i <;> decide) ((e 1).1) with hj | hj
      · exact (hOrder (he.trans hj.symm)).elim
      · exact hj
    exact ctx.hTO_not_prop.1 mu (by rwa [he, he'] at hmu)
  · have he' : (e 1).1 = 0 := by
      rcases (show ∀ i : Qubit, i = 0 ∨ i = 1 by intro i; fin_cases i <;> decide) ((e 1).1) with hj | hj
      · exact hj
      · exact (hOrder (he.trans hj.symm)).elim
    rw [he,he'] at hmu
    have hmu0 : mu ≠ 0 := by
      intro hz
      have hu := (ctx.hLA_unit 1).1
      rw [hmu,hz,zero_smul,Matrix.mul_zero] at hu
      exact zero_ne_one hu
    apply ctx.hTO_not_prop.1 mu⁻¹
    rw [hmu,smul_smul,inv_mul_cancel₀ hmu0,one_smul]

private def swapMatching (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx) :
    EquatorialMatchingContext ctx.swap := by
  exact {
    H := h.H
    hermitian := h.hermitian
    diagonal_zero := h.diagonal_zero
    nonzero := h.nonzero
    kernel := fun X => (swap_kernel ctx X).trans (h.kernel X)
    small := h.small
    sliceA := h.sliceB
    sliceB := by
      intro Y
      change Y ∈ sliceSubspaceA_r3 (swapPathMatrix (swapPathMatrix ctx.ω.matrix)) ↔ _
      rw [swapPathMatrix_involutive]
      exact h.sliceA Y }

/-- The same clock obstruction holds on Bob's side. -/
theorem eqeq_cross_order_off_phase_exchangeB_excluded
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (e : Qubit ↪ Bus B) (hOrder : (e 0).1 ≠ (e 1).1)
    (hOff : h.H (e 0) (e 1) = 0)
    (S : Gate (Bus B)) (hS : S ∈ ctx.G)
    (η : Qubit → Qubit → ℂ) (hη : ∀ a m, η a m * star (η a m) = 1)
    (hSform : RestrictsToEdge e S (localLiftB (phasedEdgeSwap η))) : False := by
  have hMem : swapWholeMatrix S ∈ ctx.swap.G := by
    change swapWholeMatrix (swapWholeMatrix S) ∈ ctx.G
    rwa [swapWholeMatrix_involutive]
  have hRestrict : RestrictsToEdge e (swapWholeMatrix S) (phaseExchange η) := by
    let V := phaseExchange η
    change _ * incidence (onWhole e) = incidence (onWhole e) * V
    ext ⟨p,k⟩ ⟨q,i⟩
    rw [mul_incidence_apply]
    by_cases hk : k ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hk
      change _ = (incidence (onWhole e) * V) (onWhole e (p,j)) (q,i)
      rw [incidence_mul_image]
      change S ((p.2,p.1),e j) ((q.2,q.1),e i) = _
      rw [RestrictsToEdge.entry hSform]
      rfl
    · have hOut : S ((p.2,p.1),k) ((q.2,q.1),e i) = 0 :=
        RestrictsToEdge.outside hSform _ _ _ _ hk
      change S ((p.2,p.1),k) ((q.2,q.1),e i) = _
      rw [hOut, Matrix.mul_apply]
      symm
      exact Finset.sum_eq_zero fun x _ =>
        mul_eq_zero_of_left (if_neg (fun h => hk ⟨x.2,(congrArg Prod.snd h).symm⟩)) _
  exact eqeq_cross_order_off_phase_exchangeA_excluded ctx.swap (swapMatching ctx h) e hOrder hOff
    _ hMem η hη hRestrict

/-- On every mediator off-diagonal, an arbitrary admitted Alice gate has
one common phase coefficient matrix modulo the unobserved Alice Z direction.
In particular, away from phase support the whole Heisenberg block is a
scalar multiple of Z, for every Alice observable. -/
theorem eqeq_localA_offDiagonal_phase_mod_Z
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (g : CMatrix (Qubit × Bus B) (Qubit × Bus B)) (hg : localLiftA g ∈ ctx.G)
    (O : QMat) :
    let P := gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g
    ∃ C : QMat, ∀ i j : Bus B, i ≠ j → ∃ z : ℂ,
      (fun a b : Qubit => P (a,i) (b,j)) = h.H i j • C + z • pauliZ := by
  intro P
  have hRead (Y : QMat) (hY : Y 0 0 = Y 1 1) :
      ∃ c : ℂ, ∀ i j : Bus B, i ≠ j →
        (∑ a : Qubit, ∑ b : Qubit, Y a b * P (b,i) (a,j)) = c * h.H i j := by
    obtain ⟨d,c,hc⟩ := r3_localA_slice_in_L_complex ctx h.H h.diagonal_zero h.nonzero h.kernel
      g hg Y ((h.sliceA Y).mpr hY) O
    refine ⟨c,fun i j hij => ?_⟩
    have he := congrFun (congrFun hc i) j
    simpa [Matrix.diagonal_apply_ne _ hij] using he
  obtain ⟨c01,h01⟩ := hRead (Matrix.single 1 0 1) (by simp)
  obtain ⟨c10,h10⟩ := hRead (Matrix.single 0 1 1) (by simp)
  obtain ⟨cTr,hTr⟩ := hRead 1 (by simp)
  let C : QMat := !![cTr/2,c01;c10,cTr/2]
  refine ⟨C, fun i j hij => ?_⟩
  have h₀₁ : P (0,i) (1,j) = c01 * h.H i j := by simpa [Fin.sum_univ_two] using h01 i j hij
  have h₁₀ : P (1,i) (0,j) = c10 * h.H i j := by simpa [Fin.sum_univ_two] using h10 i j hij
  have htrace : P (0,i) (0,j) + P (1,i) (1,j) = cTr * h.H i j := by
    simpa [Fin.sum_univ_two] using hTr i j hij
  refine ⟨P (0,i) (0,j) - h.H i j * (cTr/2), ?_⟩
  ext a b
  fin_cases a <;> fin_cases b <;> simp [C, pauliZ]
  · rw [h₀₁, mul_comm]
  · rw [h₁₀, mul_comm]
  · linear_combination htrace

/-- Bob's arbitrary admitted local letters have the same phase relation. -/
theorem eqeq_localB_offDiagonal_phase_mod_Z
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (g : CMatrix (Qubit × Bus B) (Qubit × Bus B)) (hg : localLiftB g ∈ ctx.G)
    (O : QMat) :
    let P := gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g
    ∃ C : QMat, ∀ i j : Bus B, i ≠ j → ∃ z : ℂ,
      (fun a b : Qubit => P (a,i) (b,j)) = h.H i j • C + z • pauliZ := by
  have hm : localLiftA g ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftA g) ∈ ctx.G
    rwa [swapWholeMatrix_localLiftA]
  exact eqeq_localA_offDiagonal_phase_mod_Z ctx.swap (swapMatching ctx h) g hm O

/-- The excluded pattern is a literal exchange letter at either site across
physical orders, on two labels not joined by the strict phase. -/
def HasCrossOrderOffPhaseExchange
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx) (word : List (LocalLetter B)) :
    Prop :=
  ∃ l ∈ word, ∃ (e : Qubit ↪ Bus B) (η : Qubit → Qubit → ℂ),
    (e 0).1 ≠ (e 1).1 ∧ h.H (e 0) (e 1) = 0 ∧
    (∀ a m, η a m * star (η a m) = 1) ∧
    (RestrictsToEdge e l.toMatrix (localLiftA (phasedEdgeSwap η)) ∨
      RestrictsToEdge e l.toMatrix (localLiftB (phasedEdgeSwap η)))

theorem eqeq_literal_word_cross_order_off_phase_exchange_excluded
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G) :
    ¬ HasCrossOrderOffPhaseExchange ctx h word := by
  rintro ⟨l,hl,e,η,hOrder,hOff,hη,hRestrict | hRestrict⟩
  · exact eqeq_cross_order_off_phase_exchangeA_excluded ctx h e hOrder hOff
      _ (hWord l hl) η hη hRestrict
  · exact eqeq_cross_order_off_phase_exchangeB_excluded ctx h e hOrder hOff
      _ (hWord l hl) η hη hRestrict

/-- Literal model exclusion for the cross-order exchange branch. The
binding uses the actual extracted local letters, whose admission follows
from the original model hypotheses. -/
theorem quantum_strict_b2_r3_eq_eq_cross_order_exchange_not_gie
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hBranch : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (ctx : QuantumContext (Fin rest))
        (word : List (LocalLetter (Fin rest))),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word → localCircuit word = ctx.T →
        (∀ l ∈ word, l.toMatrix ∈ ctx.G) →
        ∃ h : EquatorialMatchingContext ctx, HasCrossOrderOffPhaseExchange ctx h word) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest,hrest,e,ctx,word,hLayout,hω,hWord,hT,hCirc,_⟩ :=
    quantum_model_to_context_with_native_layout kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨h,hExchange⟩ := hBranch rest hrest e ctx word hLayout hω hCirc hT hWord
  exact (eqeq_literal_word_cross_order_off_phase_exchange_excluded ctx h word hWord hExchange).elim

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqFinal
