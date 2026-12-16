import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqFinal

/-! Pauli-Z control for the local alphabet of rank-three Eq–Eq matchings. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqZControl

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3EqEqFinal
open HeadlineShadowGQuantumB2R3EqEqMatchCloseAll HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2R3Le2Close
open HeadlineShadowGQuantumB1 HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2R12ClockedGraphs (ketBra)
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private sharedTemporalOp_entry from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private rayIn transported_ray_annihilation rayIn_heisenberg_entry
  slice_annihilator_is_normal sliceNormal from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchCloseAll
open private rayOuter from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2FinishAll
open private swapMatching clockOnPair clockOnPair_entry phaseExchange phaseExchange_entry phaseExchange_unitary
  the_pair_unit_in_shadow unit01 from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqFinal
open private RestrictsToEdge.mul RestrictsToEdge.adj edge_restricted_readout
  embed_single embedMatrix from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close
open private equatorial_diagonal_pair from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqFinish

private abbrev Bus (B : Type) := Qubit × B
private abbrev QMat := CMatrix Qubit Qubit
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- The output-fibre block of a local letter, with output label first. -/
def siteFiber (g : SiteGate B) (k i : Bus B) : QMat :=
  fun a b => g (a,k) (b,i)

/-- The off-diagonal bus block of the Heisenberg pullback of a local observable. -/
def siteHeisenbergBlock (g : SiteGate B) (i j : Bus B) (O : QMat) : QMat :=
  siteFiber (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) i j

omit [Nonempty B] in
theorem siteHeisenbergBlock_eq_sum (g : SiteGate B) (i j : Bus B) (O : QMat) :
    siteHeisenbergBlock g i j O = ∑ k : Bus B, (siteFiber g k i)ᴴ * O * siteFiber g k j := by
  let K := O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))
  have hK (a b : Qubit) (k l : Bus B) :
      (gᴴ * K) (a,k) (b,l) = ∑ d : Qubit, star (g (d,l) (a,k)) * O d b := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [K, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite]
  ext a b
  change (gᴴ * K * g) (a,i) (b,j) = _
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [hK, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, siteFiber]

private theorem localA_block_is_z (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (i j : Bus B) (hij : i ≠ j)
    (hOff : h.H i j = 0) (O : QMat) :
    siteHeisenbergBlock g i j O = siteHeisenbergBlock g i j O 0 0 • pauliZ := by
  obtain ⟨C,hC⟩ := eqeq_localA_offDiagonal_phase_mod_Z ctx h g hg O
  obtain ⟨z,hz⟩ := hC i j hij
  have he : siteHeisenbergBlock g i j O = z • pauliZ := by
    simpa only [siteHeisenbergBlock, siteFiber, hOff, zero_smul, zero_add] using hz
  conv_rhs => rw [he]
  simpa [pauliZ] using he

/-- An off-phase pullback on Alice factors through one linear coefficient. -/
theorem eqeq_localA_off_phase_kraus_line (ctx : QuantumContext B)
    (h : EquatorialMatchingContext ctx) (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (i j : Bus B) (hij : i ≠ j) (hOff : h.H i j = 0) :
    ∃ z : QMat →ₗ[ℂ] ℂ, z 1 = 0 ∧
      ∀ O : QMat, (∑ k : Bus B, (siteFiber g k i)ᴴ * O * siteFiber g k j) = z O • pauliZ := by
  let z : QMat →ₗ[ℂ] ℂ :=
    { toFun := fun O => siteHeisenbergBlock g i j O 0 0
      map_add' := by
        intro O P
        change siteHeisenbergBlock g i j (O + P) 0 0 = _
        simp [siteHeisenbergBlock, siteFiber, Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul]
      map_smul' := by
        intro c O
        change siteHeisenbergBlock g i j (c • O) 0 0 = _
        simp [siteHeisenbergBlock, siteFiber, Matrix.smul_kronecker] }
  have hgU := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  refine ⟨z, ?_, fun O => ?_⟩
  · change siteHeisenbergBlock g i j 1 0 0 = _
    simp [siteHeisenbergBlock, siteFiber, hgU, hij]
  · rw [← siteHeisenbergBlock_eq_sum]
    exact localA_block_is_z ctx h g hg i j hij hOff O

/-- The same off-phase Kraus law holds on Bob. -/
theorem eqeq_localB_off_phase_kraus_line (ctx : QuantumContext B)
    (h : EquatorialMatchingContext ctx) (g : SiteGate B) (hg : localLiftB g ∈ ctx.G)
    (i j : Bus B) (hij : i ≠ j) (hOff : h.H i j = 0) :
    ∃ z : QMat →ₗ[ℂ] ℂ, z 1 = 0 ∧
      ∀ O : QMat, (∑ k : Bus B, (siteFiber g k i)ᴴ * O * siteFiber g k j) = z O • pauliZ := by
  have hm : localLiftA g ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftA g) ∈ ctx.G
    rwa [swapWholeMatrix_localLiftA]
  exact eqeq_localA_off_phase_kraus_line ctx.swap (swapMatching ctx h) g hm i j hij hOff

private theorem off_phase_unit_in_kernel (ctx : QuantumContext B)
    (h : EquatorialMatchingContext ctx) (i j : Bus B) (hij : i ≠ j) (hOff : h.H i j = 0) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single j i 1) := by
  apply (h.kernel _).mpr
  constructor
  · intro k
    simp [show ¬ (j = k ∧ i = k) from fun he => hij (he.2.trans he.1.symm)]
  · simpa only [Matrix.trace_mul_single, one_smul, MulOpposite.op_one] using hOff

/-- Population invisibility gives a separate weighted Gram constraint
on each shared output fibre. The weight is the actual prepared marginal. -/
theorem eqeq_localA_off_phase_weighted_fiber_gram_zero (ctx : QuantumContext B)
    (h : EquatorialMatchingContext ctx) (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (i j : Bus B) (hij : i ≠ j) (hOff : h.H i j = 0) (k : Bus B) :
    (matterMarginalA ctx.ω.matrix * ((siteFiber g k i)ᴴ * siteFiber g k j)).trace = 0 := by
  have he := (ctx.hAnn _ hg _ (off_phase_unit_in_kernel ctx h i j hij hOff)).2 k
  rw [Matrix.trace_mul_single, MulOpposite.op_one, one_smul, compressedEffect_localLiftA_eq] at he
  simpa only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply, siteFiber, gBlk, ketBra,
    Matrix.vecMulVec_apply, Pi.star_apply, star_star] using he

/-- The weighted fibre Gram constraint also holds on Bob. -/
theorem eqeq_localB_off_phase_weighted_fiber_gram_zero (ctx : QuantumContext B)
    (h : EquatorialMatchingContext ctx) (g : SiteGate B) (hg : localLiftB g ∈ ctx.G)
    (i j : Bus B) (hij : i ≠ j) (hOff : h.H i j = 0) (k : Bus B) :
    (matterMarginalA ctx.swap.ω.matrix * ((siteFiber g k i)ᴴ * siteFiber g k j)).trace = 0 := by
  have hm : localLiftA g ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftA g) ∈ ctx.G
    rwa [swapWholeMatrix_localLiftA]
  exact eqeq_localA_off_phase_weighted_fiber_gram_zero ctx.swap (swapMatching ctx h)
    g hm i j hij hOff k

private theorem clock_on_coordinate_ray (ctx : QuantumContext B) (i : Bus B) :
    sharedTemporalOp ctx.LA ctx.LB * rayIn Path (Pi.single i (1 : ℂ)) =
      rayIn Path (Pi.single i (1 : ℂ)) * (ctx.LA i.1 ⊗ₖ ctx.LB i.1) := by
  ext ⟨p,j⟩ q
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply]
  simp_rw [sharedTemporalOp_entry, rayIn, Pi.single_apply]
  by_cases hj : j = i
  · subst j
    simp [ite_mul, mul_ite]
  · simp [hj, mul_ite, eq_comm]

private theorem det_pauliZ : (pauliZ : QMat).det = -1 := by
  simp [Matrix.det_fin_two, pauliZ]

private theorem pauliZ_sq : pauliZ * pauliZ = (1 : QMat) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pauliZ]

private theorem clock_determinants_equal (L : Qubit → QMat)
    (hSim : ∃ U : QMat, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ L 1 = U * L 0 * Uᴴ)
    (a b : Qubit) : (L a).det = (L b).det := by
  obtain ⟨U, _, hU, hEq⟩ := hSim
  have hu : U.det * Uᴴ.det = (1 : ℂ) := by
    simpa only [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hU
  have h : (L 1).det = (L 0).det := by
    rw [hEq, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hu, one_mul]
  fin_cases a <;> fin_cases b
  · rfl
  · exact h.symm
  · exact h
  · rfl

private theorem clock_scalar_is_sign (L : Qubit → QMat)
    (hU : ∀ a, (L a)ᴴ * L a = 1)
    (hDet : ∀ a b, (L a).det = (L b).det)
    (a b : Qubit) (s : ℂ) (hs : (L a)ᴴ * pauliZ * L b = s • pauliZ) :
    s = 1 ∨ s = -1 := by
  have hMul : (L a)ᴴ.det * (L b).det = 1 := by
    rw [← hDet a b, ← Matrix.det_mul, hU, Matrix.det_one]
  have he := congrArg Matrix.det hs
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, hMul, one_mul,
    Matrix.det_smul, Fintype.card_fin, det_pauliZ] at he
  have hsq : s ^ 2 = 1 := by linear_combination he
  have hz : (s - 1) * (s + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hz with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

/-- A surviving off-phase Alice block forces exact signed transport of the
Pauli-Z normal by the shared Alice clock. -/
theorem eqeq_localA_off_phase_clock_transport (ctx : QuantumContext B)
    (h : EquatorialMatchingContext ctx) (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (O : QMat) (i j : Bus B) (hij : i ≠ j) (hOff : h.H i j = 0)
    (hBlock : siteHeisenbergBlock g i j O ≠ 0) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ (ctx.LA i.1)ᴴ * pauliZ * ctx.LA j.1 = s • pauliZ := by
  let P := gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g
  let z := siteHeisenbergBlock g i j O 0 0
  have hz : siteHeisenbergBlock g i j O = z • pauliZ :=
    localA_block_is_z ctx h g hg i j hij hOff O
  have hZero : z ≠ 0 := by
    intro he
    exact hBlock (by rw [hz, he, zero_smul])
  let x : Bus B → ℂ := Pi.single j 1
  let y : Bus B → ℂ := Pi.single i 1
  have hProbe : rayOuter x y = (Matrix.single j i 1 : CMatrix (Bus B) (Bus B)) := by
    ext k l
    simp [rayOuter, Matrix.vecMulVec_apply, x, y, Pi.single_apply, Matrix.single_apply, eq_comm, mul_ite]
    split_ifs <;> simp_all
  have hInvisible : InQuantumShadowKernel ctx.ω.matrix ctx.T (rayOuter x y) := by
    rw [hProbe]
    exact off_phase_unit_in_kernel ctx h i j hij hOff
  have hP : (rayIn Qubit y)ᴴ * P * rayIn Qubit x = z • pauliZ := by
    rw [← hz]
    ext a b
    rw [rayIn_heisenberg_entry]
    simp [siteHeisenbergBlock, siteFiber, P, x, y, Pi.single_apply, ite_mul, mul_ite,
      apply_ite (star : ℂ → ℂ), eq_comm]
  let Z := (ctx.LA i.1)ᴴ * pauliZ * ctx.LA j.1
  have hAnn (Y : QMat) (hY : Y ∈ sliceSubspaceA_r3 ctx.ω.matrix) : (Z * Y).trace = 0 := by
    have he := transported_ray_annihilation ctx _ ctx.hD_mem x y x y hInvisible
      (ctx.LA j.1) (ctx.LA i.1) (ctx.LB j.1) (ctx.LB i.1)
      (ctx.hLB_unit _).1 (ctx.hLB_unit _).1 (clock_on_coordinate_ray ctx j)
      (clock_on_coordinate_ray ctx i) g hg O Y hY
    change ((ctx.LA i.1)ᴴ * ((rayIn Qubit y)ᴴ * P * rayIn Qubit x) * ctx.LA j.1 * Y).trace = 0 at he
    rw [hP, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left hZero
  have he := slice_annihilator_is_normal ctx.ω.matrix (-1)
    (fun Y => (h.sliceA Y).trans (by simpa only [Complex.ofReal_neg, Complex.ofReal_one,
      neg_one_mul, sub_eq_add_neg] using (sub_eq_zero : Y 0 0 - Y 1 1 = 0 ↔ _).symm)) Z hAnn
  have hZ : sliceNormal (-1) = pauliZ := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [sliceNormal, pauliZ]
  have hs : Z = Z 0 0 • pauliZ := he.trans (congrArg (Z 0 0 • ·) hZ)
  exact ⟨Z 0 0, clock_scalar_is_sign ctx.LA (fun c => (ctx.hLA_unit c).1)
    (clock_determinants_equal ctx.LA ctx.hLA_sim) i.1 j.1 _ hs, hs⟩

/-- The same signed clock transport holds on Bob. -/
theorem eqeq_localB_off_phase_clock_transport (ctx : QuantumContext B)
    (h : EquatorialMatchingContext ctx) (g : SiteGate B) (hg : localLiftB g ∈ ctx.G)
    (O : QMat) (i j : Bus B) (hij : i ≠ j) (hOff : h.H i j = 0)
    (hBlock : siteHeisenbergBlock g i j O ≠ 0) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ (ctx.LB i.1)ᴴ * pauliZ * ctx.LB j.1 = s • pauliZ := by
  have hm : localLiftA g ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftA g) ∈ ctx.G
    rwa [swapWholeMatrix_localLiftA]
  exact eqeq_localA_off_phase_clock_transport ctx.swap (swapMatching ctx h) g hm O i j hij hOff hBlock

omit [Nonempty B] in
private theorem zero_of_at_most_one_shared_fiber
    (g : SiteGate B) (i j k : Bus B) (z : QMat →ₗ[ℂ] ℂ)
    (hLine : ∀ O : QMat,
      (∑ l : Bus B, (siteFiber g l i)ᴴ * O * siteFiber g l j) = z O • pauliZ)
    (hUnique : ∀ l : Bus B, l ≠ k → siteFiber g l i = 0 ∨ siteFiber g l j = 0) :
    ∀ O : QMat, siteHeisenbergBlock g i j O = 0 := by
  have hSingle (O : QMat) : (siteFiber g k i)ᴴ * O * siteFiber g k j = z O • pauliZ := by
    rw [← hLine O]
    symm
    apply Finset.sum_eq_single k
    · intro l _ hl
      rcases hUnique l hl with hz | hz <;> simp [hz]
    · simp
  have hz (a b : Qubit) : z (Matrix.single a b 1) = 0 := by
    have hdet : (Matrix.single a b (1 : ℂ)).det = 0 := by
      fin_cases a <;> fin_cases b <;> simp [Matrix.det_fin_two]
    have he := congrArg Matrix.det (hSingle (Matrix.single a b 1))
    rw [Matrix.det_mul, Matrix.det_mul, hdet, mul_zero, zero_mul,
      Matrix.det_smul, Fintype.card_fin, det_pauliZ] at he
    have hsq : z (Matrix.single a b 1) ^ 2 = 0 := by linear_combination he
    exact eq_zero_of_pow_eq_zero hsq
  intro O
  rw [siteHeisenbergBlock_eq_sum, hLine]
  suffices z O = 0 by rw [this, zero_smul]
  have hz' (a b : Qubit) (c : ℂ) : z (Matrix.single a b c) = 0 := by
    have he : Matrix.single a b c = c • (Matrix.single a b 1 : QMat) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [he, map_smul, hz, smul_zero]
  rw [Matrix.matrix_eq_sum_single O]
  simp [hz']

/-- At most one common output fibre forces the entire off-phase Alice block
map to vanish. A single Kraus term evaluated on a matrix unit is singular,
whereas any nonzero multiple of Pauli Z is invertible. -/
theorem eqeq_localA_off_phase_zero_of_at_most_one_shared_fiber
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx) (g : SiteGate B)
    (hg : localLiftA g ∈ ctx.G) (i j k : Bus B) (hij : i ≠ j) (hOff : h.H i j = 0)
    (hUnique : ∀ l : Bus B, l ≠ k → siteFiber g l i = 0 ∨ siteFiber g l j = 0) :
    ∀ O : QMat, siteHeisenbergBlock g i j O = 0 := by
  obtain ⟨z,_,hz⟩ := eqeq_localA_off_phase_kraus_line ctx h g hg i j hij hOff
  exact zero_of_at_most_one_shared_fiber g i j k z hz hUnique

/-- At most one common output fibre forces the entire off-phase Bob block
map to vanish. -/
theorem eqeq_localB_off_phase_zero_of_at_most_one_shared_fiber
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx) (g : SiteGate B)
    (hg : localLiftB g ∈ ctx.G) (i j k : Bus B) (hij : i ≠ j) (hOff : h.H i j = 0)
    (hUnique : ∀ l : Bus B, l ≠ k → siteFiber g l i = 0 ∨ siteFiber g l j = 0) :
    ∀ O : QMat, siteHeisenbergBlock g i j O = 0 := by
  obtain ⟨z,_,hz⟩ := eqeq_localB_off_phase_kraus_line ctx h g hg i j hij hOff
  exact zero_of_at_most_one_shared_fiber g i j k z hz hUnique

private theorem recover_clock_branch (U V : QMat) (hU : U * Uᴴ = 1) (s : ℂ)
    (hs : Uᴴ * pauliZ * V = s • pauliZ) :
    V = s • (pauliZ * U * pauliZ) := by
  calc
    V = (pauliZ * pauliZ) * V := by rw [pauliZ_sq, Matrix.one_mul]
    _ = pauliZ * ((U * Uᴴ) * (pauliZ * V)) := by
      rw [hU, Matrix.one_mul, Matrix.mul_assoc]
    _ = pauliZ * (U * (Uᴴ * pauliZ * V)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hs, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc]

private theorem pauliZ_invert_conj (U V : QMat) (s : ℂ) (hs : s = 1 ∨ s = -1)
    (h : U = s • (pauliZ * V * pauliZ)) : V = s • (pauliZ * U * pauliZ) := by
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> simp
  symm
  rw [h, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hss, one_smul]
  calc
    _ = (pauliZ * pauliZ) * V * (pauliZ * pauliZ) := by simp only [Matrix.mul_assoc]
    _ = V := by rw [pauliZ_sq, Matrix.one_mul, Matrix.mul_one]

private theorem no_clock_normalizer_of_cross_transport (L : Qubit → QMat)
    (hU : ∀ a, L a * (L a)ᴴ = 1) (hNP : ∀ μ : ℂ, L 0 ≠ μ • L 1)
    (s : ℂ) (hs : s = 1 ∨ s = -1)
    (hCross : L 1 = s • (pauliZ * L 0 * pauliZ))
    (c : Qubit) (t : ℂ) : (L c)ᴴ * pauliZ * L c ≠ t • pauliZ := by
  intro ht
  have hSelf := recover_clock_branch (L c) (L c) (hU c) t ht
  have hRev := pauliZ_invert_conj (L 1) (L 0) s hs hCross
  by_cases hc : c = 0
  · subst c
    have hZZ : pauliZ * L 0 * pauliZ = s • L 1 := by
      conv_rhs => rw [hCross, smul_smul]
      rcases hs with rfl | rfl <;> simp
    rw [hZZ, smul_smul] at hSelf
    exact hNP _ hSelf
  · have hc' : c = 1 := Fin.eq_one_of_ne_zero _ hc
    subst c
    have hZZ : pauliZ * L 1 * pauliZ = s • L 0 := by
      conv_rhs => rw [hRev, smul_smul]
      rcases hs with rfl | rfl <;> simp
    rw [hZZ, smul_smul] at hSelf
    have hn : t * s ≠ 0 := by
      intro he
      have hh := hU 1
      rw [hSelf, he, zero_smul, Matrix.zero_mul] at hh
      exact zero_ne_one hh
    apply hNP (t * s)⁻¹
    rw [hSelf, smul_smul, inv_mul_cancel₀ hn, one_smul]

private theorem cross_transport_controls_clock (L : Qubit → QMat)
    (hU : ∀ a, L a * (L a)ᴴ = 1) (hNP : ∀ μ : ℂ, L 0 ≠ μ • L 1)
    (a b : Qubit) (hab : a ≠ b) (s : ℂ) (hs : s = 1 ∨ s = -1)
    (he : (L a)ᴴ * pauliZ * L b = s • pauliZ) :
    L 1 = s • (pauliZ * L 0 * pauliZ) ∧
      ∀ c (t : ℂ), (L c)ᴴ * pauliZ * L c ≠ t • pauliZ := by
  have hh := recover_clock_branch (L a) (L b) (hU a) s he
  have hCross : L 1 = s • (pauliZ * L 0 * pauliZ) := by
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · exact hh
    · exact pauliZ_invert_conj (L 0) (L 1) s hs hh
    · exact (hab rfl).elim
  exact ⟨hCross, no_clock_normalizer_of_cross_transport L hU hNP s hs hCross⟩

/-- A nonzero cross-order off-phase block fixes both Alice clock branches
up to signed Z conjugation and excludes Z normalization by either branch. -/
theorem eqeq_localA_cross_order_z_control (ctx : QuantumContext B)
    (h : EquatorialMatchingContext ctx) (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (O : QMat) (i j : Bus B) (hOrder : i.1 ≠ j.1) (hOff : h.H i j = 0)
    (hBlock : siteHeisenbergBlock g i j O ≠ 0) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ ctx.LA 1 = s • (pauliZ * ctx.LA 0 * pauliZ) ∧
      ∀ c (t : ℂ), (ctx.LA c)ᴴ * pauliZ * ctx.LA c ≠ t • pauliZ := by
  have hij : i ≠ j := fun h => hOrder (congrArg Prod.fst h)
  obtain ⟨s,hs,he⟩ := eqeq_localA_off_phase_clock_transport ctx h g hg O i j hij hOff hBlock
  exact ⟨s,hs,cross_transport_controls_clock ctx.LA (fun c => (ctx.hLA_unit c).2)
    ctx.hTO_not_prop.1 i.1 j.1 hOrder s hs he⟩

/-- The cross-order clock restriction holds on Bob as well. -/
theorem eqeq_localB_cross_order_z_control (ctx : QuantumContext B)
    (h : EquatorialMatchingContext ctx) (g : SiteGate B) (hg : localLiftB g ∈ ctx.G)
    (O : QMat) (i j : Bus B) (hOrder : i.1 ≠ j.1) (hOff : h.H i j = 0)
    (hBlock : siteHeisenbergBlock g i j O ≠ 0) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ ctx.LB 1 = s • (pauliZ * ctx.LB 0 * pauliZ) ∧
      ∀ c (t : ℂ), (ctx.LB c)ᴴ * pauliZ * ctx.LB c ≠ t • pauliZ := by
  have hm : localLiftA g ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftA g) ∈ ctx.G
    rwa [swapWholeMatrix_localLiftA]
  exact eqeq_localA_cross_order_z_control ctx.swap (swapMatching ctx h) g hm O i j hOrder hOff hBlock

private abbrev Gate (M : Type) := CMatrix (Whole M) (Whole M)

private def aliceDiagonalBlock (ω : CMatrix Path Path) (a : Qubit) : QMat :=
  fun b d => ω (a,b) (a,d)

private def bobOnPair (F : Qubit → QMat) : Gate Qubit :=
  clockOnPair (fun a => (1 : QMat) ⊗ₖ F a)

private theorem bobAfterExchange_entry (F : Qubit → QMat) (η : Qubit → Qubit → ℂ)
    (a b r c d s : Qubit) :
    (bobOnPair F * phaseExchange η) ((a,b),r) ((c,d),s) =
      if a = s ∧ r = c then F r b d * η c s else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  by_cases ha : a = s <;> by_cases hr : r = c <;> fin_cases d <;>
    simp [bobOnPair, clockOnPair_entry, Fintype.sum_prod_type, phaseExchange_entry, ha, hr,
      Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, ite_mul, eq_comm]

private theorem pair_cross_diagonal_entry (W : Gate Qubit) (ω : CMatrix Path Path)
    (b d k : Qubit) :
    (W * (ω ⊗ₖ unit01) * Wᴴ) ((0,b),k) ((1,d),k) =
      ∑ q : Path, ∑ p : Path, W ((0,b),k) (p,0) * ω p q * star (W ((1,d),k) (q,1)) := by
  have hLeft (q : Path) (j : Qubit) :
      (W * (ω ⊗ₖ unit01)) ((0,b),k) (q,j) =
        if j = 1 then ∑ p : Path, W ((0,b),k) (p,0) * ω p q else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    fin_cases j <;> simp [Matrix.kroneckerMap_apply, Fin.sum_univ_two]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [hLeft, Matrix.conjTranspose_apply, Finset.sum_mul]

private theorem bobAfterExchange_cross (F : Qubit → QMat) (η : Qubit → Qubit → ℂ)
    (ω : CMatrix Path Path) (b d : Qubit) :
    let V := bobOnPair F * phaseExchange η
    partialTraceRight (V * (ω ⊗ₖ unit01) * Vᴴ) (0,b) (1,d) =
      η 0 0 * star (η 0 1) * (F 0 * aliceDiagonalBlock ω 0 * (F 0)ᴴ) b d +
      η 1 0 * star (η 1 1) * (F 1 * aliceDiagonalBlock ω 1 * (F 1)ᴴ) b d := by
  intro V
  change (∑ k : Qubit, (V * (ω ⊗ₖ unit01) * Vᴴ) ((0,b),k) ((1,d),k)) = _
  have hK (k : Qubit) :
      (V * (ω ⊗ₖ unit01) * Vᴴ) ((0,b),k) ((1,d),k) =
        η k 0 * star (η k 1) * (F k * aliceDiagonalBlock ω k * (F k)ᴴ) b d := by
    rw [pair_cross_diagonal_entry V ω b d k]
    have hk : k = 0 ∨ k = 1 := by fin_cases k <;> decide
    rcases hk with rfl | rfl <;>
      simp only [V, bobAfterExchange_entry, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
      simp [aliceDiagonalBlock, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, star_mul'] <;> ring
  simp only [hK, Fin.sum_univ_two]

/-- A Bob gate controlled by the arrival label of an off-phase Alice
exchange must transport the common Bob diagonal block identically on the
two labels. The signed group test is the actual product `V * S`. -/
theorem eqeq_off_phase_exchangeA_bob_relay_same_diagonal
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (e : Qubit ↪ Bus B) (hOff : h.H (e 0) (e 1) = 0)
    (S V : Gate (Bus B)) (hS : S ∈ ctx.G) (hV : V ∈ ctx.G)
    (η : Qubit → Qubit → ℂ) (hη : ∀ a m, η a m * star (η a m) = 1)
    (F : Qubit → QMat) (hSform : RestrictsToEdge e S (phaseExchange η))
    (hVform : RestrictsToEdge e V (bobOnPair F)) :
    F 0 * aliceDiagonalBlock ctx.ω.matrix 0 * (F 0)ᴴ =
      F 1 * aliceDiagonalBlock ctx.ω.matrix 1 * (F 1)ᴴ := by
  have hOff' : h.H (e 1) (e 0) = 0 := by
    have he := congrFun (congrFun h.hermitian.eq (e 0)) (e 1)
    exact star_eq_zero.mp (by simpa only [Matrix.conjTranspose_apply, hOff] using he)
  have hSigns := r3_phased_edge_swap_relative_signs ctx h.H h.kernel e
    (hOff.trans hOff'.symm) S hS η hSform
    (fun b d => (equatorial_diagonal_pair ctx.ω.matrix h.sliceA b d).symm)
  have hη0 (a m : Qubit) : η a m ≠ 0 := by
    intro hz
    simpa [hz] using hη a m
  have hx := the_pair_unit_in_shadow ctx h e hOff'
  have hm := (ctx.hAnn (V * S) (ctx.hG_mul _ hV _ hS) _ hx).1
  rw [← embed_single e 0 1 1] at hm
  have hRead := edge_restricted_readout e ctx.ω.matrix (V * S)
    (bobOnPair F * phaseExchange η) (RestrictsToEdge.mul hVform hSform) unit01
  change partialTraceRight ((V * S) * (ctx.ω.matrix ⊗ₖ embedMatrix e unit01) * (V * S)ᴴ) =
    _ at hRead
  rw [hRead] at hm
  ext b d
  have he := congrFun (congrFun hm (0,b)) (1,d)
  rw [bobAfterExchange_cross, hSigns, neg_mul, ← sub_eq_add_neg, ← mul_sub,
    Matrix.zero_apply] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (mul_ne_zero (hη0 _ _) (star_ne_zero.mpr (hη0 _ _))))

private def bobControlledByAlice (F : Qubit → QMat) : CMatrix Path Path :=
  fun p q => if p.1 = q.1 then F p.1 p.2 q.2 else 0

private theorem exchange_bob_exchange (F : Qubit → QMat) (η : Qubit → Qubit → ℂ)
    (hη : ∀ a m, η a m * star (η a m) = 1) :
    (phaseExchange η)ᴴ * bobOnPair F * phaseExchange η =
      bobControlledByAlice F ⊗ₖ (1 : QMat) := by
  ext ⟨⟨a,b⟩,r⟩ ⟨⟨c,d⟩,s⟩
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have hRow (x : Whole Qubit) :
      (phaseExchange η)ᴴ ((a,b),r) x =
        if x = ((r,b),a) then star (η a r) else 0 := by
    rcases x with ⟨⟨x,y⟩,k⟩
    simp [Matrix.conjTranspose_apply, phaseExchange_entry, and_comm, and_left_comm,
      apply_ite (star : ℂ → ℂ)]
  have hCancel (z : ℂ) : star (η a r) * (z * η a r) = z := by
    calc
      _ = z * (η a r * star (η a r)) := by ring
      _ = z := by rw [hη, mul_one]
  simp_rw [hRow, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases ha : a = c
  · subst c
    by_cases hr : r = s
    · subst s
      simp [bobAfterExchange_entry, bobControlledByAlice, Matrix.kroneckerMap_apply]
      exact hCancel _
    · simp [bobAfterExchange_entry, bobControlledByAlice, Matrix.kroneckerMap_apply, hr]
  · simp [bobAfterExchange_entry, bobControlledByAlice, Matrix.kroneckerMap_apply, ha]

private theorem bobControlledByAlice_diagonal (F : Qubit → QMat) (ω : CMatrix Path Path)
    (a : Qubit) :
    aliceDiagonalBlock (bobControlledByAlice F * ω * (bobControlledByAlice F)ᴴ) a =
      F a * aliceDiagonalBlock ω a * (F a)ᴴ := by
  ext b d
  simp [aliceDiagonalBlock, bobControlledByAlice, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, ite_mul, mul_ite, apply_ite (star : ℂ → ℂ)]

/-- Reversing an off-phase Alice exchange after a label-controlled Bob
letter gives PPT for every positive mediator input supported on the pair.
Bob's two controlled actions may have different output frames. -/
theorem eqeq_off_phase_exchangeA_bob_relay_ppt
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (e : Qubit ↪ Bus B) (hOff : h.H (e 0) (e 1) = 0)
    (S V : Gate (Bus B)) (hS : S ∈ ctx.G) (hV : V ∈ ctx.G)
    (η : Qubit → Qubit → ℂ) (hη : ∀ a m, η a m * star (η a m) = 1)
    (F : Qubit → QMat) (hSform : RestrictsToEdge e S (phaseExchange η))
    (hVform : RestrictsToEdge e V (bobOnPair F))
    (ρ : QMat) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      ((Sᴴ * V * S) * (ctx.ω.matrix ⊗ₖ embedMatrix e ρ) * (Sᴴ * V * S)ᴴ))).PosSemidef := by
  have hRestr := RestrictsToEdge.mul
    (RestrictsToEdge.mul
      (RestrictsToEdge.adj hSform (ctx.hG_unit _ hS).1 (phaseExchange_unitary η hη)) hVform)
    hSform
  have he := edge_restricted_readout e ctx.ω.matrix _ _ hRestr ρ
  change partialTraceRight
    ((Sᴴ * V * S) * (ctx.ω.matrix ⊗ₖ embedMatrix e ρ) * (Sᴴ * V * S)ᴴ) = _ at he
  rw [he, exchange_bob_exchange F η hη]
  let C := bobControlledByAlice F
  let R := partialTraceRight ((C ⊗ₖ (1 : QMat)) * (ctx.ω.matrix ⊗ₖ ρ) * (C ⊗ₖ (1 : QMat))ᴴ)
  change (Classification.partialTranspose R).PosSemidef
  have hR : R = partialTraceRight ((C * ctx.ω.matrix * Cᴴ) ⊗ₖ ρ) := by
    simp only [R, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hEntry (p q : Path) : R p q = (C * ctx.ω.matrix * Cᴴ) p q * ρ.trace := by
    rw [hR]
    simp [partialTraceRight, Matrix.kroneckerMap_apply, Matrix.trace, mul_add]
  have hEqual := eqeq_off_phase_exchangeA_bob_relay_same_diagonal ctx h e hOff S V hS hV
    η hη F hSform hVform
  have hDiag : aliceDiagonalBlock (C * ctx.ω.matrix * Cᴴ) 0 =
      aliceDiagonalBlock (C * ctx.ω.matrix * Cᴴ) 1 :=
    (bobControlledByAlice_diagonal F ctx.ω.matrix 0).trans
      (hEqual.trans (bobControlledByAlice_diagonal F ctx.ω.matrix 1).symm)
  apply ppt_of_equal_matter_diagonal_blocks R
    (partialTraceRight_posSemidef
      ((ctx.ω.positive.kronecker hρ).mul_mul_conjTranspose_same (C ⊗ₖ (1 : QMat))))
  left
  intro b d
  rw [hEntry, hEntry]
  exact congrArg (· * ρ.trace) (congrFun (congrFun hDiag b) d)

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqZControl
