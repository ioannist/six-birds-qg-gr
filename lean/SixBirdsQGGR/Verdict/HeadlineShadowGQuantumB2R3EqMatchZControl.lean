import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchFinal
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqZControl

/-! Pauli-Z and pair-supported relay laws for the equatorial–tilted matching. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchZControl

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2R3EqMatchCloseAll HeadlineShadowGQuantumB2R3EqMatchFinal
open HeadlineShadowGQuantumB2R3EqEqZControl HeadlineShadowGQuantumB2R3Le2Close
open HeadlineShadowGQuantumB1
open HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2R12ClockedGraphs (ketBra)
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private clock_determinants_equal clock_scalar_is_sign zero_of_at_most_one_shared_fiber
  cross_transport_controls_clock aliceDiagonalBlock bobOnPair bobAfterExchange_cross
  bobControlledByAlice exchange_bob_exchange bobControlledByAlice_diagonal pair_cross_diagonal_entry from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqZControl
open private phaseExchange phaseExchange_unitary phaseExchange_entry clockOnPair clockOnPair_entry unit01 from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqFinal
open private RestrictsToEdge.mul RestrictsToEdge.adj edge_restricted_readout
  embed_single embedMatrix embedMatrix_image embedMatrix_off_range restrictsToEdge_one
  routedEdge edgeTwist routedEdge_mul routedEdge_one from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close
open private equatorial_diagonal_pair from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqFinish

open private equatorial_A_marginal_mass from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchFinal

private abbrev Bus (B : Type) := Qubit × B
private abbrev QMat := CMatrix Qubit Qubit
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)
private abbrev Gate (M : Type) := CMatrix (Whole M) (Whole M)

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private theorem localA_block_is_z (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (i j : Bus B) (hij : i ≠ j)
    (hOff : h.H i j = 0) (O : QMat) :
    siteHeisenbergBlock g i j O = siteHeisenbergBlock g i j O 0 0 • pauliZ := by
  obtain ⟨C,hC⟩ := eq_tilted_localA_offDiagonal_phase_mod_Z ctx h g hg O
  obtain ⟨z,hz⟩ := hC i j hij
  have he : siteHeisenbergBlock g i j O = z • pauliZ := by
    simpa only [siteHeisenbergBlock, siteFiber, hOff, zero_smul, zero_add] using hz
  conv_rhs => rw [he]
  simpa [pauliZ] using he

/-- An off-phase pullback on Alice factors through one linear coefficient. -/
theorem eq_tilted_localA_off_phase_kraus_line (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx) (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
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

private theorem off_phase_unit_in_kernel (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx) (i j : Bus B) (hij : i ≠ j) (hOff : h.H i j = 0) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single j i 1) := by
  apply (h.kernel _).mpr
  constructor
  · intro k
    simp [show ¬ (j = k ∧ i = k) from fun he => hij (he.2.trans he.1.symm)]
  · simpa only [Matrix.trace_mul_single, one_smul, MulOpposite.op_one] using hOff

/-- Population invisibility gives a separate weighted Gram constraint
on each shared output fibre. The weight is the actual prepared marginal. -/
theorem eq_tilted_localA_off_phase_weighted_fiber_gram_zero (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx) (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (i j : Bus B) (hij : i ≠ j) (hOff : h.H i j = 0) (k : Bus B) :
    (matterMarginalA ctx.ω.matrix * ((siteFiber g k i)ᴴ * siteFiber g k j)).trace = 0 := by
  have he := (ctx.hAnn _ hg _ (off_phase_unit_in_kernel ctx h i j hij hOff)).2 k
  rw [Matrix.trace_mul_single, MulOpposite.op_one, one_smul, compressedEffect_localLiftA_eq] at he
  simpa only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply, siteFiber, gBlk, ketBra,
    Matrix.vecMulVec_apply, Pi.star_apply, star_star] using he

/-- At most one common output fibre forces the entire off-phase Alice block
map to vanish. A single Kraus term evaluated on a matrix unit is singular,
whereas any nonzero multiple of Pauli Z is invertible. -/
theorem eq_tilted_localA_off_phase_zero_of_at_most_one_shared_fiber
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx) (g : SiteGate B)
    (hg : localLiftA g ∈ ctx.G) (i j k : Bus B) (hij : i ≠ j) (hOff : h.H i j = 0)
    (hUnique : ∀ l : Bus B, l ≠ k → siteFiber g l i = 0 ∨ siteFiber g l j = 0) :
    ∀ O : QMat, siteHeisenbergBlock g i j O = 0 := by
  obtain ⟨z,_,hz⟩ := eq_tilted_localA_off_phase_kraus_line ctx h g hg i j hij hOff
  exact zero_of_at_most_one_shared_fiber g i j k z hz hUnique

/-- Unitarity and equality of clock determinants fix the transport factor to a sign. -/
theorem eq_tilted_localA_surviving_off_phase_clock_sign (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx) (g : SiteGate B)
    (hg : localLiftA g ∈ ctx.G) (i j : Bus B) (hij : i ≠ j) (hOff : h.H i j = 0)
    (O : QMat) (hNonzero : siteHeisenbergBlock g i j O ≠ 0) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ (ctx.LA i.1)ᴴ * pauliZ * ctx.LA j.1 = s • pauliZ := by
  rcases eq_tilted_localA_off_phase_clock_transport ctx h g hg O i j hij hOff with hZero | ⟨s, hs⟩
  · exact (hNonzero hZero).elim
  exact ⟨s, clock_scalar_is_sign ctx.LA (fun a => (ctx.hLA_unit a).1)
    (clock_determinants_equal ctx.LA ctx.hLA_sim) _ _ s hs, hs⟩

/-- A surviving cross-order block at any admitted Alice letter rules out
all same-order off-phase blocks throughout the admitted Alice alphabet. -/
theorem eq_tilted_cross_order_z_control_annihilates_same_order
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (O : QMat)
    (i j : Bus B) (hOrder : i.1 ≠ j.1) (hOff : h.H i j = 0)
    (hBlock : siteHeisenbergBlock g i j O ≠ 0) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ ctx.LA 1 = s • (pauliZ * ctx.LA 0 * pauliZ) ∧
      ∀ (v : SiteGate B), localLiftA v ∈ ctx.G → ∀ u w : Bus B,
        u ≠ w → u.1 = w.1 → h.H u w = 0 →
        ∀ P : QMat, siteHeisenbergBlock v u w P = 0 := by
  have hij : i ≠ j := fun he => hOrder (congrArg Prod.fst he)
  obtain ⟨s,hs,hTransport⟩ :=
    eq_tilted_localA_surviving_off_phase_clock_sign ctx h g hg i j hij hOff O hBlock
  obtain ⟨hClock,hNoNormalizer⟩ := cross_transport_controls_clock ctx.LA
    (fun c => (ctx.hLA_unit c).2) ctx.hTO_not_prop.1 i.1 j.1 hOrder s hs hTransport
  refine ⟨s,hs,hClock,fun v hv u w huw hOrder' hOff' P => ?_⟩
  by_contra hn
  obtain ⟨t,_,ht⟩ :=
    eq_tilted_localA_surviving_off_phase_clock_sign ctx h v hv u w huw hOff' P hn
  rw [← hOrder'] at ht
  exact hNoNormalizer _ t ht

/-- A Bob gate controlled by the arrival label of an off-phase Alice
exchange must transport the common Bob diagonal block identically on the
two labels. The signed group test is the actual product `V * S`. -/
theorem eq_tilted_off_phase_exchangeA_bob_relay_same_diagonal
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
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
  have hx := off_phase_unit_in_kernel ctx h (e 1) (e 0)
    (e.injective.ne (by decide : (1 : Qubit) ≠ 0)) hOff'
  have hm := (ctx.hAnn (V * S) (ctx.hG_mul _ hV _ hS) _ hx).1
  rw [← embed_single e 0 1 1] at hm
  have hRead := edge_restricted_readout e ctx.ω.matrix (V * S)
    (bobOnPair F * phaseExchange η) (RestrictsToEdge.mul hVform hSform) unit01
  change partialTraceRight ((V * S) * (ctx.ω.matrix ⊗ₖ embedMatrix e unit01) * (V * S)ᴴ) =
    _ at hRead
  rw [hRead] at hm
  ext b d
  have he := (bobAfterExchange_cross F η ctx.ω.matrix b d).symm.trans
    (congrFun (congrFun hm (0,b)) (1,d))
  rw [hSigns, neg_mul, ← sub_eq_add_neg, ← mul_sub, Matrix.zero_apply] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (mul_ne_zero (hη0 _ _) (star_ne_zero.mpr (hη0 _ _))))

/-- Reversing an off-phase Alice exchange after a label-controlled Bob
letter gives PPT for every positive mediator input supported on the pair.
Bob's two controlled actions may have different output frames. -/
theorem eq_tilted_off_phase_exchangeA_bob_relay_ppt
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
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
  have hEval := congrArg (fun U : Gate Qubit => partialTraceRight
    (U * (ctx.ω.matrix ⊗ₖ ρ) * Uᴴ)) (exchange_bob_exchange F η hη)
  rw [he.trans hEval]
  let C := bobControlledByAlice F
  let R := partialTraceRight ((C ⊗ₖ (1 : QMat)) * (ctx.ω.matrix ⊗ₖ ρ) * (C ⊗ₖ (1 : QMat))ᴴ)
  change (Classification.partialTranspose R).PosSemidef
  have hR : R = partialTraceRight ((C * ctx.ω.matrix * Cᴴ) ⊗ₖ ρ) := by
    simp only [R, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hEntry (p q : Path) : R p q = (C * ctx.ω.matrix * Cᴴ) p q * ρ.trace := by
    rw [hR]
    simp [partialTraceRight, Matrix.kroneckerMap_apply, Matrix.trace, mul_add]
  have hEqual := eq_tilted_off_phase_exchangeA_bob_relay_same_diagonal ctx h e hOff S V hS hV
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

/-- A relative Bob Z phase detects every nonzero Bob single flip of the
common Alice diagonal block after a phased exchange on an off-phase pair. -/
theorem eq_tilted_off_phase_exchangeA_bob_Z_single_flip_excluded
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (e : Qubit ↪ Bus B) (hOff : h.H (e 0) (e 1) = 0)
    (S V : Gate (Bus B)) (hS : S ∈ ctx.G) (hV : V ∈ ctx.G)
    (η : Qubit → Qubit → ℂ) (hη : ∀ a m, η a m * star (η a m) = 1)
    (hSform : RestrictsToEdge e S (phaseExchange η))
    (hVform : RestrictsToEdge e V (bobOnPair (fun a => if a = 0 then 1 else pauliZ)))
    (hFlip : ctx.ω.matrix (0,0) (0,1) ≠ 0) : False := by
  have hEq := eq_tilted_off_phase_exchangeA_bob_relay_same_diagonal ctx h e hOff
    S V hS hV η hη _ hSform hVform
  have he := congrFun (congrFun hEq (0 : Qubit)) (1 : Qubit)
  have he' : ctx.ω.matrix (0,0) (0,1) = -ctx.ω.matrix (1,0) (1,1) := by
    simpa [aliceDiagonalBlock, pauliZ, Matrix.conjTranspose_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.vecMul, dotProduct] using he
  rw [← equatorial_diagonal_pair ctx.ω.matrix h.sliceA 0 1] at he'
  exact hFlip (by linear_combination he' / 2)

/-- Bob-side blocks of a gate that fixes both Alice's label and the mediator
coordinate when restricted to a pair. This form can describe a full word. -/
def pairControlledBob (F : Qubit → Qubit → QMat) : Gate Qubit :=
  clockOnPair (fun k => bobControlledByAlice (fun a => F a k))

private theorem exchange_after_control_entry (F : Qubit → Qubit → QMat)
    (η : Qubit → Qubit → ℂ) (a b r c d s : Qubit) :
    (phaseExchange η * pairControlledBob F) ((a,b),r) ((c,d),s) =
      if a = s ∧ r = c then η c s * F c s b d else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  by_cases ha : a = s <;> by_cases hr : r = c <;> fin_cases b <;>
    simp [pairControlledBob, clockOnPair_entry, Fintype.sum_prod_type, phaseExchange_entry,
      bobControlledByAlice, ha, hr, mul_ite, ite_mul, eq_comm]

private theorem exchange_after_control_cross (F : Qubit → Qubit → QMat)
    (η : Qubit → Qubit → ℂ) (ω : CMatrix Path Path) (b d : Qubit) :
    let V := phaseExchange η * pairControlledBob F
    partialTraceRight (V * (ω ⊗ₖ unit01) * Vᴴ) (0,b) (1,d) =
      η 0 0 * star (η 0 1) * (F 0 0 * aliceDiagonalBlock ω 0 * (F 0 1)ᴴ) b d +
      η 1 0 * star (η 1 1) * (F 1 0 * aliceDiagonalBlock ω 1 * (F 1 1)ᴴ) b d := by
  intro V
  change (∑ k : Qubit, (V * (ω ⊗ₖ unit01) * Vᴴ) ((0,b),k) ((1,d),k)) = _
  have hK (k : Qubit) :
      (V * (ω ⊗ₖ unit01) * Vᴴ) ((0,b),k) ((1,d),k) =
        η k 0 * star (η k 1) * (F k 0 * aliceDiagonalBlock ω k * (F k 1)ᴴ) b d := by
    apply (pair_cross_diagonal_entry V ω b d k).trans
    fin_cases k <;>
      simp only [V, exchange_after_control_entry, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
      simp [aliceDiagonalBlock, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, star_mul'] <;> ring
  simp only [hK, Fin.sum_univ_two]

private theorem conjugate_blocks_of_cross_equality (τ A B C D : QMat)
    (hτ : τ.IsHermitian) (hTr : τ.trace ≠ 0)
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) (hC : Cᴴ * C = 1) (hD : Dᴴ * D = 1)
    (hCross : A * τ * Bᴴ = C * τ * Dᴴ) :
    A * τ * Aᴴ = C * τ * Cᴴ ∧ B * τ * Bᴴ = D * τ * Dᴴ := by
  have hCH : τ * τ = τ.trace • τ - τ.det • (1 : QMat) := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Matrix.trace, Matrix.diag_apply, Matrix.det_fin_two,
        Fin.sum_univ_two] <;> ring
  have cancel (U V : QMat) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
      (h : U * (τ * τ) * Uᴴ = V * (τ * τ) * Vᴴ) :
      U * τ * Uᴴ = V * τ * Vᴴ := by
    rw [hCH] at h
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, mul_eq_one_comm.mp hU, mul_eq_one_comm.mp hV] at h
    have he := sub_left_injective h
    ext a b
    exact mul_left_cancel₀ hTr (congrFun (congrFun he a) b)
  have square (U V : QMat) (hV : Vᴴ * V = 1) :
      (U * τ * Vᴴ) * (U * τ * Vᴴ)ᴴ = U * (τ * τ) * Uᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hτ.eq]
    calc
      _ = U * (τ * ((Vᴴ * V) * τ)) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV, Matrix.one_mul]
  have hAdj : B * τ * Aᴴ = D * τ * Cᴴ := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hτ.eq,
      Matrix.mul_assoc] using congrArg Matrix.conjTranspose hCross
  exact ⟨cancel A C hA hC ((square A B hB).symm.trans
      ((congrArg (fun M : QMat => M * Mᴴ) hCross).trans (square C D hD))),
    cancel B D hB hD ((square B A hA).symm.trans
      ((congrArg (fun M : QMat => M * Mᴴ) hAdj).trans (square D C hC)))⟩

/-- Testing the signed product `S * W` forces equality of the two
transported Alice-diagonal Bob blocks at each coordinate of the pair.
`W` may be any admitted word with the stated restriction. -/
theorem eq_tilted_off_phase_exchangeA_pair_controls_equal_diagonal
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (e : Qubit ↪ Bus B) (hOff : h.H (e 0) (e 1) = 0)
    (S W : Gate (Bus B)) (hS : S ∈ ctx.G) (hW : W ∈ ctx.G)
    (η : Qubit → Qubit → ℂ) (hη : ∀ a m, η a m * star (η a m) = 1)
    (F : Qubit → Qubit → QMat) (hF : ∀ a k, (F a k)ᴴ * F a k = 1)
    (hSform : RestrictsToEdge e S (phaseExchange η))
    (hWform : RestrictsToEdge e W (pairControlledBob F)) (k : Qubit) :
    F 0 k * aliceDiagonalBlock ctx.ω.matrix 0 * (F 0 k)ᴴ =
      F 1 k * aliceDiagonalBlock ctx.ω.matrix 1 * (F 1 k)ᴴ := by
  have hOff' : h.H (e 1) (e 0) = 0 := by
    have he := congrFun (congrFun h.hermitian.eq (e 0)) (e 1)
    exact star_eq_zero.mp (by simpa only [Matrix.conjTranspose_apply, hOff] using he)
  have hDiag : aliceDiagonalBlock ctx.ω.matrix 1 = aliceDiagonalBlock ctx.ω.matrix 0 :=
    Matrix.ext (fun b d => (equatorial_diagonal_pair ctx.ω.matrix h.sliceA b d).symm)
  have hSigns := r3_phased_edge_swap_relative_signs ctx h.H h.kernel e
    (hOff.trans hOff'.symm) S hS η hSform
    (fun b d => (equatorial_diagonal_pair ctx.ω.matrix h.sliceA b d).symm)
  have hη0 (a m : Qubit) : η a m ≠ 0 := by
    intro hz
    simpa [hz] using hη a m
  have hx := off_phase_unit_in_kernel ctx h (e 1) (e 0)
    (e.injective.ne (by decide : (1 : Qubit) ≠ 0)) hOff'
  have hm := (ctx.hAnn (S * W) (ctx.hG_mul _ hS _ hW) _ hx).1
  rw [← embed_single e 0 1 1] at hm
  have hRead := edge_restricted_readout e ctx.ω.matrix (S * W)
    (phaseExchange η * pairControlledBob F) (RestrictsToEdge.mul hSform hWform) unit01
  change partialTraceRight ((S * W) * (ctx.ω.matrix ⊗ₖ embedMatrix e unit01) * (S * W)ᴴ) =
    _ at hRead
  rw [hRead] at hm
  let τ := aliceDiagonalBlock ctx.ω.matrix 0
  have hCross : F 0 0 * τ * (F 0 1)ᴴ = F 1 0 * τ * (F 1 1)ᴴ := by
    ext b d
    have he := congrFun (congrFun hm (0,b)) (1,d)
    rw [exchange_after_control_cross, hDiag, hSigns, neg_mul, ← sub_eq_add_neg, ← mul_sub,
      Matrix.zero_apply] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
      (mul_ne_zero (hη0 _ _) (star_ne_zero.mpr (hη0 _ _))))
  have hτ : τ.IsHermitian := by
    ext b d
    exact congrFun (congrFun ctx.ω.positive.isHermitian.eq (0,b)) (0,d)
  have hTr : τ.trace ≠ 0 := by
    change (∑ b, ctx.ω.matrix (0,b) (0,b)) ≠ 0
    rw [equatorial_A_marginal_mass ctx h 0]
    norm_num
  obtain ⟨h0,h1⟩ := conjugate_blocks_of_cross_equality τ (F 0 0) (F 0 1) (F 1 0) (F 1 1)
    hτ hTr (hF _ _) (hF _ _) (hF _ _) (hF _ _) hCross
  rw [hDiag]
  fin_cases k
  · exact h0
  · exact h1

private theorem pair_control_output_entry (F : Qubit → Qubit → QMat)
    (ω : CMatrix Path Path) (ρ : QMat) (p q : Path) (k : Qubit) :
    let C := bobControlledByAlice (fun a => F a k)
    let W := pairControlledBob F
    (W * (ω ⊗ₖ ρ) * Wᴴ) (p,k) (q,k) = (C * ω * Cᴴ) p q * ρ k k := by
  intro C W
  have hL (r : Path) (l : Qubit) :
      (W * (ω ⊗ₖ ρ)) (p,k) (r,l) = (C * ω) p r * ρ k l := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Finset.sum_mul]
    simp [W, C, pairControlledBob, clockOnPair_entry, Matrix.kroneckerMap_apply, ite_mul, mul_assoc]
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Finset.sum_mul]
  simp_rw [hL]
  simp [W, C, pairControlledBob, clockOnPair_entry, Matrix.conjTranspose_apply,
    apply_ite (star : ℂ → ℂ), mul_ite, mul_right_comm]

/-- An admitted terminal that restricts to joint coordinate controls of
Bob is PPT on every positive input supported on an off-phase pair that
admits a phased Alice exchange. The terminal may be a whole local word. -/
theorem eq_tilted_off_phase_exchangeA_pair_controls_ppt
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (e : Qubit ↪ Bus B) (hOff : h.H (e 0) (e 1) = 0)
    (S W : Gate (Bus B)) (hS : S ∈ ctx.G) (hW : W ∈ ctx.G)
    (η : Qubit → Qubit → ℂ) (hη : ∀ a m, η a m * star (η a m) = 1)
    (F : Qubit → Qubit → QMat) (hF : ∀ a k, (F a k)ᴴ * F a k = 1)
    (hSform : RestrictsToEdge e S (phaseExchange η))
    (hWform : RestrictsToEdge e W (pairControlledBob F)) (ρ : QMat) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ embedMatrix e ρ) * Wᴴ))).PosSemidef := by
  have hRead := edge_restricted_readout e ctx.ω.matrix W (pairControlledBob F) hWform ρ
  change partialTraceRight (W * (ctx.ω.matrix ⊗ₖ embedMatrix e ρ) * Wᴴ) = _ at hRead
  rw [hRead]
  apply ppt_of_equal_matter_diagonal_blocks _
    (partialTraceRight_posSemidef
      ((ctx.ω.positive.kronecker hρ).mul_mul_conjTranspose_same (pairControlledBob F)))
  left
  intro b d
  let Q := pairControlledBob F
  let ω := ctx.ω.matrix
  change (∑ k : Qubit, (Q * (ω ⊗ₖ ρ) * Qᴴ) ((0,b),k) ((0,d),k)) =
    ∑ k : Qubit, (Q * (ω ⊗ₖ ρ) * Qᴴ) ((1,b),k) ((1,d),k)
  apply Finset.sum_congr rfl
  intro k _
  rw [pair_control_output_entry, pair_control_output_entry]
  let C := bobControlledByAlice (fun a => F a k)
  have he : aliceDiagonalBlock (C * ω * Cᴴ) 0 = aliceDiagonalBlock (C * ω * Cᴴ) 1 :=
    (bobControlledByAlice_diagonal (fun a => F a k) ω 0).trans
      ((eq_tilted_off_phase_exchangeA_pair_controls_equal_diagonal ctx h e hOff S W hS hW
        η hη F hF hSform hWform k).trans
          (bobControlledByAlice_diagonal (fun a => F a k) ω 1).symm)
  exact congrArg (· * ρ k k) (congrFun (congrFun he b) d)

/-- The odd exchange form makes the reduced matter classical on Alice.
The off-diagonal mediator input vanishes by actual group admission. -/
theorem eq_tilted_off_phase_pair_exchange_controls_ppt
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (e : Qubit ↪ Bus B) (hOff : h.H (e 0) (e 1) = 0)
    (W : Gate (Bus B)) (hW : W ∈ ctx.G)
    (η : Qubit → Qubit → ℂ) (F : Qubit → Qubit → QMat)
    (hWform : RestrictsToEdge e W (phaseExchange η * pairControlledBob F))
    (ρ : QMat) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ embedMatrix e ρ) * Wᴴ))).PosSemidef := by
  let E := phaseExchange η * pairControlledBob F
  let ω := ctx.ω.matrix
  let P := Matrix.diagonal ρ.diag
  let X := embedMatrix e (ρ - P)
  have hOff' : h.H (e 1) (e 0) = 0 := by
    have he := congrFun (congrFun h.hermitian.eq (e 0)) (e 1)
    exact star_eq_zero.mp (by simpa only [Matrix.conjTranspose_apply, hOff] using he)
  have hKer : InQuantumShadowKernel ω ctx.T X := by
    apply (h.kernel X).mpr
    have hDiag (i : Bus B) : X i i = 0 := by
      by_cases hi : i ∈ Set.range e
      · obtain ⟨k, rfl⟩ := hi
        rw [show X = embedMatrix e (ρ - P) from rfl, embedMatrix_image]
        simp [P]
      · exact embedMatrix_off_range e _ i i (Or.inl hi)
    refine ⟨hDiag, ?_⟩
    have hZero (i j : Bus B) : h.H i j * X j i = 0 := by
      by_cases hi : i ∈ Set.range e
      · by_cases hj : j ∈ Set.range e
        · obtain ⟨a,rfl⟩ := hi
          obtain ⟨b,rfl⟩ := hj
          fin_cases a <;> fin_cases b <;> simp [hDiag, hOff, hOff']
        · rw [show X j i = 0 from embedMatrix_off_range e _ j i (Or.inl hj), mul_zero]
      · rw [show X j i = 0 from embedMatrix_off_range e _ j i (Or.inr hi), mul_zero]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hZero]
  have hAnn := (ctx.hAnn W hW X hKer).1
  have hRead := edge_restricted_readout e ω W E hWform (ρ - P)
  change partialTraceRight (W * (ω ⊗ₖ X) * Wᴴ) = _ at hRead
  have hTensor : ω ⊗ₖ (ρ - P) = (ω ⊗ₖ ρ) - (ω ⊗ₖ P) := by
    ext i j
    simp [Matrix.kroneckerMap_apply, mul_sub]
  rw [hRead, hTensor, Matrix.mul_sub, Matrix.sub_mul, HeadlineShadowGDecision.partialTraceRight_sub] at hAnn
  have hR := edge_restricted_readout e ω W E hWform ρ
  change partialTraceRight (W * (ω ⊗ₖ embedMatrix e ρ) * Wᴴ) = _ at hR
  rw [hR, sub_eq_zero.mp hAnn]
  let R := partialTraceRight (E * (ω ⊗ₖ P) * Eᴴ)
  change (Classification.partialTranspose R).PosSemidef
  have hP : P.PosSemidef := Matrix.PosSemidef.diagonal (fun a => show 0 ≤ ρ a a from hρ.diag_nonneg)
  have hPos := partialTraceRight_posSemidef ((ctx.ω.positive.kronecker hP).mul_mul_conjTranspose_same E)
  have hOffA (a c b d : Qubit) (hac : a ≠ c) : R (a,b) (c,d) = 0 := by
    have hL (k : Qubit) (q : Path) (l : Qubit) :
        (E * (ω ⊗ₖ P)) ((a,b),k) (q,l) = 0 ∨ a = l := by
      by_cases ha : a = l
      · exact Or.inr ha
      left
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun r _ => ?_
      by_cases hr : r = l
      · subst r
        rcases p with ⟨pA,pB⟩
        simp [E, exchange_after_control_entry, ha]
      · simp [P, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hr]
    change (∑ k : Qubit, (E * (ω ⊗ₖ P) * Eᴴ) ((a,b),k) ((c,d),k)) = 0
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun l _ => ?_
    rcases hL k q l with he | he
    · rw [he, zero_mul]
    · subst l
      rcases q with ⟨qA,qB⟩
      simp [E, Matrix.conjTranspose_apply, exchange_after_control_entry, Ne.symm hac]
  have hPT : partialTransposeA R = R := by
    ext ⟨a,b⟩ ⟨c,d⟩
    by_cases hac : a = c
    · subst c
      rfl
    · change R (c,b) (a,d) = R (a,b) (c,d)
      rw [hOffA c a b d (Ne.symm hac), hOffA a c b d hac]
  rw [partialTranspose_eq_transpose_partialTransposeA, hPT]
  exact hPos.transpose

private theorem routed_edge_even (F : Qubit → Qubit → QMat) :
    routedEdge false F = pairControlledBob F := by
  ext ⟨⟨a,b⟩,k⟩ ⟨⟨c,d⟩,l⟩
  by_cases ha : a = c <;> by_cases hk : k = l <;>
    simp [routedEdge, edgeTwist, pairControlledBob, clockOnPair_entry, bobControlledByAlice, ha, hk]

private theorem routed_edge_odd (F : Qubit → Qubit → QMat) :
    routedEdge true F = phaseExchange (fun _ _ => 1) * pairControlledBob F := by
  ext ⟨⟨a,b⟩,k⟩ ⟨⟨c,d⟩,l⟩
  by_cases ha : a = l <;> by_cases hk : k = c <;>
    simp [routedEdge, edgeTwist, exchange_after_control_entry, ha, hk]

/-- Products of arbitrary admitted pair restrictions with either routing
parity are PPT on the pair whenever the group also admits a phased Alice
exchange there. Each routing block may depend on both input labels. -/
theorem eq_tilted_off_phase_routed_pair_word_ppt
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (e : Qubit ↪ Bus B) (hOff : h.H (e 0) (e 1) = 0)
    (S : Gate (Bus B)) (hS : S ∈ ctx.G)
    (η : Qubit → Qubit → ℂ) (hη : ∀ a m, η a m * star (η a m) = 1)
    (hSform : RestrictsToEdge e S (phaseExchange η))
    (word : List (Gate (Bus B)))
    (hWord : ∀ W ∈ word, W ∈ ctx.G ∧
      ∃ (p : Bool) (F : Qubit → Qubit → QMat),
        (∀ a k, (F a k)ᴴ * F a k = 1) ∧ RestrictsToEdge e W (routedEdge p F))
    (ρ : QMat) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (word.prod * (ctx.ω.matrix ⊗ₖ embedMatrix e ρ) * word.prodᴴ))).PosSemidef := by
  have hProduct (ws : List (Gate (Bus B)))
      (hw : ∀ W ∈ ws, W ∈ ctx.G ∧ ∃ (p : Bool) (F : Qubit → Qubit → QMat),
        (∀ a k, (F a k)ᴴ * F a k = 1) ∧ RestrictsToEdge e W (routedEdge p F)) :
      ws.prod ∈ ctx.G ∧ ∃ (p : Bool) (F : Qubit → Qubit → QMat),
        (∀ a k, (F a k)ᴴ * F a k = 1) ∧ RestrictsToEdge e ws.prod (routedEdge p F) := by
    induction ws with
    | nil =>
      refine ⟨ctx.hG_one, false, fun _ _ => 1, fun _ _ => by simp, ?_⟩
      simpa only [List.prod_nil, routedEdge_one] using restrictsToEdge_one e
    | cons W ws ih =>
      obtain ⟨hW,q,U,hU,hWU⟩ := hw W (List.mem_cons_self ..)
      obtain ⟨hws,p,V,hV,hWV⟩ := ih (fun Z hZ => hw Z (List.mem_cons_of_mem _ hZ))
      let F (a k : Qubit) := U (edgeTwist p a k).1 (edgeTwist p a k).2 * V a k
      refine ⟨ctx.hG_mul _ hW _ hws, q ^^ p, F, fun a k => ?_, ?_⟩
      · simp only [F, Matrix.conjTranspose_mul, ← Matrix.mul_assoc]
        simpa only [Matrix.mul_assoc, hU, Matrix.one_mul] using hV a k
      · simpa only [List.prod_cons, routedEdge_mul, F] using RestrictsToEdge.mul hWU hWV
  obtain ⟨hG,p,F,hF,hR⟩ := hProduct word hWord
  cases p with
  | false =>
    rw [routed_edge_even] at hR
    exact eq_tilted_off_phase_exchangeA_pair_controls_ppt ctx h e hOff S word.prod hS hG
      η hη F hF hSform hR ρ hρ
  | true =>
    rw [routed_edge_odd] at hR
    exact eq_tilted_off_phase_pair_exchange_controls_ppt ctx h e hOff word.prod hG
      (fun _ _ => 1) F hR ρ hρ

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchZControl
