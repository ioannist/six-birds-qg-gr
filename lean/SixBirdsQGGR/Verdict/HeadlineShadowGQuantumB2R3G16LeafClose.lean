import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16MixedEqB
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AllLargeClose

/-! Signed edge transport and split-packet charts for the mixed rank-three
G16 branch. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16LeafClose

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full
open HeadlineShadowGQuantumB2R3G16AndLe2 HeadlineShadowGQuantumB2R3G16Close
open HeadlineShadowGQuantumB2R3G16Uncond HeadlineShadowGQuantumB2R3G16CloseAll
open HeadlineShadowGQuantumB2R3G16MixedEqB HeadlineShadowGQuantumB2R3G16AllLargeClose
open HeadlineShadowGQuantumB2R3G16TiltedUncond

open private r3_gate_obs_in_L_complex from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Full

open private g16_pauli_edge_blocks monomial_effect_at_edge reducedB_isUnit
  monomial_signed_edge_normal_form kronecker_support_diagonal compSet_map_edge_permutation from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Close
open private liftA_mem_swap_iff weightedBusEffect from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2

open private whole_siteB_transport from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Master
open private largeWeight weighted_alice_orbit_shape matching_unique_at from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16MixedEqB
open private Matching matching_map from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Stabilizer
open private component_inside_closed_set from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Close

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "M" => Qubit × B
local notation "QMat" => CMatrix Qubit Qubit
local notation "Gate" => CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))

local notation "Qproj" => fun S : Finset M => (1 : QMat) ⊗ₖ mediatorSupportProj S
local notation "Wproj" => fun S : Finset M => (1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj S

def Active (H : CMatrix M M) (i : M) : Prop := ∃ j, H i j ≠ 0

def LocalColumn (b : Gate) (i k : M) (U : QMat) : Prop :=
  ∀ x j y, b (x,j) (y,i) = if j = k then U x y else 0

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem reverse_edge (H : CMatrix M M) (hH : H.IsHermitian) (i j : M)
    (h : H i j ≠ 0) : H j i ≠ 0 := by
  have he := congrFun (congrFun hH.eq j) i
  change star (H i j) = H j i at he
  rw [← he]
  exact star_ne_zero.mpr h

omit [Nonempty B] in
private theorem localColumn_adjoint (b : Gate) (hR : b * bᴴ = 1) (i k : M) (U : QMat)
    (hU : U * Uᴴ = 1) (h : LocalColumn b i k U) :
    LocalColumn bᴴ k i Uᴴ := by
  have hMatrix (p q : Qubit) (j : M) :
      ∑ t : Qubit, (Uᴴ) q t * b (t,k) (p,j) =
        if j = i then (1 : QMat) q p else 0 := by
    have hL : bᴴ * b = 1 := mul_eq_one_comm.mp hR
    have he := congrFun (congrFun hL (q,i)) (p,j)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at he
    have hSum (t : Qubit) :
        (∑ m : M, star (b (t,m) (q,i)) * b (t,m) (p,j)) =
          star (U t q) * b (t,k) (p,j) := by
      simp only [h t, apply_ite star, star_zero, ite_mul, zero_mul]
      simp
    rw [show (∑ t : Qubit, (Uᴴ) q t * b (t,k) (p,j)) =
      ∑ t : Qubit, ∑ m : M, star (b (t,m) (q,i)) * b (t,m) (p,j) by
        simp_rw [hSum, Matrix.conjTranspose_apply]]
    simp only [Matrix.conjTranspose_apply] at he
    rw [he]
    by_cases hj : j = i
    · subst j
      simp [Matrix.one_apply, Prod.mk.injEq]
    · rw [if_neg hj, Matrix.one_apply_ne (fun hh => hj (congrArg Prod.snd hh).symm)]
  intro x j y
  by_cases hj : j = i
  · subst j
    rw [if_pos rfl, Matrix.conjTranspose_apply, h y k x, if_pos rfl, Matrix.conjTranspose_apply]
  · have hz (t : Qubit) : b (t,k) (x,j) = 0 := by
      have hv : Uᴴ.mulVec (fun q => b (q,k) (x,j)) = 0 := by
        ext q
        simpa [Matrix.mulVec, dotProduct, hj] using hMatrix x q j
      have he := congrArg (U.mulVec ·) hv
      simpa only [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec, Matrix.mulVec_zero] using
        congrFun he t
    simp [Matrix.conjTranspose_apply, hj, hz]

section Transport

variable (ctx : QuantumContext B)
variable (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
  (∀ i, X i i = 0) ∧ (H * X).trace = 0)
variable (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
variable (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
variable (b : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hb : localLiftB b ∈ ctx.G)

include hH hDiag hNe hKern hSlice hg hG hb in
private theorem local_edge_law :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ O : QMat, ∃ t : ℂ,
      ∀ (i j k l : M) (U V : QMat),
        i ≠ j → LocalColumn b i k U → LocalColumn b j l V → H k l ≠ 0 →
        Matrix.trace ((V * reducedA_r3 ctx.swap.ω.matrix * Uᴴ) * O) * (κ * H k l) =
          t * H i j := by
  obtain ⟨P, κ, hκ, hAt⟩ := g16_pauli_edge_blocks ctx H hH hDiag hNe hKern hSlice g hg hG
  let W := localLiftA g * localLiftB b
  refine ⟨κ, hκ, fun O => ?_⟩
  obtain ⟨d, t, ht⟩ := r3_gate_obs_in_L_complex ctx H hDiag hNe hKern W
    (ctx.hG_mul _ hg _ hb) (P ⊗ₖ O)
  refine ⟨t, fun i j k l U V hij hi hj hkl => ?_⟩
  let π (m : M) := if m = i then k else l
  let J (m : M) := if m = i then U else V
  have hi' : ∀ x m y, b (x,m) (y,i) = if m = π i then J i x y else 0 := by
    intro x m y
    simpa only [π, J, if_pos rfl] using hi x m y
  have hj' : ∀ x m y, b (x,m) (y,j) = if m = π j then J j x y else 0 := by
    intro x m y
    simpa only [π, J, if_neg hij.symm] using hj x m y
  have hAt' : ∀ a d, (gᴴ * (P ⊗ₖ (1 : CMatrix M M)) * g) (a,π i) (d,π j) =
      (1 : QMat) a d * (κ * H k l) := by
    simpa [π, hij.symm] using hAt k l hkl
  have he := congrFun (congrFun ht i) j
  change weightedBusEffect ctx.ω.matrix (Wᴴ * ((P ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)) * W) i j =
    (Matrix.diagonal d + t • H) i j at he
  rw [show W = localLiftA g * localLiftB b from rfl,
    monomial_effect_at_edge ctx g b π J P O i j _ hi' hj' hAt'] at he
  simpa [J, hij, hij.symm, Matrix.diagonal_apply_ne _ hij, smul_eq_mul] using he

include hH hDiag hNe hKern hSlice hg hG hb in
private theorem local_edge_pull
    (i j k l : M) (U V : QMat) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hi : LocalColumn b i k U) (hj : LocalColumn b j l V) (hij : i ≠ j)
    (hkl : H k l ≠ 0) : H i j ≠ 0 := by
  obtain ⟨κ, hκ, hLaw⟩ := local_edge_law ctx H hH hDiag hNe hKern hSlice g hg hG b hb
  obtain ⟨t, ht⟩ := hLaw (U * Vᴴ)
  have he := ht i j k l U V hij hi hj hkl
  have hProd : (V * reducedA_r3 ctx.swap.ω.matrix * Uᴴ) * (U * Vᴴ) =
      V * reducedA_r3 ctx.swap.ω.matrix * Vᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul]
  rw [hProd, Matrix.trace_mul_comm, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul,
    reducedA_r3_trace_one ctx.swap.ω, one_mul] at he
  exact fun hz => mul_ne_zero hκ hkl (by simpa [hz] using he)

include hH hDiag hNe hKern hSlice hg hG hb in
private theorem local_edge_graph
    (i j k l : M) (U V : QMat) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hi : LocalColumn b i k U) (hj : LocalColumn b j l V) (hij : i ≠ j) (hkl : k ≠ l) :
    H k l ≠ 0 ↔ H i j ≠ 0 := by
  have hR := localLiftA_unitary_right b
    (ctx.swap.hG_unit _ ((liftA_mem_swap_iff ctx b).mpr hb)).2
  have hb' : localLiftB bᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftB_conjTranspose]
    exact ctx.hG_adj _ hb
  have hUR := mul_eq_one_comm.mp hU
  have hVR := mul_eq_one_comm.mp hV
  refine ⟨local_edge_pull ctx H hH hDiag hNe hKern hSlice g hg hG b hb i j k l U V hU hV hi hj hij,
    ?_⟩
  exact local_edge_pull ctx H hH hDiag hNe hKern hSlice g hg hG bᴴ hb'
    k l i j Uᴴ Vᴴ (by simpa using hUR) (by simpa using hVR)
    (localColumn_adjoint b hR i k U hUR hi) (localColumn_adjoint b hR j l V hVR hj) hkl

include hH hDiag hNe hKern hSlice hg hG hb in
/-- The signed edge probe needs the Bob column formula only at active labels.
Every norm comparison uses the two local endpoint columns of its edge. -/
private theorem active_permutation_signed_edge_norm
    (hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix))
    (π : M ≃ M) (U : M → QMat) (hU : ∀ i, (U i)ᴴ * U i = 1)
    (hActive : ∀ i, Active H (π i) ↔ Active H i)
    (hCols : ∀ i, Active H i → LocalColumn b i (π i) (U i)) :
    ∀ i j, ‖H (π i) (π j)‖ = ‖H i j‖ := by
  have hBoth (i j : M) : H (π i) (π j) ≠ 0 ↔ H i j ≠ 0 := by
    by_cases hij : i = j
    · subst j
      simp [hDiag]
    by_cases hi : Active H i
    · by_cases hj : Active H j
      · exact local_edge_graph ctx H hH hDiag hNe hKern hSlice g hg hG b hb
          i j (π i) (π j) (U i) (U j) (hU i) (hU j) (hCols i hi) (hCols j hj)
          hij (π.injective.ne hij)
      · exact iff_of_false (fun he => hj ((hActive j).mp ⟨π i, reverse_edge H hH _ _ he⟩))
          (fun he => hj ⟨i, reverse_edge H hH _ _ he⟩)
    · exact iff_of_false (fun he => hi ((hActive i).mp ⟨π j, he⟩)) (fun he => hi ⟨j, he⟩)
  obtain ⟨κ, hκ, hLaw⟩ := local_edge_law ctx H hH hDiag hNe hKern hSlice g hg hG b hb
  obtain ⟨s,t,hst⟩ : ∃ i j, H i j ≠ 0 := by
    by_contra hn
    push_neg at hn
    exact hNe (Matrix.ext hn)
  let σ := reducedA_r3 ctx.swap.ω.matrix
  let r (i j : M) := H (π i) (π j) / H i j
  let R := r s t • (U t * σ * (U s)ᴴ)
  have hPair (O : QMat) : ∃ τ : ℂ, ∀ i j, H i j ≠ 0 →
      Matrix.trace ((U j * σ * (U i)ᴴ) * O) * (κ * H (π i) (π j)) = τ * H i j := by
    obtain ⟨τ, hτ⟩ := hLaw O
    refine ⟨τ, fun i j hij => ?_⟩
    exact hτ i j (π i) (π j) (U i) (U j) (fun he => hij (he ▸ hDiag i))
      (hCols i ⟨j,hij⟩) (hCols j ⟨i,reverse_edge H hH _ _ hij⟩) ((hBoth _ _).mpr hij)
  have hR (i j : M) (hij : H i j ≠ 0) : r i j • (U j * σ * (U i)ᴴ) = R := by
    apply sub_eq_zero.mp
    apply eq_zero_of_trace_mul_eq_zero
    intro O
    obtain ⟨τ, hτ⟩ := hPair O
    have h₁ := hτ i j hij
    have h₂ := hτ s t hst
    simp only [R, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, r]
    apply sub_eq_zero.mpr
    field_simp [hij, hst]
    apply mul_left_cancel₀ hκ
    linear_combination H s t * h₁ - H i j * h₂
  exact (monomial_signed_edge_normal_form H hH hNe π U hU σ R
    (reducedA_r3_posSemidef ctx.swap.ω) (reducedB_isUnit ctx hrB)
    (reducedA_r3_trace_one ctx.swap.ω) hBoth hR).1

end Transport

omit [Fintype B] [Nonempty B] in
private theorem localColumn_target_unique (b : Gate) (i j k : M) (U V : QMat)
    (hU : Uᴴ * U = 1) (hj : LocalColumn b i j U) (hk : LocalColumn b i k V) : j = k := by
  by_contra hn
  have hz : U = 0 := by
    ext x y
    have he := (hj x j y).symm.trans (hk x j y)
    simpa only [if_pos rfl, if_neg hn, Matrix.zero_apply] using he
  rw [hz, Matrix.conjTranspose_zero, Matrix.zero_mul] at hU
  exact zero_ne_one hU

section ActiveReturn

variable (ctx : QuantumContext B)
variable (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
  (∀ i, X i i = 0) ∧ (H * X).trace = 0)
variable (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
variable (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
variable (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
variable (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)

include hH hDiag hNe hKern hSlice hr hg hG in
/-- A Bob letter with local columns at all active labels permutes the
active labels and preserves all phase edge norms. Its spectator columns
may still split. -/
theorem r3_g16_active_local_bob_permutation
    (b : Gate) (hb : localLiftB b ∈ ctx.G)
    (hLocal : ∀ i, Active H i → ∃ (k : M) (U : QMat), Uᴴ * U = 1 ∧ LocalColumn b i k U) :
    ∃ (π : M ≃ M) (U : M → QMat),
      (∀ i, (U i)ᴴ * U i = 1) ∧
      (∀ i, Active H i → LocalColumn b i (π i) (U i)) ∧
      ∀ i j, ‖H (π i) (π j)‖ = ‖H i j‖ := by
  let L := {i : M // Active H i}
  letI : Fintype L := Fintype.ofFinite L
  have hLocal' (i : L) := hLocal i.val i.property
  choose dest U hU hCol using hLocal'
  have hBR := localLiftA_unitary_right b
    (ctx.swap.hG_unit _ ((liftA_mem_swap_iff ctx b).mpr hb)).2
  have hDest : Function.Injective dest := by
    intro i j h
    have hi := localColumn_adjoint b hBR i.val (dest i) (U i) (mul_eq_one_comm.mp (hU i)) (hCol i)
    have hj := localColumn_adjoint b hBR j.val (dest j) (U j) (mul_eq_one_comm.mp (hU j)) (hCol j)
    rw [← h] at hj
    exact Subtype.ext (localColumn_target_unique bᴴ _ _ _ _ _
      (by simpa using mul_eq_one_comm.mp (hU i)) hi hj)
  have hActive (i : L) : Active H (dest i) := by
    obtain ⟨j,hij⟩ := i.property
    let j' : L := ⟨j, i.val, reverse_edge H hH _ _ hij⟩
    have hne : i.val ≠ j := fun he => hij (he ▸ hDiag i.val)
    have hij' : i ≠ j' := fun he => hne (congrArg Subtype.val he)
    exact ⟨dest j', (local_edge_graph ctx H hH hDiag hNe hKern hSlice g hg hG b hb
      i.val j (dest i) (dest j') (U i) (U j') (hU i) (hU j') (hCol i) (hCol j') hne
      (hDest.ne hij')).mpr hij⟩
  let f (i : L) : L := ⟨dest i,hActive i⟩
  have hf : Function.Injective f := fun _ _ he => hDest (congrArg Subtype.val he)
  let e : L ≃ L := Equiv.ofBijective f ⟨hf, Finite.injective_iff_surjective.mp hf⟩
  let inc : L ↪ M := ⟨Subtype.val, Subtype.val_injective⟩
  let π := Equiv.Perm.viaFintypeEmbedding e inc
  let V (i : M) : QMat := if hi : Active H i then U ⟨i,hi⟩ else 1
  have hπ (i : L) : π i.val = dest i := Equiv.Perm.viaFintypeEmbedding_apply_image e inc i
  have hIff (i : M) : Active H (π i) ↔ Active H i := by
    by_cases hi : Active H i
    · have hπi := hπ ⟨i,hi⟩
      rw [hπi]
      exact iff_of_true (hActive ⟨i,hi⟩) hi
    · have hn : i ∉ Set.range inc := fun ⟨j,h⟩ => hi (h ▸ j.property)
      rw [show π i = i from Equiv.Perm.viaFintypeEmbedding_apply_notMem_range e inc hn]
  have hV (i : M) : (V i)ᴴ * V i = 1 := by
    by_cases hi : Active H i
    · simpa only [V, dif_pos hi] using hU ⟨i,hi⟩
    · simp [V, hi]
  have hCols (i : M) (hi : Active H i) : LocalColumn b i (π i) (V i) := by
    rw [hπ ⟨i,hi⟩]
    simpa only [V, dif_pos hi] using hCol ⟨i,hi⟩
  have hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix) := by
    change 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 (swapPathMatrix ctx.ω.matrix))
    rwa [finrank_sliceSubspaceA_r3_swap]
  exact ⟨π,V,hV,hCols,active_permutation_signed_edge_norm
    ctx H hH hDiag hNe hKern hSlice g hg hG b hb hrB π V hV hIff hCols⟩

include hH hDiag hNe hKern hSlice hr c hc hg hG in
/-- For an admitted equatorial Bob letter, the signed edge norm is determined
by local column data at the two endpoints. The active dichotomy supplies
locality on the rest of the nonisolated support. -/
theorem r3_g16_monomial_siteB_signed_edge_transport_local_endpoints
    (hEqB : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (b : Gate) (hb : localLiftB b ∈ ctx.G)
    (i j k l : M) (hij : H i j ≠ 0)
    (U V : QMat) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hi : LocalColumn b i k U) (hj : LocalColumn b j l V) :
    ‖H k l‖ = ‖H i j‖ := by
  obtain ⟨S,_,hS,_,hCase⟩ := r3_g16_equatorialB_active_split_saturated ctx H hH hDiag hNe
    hKern hSlice hr c hc g hg hG hEqB b hb
  have hLocal (x : M) (hx : Active H x) :
      ∃ (y : M) (R : QMat), Rᴴ * R = 1 ∧ LocalColumn b x y R := by
    rcases hCase with hAll | hAll
    · obtain ⟨z,hxz⟩ := hx
      obtain ⟨y,R,hL,_,hC⟩ := hS.1 x (hAll x z hxz).1
      exact ⟨y,R,hL,hC⟩
    · obtain ⟨_,color,m₀,m₁,f₀,f₁,_,_,_,_,hm,hf₀,hf₁,_,_,_,hc₀,hc₁,_,_⟩ :=
        hS.2 i (hAll i j hij).1
      have hk₀ : m₀ = k := by
        by_contra hn
        have h := (hi color m₀ 0).symm.trans (hc₀ color m₀)
        rw [if_neg hn, if_pos ⟨rfl,rfl⟩] at h
        simp [← h] at hf₀
      have hk₁ : m₁ = k := by
        by_contra hn
        have h := (hi color m₁ 1).symm.trans (hc₁ color m₁)
        rw [if_neg hn, if_pos ⟨rfl,rfl⟩] at h
        simp [← h] at hf₁
      exact (hm (hk₀.trans hk₁.symm)).elim
  obtain ⟨π,W,_,hCols,hNorm⟩ := r3_g16_active_local_bob_permutation ctx H hH hDiag hNe
    hKern hSlice hr g hg hG b hb hLocal
  have hi' := localColumn_target_unique b i k (π i) U (W i) hU hi (hCols i ⟨j,hij⟩)
  have hj' := localColumn_target_unique b j l (π j) V (W j) hV hj
    (hCols j ⟨i,reverse_edge H hH _ _ hij⟩)
  simpa only [hi', hj'] using hNorm i j

omit [Nonempty B] in
private theorem local_support_transport (b : Gate) (hb : b * bᴴ = 1)
    (π : M ≃ M) (U : M → QMat) (hU : ∀ i, (U i)ᴴ * U i = 1) (S : Finset M)
    (hCols : ∀ i ∈ S, LocalColumn b i (π i) (U i)) :
    b * Qproj S * bᴴ = Qproj (S.map π.toEmbedding) := by
  have hComm : Qproj (S.map π.toEmbedding) * b = b * Qproj S := by
    change ((1 : QMat) ⊗ₖ mediatorSupportProj (S.map π.toEmbedding)) * b =
      b * ((1 : QMat) ⊗ₖ mediatorSupportProj S)
    rw [kronecker_support_diagonal, kronecker_support_diagonal]
    ext ⟨p,j⟩ ⟨q,i⟩
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hi : i ∈ S
    · rw [hCols i hi p j q]
      by_cases hj : j = π i
      · subst j
        simp [Finset.mem_map_equiv, hi]
      · simp [hj]
    · by_cases hj : j ∈ S.map π.toEmbedding
      · obtain ⟨k,hk,h⟩ := Finset.mem_map.mp hj
        have hAdj := localColumn_adjoint b hb k (π k) (U k)
          (mul_eq_one_comm.mp (hU k)) (hCols k hk)
        have hne : i ≠ k := fun hi' => hi (hi'.symm ▸ hk)
        have hzero := hAdj q i p
        rw [if_neg hne, Matrix.conjTranspose_apply, star_eq_zero] at hzero
        have hz : b (p,j) (q,i) = 0 := by simpa only [← h, Equiv.toEmbedding_apply] using hzero
        simp [hz, hi]
      · rw [if_neg hi, if_neg hj, zero_mul, mul_zero]
  rw [← hComm, Matrix.mul_assoc, hb, Matrix.mul_one]

omit [DecidableEq B] [Nonempty B] in
private theorem large_active (d : GraphComp H hH) (hd : 3 ≤ (compSet H hH d).card)
    (i : M) (hi : i ∈ compSet H hH d) : Active H i := by
  unfold Active
  by_contra! h
  have hSub := component_inside_closed_set H hH {i}
    (by simpa using fun j (_ : j ≠ i) => h j) i (by simp)
  have hCard := Finset.card_le_card hSub
  rw [(Finset.mem_filter.mp hi).2, Finset.card_singleton] at hCard
  omega

include hH hDiag hNe hKern hSlice hr c hc hg hG in
/-- In the large-weight guarded family, a word whose Bob letters are local
at active labels reaches the four-label terminal obstruction even when
the spectator columns split. -/
theorem r3_g16_terminal_false_of_active_local_B_and_large_weight_guard
    (hNoThree : ∀ (d : GraphComp H hH), 3 ≤ (compSet H hH d).card →
      ∀ (r : M), r ∈ compSet H hH d →
      ∀ i j x y u v : M, H i j ≠ 0 → H x y ≠ 0 → H u v ≠ 0 →
      (compSet H hH (compOf H hH i)).card = 2 →
      (compSet H hH (compOf H hH x)).card = 2 →
      (compSet H hH (compOf H hH u)).card = 2 →
      let w := ((mediatorSupportProj (compSet H hH d) * H *
        mediatorSupportProj (compSet H hH d)) ^ 2) r r
      H i j * H j i = w → H x y * H y x = w → H u v * H v u = w →
      compOf H hH i = compOf H hH x ∨ compOf H hH i = compOf H hH u ∨
        compOf H hH x = compOf H hH u)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T)
    (hLocal : ∀ b, LocalLetter.siteB b ∈ word →
      ∀ i, Active H i → ∃ (k : M) (U : QMat), Uᴴ * U = 1 ∧ LocalColumn b i k U) :
    False := by
  apply r3_g16_terminal_false_of_alice_orbit_transport ctx H hH hDiag hNe hKern hSlice hr
    c hc g hg hG word hWord hT
  intro b hb S hS
  have hb' : localLiftB b ∈ ctx.G := hWord _ hb
  obtain ⟨π,U,hU,hCols,hNorm⟩ := r3_g16_active_local_bob_permutation ctx H hH hDiag hNe
    hKern hSlice hr g hg hG b hb' (hLocal b hb)
  have hGraph (i j : M) : H (π i) (π j) ≠ 0 ↔ H i j ≠ 0 :=
    norm_ne_zero_iff.symm.trans (by rw [hNorm, norm_ne_zero_iff])
  have hProd (i j : M) : H (π i) (π j) * H (π j) (π i) = H i j * H j i := by
    have herm (x y : M) : H y x = star (H x y) :=
      (congrFun (congrFun hH.eq y) x).symm
    rw [herm (π i) (π j), herm i j]
    simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hNorm]
  have hBR := localLiftA_unitary_right b
    (ctx.swap.hG_unit _ ((liftA_mem_swap_iff ctx b).mpr hb')).2
  have hShape := weighted_alice_orbit_shape ctx H hH hDiag hNe hKern hSlice hr g hg hG hNoThree hS
  refine ⟨S.map π.toEmbedding, ?_, whole_siteB_transport b _ _ ?_⟩
  rcases hShape with
    ⟨d,hd,rfl⟩ | ⟨d,r,hd,hrd,hm⟩
  · obtain ⟨i,hi⟩ := compSet_nonempty H hH d
    have he : (compSet H hH d).map π.toEmbedding = compSet H hH (compOf H hH (π i)) := by
      simpa only [(Finset.mem_filter.mp hi).2] using compSet_map_edge_permutation H hH π hGraph i
    have hLarge : 3 ≤ (compSet H hH (compOf H hH (π i))).card := by
      rw [← he,Finset.card_map]
      exact hd
    exact ⟨_,hLarge,1,by simpa only [localLiftA_one] using ctx.hG_one,by simp [he]⟩
  · let w := largeWeight H hH d r
    have he := matching_unique_at H hH hDiag w (hNoThree d hd r hrd)
      (matching_map H hH π hGraph hProd w hm) hm
    rwa [he]
  apply local_support_transport b hBR π U hU S
  intro i hi
  apply hCols i
  rcases hShape with
    ⟨d,hd,rfl⟩ | ⟨d,r,hd,hrd,hm⟩
  · exact large_active H hH d hd i hi
  · obtain ⟨u,v,x,y,⟨huv,_,_⟩,⟨hxy,_,_⟩,_,rfl⟩ := hm
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with (rfl | rfl) | (rfl | rfl)
    · exact ⟨v,huv⟩
    · exact ⟨u,reverse_edge H hH _ _ huv⟩
    · exact ⟨y,hxy⟩
    · exact ⟨x,reverse_edge H hH _ _ hxy⟩

include hH hDiag hNe hKern hSlice hr c hc hg hG in
/-- Native threshold exclusion in the large-weight guarded active-local branch. -/
theorem quantum_strict_b2_r3_g16_not_gie_of_active_local_B_and_large_weight_guard (m : Model)
    (hNoThree : ∀ (d : GraphComp H hH), 3 ≤ (compSet H hH d).card →
      ∀ (r : M), r ∈ compSet H hH d →
      ∀ i j x y u v : M, H i j ≠ 0 → H x y ≠ 0 → H u v ≠ 0 →
      (compSet H hH (compOf H hH i)).card = 2 →
      (compSet H hH (compOf H hH x)).card = 2 →
      (compSet H hH (compOf H hH u)).card = 2 →
      let w := ((mediatorSupportProj (compSet H hH d) * H *
        mediatorSupportProj (compSet H hH d)) ^ 2) r r
      H i j * H j i = w → H x y * H y x = w → H u v * H v u = w →
      compOf H hH i = compOf H hH x ∨ compOf H hH i = compOf H hH u ∨
        compOf H hH x = compOf H hH u)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T)
    (hLocal : ∀ b, LocalLetter.siteB b ∈ word →
      ∀ i, Active H i → ∃ (k : M) (U : QMat), Uᴴ * U = 1 ∧ LocalColumn b i k U) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (r3_g16_terminal_false_of_active_local_B_and_large_weight_guard ctx H hH hDiag hNe hKern hSlice
    hr c hc g hg hG hNoThree word hWord hT hLocal).elim

end ActiveReturn

/-- A chart of the split columns only. Its output labels form a subset of the
bus, and there is no restriction here on the other columns. -/
structure ActiveSplitPacketChart (b : Gate) (S : Set M) (Packet : Type) where
  input : Packet × Qubit ≃ ↥S
  output : Packet × Qubit ↪ M
  weight : Packet → Qubit → Qubit → ℂ
  weight_ne : ∀ p a r, weight p a r ≠ 0
  column : ∀ p a r v j, b (v,j) (r,(input (p,a)).val) =
    if v = a ∧ j = output (p,r) then weight p a r else 0

omit [Nonempty B] in
theorem activeSplitPacketChart_of_split_or_local (b : Gate) (hUnit : bᴴ * b = 1)
    (S : Set M) (hSplit : IsR3SplitOrLocal b S) :
    ∃ Packet : Type, Nonempty (ActiveSplitPacketChart b S Packet) := by
  have hEach (i : ↥S) := hSplit.2 i.val i.property
  choose mate color m₀ m₁ f₀ f₁ p₀ p₁ h using hEach
  let partner (i : ↥S) : ↥S := ⟨mate i,(h i).2.1⟩
  let route (r : Qubit) (i : ↥S) := if r = 0 then m₀ i else m₁ i
  let phase (r : Qubit) (i : ↥S) := if r = 0 then f₀ i else f₁ i
  have hCols (r v : Qubit) (i : ↥S) (j : M) :
      b (v,j) (r,i.val) = if v = color i ∧ j = route r i then phase r i else 0 := by
    obtain ⟨_, _, _, _, _, _, _, _, h₀, h₁, _, _⟩ := h i
    fin_cases r
    · simpa [route, phase] using h₀ v j
    · simpa [route, phase] using h₁ v j
  have hPhase (r : Qubit) (i : ↥S) : phase r i ≠ 0 := by
    obtain ⟨_, _, _, h₀, h₁, _, _⟩ := h i
    intro hz
    fin_cases r
    · have h0 : f₀ i = 0 := by simpa [phase] using hz
      simp [h0] at h₀
    · have h1 : f₁ i = 0 := by simpa [phase] using hz
      simp [h1] at h₁
  have hMate (i : ↥S) (r : Qubit) :
      color (partner i) = 1 - color i ∧ route r (partner i) = route r i := by
    have hNZ : b (1 - color i, route r i) (r,(partner i).val) ≠ 0 := by
      obtain ⟨_, _, _, _, _, hp₀, hp₁, _, _, _, h₀, h₁⟩ := h i
      fin_cases r
      · have hp : p₀ i ≠ 0 := by intro hp; simp [hp] at hp₀
        simpa [partner, route, h₀] using hp
      · have hp : p₁ i ≠ 0 := by intro hp; simp [hp] at hp₁
        simpa [partner, route, h₁] using hp
    have hs : 1 - color i = color (partner i) ∧ route r i = route r (partner i) := by
      by_contra hn
      exact hNZ (by rw [hCols, if_neg hn])
    exact ⟨hs.1.symm, hs.2.symm⟩
  let μ (t : Qubit × ↥S) := (color t.2, route t.1 t.2)
  have hMon (x : Qubit × M) (y : Qubit × ↥S) :
      b x (y.1,y.2.val) = if x = μ y then phase y.1 y.2 else 0 := by
    rcases x with ⟨v,j⟩
    rcases y with ⟨r,i⟩
    simpa only [μ, Prod.mk.injEq] using hCols r v i j
  have hInj : Function.Injective μ := by
    intro i j hh
    by_contra hn
    have hn' : (i.1,i.2.val) ≠ (j.1,j.2.val) := fun he =>
      hn (Prod.ext (congrArg (fun p : Qubit × M => p.1) he)
        (Subtype.ext (congrArg (fun p : Qubit × M => p.2) he)))
    have he := congrFun (congrFun hUnit (i.1,i.2.val)) (j.1,j.2.val)
    rw [Matrix.mul_apply, Matrix.one_apply_ne hn'] at he
    simp [Matrix.conjTranspose_apply, hMon, hh, apply_ite star, ite_mul] at he
    exact he.elim (hPhase i.1 i.2) (hPhase j.1 j.2)
  let Packet := {i : ↥S // color i = 0}
  let source (t : Packet × Qubit) : ↥S := if t.2 = 0 then t.1.1 else partner t.1.1
  let target (t : Packet × Qubit) := route t.2 t.1.1
  have hInput (p : Packet) (a : Qubit) : color (source (p,a)) = a := by
    fin_cases a
    · simpa [source] using p.2
    · simp [source, (hMate p.1 0).1, p.2]
  have hRoute (p : Packet) (a r : Qubit) : route r (source (p,a)) = route r p.1 := by
    fin_cases a <;> simp [source, (hMate p.1 r).2]
  have hSrcInj : Function.Injective source := by
    rintro ⟨p,a⟩ ⟨q,d⟩ he
    have ha : a = d := by rw [← hInput p a, ← hInput q d, he]
    subst d
    have hDest : route 0 p.1 = route 0 q.1 := by rw [← hRoute p a, ← hRoute q a, he]
    have hz : μ (0,p.1) = μ (0,q.1) := Prod.ext (p.2.trans q.2.symm) hDest
    exact Prod.ext (Subtype.ext (congrArg Prod.snd (hInj hz))) rfl
  have hSrcSurj : Function.Surjective source := by
    intro i
    by_cases h0 : color i = 0
    · exact ⟨(⟨i,h0⟩,0), by simp [source]⟩
    · have h1 : color i = 1 := by
        rcases Fin.eq_zero_or_eq_succ (color i) with he | ⟨n, hn⟩
        · exact (h0 he).elim
        · rw [Fin.eq_zero n] at hn
          exact hn
      have hm : color (partner i) = 0 := by rw [(hMate i 0).1, h1]; decide
      let p : Packet := ⟨partner i, hm⟩
      have hDest : μ (0,source (p,1)) = μ (0,i) :=
        Prod.ext ((hInput p 1).trans h1.symm)
          ((hRoute p 1 0).trans (hMate i 0).2)
      exact ⟨(p,1), congrArg Prod.snd (hInj hDest)⟩
  have hDstInj : Function.Injective target := by
    rintro ⟨p,r⟩ ⟨q,s⟩ he
    have hd : μ (r,p.1) = μ (s,q.1) := Prod.ext (p.2.trans q.2.symm) he
    have hh := hInj hd
    exact Prod.ext (Subtype.ext (congrArg Prod.snd hh)) (congrArg Prod.fst hh)
  let input := Equiv.ofBijective source ⟨hSrcInj,hSrcSurj⟩
  let output : Packet × Qubit ↪ M := ⟨target,hDstInj⟩
  refine ⟨Packet, ⟨⟨input,output,(fun p a r => phase r (source (p,a))),
    (fun p a r => hPhase r (source (p,a))), ?_⟩⟩⟩
  intro p a r v j
  change b (v,j) (r,(source (p,a)).val) =
    if v = a ∧ j = route r p.1 then phase r (source (p,a)) else 0
  rw [hCols, hInput p a, hRoute p a r]

omit [Nonempty B] in
/-- The weight ratio of opposite input colors is a unit phase times Bob Z.
This identity is independent of the chosen packet chart. -/
theorem r3_g16_active_split_chart_signed_weights
    (b : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (S : Set M) (hSplit : IsR3SplitOrLocal b S) {Packet : Type}
    (chart : ActiveSplitPacketChart b S Packet) (p : Packet) :
    ∃ χ : ℂ, χ * star χ = 1 ∧ ∀ u,
      chart.weight p 1 u = χ * (if u = 0 then 1 else -1) * chart.weight p 0 u := by
  obtain ⟨j,a,m₀,m₁,φ₀,φ₁,ψ₀,ψ₁,_,hj,_,hφ₀,hφ₁,hψ₀,hψ₁,hSign,
    hCol₀,hCol₁,hMate₀,hMate₁⟩ := hSplit.2 _ (chart.input (p,0)).property
  have hAt₀ := (chart.column p 0 0 0 (chart.output (p,0))).trans
    (if_pos ⟨rfl,rfl⟩)
  have hAt₁ := (chart.column p 0 1 0 (chart.output (p,1))).trans
    (if_pos ⟨rfl,rfl⟩)
  have he₀ : (0 : Qubit) = a ∧ chart.output (p,0) = m₀ := by
    by_contra hn
    exact chart.weight_ne p 0 0 (hAt₀.symm.trans ((hCol₀ _ _).trans (if_neg hn)))
  obtain ⟨rfl, rfl⟩ := he₀
  have he₁ : chart.output (p,1) = m₁ := by
    by_contra hn
    exact chart.weight_ne p 0 1 (hAt₁.symm.trans ((hCol₁ _ _).trans
      (if_neg (fun h => hn h.2))))
  subst m₁
  obtain ⟨⟨q,e⟩,hJ⟩ := chart.input.surjective ⟨j,hj⟩
  have hj' : (chart.input (q,e)).val = j := congrArg Subtype.val hJ
  subst j
  have hm₀ : b (1, chart.output (p,0)) (0, (chart.input (q,e)).val) = ψ₀ := by
    simpa using hMate₀ 1 (chart.output (p,0))
  have hm : (1 : Qubit) = e ∧ chart.output (p,0) = chart.output (q,0) := by
    by_contra hn
    have hz := (chart.column q e 0 1 (chart.output (p,0))).trans (if_neg hn)
    have ht : ψ₀ = 0 := hm₀.symm.trans hz
    simp [ht] at hψ₀
  obtain ⟨rfl, hq⟩ := hm
  have hpq : p = q := congrArg Prod.fst (chart.output.injective hq)
  subst q
  have hw₀ : chart.weight p 0 0 = φ₀ := by
    simpa using hAt₀.symm.trans (hCol₀ 0 (chart.output (p,0)))
  have hw₁ : chart.weight p 0 1 = φ₁ := by
    simpa using hAt₁.symm.trans (hCol₁ 0 (chart.output (p,1)))
  have hs₀ : chart.weight p 1 0 = ψ₀ := by
    simpa [chart.column] using hm₀
  have hs₁ : chart.weight p 1 1 = ψ₁ := by
    simpa [chart.column] using hMate₁ 1 (chart.output (p,1))
  let χ := ψ₀ * star φ₀
  have hUnit : χ * star χ = 1 := by
    simp only [χ, star_mul, star_star]
    calc
      _ = (ψ₀ * star ψ₀) * (φ₀ * star φ₀) := by ring
      _ = 1 := by rw [hψ₀, hφ₀, mul_one]
  have hRat : ψ₁ * star φ₁ = -χ := by
    have ht := congrArg star hSign
    simpa [χ, star_mul, mul_comm] using ht
  refine ⟨χ,hUnit,?_⟩
  intro u
  fin_cases u
  · change chart.weight p 1 0 = χ * (if (0 : Qubit) = 0 then 1 else -1) * chart.weight p 0 0
    rw [hs₀, hw₀, if_pos rfl, mul_one]
    change ψ₀ = (ψ₀ * star φ₀) * φ₀
    rw [mul_assoc, mul_comm (star φ₀) φ₀, hφ₀, mul_one]
  · change chart.weight p 1 1 = χ * (if (1 : Qubit) = 0 then 1 else -1) * chart.weight p 0 1
    rw [hs₁, hw₁, if_neg (by decide : (1 : Qubit) ≠ 0)]
    calc
      ψ₁ = (ψ₁ * star φ₁) * φ₁ := by
        rw [mul_assoc, mul_comm (star φ₁) φ₁, hφ₁, mul_one]
      _ = χ * (-1) * φ₁ := by rw [hRat, mul_neg_one]


/-- In the split branch the chart output covers every active label, even
when some spectator inputs remain local. -/
theorem r3_g16_active_split_chart_covers
    (ctx : QuantumContext B)
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix))
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (b : Gate) (hb : localLiftB b ∈ ctx.G) (S : Set M) (hSplit : IsR3SplitOrLocal b S)
    (hSat : ∀ i, Active H i → i ∈ S) {Packet : Type} (chart : ActiveSplitPacketChart b S Packet)
    (x : M) (hx : Active H x) :
    x ∈ Set.range chart.output := by
  have hbR := localLiftA_unitary_right b
    (ctx.swap.hG_unit _ ((liftA_mem_swap_iff ctx b).mpr hb)).2
  have hRow := congrFun (congrFun hbR (0,x)) (0,x)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hRow
  obtain ⟨⟨a,u⟩,_,hHit⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (fun hz => by rw [hz] at hRow; exact zero_ne_one hRow)
  have huHit := left_ne_zero_of_mul hHit
  by_cases hu : u ∈ S
  · obtain ⟨⟨p,r⟩,he⟩ := chart.input.surjective ⟨u,hu⟩
    have he' : (chart.input (p,r)).val = u := congrArg Subtype.val he
    have hRoute := chart.column p r a 0 x
    rw [he'] at hRoute
    by_cases h : (0 : Qubit) = r ∧ x = chart.output (p,a)
    · exact ⟨(p,a),h.2.symm⟩
    · exact (huHit (hRoute.trans (if_neg h))).elim
  · obtain ⟨v,V,hV,hVR,hCol⟩ := hSplit.1 u hu
    have hv : x = v := by
      by_contra hn
      exact huHit ((hCol 0 x a).trans (if_neg hn))
    subst v
    obtain ⟨y,hy⟩ := hx
    exact (hy (r3_g16_bob_split_disallows_active_local_output ctx H hH hDiag hNe hKern
      hSlice g hg hG b hb S hSplit hrB x y (hSat x ⟨y,hy⟩) hy u hu x V hV hVR hCol y)).elim

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16LeafClose
