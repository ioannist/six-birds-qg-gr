import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Stabilizer
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AllLargeClose

/-! Mixed-size strict rank-three G16 support transport. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 600000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16MixedEqB

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full
open HeadlineShadowGQuantumB2R3G16AndLe2 HeadlineShadowGQuantumB2R3G16Close
open HeadlineShadowGQuantumB2R3G16Uncond HeadlineShadowGQuantumB2R3G16CloseAll

open HeadlineShadowGQuantumB2R3G16TiltedUncond

open private compSet_map_edge_permutation signed_probe_row_zero fixed_B_column_of_mixed_word
  mixed_word_effect_zero_of_fixed_B signed_probe_between_column_blocks reducedB_isUnit from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Close
open private coordinate_support_injective from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Master

open private r3_rank0_Sminus_point_A3_eq from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Full

open private weightedBusEffect liftA_mem_swap_iff from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2

open private EdgePair Matching matching_map g16_image_shape g16_mul_classD classD_mul_g16 from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Stabilizer

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "M" => Qubit × B
local notation "QMat" => CMatrix Qubit Qubit
local notation "Gate" => CMatrix (Qubit × M) (Qubit × M)
local notation "Qproj" => fun S : Finset M => (1 : QMat) ⊗ₖ mediatorSupportProj S


variable (ctx : QuantumContext B)
variable (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
  (∀ i, X i i = 0) ∧ (H * X).trace = 0)
variable (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
variable (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
variable (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
variable (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
variable (lam : ℝ) (hlo : -1 < lam) (hhi : lam < 0)
variable (hSliceB : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
  Y 0 0 + (lam : ℂ) * Y 1 1 = 0)

private def largeWeight (d : GraphComp H hH) (r : M) : ℂ :=
  ((mediatorSupportProj (compSet H hH d) * H *
    mediatorSupportProj (compSet H hH d)) ^ 2) r r

private def NoThreeAt (w : ℂ) : Prop :=
  ∀ i j x y u v : M, H i j ≠ 0 → H x y ≠ 0 → H u v ≠ 0 →
    (compSet H hH (compOf H hH i)).card = 2 →
    (compSet H hH (compOf H hH x)).card = 2 →
    (compSet H hH (compOf H hH u)).card = 2 →
    H i j * H j i = w → H x y * H y x = w → H u v * H v u = w →
    compOf H hH i = compOf H hH x ∨ compOf H hH i = compOf H hH u ∨
      compOf H hH x = compOf H hH u

omit [Nonempty B] in
include hDiag in
private theorem matching_unique_at (w : ℂ) (hNoThree : NoThreeAt H hH w) {S T : Finset M}
    (hS : Matching H hH w S) (hT : Matching H hH w T) : S = T := by
  obtain ⟨i,j,x,y,⟨hij,hsetI,hprodI⟩,⟨hxy,hsetX,hprodX⟩,hne,rfl⟩ := hS
  obtain ⟨u,v,k,l,⟨huv,hsetU,hprodU⟩,⟨hkl,hsetK,hprodK⟩,hne',rfl⟩ := hT
  have cardTwo {a b : M} (h : H a b ≠ 0)
      (hs : compSet H hH (compOf H hH a) = {a,b}) :
      (compSet H hH (compOf H hH a)).card = 2 := by
    rw [hs, Finset.card_pair (show a ≠ b from fun he => h (he ▸ hDiag a))]
  have classify {a b : M} (h : H a b ≠ 0) (hs : compSet H hH (compOf H hH a) = {a,b})
      (hw : H a b * H b a = w) :
      compOf H hH i = compOf H hH a ∨ compOf H hH x = compOf H hH a :=
    (hNoThree i j x y a b hij hxy h (cardTwo hij hsetI) (cardTwo hxy hsetX)
      (cardTwo h hs) hprodI hprodX hw).resolve_left hne
  rw [← hsetI, ← hsetX, ← hsetU, ← hsetK]
  rcases classify huv hsetU hprodU with hu | hu <;>
    rcases classify hkl hsetK hprodK with hk | hk
  · exact (hne' (hu.symm.trans hk)).elim
  · rw [← hu, ← hk]
  · rw [← hu, ← hk, Finset.union_comm]
  · exact (hne' (hu.symm.trans hk)).elim

include hDiag hNe hKern hSlice hr hg hG in
private theorem weighted_alice_orbit_shape
    (hNoThree : ∀ d : GraphComp H hH, 3 ≤ (compSet H hH d).card →
      ∀ r ∈ compSet H hH d, NoThreeAt H hH (largeWeight H hH d r))
    {S : Finset M}
    (hS : AliceOrbit ctx H hH S) :
    (∃ d : GraphComp H hH, 3 ≤ (compSet H hH d).card ∧ S = compSet H hH d) ∨
      ∃ (d : GraphComp H hH) (r : M), 3 ≤ (compSet H hH d).card ∧
        r ∈ compSet H hH d ∧ Matching H hH (largeWeight H hH d r) S := by
  obtain ⟨d,hd,a,ha,hMove⟩ := hS
  obtain ⟨r,hrd⟩ := compSet_nonempty H hH d
  let G16 (q : Gate) (hq : localLiftA q ∈ ctx.G) :=
    IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice q hq).1
  let w := largeWeight H hH d r
  have shape (q : Gate) (hq : localLiftA q ∈ ctx.G) (hQ : G16 q hq) :=
    g16_image_shape ctx H hH hDiag hNe hKern hSlice hr d hd r hrd q hq hQ
  rcases r3_ge3_oneSite_dichotomy ctx hr H hH hDiag hNe hKern hSlice d hd a ha with hDa | hGa
  · have haS : ∃ U, IsR3SplitOrLocal a U :=
      ⟨_,(r3_classD_to_splitOrLocal ctx H hH hDiag hNe hKern hSlice d hd a ha
        (fun v => (hDa v).1) (fun v => (hDa v).2)).1⟩
    by_cases h : ∃ (q : Gate) (hq : localLiftA q ∈ ctx.G) (_ : G16 q hq)
        (e : GraphComp H hH), 3 ≤ (compSet H hH e).card ∧
        q * Qproj (compSet H hH d) * qᴴ = Qproj (compSet H hH e)
    · -- The inverse transport presents d as a G16 image of e.
      obtain ⟨q,hq,hQ,e,he,hTo⟩ := h
      obtain ⟨s,hs⟩ := compSet_nonempty H hH e
      have hq' : localLiftA qᴴ ∈ ctx.G := by
        rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
        exact ctx.hG_adj _ hq
      have hQ' : G16 qᴴ hq' := r3_g16_adj ctx hr H hH hDiag hNe hKern hSlice d hd q hq hQ
      have haq' : localLiftA (a * qᴴ) ∈ ctx.G := by
        rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]
        exact ctx.hG_mul _ ha _ hq'
      have hAQ : G16 (a * qᴴ) haq' :=
        classD_mul_g16 ctx H hH hDiag hNe hKern hSlice hr e he qᴴ a hq' ha hQ' haS haq'
      obtain ⟨T,hT,hShape⟩ :=
        g16_image_shape ctx H hH hDiag hNe hKern hSlice hr e he s hs _ haq' hAQ
      have hu := localLiftA_unitary_left q (ctx.hG_unit _ hq).1
      rw [← hTo, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hT
      have hT' : a * Qproj (compSet H hH d) * aᴴ = Qproj T := by
        simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc qᴴ q, hu, Matrix.one_mul] using hT
      have hEq := coordinate_support_injective (hMove.symm.trans hT')
      rw [hEq]
      exact hShape.imp id (fun hs' => ⟨e,s,he,hs,hs'⟩)
    · -- Every G16 image of d belongs to the same two-edge weight class.
      have hMatch (q : Gate) (hq : localLiftA q ∈ ctx.G) (hQ : G16 q hq) :
          ∃ T, q * Qproj (compSet H hH d) * qᴴ = Qproj T ∧ Matching H hH w T := by
        obtain ⟨T,hT,hShape⟩ := shape q hq hQ
        exact ⟨T,hT,hShape.resolve_left (by rintro ⟨e,he,rfl⟩; exact h ⟨q,hq,hQ,e,he,hT⟩)⟩
      have hga : localLiftA (g * a) ∈ ctx.G := by
        rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]
        exact ctx.hG_mul _ hg _ ha
      have hGA := g16_mul_classD ctx H hH hDiag hNe hKern hSlice hr d hd g a hg ha hG haS hga
      obtain ⟨T,hT,hTM⟩ := hMatch g hg hG
      obtain ⟨U,hU,hUM⟩ := hMatch _ hga hGA
      rw [matching_unique_at H hH hDiag w (hNoThree d hd r hrd) hUM hTM, ← hT,
        Matrix.conjTranspose_mul] at hU
      have heq : g * (Qproj S) * gᴴ = g * Qproj (compSet H hH d) * gᴴ := by
        rw [← hMove, ← hU]
        simp only [Matrix.mul_assoc]
      have hu := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
      have hh := congrArg (fun Z : Gate => gᴴ * Z * g) heq
      have hP : (Qproj S) = Qproj (compSet H hH d) := by
        simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc gᴴ g, hu, Matrix.one_mul,
          Matrix.mul_one] using hh
      exact Or.inl ⟨d,hd,coordinate_support_injective hP⟩
  · obtain ⟨T,hT,hShape⟩ := shape a ha hGa
    rw [coordinate_support_injective (hMove.symm.trans hT)]
    exact hShape.imp id (fun hs => ⟨d,r,hd,hrd,hs⟩)

include hDiag hNe hKern hSlice hr c hc g hg hG hlo hhi hSliceB in
/-- The matching restriction applies only to products read from actual
large-component squares. Other products may occur on arbitrarily many edges. -/
theorem quantum_strict_b2_r3_g16_tiltedB_not_gie_of_no_three_large_weight_edges (m : Model)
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
    (hT : localCircuit word = ctx.T) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine (r3_g16_tiltedB_terminal_false_of_alice_orbit_permutations ctx H hH hDiag hNe hKern hSlice
    hr c hc g hg hG lam hlo hhi hSliceB word hWord hT ?_).elim
  intro b hb π V hV hCols S hS
  have hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix) := by
    change 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 (swapPathMatrix ctx.ω.matrix))
    rwa [finrank_sliceSubspaceA_r3_swap]
  obtain ⟨hNorm,_⟩ := r3_g16_monomial_siteB_signed_edge_transport ctx H hH hDiag hNe hKern hSlice
    hrB g b hg (hWord _ hb) hG π V hV hCols
  have hGraph (i j : M) : H (π i) (π j) ≠ 0 ↔ H i j ≠ 0 :=
    norm_ne_zero_iff.symm.trans (by rw [hNorm, norm_ne_zero_iff])
  have hProd (i j : M) : H (π i) (π j) * H (π j) (π i) = H i j * H j i := by
    have herm (x y : M) : H y x = star (H x y) :=
      (congrFun (congrFun hH.eq y) x).symm
    rw [herm (π i) (π j), herm i j]
    simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hNorm]
  rcases weighted_alice_orbit_shape ctx H hH hDiag hNe hKern hSlice hr g hg hG hNoThree hS with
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

private theorem g16_hermitian_probe
    (ctx : QuantumContext B) (H : CMatrix M M) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG16 : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1) :
    ∃ (P : CMatrix Qubit Qubit) (κ : ℂ), κ ≠ 0 ∧ P.IsHermitian ∧
      ∀ i j, ((∃ k, H i k ≠ 0) ∨ ∃ k, H j k ≠ 0) → i ≠ j → ∀ a b,
        (gᴴ * (P ⊗ₖ (1 : CMatrix M M)) * g) (a, i) (b, j) =
          (1 : CMatrix Qubit Qubit) a b * (κ * H i j) := by
  let pkg := r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg
  let F := pkg.1
  change IsR3G16Gate F at hG16
  obtain ⟨v₁, v₂, v₃, hon, hc₁, hc₂, hb, hc₃, hNoniso, _⟩ := hG16
  refine ⟨pauliVec v₃, ((F.cK v₃ / 2 : ℝ) : ℂ),
    Complex.ofReal_ne_zero.mpr (div_ne_zero hc₃ two_ne_zero), pauliVec_herm v₃, ?_⟩
  have hHerm : (gᴴ * (pauliVec v₃ ⊗ₖ (1 : CMatrix M M)) * g).IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one,
      (pauliVec_herm v₃).eq, Matrix.mul_assoc]
  have forward (i j : M) (hi : ∃ k, H i k ≠ 0) (hne : i ≠ j) (a b : Qubit) :
      (gᴴ * (pauliVec v₃ ⊗ₖ (1 : CMatrix M M)) * g) (a,i) (b,j) =
        (1 : QMat) a b * (((F.cK v₃ / 2 : ℝ) : ℂ) * H i j) := by
    obtain ⟨k,hik⟩ := hi
    have hk : i ≠ k := fun e => hik (e ▸ hDiag i)
    have hc : compOf H hH i = compOf H hH k :=
      (compOf_eq_iff H hH i k).mpr (Relation.ReflTransGen.single ⟨hk, hik⟩)
    obtain ⟨hA, hE⟩ := r3_rank0_Sminus_point_A3_eq F v₁ v₂ v₃ hon hc₁ hc₂
      (hb v₁) (hb v₂) hc₃ i (hNoniso (compOf H hH i) i k rfl hc.symm hik i rfl) j hne
    have hB (x y : M) (hxy : x ≠ y) : F.B v₃ x y = 0 := by
      rw [F.hB, hb, zero_smul, add_zero, Matrix.diagonal_apply_ne _ hxy]
    fin_cases a <;> fin_cases b
    · simpa using (pkg.2.1 v₃ i j).symm.trans hA
    · simpa using (pkg.2.2.1 v₃ i j).symm.trans (hB i j hne)
    · have he := congrFun (congrFun hHerm.eq (1, i)) (0, j)
      rw [Matrix.conjTranspose_apply, ← pkg.2.2.1 v₃ j i, hB j i hne.symm, star_zero] at he
      simpa using he.symm
    · simpa using (pkg.2.2.2 v₃ i j).symm.trans hE
  intro i j h hne a b
  rcases h with hi | hj
  · exact forward i j hi hne a b
  have he := congrFun (congrFun hHerm.eq (a,i)) (b,j)
  rw [Matrix.conjTranspose_apply, forward j i hj hne.symm b a] at he
  rw [← he, star_mul, star_mul]
  have hH' : star (H j i) = H i j := congrFun (congrFun hH.eq i) j
  rw [hH']
  by_cases hab : a = b
  · subst b
    simp [mul_comm]
  · simp [hab,Ne.symm hab]

include hDiag hNe hKern hSlice hg hG in
private theorem split_packet_cannot_touch_local_output
    (b : Gate) (hb : localLiftB b ∈ ctx.G)
    (i j : M) (hij : H i j ≠ 0) (p : Qubit)
    (hi : ∀ a q k, q ≠ p → b (q,k) (a,i) = 0)
    (u v x m₀ m₁ : M) (huv : u ≠ v) (hx₀ : x ≠ m₀) (hx₁ : x ≠ m₁)
    (hm : m₀ ≠ m₁) (V : QMat) (hV : Vᴴ * V = 1)
    (hLocal : ∀ a k r, b (a,k) (r,v) = if k = x then V a r else 0)
    (f₀ f₁ : ℂ) (hf₀ : f₀ ≠ 0) (hf₁ : f₁ ≠ 0)
    (h₀ : ∀ a k, b (a,k) (0,u) = if a = 1 - p ∧ k = m₀ then f₀ else 0)
    (h₁ : ∀ a k, b (a,k) (1,u) = if a = 1 - p ∧ k = m₁ then f₁ else 0)
    (hActive : ∃ t, H x t ≠ 0)
    (hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix)) :
    H m₀ x = 0 ∧ H m₁ x = 0 := by
  obtain ⟨P,κ,hκ,_,hPauli⟩ := g16_hermitian_probe ctx H hH hDiag hNe hKern hSlice g hg hG
  let W := localLiftA g * localLiftB b
  let σ := reducedA_r3 ctx.swap.ω.matrix
  let d : Qubit := 1 - p
  have hdp : d ≠ p := by dsimp [d]; fin_cases p <;> decide
  have hdu (a q : Qubit) (k : M) (hq : q ≠ d) : b (q,k) (a,u) = 0 := by
    fin_cases a
    · simp [h₀,d,hq]
    · simp [h₁,d,hq]
  have hZero (O : QMat) :
      weightedBusEffect ctx.ω.matrix (Wᴴ * ((P ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)) * W) u v = 0 := by
    let E : QMat := fun a r => if a = p then 0 else O a r
    let F : QMat := fun a r => if a = p then O a r else 0
    have hE := signed_probe_row_zero ctx H hDiag hNe hKern g b hg hb P E i j hij p hi
      (fun r => by simp [E]) u v huv
    have hF := mixed_word_effect_zero_of_fixed_B ctx W P F u v d
      (fixed_B_column_of_mixed_word g b u d hdu) (fun r => by simp [F,hdp])
    have hSum : O = E + F := by ext a r; by_cases ha : a = p <;> simp [E,F,ha]
    rw [hSum, Matrix.kronecker_add, Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul]
    simpa only [W, weightedBusEffect, Matrix.add_apply, mul_add, Finset.sum_add_distrib,
      hE,hF,zero_add] using congrArg₂ (· + ·) hE hF
  let L (m : M) : QMat := Matrix.of fun a r => b (a,m) (r,u)
  have hc : ∀ O : QMat, (V * σ *
      ((κ * H m₀ x) • (L m₀)ᴴ + (κ * H m₁ x) • (L m₁)ᴴ) * O).trace = 0 := by
    intro O
    have h := signed_probe_between_column_blocks ctx g b H P O κ u v {m₀,m₁} {x}
      (by
        intro a r k hk
        have hkm₀ : k ≠ m₀ := fun e => hk (e ▸ Finset.mem_insert_self _ _)
        have hkm₁ : k ≠ m₁ := fun e => hk (e ▸ by simp)
        fin_cases r
        · simp [h₀,hkm₀]
        · simp [h₁,hkm₁])
      (by intro a r k hk; simp [hLocal,show k ≠ x by simpa using hk])
      (by
        intro k hk l hl a r
        have he := Finset.mem_singleton.mp hl
        subst l
        have hkx : k ≠ x := fun e => by
          subst k
          simp [hx₀,hx₁] at hk
        exact hPauli k x (.inr hActive) hkx a r)
    dsimp only at h
    rw [Finset.sum_insert (Finset.notMem_singleton.mpr hm)] at h
    simp only [Finset.sum_singleton] at h
    have he : (Matrix.of fun a r : Qubit => b (a,x) (r,v)) = V := by
      ext a r
      simp [hLocal]
    rw [he] at h
    simpa only [σ,L,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_assoc] using h.symm.trans (hZero O)
  have hCancel := eq_zero_of_trace_mul_eq_zero _ hc
  have hJ : IsUnit (V * σ) := (IsUnit.of_mul_eq_one Vᴴ (mul_eq_one_comm.mp hV)).mul
    (reducedB_isUnit ctx hrB)
  obtain ⟨J,hJ⟩ := hJ
  rw [← hJ] at hCancel
  have hCancel' := congrArg (fun Z : QMat => (J⁻¹).val * Z) hCancel
  simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, Matrix.mul_zero] at hCancel'
  constructor
  · have hh := congrFun (congrFun hCancel' 0) d
    have hh' : (κ * H m₀ x) * star f₀ = 0 := by
      simpa [L,Matrix.conjTranspose_apply,h₀,hm.symm,d] using hh
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hh').resolve_right (star_ne_zero.mpr hf₀))).resolve_left hκ
  · have hh := congrFun (congrFun hCancel' 1) d
    have hh' : (κ * H m₁ x) * star f₁ = 0 := by
      simpa [L,Matrix.conjTranspose_apply,h₁,hm,d] using hh
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hh').resolve_right (star_ne_zero.mpr hf₁))).resolve_left hκ

include hDiag hNe hKern hSlice hg hG in
/-- A split at a nonisolated input forbids a local preimage of any nonisolated
output. A single fixed Bob row on an input edge is enough for the probe. -/
theorem r3_g16_bob_split_disallows_active_local_output
    (b : Gate) (hb : localLiftB b ∈ ctx.G) (S : Set M) (hSp : IsR3SplitOrLocal b S)
    (hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix))
    (i j : M) (hi : i ∈ S) (hij : H i j ≠ 0)
    (v : M) (hv : v ∉ S) (x : M) (V : QMat) (hV : Vᴴ * V = 1) (hVR : V * Vᴴ = 1)
    (hLocal : ∀ a k r, b (a,k) (r,v) = if k = x then V a r else 0) :
    ∀ y, H x y = 0 := by
  intro y
  by_contra hEdge
  have hxy : x ≠ y := fun e => hEdge (e ▸ hDiag x)
  have hbR := localLiftA_unitary_right b (ctx.swap.hG_unit _
    ((liftA_mem_swap_iff ctx b).mpr hb)).2
  have hSat := (r3_3B2_g_row_sat b hbR S hSp).1 v hv x V hVR hLocal
  have hRow := congrFun (congrFun hbR (0,y)) (0,y)
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply_eq] at hRow
  obtain ⟨⟨a,u⟩,_,hHit⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (fun z => by rw [z] at hRow; exact zero_ne_one hRow)
  have huHit := left_ne_zero_of_mul hHit
  by_cases hu : u ∈ S
  · obtain ⟨_,p,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hi₀,hi₁,_,_⟩ := hSp.2 i hi
    have hiCol (a q : Qubit) (k : M) (hq : q ≠ p) : b (q,k) (a,i) = 0 := by
      fin_cases a
      · simp [hi₀,hq]
      · simp [hi₁,hq]
    obtain ⟨w,r,m₀,m₁,f₀,f₁,g₀,g₁,hwu,hw,hm,hf₀,hf₁,hg₀,hg₁,_,hu₀,hu₁,hw₀,hw₁⟩ :=
      hSp.2 u hu
    have hNZ (z : ℂ) (hz : z * star z = 1) : z ≠ 0 := fun h => by simp [h] at hz
    have hym : y = m₀ ∨ y = m₁ := by
      by_contra h
      push_neg at h
      fin_cases a
      · exact huHit (by simp [hu₀,h.1])
      · exact huHit (by simp [hu₁,h.2])
    have hx₀ : x ≠ m₀ := by
      intro e
      exact hNZ f₀ hf₀ (by simpa [e,hu₀] using hSat r 0 u (ne_of_mem_of_not_mem hu hv))
    have hx₁ : x ≠ m₁ := by
      intro e
      exact hNZ f₁ hf₁ (by simpa [e,hu₁] using hSat r 1 u (ne_of_mem_of_not_mem hu hv))
    have hz : H m₀ x = 0 ∧ H m₁ x = 0 := by
      by_cases h : r = p
      · subst r
        exact split_packet_cannot_touch_local_output ctx H hH hDiag hNe hKern hSlice g hg hG
          b hb i j hij p hiCol w v x m₀ m₁ (ne_of_mem_of_not_mem hw hv) hx₀ hx₁ hm
          V hV hLocal g₀ g₁ (hNZ _ hg₀) (hNZ _ hg₁) hw₀ hw₁ ⟨y,hEdge⟩ hrB
      · have he : r = 1 - p := by fin_cases r <;> fin_cases p <;> first | rfl | exact (h rfl).elim
        exact split_packet_cannot_touch_local_output ctx H hH hDiag hNe hKern hSlice g hg hG
          b hb i j hij p hiCol u v x m₀ m₁ (ne_of_mem_of_not_mem hu hv) hx₀ hx₁ hm
          V hV hLocal f₀ f₁ (hNZ _ hf₀) (hNZ _ hf₁) (by simpa only [he] using hu₀)
          (by simpa only [he] using hu₁) ⟨y,hEdge⟩ hrB
    have hReverse : H y x = 0 := by
      rcases hym with he | he
      · simpa only [he] using hz.1
      · simpa only [he] using hz.2
    exact hEdge ((congrFun (congrFun hH.eq x) y).symm.trans (by simp [Matrix.conjTranspose_apply,hReverse]))
  · obtain ⟨t,U,hU,_,hCols⟩ := hSp.1 u hu
    have hyt : y = t := by by_contra h; exact huHit (by simp [hCols,h])
    subst t
    have huv : v ≠ u := fun h => huHit (by simp [← h,hLocal,hxy.symm])
    exact r3_g16_siteB_no_split_of_local_edge_preimage ctx H hH hDiag hNe hKern hSlice hrB
      g b hg hb hG S hSp v u x y huv hEdge V U hV hU hLocal hCols i j hij hi

omit [Nonempty B] in
private theorem adjoint_local_column
    (b : Gate) (S S' : Set M) (hSp : IsR3SplitOrLocal b S)
    (hSp' : IsR3SplitOrLocal bᴴ S') (hb : bᴴ * b = 1)
    (x : M) (hx : x ∉ S') :
    ∃ (v : M) (V : QMat), v ∉ S ∧ Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      ∀ a k r, b (a,k) (r,v) = if k = x then V a r else 0 := by
  obtain ⟨v,U,hU,hUR,hCols⟩ := hSp'.1 x hx
  have hb' : bᴴ * bᴴᴴ = 1 := by simpa only [Matrix.conjTranspose_conjTranspose] using hb
  have hRows := (r3_3B2_g_row_sat bᴴ hb' S' hSp').1 x hx v U hUR hCols
  have hCol (a : Qubit) (k : M) (r : Qubit) :
      b (a,k) (r,v) = if k = x then Uᴴ a r else 0 := by
    by_cases hk : k = x
    · subst k
      have hh := congrArg star (hCols r v a)
      simpa only [Matrix.conjTranspose_apply,star_star,if_pos rfl] using hh
    · have hh := congrArg star (hRows r a k hk)
      simpa only [Matrix.conjTranspose_apply,star_star,star_zero,if_neg hk] using hh
  refine ⟨v,Uᴴ,?_,by simpa using hUR,by simpa using hU,hCol⟩
  intro hv
  obtain ⟨_,p,m₀,m₁,f₀,f₁,_,_,_,_,hm,hf₀,hf₁,_,_,_,h₀,h₁,_,_⟩ := hSp.2 v hv
  have hm₀ : m₀ = x := by
    by_contra hn
    have hh := hCol p m₀ 0
    rw [if_neg hn, h₀, if_pos ⟨rfl,rfl⟩] at hh
    simp [hh] at hf₀
  have hm₁ : m₁ = x := by
    by_contra hn
    have hh := hCol p m₁ 1
    rw [if_neg hn, h₁, if_pos ⟨rfl,rfl⟩] at hh
    simp [hh] at hf₁
  exact hm (hm₀.trans hm₁.symm)

include hDiag hNe hKern hSlice hr c hc hg hG in
/-- On the nonisolated support, an admitted equatorial Bob letter is either
local everywhere or split everywhere. This holds in both directions and
allows isolated spectators in either kind of packet. -/
theorem r3_g16_equatorialB_active_split_saturated
    (hEqB : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (b : Gate) (hb : localLiftB b ∈ ctx.G) :
    ∃ S S' : Set M, IsR3SplitOrLocal b S ∧ IsR3SplitOrLocal bᴴ S' ∧
      ((∀ i j, H i j ≠ 0 → i ∉ S ∧ i ∉ S') ∨
       (∀ i j, H i j ≠ 0 → i ∈ S ∧ i ∈ S')) := by
  have hb' : localLiftB bᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftB_conjTranspose]
    exact ctx.hG_adj _ hb
  have hbUnit := ctx.swap.hG_unit _ ((liftA_mem_swap_iff ctx b).mpr hb)
  have hL := localLiftA_unitary_left b hbUnit.1
  have hR := localLiftA_unitary_right b hbUnit.2
  obtain ⟨S,hS⟩ := r3_ge3_g16A_siteB_split_or_local ctx H hH hDiag hNe hKern hSlice hEqB
    c hc hr ⟨g,hg,hG⟩ b hb
  obtain ⟨S',hS'⟩ := r3_ge3_g16A_siteB_split_or_local ctx H hH hDiag hNe hKern hSlice hEqB
    c hc hr ⟨g,hg,hG⟩ bᴴ hb'
  have hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix) := by
    change 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 (swapPathMatrix ctx.ω.matrix))
    rwa [finrank_sliceSubspaceA_r3_swap]
  have hForward (i j : M) (hij : H i j ≠ 0) (hi : i ∈ S) :
      ∀ x y, H x y ≠ 0 → x ∈ S' := by
    intro x y he
    by_contra hx
    obtain ⟨v,V,hv,hV,hVR,hCol⟩ := adjoint_local_column b S S' hS hS' hL x hx
    exact he (r3_g16_bob_split_disallows_active_local_output ctx H hH hDiag hNe hKern
      hSlice g hg hG b hb S hS hrB i j hi hij v hv x V hV hVR hCol y)
  have hBackward (i j : M) (hij : H i j ≠ 0) (hi : i ∈ S') :
      ∀ x y, H x y ≠ 0 → x ∈ S := by
    intro x y he
    by_contra hx
    obtain ⟨v,V,hv,hV,hVR,hCol⟩ := adjoint_local_column bᴴ S' S hS'
      (by simpa only [Matrix.conjTranspose_conjTranspose] using hS)
      (by simpa only [Matrix.conjTranspose_conjTranspose] using hR) x hx
    exact he (r3_g16_bob_split_disallows_active_local_output ctx H hH hDiag hNe hKern
      hSlice g hg hG bᴴ hb' S' hS' hrB i j hi hij v hv x V hV hVR hCol y)
  refine ⟨S,S',hS,hS',?_⟩
  by_cases h : ∃ i j, H i j ≠ 0 ∧ i ∈ S
  · obtain ⟨i,j,hij,hi⟩ := h
    have hi' := hForward i j hij hi i j hij
    exact Or.inr fun x y he => ⟨hBackward i j hij hi' x y he,hForward i j hij hi x y he⟩
  · exact Or.inl fun x y he => ⟨fun hx => h ⟨x,y,he,hx⟩,
      fun hx => h ⟨x,y,he,hBackward x y he hx x y he⟩⟩

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16MixedEqB
