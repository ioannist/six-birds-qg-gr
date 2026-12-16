import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16TiltedUncond

/-! Weighted matching classes in the tilted Bob Alice orbit. -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Stabilizer

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full
open HeadlineShadowGQuantumB2R3G16AndLe2 HeadlineShadowGQuantumB2R3G16Close
open HeadlineShadowGQuantumB2R3G16Uncond HeadlineShadowGQuantumB2R3G16CloseAll

open HeadlineShadowGQuantumB2R3G16TiltedUncond

open private compSet_map_edge_permutation component_inside_closed_set from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Close
open private coordinate_support_injective component_projection_eq restricted_graph_weight from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Master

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

private def EdgePair (w : ℂ) (i j : M) : Prop :=
  H i j ≠ 0 ∧ compSet H hH (compOf H hH i) = {i,j} ∧ H i j * H j i = w

private def Matching (w : ℂ) (S : Finset M) : Prop :=
  ∃ i j x y, EdgePair H hH w i j ∧ EdgePair H hH w x y ∧
    compOf H hH i ≠ compOf H hH x ∧ S = {i,j} ∪ {x,y}

private def NoThree : Prop :=
  ∀ i j x y u v : M, H i j ≠ 0 → H x y ≠ 0 → H u v ≠ 0 →
    (compSet H hH (compOf H hH i)).card = 2 →
    (compSet H hH (compOf H hH x)).card = 2 →
    (compSet H hH (compOf H hH u)).card = 2 →
    H i j * H j i = H x y * H y x → H i j * H j i = H u v * H v u →
    compOf H hH i = compOf H hH x ∨ compOf H hH i = compOf H hH u ∨
      compOf H hH x = compOf H hH u

omit [Nonempty B] in
include hDiag in
private theorem matching_unique (hNoThree : NoThree H hH) (w : ℂ) {S T : Finset M}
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
      (cardTwo h hs) (hprodI.trans hprodX.symm) (hprodI.trans hw.symm)).resolve_left hne
  rw [← hsetI, ← hsetX, ← hsetU, ← hsetK]
  rcases classify huv hsetU hprodU with hu | hu <;>
    rcases classify hkl hsetK hprodK with hk | hk
  · exact (hne' (hu.symm.trans hk)).elim
  · rw [← hu, ← hk]
  · rw [← hu, ← hk, Finset.union_comm]
  · exact (hne' (hu.symm.trans hk)).elim

omit [Nonempty B] in
private theorem matching_map (π : M ≃ M)
    (hGraph : ∀ i j, H (π i) (π j) ≠ 0 ↔ H i j ≠ 0)
    (hProd : ∀ i j, H (π i) (π j) * H (π j) (π i) = H i j * H j i)
    (w : ℂ) {S : Finset M} (hS : Matching H hH w S) :
    Matching H hH w (S.map π.toEmbedding) := by
  obtain ⟨i,j,x,y,⟨hij,hsetI,hprodI⟩,⟨hxy,hsetX,hprodX⟩,hne,rfl⟩ := hS
  have hMap (i : M) := compSet_map_edge_permutation H hH π hGraph i
  have hPair {a b : M} (h : compSet H hH (compOf H hH a) = {a,b}) :
      compSet H hH (compOf H hH (π a)) = {π a,π b} := by
    rw [← hMap a, h]
    simp
  refine ⟨π i,π j,π x,π y,⟨(hGraph i j).mpr hij,hPair hsetI,(hProd i j).trans hprodI⟩,
    ⟨(hGraph x y).mpr hxy,hPair hsetX,(hProd x y).trans hprodX⟩, ?_, ?_⟩
  · intro he
    have hh := Finset.map_injective π.toEmbedding (by rw [hMap i, hMap x, he] :
      (compSet H hH (compOf H hH i)).map π.toEmbedding =
        (compSet H hH (compOf H hH x)).map π.toEmbedding)
    have hi : i ∈ compSet H hH (compOf H hH i) := by simp [compSet]
    have hi' : i ∈ compSet H hH (compOf H hH x) := hh ▸ hi
    exact hne (Finset.mem_filter.mp hi').2
  · simp

include hDiag hNe hKern hSlice hr in
private theorem g16_image_shape
    (d : GraphComp H hH) (hd : 3 ≤ (compSet H hH d).card)
    (r : M) (hrd : r ∈ compSet H hH d)
    (a : Gate) (ha : localLiftA a ∈ ctx.G)
    (hA : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice a ha).1) :
    ∃ S : Finset M, a * Qproj (compSet H hH d) * aᴴ = Qproj S ∧
      ((∃ e : GraphComp H hH, 3 ≤ (compSet H hH e).card ∧ S = compSet H hH e) ∨
       Matching H hH (((mediatorSupportProj (compSet H hH d) * H *
         mediatorSupportProj (compSet H hH d)) ^ 2) r r) S) := by
  obtain ⟨_,_,θ,φ,_,_,S,_,_,hφ,hAbs,_,_,hCard,hNeighbor,hClosed,hSrc,hSq,hMove,_⟩ :=
    r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice d hd a ha hA
  rw [component_projection_eq H hH d] at hMove hSrc
  refine ⟨S,hMove,?_⟩
  have hSub (i : M) (hi : i ∈ S) := component_inside_closed_set H hH S hClosed i hi
  by_cases h : ∃ i ∈ S, 3 ≤ (compSet H hH (compOf H hH i)).card
  · obtain ⟨i,hi,hiLarge⟩ := h
    have hFour := (r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice
      (compOf H hH i) hiLarge a ha hA).1
    exact Or.inl ⟨_,hiLarge,(Finset.eq_of_subset_of_card_le (hSub i hi)
      (by rw [hFour,hCard])).symm⟩
  let t : ℂ := ((φ / 2 : ℝ) : ℂ)
  have ht : t ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero hφ two_ne_zero)
  -- Both G16 squares use the same normalization up to sign. Reading the
  -- source square at r fixes the weight independently of the gate.
  let R := mediatorSupportProj (compSet H hH d) * H * mediatorSupportProj (compSet H hH d)
  let w := (R ^ 2) r r
  have hs : (((θ / 2 : ℝ) : ℂ) • R) * (((θ / 2 : ℝ) : ℂ) • R) =
      mediatorSupportProj (compSet H hH d) := by
    have hK : (fun i j => if compOf H hH i = d ∧ compOf H hH j = d then
        ((θ / 2 : ℝ) : ℂ) * H i j else 0) = ((θ / 2 : ℝ) : ℂ) • R := by
      simpa only [compSet, Finset.mem_filter, Finset.mem_univ, true_and, Matrix.of_apply]
        using restricted_graph_weight H (compSet H hH d) θ
    simpa only [hK] using hSrc
  have hWeight : (t*t) * w = 1 := by
    have he := congrFun (congrFun hs r) r
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
      mediatorSupportProj, Matrix.diagonal_apply_eq, if_pos hrd] at he
    have htEq : ((↑(θ / 2) : ℂ) * ↑(θ / 2)) = t*t := by
      rcases abs_eq_abs.mp hAbs with heq | heq
      · simp [heq,t]
      · simp only [heq, neg_div, Complex.ofReal_neg, neg_mul_neg, t]
    rw [← mul_assoc, htEq] at he
    simpa only [w,pow_two] using he
  have hPair (i : M) (hi : i ∈ S) : ∃ j ∈ S, EdgePair H hH w i j := by
    obtain ⟨j,hj,hij⟩ := hNeighbor i hi
    have hn : i ≠ j := fun e => hij (e ▸ hDiag i)
    have hSame := (compOf_eq_iff H hH i j).mpr (Relation.ReflTransGen.single ⟨hn,hij⟩)
    have hTwo : ({i,j} : Finset M) ⊆ compSet H hH (compOf H hH i) := by
      simp [Finset.insert_subset, compSet, hSame.symm]
    have hNl : ¬ 3 ≤ (compSet H hH (compOf H hH i)).card := fun h' => h ⟨i,hi,h'⟩
    have hp := (Finset.eq_of_subset_of_card_le hTwo (by rw [Finset.card_pair hn]; omega)).symm
    let K : CMatrix M M := Matrix.of fun u v => if u ∈ S ∧ v ∈ S then t * H u v else 0
    change K * K = mediatorSupportProj S at hSq
    have he := congrFun (congrFun hSq i) i
    rw [Matrix.mul_apply, Finset.sum_eq_single j] at he
    · have hProd : (t*t) * (H i j * H j i) = 1 := by
        simpa [K,hi,hj,mediatorSupportProj,mul_mul_mul_comm] using he
      exact ⟨j,hj,hij,hp,mul_left_cancel₀ (mul_ne_zero ht ht) (hProd.trans hWeight.symm)⟩
    · intro k _ hkj
      have hz : H i k = 0 := by
        by_cases he : k = i
        · simpa [he] using hDiag i
        · apply H_eq_zero_across_comp H hH
          intro hc
          have hm : k ∈ compSet H hH (compOf H hH i) := by simp [compSet,hc]
          rw [hp] at hm
          simp [he,hkj] at hm
      simp [K,hz]
    · simp
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨j,hj,hij,hSetI,hProdI⟩ := hPair i hi
  have hCardI : (compSet H hH (compOf H hH i)).card = 2 := by
    rw [hSetI, Finset.card_pair (show i ≠ j from fun e => hij (e ▸ hDiag i))]
  have hOut : ¬ S ⊆ compSet H hH (compOf H hH i) := fun hs => by
    have hb := Finset.card_le_card hs
    omega
  obtain ⟨x,hx,hxi⟩ := Finset.not_subset.mp hOut
  have hComp : compOf H hH i ≠ compOf H hH x := fun he => hxi (by simp [compSet,he])
  obtain ⟨y,hy,hxy,hSetX,hProdX⟩ := hPair x hx
  have hCardX : (compSet H hH (compOf H hH x)).card = 2 := by
    rw [hSetX, Finset.card_pair (show x ≠ y from fun e => hxy (e ▸ hDiag x))]
  have hDisj : Disjoint (compSet H hH (compOf H hH i)) (compSet H hH (compOf H hH x)) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    exact hComp ((Finset.mem_filter.mp hk).2.symm.trans (Finset.mem_filter.mp hk').2)
  have hUnion := Finset.eq_of_subset_of_card_le (Finset.union_subset (hSub i hi) (hSub x hx))
    (by rw [hCard, Finset.card_union_of_disjoint hDisj, hCardI, hCardX])
  exact Or.inr ⟨i,j,x,y,⟨hij,hSetI,hProdI⟩,⟨hxy,hSetX,hProdX⟩,hComp,
    by simpa only [hSetI,hSetX] using hUnion.symm⟩

include hDiag hNe hKern hSlice hr in
private theorem g16_mul_classD
    (d : GraphComp H hH) (hd : 3 ≤ (compSet H hH d).card)
    (q a : Gate) (hq : localLiftA q ∈ ctx.G) (ha : localLiftA a ∈ ctx.G)
    (hQ : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice q hq).1)
    (hA : ∃ U, IsR3SplitOrLocal a U)
    (hqa : localLiftA (q * a) ∈ ctx.G) :
    IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice (q * a) hqa).1 := by
  rcases r3_ge3_oneSite_dichotomy ctx hr H hH hDiag hNe hKern hSlice d hd (q * a) hqa
    with hD | hG
  · have haa : localLiftA aᴴ ∈ ctx.G := by
      rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
      exact ctx.hG_adj _ ha
    have hu := localLiftA_unitary_right a (ctx.hG_unit _ ha).2
    have hCancel : (q * a) * aᴴ = q := by rw [Matrix.mul_assoc, hu, Matrix.mul_one]
    have hMem : localLiftA ((q * a) * aᴴ) ∈ ctx.G := by rw [hCancel]; exact hq
    have hTransfer (z : Gate) (hz : localLiftA z ∈ ctx.G) (he : z = q) :
        IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice z hz).1 := by
      subst z
      exact hQ
    obtain ⟨U,hU⟩ := hA
    exact (r3_ge3_splitOrLocal_product_excludes_g16 ctx H hH hDiag hNe hKern hSlice hr d hd
      (q * a) aᴴ hqa haa
      ⟨_,(r3_classD_to_splitOrLocal ctx H hH hDiag hNe hKern hSlice d hd (q * a) hqa
        (fun v => (hD v).1) (fun v => (hD v).2)).1⟩
      (isR3SplitOrLocal_conjTranspose a U hU hu) hMem (hTransfer _ hMem hCancel)).elim
  · exact hG

include hDiag hNe hKern hSlice hr in
private theorem classD_mul_g16
    (d : GraphComp H hH) (hd : 3 ≤ (compSet H hH d).card)
    (q a : Gate) (hq : localLiftA q ∈ ctx.G) (ha : localLiftA a ∈ ctx.G)
    (hQ : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice q hq).1)
    (hA : ∃ U, IsR3SplitOrLocal a U)
    (haq : localLiftA (a * q) ∈ ctx.G) :
    IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice (a * q) haq).1 := by
  rcases r3_ge3_oneSite_dichotomy ctx hr H hH hDiag hNe hKern hSlice d hd (a * q) haq
    with hD | hG
  · have haa : localLiftA aᴴ ∈ ctx.G := by
      rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
      exact ctx.hG_adj _ ha
    have hu := localLiftA_unitary_left a (ctx.hG_unit _ ha).1
    have hCancel : aᴴ * (a * q) = q := by rw [← Matrix.mul_assoc, hu, Matrix.one_mul]
    have hMem : localLiftA (aᴴ * (a * q)) ∈ ctx.G := by rw [hCancel]; exact hq
    have hTransfer (z : Gate) (hz : localLiftA z ∈ ctx.G) (he : z = q) :
        IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice z hz).1 := by
      subst z
      exact hQ
    obtain ⟨U,hU⟩ := hA
    exact (r3_ge3_splitOrLocal_product_excludes_g16 ctx H hH hDiag hNe hKern hSlice hr d hd
      aᴴ (a * q) haa haq
      (isR3SplitOrLocal_conjTranspose a U hU (localLiftA_unitary_right a (ctx.hG_unit _ ha).2))
      ⟨_,(r3_classD_to_splitOrLocal ctx H hH hDiag hNe hKern hSlice d hd (a * q) haq
        (fun v => (hD v).1) (fun v => (hD v).2)).1⟩ hMem (hTransfer _ hMem hCancel)).elim
  · exact hG

include hDiag hNe hKern hSlice hr hg hG in
private theorem alice_orbit_shape (hNoThree : NoThree H hH) {S : Finset M}
    (hS : AliceOrbit ctx H hH S) :
    (∃ d : GraphComp H hH, 3 ≤ (compSet H hH d).card ∧ S = compSet H hH d) ∨
      ∃ w, Matching H hH w S := by
  obtain ⟨d,hd,a,ha,hMove⟩ := hS
  obtain ⟨r,hrd⟩ := compSet_nonempty H hH d
  let G16 (q : Gate) (hq : localLiftA q ∈ ctx.G) :=
    IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice q hq).1
  let R := mediatorSupportProj (compSet H hH d) * H * mediatorSupportProj (compSet H hH d)
  let w := (R ^ 2) r r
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
      exact hShape.imp id (fun hs => ⟨_,hs⟩)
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
      rw [matching_unique H hH hDiag hNoThree w hUM hTM, ← hT,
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
    exact hShape.imp id (fun hs => ⟨_,hs⟩)

include hDiag hNe hKern hSlice hr c hc g hg hG hlo hhi hSliceB in
/-- In a strict rank-three tilted-B context, a two-label edge product may be
shared by two components. If no product is shared by three, every admitted
literal terminal is excluded, with independent Bob controls on each label. -/
theorem quantum_strict_b2_r3_g16_tiltedB_not_gie_of_no_three_equal_edge_products (m : Model)
    (hNoThree : ∀ i j x y u v : M, H i j ≠ 0 → H x y ≠ 0 → H u v ≠ 0 →
      (compSet H hH (compOf H hH i)).card = 2 →
      (compSet H hH (compOf H hH x)).card = 2 →
      (compSet H hH (compOf H hH u)).card = 2 →
      H i j * H j i = H x y * H y x → H i j * H j i = H u v * H v u →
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
  rcases alice_orbit_shape ctx H hH hDiag hNe hKern hSlice hr g hg hG hNoThree hS with
    ⟨d,hd,rfl⟩ | ⟨w,hm⟩
  · obtain ⟨i,hi⟩ := compSet_nonempty H hH d
    have he : (compSet H hH d).map π.toEmbedding = compSet H hH (compOf H hH (π i)) := by
      simpa only [(Finset.mem_filter.mp hi).2] using compSet_map_edge_permutation H hH π hGraph i
    have hLarge : 3 ≤ (compSet H hH (compOf H hH (π i))).card := by
      rw [← he,Finset.card_map]
      exact hd
    exact ⟨_,hLarge,1,by simpa only [localLiftA_one] using ctx.hG_one,by simp [he]⟩
  · have he := matching_unique H hH hDiag hNoThree w
      (matching_map H hH π hGraph hProd w hm) hm
    rwa [he]

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Stabilizer
