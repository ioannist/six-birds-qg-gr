import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16ShadowSum

/-! Full-split exclusion for the all-large rank-three G16 branch. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AllLargeClose

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full HeadlineShadowGQuantumB2R3G16AndLe2
open HeadlineShadowGQuantumB2R3G16Complete HeadlineShadowGQuantumB2R3G16Final
open HeadlineShadowGQuantumB2R3G16ShadowSum HeadlineShadowGQuantumB2R3G16Finish

open private liftA_mem_swap_iff from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2

open private g16AliceSign g16PhaseSign bobParity pauliCoordinates realColorRotation
  conjugated_matrix_unit_entry siteA_siteB_chart_entry from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16ShadowSum

local notation "QMat" => CMatrix Qubit Qubit
local notation "FrameIndex" => Qubit × Qubit × Qubit

private theorem sum_embedding {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : ι ↪ κ) (f : κ → ℂ) (h : ∀ j, j ∉ Set.range e → f j = 0) :
    ∑ i : ι, f (e i) = ∑ j : κ, f j := by
  classical
  rw [← Finset.sum_map Finset.univ e f]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  apply h
  rintro ⟨i,rfl⟩
  exact hj (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)

private theorem restrict_mul {α β γ α' β' γ' : Type} [Fintype β] [Fintype β']
    (r : α' → α) (s : β' ↪ β) (t : γ' → γ)
    (A : CMatrix α β) (D : CMatrix β γ)
    (h : ∀ i j k, k ∉ Set.range s → A (r i) k * D k (t j) = 0) :
    (A * D).submatrix r t = A.submatrix r s * D.submatrix s t := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact (sum_embedding s _ (h i j)).symm

private theorem restrict_unitary {α β α' β' : Type} [Fintype α] [Fintype β]
    [Fintype α'] [Fintype β'] [DecidableEq α] [DecidableEq β]
    [DecidableEq α'] [DecidableEq β']
    (r : α' ↪ α) (s : β' ↪ β) (A : CMatrix α β)
    (hL : Aᴴ * A = 1) (hR : A * Aᴴ = 1)
    (hRow : ∀ i j, j ∉ Set.range s → A (r i) j = 0)
    (hCol : ∀ i j, i ∉ Set.range r → A i (s j) = 0) :
    let M := A.submatrix r s
    Mᴴ * M = 1 ∧ M * Mᴴ = 1 := by
  dsimp only
  constructor
  · rw [Matrix.conjTranspose_submatrix]
    rw [← restrict_mul s r s Aᴴ A
      (fun i j k hk => by simp [hCol k i hk, Matrix.conjTranspose_apply])]
    rw [hL]
    exact Matrix.submatrix_one s s.injective
  · rw [Matrix.conjTranspose_submatrix]
    rw [← restrict_mul r s r A Aᴴ (fun i j k hk => by simp [hRow i k hk])]
    rw [hR]
    exact Matrix.submatrix_one r r.injective

section ComponentRestriction

variable {B : Type}

local notation "M" => Qubit × B
local notation "Gate" => CMatrix (Qubit × M) (Qubit × M)

private def colorEmbedding {S : Finset M} (e : Qubit × Qubit ≃ ↥S) :
    (Qubit × Qubit) ↪ M :=
  e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩

private def gateEmbedding {S : Finset M} (e : Qubit × Qubit ≃ ↥S) :
    FrameIndex ↪ (Qubit × M) :=
  Function.Embedding.prodMap (Function.Embedding.refl Qubit) (colorEmbedding e)

private theorem mem_gateEmbedding {S : Finset M} (e : Qubit × Qubit ≃ ↥S)
    (a : Qubit × M) : a ∈ Set.range (gateEmbedding e) ↔ a.2 ∈ S := by
  constructor
  · rintro ⟨⟨b,i⟩,rfl⟩
    exact (e i).property
  · intro h
    exact ⟨(a.1,e.symm ⟨a.2,h⟩), by simp [gateEmbedding,colorEmbedding]⟩

private theorem colorEmbedding_mem {S : Finset M} (e : Qubit × Qubit ≃ ↥S)
    (i : Qubit × Qubit) : colorEmbedding e i ∈ S := (e i).property

variable [Fintype B] [DecidableEq B]

private theorem gate_restriction_support (g : Gate) (S T : Finset M)
    (hUn : gᴴ * g = 1)
    (hMove : g * ((1 : QMat) ⊗ₖ mediatorSupportProj S) * gᴴ =
      (1 : QMat) ⊗ₖ mediatorSupportProj T) :
    ∀ x y, (x.2 ∈ T ∧ y.2 ∉ S) ∨ (x.2 ∉ T ∧ y.2 ∈ S) → g x y = 0 := by
  have hp (s : Finset M) : ((1 : QMat) ⊗ₖ mediatorSupportProj s) =
      Matrix.diagonal (fun x : Qubit × M => if x.2 ∈ s then (1 : ℂ) else 0) := by
    ext ⟨a,i⟩ ⟨b,j⟩
    by_cases hab : a = b <;> by_cases hij : i = j <;>
      simp [mediatorSupportProj, Matrix.kroneckerMap_apply,
        Prod.mk.injEq, hab, hij]
  have hi : ((1 : QMat) ⊗ₖ mediatorSupportProj T) * g =
      g * ((1 : QMat) ⊗ₖ mediatorSupportProj S) := by
    rw [← hMove, Matrix.mul_assoc (g * _), hUn, Matrix.mul_one]
  intro x y h
  have he := congrFun (congrFun hi x) y
  change (((1 : QMat) ⊗ₖ mediatorSupportProj T) * g) x y =
      (g * ((1 : QMat) ⊗ₖ mediatorSupportProj S)) x y at he
  rw [hp, hp, Matrix.diagonal_mul, Matrix.mul_diagonal] at he
  rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · simpa [hx,hy] using he
  · simpa [hx,hy] using he.symm

private theorem comp_gate_support (g : Gate) (S T : Finset M)
    (e : Qubit × Qubit ≃ ↥S) (f : Qubit × Qubit ≃ ↥T)
    (hUn : gᴴ * g = 1)
    (hMove : g * ((1 : QMat) ⊗ₖ mediatorSupportProj S) * gᴴ =
      (1 : QMat) ⊗ₖ mediatorSupportProj T) :
    (∀ i j, j ∉ Set.range (gateEmbedding e) → g (gateEmbedding f i) j = 0) ∧
    (∀ i j, i ∉ Set.range (gateEmbedding f) → g i (gateEmbedding e j) = 0) := by
  have h := gate_restriction_support g S T hUn hMove
  constructor
  · intro i j hj
    exact h _ _ (.inl ⟨colorEmbedding_mem f i.2, fun hs => hj ((mem_gateEmbedding e _).mpr hs)⟩)
  · intro i j hi
    exact h _ _ (.inr ⟨fun hs => hi ((mem_gateEmbedding f _).mpr hs), colorEmbedding_mem e j.2⟩)

omit [Fintype B] [DecidableEq B] in

private theorem restrict_kron {S : Finset M} (e : Qubit × Qubit ≃ ↥S)
    (A : QMat) (K : CMatrix M M) :
    (A ⊗ₖ K).submatrix (gateEmbedding e) (gateEmbedding e) =
      A ⊗ₖ K.submatrix (colorEmbedding e) (colorEmbedding e) := by
  ext i j
  rfl

omit [Fintype B] in

private theorem restrict_supportProj {S : Finset M} (e : Qubit × Qubit ≃ ↥S) :
    (mediatorSupportProj S).submatrix (colorEmbedding e) (colorEmbedding e) = 1 := by
  ext i j
  simp [mediatorSupportProj, Matrix.submatrix_apply, Matrix.diagonal_apply, Matrix.one_apply,
    colorEmbedding_mem]

omit [DecidableEq B] in

private theorem restrict_pauli {S T : Finset M} (e : Qubit × Qubit ≃ ↥S)
    (f : Qubit × Qubit ≃ ↥T) (g : Gate)
    (hRow : ∀ i j, j ∉ Set.range (gateEmbedding e) → g (gateEmbedding f i) j = 0)
    (hCol : ∀ i j, i ∉ Set.range (gateEmbedding f) → g i (gateEmbedding e j) = 0)
    (A : QMat) (K : CMatrix M M) :
    let G := g.submatrix (gateEmbedding f) (gateEmbedding e)
    (gᴴ * (A ⊗ₖ K) * g).submatrix (gateEmbedding e) (gateEmbedding e) =
      Gᴴ * (A ⊗ₖ K.submatrix (colorEmbedding f) (colorEmbedding f)) * G ∧
    (g * (A ⊗ₖ K) * gᴴ).submatrix (gateEmbedding f) (gateEmbedding f) =
      G * (A ⊗ₖ K.submatrix (colorEmbedding e) (colorEmbedding e)) * Gᴴ := by
  dsimp only
  constructor
  · rw [Matrix.mul_assoc, restrict_mul (gateEmbedding e) (gateEmbedding f) (gateEmbedding e)
      (gᴴ) ((A ⊗ₖ K) * g)
      (fun i j k hk => by simp [Matrix.conjTranspose_apply, hCol k i hk]),
      restrict_mul (gateEmbedding f) (gateEmbedding f) (gateEmbedding e) (A ⊗ₖ K) g
      (fun i j k hk => by rw [hCol k j hk, mul_zero]),
      ← Matrix.conjTranspose_submatrix, restrict_kron, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, restrict_mul (gateEmbedding f) (gateEmbedding e) (gateEmbedding f)
      g ((A ⊗ₖ K) * gᴴ) (fun i j k hk => by rw [hRow i k hk, zero_mul]),
      restrict_mul (gateEmbedding e) (gateEmbedding e) (gateEmbedding f) (A ⊗ₖ K) gᴴ
      (fun i j k hk => by simp [Matrix.conjTranspose_apply, hRow j k hk]),
      ← Matrix.conjTranspose_submatrix, restrict_kron, Matrix.mul_assoc]

end ComponentRestriction

private def colorSideEquiv : Qubit × Qubit ≃ Sum Qubit Qubit where
  toFun p := if p.1 = 0 then .inl p.2 else .inr p.2
  invFun := Sum.elim (fun i => (0,i)) (fun i => (1,i))
  left_inv := by
    rintro ⟨a,i⟩
    fin_cases a <;> simp
  right_inv := by rintro (i | i) <;> simp

private def colorPhase (F : QMat) : CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
  (Matrix.fromBlocks 0 F Fᴴ 0).submatrix colorSideEquiv colorSideEquiv

private def phaseBasis (F : QMat) (s : ℝ) : CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
  ((s : ℂ) • Matrix.fromBlocks (1 : QMat) 1 Fᴴ (-Fᴴ)).submatrix colorSideEquiv colorSideEquiv

private theorem colorPhase_entry (F : QMat) (a b i j : Qubit) :
    colorPhase F (a,i) (b,j) = if a = b then 0 else if a = 0 then F i j else star (F j i) := by
  fin_cases a <;> fin_cases b <;>
    simp [colorPhase, colorSideEquiv, Matrix.fromBlocks, Matrix.conjTranspose_apply]

private theorem phaseBasis_spec (F : QMat) (hFL : Fᴴ * F = 1) (hFR : F * Fᴴ = 1)
    (s : ℝ) (hs : s * s = 1 / 2) :
    let E := phaseBasis F s
    Eᴴ * E = 1 ∧ E * Eᴴ = 1 ∧ colorPhase F * E = E * (pauliZ ⊗ₖ (1 : QMat)) := by
  obtain ⟨hL,hR,hZ⟩ := r3_g16_bipartite_phase_eigenchart F hFL hFR s hs
  have he (A D : CMatrix (Sum Qubit Qubit) (Sum Qubit Qubit)) :
      (A * D).submatrix colorSideEquiv colorSideEquiv =
        A.submatrix colorSideEquiv colorSideEquiv * D.submatrix colorSideEquiv colorSideEquiv :=
    restrict_mul colorSideEquiv colorSideEquiv.toEmbedding colorSideEquiv A D
      (fun _ _ k hk => (hk ⟨colorSideEquiv.symm k,colorSideEquiv.apply_symm_apply k⟩).elim)
  have ht (A : CMatrix (Sum Qubit Qubit) (Sum Qubit Qubit)) :
      Aᴴ.submatrix colorSideEquiv colorSideEquiv =
        (A.submatrix colorSideEquiv colorSideEquiv)ᴴ := rfl
  have hOne := Matrix.submatrix_one (α := ℂ) colorSideEquiv colorSideEquiv.injective
  have hz : (Matrix.fromBlocks (1 : QMat) 0 0 (-1)).submatrix colorSideEquiv colorSideEquiv =
      pauliZ ⊗ₖ (1 : QMat) := by
    ext ⟨a,i⟩ ⟨b,j⟩
    fin_cases a <;> fin_cases b <;>
      simp [colorSideEquiv, Matrix.fromBlocks, pauliZ, Matrix.kroneckerMap_apply]
  dsimp only
  constructor
  · have hh := congrArg (fun A : CMatrix (Sum Qubit Qubit) (Sum Qubit Qubit) =>
      A.submatrix colorSideEquiv colorSideEquiv) hL
    simpa only [he,ht,hOne,phaseBasis] using hh
  constructor
  · have hh := congrArg (fun A : CMatrix (Sum Qubit Qubit) (Sum Qubit Qubit) =>
      A.submatrix colorSideEquiv colorSideEquiv) hR
    simpa only [he,ht,hOne,phaseBasis] using hh
  · have hh := congrArg (fun A : CMatrix (Sum Qubit Qubit) (Sum Qubit Qubit) =>
      A.submatrix colorSideEquiv colorSideEquiv) hZ
    simpa only [he,hz,colorPhase,phaseBasis] using hh

private theorem phaseBasis_entry (F : QMat) (s : ℝ) (a b i j : Qubit) :
    phaseBasis F s (a,i) (b,j) =
      (s : ℂ) * (if a = 0 then (1 : QMat) i j
        else (if b = 0 then 1 else -1) * star (F j i)) := by
  fin_cases a <;> fin_cases b <;>
    simp [phaseBasis, colorSideEquiv, Matrix.fromBlocks, Matrix.conjTranspose_apply]

private theorem phase_unitary_of_square (F : QMat) (hK : colorPhase F * colorPhase F = 1) :
  Fᴴ * F = 1 ∧ F * Fᴴ = 1 := by
  suffices hh : Fᴴ * F = 1 from ⟨hh,mul_eq_one_comm.mp hh⟩
  ext i j
  have hh := congrFun (congrFun hK (1,i)) (1,j)
  change (colorPhase F * colorPhase F) (1,i) (1,j) = (1 : CMatrix _ _) (1,i) (1,j) at hh
  simpa [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, colorPhase_entry,
    Matrix.conjTranspose_apply, Matrix.one_apply] using hh

section ComponentPhases

variable {B : Type} [Fintype B] [DecidableEq B]
local notation "M" => Qubit × B
local notation "Gate" => CMatrix (Qubit × M) (Qubit × M)

private def supportedPhase (H : CMatrix M M) (S : Finset M) (t : ℝ) : CMatrix M M :=
  fun i j => if i ∈ S ∧ j ∈ S then (t : ℂ) * H i j else 0

private theorem supportedPhase_square_sign (H : CMatrix M M) (S : Finset M) (t ε : ℝ)
    (hε : ε = 1 ∨ ε = -1)
    (hSq : supportedPhase H S t * supportedPhase H S t = mediatorSupportProj S) :
    supportedPhase H S (ε*t) * supportedPhase H S (ε*t) = mediatorSupportProj S := by
  rcases hε with rfl | rfl
  · simpa only [one_mul]
  · have hh : supportedPhase H S (-1*t) = -supportedPhase H S t := by
      ext i j
      simp only [supportedPhase, Matrix.neg_apply, neg_mul, one_mul, Complex.ofReal_neg]
      split <;> simp
    rw [hh, neg_mul_neg, hSq]

private theorem phase_color_restriction (H : CMatrix M M) (hH : H.IsHermitian) (S : Finset M)
    (e : Qubit × Qubit ≃ ↥S) (color : M → Qubit)
    (hColor : ∀ a i, color (colorEmbedding e (a,i)) = a)
    (hProper : ∀ i j, H i j ≠ 0 → color i ≠ color j)
    (t : ℝ) (ht : t ≠ 0)
    (hSq : supportedPhase H S t * supportedPhase H S t = mediatorSupportProj S)
    (hCross : ∀ i j, H (colorEmbedding e (0,i)) (colorEmbedding e (1,j)) ≠ 0) :
    ∃ F : QMat,
      Fᴴ * F = 1 ∧ F * Fᴴ = 1 ∧ (∀ i j, F i j ≠ 0) ∧
        (supportedPhase H S t).submatrix (colorEmbedding e) (colorEmbedding e) = colorPhase F := by
  let K := supportedPhase H S t
  let F : QMat := fun i j => (t : ℂ) * H (colorEmbedding e (0,i)) (colorEmbedding e (1,j))
  have hEntry (a b i j : Qubit) :
      K (colorEmbedding e (a,i)) (colorEmbedding e (b,j)) =
      (t : ℂ) * H (colorEmbedding e (a,i)) (colorEmbedding e (b,j)) := by
    simp [K, supportedPhase, colorEmbedding_mem]
  have hZero (a i j : Qubit) :
      H (colorEmbedding e (a,i)) (colorEmbedding e (a,j)) = 0 := by
    by_contra hn
    exact hProper _ _ hn ((hColor a i).trans (hColor a j).symm)
  have heq : K.submatrix (colorEmbedding e) (colorEmbedding e) = colorPhase F := by
    ext ⟨a,i⟩ ⟨b,j⟩
    rw [Matrix.submatrix_apply, hEntry, colorPhase_entry]
    fin_cases a <;> fin_cases b <;> simp [hZero,F]
    have h := congrFun (congrFun hH.eq (colorEmbedding e (1,i))) (colorEmbedding e (0,j))
    change star (H (colorEmbedding e (0,j)) (colorEmbedding e (1,i))) =
      H (colorEmbedding e (1,i)) (colorEmbedding e (0,j)) at h
    rw [← h]
    simp
  have hh : (K * K).submatrix (colorEmbedding e) (colorEmbedding e) =
      K.submatrix (colorEmbedding e) (colorEmbedding e) *
        K.submatrix (colorEmbedding e) (colorEmbedding e) := by
    refine restrict_mul (colorEmbedding e) (colorEmbedding e) (colorEmbedding e) K K ?_
    intro i j k hk
    have hk' : k ∉ S := fun hs =>
      hk ⟨e.symm ⟨k,hs⟩, by simp [colorEmbedding]⟩
    simp [K,supportedPhase,hk']
  change K*K = _ at hSq
  rw [hSq, restrict_supportProj, heq] at hh
  exact ⟨F, (phase_unitary_of_square F hh.symm).1, (phase_unitary_of_square F hh.symm).2,
    fun i j => mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) (hCross i j), heq⟩

private theorem restrict_left_support {S : Finset M} (e : Qubit × Qubit ≃ ↥S) (g : Gate) :
    (((1 : QMat) ⊗ₖ mediatorSupportProj S) * g).submatrix (gateEmbedding e) (gateEmbedding e) =
      g.submatrix (gateEmbedding e) (gateEmbedding e) := by
  have hp : ((1 : QMat) ⊗ₖ mediatorSupportProj S) =
      Matrix.diagonal (fun x : Qubit × M => if x.2 ∈ S then (1 : ℂ) else 0) := by
    ext ⟨a,i⟩ ⟨b,j⟩
    by_cases hab : a = b <;> by_cases hij : i = j <;>
      simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Prod.mk.injEq, hab, hij]
  rw [hp]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.diagonal_mul]
  have hi : ((gateEmbedding e) i).2 ∈ S := colorEmbedding_mem e i.2
  rw [if_pos hi, one_mul]

end ComponentPhases

private def sectorGate (P Q V : QMat) : CMatrix FrameIndex FrameIndex :=
  fun i j =>
    if i.1 = j.2.1 ∧ i.2.1 = j.1 then
      (if i.1 = 0 then (if j.1 = 0 then P else Q)
        else (if j.1 = 0 then P*V else -(Q*V))) i.2.2 j.2.2
    else 0

private theorem phase_eigen_sectors (G : CMatrix FrameIndex FrameIndex)
    (hGL : Gᴴ*G = 1) (hGR : G*Gᴴ = 1)
    (Fi Fo : QMat) (hFi : Fiᴴ*Fi = 1 ∧ Fi*Fiᴴ = 1) (hFo : Foᴴ*Fo = 1 ∧ Fo*Foᴴ = 1)
    (hZ₁ : Gᴴ * (pauliZ ⊗ₖ (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit))) * G =
      (1 : QMat) ⊗ₖ colorPhase Fi)
    (hZ₂ : G * (pauliZ ⊗ₖ (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit))) * Gᴴ =
      (1 : QMat) ⊗ₖ colorPhase Fo)
    (J : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hX : Gᴴ * (pauliX ⊗ₖ (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit))) * G =
      pauliZ ⊗ₖ J)
    (s : ℝ) (hs : s*s = 1/2) :
    ∃ (P Q V : QMat), (Pᴴ*P = 1 ∧ P*Pᴴ = 1) ∧ (Qᴴ*Q = 1 ∧ Q*Qᴴ = 1) ∧
      (Vᴴ*V = 1 ∧ V*Vᴴ = 1) ∧
      G = ((1 : QMat) ⊗ₖ phaseBasis Fo s) * sectorGate P Q V *
        ((1 : QMat) ⊗ₖ phaseBasis Fi s)ᴴ := by
  let L : CMatrix FrameIndex FrameIndex := pauliZ ⊗ₖ (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit))
  let Z : CMatrix FrameIndex FrameIndex := (1 : QMat) ⊗ₖ (pauliZ ⊗ₖ (1 : QMat))
  let Ei := phaseBasis Fi s
  let Eo := phaseBasis Fo s
  let I₁ : CMatrix FrameIndex FrameIndex := (1 : QMat) ⊗ₖ Ei
  let O₁ : CMatrix FrameIndex FrameIndex := (1 : QMat) ⊗ₖ Eo
  let K₁ : CMatrix FrameIndex FrameIndex := (1 : QMat) ⊗ₖ colorPhase Fi
  let K₂ : CMatrix FrameIndex FrameIndex := (1 : QMat) ⊗ₖ colorPhase Fo
  let A : CMatrix FrameIndex FrameIndex := O₁ᴴ * G * I₁
  obtain ⟨hiL,hiR,hiZ⟩ := phaseBasis_spec Fi hFi.1 hFi.2 s hs
  obtain ⟨hoL,hoR,hoZ⟩ := phaseBasis_spec Fo hFo.1 hFo.2 s hs
  have lift_unit (D : CMatrix (Qubit × Qubit) (Qubit × Qubit)) (h : Dᴴ*D = 1 ∧ D*Dᴴ = 1) :
      (((1 : QMat) ⊗ₖ D)ᴴ * ((1 : QMat) ⊗ₖ D) = 1) ∧
      (((1 : QMat) ⊗ₖ D) * ((1 : QMat) ⊗ₖ D)ᴴ = 1) := by
    simp [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, h.1, h.2]
  obtain ⟨hi₁,hi₂⟩ := lift_unit Ei ⟨hiL,hiR⟩
  obtain ⟨ho₁,ho₂⟩ := lift_unit Eo ⟨hoL,hoR⟩
  change I₁ᴴ*I₁ = 1 at hi₁
  change I₁*I₁ᴴ = 1 at hi₂
  change O₁ᴴ*O₁ = 1 at ho₁
  change O₁*O₁ᴴ = 1 at ho₂
  have hL : g16AliceSign = L := by
    ext ⟨a,r,i⟩ ⟨b,t,j⟩
    fin_cases a <;> fin_cases b <;>
      simp [g16AliceSign, L, pauliZ, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply, Prod.mk.injEq]
  have hZ : g16PhaseSign = Z := by
    ext ⟨a,r,i⟩ ⟨b,t,j⟩
    fin_cases r <;> fin_cases t <;> by_cases ha : a = b <;> by_cases hi : i = j <;>
      simp [ha,hi,g16PhaseSign, Z, pauliZ, Matrix.kroneckerMap_apply, Prod.mk.injEq]
  have hL' : L * G = G * K₁ := by
    rw [show K₁ = Gᴴ * L * G from hZ₁.symm, Matrix.mul_assoc Gᴴ L G, ← Matrix.mul_assoc G Gᴴ, hGR, Matrix.one_mul]
  have hZ' : K₂ * G = G * L := by
    rw [show K₂ = G * L * Gᴴ from hZ₂.symm, Matrix.mul_assoc (G * _), hGL, Matrix.mul_one]
  have hIZ : K₁*I₁ = I₁*Z := by
    simp only [K₁,I₁,Z, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [show colorPhase Fi * Ei = Ei * (pauliZ ⊗ₖ (1 : QMat)) from hiZ]
  have hOZ : K₂*O₁ = O₁*Z := by
    simp only [K₂,O₁,Z, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [show colorPhase Fo * Eo = Eo * (pauliZ ⊗ₖ (1 : QMat)) from hoZ]
  have hOZ' : Z*O₁ᴴ = O₁ᴴ*K₂ := by
    calc
      _ = O₁ᴴ * (O₁ * Z) * O₁ᴴ := by rw [← Matrix.mul_assoc, ho₁, Matrix.one_mul]
      _ = _ := by rw [← hOZ]; simp only [Matrix.mul_assoc, ho₂, Matrix.mul_one]
  have hComm (W : QMat) (D : CMatrix (Qubit × Qubit) (Qubit × Qubit)) :
      ((1 : QMat) ⊗ₖ D) * (W ⊗ₖ (1 : CMatrix _ _)) =
      (W ⊗ₖ (1 : CMatrix _ _)) * ((1 : QMat) ⊗ₖ D) := by
    simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hCommO (W : QMat) : O₁ᴴ * (W ⊗ₖ (1 : CMatrix _ _)) =
      (W ⊗ₖ (1 : CMatrix _ _)) * O₁ᴴ := by
    simpa only [O₁, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] using hComm W Eoᴴ
  have hAL : g16AliceSign * A = A * g16PhaseSign := by
    rw [hL,hZ]
    calc
      _ = O₁ᴴ * (L*G) * I₁ := by
        simp only [A, ← Matrix.mul_assoc, ← hCommO pauliZ, L]
      _ = A * Z := by rw [hL']; simp only [A, Matrix.mul_assoc, hIZ]
  have hAR : g16PhaseSign * A = A * g16AliceSign := by
    rw [hL,hZ]
    calc
      _ = O₁ᴴ * (K₂*G) * I₁ := by simp only [A, ← Matrix.mul_assoc, hOZ']
      _ = A * L := by rw [hZ']; simp only [A, Matrix.mul_assoc, L, ← hComm pauliZ Ei, I₁]
  have hAunit : A*Aᴴ = 1 := by
    simp only [A, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc I₁ I₁ᴴ,hi₂,Matrix.one_mul,
      ← Matrix.mul_assoc G Gᴴ,hGR,Matrix.one_mul,ho₁]
  have hAX : Aᴴ * (pauliX ⊗ₖ (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit))) * A =
      pauliZ ⊗ₖ (Eiᴴ * J * Ei) := by
    let X : CMatrix FrameIndex FrameIndex := pauliX ⊗ₖ (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    have hh : O₁ * X * O₁ᴴ = X := by
      rw [Matrix.mul_assoc, ← hCommO pauliX, ← Matrix.mul_assoc, ho₂, Matrix.one_mul]
    change Aᴴ * X * A = _
    calc
      _ = I₁ᴴ * (Gᴴ * (O₁ * X * O₁ᴴ) * G) * I₁ := by
        simp only [A, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = _ := by
        rw [hh,hX]
        simp only [I₁, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨hShape,hU,hRel⟩ := r3_g16_eigen_sector_blocks A hAunit hAL hAR _ hAX
  let U : Qubit → Qubit → QMat := fun a d i j => A (a,d,i) (d,a,j)
  change ∀ a d, U a d * (U a d)ᴴ = 1 ∧ (U a d)ᴴ * U a d = 1 at hU
  change (U 0 0)ᴴ * U 1 0 = -((U 0 1)ᴴ * U 1 1) at hRel
  let V := (U 0 0)ᴴ * U 1 0
  have hV : V*Vᴴ = 1 := by
    simp only [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (U 1 0) (U 1 0)ᴴ, (hU 1 0).1, Matrix.one_mul, (hU 0 0).2]
  have h10 : U 0 0 * V = U 1 0 := by
    rw [show V = (U 0 0)ᴴ * U 1 0 from rfl, ← Matrix.mul_assoc, (hU 0 0).1, Matrix.one_mul]
  have h11 : -(U 0 1 * V) = U 1 1 := by
    rw [show V = -((U 0 1)ᴴ * U 1 1) from hRel, Matrix.mul_neg, neg_neg,
      ← Matrix.mul_assoc, (hU 0 1).1, Matrix.one_mul]
  refine ⟨U 0 0,U 0 1,V,⟨(hU 0 0).2,(hU 0 0).1⟩,⟨(hU 0 1).2,(hU 0 1).1⟩,
    ⟨mul_eq_one_comm.mp hV,hV⟩,?_⟩
  have hCore : A = sectorGate (U 0 0) (U 0 1) V := by
    ext ⟨a,d,i⟩ ⟨b,k,j⟩
    change A (a,d,i) (b,k,j) = _
    rw [hShape a d b k i j]
    change (if a = k ∧ d = b then U a d i j else 0) = _
    fin_cases a <;> fin_cases d <;> fin_cases b <;> fin_cases k <;>
      simp [sectorGate,h10,← h11]
  change G = O₁ * _ * I₁ᴴ
  rw [← hCore]
  simp only [A, ← Matrix.mul_assoc, ho₂, Matrix.one_mul,
    Matrix.mul_assoc G I₁ I₁ᴴ, hi₂, Matrix.mul_one]

section PacketGeometry

variable {M Packet : Type} [DecidableEq M]

private theorem packet_component_cases
    (out : Packet × Qubit ≃ M) (S : Finset M) (e : Qubit × Qubit ≃ ↥S)
    (hColor : ∀ a i, (out.symm (e (a,i)).val).2 = a) :
    (∃ p q : Packet, p ≠ q ∧ out (p,0) ∈ S ∧ out (p,1) ∉ S ∧ out (q,1) ∈ S) ∨
      ∃ (packet : Qubit ↪ Packet) (chart : Qubit × Qubit ≃ ↥S),
        ∀ a i, (chart (a,i)).val = out (packet i,a) := by
  let p (i : Qubit) := (out.symm (e (0,i)).val).1
  let q (i : Qubit) := (out.symm (e (1,i)).val).1
  have hp (i : Qubit) : out (p i,0) = (e (0,i)).val := by
    conv_rhs => rw [← out.apply_symm_apply ((e (0,i)).val)]
    congr 1
    exact Prod.ext rfl (hColor 0 i).symm
  have hq (i : Qubit) : out (q i,1) = (e (1,i)).val := by
    conv_rhs => rw [← out.apply_symm_apply ((e (1,i)).val)]
    congr 1
    exact Prod.ext rfl (hColor 1 i).symm
  have hPinj : Function.Injective p := by
    intro i j h
    exact congrArg Prod.snd
      (e.injective (Subtype.ext ((hp i).symm.trans ((congrArg (fun x => out (x,0)) h).trans (hp j)))))
  by_cases h : ∃ i : Qubit, out (p i,1) ∉ S
  · obtain ⟨i,hi⟩ := h
    have hq1 : out (q 0,1) ∈ S := hq 0 ▸ (e (1,0)).property
    exact Or.inl ⟨p i,q 0,fun h => hi (h.symm ▸ hq1),hp i ▸ (e (0,i)).property,hi,hq1⟩
  · have hs (a i : Qubit) : out (p i,a) ∈ S := by
      fin_cases a
      · exact hp i ▸ (e (0,i)).property
      · exact Classical.byContradiction fun hi => h ⟨i,hi⟩
    let chart (x : Qubit × Qubit) : ↥S := ⟨out (p x.2,x.1),hs x.1 x.2⟩
    have hInj : Function.Injective chart := by
      intro i j hh
      have hh' : (p i.2,i.1) = (p j.2,j.1) := out.injective (congrArg Subtype.val hh)
      have ⟨hl,hr⟩ : p i.2 = p j.2 ∧ i.1 = j.1 := by simpa only [Prod.mk.injEq] using hh'
      exact Prod.ext hr (hPinj hl)
    have hSur : Function.Surjective chart := by
      have hs' : Function.Surjective (e.symm ∘ chart) :=
        Finite.injective_iff_surjective.mp (e.symm.injective.comp hInj)
      intro a
      obtain ⟨i,hi⟩ := hs' (e.symm a)
      exact ⟨i,e.symm.injective hi⟩
    exact Or.inr ⟨⟨p,hPinj⟩,Equiv.ofBijective chart ⟨hInj,hSur⟩,fun _ _ => rfl⟩

end PacketGeometry

section NativeReadouts

variable {B : Type} [Fintype B] [DecidableEq B]
local notation "M" => Qubit × B
local notation "Gate" => CMatrix (Qubit × M) (Qubit × M)

private theorem localA_native_population (ω : CMatrix Path Path)
    (a : Gate) (k i j : M) :
    compressedEffect ω (localLiftA a) k j i =
      ∑ x : Qubit, ∑ u : Qubit, ∑ v : Qubit,
        a (x,k) (u,i) * reducedA_r3 ω u v * star (a (x,k) (v,j)) := by
  calc
    _ = (compressedEffect ω (localLiftA a) k * Matrix.single i j 1).trace := by
      simp [Matrix.trace_mul_single]
    _ = ∑ x : Qubit, ∑ u : Qubit, ∑ v : Qubit,
        a (x,k) (u,i) * reducedA_r3 ω u v * star (a (x,k) (v,j)) := by
      rw [compressedEffect_trace_eq_diag_sum]
      simp only [conjugated_matrix_unit_entry, HeadlineShadowGQFTExclusion.localLiftA_apply,
        Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x _
      simp [Fin.sum_univ_two, apply_ite star, reducedA_r3]
      ring

private theorem raw_postB_population (ω : CMatrix Path Path)
    (b a : Gate) {Packet : Type} (chart : SplitPacketChart b Packet)
    (k : M) (p q : Packet) :
    (compressedEffect ω (localLiftA a * localLiftB b) k *
      Matrix.single (chart.input (p,0)) (chart.input (q,0)) 1).trace =
      ∑ x : Qubit, ∑ v : Path, ∑ u : Path,
        (a (x,k) (u.1,chart.output (p,u.2)) * chart.weight p 0 u.2) * ω u v *
        star (a (x,k) (v.1,chart.output (q,v.2)) * chart.weight q 0 v.2) := by
  rw [compressedEffect_trace_eq_diag_sum]
  simp only [conjugated_matrix_unit_entry, Fintype.sum_prod_type, Fin.sum_univ_two,
    siteA_siteB_chart_entry]
  norm_num

private theorem raw_sandwich_matter (ω : CMatrix Path Path)
    (b a : Gate) {Packet : Type} [Fintype Packet] (chart : SplitPacketChart b Packet)
    (p q : Packet) (x y : Path) :
    let W := (localLiftB b)ᴴ * localLiftA a * localLiftB b
    partialTraceRight
      (W * (ω ⊗ₖ Matrix.single (chart.input (p,0)) (chart.input (q,0)) 1) * Wᴴ) x y =
      ∑ t : Packet, ∑ v : Path, ∑ u : Path,
        (star (chart.weight t 0 x.2) * a (x.1,chart.output (t,x.2))
          (u.1,chart.output (p,u.2)) * chart.weight p 0 u.2) * ω u v *
        star (star (chart.weight t 0 y.2) * a (y.1,chart.output (t,y.2))
          (v.1,chart.output (q,v.2)) * chart.weight q 0 v.2) := by
  let W : CMatrix (Whole M) (Whole M) := (localLiftB b)ᴴ * localLiftA a * localLiftB b
  change (∑ k : M, (W * (ω ⊗ₖ Matrix.single (chart.input (p,0)) (chart.input (q,0)) 1) *
    Wᴴ : CMatrix (Whole M) (Whole M)) (x,k) (y,k)) = _
  rw [← Equiv.sum_comp chart.input, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rcases x with ⟨x,r⟩
  rcases y with ⟨y,s⟩
  unfold W
  simp only [Fin.sum_univ_two, conjugated_matrix_unit_entry]

  have hs' (z u : Path) (f : Qubit) (p : Packet) :
      ((localLiftB b)ᴴ * localLiftA a * localLiftB b)
        (z, chart.input (t,f)) (u, chart.input (p,0)) =
      if f = 0 then star (chart.weight t f z.2) *
        a (z.1,chart.output (t,z.2)) (u.1,chart.output (p,u.2)) * chart.weight p 0 u.2 else 0 := by
    rcases z with ⟨z,r⟩
    rcases u with ⟨u,s⟩
    rw [r3_g16_bob_sandwich_chart_entry b a chart t p f 0 r s z u]
    split <;> ring
  simp only [hs', Fin.isValue, ↓reduceIte, one_ne_zero,
    zero_mul, Finset.sum_const_zero, add_zero]

end NativeReadouts

section ActualComponent

open private component_of_closed_four_set from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Close

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
local notation "M" => Qubit × B
local notation "Gate" => CMatrix (Qubit × M) (Qubit × M)

variable (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
variable (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
  (∀ i, X i i = 0) ∧ (H * X).trace = 0)
variable (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
variable (hLarge : ∀ c : GraphComp H hH, 3 ≤ (compSet H hH c).card)
variable (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
variable (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)

include hDiag hNe hKern hSlice hr hLarge hg hG in
private theorem actual_phase_sectors
    (c : GraphComp H hH) (e : Qubit × Qubit ≃ ↥(compSet H hH c))
    (color : M → Qubit)
    (hProper : ∀ i j, H i j ≠ 0 → color i ≠ color j)
    (hColor : ∀ a i, color (colorEmbedding e (a,i)) = a)
    (s : ℝ) (hs : s*s = 1/2) :
    ∃ (d : GraphComp H hH) (f : Qubit × Qubit ≃ ↥(compSet H hH d))
      (Fi Fo P Q V : QMat),
      (∀ a i, color (colorEmbedding f (a,i)) = a) ∧
      (∀ i j, Fi i j ≠ 0) ∧ (∀ i j, Fo i j ≠ 0) ∧
      (Fiᴴ*Fi = 1 ∧ Fi*Fiᴴ = 1) ∧ (Foᴴ*Fo = 1 ∧ Fo*Foᴴ = 1) ∧
      (Pᴴ*P = 1 ∧ P*Pᴴ = 1) ∧ (Qᴴ*Q = 1 ∧ Q*Qᴴ = 1) ∧ (Vᴴ*V = 1 ∧ V*Vᴴ = 1) ∧
      (∀ i j, j ∉ Set.range (gateEmbedding e) → g (gateEmbedding f i) j = 0) ∧
      (∀ i j, i ∉ Set.range (gateEmbedding f) → g i (gateEmbedding e j) = 0) ∧
      g.submatrix (gateEmbedding f) (gateEmbedding e) =
        ((1 : QMat) ⊗ₖ phaseBasis Fo s) * sectorGate P Q V *
          ((1 : QMat) ⊗ₖ phaseBasis Fi s)ᴴ := by
  obtain ⟨_,_,ti,tOut,ei,eo,T,J,hti,hto,_,hei,heo,hT,_,hClosed,hSquareI,hSquareO,hMove,
    hPullZ,_,hPushZ,_⟩ :=
    r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c (hLarge c) g hg hG
  have hc4 (q : GraphComp H hH) : (compSet H hH q).card = 4 :=
    (r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice q (hLarge q) g hg hG).1
  obtain ⟨d,rfl⟩ := component_of_closed_four_set H hH hc4 T hT hClosed
  obtain ⟨f,hf⟩ := r3_g16_component_color_chart ctx H hH hDiag hNe hKern hSlice hr hLarge
    g hg hG color hProper d
  let S := compSet H hH c
  let T := compSet H hH d
  let Ki := supportedPhase H S (ti/2)
  let Ko := supportedPhase H T (tOut/2)
  have heSq : Ki * Ki = mediatorSupportProj S := by
    change supportedPhase H S _ * supportedPhase H S _ = _
    unfold supportedPhase
    simpa [S, mediatorSupportProj,compSet] using hSquareI
  have hfSq : Ko * Ko = mediatorSupportProj T := by
    change supportedPhase H T _ * supportedPhase H T _ = _
    unfold supportedPhase
    simpa [T,mediatorSupportProj,Matrix.of_apply] using hSquareO
  have hMove' : g * ((1 : QMat) ⊗ₖ mediatorSupportProj S) * gᴴ =
      (1 : QMat) ⊗ₖ mediatorSupportProj T := by
    simpa [S,T,mediatorSupportProj,compSet] using hMove
  have hUnit : gᴴ*g = 1 ∧ g*gᴴ = 1 :=
    ⟨localLiftA_unitary_left g (ctx.hG_unit _ hg).1,localLiftA_unitary_right g (ctx.hG_unit _ hg).2⟩
  obtain ⟨hRow,hCol⟩ := comp_gate_support g S T e f hUnit.1 hMove'
  let A := g.submatrix (gateEmbedding f) (gateEmbedding e)
  have hA := restrict_unitary (gateEmbedding f) (gateEmbedding e) g hUnit.1 hUnit.2 hRow hCol
  have hScaleNe (ε t : ℝ) (hε : ε = 1 ∨ ε = -1) (ht : t ≠ 0) : ε*(t/2) ≠ 0 := by
    rcases hε with rfl | rfl <;> simp [ht]
  have hOppEdge (c : GraphComp H hH) (e : Qubit × Qubit ≃ ↥(compSet H hH c))
      (hColor : ∀ a i, color (colorEmbedding e (a,i)) = a) (i j : Qubit) :
      H (colorEmbedding e (0,i)) (colorEmbedding e (1,j)) ≠ 0 := by
    apply r3_g16_opposite_colors_edge ctx H hH hDiag hNe hKern hSlice hr hLarge g hg hG color hProper
    · exact ((Finset.mem_filter.mp (colorEmbedding_mem e (0,i))).2).trans
        ((Finset.mem_filter.mp (colorEmbedding_mem e (1,j))).2).symm
    · rw [hColor,hColor]
      decide
  obtain ⟨Fi,hFiL,hFiR,hFiNe,hFi⟩ :=
    phase_color_restriction H hH S e color hColor hProper _ (hScaleNe ei ti hei hti)
      (supportedPhase_square_sign H S _ ei hei heSq) (hOppEdge c e hColor)
  obtain ⟨Fo,hFoL,hFoR,hFoNe,hFo⟩ :=
    phase_color_restriction H hH T f color hf hProper _ (hScaleNe eo tOut heo hto)
      (supportedPhase_square_sign H T _ eo heo hfSq) (hOppEdge d f hf)
  have hRestrictZ := restrict_pauli e f g hRow hCol pauliZ (1 : CMatrix M M)
  have hMul (S : Finset M) (t ε : ℝ) :
      (ε : ℂ) • ((1 : QMat) ⊗ₖ supportedPhase H S t) =
       (1 : QMat) ⊗ₖ supportedPhase H S (ε*t) := by
    ext x y
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply, supportedPhase,
      Complex.ofReal_mul]
    split <;> ring
  have hRawI : ((1 : QMat) ⊗ₖ mediatorSupportProj S) *
      (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) =
      (1 : QMat) ⊗ₖ supportedPhase H S (ei*(ti/2)) := by
    rw [← hMul]
    unfold supportedPhase
    simpa [S,mediatorSupportProj,compSet] using hPullZ
  have hRawO : ((1 : QMat) ⊗ₖ mediatorSupportProj T) *
      (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ) =
      (1 : QMat) ⊗ₖ supportedPhase H T (eo*(tOut/2)) := by
    rw [← hMul]
    unfold supportedPhase
    simpa [T,mediatorSupportProj,Matrix.of_apply] using hPushZ
  have hZ1 : Aᴴ * (pauliZ ⊗ₖ (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit))) * A =
      (1 : QMat) ⊗ₖ colorPhase Fi := by
    have hh := congrArg (fun G : Gate => G.submatrix (gateEmbedding e) (gateEmbedding e)) hRawI
    dsimp only at hh
    rw [restrict_left_support, hRestrictZ.1, restrict_kron, hFi,
      Matrix.submatrix_one _ (colorEmbedding f).injective] at hh
    exact hh
  have hZ2 : A * (pauliZ ⊗ₖ (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit))) * Aᴴ =
      (1 : QMat) ⊗ₖ colorPhase Fo := by
    have hh := congrArg (fun G : Gate => G.submatrix (gateEmbedding f) (gateEmbedding f)) hRawO
    dsimp only at hh
    rw [restrict_left_support, hRestrictZ.2, restrict_kron, hFo,
      Matrix.submatrix_one _ (colorEmbedding e).injective] at hh
    exact hh
  have hg' : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  have hG' := r3_g16_adj ctx hr H hH hDiag hNe hKern hSlice d (hLarge d) g hg hG
  obtain ⟨_,_,_,_,_,_,_,J',_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hPushX,_⟩ :=
    r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice d (hLarge d) gᴴ hg' hG'
  have hRawX : gᴴ * (pauliX ⊗ₖ mediatorSupportProj T) * g = pauliZ ⊗ₖ J' := by
    simpa [T,mediatorSupportProj,compSet] using hPushX
  have hX : Aᴴ * (pauliX ⊗ₖ (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit))) * A =
      pauliZ ⊗ₖ J'.submatrix (colorEmbedding e) (colorEmbedding e) := by
    have hh := congrArg (fun G : Gate => G.submatrix (gateEmbedding e) (gateEmbedding e)) hRawX
    dsimp only at hh
    rw [(restrict_pauli e f g hRow hCol pauliX _).1, restrict_supportProj, restrict_kron] at hh
    exact hh
  obtain ⟨P,Q,V,hP,hQ,hV,hForm⟩ :=
    phase_eigen_sectors A hA.1 hA.2 Fi Fo ⟨hFiL,hFiR⟩ ⟨hFoL,hFoR⟩ hZ1 hZ2 _ hX s hs
  exact ⟨d,f,Fi,Fo,P,Q,V,hf,hFiNe,hFoNe,⟨hFiL,hFiR⟩,⟨hFoL,hFoR⟩,
    hP,hQ,hV,hRow,hCol,hForm⟩

end ActualComponent

section NativeFrame

private def sectorBlock (P Q V : QMat) (a d : Qubit) : QMat :=
  if a = 0 then (if d = 0 then P else Q) else (if d = 0 then P*V else -(Q*V))

private def colorColumn (F : QMat) (r : Qubit) : QMat := if r = 0 then 1 else F

private def colorSign (r a : Qubit) : ℂ := if r = 1 ∧ a = 1 then -1 else 1

private theorem colorSign_star (r a : Qubit) : star (colorSign r a) = colorSign r a := by
  fin_cases r <;> fin_cases a <;> simp [colorSign]

private theorem colorSign_sq (r a : Qubit) : colorSign r a * colorSign r a = 1 := by
  fin_cases r <;> fin_cases a <;> simp [colorSign]

private def physicalFrame (Fi Fo P Q V : QMat) (s : ℝ) : CMatrix FrameIndex FrameIndex :=
  ((1 : QMat) ⊗ₖ phaseBasis Fo s) * sectorGate P Q V *
    ((1 : QMat) ⊗ₖ phaseBasis Fi s)ᴴ

private theorem physicalFrame_entry (Fi Fo P Q V : QMat) (s : ℝ) (hs : s*s = 1/2)
    (a r i d t j : Qubit) :
    physicalFrame Fi Fo P Q V s (a,r,i) (d,t,j) =
      (colorSign r d * colorSign t a / 2) *
        ((colorColumn Fo r)ᴴ * sectorBlock P Q V a d * colorColumn Fi t) i j := by
  have hBasis (F : QMat) (a r i b d j : Qubit) :
      ((1 : QMat) ⊗ₖ phaseBasis F s) (a,r,i) (b,d,j) =
      if a = b then (s : ℂ)*colorSign r d * (colorColumn F r)ᴴ i j else 0 := by
    rw [Matrix.kroneckerMap_apply,phaseBasis_entry]
    fin_cases r <;> fin_cases d <;> by_cases h : a = b <;>
      simp [colorColumn,colorSign,h,Matrix.one_apply,eq_comm]
  have hsC : (s : ℂ) * (s : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul,hs]
    norm_num
  have hSector (a d i b t j : Qubit) :
      sectorGate P Q V (a,d,i) (b,t,j) =
        if a = t ∧ d = b then sectorBlock P Q V a d i j else 0 := by
    by_cases h : a = t ∧ d = b
    · simp [sectorGate,sectorBlock,h]
    · simp [sectorGate,h]
  have hStarS : star (s : ℂ) = (s : ℂ) := by simp
  have casesQ (a : Qubit) : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  unfold physicalFrame
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    hBasis,hSector, apply_ite star, star_mul, star_zero, star_star, hStarS, colorSign_star]
  have hSq : (s : ℂ)^2 = 1/2 := by rw [pow_two,hsC]
  rcases casesQ a with rfl | rfl <;> rcases casesQ d with rfl | rfl <;>
    simp <;> ring_nf <;> simp only [hSq] <;> ring

private def colorProjector (F : QMat) (r k : Qubit) : QMat :=
  colorColumn F r * Matrix.single k k (1 : ℂ) * (colorColumn F r)ᴴ

private theorem colorProjector_entry (F : QMat) (r k i j : Qubit) :
    colorProjector F r k i j = colorColumn F r i k * star (colorColumn F r j k) := by
  fin_cases k <;> simp [colorProjector, Matrix.single_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply]

private theorem colorProjector_trace (F : QMat) (hF : Fᴴ*F = 1) (r k : Qubit) :
    (colorProjector F r k).trace = 1 := by
  unfold colorProjector
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  fin_cases r <;> simp [colorColumn,hF]

private theorem colorProjector_herm (F : QMat) (r k : Qubit) :
    (colorProjector F r k)ᴴ = colorProjector F r k := by
  ext i j
  simp [Matrix.conjTranspose_apply,colorProjector_entry,mul_comm]

private def nativePull (G : CMatrix FrameIndex FrameIndex) (r k : Qubit)
    (d t i e u j : Qubit) : ℂ :=
  ∑ a : Qubit, star (G (a,r,k) (d,t,i)) * G (a,r,k) (e,u,j)

private theorem nativePull_frame (Fi Fo P Q V : QMat) (s : ℝ) (hs : s*s = 1/2)
    (r k d t i e u j : Qubit) :
    nativePull (physicalFrame Fi Fo P Q V s) r k d t i e u j =
      (colorSign r d * colorSign r e / 4) *
        ∑ a : Qubit, (colorSign t a * colorSign u a) *
          ((colorColumn Fi t)ᴴ * (sectorBlock P Q V a d)ᴴ * colorProjector Fo r k *
            sectorBlock P Q V a e * colorColumn Fi u) i j := by
  unfold nativePull
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [physicalFrame_entry Fi Fo P Q V s hs,physicalFrame_entry Fi Fo P Q V s hs]
  let X := (colorColumn Fo r)ᴴ * sectorBlock P Q V a d * colorColumn Fi t
  let Y := (colorColumn Fo r)ᴴ * sectorBlock P Q V a e * colorColumn Fi u
  have hX :
      Xᴴ * Matrix.single k k (1 : ℂ) * Y =
        (colorColumn Fi t)ᴴ * (sectorBlock P Q V a d)ᴴ * colorProjector Fo r k *
          sectorBlock P Q V a e * colorColumn Fi u := by
    simp only [X,Y,colorProjector,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hh : (Xᴴ * Matrix.single k k (1 : ℂ) * Y) i j = star (X k i) * Y k j := by
    fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply,
      Matrix.conjTranspose_apply]
  rw [← hX,hh]
  change star ((colorSign r d*colorSign t a/2)*X k i) *
    ((colorSign r e*colorSign u a/2)*Y k j) = _
  have hSig (k a : Qubit) : star (colorSign k a / 2) = colorSign k a / 2 := by
    fin_cases k <;> fin_cases a <;> simp [colorSign]
  simp only [show ∀ x y : ℂ, x*y/2 = x*(y/2) by intros; ring, star_mul, colorSign_star, hSig]
  ring

end NativeFrame

section NativeComplement

private theorem colorSign_mul_colorSign (r a : Qubit) :
    colorSign r a * colorSign r a / 4 = 1 / 4 := by rw [colorSign_sq]

private theorem nativeFrame_average
    (Fi Fo P Q V : QMat) (s : ℝ) (hs : s*s = 1/2)
    (r k t u i j : Qubit) :
    let E := colorProjector Fo r k
    let D := Pᴴ * E * P + Qᴴ * E * Q
    ∑ d : Qubit, nativePull (physicalFrame Fi Fo P Q V s) r k d t i d u j =
      ((colorColumn Fi t)ᴴ *
        (D + (colorSign t 1 * colorSign u 1) • (Vᴴ * D * V)) * colorColumn Fi u) i j / 4 := by
  let E := colorProjector Fo r k
  let D := Pᴴ * E * P + Qᴴ * E * Q
  change _ = ((colorColumn Fi t)ᴴ *
      (D + (colorSign t 1 * colorSign u 1) • (Vᴴ * D * V)) * colorColumn Fi u) i j / 4
  simp only [nativePull_frame Fi Fo P Q V s hs, colorSign_mul_colorSign]
  simp only [Fin.sum_univ_two, sectorBlock, Fin.isValue, zero_ne_one, one_ne_zero, if_true,
    if_false, colorSign, and_false, and_true, one_mul, D,
    ← show E = colorProjector Fo r k from rfl, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg]
  simp only [Matrix.mul_assoc,Matrix.mul_add,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

private theorem nativeFrame_complements
    (Fi Fo P Q V : QMat) (s : ℝ) (hs : s*s = 1/2)
    (hFi : Fiᴴ*Fi = 1 ∧ Fi*Fiᴴ = 1) (hFo : Foᴴ*Fo = 1)
    (hFiNe : ∀ i j, Fi i j ≠ 0) (hP : P*Pᴴ = 1) (hQ : Q*Qᴴ = 1)
    (hDiag : ∀ r k t u i j, (t,i) ≠ (u,j) →
      ∑ d : Qubit, nativePull (physicalFrame Fi Fo P Q V s) r k d t i d u j = 0)
    (r k : Qubit) :
    let E := colorProjector Fo r k
    E + (Q*Pᴴ)ᴴ * E * (Q*Pᴴ) = 1 := by
  let E := colorProjector Fo r k
  let D := Pᴴ * E * P + Qᴴ * E * Q
  have hh (t u i j : Qubit) (h : (t,i) ≠ (u,j)) :
      ((colorColumn Fi t)ᴴ *
        (D+(colorSign t 1*colorSign u 1) • (Vᴴ*D*V))*colorColumn Fi u) i j = 0 := by
    have hz := hDiag r k t u i j h
    rw [nativeFrame_average Fi Fo P Q V s hs] at hz
    exact (div_eq_zero_iff.mp hz).resolve_right (by norm_num)
  have he : (D - Vᴴ*D*V)*Fi = 0 := by
    ext i j
    have ht := hh 0 1 i j (fun h => zero_ne_one (congrArg Prod.fst h))
    simpa [colorColumn,colorSign,sub_eq_add_neg] using ht
  have he' : D = Vᴴ*D*V := by
    have hh := congrArg (· * Fiᴴ) he
    change ((D - Vᴴ*D*V)*Fi)*Fiᴴ = (0 : QMat)*Fiᴴ at hh
    rw [Matrix.mul_assoc, hFi.2, Matrix.mul_one, Matrix.zero_mul] at hh
    exact sub_eq_zero.mp hh
  have hD (i j : Qubit) (hij : i ≠ j) : D i j = 0 := by
    have ht := hh 0 0 i j (fun h => hij (congrArg Prod.snd h))
    simp [colorColumn,colorSign, ← he',Matrix.add_apply] at ht
    exact ht
  have hD' : (Fiᴴ * D * Fi) 0 1 = 0 := by
    have ht := hh 1 1 0 1 (by decide)
    simp [colorColumn,colorSign, ← he', Matrix.mul_add, Matrix.add_mul, Matrix.add_apply] at ht
    exact ht
  exact r3_g16_complement_of_frame_population P Q Fi E hP hQ hFi.1
    (hFiNe 0 0) (hFiNe 0 1) (colorProjector_trace Fo hFo r k) hD hD'

private theorem sectorGate_adjoint (P Q V : QMat) (hP : Pᴴ*P = 1) :
    (sectorGate P Q V)ᴴ = sectorGate Pᴴ (Vᴴ*Pᴴ) (P*Qᴴ) := by
  ext ⟨a,d,i⟩ ⟨b,t,j⟩
  have hP1 : Pᴴ*(P*Qᴴ) = Qᴴ := by rw [← Matrix.mul_assoc,hP,Matrix.one_mul]
  have hP2 : (Vᴴ*Pᴴ)*(P*Qᴴ) = Vᴴ*Qᴴ := by rw [Matrix.mul_assoc,hP1]
  rw [Matrix.conjTranspose_apply]
  fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases t <;>
    simp [sectorGate, hP1,hP2, ← Matrix.conjTranspose_apply, Matrix.conjTranspose_mul]
  change star (-((Q*V) j i)) = -((Vᴴ*Qᴴ) i j)
  rw [star_neg, ← Matrix.conjTranspose_apply, Matrix.conjTranspose_mul]

private theorem physicalFrame_adjoint (Fi Fo P Q V : QMat) (s : ℝ) (hP : Pᴴ*P = 1) :
    (physicalFrame Fi Fo P Q V s)ᴴ = physicalFrame Fo Fi Pᴴ (Vᴴ*Pᴴ) (P*Qᴴ) s := by
  simp only [physicalFrame,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    sectorGate_adjoint P Q V hP, Matrix.mul_assoc]

end NativeComplement

section NativeNaturality

variable {B : Type} [Fintype B] [DecidableEq B]
local notation "M" => Qubit × B
local notation "Gate" => CMatrix (Qubit × M) (Qubit × M)

private theorem restricted_native_diagonal (ω : CMatrix Path Path) (a : Gate)
    {S T : Finset M} (e : Qubit × Qubit ≃ ↥S) (f : Qubit × Qubit ≃ ↥T)
    (hMarg : reducedA_r3 ω = (1/2 : ℂ) • (1 : QMat))
    (hDiag : ∀ k i j, i ≠ j → compressedEffect ω (localLiftA a) k i j = 0)
    (r k t u i j : Qubit) (hij : (t,i) ≠ (u,j)) :
    ∑ d : Qubit, nativePull (a.submatrix (gateEmbedding f) (gateEmbedding e)) r k d t i d u j = 0 := by
  let k₀ := colorEmbedding f (r,k)
  let i₀ := colorEmbedding e (t,i)
  let j₀ := colorEmbedding e (u,j)
  have hn : i₀ ≠ j₀ := fun h => hij ((colorEmbedding e).injective h)
  have h := localA_native_population ω a k₀ j₀ i₀
  rw [hDiag k₀ i₀ j₀ hn,hMarg] at h
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.sum_univ_two,
    zero_ne_one, one_ne_zero, if_false, if_true, mul_zero, zero_mul, zero_add, add_zero] at h
  simp only [nativePull,Matrix.submatrix_apply,Fin.sum_univ_two]
  change star (a (0,k₀) (0,i₀)) * a (0,k₀) (0,j₀) +
    star (a (1,k₀) (0,i₀)) * a (1,k₀) (0,j₀) +
    (star (a (0,k₀) (1,i₀)) * a (0,k₀) (1,j₀) +
      star (a (1,k₀) (1,i₀)) * a (1,k₀) (1,j₀)) = 0
  linear_combination -2*h

private theorem split_chart_weight_unit (b : Gate) (hb : bᴴ * b = 1)
    {Packet : Type} (chart : SplitPacketChart b Packet) (p : Packet) (a r : Qubit) :
    chart.weight p a r * star (chart.weight p a r) = 1 := by
  have hh := congrFun (congrFun hb (r,chart.input (p,a))) (r,chart.input (p,a))
  change (bᴴ * b) (r,chart.input (p,a)) (r,chart.input (p,a)) = (1 : Gate) _ _ at hh
  rw [Matrix.one_apply_eq, Matrix.mul_apply, Fintype.sum_prod_type] at hh
  have h (x : Qubit) :
      ∑ k : M, bᴴ (r,chart.input (p,a)) (x,k) * b (x,k) (r,chart.input (p,a)) =
        if x = a then star (chart.weight p a r) * chart.weight p a r else 0 := by
    by_cases hxa : x = a
    · simp [Matrix.conjTranspose_apply,chart.column,hxa]
    · simp [Matrix.conjTranspose_apply,chart.column,hxa]
  simp only [h,Finset.sum_ite_eq',Finset.mem_univ,if_true] at hh
  simpa only [mul_comm] using hh

private def xSource (α β : ℂ) : CMatrix Path Path := fun u v =>
  if u = (0,0) ∧ v = (1,1) then α else
  if u = (0,1) ∧ v = (1,0) then β else
  if u = (1,0) ∧ v = (0,1) then star β else
  if u = (1,1) ∧ v = (0,0) then star α else 0

private theorem odd_eq_xSource (ω : CMatrix Path Path) (hHerm : ω.IsHermitian)
    (hSupp : ∀ x y : Path, x.1 = y.1 ∨ x.2 = y.2 →
      (ω x y - bobParity x * ω x y * bobParity y)/2 = 0) :
    (fun x y : Path => (ω x y - bobParity x * ω x y * bobParity y)/2) =
      xSource (ω (0,0) (1,1)) (ω (0,1) (1,0)) := by
  ext ⟨a,r⟩ ⟨b,t⟩
  have hS (x y : Path) : ω x y = star (ω y x) :=
    (congrFun (congrFun hHerm.eq x) y).symm
  fin_cases a <;> fin_cases r <;> fin_cases b <;> fin_cases t <;>
    dsimp only [xSource]
  all_goals first
    | exact hSupp _ _ (.inl rfl)
    | exact hSupp _ _ (.inr rfl)
    | simp [bobParity,hS (1,0) (0,1),hS (1,1) (0,0)]

private theorem crossing_population_of_native_readout (b a : Gate)
    {Packet : Type} (chart : SplitPacketChart b Packet) (p q : Packet)
    (α β : ℂ) (k : M)
    (hOff : ∀ x u : Qubit, a (x,k) (u,chart.output (p,1)) = 0)
    (hRead : (compressedEffect (xSource α β) (localLiftA a * localLiftB b) k *
      Matrix.single (chart.input (p,0)) (chart.input (q,0)) 1).trace = 0) :
    ∑ x : Qubit,
      (α * (a (x,k) (0,chart.output (p,0)) * star (a (x,k) (1,chart.output (q,1)))) +
      star β * (a (x,k) (1,chart.output (p,0)) * star (a (x,k) (0,chart.output (q,1))))) = 0 := by
  rw [raw_postB_population] at hRead
  have h :=
    mul_ne_zero (chart.weight_ne p 0 0) (star_ne_zero.mpr (chart.weight_ne q 0 1))
  apply (mul_eq_zero.mp ?_).resolve_left h
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, xSource, Prod.mk.injEq, Fin.isValue,
    zero_ne_one, one_ne_zero, false_and, and_false, true_and, and_true, if_true, if_false,
    hOff, zero_mul, mul_zero, star_mul, zero_add, add_zero] at hRead
  simp only [Fin.sum_univ_two]
  linear_combination hRead

end NativeNaturality

section ColorGauge

private theorem unit_diagonal (d : Qubit → ℂ) (hd : ∀ i, d i * star (d i) = 1) :
    (Matrix.diagonal d)ᴴ * Matrix.diagonal d = 1 ∧
      Matrix.diagonal d * (Matrix.diagonal d)ᴴ = 1 := by
  constructor
  · rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i => (mul_comm _ _).trans (hd i))
  · rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext hd)

private theorem norm_mul_star (z : ℂ) : z * star z = (‖z‖ : ℂ)^2 := by
  rw [Complex.star_def,Complex.mul_conj, ← Complex.sq_norm, Complex.ofReal_pow]

private theorem complement_has_zero_diag (F R : QMat) (hFL : Fᴴ*F = 1)
    (h : ∀ r k, colorProjector F r k + Rᴴ * colorProjector F r k * R = 1) :
    (∀ i, R i i = 0) ∧ (∀ i, (Fᴴ * R * F) i i = 0) := by
  have hh (S : QMat) (k : Qubit)
      (hS : Matrix.single k k (1 : ℂ) + Sᴴ * Matrix.single k k 1 * S = 1) :
      S k k = 0 := by
    have he := congrFun (congrFun hS k) k
    change (Matrix.single k k (1 : ℂ) + Sᴴ * Matrix.single k k 1 * S : QMat) k k =
      (1 : QMat) k k at he
    have he' : star (S k k) * S k k = 0 := by
      fin_cases k <;> simp [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two,
        Matrix.single_apply,Matrix.conjTranspose_apply] at he ⊢ <;> exact he
    rcases mul_eq_zero.mp he' with h | h
    · exact star_eq_zero.mp h
    · exact h
  constructor
  · intro i
    apply hh R i
    simpa [colorProjector,colorColumn] using h 0 i
  · intro i
    apply hh _ i
    have he : F * Matrix.single i i (1 : ℂ) * Fᴴ +
        Rᴴ * (F * Matrix.single i i (1 : ℂ) * Fᴴ) * R = 1 := by
      simpa [colorProjector,colorColumn] using h 1 i
    have hId : Fᴴ * (F * Matrix.single i i (1 : ℂ) * Fᴴ) * F =
        Matrix.single i i 1 := by
      simp only [Matrix.mul_assoc,← Matrix.mul_assoc Fᴴ F,hFL,Matrix.one_mul,Matrix.mul_one]
    have hprod :
        (Fᴴ*R*F)ᴴ * Matrix.single i i (1 : ℂ) * (Fᴴ*R*F) =
          Fᴴ * (Rᴴ * (F * Matrix.single i i (1 : ℂ) * Fᴴ) * R) * F := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    rw [hprod]
    nth_rw 1 [← hId]
    rw [← Matrix.add_mul,← Matrix.mul_add,he,Matrix.mul_one,hFL]

private theorem rotate_first_column (F : QMat) (hF : Fᴴ*F = 1)
    (h0 : F 0 0 ≠ 0) (h1 : F 1 0 ≠ 0) :
    ∃ (d v : Qubit → ℂ) (c s : ℝ), (∀ i, d i * star (d i) = 1) ∧
      (∀ i, v i * star (v i) = 1) ∧ c ≠ 0 ∧ s ≠ 0 ∧ c^2+s^2 = 1 ∧
      Matrix.diagonal d * F = realColorRotation c s * Matrix.diagonal v ∧ v 0 = 1 := by
  let c := ‖F 0 0‖
  let s := ‖F 1 0‖
  have hc : c ≠ 0 := norm_ne_zero_iff.mpr h0
  have hs : s ≠ 0 := norm_ne_zero_iff.mpr h1
  let d : Qubit → ℂ := fun i =>
    if i = 0 then (c : ℂ) / F 0 0 else -(s : ℂ) / F 1 0
  have hd (i : Qubit) : d i * star (d i) = 1 := by
    have hn (z : ℂ) (hz : z ≠ 0) : ((‖z‖ : ℂ) / z) * star ((‖z‖ : ℂ) / z) = 1 := by
      rw [star_div₀]
      have hreal : star (‖z‖ : ℂ) = (‖z‖ : ℂ) := by simp
      rw [hreal, div_mul_div_comm, norm_mul_star, ← pow_two]
      simp [norm_ne_zero_iff.mpr hz]
    fin_cases i
    · simpa [d,c] using hn _ h0
    · have hneg : d 1 = -((s : ℂ) / F 1 0) := by simp [d,neg_div]
      change d 1 * star (d 1) = 1
      rw [hneg,star_neg,neg_mul_neg]
      exact hn _ h1
  let G := Matrix.diagonal d * F
  have hG : Gᴴ*G = 1 := by
    simp only [G,Matrix.conjTranspose_mul,Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal d)ᴴ,
      (unit_diagonal d hd).1,Matrix.one_mul,hF]
  have hC : G 0 0 = (c : ℂ) := by simp [G,Matrix.diagonal_mul,d,h0]
  have hS : G 1 0 = -(s : ℂ) := by simp [G,Matrix.diagonal_mul,d,h1]
  have hEntry (i j : Qubit) :
      star (G 0 i)*G 0 j + star (G 1 i)*G 1 j = (1 : QMat) i j := by
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two] using
      congrFun (congrFun hG i) j
  have hc' : c^2+s^2 = 1 := by
    have hh := hEntry 0 0
    rw [hC,hS] at hh
    apply Complex.ofReal_injective
    push_cast
    simpa [pow_two] using hh
  let w := G 0 1 / (s : ℂ)
  have hw0 : G 0 1 = (s : ℂ)*w := by
    rw [mul_comm,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs)]
  have hw1 : G 1 1 = (c : ℂ)*w := by
    have hh := hEntry 0 1
    rw [hC,hS,hw0] at hh
    have h' : (s : ℂ) * (G 1 1 - (c : ℂ)*w) = 0 := by
      simp only [star_neg,Complex.star_def,Complex.conj_ofReal,Matrix.one_apply_ne
        (show (0 : Qubit) ≠ 1 by decide)] at hh
      linear_combination -hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left (Complex.ofReal_ne_zero.mpr hs))
  have hw : w * star w = 1 := by
    have hh := hEntry 1 1
    rw [hw0,hw1] at hh
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal,Matrix.one_apply_eq] at hh
    have hcs : (c : ℂ)^2+(s : ℂ)^2 = 1 := by exact_mod_cast hc'
    simp only [← Complex.star_def] at hh
    linear_combination hh - (w*star w)*(hcs)
  let v : Qubit → ℂ := fun i => if i = 0 then 1 else w
  refine ⟨d,v,c,s,hd,?_,hc,hs,hc',?_,by simp [v]⟩
  · intro i
    fin_cases i
    · simp [v]
    · exact hw
  · change G = _
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [realColorRotation,pauliY,Matrix.mul_diagonal,Matrix.smul_apply,
        Matrix.add_apply, Matrix.of_apply, v,hC,hS,hw0,hw1] <;>
      ring_nf <;> simp [pow_two,Complex.I_mul_I]

end ColorGauge

section CrossingFrame

private theorem anti_diagonal_pair (V : QMat) (hV : Vᴴ * V = 1)
    (hDiag : ∀ i, V i i = 0) : ∀ i, V i (1-i) * star (V i (1-i)) = 1 := by
  intro i
  have hd (j : Qubit) := congrFun (congrFun hV j) j
  fin_cases i
  · have hh := hd 1
    simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,hDiag,mul_comm] using hh
  · have hh := hd 0
    simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,hDiag,mul_comm] using hh

private theorem phase_average_anti_diagonal (V A : QMat) (hV : Vᴴ * V = 1)
    (hDiag : ∀ i, V i i = 0) (hTrace : A.trace = 0) :
    A + Vᴴ*A*V = (A*Vᴴ).trace • V := by
  have hu := anti_diagonal_pair V hV hDiag
  have h01 : V 0 1 * star (V 0 1) = 1 := by simpa using hu 0
  have h10 : V 1 0 * star (V 1 0) = 1 := by simpa using hu 1
  have ht : A 0 0 + A 1 1 = 0 := by
    simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hTrace
  have qb (a : Qubit) : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  ext i j
  rcases qb i with rfl | rfl <;> rcases qb j with rfl | rfl <;>
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,hDiag,star_zero,
      zero_mul,mul_zero,zero_add,add_zero]
  · linear_combination ht + A 1 1 * h10
  · linear_combination -(A 0 1) * h01
  · linear_combination -(A 1 0) * h10
  · linear_combination ht + A 0 0 * h01

private theorem anti_diagonal_product_diagonal (R A : QMat)
    (hR : ∀ i, R i i = 0) (hA : ∀ i, A i i = 0) :
    ∀ i j, i ≠ j → (R*A) i j = 0 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [Matrix.mul_apply,Fin.sum_univ_two]

private theorem anti_diagonal_mul_edge_norm (V F : QMat)
    (hV : Vᴴ * V = 1 ∧ V*Vᴴ = 1)
    (hDiag : ∀ i, V i i = 0) (i j : Qubit) :
    ‖(V*F) i j‖ = ‖F (1-i) j‖ ∧ ‖(Vᴴ*F) i j‖ = ‖F (1-i) j‖ := by
  have hUnit (A : QMat) (hL : Aᴴ*A = 1) (hD : ∀ i, A i i = 0) :
      ‖(A*F) i j‖ = ‖F (1-i) j‖ := by
    have hu := anti_diagonal_pair A hL hD i
    have hNorm : ‖A i (1-i)‖ = 1 := by
      have hh := congrArg norm hu
      simp only [norm_mul,Complex.star_def,Complex.norm_conj,norm_one] at hh
      nlinarith [norm_nonneg (A i (1-i))]
    fin_cases i
    · have h0 : ‖A 0 1‖ = 1 := hNorm
      simp [Matrix.mul_apply,Fin.sum_univ_two,hD,h0]
    · have h1 : ‖A 1 0‖ = 1 := hNorm
      simp [Matrix.mul_apply,Fin.sum_univ_two,hD,h1]
  exact ⟨hUnit V hV.1 hDiag,hUnit Vᴴ (by simpa using hV.2)
    (fun i => by simp [Matrix.conjTranspose_apply,hDiag])⟩

private theorem trace_colorProjector_mul (F A : QMat) (r k : Qubit) :
    (colorProjector F r k * A).trace =
      ((colorColumn F r)ᴴ * A * colorColumn F r) k k := by
  let C := colorColumn F r
  change (C * Matrix.single k k (1 : ℂ) * Cᴴ * A).trace = (Cᴴ * A * C) k k
  rw [Matrix.mul_assoc C,Matrix.mul_assoc C,Matrix.trace_mul_comm C,
    Matrix.mul_assoc (Matrix.single k k 1), Matrix.mul_assoc (Matrix.single k k 1),
    Matrix.trace_mul_comm (Matrix.single k k 1),Matrix.trace_mul_single]
  simp

private theorem crossing_frame_pair
    (Fi Fo P Q V : QMat) (s : ℝ) (hs : s*s = 1/2) (r k i j : Qubit) :
    let E := colorProjector Fo r k
    let A := Pᴴ * E * Q
    let G := physicalFrame Fi Fo P Q V s
    nativePull G r k 0 0 i 1 1 j =
      (colorSign r 1 / 4) * ((A+Vᴴ*A*V)*Fi) i j ∧
    nativePull G r k 1 0 i 0 1 j =
      (colorSign r 1 / 4) * ((Aᴴ+Vᴴ*Aᴴ*V)*Fi) i j := by
  dsimp only
  constructor <;>
    rw [nativePull_frame Fi Fo P Q V s hs] <;>
    simp [Fin.sum_univ_two, sectorBlock,colorColumn,colorSign,Matrix.conjTranspose_mul,
      colorProjector_herm,Matrix.mul_assoc,Matrix.add_mul,Matrix.add_apply]

private theorem crossing_frame_false
    (Fi Fo P Q V : QMat) (s : ℝ) (hs : s*s = 1/2)
    (hFiNe : ∀ i j, Fi i j ≠ 0) (hFoNe : ∀ i j, Fo i j ≠ 0)
    (hFo : Foᴴ*Fo = 1 ∧ Fo*Foᴴ = 1)
    (hP : Pᴴ*P = 1 ∧ P*Pᴴ = 1) (hQ : Qᴴ*Q = 1 ∧ Q*Qᴴ = 1)
    (hV : Vᴴ*V = 1 ∧ V*Vᴴ = 1)
    (hDV : ∀ i, V i i = 0)
    (hR : (∀ i, (Q*Pᴴ) i i = 0) ∧ (∀ i, (Foᴴ*(Q*Pᴴ)*Fo) i i = 0))
    (α β : ℂ) (hRank : ‖α‖ ≠ ‖β‖) (i j : Qubit)
    (hRead : ∀ r k, let G := physicalFrame Fi Fo P Q V s
      α * star (nativePull G r k 0 0 i 1 1 j) +
      star β * star (nativePull G r k 1 0 i 0 1 j) = 0) : False := by
  let R := Q*Pᴴ
  let U := P*Vᴴ*Pᴴ
  have hUV : U*Uᴴ = 1 := by
    simp only [U,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc Pᴴ P,hP.1,Matrix.one_mul,← Matrix.mul_assoc Vᴴ V,hV.1,
      hP.2]
  have hTrU : U.trace = 0 := by
    rw [show U = P*Vᴴ*Pᴴ from rfl,Matrix.trace_mul_comm, ← Matrix.mul_assoc,hP.1,Matrix.one_mul]
    simp [Matrix.trace,Matrix.diag_apply,hDV]
  have hNeEdges := anti_diagonal_mul_edge_norm V Fi hV hDV i j
  have hReturn (r k : Qubit) :
      ((colorColumn Fo r)ᴴ * (R*U) * colorColumn Fo r) k k = 0 := by
    let E := colorProjector Fo r k
    let A := Pᴴ*E*Q
    have hTrA : A.trace = 0 := by
      rw [show A = Pᴴ*E*Q from rfl,Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        Matrix.trace_mul_comm (Q*Pᴴ) E]
      change (E*R).trace = 0
      rw [trace_colorProjector_mul]
      fin_cases r
      · simpa [colorColumn] using hR.1 k
      · simpa [colorColumn] using hR.2 k
    let coeff := (A*Vᴴ).trace
    have hAvg : A+Vᴴ*A*V = coeff • V := phase_average_anti_diagonal V A hV.1 hDV hTrA
    have hAvg' : Aᴴ+Vᴴ*Aᴴ*V = star coeff • Vᴴ := by
      simpa only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,
        Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc] using congrArg Matrix.conjTranspose hAvg
    have hh := hRead r k
    dsimp only at hh
    obtain ⟨hl,hr⟩ := crossing_frame_pair Fi Fo P Q V s hs r k i j
    change nativePull (physicalFrame Fi Fo P Q V s) r k 0 0 i 1 1 j =
      (colorSign r 1/4) * ((A+Vᴴ*A*V)*Fi) i j at hl
    change nativePull (physicalFrame Fi Fo P Q V s) r k 1 0 i 0 1 j =
      (colorSign r 1/4) * ((Aᴴ+Vᴴ*Aᴴ*V)*Fi) i j at hr
    rw [hl,hr,hAvg,hAvg'] at hh
    simp only [Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,star_mul,star_star] at hh
    have hEq :
        star (colorSign r 1/4) *
          ((star β * star ((Vᴴ*Fi) i j)) * coeff +
           (α * star ((V*Fi) i j)) * star coeff) = 0 := by linear_combination hh
    have hS : star (colorSign r 1 / 4) ≠ 0 := by
      fin_cases r <;> simp [colorSign]
    have hMods : ‖star β * star ((Vᴴ*Fi) i j)‖ ≠ ‖α * star ((V*Fi) i j)‖ := by
      simp only [norm_mul,Complex.star_def,Complex.norm_conj,hNeEdges.1,hNeEdges.2]
      exact fun he => hRank (mul_right_cancel₀ (norm_ne_zero_iff.mpr (hFiNe _ _)) he.symm)
    have hcoeff := r3_g16_odd_orientation_injective _ _ coeff hMods ((mul_eq_zero.mp hEq).resolve_left hS)
    calc
      _ = (E*(R*U)).trace := (trace_colorProjector_mul Fo _ r k).symm
      _ = coeff := by
        dsimp only [coeff,A,E,R,U]
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ P,hP.1,Matrix.one_mul]
        rw [Matrix.trace_mul_comm Pᴴ,Matrix.mul_assoc,Matrix.mul_assoc]
      _ = 0 := hcoeff
  have hRunit : Rᴴ*R = 1 := by
    simp only [R,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc Qᴴ Q,hQ.1,Matrix.one_mul,hP.2]
  have hD (F : QMat) (hF : Fᴴ*F = 1 ∧ F*Fᴴ = 1)
      (hZ : ∀ k, (Fᴴ*R*F) k k = 0) (hA : ∀ k, (Fᴴ*(R*U)*F) k k = 0) :
      ∀ i j, i ≠ j → (Fᴴ*U*F) i j = 0 := by
    have he : (Fᴴ*R*F)ᴴ * (Fᴴ*(R*U)*F) = Fᴴ*U*F := by
      simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
        ← Matrix.mul_assoc F Fᴴ,hF.2,Matrix.one_mul,← Matrix.mul_assoc Rᴴ R,hRunit,Matrix.mul_assoc]
    rw [← he]
    exact anti_diagonal_product_diagonal _ _ (fun i => by simp [Matrix.conjTranspose_apply,hZ]) hA
  have hUdiag : ∀ i j, i ≠ j → U i j = 0 := by
    simpa [colorColumn] using hD 1 (by simp) (by simpa using hR.1)
      (fun i => by simpa [colorColumn] using hReturn 0 i)
  have hUF : (Foᴴ*U*Fo) 0 1 = 0 :=
    hD Fo hFo hR.2 (fun i => by simpa [colorColumn] using hReturn 1 i) 0 1 (by decide)
  have he := r3_g16_diagonal_in_two_color_bases U Fo hFo.1 (hFoNe 0 0) (hFoNe 0 1)
    hUdiag hUF
  have h0 : U 0 0 = 0 := by
    have hh := congrArg Matrix.trace he
    rw [hTrU,Matrix.trace_smul,Matrix.trace_one] at hh
    norm_num at hh
    exact hh
  have hz : U = 0 := by simpa [h0] using he
  rw [hz,Matrix.zero_mul] at hUV
  exact zero_ne_one hUV

end CrossingFrame

section CrossingPackets

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
variable (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
variable (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
  (∀ i, X i i = 0) ∧ (H * X).trace = 0)
variable (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
variable (hLarge : ∀ c : GraphComp H hH, 3 ≤ (compSet H hH c).card)
variable (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
variable (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
variable (hSliceB : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)

include hDiag hNe hKern hSlice hr hLarge hg hG hSliceB in
/-- The native odd population excludes a crossing output packet. -/
theorem r3_g16_no_crossing_output_packet
    (hTwo : ∃ c d : GraphComp H hH, c ≠ d)
    (b : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hb : localLiftB b ∈ ctx.G) (hSplit : IsR3SplitOrLocal b Set.univ)
    {Packet : Type} (chart : SplitPacketChart b Packet)
    (c : GraphComp H hH) (p q : Packet) (hpq : p ≠ q)
    (hp0 : chart.output (p,0) ∈ compSet H hH c)
    (hp1 : chart.output (p,1) ∉ compSet H hH c)
    (hq1 : chart.output (q,1) ∈ compSet H hH c) : False := by
  let color (j : Qubit × B) := (chart.output.symm j).2
  have hProper : ∀ i j, H i j ≠ 0 → color i ≠ color j :=
    (r3_g16_adjoint_chart_proper ctx H hH hDiag hNe hKern hSlice hr hLarge g hg hG
      hSliceB b hb hSplit chart).2
  obtain ⟨e,he⟩ := r3_g16_component_color_chart ctx H hH hDiag hNe hKern hSlice hr hLarge
    g hg hG color hProper c
  let s := Real.sqrt (1/2)
  have hs : s*s = 1/2 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨d,f,Fi,Fo,P,Q,V,hf,hFiNe,hFoNe,hFi,hFo,hP,hQ,hV,hRow,hCol,hForm⟩ :=
    actual_phase_sectors ctx H hH hDiag hNe hKern hSlice hr hLarge g hg hG
      c e color hProper he s hs
  change g.submatrix (gateEmbedding f) (gateEmbedding e) =
    physicalFrame Fi Fo P Q V s at hForm
  have hMarg := (r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c (hLarge c) g hg hG).2.1
  have hDiagA := r3_g16_native_A_population_diagonal ctx H hH hDiag hNe hKern hSlice hr hLarge
    g hg hG hTwo g hg
  have hD := restricted_native_diagonal ctx.ω.matrix g e f hMarg hDiagA
  rw [hForm] at hD
  have hComp (r k : Qubit) := nativeFrame_complements Fi Fo P Q V s hs
    hFi hFo.1 hFiNe hP.2 hQ.2 hD r k
  have hR := complement_has_zero_diag Fo (Q*Pᴴ) hFo.1 hComp
  have hg' : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  have hD' := restricted_native_diagonal ctx.ω.matrix gᴴ f e hMarg
    (r3_g16_native_A_population_diagonal ctx H hH hDiag hNe hKern hSlice hr hLarge
      g hg hG hTwo gᴴ hg')
  have hForm' : gᴴ.submatrix (gateEmbedding e) (gateEmbedding f) =
      physicalFrame Fo Fi Pᴴ (Vᴴ*Pᴴ) (P*Qᴴ) s := by
    rw [← Matrix.conjTranspose_submatrix, hForm, physicalFrame_adjoint Fi Fo P Q V s hP.1]
  rw [hForm'] at hD'
  have hQ' : (Vᴴ*Pᴴ)*(Vᴴ*Pᴴ)ᴴ = 1 := by
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc Pᴴ P,hP.1,Matrix.one_mul,hV.1]
  have hComp' (r k : Qubit) :
      colorProjector Fi r k + (Vᴴ)ᴴ * colorProjector Fi r k * Vᴴ = 1 := by
    have hh := nativeFrame_complements Fo Fi Pᴴ (Vᴴ*Pᴴ) (P*Qᴴ) s hs
      hFo hFi.1 hFoNe (by simpa using hP.1) hQ' hD' r k
    simpa only [Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,hP.1,Matrix.mul_one] using hh
  have hDV (i : Qubit) : V i i = 0 := by
    have hz := (complement_has_zero_diag Fi Vᴴ hFi.1 hComp').1 i
    exact star_eq_zero.mp hz
  obtain ⟨⟨a,i⟩,hi⟩ := e.surjective ⟨chart.output (p,0),hp0⟩
  obtain ⟨⟨z,j⟩,hj⟩ := e.surjective ⟨chart.output (q,1),hq1⟩
  have hi' : colorEmbedding e (a,i) = chart.output (p,0) := congrArg Subtype.val hi
  have hj' : colorEmbedding e (z,j) = chart.output (q,1) := congrArg Subtype.val hj
  have ha : a = 0 := by
    calc
      a = color (colorEmbedding e (a,i)) := (he a i).symm
      _ = 0 := by rw [hi']; simp [color]
  have hz : z = 1 := by
    calc
      z = color (colorEmbedding e (z,j)) := (he z j).symm
      _ = 1 := by rw [hj']; simp [color]
  subst a
  subst z
  let α := ctx.ω.matrix (0,0) (1,1)
  let β := ctx.ω.matrix (0,1) (1,0)
  have hRank : ‖α‖ ≠ ‖β‖ :=
    r3_g16_transverse_norm_ne ctx H hH hDiag hNe hKern hSlice hr hLarge g hg hG hSliceB
  have hSource := odd_eq_xSource ctx.ω.matrix ctx.ω.positive.isHermitian
    (r3_g16_full_split_odd_support ctx H hH hDiag hNe hKern hSlice hr hLarge g hg hG b hb hSplit)
  apply crossing_frame_false Fi Fo P Q V s hs hFiNe hFoNe hFo hP hQ hV hDV hR α β hRank i j
  intro r k
  dsimp only
  let k₀ := colorEmbedding f (r,k)
  have hOff (x u : Qubit) : g (x,k₀) (u,chart.output (p,1)) = 0 :=
    hRow (x,r,k) (u,chart.output (p,1)) (fun he => hp1 ((mem_gateEmbedding e _).mp he))
  have hJoint := (r3_g16_full_chart_joint_odd ctx H hH hDiag hNe hKern hSlice hr hLarge
    g hg hG hSliceB b g hb hg hSplit chart p q hpq).2.2 k₀
  change (compressedEffect
      (fun x y => (ctx.ω.matrix x y - bobParity x * ctx.ω.matrix x y * bobParity y)/2)
      (localLiftA g*localLiftB b) k₀ * Matrix.single (chart.input (p,0))
        (chart.input (q,0)) 1).trace = 0 at hJoint
  rw [hSource] at hJoint
  have hRead := crossing_population_of_native_readout b g chart p q α β k₀ hOff hJoint
  rw [← hForm]
  simp only [nativePull,Matrix.submatrix_apply,Fin.sum_univ_two,star_add,star_mul,star_star]
  simp only [Fin.sum_univ_two] at hRead
  have hEntry (x u v w : Qubit) :
      g ((gateEmbedding f) (x,r,k)) ((gateEmbedding e) (u,v,w)) =
        g (x,k₀) (u,colorEmbedding e (v,w)) := rfl
  simp only [hEntry,hi',hj']
  linear_combination hRead

end CrossingPackets

section GaugeNaturality

private theorem multiplied_frame_unit (D A : QMat)
    (hD : Dᴴ*D = 1 ∧ D*Dᴴ = 1) (hA : Aᴴ*A = 1 ∧ A*Aᴴ = 1) :
    (D*A)ᴴ*(D*A) = 1 ∧ (D*A)*(D*A)ᴴ = 1 := by
  constructor
  · simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Dᴴ D,
      hD.1,Matrix.one_mul,hA.1]
  · simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc A Aᴴ,
      hA.2,Matrix.one_mul,hD.2]

private theorem diag_conjugate_diag_zero (A : QMat) (d : Qubit → ℂ)
    (hA : ∀ i, A i i = 0) :
    ∀ i, (Matrix.diagonal d * A * (Matrix.diagonal d)ᴴ) i i = 0 := by
  intro i
  simp [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul,Matrix.mul_diagonal,hA]

private theorem two_color_gauge
    (F R : QMat) (hF : Fᴴ*F = 1 ∧ F*Fᴴ = 1) (hFNe : ∀ i j, F i j ≠ 0)
    (hR : Rᴴ*R = 1 ∧ R*Rᴴ = 1)
    (hRD : ∀ i, R i i = 0) (hRDF : ∀ i, (Fᴴ*R*F) i i = 0) :
    ∃ (d v : Qubit → ℂ) (c s : ℝ) (r : ℂ),
      (∀ i, d i * star (d i) = 1) ∧ (∀ i, v i * star (v i) = 1) ∧
      c ≠ 0 ∧ s ≠ 0 ∧ c^2+s^2 = 1 ∧ r*star r = 1 ∧
      Matrix.diagonal d * F = realColorRotation c s * Matrix.diagonal v ∧
      Matrix.diagonal d * R * (Matrix.diagonal d)ᴴ = r • pauliY := by
  obtain ⟨d,v,c,s,hd,hv,hc,hs,hcs,hForm,hv0⟩ :=
    rotate_first_column F hF.1 (hFNe 0 0) (hFNe 1 0)
  let D := Matrix.diagonal d
  let R' := D*R*Dᴴ
  let F' := D*F
  have hD := unit_diagonal d hd
  change Dᴴ*D = 1 ∧ D*Dᴴ = 1 at hD
  have hR' :=
    multiplied_frame_unit (D*R) Dᴴ (multiplied_frame_unit D R hD hR)
      (by simpa only [Matrix.conjTranspose_conjTranspose] using And.intro hD.2 hD.1)
  have he : F'ᴴ*R'*F' = Fᴴ*R*F := by
    simp only [F',R',Matrix.conjTranspose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc Dᴴ D,hD.1,Matrix.one_mul]
  have hR'd (i : Qubit) : R' i i = 0 := diag_conjugate_diag_zero R d hRD i
  have hF0 : F' 0 0 = (c : ℂ) := by
    change (Matrix.diagonal d * F) 0 0 = _
    rw [hForm]
    simp [realColorRotation,pauliY,Matrix.mul_diagonal,hv0]
  have hF1 : F' 1 0 = -(s : ℂ) := by
    change (Matrix.diagonal d * F) 1 0 = _
    rw [hForm]
    simp [realColorRotation,pauliY,Matrix.mul_diagonal,hv0]
    ring_nf
    simp [pow_two,Complex.I_mul_I]
  have hOffSum : R' 0 1 + R' 1 0 = 0 := by
    have hh : (F'ᴴ*R'*F') 0 0 = 0 := by rw [he]; exact hRDF 0
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,
      hF0,hF1,hR'd,mul_zero,zero_add,add_zero,
      Complex.star_def,map_neg,Complex.conj_ofReal] at hh
    have heq : -(c : ℂ)*(s : ℂ)*(R' 0 1 + R' 1 0) = 0 := by linear_combination hh
    exact (mul_eq_zero.mp heq).resolve_left
      (mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hc)) (Complex.ofReal_ne_zero.mpr hs))
  let r := Complex.I * R' 0 1
  have hr : r*star r = 1 := by
    have h01 : R' 0 1 * star (R' 0 1) = 1 := anti_diagonal_pair R' hR'.1 hR'd 0
    rw [show r = Complex.I * R' 0 1 from rfl,star_mul,
      show star Complex.I = -Complex.I by simp]
    calc
      _ = - (Complex.I*Complex.I) * (R' 0 1 * star (R' 0 1)) := by ring
      _ = 1 := by rw [Complex.I_mul_I,h01]; norm_num
  refine ⟨d,v,c,s,r,hd,hv,hc,hs,hcs,hr,hForm,?_⟩
  change R' = r • pauliY
  have hR'10 : R' 1 0 = -R' 0 1 := eq_neg_of_add_eq_zero_right hOffSum
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hR'd,hR'10,r,pauliY,Matrix.smul_apply,Matrix.of_apply]
  all_goals ring_nf; simp [pow_two,Complex.I_mul_I]

private theorem sectorBlock_rephase (P Q V Ai Ao : QMat) (hAi : Aiᴴ*Ai = 1)
    (a d : Qubit) :
    sectorBlock (Ao*P*Aiᴴ) (Ao*Q*Aiᴴ) (Ai*V*Aiᴴ) a d =
      Ao * sectorBlock P Q V a d * Aiᴴ := by
  fin_cases a <;> fin_cases d <;>
    simp [sectorBlock, Matrix.mul_assoc, ← Matrix.mul_assoc Aiᴴ Ai,hAi]

private theorem colorColumn_rephase (F : QMat) (Ai Bi : QMat)
    (hAi : Ai*Aiᴴ = 1) (t : Qubit) :
    colorColumn (Ai*F*Biᴴ) t = Ai*colorColumn F t*(if t = 0 then Ai else Bi)ᴴ := by
  fin_cases t <;> simp [colorColumn,hAi]

private theorem physicalFrame_rephase (Fi Fo P Q V : QMat) (s : ℝ) (hs : s*s = 1/2)
    (di ei do_ eo : Qubit → ℂ)
    (hdi : ∀ i, di i * star (di i) = 1) (hdo : ∀ i, do_ i * star (do_ i) = 1)
    (a r k d t j : Qubit) :
    let Ai := Matrix.diagonal di
    let Bi := Matrix.diagonal ei
    let Ao := Matrix.diagonal do_
    let Bo := Matrix.diagonal eo
    physicalFrame (Ai*Fi*Biᴴ) (Ao*Fo*Boᴴ) (Ao*P*Aiᴴ) (Ao*Q*Aiᴴ) (Ai*V*Aiᴴ)
      s (a,r,k) (d,t,j) =
        (if r = 0 then do_ k else eo k)*physicalFrame Fi Fo P Q V s (a,r,k) (d,t,j)*
          star (if t = 0 then di j else ei j) := by
  let Ai := Matrix.diagonal di
  let Bi := Matrix.diagonal ei
  let Ao := Matrix.diagonal do_
  let Bo := Matrix.diagonal eo
  have hi := unit_diagonal di hdi
  have ho := unit_diagonal do_ hdo
  change Aiᴴ*Ai = 1 ∧ Ai*Aiᴴ = 1 at hi
  change Aoᴴ*Ao = 1 ∧ Ao*Aoᴴ = 1 at ho
  change physicalFrame (Ai*Fi*Biᴴ) (Ao*Fo*Boᴴ) (Ao*P*Aiᴴ) (Ao*Q*Aiᴴ) (Ai*V*Aiᴴ)
    s (a,r,k) (d,t,j) = _
  rw [physicalFrame_entry _ _ _ _ _ s hs,physicalFrame_entry _ _ _ _ _ s hs,
    colorColumn_rephase Fo Ao Bo ho.2,colorColumn_rephase Fi Ai Bi hi.2,
    sectorBlock_rephase P Q V Ai Ao hi.1]
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
    ← Matrix.mul_assoc Aoᴴ Ao,ho.1,← Matrix.mul_assoc Aiᴴ Ai,hi.1,Matrix.one_mul]
  fin_cases r <;> fin_cases t <;>
    simp [Ai,Bi,Ao,Bo,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.diagonal_conjTranspose,
      ← Matrix.mul_assoc] <;> ring

end GaugeNaturality

section PacketContrast

private def frameBlock (A : CMatrix FrameIndex FrameIndex) (a r b t : Qubit) : QMat :=
  fun i j => A (a,r,i) (b,t,j)

private theorem frameBlock_mul (A B : CMatrix FrameIndex FrameIndex) (a r b t : Qubit) :
    frameBlock (A*B) a r b t =
      ∑ u : Qubit, ∑ v : Qubit, frameBlock A a r u v * frameBlock B u v b t := by
  ext i j
  simp only [frameBlock,Matrix.mul_apply,Matrix.sum_apply,Fintype.sum_prod_type]

private theorem frameBlock_adj (A : CMatrix FrameIndex FrameIndex) (a r b t : Qubit) :
    frameBlock Aᴴ a r b t = (frameBlock A b t a r)ᴴ := rfl

private theorem basisBlock (F : QMat) (s : ℝ) (a r b d : Qubit) :
    frameBlock ((1 : QMat) ⊗ₖ phaseBasis F s) a r b d =
      if a=b then ((s : ℂ)*colorSign r d) • (colorColumn F r)ᴴ else 0 := by
  ext i j
  simp only [frameBlock,Matrix.kroneckerMap_apply,phaseBasis_entry,Matrix.one_apply]
  fin_cases r <;> fin_cases d <;> by_cases h : a=b <;>
    simp [colorColumn,colorSign,h,Matrix.one_apply,eq_comm]

private theorem sectorGate_block (P Q V : QMat) (a d b t : Qubit) :
    frameBlock (sectorGate P Q V) a d b t =
      if a=t ∧ d=b then sectorBlock P Q V a d else 0 := by
  by_cases h : a=t ∧ d=b
  · ext i j
    simp [frameBlock,sectorBlock,sectorGate,h]
  · ext i j
    simp [frameBlock,sectorGate,h]

private theorem sectorGate_sandwich_block (P Q V : QMat)
    (A : CMatrix FrameIndex FrameIndex) (a d b e : Qubit) :
    let S := sectorGate P Q V
    frameBlock (S*A*Sᴴ) a d b e =
      sectorBlock P Q V a d * frameBlock A d a e b * (sectorBlock P Q V b e)ᴴ := by
  dsimp only
  simp only [frameBlock_mul,frameBlock_adj,sectorGate_block]
  fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases e <;>
    simp [Fin.sum_univ_two]

private def packetSource (α β : ℂ) (E : QMat) : CMatrix FrameIndex FrameIndex :=
  fun i j => xSource α β (i.1,i.2.1) (j.1,j.2.1) * E i.2.2 j.2.2

private theorem packetSource_herm (α β : ℂ) (E : QMat) (hE : Eᴴ = E) :
    (packetSource α β E)ᴴ = packetSource α β E := by
  ext ⟨a,r,i⟩ ⟨d,t,j⟩
  have he : star (E j i) = E i j := congrFun (congrFun hE i) j
  fin_cases a <;> fin_cases d <;> fin_cases r <;> fin_cases t <;>
    simp [packetSource,xSource,Matrix.conjTranspose_apply,he]

private theorem qubit_cases (i : Qubit) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private theorem phase_packetSource_zero (Fi E : QMat) (s : ℝ) (α β : ℂ) (d t u : Qubit) :
    let S := (1 : QMat) ⊗ₖ phaseBasis Fi s
    frameBlock (Sᴴ * packetSource α β E * S) d t d u = 0 := by
  dsimp only
  simp only [frameBlock_mul,frameBlock_adj,basisBlock]
  have hD (r t : Qubit) : frameBlock (packetSource α β E) d r d t = 0 := by
    ext i j
    fin_cases d <;> fin_cases r <;> fin_cases t <;> simp [frameBlock,packetSource,xSource]
  rcases qubit_cases d with rfl | rfl <;>
    simp [Fin.sum_univ_two,hD,Matrix.conjTranspose_smul,Matrix.conjTranspose_zero]

private theorem phase_packetSource_upper
    (Fi E : QMat) (s : ℝ) (hs : s*s = 1/2) (α β : ℂ) (t u : Qubit) :
    let S := (1 : QMat) ⊗ₖ phaseBasis Fi s
    frameBlock (Sᴴ * packetSource α β E * S) 0 t 1 u =
      (1/2 : ℂ) • ((colorSign 1 u * α) • (E*Fiᴴ) + (colorSign 1 t * β) • (Fi*E)) := by
  have hQ (r q : Qubit) : frameBlock (packetSource α β E) 0 r 1 q =
      if r = q then 0 else (if r=0 then α else β) • E := by
    ext i j
    fin_cases r <;> fin_cases q <;> simp [frameBlock,packetSource,xSource,Matrix.smul_apply]
  have hsC : (s : ℂ) * (s : ℂ) = 1 / 2 := by rw [← Complex.ofReal_mul,hs]; norm_num
  have hS : star (s : ℂ) = (s : ℂ) := by simp
  dsimp only
  simp only [frameBlock_mul,frameBlock_adj,basisBlock,Fin.sum_univ_two]
  rcases qubit_cases t with rfl | rfl <;> rcases qubit_cases u with rfl | rfl <;>
    simp only [hQ,colorColumn,colorSign,zero_ne_one,one_ne_zero,true_and,false_and,
      if_true,if_false,Matrix.conjTranspose_zero,Matrix.conjTranspose_smul,
      Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_one,
      Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,Matrix.one_mul,Matrix.mul_one,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,star_mul,star_one,star_neg,hS,
      mul_comm (s : ℂ),]
  all_goals ext i j
  all_goals simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]; ring_nf
  all_goals simp only [show (s : ℂ)^2 = 1/2 by rw [pow_two,hsC]]; ring

private def packetConjugation (G : CMatrix FrameIndex FrameIndex) (α β : ℂ) (E : QMat) :
    CMatrix FrameIndex FrameIndex :=
  G * packetSource α β E * Gᴴ

private theorem packetConjugation_color_block (A : CMatrix FrameIndex FrameIndex)
    (Fo : QMat) (s : ℝ) (hs : s*s = 1/2) (a b r : Qubit)
    (hZero : ∀ a d b, frameBlock A a d b d = 0) :
    let Do := (1 : QMat) ⊗ₖ phaseBasis Fo s
    frameBlock (Do*A*Doᴴ) a r b r =
      (colorSign r 1 / 2) •
        ((colorColumn Fo r)ᴴ * (frameBlock A a 0 b 1 + frameBlock A a 1 b 0) *
          colorColumn Fo r) := by
  have hsC : (s : ℂ)*(s : ℂ)=1/2 := by rw [← Complex.ofReal_mul,hs]; norm_num
  have hS : star (s : ℂ) = (s : ℂ) := by simp
  dsimp only
  simp only [frameBlock_mul,frameBlock_adj,basisBlock,Fin.sum_univ_two]
  rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;>
    rcases qubit_cases r with rfl | rfl <;>
    simp only [hZero,colorSign,zero_ne_one,one_ne_zero,true_and,false_and,if_false,if_true,
      Matrix.conjTranspose_smul,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_zero,
      Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_add,Matrix.add_mul,smul_smul,
      hS,star_mul,star_one,star_neg,Matrix.mul_assoc]
  all_goals ext i j
  all_goals simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]; ring_nf
  all_goals simp only [show (s : ℂ)^2 = 1/2 by rw [pow_two,hsC]]; ring

end PacketContrast

section ContrastCoordinates

private def frameL (J : QMat) (α β r : ℂ) : QMat :=
  (star r * α) • J + (star r * β) • Jᴴ

private def frameL' (J : QMat) (α β r : ℂ) : QMat :=
  (-(star r * α)) • J + (star r * β) • Jᴴ

private theorem packetConjugation_coordinates
    (Fi Fo P E : QMat) (hE : Eᴴ = E) (r v α β : ℂ)
    (hv : v*star v = 1) (s : ℝ) (hs : s*s = 1/2) (t : Qubit) :
    let Q := r • (pauliY * P)
    let V := v • pauliY
    let J := E*Fiᴴ
    let L := frameL J α β r
    let L' := frameL' J α β r
    let A := packetConjugation (physicalFrame Fi Fo P Q V s) α β E
    let C := colorColumn Fo t
    frameBlock A 0 t 0 t =
      (colorSign t 1 / 4) • (Cᴴ * (P*L*Pᴴ*pauliY + pauliY*P*Lᴴ*Pᴴ) * C) ∧
    frameBlock A 1 t 1 t =
      (colorSign t 1 / 4) •
        (Cᴴ * (P*pauliY*L*pauliY*Pᴴ*pauliY + pauliY*P*pauliY*Lᴴ*pauliY*Pᴴ) * C) ∧
    frameBlock A 0 t 1 t =
      (-(star v) * colorSign t 1 / 4) •
        (Cᴴ * (P*L'*pauliY*Pᴴ*pauliY + pauliY*P*(L')ᴴ*pauliY*Pᴴ) * C) := by
  let Q : QMat := r • (pauliY * P)
  let V : QMat := v • pauliY
  let J := E*Fiᴴ
  let L := frameL J α β r
  let L' := frameL' J α β r
  let Ei : CMatrix FrameIndex FrameIndex := (1 : QMat) ⊗ₖ phaseBasis Fi s
  let Eo : CMatrix FrameIndex FrameIndex := (1 : QMat) ⊗ₖ phaseBasis Fo s
  let S := sectorGate P Q V
  let Z := Eiᴴ * packetSource α β E * Ei
  let D := S*Z*Sᴴ
  have hAway : packetConjugation (physicalFrame Fi Fo P Q V s) α β E = Eo*D*Eoᴴ := by
    simp only [packetConjugation,physicalFrame,Ei,Eo,D,Z,S,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  have hZero (a d b : Qubit) : frameBlock D a d b d = 0 := by
    dsimp only [D,S]
    rw [sectorGate_sandwich_block]
    have hZ : frameBlock Z d a d b = 0 := phase_packetSource_zero Fi E s α β d a b
    rw [hZ,Matrix.mul_zero,Matrix.zero_mul]
  have hz (a b : Qubit) :
      frameBlock Z 0 a 1 b =
        (1/2 : ℂ) • ((colorSign 1 b * α) • J + (colorSign 1 a * β) • Jᴴ) := by
    have hJ : Jᴴ = Fi*E := by simp [J,Matrix.conjTranspose_mul,hE]
    rw [hJ]
    exact phase_packetSource_upper Fi E s hs α β a b
  have hzAdj (a b : Qubit) : frameBlock Z 1 a 0 b = (frameBlock Z 0 b 1 a)ᴴ := by
    have hHerm : Zᴴ = Z := by
      simp only [Z,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
        packetSource_herm α β E hE,Matrix.mul_assoc]
    rw [← frameBlock_adj,hHerm]
  have hB (a b : Qubit) :
      frameBlock (packetConjugation (physicalFrame Fi Fo P Q V s) α β E) a t b t =
        (colorSign t 1 / 2) •
          ((colorColumn Fo t)ᴴ * (frameBlock D a 0 b 1 + frameBlock D a 1 b 0) *
            colorColumn Fo t) := by
    rw [hAway]
    exact packetConjugation_color_block D Fo s hs a b t hZero
  have hD (a d b e : Qubit) : frameBlock D a d b e =
      sectorBlock P Q V a d * frameBlock Z d a e b * (sectorBlock P Q V b e)ᴴ :=
    sectorGate_sandwich_block P Q V Z a d b e
  have hY : pauliYᴴ = pauliY := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliY,Matrix.conjTranspose_apply,Matrix.of_apply]
  have hv' : star v * v = 1 := (mul_comm _ _).trans hv
  have hHalf : star (1/2 : ℂ) = 1/2 := by norm_num
  change _ ∧ _ ∧ _
  refine ⟨?_,?_,?_⟩
  · rw [hB,hD,hD,hzAdj,hz]
    simp only [sectorBlock,if_true,colorSign,zero_ne_one,one_ne_zero,true_and,if_false,one_mul,Q,J,frameL,
      Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_add,star_star,star_mul,hHalf,and_true,hY,Matrix.mul_smul,Matrix.smul_mul,smul_smul,
      Matrix.mul_assoc,Matrix.mul_add,Matrix.add_mul]
    module
  · rw [hB,hD,hD,hzAdj,hz]
    simp only [sectorBlock,one_ne_zero,if_false,if_true,colorSign,and_self,
      Q,V,J,frameL, Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_add,Matrix.conjTranspose_neg,
      Matrix.neg_mul,Matrix.mul_neg,smul_neg,star_neg,star_star,star_one,star_mul,hHalf,and_true,hY,Matrix.mul_smul,
      Matrix.smul_mul,smul_smul,Matrix.mul_assoc,Matrix.mul_add,Matrix.add_mul]
    simp only [mul_assoc, ]
    have cancel (a b c d : ℂ) :
        a*b*star v*c*v*d = a*b*c*d := by
      calc
        _ = (a*b*c*d)*(v*star v) := by ring
        _ = _ := by rw [hv,mul_one]
    have cancel' (a b c d : ℂ) :
        a*star v*b*v*c*d = a*b*c*d := by
      calc
        _ = (a*b*c*d)*(v*star v) := by ring
        _ = _ := by rw [hv,mul_one]
    match_scalars
    all_goals ring_nf
    all_goals first | exact cancel _ _ _ _ | exact cancel' _ _ _ _
  · rw [hB,hD,hD,hzAdj,hz,hz]
    simp only [sectorBlock,zero_ne_one,one_ne_zero,if_false,if_true,colorSign,and_self,true_and,
      Q,V,J,frameL', Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_add,Matrix.conjTranspose_neg,
      Matrix.neg_mul,Matrix.mul_neg,star_neg,star_star,star_one,star_mul,hHalf,and_true,hY,Matrix.mul_smul,
      Matrix.smul_mul,smul_smul,Matrix.mul_assoc,Matrix.mul_add,Matrix.add_mul]
    module

end ContrastCoordinates

section CoordinateObstruction

private theorem pauliY_adjoint : (pauliY : QMat)ᴴ = pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliY,Matrix.conjTranspose_apply,Matrix.of_apply]

private theorem pauliY_unit : (pauliY : QMat)*pauliY = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliY,Matrix.mul_apply,Fin.sum_univ_two,
    Matrix.of_apply,Complex.I_mul_I]

private theorem pauli_real_coordinates (A : QMat) (hA : Aᴴ = A) (hTr : A.trace = 0)
    (hU : Aᴴ*A = 1) :
    ∃ x y z : ℝ, x^2+y^2+z^2=1 ∧ A = pauliCoordinates x y z := by
  let x := (A 0 1).re
  let y := -(A 0 1).im
  let z := (A 0 0).re
  have hh (i j : Qubit) : star (A j i) = A i j := congrFun (congrFun hA i) j
  have hz : (A 0 0).im = 0 := by
    have h := congrArg Complex.im (hh 0 0)
    simp [] at h
    linarith
  have ht : A 1 1 = -(A 0 0) := by
    apply eq_neg_of_add_eq_zero_right
    simpa [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two] using hTr
  have hA10 : A 1 0 = star (A 0 1) := (hh 1 0).symm
  have he : A = pauliCoordinates x y z := by
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [pauliCoordinates,pauliX,pauliY,pauliZ,Matrix.of_apply,
        Matrix.add_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
        x,y,z,hz,ht,hA10]
  refine ⟨x,y,z,?_,he⟩
  have h00 := congrArg Complex.re (congrFun (congrFun hU 0) 0)
  rw [he] at h00
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,pauliCoordinates,
    pauliX,pauliY,pauliZ,Matrix.of_apply,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] at h00
  nlinarith only [h00]

private theorem pauli_traceY (x y z : ℝ) :
    (pauliCoordinates x y z * pauliY).trace = 2 * (y : ℂ) := by
  simp [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two,pauliCoordinates,
    pauliX,pauliY,pauliZ,Matrix.of_apply,]
  ring_nf
  simp [pow_two,Complex.I_mul_I]

private theorem normalized_internal_frame_false
    (Fi P En Ew : QMat) (C S c ss : ℝ)
    (hC : C ≠ 0) (hS : S ≠ 0) (hc : c ≠ 0) (hs : ss ≠ 0) (hcs : c^2+ss^2=1)
    (hP : Pᴴ*P=1 ∧ P*Pᴴ=1) (hEn : Enᴴ=En) (hEw : Ewᴴ=Ew)
    (r v f α β : ℂ) (hr : r*star r=1) (hv : v*star v=1) (hf : f*star f=1)
    (hRank : ‖α‖ ≠ ‖β‖)
    (hN : En*Fiᴴ = star f • pauliCoordinates c 0 ss)
    (hW : Ew*Fiᴴ = star f • ((c : ℂ) • pauliY - (Complex.I*ss) • (1 : QMat)))
    (s : ℝ) (hs' : s*s=1/2)
    (hMatter : ∀ E ∈ ({En,Ew} : Finset QMat), ∀ a b,
      (frameBlock (packetConjugation (physicalFrame Fi (realColorRotation C S) P
        (r • (pauliY*P)) (v • pauliY) s) α β E) a 0 b 0).trace = 0)
    (hPop : ∀ t k : Qubit, ∑ a : Qubit,
      packetConjugation (physicalFrame Fi (realColorRotation C S) P
        (r • (pauliY*P)) (v • pauliY) s) α β Ew (a,t,k) (a,t,k) = 0) : False := by
  let R := Pᴴ*pauliY*P
  let U := P*pauliY*Pᴴ
  have hR : Rᴴ=R ∧ R.trace=0 ∧ Rᴴ*R=1 := by
    constructor
    · simp [R,Matrix.conjTranspose_mul,Matrix.mul_assoc,pauliY_adjoint]
    constructor
    · rw [show R = Pᴴ*pauliY*P from rfl,Matrix.trace_mul_comm,← Matrix.mul_assoc,hP.2,Matrix.one_mul]
      simp [Matrix.trace,Matrix.diag_apply,pauliY,Matrix.of_apply]
    · simp only [R,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,pauliY_adjoint,
        Matrix.mul_assoc,← Matrix.mul_assoc P Pᴴ,hP.2,Matrix.one_mul,
        ← Matrix.mul_assoc pauliY pauliY,pauliY_unit,hP.1]
  have hU : Uᴴ=U ∧ U.trace=0 ∧ Uᴴ*U=1 := by
    constructor
    · simp [U,Matrix.conjTranspose_mul,Matrix.mul_assoc,pauliY_adjoint]
    constructor
    · rw [show U = P*pauliY*Pᴴ from rfl,Matrix.trace_mul_comm,← Matrix.mul_assoc,hP.1,Matrix.one_mul]
      simp [Matrix.trace,Matrix.diag_apply,pauliY,Matrix.of_apply]
    · simp only [U,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,pauliY_adjoint,
        Matrix.mul_assoc,← Matrix.mul_assoc Pᴴ P,hP.1,Matrix.one_mul,
        ← Matrix.mul_assoc pauliY pauliY,pauliY_unit,hP.2]
  obtain ⟨x,y,z,hRnorm,hRshape⟩ := pauli_real_coordinates R hR.1 hR.2.1 hR.2.2
  obtain ⟨u,w,j,hUnorm,hUshape⟩ := pauli_real_coordinates U hU.1 hU.2.1 hU.2.2
  have hyw : y=w := by
    have he : (R*pauliY).trace = (U*pauliY).trace := by
      change ((Pᴴ*pauliY*P)*pauliY).trace = ((P*pauliY*Pᴴ)*pauliY).trace
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Pᴴ pauliY, ← Matrix.mul_assoc P pauliY]
      rw [Matrix.trace_mul_comm (Pᴴ*pauliY)]
    rw [hRshape,hUshape,pauli_traceY,pauli_traceY] at he
    exact Complex.ofReal_injective (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) he)
  let A := α * star r * star f
  let B := β * star r * f
  let p := A+B
  let q := B-A
  have hUnitNorm (a : ℂ) (ha : a*star a=1) : ‖a‖=1 := by
    have h := congrArg norm ha
    simp only [norm_mul,Complex.star_def,Complex.norm_conj,norm_one] at h
    nlinarith [norm_nonneg a]
  have hnA : ‖A‖=‖α‖ := by
    simp [A,hUnitNorm r hr,hUnitNorm f hf]
  have hnB : ‖B‖=‖β‖ := by
    simp [B,hUnitNorm r hr,hUnitNorm f hf]
  have hDot : p.re*q.re+p.im*q.im ≠ 0 := by
    have hpq : p.re*q.re+p.im*q.im = ‖B‖^2-‖A‖^2 := by
      rw [Complex.sq_norm,Complex.sq_norm]
      simp [p,q,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
      ring
    rw [hpq,hnA,hnB,sub_ne_zero]
    intro hh
    exact hRank (by nlinarith [norm_nonneg α,norm_nonneg β])
  have hJherm : (pauliCoordinates c 0 ss)ᴴ = pauliCoordinates c 0 ss := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliCoordinates,pauliX,pauliY,pauliZ,Matrix.of_apply,Matrix.add_apply]
  have hL₁ : frameL (En*Fiᴴ) α β r = p • pauliCoordinates c 0 ss := by
    rw [frameL,hN,Matrix.conjTranspose_smul,hJherm,smul_smul,smul_smul,star_star]
    dsimp only [p,A,B]
    module
  have hL₂ : frameL' (En*Fiᴴ) α β r = q • pauliCoordinates c 0 ss := by
    rw [frameL',hN,Matrix.conjTranspose_smul,hJherm,smul_smul,smul_smul,star_star]
    dsimp only [q,A,B]
    module
  let Lw := (c*p) • pauliY + (Complex.I*ss*q) • (1 : QMat)
  let Lw' := (c*q) • pauliY + (Complex.I*ss*p) • (1 : QMat)
  have hL₃ : frameL (Ew*Fiᴴ) α β r = Lw := by
    rw [frameL,hW]
    simp only [Lw,Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,pauliY_adjoint,
      Matrix.conjTranspose_one,star_star,star_mul,show star Complex.I = -Complex.I by simp,
      show star (ss : ℂ) = (ss : ℂ) by simp, show star (c : ℂ) = (c : ℂ) by simp]
    dsimp only [p,q,A,B]
    module
  have hL₄ : frameL' (Ew*Fiᴴ) α β r = Lw' := by
    rw [frameL',hW]
    simp only [Lw',Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,pauliY_adjoint,
      Matrix.conjTranspose_one,star_star,star_mul,show star Complex.I = -Complex.I by simp,
      show star (ss : ℂ) = (ss : ℂ) by simp, show star (c : ℂ) = (c : ℂ) by simp]
    dsimp only [p,q,A,B]
    module
  have hMatterEq (E : QMat) (hE : Eᴴ=E) (hMem : E ∈ ({En,Ew} : Finset QMat)) :
      let L := frameL (E*Fiᴴ) α β r
      let L' := frameL' (E*Fiᴴ) α β r
      (R*(L+Lᴴ)).trace=0 ∧ (R*(L'+(L')ᴴ)*pauliY).trace=0 := by
    let L := frameL (E*Fiᴴ) α β r
    let L' := frameL' (E*Fiᴴ) α β r
    obtain ⟨ha,_,hb⟩ := packetConjugation_coordinates Fi (realColorRotation C S) P E hE r v α β hv s hs' 0
    have h₀ := hMatter E hMem 0 0
    have h₁ := hMatter E hMem 0 1
    rw [ha] at h₀
    rw [hb] at h₁
    simp only [colorColumn,colorSign,zero_ne_one,false_and,if_false,if_true,
      Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one,Matrix.trace_smul] at h₀ h₁
    have hTrace (L : QMat) : (P*L*Pᴴ*pauliY).trace = (R*L).trace := by
      have hh : (P*L*Pᴴ*pauliY).trace = (L*R).trace := by
        rw [Matrix.mul_assoc (P*L),Matrix.mul_assoc P,Matrix.trace_mul_comm P]
        simp only [R,Matrix.mul_assoc]
      rw [hh,Matrix.trace_mul_comm]
    have hTrace' (L : QMat) : (pauliY*P*L*Pᴴ).trace = (R*L).trace := by
      rw [Matrix.trace_mul_comm (pauliY*P*L) Pᴴ]
      simp only [R,Matrix.mul_assoc]
    simp only [Matrix.trace_add,hTrace,hTrace'] at h₀ h₁
    have hvz : star v ≠ 0 := by intro hz; simp [hz] at hv
    have h₀' := (mul_eq_zero.mp h₀).resolve_left (by norm_num)
    have h₁' := (mul_eq_zero.mp h₁).resolve_left (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hvz) one_ne_zero) (by norm_num))
    constructor
    · simpa only [Matrix.mul_add,Matrix.trace_add] using h₀'
    · have hT1 : (P*L'*pauliY*Pᴴ*pauliY).trace = (R*L'*pauliY).trace := by
        simpa only [Matrix.mul_assoc] using hTrace (L'*pauliY)
      have hT2 : (pauliY*P*(L')ᴴ*pauliY*Pᴴ).trace = (R*(L')ᴴ*pauliY).trace := by
        simpa only [Matrix.mul_assoc] using hTrace' ((L')ᴴ*pauliY)
      have h₁'' : (P*L'*pauliY*Pᴴ*pauliY).trace + (pauliY*P*(L')ᴴ*pauliY*Pᴴ).trace = 0 := h₁'
      rw [hT1,hT2] at h₁''
      simpa only [Matrix.mul_add,Matrix.add_mul,Matrix.trace_add] using h₁''

  obtain ⟨hmn,hmn'⟩ := hMatterEq En hEn (by simp)
  obtain ⟨hmw,hmw'⟩ := hMatterEq Ew hEw (by simp)
  change (R*(frameL (En*Fiᴴ) α β r+(frameL (En*Fiᴴ) α β r)ᴴ)).trace=0 at hmn
  change (R*(frameL' (En*Fiᴴ) α β r+(frameL' (En*Fiᴴ) α β r)ᴴ)*pauliY).trace=0 at hmn'
  change (R*(frameL (Ew*Fiᴴ) α β r+(frameL (Ew*Fiᴴ) α β r)ᴴ)).trace=0 at hmw
  change (R*(frameL' (Ew*Fiᴴ) α β r+(frameL' (Ew*Fiᴴ) α β r)ᴴ)*pauliY).trace=0 at hmw'
  rw [hL₁,hRshape] at hmn
  rw [hL₂,hRshape] at hmn'
  rw [hL₃,hRshape] at hmw
  rw [hL₄,hRshape] at hmw'
  obtain ⟨hdw,how,hdn,hon⟩ :=
    r3_g16_internal_odd_matter_coordinates c ss x y z p q hmw hmw' hmn hmn'
  have hy : y=0 := by
    by_contra hn
    have hpr : p.re=0 := (mul_eq_zero.mp ((mul_eq_zero.mp hdw).resolve_right hn)).resolve_left hc
    have hpi : p.im=0 := (mul_eq_zero.mp ((mul_eq_zero.mp how).resolve_right hn)).resolve_left hs
    exact hDot (by simp [hpr,hpi])
  have hUshape' : U = pauliCoordinates u 0 j := by rw [hUshape,← hyw,hy]
  have hUnorm' : u^2+j^2=1 := by simpa [← hyw,hy] using hUnorm
  let N := ((c*p) • pauliCoordinates u 0 j + (Complex.I*ss*q) • (1 : QMat))*pauliY
  have hPopEq (t k : Qubit) :
      ((colorColumn (realColorRotation C S) t)ᴴ * (N+Nᴴ) *
        colorColumn (realColorRotation C S) t) k k = 0 := by
    obtain ⟨h0,h1,_⟩ :=
      packetConjugation_coordinates Fi (realColorRotation C S) P Ew hEw r v α β hv s hs' t
    have hYcomm : pauliY*Lw*pauliY = Lw := by
      simp [Lw, Matrix.mul_add,Matrix.add_mul,pauliY_unit]
    have hYcomm' : pauliY*Lwᴴ*pauliY = Lwᴴ := by
      simpa only [Matrix.conjTranspose_mul,pauliY_adjoint,Matrix.mul_assoc] using
        congrArg Matrix.conjTranspose hYcomm
    have hN' : P*Lw*Pᴴ*pauliY = N := by
      have hpl : P*Lw*Pᴴ = (c*p) • U + (Complex.I*ss*q) • (1 : QMat) := by
        simp only [Lw,U,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
          Matrix.mul_one,hP.2]
      rw [hpl,hUshape']
    have hN'' : pauliY*P*Lwᴴ*Pᴴ = Nᴴ := by
      simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,pauliY_adjoint,
        Matrix.mul_assoc] using congrArg Matrix.conjTranspose hN'
    let A := packetConjugation (physicalFrame Fi (realColorRotation C S) P
      (r • (pauliY*P)) (v • pauliY) s) α β Ew
    have h : frameBlock A 0 t 0 t k k + frameBlock A 1 t 1 t k k = 0 := by
      simpa only [A,frameBlock,Fin.sum_univ_two] using hPop t k
    rw [h0,h1,hL₃] at h
    have hc₁ : P*pauliY*Lw*pauliY = P*Lw := by
      simpa only [Matrix.mul_assoc] using congrArg (P * ·) hYcomm
    have hc₂ : pauliY*P*pauliY*Lwᴴ*pauliY = pauliY*P*Lwᴴ := by
      simpa only [Matrix.mul_assoc] using congrArg ((pauliY*P) * ·) hYcomm'
    rw [hc₁,hc₂,hN',hN''] at h
    simp only [Matrix.smul_apply,smul_eq_mul] at h
    rcases qubit_cases t with rfl | rfl
    · simpa [colorSign] using h
    · simpa [colorSign] using h

  have hh₀ : (N+Nᴴ) 0 0=0 := by simpa [colorColumn] using hPopEq 0 0
  have hh₁ : ((realColorRotation C S)ᴴ*(N+Nᴴ)*realColorRotation C S) 0 0=0 := by
    simpa [colorColumn] using hPopEq 1 0
  obtain ⟨hp0,hp1⟩ := r3_g16_internal_odd_population_coordinates c ss C S u j p q hh₀ hh₁
  exact r3_g16_internal_odd_shadow_scalar_inconsistent c ss C S x y z u j p.re p.im q.re q.im
    hc hs hC hS hcs hRnorm hUnorm' hDot hdw how hdn hon hp0 hp1

end CoordinateObstruction

section ContainedReadout

private def orderedContrast (G : CMatrix FrameIndex FrameIndex) (α β : ℂ)
    (i j : Qubit) (x y : FrameIndex) : ℂ :=
  ∑ v : Path, ∑ u : Path,
    G x (u.1,u.2,i) * xSource α β u v * star (G y (v.1,v.2,j))

private theorem packetConjugation_ordered (G : CMatrix FrameIndex FrameIndex) (α β : ℂ)
    (E : QMat) (x y : FrameIndex) :
    packetConjugation G α β E x y =
      ∑ i : Qubit, ∑ j : Qubit, E i j * orderedContrast G α β i j x y := by
  simp only [packetConjugation,packetSource,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fintype.sum_prod_type,Fin.sum_univ_two,orderedContrast]
  ring

private theorem packetConjugation_rephase
    (G G' : CMatrix FrameIndex FrameIndex) (α β : ℂ)
    (d : Qubit → ℂ) (o : Qubit → Qubit → ℂ)
    (ho : ∀ r k, o r k * star (o r k) = 1)
    (hG' : ∀ (x y : FrameIndex), G' x y = o x.2.1 x.2.2 * G x y * star (d y.2.2))
    (E : QMat) (a b r k : Qubit) :
    packetConjugation G' α β E (a,r,k) (b,r,k) =
      packetConjugation G α β ((Matrix.diagonal d)ᴴ * E * Matrix.diagonal d)
        (a,r,k) (b,r,k) := by
  have hh (i j : Qubit) :
      orderedContrast G' α β i j (a,r,k) (b,r,k) =
        star (d i)*d j*orderedContrast G α β i j (a,r,k) (b,r,k) := by
    unfold orderedContrast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [hG',hG']
    simp only [star_mul,star_star]
    calc
      _ = (o r k * star (o r k)) *
          (star (d i)*d j*(G (a,r,k) (u.1,u.2,i) * xSource α β u v *
            star (G (b,r,k) (v.1,v.2,j)))) := by ring
      _ = _ := by rw [ho,one_mul]
  simp only [packetConjugation_ordered,hh,Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul,Matrix.mul_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change E i j * (star (d i)*d j*_) = (star (d i)*E i j*d j)*_
  ring

private theorem offdiag_weighted_contrast
    (G : CMatrix FrameIndex FrameIndex) (α β : ℂ)
    (hM : ∀ i j, i ≠ j → ∀ a b, ∑ k : Qubit, orderedContrast G α β i j (a,0,k) (b,0,k) = 0)
    (hP : ∀ i j, i ≠ j → ∀ r k, ∑ a : Qubit, orderedContrast G α β i j (a,r,k) (a,r,k) = 0)
    (E : QMat) (hE : ∀ i, E i i = 0) :
    (∀ a b, (frameBlock (packetConjugation G α β E) a 0 b 0).trace = 0) ∧
      ∀ r k : Qubit, ∑ a : Qubit, packetConjugation G α β E (a,r,k) (a,r,k) = 0 := by
  have combine (h : Qubit → FrameIndex) (l : Qubit → FrameIndex)
      (hz : ∀ i j, i ≠ j → ∑ k : Qubit, orderedContrast G α β i j (h k) (l k) = 0) :
      ∑ k : Qubit, packetConjugation G α β E (h k) (l k) = 0 := by
    simp only [packetConjugation_ordered]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [← Finset.mul_sum]
    by_cases hij : i = j
    · simp [hij,hE]
    · simp [hz i j hij]
  exact ⟨fun a b => combine (fun k => (a,0,k)) (fun k => (b,0,k)) (fun i j h => hM i j h a b),
    fun r k => combine (fun a => (a,r,k)) (fun a => (a,r,k)) (fun i j h => hP i j h r k)⟩

variable {B : Type} [Fintype B] [DecidableEq B]
local notation "M" => Qubit × B
local notation "Gate" => CMatrix (Qubit × M) (Qubit × M)

private theorem ordered_contained_readouts
    (b a : Gate) {Packet : Type} [Fintype Packet] (chart : SplitPacketChart b Packet)
    {S T : Finset M} (e : Qubit × Qubit ≃ ↥S) (f : Qubit × Qubit ≃ ↥T)
    (packet : Qubit ↪ Packet)
    (he : ∀ r i, colorEmbedding e (r,i) = chart.output (packet i,r))
    (hf : ∀ r k, (chart.output.symm (colorEmbedding f (r,k))).2 = r)
    (hCol : ∀ i j, i ∉ Set.range (gateEmbedding f) → a i (gateEmbedding e j) = 0)
    (hW : ∀ p r, chart.weight p 0 r * star (chart.weight p 0 r) = 1)
    (α β : ℂ)
    (hMatter : ∀ p q, p ≠ q →
      let W := (localLiftB b)ᴴ * localLiftA a * localLiftB b
      partialTraceRight
        (W * (xSource α β ⊗ₖ Matrix.single (chart.input (p,0)) (chart.input (q,0)) 1) * Wᴴ) = 0)
    (hPop : ∀ p q, p ≠ q → ∀ k,
      (compressedEffect (xSource α β) (localLiftA a * localLiftB b) k *
        Matrix.single (chart.input (p,0)) (chart.input (q,0)) 1).trace = 0)
    (G : CMatrix FrameIndex FrameIndex)
    (hG : ∀ x y, G x y = a (gateEmbedding f x) (gateEmbedding e y) * chart.weight (packet y.2.2) 0 y.2.1) :
    (∀ i j, i ≠ j → ∀ a b, ∑ k : Qubit, orderedContrast G α β i j (a,0,k) (b,0,k) = 0) ∧
    ∀ i j, i ≠ j → ∀ r k, ∑ a : Qubit, orderedContrast G α β i j (a,r,k) (a,r,k) = 0 := by
  have hEntry (x : FrameIndex) (u : Path) (i : Qubit) :
      G x (u.1,u.2,i) =
        a (gateEmbedding f x) (u.1,chart.output (packet i,u.2)) * chart.weight (packet i) 0 u.2 := by
    rw [hG x (u.1,u.2,i)]
    have hh : gateEmbedding e (u.1,u.2,i) = (u.1,chart.output (packet i,u.2)) :=
      Prod.ext rfl (he u.2 i)
    rw [hh]
  constructor
  · intro i j hij x y
    let out (k : Qubit) := (chart.output.symm (colorEmbedding f (0,k))).1
    have hout (k : Qubit) : chart.output (out k,0) = colorEmbedding f (0,k) := by
      conv_rhs => rw [← chart.output.apply_symm_apply (colorEmbedding f (0,k))]
      congr 1
      exact Prod.ext rfl (hf 0 k).symm
    have hinj : Function.Injective out := by
      intro k l h
      have hh := (colorEmbedding f).injective ((hout k).symm.trans
        ((congrArg (fun p => chart.output (p,0)) h).trans (hout l)))
      exact congrArg Prod.snd hh
    let em : Qubit ↪ Packet := ⟨out,hinj⟩
    let leg (t : Packet) (u : Path) (p x : Qubit) :=
      a (x,chart.output (t,0)) (u.1,chart.output (packet p,u.2)) * chart.weight (packet p) 0 u.2
    let F (t : Packet) := ∑ v : Path, ∑ u : Path,
      leg t u i x * xSource α β u v * star (leg t v j y)
    have hSupp (t : Packet) (hn : t ∉ Set.range em) : F t = 0 := by
      have hat : chart.output (t,0) ∉ T := by
        intro ht
        obtain ⟨⟨r,k⟩,hh⟩ := f.surjective ⟨chart.output (t,0),ht⟩
        have hval : colorEmbedding f (r,k) = chart.output (t,0) := congrArg Subtype.val hh
        have hzero : r=0 := by
          calc
            r = (chart.output.symm (colorEmbedding f (r,k))).2 := (hf r k).symm
            _ = 0 := by rw [hval,chart.output.symm_apply_apply]
        subst r
        exact hn ⟨k,congrArg Prod.fst (chart.output.injective ((hout k).trans hval))⟩
      have hz (u : Path) : leg t u i x = 0 := by
        unfold leg
        rw [← he,show (u.1,colorEmbedding e (u.2,i)) = gateEmbedding e (u.1,u.2,i) from rfl,
          hCol _ _ (fun h => hat ((mem_gateEmbedding f _).mp h)),zero_mul]
      simp [F,hz]
    have hEq (k : Qubit) : orderedContrast G α β i j (x,0,k) (y,0,k) = F (em k) := by
      simp only [orderedContrast,hEntry,F,leg]
      have hEm (u : Path) (i x : Qubit) :
          a (gateEmbedding f (x,0,k)) (u.1,chart.output (packet i,u.2)) =
            a (x,chart.output (em k,0)) (u.1,chart.output (packet i,u.2)) := by
        congr 1
        exact Prod.ext rfl (hout k).symm
      simp only [hEm]
    simp only [hEq,sum_embedding em F hSupp]
    have hm := congrFun (congrFun (hMatter (packet i) (packet j) (fun h => hij (packet.injective h))) (x,0)) (y,0)
    rw [raw_sandwich_matter] at hm
    simp only [Matrix.zero_apply] at hm
    have hEq' (t : Packet) (v u : Path) :
      (star (chart.weight t 0 0) * a (x,chart.output (t,0))
        (u.1,chart.output (packet i,u.2)) * chart.weight (packet i) 0 u.2) *
        xSource α β u v *
        star (star (chart.weight t 0 0) * a (y,chart.output (t,0))
          (v.1,chart.output (packet j,v.2)) * chart.weight (packet j) 0 v.2) =
          leg t u i x * xSource α β u v * star (leg t v j y) := by
        simp only [leg,star_mul,star_star]
        calc
          _ = (chart.weight t 0 0 * star (chart.weight t 0 0)) *
            ((a (x,chart.output (t,0)) (u.1,chart.output (packet i,u.2)) * chart.weight (packet i) 0 u.2) *
              xSource α β u v *
                (star (chart.weight (packet j) 0 v.2) * star
                  (a (y,chart.output (t,0)) (v.1,chart.output (packet j,v.2))))) := by ring
          _ = _ := by rw [hW,one_mul]
    exact by simpa only [F,Prod.fst,Prod.snd,hEq'] using hm
  · intro i j hij r k
    have hp := hPop (packet i) (packet j) (fun h => hij (packet.injective h))
      (colorEmbedding f (r,k))
    rw [raw_postB_population] at hp
    simpa only [orderedContrast,hEntry] using hp

end ContainedReadout

section MatchedFrame

private theorem packet_contrasts (c s : ℝ) (z : Qubit → ℂ)
    (hz : ∀ i, z i * star (z i) = 1) :
    let F := realColorRotation c s * Matrix.diagonal z
    ∃ (f : ℂ) (En Ew : QMat), f*star f=1 ∧ Enᴴ=En ∧ Ewᴴ=Ew ∧
      (∀ i, En i i=0) ∧ (∀ i, Ew i i=0) ∧
      En*Fᴴ = star f • pauliCoordinates c 0 s ∧
      Ew*Fᴴ = star f • ((c : ℂ) • pauliY - (Complex.I*s) • (1 : QMat)) := by
  obtain ⟨f,hf⟩ := IsAlgClosed.exists_pow_nat_eq (z 0 * z 1) (by decide : 0 < 2)
  have hnorm (x : ℂ) (hx : x*star x=1) : ‖x‖=1 := by
    have h := congrArg norm hx
    simp only [norm_mul,Complex.star_def,Complex.norm_conj,norm_one] at h
    nlinarith [norm_nonneg x]
  have hfnorm : ‖f‖=1 := by
    have h := congrArg norm hf
    simp only [norm_pow,norm_mul,hnorm _ (hz 0),hnorm _ (hz 1),mul_one] at h
    nlinarith [norm_nonneg f]
  have hfU : f*star f=1 := by rw [norm_mul_star,hfnorm]; norm_num
  have hfNe : f ≠ 0 := by intro hf0; simp [hf0] at hfU
  let u := z 0 / f
  have hu : u*star u=1 := by
    rw [show u = z 0 / f from rfl,star_div₀,div_mul_div_comm,hz,hfU,div_one]
  let d : Qubit → ℂ := fun i => if i=0 then u else star u
  have hd (i : Qubit) : d i * star (d i)=1 := by
    rcases qubit_cases i with rfl | rfl
    · exact hu
    · change star u * star (star u)=1
      rw [star_star,mul_comm,hu]
  have hZ : Matrix.diagonal z = f • Matrix.diagonal d := by
    have h0 : z 0 = f*u := by
      exact (mul_div_cancel₀ _ hfNe).symm
    have h1 : z 1 = f*star u := by
      dsimp only [u]
      rw [star_div₀,← mul_div_assoc]
      apply (eq_div_iff (star_ne_zero.mpr hfNe)).mpr
      calc
        _ = z 1 * star f * (z 0 * star (z 0)) := by rw [hz,mul_one]
        _ = (z 0*z 1)*star f*star (z 0) := by ring
        _ = _ := by rw [← hf,pow_two,mul_assoc f f,hfU,mul_one]
    ext i j
    by_cases h : i=j
    · subst j
      fin_cases i <;> simp [d,Matrix.smul_apply,h0,h1]
    · simp [Matrix.diagonal_apply_ne _ h,Matrix.smul_apply]
  let D := Matrix.diagonal d
  let En := pauliX*D
  let Ew := pauliY*D
  have hHerm : Enᴴ=En ∧ Ewᴴ=Ew := by
    constructor <;> ext i j <;> dsimp only [En,Ew]
    all_goals rw [Matrix.conjTranspose_apply,Matrix.mul_diagonal,Matrix.mul_diagonal]
    all_goals rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;>
      simp [d,pauliX,pauliY,Matrix.of_apply]
  have hN : pauliX * (realColorRotation c s)ᴴ = pauliCoordinates c 0 s := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [realColorRotation,pauliCoordinates,pauliX,pauliY,pauliZ,Matrix.mul_apply,
        Matrix.conjTranspose_apply,Fin.sum_univ_two,Matrix.of_apply,Matrix.smul_apply,Matrix.add_apply] <;>
      ring_nf <;> simp [pow_two,Complex.I_mul_I]
  have hW : pauliY * (realColorRotation c s)ᴴ =
      (c : ℂ) • pauliY - (Complex.I*s)•(1 : QMat) := by
    simp [realColorRotation,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,pauliY_adjoint,
      Matrix.mul_add,pauliY_unit,Matrix.conjTranspose_one]
    module
  refine ⟨f,En,Ew,hfU,hHerm.1,hHerm.2,?_,?_,?_,?_⟩
  · intro i
    change (pauliX * D) i i=0
    rw [Matrix.mul_diagonal]
    fin_cases i <;> simp [pauliX,Matrix.of_apply]
  · intro i
    change (pauliY * D) i i=0
    rw [Matrix.mul_diagonal]
    fin_cases i <;> simp [pauliY,Matrix.of_apply]
  · dsimp only
    rw [hZ]
    change (pauliX*D)*((realColorRotation c s)*(f • D))ᴴ = _
    have hDu : D*Dᴴ=1 := (unit_diagonal d hd).2
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,Matrix.mul_smul,
      Matrix.mul_assoc,← Matrix.mul_assoc D Dᴴ,hDu,Matrix.one_mul,hN]
  · dsimp only
    rw [hZ]
    change (pauliY*D)*((realColorRotation c s)*(f • D))ᴴ = _
    have hDu : D*Dᴴ=1 := (unit_diagonal d hd).2
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,Matrix.mul_smul,
      Matrix.mul_assoc,← Matrix.mul_assoc D Dᴴ,hDu,Matrix.one_mul,hW]

private theorem weighted_contained_frame_false
    (Fi Fo P Q V : QMat) (s : ℝ) (hs : s*s = 1/2)
    (hFi : Fiᴴ*Fi=1 ∧ Fi*Fiᴴ=1) (hFo : Foᴴ*Fo=1 ∧ Fo*Foᴴ=1)
    (hFiNe : ∀ i j, Fi i j≠0) (hFoNe : ∀ i j, Fo i j≠0)
    (hP : Pᴴ*P=1 ∧ P*Pᴴ=1) (hQ : Qᴴ*Q=1 ∧ Q*Qᴴ=1) (hV : Vᴴ*V=1 ∧ V*Vᴴ=1)
    (hDV : (∀ i, V i i=0) ∧ (∀ i, (Fiᴴ*V*Fi) i i=0))
    (hR : (∀ i, (Q*Pᴴ) i i=0) ∧ (∀ i, (Foᴴ*(Q*Pᴴ)*Fo) i i=0))
    (w : Qubit → Qubit → ℂ) (hw : ∀ t i, w t i * star (w t i)=1)
    (α β : ℂ) (hRank : ‖α‖≠‖β‖)
    (G : CMatrix FrameIndex FrameIndex)
    (hG : ∀ x y, G x y = physicalFrame Fi Fo P Q V s x y * w y.2.1 y.2.2)
    (hM : ∀ i j, i ≠ j → ∀ a b, ∑ k : Qubit, orderedContrast G α β i j (a,0,k) (b,0,k) = 0)
    (hPop : ∀ i j, i ≠ j → ∀ r k, ∑ a : Qubit, orderedContrast G α β i j (a,r,k) (a,r,k) = 0) :
    False := by
  let wi (t i : Qubit) := star (w t i)
  have hwi (t i : Qubit) : wi t i * star (wi t i)=1 := by
    dsimp only [wi]
    rw [star_star,mul_comm,hw]
  let D := Matrix.diagonal (wi 0)
  let E := Matrix.diagonal (wi 1)
  let Fi₁ := D*Fi*Eᴴ
  let P₁ := P*Dᴴ
  let Q₁ := Q*Dᴴ
  let V₁ := D*V*Dᴴ
  have hD := unit_diagonal (wi 0) (hwi 0)
  have hE := unit_diagonal (wi 1) (hwi 1)
  have hD' : Dᴴ*D=1 ∧ D*Dᴴ=1 := hD
  have hE' : Eᴴ*E=1 ∧ E*Eᴴ=1 := hE
  have hDadj : (Dᴴ)ᴴ*Dᴴ=1 ∧ Dᴴ*(Dᴴ)ᴴ=1 := by simpa using And.intro hD'.2 hD'.1
  have hEadj : (Eᴴ)ᴴ*Eᴴ=1 ∧ Eᴴ*(Eᴴ)ᴴ=1 := by simpa using And.intro hE'.2 hE'.1
  have hFi₁ := multiplied_frame_unit (D*Fi) Eᴴ (multiplied_frame_unit D Fi hD' hFi) hEadj
  have hV₁ := multiplied_frame_unit (D*V) Dᴴ (multiplied_frame_unit D V hD' hV) hDadj
  have hP₁ := multiplied_frame_unit P Dᴴ hP hDadj
  have hQ₁ := multiplied_frame_unit Q Dᴴ hQ hDadj
  have hFNe (i j : Qubit) : Fi₁ i j≠0 := by
    simp only [Fi₁,D,E,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul,Matrix.mul_diagonal]
    exact mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul_eq_one (hwi 0 i)) (hFiNe _ _))
      (star_ne_zero.mpr (left_ne_zero_of_mul_eq_one (hwi 1 j)))
  have hVG : Fi₁ᴴ*V₁*Fi₁ = E*(Fiᴴ*V*Fi)*Eᴴ := by
    simp only [Fi₁,V₁,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc,← Matrix.mul_assoc Dᴴ D,hD'.1,Matrix.one_mul]
  have hV₁d := diag_conjugate_diag_zero V (wi 0) hDV.1
  have hV₁df (i : Qubit) : (Fi₁ᴴ*V₁*Fi₁) i i=0 := by
    rw [hVG]
    exact diag_conjugate_diag_zero _ (wi 1) hDV.2 i
  have hRunit := multiplied_frame_unit Q Pᴴ hQ
    (by simpa only [Matrix.conjTranspose_conjTranspose] using And.intro hP.2 hP.1)
  obtain ⟨di,vi,c,ss,v,hdi,hvi,hc,hss,hcs,hv,hFiForm,hVForm⟩ :=
    two_color_gauge Fi₁ V₁ hFi₁ hFNe hV₁ hV₁d hV₁df
  obtain ⟨do_,vo,C,S,r,hdo,hvo,hC,hS,_,hr,hFoForm,hRForm⟩ :=
    two_color_gauge Fo (Q*Pᴴ) hFo hFoNe hRunit hR.1 hR.2
  let Ai := Matrix.diagonal di
  let Ao := Matrix.diagonal do_
  let Bo := Matrix.diagonal vo
  let P' := Ao*P₁*Aiᴴ
  let z := fun i => vi i * star (di i)
  let Fi' := realColorRotation c ss * Matrix.diagonal z
  let Fo' := realColorRotation C S
  have hAi : Aiᴴ*Ai=1 ∧ Ai*Aiᴴ=1 := unit_diagonal di hdi
  have hAo : Aoᴴ*Ao=1 ∧ Ao*Aoᴴ=1 := unit_diagonal do_ hdo
  have hBo : Boᴴ*Bo=1 ∧ Bo*Boᴴ=1 := unit_diagonal vo hvo
  have hp' : P'ᴴ*P'=1 ∧ P'*P'ᴴ=1 :=
    multiplied_frame_unit (Ao*P₁) Aiᴴ (multiplied_frame_unit Ao P₁ hAo hP₁)
      (by simpa only [Matrix.conjTranspose_conjTranspose] using And.intro hAi.2 hAi.1)
  have hz (i : Qubit) : z i * star (z i)=1 := by
    simp only [z,star_mul,star_star]
    calc
      _ = (vi i*star (vi i))*(di i*star (di i)) := by ring
      _ = _ := by rw [hvi,hdi,one_mul]
  obtain ⟨f,En,Ew,hf,hEn,hEw,hEnD,hEwD,hN,hW⟩ := packet_contrasts c ss z hz
  have hFiNew : Ai*Fi₁*Aiᴴ = Fi' := by
    rw [show Ai*Fi₁ = realColorRotation c ss*Matrix.diagonal vi from hFiForm]
    change (realColorRotation c ss * Matrix.diagonal vi) * (Matrix.diagonal di)ᴴ =
      realColorRotation c ss * Matrix.diagonal z
    rw [Matrix.mul_assoc,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
    rfl
  have hFoNew : Ao*Fo*Boᴴ = Fo' := by
    rw [show Ao*Fo = Fo'*Bo from hFoForm,Matrix.mul_assoc,hBo.2,Matrix.mul_one]
  have hQNew : Ao*Q₁*Aiᴴ = r • (pauliY*P') := by
    have hh : Ao*(Q*Pᴴ)*Aoᴴ = r • pauliY := hRForm
    rw [← Matrix.smul_mul,← hh]
    simp only [P',P₁,Q₁,Matrix.mul_assoc,← Matrix.mul_assoc Aoᴴ Ao,hAo.1,Matrix.one_mul,
      ← Matrix.mul_assoc Pᴴ P,hP.1,Matrix.one_mul]
  have hG₁ (x y : FrameIndex) : G x y = physicalFrame Fi₁ Fo P₁ Q₁ V₁ s x y := by
    obtain ⟨a,r,k⟩ := x
    obtain ⟨d,t,j⟩ := y
    have h := physicalFrame_rephase Fi Fo P Q V s hs (wi 0) (wi 1) (fun _=>1)
      (fun _=>1) (hwi 0) (fun _=>by simp) a r k d t j
    fin_cases t <;> simpa [Fi₁,P₁,Q₁,V₁,wi,D,E,hG] using h.symm
  let G' := physicalFrame Fi' Fo' P' (r • (pauliY*P')) (v • pauliY) s
  have hG' (x y : FrameIndex) :
      G' x y = (if x.2.1 = 0 then do_ x.2.2 else vo x.2.2)*G x y*star (di y.2.2) := by
    obtain ⟨a,t,k⟩ := x
    obtain ⟨d,u,j⟩ := y
    have h := physicalFrame_rephase Fi₁ Fo P₁ Q₁ V₁ s hs di di do_ vo hdi hdo a t k d u j
    simp only [← show Ai = Matrix.diagonal di from rfl,← show Ao = Matrix.diagonal do_ from rfl,
      ← show Bo = Matrix.diagonal vo from rfl,hFiNew,hFoNew,hQNew,
      show Ai*V₁*Aiᴴ = v • pauliY from hVForm,← hG₁,ite_self] at h
    exact h
  have ho (t k : Qubit) : (if t=0 then do_ k else vo k)*
      star (if t=0 then do_ k else vo k)=1 := by
    by_cases h : t=0
    · rw [if_pos h,hdo]
    · rw [if_neg h,hvo]
  let pull (F : QMat) := Aiᴴ * F * Ai
  have hPullD (F : QMat) (hF : ∀ i, F i i=0) (i : Qubit) : pull F i i=0 := by
    simp [pull,Ai,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul,Matrix.mul_diagonal,hF]
  have hRead (F : QMat) (hF : ∀ i, F i i=0) :
      (∀ a b, (frameBlock (packetConjugation G' α β F) a 0 b 0).trace=0) ∧
      ∀ t k : Qubit, ∑ a : Qubit, packetConjugation G' α β F (a,t,k) (a,t,k)=0 := by
    have hh := offdiag_weighted_contrast G α β hM hPop (pull F) (hPullD F hF)
    have hEq := packetConjugation_rephase G G' α β di (fun t k => if t=0 then do_ k else vo k) ho hG' F
    constructor
    · intro a b
      simpa only [Matrix.trace,Matrix.diag_apply,frameBlock,hEq,pull] using hh.1 a b
    · intro t k
      simpa only [hEq,pull] using hh.2 t k
  apply normalized_internal_frame_false Fi' P' En Ew C S c ss hC hS hc hss hcs hp'
    hEn hEw r v f α β hr hv hf hRank hN hW s hs
  · intro F hF a b
    have hm : F=En ∨ F=Ew := by simpa using hF
    rcases hm with he | he
    · subst F
      exact (hRead En hEnD).1 a b
    · subst F
      exact (hRead Ew hEwD).1 a b
  · exact (hRead Ew hEwD).2

end MatchedFrame

section Terminal

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
variable (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
variable (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
  (∀ i, X i i = 0) ∧ (H * X).trace = 0)
variable (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
variable (hLarge : ∀ c : GraphComp H hH, 3 ≤ (compSet H hH c).card)
variable (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
variable (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
variable (hSliceB : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)

include hDiag hNe hKern hSlice hr hLarge hg hG hSliceB in
/-- The two complete matter contrasts and the native populations exclude two
output packets contained in one G16 component. -/
theorem r3_g16_no_contained_output_packets
    (hTwo : ∃ c d : GraphComp H hH, c ≠ d)
    (b : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hb : localLiftB b ∈ ctx.G) (hSplit : IsR3SplitOrLocal b Set.univ)
    {Packet : Type} (chart : SplitPacketChart b Packet)
    (c : GraphComp H hH) (packet : Qubit ↪ Packet) (e : Qubit × Qubit ≃ ↥(compSet H hH c))
    (he : ∀ r i, (e (r,i)).val = chart.output (packet i,r)) : False := by
  letI : Finite Packet := Finite.of_injective (fun t => chart.input (t,0))
    (fun p q h => congrArg Prod.fst (chart.input.injective h))
  letI : Fintype Packet := Fintype.ofFinite Packet
  let color (j : Qubit × B) := (chart.output.symm j).2
  have he' (r i : Qubit) : colorEmbedding e (r,i) = chart.output (packet i,r) := he r i
  have heC (r i : Qubit) : color (colorEmbedding e (r,i)) = r := by rw [he']; simp [color]
  have hProper : ∀ i j, H i j ≠ 0 → color i ≠ color j :=
    (r3_g16_adjoint_chart_proper ctx H hH hDiag hNe hKern hSlice hr hLarge g hg hG
      hSliceB b hb hSplit chart).2
  let s := Real.sqrt (1/2)
  have hs : s*s = 1/2 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨d,f,Fi,Fo,P,Q,V,hf,hFiNe,hFoNe,hFi,hFo,hP,hQ,hV,hRow,hCol,hForm⟩ :=
    actual_phase_sectors ctx H hH hDiag hNe hKern hSlice hr hLarge g hg hG
      c e color hProper heC s hs
  change g.submatrix (gateEmbedding f) (gateEmbedding e) =
    physicalFrame Fi Fo P Q V s at hForm
  have hMarg := (r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c (hLarge c) g hg hG).2.1
  have hDiagA := r3_g16_native_A_population_diagonal ctx H hH hDiag hNe hKern hSlice hr hLarge
    g hg hG hTwo g hg
  have hD := restricted_native_diagonal ctx.ω.matrix g e f hMarg hDiagA
  rw [hForm] at hD
  have hComp (r k : Qubit) := nativeFrame_complements Fi Fo P Q V s hs
    hFi hFo.1 hFiNe hP.2 hQ.2 hD r k
  have hR := complement_has_zero_diag Fo (Q*Pᴴ) hFo.1 hComp
  have hg' : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  have hD' := restricted_native_diagonal ctx.ω.matrix gᴴ f e hMarg
    (r3_g16_native_A_population_diagonal ctx H hH hDiag hNe hKern hSlice hr hLarge
      g hg hG hTwo gᴴ hg')
  have hForm' : gᴴ.submatrix (gateEmbedding e) (gateEmbedding f) =
      physicalFrame Fo Fi Pᴴ (Vᴴ*Pᴴ) (P*Qᴴ) s := by
    rw [← Matrix.conjTranspose_submatrix, hForm, physicalFrame_adjoint Fi Fo P Q V s hP.1]
  rw [hForm'] at hD'
  have hQ' : (Vᴴ*Pᴴ)*(Vᴴ*Pᴴ)ᴴ = 1 := by
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc Pᴴ P,hP.1,Matrix.one_mul,hV.1]
  have hComp' (r k : Qubit) :
      colorProjector Fi r k + (Vᴴ)ᴴ * colorProjector Fi r k * Vᴴ = 1 := by
    have hh := nativeFrame_complements Fo Fi Pᴴ (Vᴴ*Pᴴ) (P*Qᴴ) s hs
      hFo hFi.1 hFoNe (by simpa using hP.1) hQ' hD' r k
    simpa only [Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,hP.1,Matrix.mul_one] using hh
  have hDV' := complement_has_zero_diag Fi Vᴴ hFi.1 hComp'
  have hDV : (∀ i, V i i=0) ∧ (∀ i, (Fiᴴ*V*Fi) i i=0) := by
    constructor
    · exact fun i => star_eq_zero.mp (hDV'.1 i)
    · intro i
      have hh := hDV'.2 i
      have he : (Fiᴴ*V*Fi)ᴴ = Fiᴴ*Vᴴ*Fi := by
        simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
      rw [← he,Matrix.conjTranspose_apply] at hh
      exact star_eq_zero.mp hh
  let α := ctx.ω.matrix (0,0) (1,1)
  let β := ctx.ω.matrix (0,1) (1,0)
  have hRank : ‖α‖ ≠ ‖β‖ :=
    r3_g16_transverse_norm_ne ctx H hH hDiag hNe hKern hSlice hr hLarge g hg hG hSliceB
  have hSource := odd_eq_xSource ctx.ω.matrix ctx.ω.positive.isHermitian
    (r3_g16_full_split_odd_support ctx H hH hDiag hNe hKern hSlice hr hLarge g hg hG b hb hSplit)
  have hJ (p q : Packet) (hpq : p ≠ q) := r3_g16_full_chart_joint_odd
    ctx H hH hDiag hNe hKern hSlice hr hLarge g hg hG hSliceB b g hb hg hSplit chart p q hpq
  have hJ' (p q : Packet) (hpq : p ≠ q) :
      let W := (localLiftB b)ᴴ * localLiftA g * localLiftB b
      partialTraceRight (W * (xSource α β ⊗ₖ Matrix.single (chart.input (p,0))
        (chart.input (q,0)) 1) * Wᴴ) = 0 ∧
      ∀ k, (compressedEffect (xSource α β) (localLiftA g*localLiftB b) k *
        Matrix.single (chart.input (p,0)) (chart.input (q,0)) 1).trace = 0 := by
    have hh := hJ p q hpq
    dsimp only at hh ⊢
    rw [hSource] at hh
    exact ⟨hh.1,hh.2.2⟩
  have hbL := localLiftA_unitary_left b
    (ctx.swap.hG_unit _ ((liftA_mem_swap_iff ctx b).mpr hb)).1
  have hw (p : Packet) (r : Qubit) := split_chart_weight_unit b hbL chart p 0 r
  let G : CMatrix FrameIndex FrameIndex := fun x y =>
    physicalFrame Fi Fo P Q V s x y * chart.weight (packet y.2.2) 0 y.2.1
  have hGRestr (x y : FrameIndex) : G x y =
      g (gateEmbedding f x) (gateEmbedding e y) * chart.weight (packet y.2.2) 0 y.2.1 := by
    change physicalFrame Fi Fo P Q V s x y * _ = _
    rw [← hForm]
    rfl
  obtain ⟨hM,hP'⟩ := ordered_contained_readouts b g chart e f packet he' hf hCol hw α β
    (fun p q h => (hJ' p q h).1) (fun p q h => (hJ' p q h).2) G hGRestr
  exact weighted_contained_frame_false Fi Fo P Q V s hs hFi hFo hFiNe hFoNe hP hQ hV hDV hR
    (fun t i => chart.weight (packet i) 0 t) (fun t i => hw (packet i) t) α β hRank
    G (fun _ _ => rfl) hM hP'

include hDiag hNe hKern hSlice hr hLarge hg hG hSliceB in
/-- No admitted Bob full split can coexist with two or more all-large components. -/
theorem r3_g16_no_full_split_allLarge
    (hTwo : ∃ c d : GraphComp H hH, c ≠ d)
    (b : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hb : localLiftB b ∈ ctx.G) (hSplit : IsR3SplitOrLocal b Set.univ) : False := by
  have hbL := localLiftA_unitary_left b
    (ctx.swap.hG_unit _ ((liftA_mem_swap_iff ctx b).mpr hb)).1
  obtain ⟨Packet,⟨chart⟩⟩ := split_packet_chart_of_full_split b hbL hSplit
  let c := compOf H hH (0,Classical.choice ‹Nonempty B›)
  let color (j : Qubit × B) := (chart.output.symm j).2
  have hProper : ∀ i j, H i j ≠ 0 → color i ≠ color j :=
    (r3_g16_adjoint_chart_proper ctx H hH hDiag hNe hKern hSlice hr hLarge g hg hG
      hSliceB b hb hSplit chart).2
  obtain ⟨e,he⟩ := r3_g16_component_color_chart ctx H hH hDiag hNe hKern hSlice hr hLarge
    g hg hG color hProper c
  rcases packet_component_cases chart.output (compSet H hH c) e he with
    ⟨p,q,hpq,hp0,hp1,hq1⟩ | ⟨packet,e',he'⟩
  · exact r3_g16_no_crossing_output_packet ctx H hH hDiag hNe hKern hSlice hr hLarge g hg hG hSliceB
      hTwo b hb hSplit chart c p q hpq hp0 hp1 hq1
  · exact r3_g16_no_contained_output_packets ctx H hH hDiag hNe hKern hSlice hr hLarge g hg hG hSliceB
      hTwo b hb hSplit chart c packet e' he'

include hDiag hNe hKern hSlice hr hLarge hg hG hSliceB in
/-- Equatorial-B all-large G16 is incompatible with the literal terminal. -/
theorem r3_g16_equatorialB_allLarge_false
    (terminal : List (LocalLetter B)) (hLetters : ∀ l ∈ terminal, l.toMatrix ∈ ctx.G)
    (hTerminal : localCircuit terminal = ctx.T) : False :=
  r3_g16_terminal_false_of_full_split_exclusion ctx H hH hDiag hNe hKern hSlice hr hLarge g hg hG
    hSliceB terminal hLetters hTerminal
    (r3_g16_no_full_split_allLarge ctx H hH hDiag hNe hKern hSlice hr hLarge g hg hG hSliceB)

include hDiag hNe hKern hSlice hr hLarge hg hG hSliceB in
/-- Native threshold exclusion for the equatorial-B all-large branch. -/
theorem quantum_strict_b2_r3_g16_equatorialB_allLarge_not_gie (m : Model)
    (terminal : List (LocalLetter B)) (hLetters : ∀ l ∈ terminal, l.toMatrix ∈ ctx.G)
    (hTerminal : localCircuit terminal = ctx.T) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (r3_g16_equatorialB_allLarge_false ctx H hH hDiag hNe hKern hSlice hr hLarge g hg hG
    hSliceB terminal hLetters hTerminal).elim

include hDiag hNe hKern hSlice hr hLarge hg hG in
/-- Native threshold exclusion for both all-large G16 Bob slices. -/
theorem quantum_strict_b2_r3_g16_allLarge_not_gie (m : Model)
    (hBob :
      (∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
        Y 0 0 + ((-1 : ℝ) : ℂ)*Y 1 1 = 0) ∨
      ∃ s : ℝ, -1 < s ∧ s < 0 ∧ ∀ Y : QMat,
        Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔ Y 0 0 + (s : ℂ)*Y 1 1=0)
    (terminal : List (LocalLetter B)) (hLetters : ∀ l ∈ terminal, l.toMatrix ∈ ctx.G)
    (hTerminal : localCircuit terminal = ctx.T) (ρ : Density (Qubit × B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ.matrix) * ctx.Tᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  rcases hBob with hEq | ⟨t,htl,hth,hTilt⟩
  · exact quantum_strict_b2_r3_g16_equatorialB_allLarge_not_gie
      ctx H hH hDiag hNe hKern hSlice hr hLarge g hg hG hEq m terminal hLetters hTerminal
  · exact quantum_strict_b2_r3_g16_tiltedB_not_gie ctx H hH hDiag hNe hKern hSlice hr hLarge t
      htl hth hTilt m terminal hLetters hTerminal ρ hOut

end Terminal

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AllLargeClose
