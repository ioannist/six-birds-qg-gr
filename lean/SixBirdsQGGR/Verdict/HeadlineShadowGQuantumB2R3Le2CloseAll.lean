import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2FinishAll
import SixBirdsQGGR.Mediation.PPT2x2

/-!
A single cross-order phase edge can have a realized active terminal of full
strict shadow rank with the shared clock admitted. The tilted construction
isolates the additional requirement that the clock itself be a legal local
word. The equatorial construction satisfies that requirement. Both preserve
PPT at every word depth.
-/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2CloseAll

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2R3Full HeadlineShadowGQuantumB2R3Le2Close
open HeadlineShadowGQuantumB2R3Le2FinishAll
open Mediation Process
open FixedMediatorWords hiding Qubit

private abbrev M := Qubit × Qubit
private abbrev Mat := CMatrix M M
private abbrev Gate := CMatrix (Whole M) (Whole M)

private abbrev u : M := (0, 0)
private abbrev v : M := (1, 0)
private abbrev s : M := (0, 1)
private abbrev t : M := (1, 1)
private abbrev p₀ : Path := (0, 0)
private abbrev p₁ : Path := (1, 1)

private def phase : Mat := Matrix.single u v 1 + Matrix.single v u 1

private def reflection : Mat := fun i j =>
  if i.2 = 0 ∧ j.2 = 0 then
    if i.1 = j.1 then (if i.1 = 0 then 3/5 else -3/5) else 4/5
  else if i = j then 1 else 0

private def sign : Mat := Matrix.diagonal fun i : M => if i.1 = 0 then 1 else -1

private theorem reflection_adj : reflectionᴴ = reflection := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [reflection, Matrix.conjTranspose_apply, Complex.star_def]

private theorem reflection_sq : reflection * reflection = 1 := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, reflection,
      Matrix.one_apply]

private theorem sign_adj : signᴴ = sign := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [sign, Matrix.conjTranspose_apply, Complex.star_def, Matrix.diagonal_apply]

private theorem sign_sq : sign * sign = 1 := by
  rw [sign, Matrix.diagonal_mul_diagonal]
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [Matrix.diagonal_apply, Matrix.one_apply]

private def OnBlocks (U : Mat) : Prop :=
  ∀ i j, i ≠ j → ¬ (i.2 = 0 ∧ j.2 = 0) → U i j = 0

private theorem OnBlocks.mul {U V : Mat} (hU : OnBlocks U) (hV : OnBlocks V) :
    OnBlocks (U * V) := by
  intro i j hij h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hik : i = k
  · subst k
    rw [hV i j hij h, mul_zero]
  by_cases hkj : k = j
  · subst k
    rw [hU i j hij h, zero_mul]
  by_cases hk : i.2 = 0 ∧ k.2 = 0
  · rw [hV k j hkj (fun h' => h ⟨hk.1,h'.2⟩), mul_zero]
  · rw [hU i k hik hk, zero_mul]

private theorem OnBlocks.adj {U : Mat} (hU : OnBlocks U) : OnBlocks Uᴴ := by
  intro i j hij h
  simp [Matrix.conjTranspose_apply, hU j i hij.symm (fun h' => h ⟨h'.2,h'.1⟩)]

private def RealEntries (U : Mat) : Prop := ∀ i j, star (U i j) = U i j

private theorem RealEntries.mul {U V : Mat} (hU : RealEntries U) (hV : RealEntries V) :
    RealEntries (U * V) := by
  intro i j
  simp only [Matrix.mul_apply, star_sum, star_mul']
  exact Finset.sum_congr rfl fun k _ => by rw [hU i k,hV k j]

private theorem RealEntries.adj {U : Mat} (hU : RealEntries U) : RealEntries Uᴴ := by
  intro i j
  simpa only [Matrix.conjTranspose_apply, star_star] using (hU j i).symm

private def Profile (F : Path → Mat) : Prop :=
  (∀ p, (F p)ᴴ * F p = 1 ∧ OnBlocks (F p) ∧ RealEntries (F p)) ∧
  (∀ p, p.1 = p.2 → F p = 1 ∨ F p = reflection)

private theorem one_block : OnBlocks (1 : Mat) := fun _ _ hij _ => Matrix.one_apply_ne hij
private theorem one_real : RealEntries (1 : Mat) := by
  intro i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

private theorem reflection_block : OnBlocks reflection := by
  intro i j hij h
  simp [reflection, h, hij]

private theorem reflection_real : RealEntries reflection := by
  intro i j
  unfold reflection
  split <;> split <;> first | rfl | (split <;> norm_num [Complex.star_def]) |
    norm_num [Complex.star_def]

private theorem sign_block : OnBlocks sign := by
  intro i j hij _
  simp [sign, Matrix.diagonal_apply_ne _ hij]

private theorem sign_real : RealEntries sign := by
  intro i j
  by_cases h : i = j
  · subst j
    by_cases hi : i.1 = 0 <;> simp [sign, hi]
  · simp [sign, Matrix.diagonal_apply_ne _ h]

private theorem profile_one : Profile fun _ => 1 :=
  ⟨fun _ => ⟨by simp, one_block, one_real⟩, fun _ _ => Or.inl rfl⟩

private abbrev bitFlip : Qubit ≃ Qubit := Equiv.swap 0 1

private def flip (b : Bool) : Path ≃ Path :=
  if b then bitFlip.prodCongr bitFlip else Equiv.refl Path

private theorem flip_symm (b : Bool) : (flip b).symm = flip b := by
  cases b <;> simp [flip, Equiv.prodCongr_symm, Equiv.symm_swap]

private theorem flip_trans (b c : Bool) : (flip b).trans (flip c) = flip (b ^^ c) := by
  cases b <;> cases c <;>
    ext ⟨i,j⟩ <;>
    simp [flip, Equiv.swap_apply_self]

private theorem flip_equal (b : Bool) (p : Path) :
    (flip b p).1 = (flip b p).2 ↔ p.1 = p.2 := by
  cases b <;> simp [flip]

private def controlled (π : Path ≃ Path) (F : Path → Mat) : Gate :=
  fun i j => if i.1 = π j.1 then F j.1 i.2 j.2 else 0

private theorem controlled_mul (π σ : Path ≃ Path) (F G : Path → Mat) :
    controlled π F * controlled σ G =
      controlled (σ.trans π) (fun p => F (σ p) * G p) := by
  ext ⟨p,i⟩ ⟨q,j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (σ q)]
  · by_cases h : p = π (σ q) <;> simp [controlled, Matrix.mul_apply, h]
  · intro r _ hr
    simp [controlled, hr]
  · simp

private theorem controlled_adj (π : Path ≃ Path) (F : Path → Mat) :
    (controlled π F)ᴴ = controlled π.symm (fun p => (F (π.symm p))ᴴ) := by
  ext ⟨p,i⟩ ⟨q,j⟩
  change star (if q = π p then F p j i else 0) =
    if p = π.symm q then star (F (π.symm q) j i) else 0
  by_cases h : p = π.symm q
  · subst p
    simp
  · have hn : q ≠ π p := fun e => h (by rw [e, Equiv.symm_apply_apply])
    simp [h, hn]

private theorem controlled_one : controlled (Equiv.refl Path) (fun _ => 1) = 1 := by
  ext ⟨p,i⟩ ⟨q,j⟩
  by_cases h : p = q <;> simp [controlled, Matrix.one_apply, Prod.mk.injEq, h]

private theorem profile_mul {F G : Path → Mat} (b : Bool)
    (hF : Profile F) (hG : Profile G) : Profile fun p => F (flip b p) * G p := by
  refine ⟨fun p => ⟨?_, (hF.1 _).2.1.mul (hG.1 p).2.1,
    (hF.1 _).2.2.mul (hG.1 p).2.2⟩, fun p h => ?_⟩
  · simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (F (flip b p))ᴴ,
      (hF.1 (flip b p)).1, (hG.1 p).1]
  · rcases hF.2 (flip b p) ((flip_equal b p).mpr h) with hF' | hF' <;>
      rcases hG.2 p h with hG' | hG' <;>
      simp [hF', hG', reflection_sq]

private theorem profile_adj {F : Path → Mat} (b : Bool) (hF : Profile F) :
    Profile fun p => (F (flip b p))ᴴ := by
  refine ⟨fun p => ⟨?_, (hF.1 _).2.1.adj, (hF.1 _).2.2.adj⟩, fun p h => ?_⟩
  · rw [Matrix.conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp (hF.1 _).1
  · rcases hF.2 (flip b p) ((flip_equal b p).mpr h) with he | he <;>
      simp [he, reflection_adj]

private def alphabet : Set Gate :=
  {W | ∃ (b : Bool) (F : Path → Mat), Profile F ∧ W = controlled (flip b) F}

private theorem alphabet_one : (1 : Gate) ∈ alphabet :=
  ⟨false, fun _ => 1, profile_one, controlled_one.symm⟩

private theorem alphabet_mul (W V : Gate) (hW : W ∈ alphabet) (hV : V ∈ alphabet) :
    W * V ∈ alphabet := by
  obtain ⟨b,F,hF,rfl⟩ := hW
  obtain ⟨c,G,hG,rfl⟩ := hV
  exact ⟨c ^^ b, fun p => F (flip c p) * G p, profile_mul c hF hG,
    (controlled_mul _ _ _ _).trans (by rw [flip_trans])⟩

private theorem alphabet_adj (W : Gate) (hW : W ∈ alphabet) : Wᴴ ∈ alphabet := by
  obtain ⟨b,F,hF,rfl⟩ := hW
  exact ⟨b, fun p => (F (flip b p))ᴴ, profile_adj b hF,
    (controlled_adj _ _).trans (by rw [flip_symm])⟩

private theorem alphabet_unit (W : Gate) (hW : W ∈ alphabet) : Wᴴ * W = 1 ∧ W * Wᴴ = 1 := by
  obtain ⟨b,F,hF,rfl⟩ := hW
  suffices he : (controlled (flip b) F)ᴴ * controlled (flip b) F = 1 from
    ⟨he, mul_eq_one_comm.mp he⟩
  rw [controlled_adj, controlled_mul]
  simpa [(hF.1 _).1] using controlled_one

private theorem sandwich_entry (π : Path ≃ Path) (F : Path → Mat)
    (ω : CMatrix Path Path) (K : Mat) (p q : Path) (i j : M) :
    (controlled π F * (ω ⊗ₖ K) * (controlled π F)ᴴ) (π p,i) (π q,j) =
      ω p q * (F p * K * (F q)ᴴ) i j := by
  have hLeft (r : Path) (k : M) :
      (controlled π F * (ω ⊗ₖ K)) (π p,i) (r,k) = ω p r * (F p * K) i k := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p]
    · simp only [controlled, if_true, Matrix.kroneckerMap_apply, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · intro a _ ha
      have hn : π p ≠ π a := π.injective.ne ha.symm
      simp [controlled, hn]
    · simp
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q]
  · simp only [hLeft, controlled, Matrix.conjTranspose_apply, if_true]
    conv_rhs => rw [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [Matrix.conjTranspose_apply, mul_assoc]
  · intro a _ ha
    have hn : π q ≠ π a := π.injective.ne ha.symm
    simp [controlled, Matrix.conjTranspose_apply, hn]
  · simp

private theorem mem_edge (i : M) : i ∈ ({u,v} : Finset M) ↔ i.2 = 0 := by
  rcases i with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> decide

private theorem sandwich_bus_diagonal {F G : Mat} (hF : OnBlocks F) (hG : OnBlocks G)
    (K : Mat) (hK : ∀ i, K i i = 0) (i : M) :
    (F * K * Gᴴ) i i = F i u * K u v * star (G i v) + F i v * K v u * star (G i u) := by
  have hE :
      (F * K * Gᴴ) i i =
        ∑ k : M, ∑ j : M, F i j * K j k * star (G i k) := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [hE]
  by_cases hi : i.2 = 0
  · have hG' (k : M) (hk : k ∉ ({u,v} : Finset M)) : G i k = 0 := by
      have hk' := mt (mem_edge k).mpr hk
      exact hG i k (fun he => hk' (he ▸ hi)) (fun he => hk' he.2)
    have hF' (j : M) (hj : j ∉ ({u,v} : Finset M)) : F i j = 0 := by
      have hj' := mt (mem_edge j).mpr hj
      exact hF i j (fun he => hj' (he ▸ hi)) (fun he => hj' he.2)
    rw [← Finset.sum_subset (Finset.subset_univ ({u,v} : Finset M))
      (fun k _ hk => by simp [hG' k hk])]
    have hInner (k : M) : (∑ j : M, F i j * K j k * star (G i k)) =
        F i u * K u k * star (G i k) + F i v * K v k * star (G i k) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({u,v} : Finset M))
        (fun j _ hj => by simp [hF' j hj]), Finset.sum_pair (by decide : u ≠ v)]
    simp only [hInner, Finset.sum_pair (by decide : u ≠ v), hK, mul_zero, zero_mul,
      zero_add, add_comm]
  · have hG' (k : M) (hk : k ≠ i) : G i k = 0 :=
      hG i k hk.symm (fun he => hi he.1)
    have hF' (j : M) (hj : j ≠ i) : F i j = 0 :=
      hF i j hj.symm (fun he => hi he.1)
    have hu : u ≠ i := fun e => hi (e ▸ (rfl : u.2 = 0))
    have hv : v ≠ i := fun e => hi (e ▸ (rfl : v.2 = 0))
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp [hK, hF' u hu, hF' v hv]
      · intro j _ hj
        simp [hF' j hj]
      · simp
    · intro k _ hk
      simp [hG' k hk]
    · simp

private theorem skew_diagonal {F : Mat} (hF : OnBlocks F) (hR : RealEntries F)
    (K : Mat) (hK : ∀ i, K i i = 0) (hS : K u v + K v u = 0) (i : M) :
    (F * K * Fᴴ) i i = 0 := by
  rw [sandwich_bus_diagonal hF hF K hK i, hR i v, hR i u]
  linear_combination (F i u * F i v) * hS

private theorem reflection_skew_trace (K : Mat) (hK : ∀ i, K i i = 0)
    (hS : K u v + K v u = 0) : (K * reflection).trace = 0 := by
  have h := sandwich_bus_diagonal one_block reflection_block K hK
  simp only [Matrix.one_mul, reflection_adj] at h
  simp only [Matrix.trace, Matrix.diag_apply, h, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num [reflection, Matrix.one_apply, Complex.star_def]
  linear_combination (4/5 : ℂ) * hS

private theorem skew_trace_even (F G K : Mat) (hF : F = 1 ∨ F = reflection)
    (hG : G = 1 ∨ G = reflection)
    (hK : ∀ i, K i i = 0) (hS : K u v + K v u = 0) :
    (F * K * Gᴴ).trace = 0 := by
  rcases hF with rfl | rfl <;> rcases hG with rfl | rfl
  · simp [Matrix.trace, hK]
  · simpa only [Matrix.one_mul, reflection_adj] using reflection_skew_trace K hK hS
  · rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.trace_mul_comm]
    exact reflection_skew_trace K hK hS
  · simp [Matrix.trace, skew_diagonal reflection_block reflection_real K hK hS]

private def weight (a : ℝ) (i : Qubit) : ℂ := if i = 0 then (a : ℂ) else 1 - a

private def source (a b : ℝ) (c : ℂ) : CMatrix Path Path :=
  fun p q =>
    if p = q then weight a p.1 * weight b p.2
    else if p.1 = p.2 ∧ q.1 = q.2 then c else 0

private theorem alphabet_ann (a b : ℝ) (c : ℂ) (W : Gate) (hW : W ∈ alphabet)
    (K : Mat) (hK : ∀ i, K i i = 0) (hS : K u v + K v u = 0) :
    partialTraceRight (W * (source a b c ⊗ₖ K) * Wᴴ) = 0 ∧
    ∀ i, Matrix.trace (compressedEffect (source a b c) W i * K) = 0 := by
  obtain ⟨d,F,hF,rfl⟩ := hW
  let π := flip d
  constructor
  · ext p q
    let p' := π.symm p
    let q' := π.symm q
    have hPQ : π p' = p ∧ π q' = q := ⟨π.apply_symm_apply p,π.apply_symm_apply q⟩
    rw [← hPQ.1, ← hPQ.2]
    change (∑ i, (controlled π F * (source a b c ⊗ₖ K) * (controlled π F)ᴴ)
      (π p',i) (π q',i)) = 0
    simp only [sandwich_entry, ← Finset.mul_sum]
    change source a b c p' q' * (F p' * K * (F q')ᴴ).trace = 0
    by_cases h : p' = q'
    · rw [← h]
      rw [show (F p' * K * (F p')ᴴ).trace = 0 by
        simp [Matrix.trace, skew_diagonal (hF.1 p').2.1 (hF.1 p').2.2 K hK hS]]
      exact mul_zero _
    · by_cases hE : p'.1 = p'.2 ∧ q'.1 = q'.2
      · rw [skew_trace_even _ _ K (hF.2 _ hE.1) (hF.2 _ hE.2) hK hS, mul_zero]
      · simp [source, h, hE]
  · intro i
    rw [compressedEffect_trace_eq_diag_sum]
    apply Finset.sum_eq_zero
    intro a' _
    let a'' := π.symm a'
    have ha : π a'' = a' := π.apply_symm_apply a'
    rw [← ha]
    change (controlled π F * (source a b c ⊗ₖ K) * (controlled π F)ᴴ)
      (π a'',i) (π a'',i) = 0
    rw [sandwich_entry, skew_diagonal (hF.1 a'').2.1 (hF.1 a'').2.2 K hK hS, mul_zero]

private def siteControl : CMatrix (Qubit × M) (Qubit × M) := fun i j =>
  if i.1 = j.1 then (if j.1 = 0 then (1 : Mat) else reflection) i.2 j.2 else 0

private def controlA (p : Path) : Mat := if p.1 = 0 then 1 else reflection
private def controlB (p : Path) : Mat := if p.2 = 0 then 1 else reflection

private theorem profile_controls : (∀ p, Profile (fun _ => controlA p)) ∧
    (∀ p, Profile (fun _ => controlB p)) := by
  have hR : Profile fun _ => reflection :=
    ⟨fun _ => ⟨by rw [reflection_adj, reflection_sq], reflection_block, reflection_real⟩,
      fun _ _ => Or.inr rfl⟩
  constructor
  · intro p
    by_cases h : p.1 = 0
    · simpa [controlA, h] using profile_one
    · simpa [controlA, h] using hR
  · intro p
    by_cases h : p.2 = 0
    · simpa [controlB, h] using profile_one
    · simpa [controlB, h] using hR

private theorem lift_controlA : localLiftA siteControl = controlled (Equiv.refl Path) controlA := by
  ext ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
  by_cases h₁ : a = c <;> by_cases h₂ : b = d <;>
    simp [localLiftA, agLayout, controlled, siteControl, controlA,
      Matrix.kroneckerMap_apply, h₁, h₂]

private theorem lift_controlB : localLiftB siteControl = controlled (Equiv.refl Path) controlB := by
  ext ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
  by_cases h₁ : a = c <;> by_cases h₂ : b = d <;>
    simp [localLiftB, bgLayout, controlled, siteControl, controlB,
      Matrix.kroneckerMap_apply, h₁, h₂]

private theorem member_controlA : localLiftA siteControl ∈ alphabet := by
  refine ⟨false,controlA,⟨fun p => (profile_controls.1 p).1 p, fun p h =>
    (profile_controls.1 p).2 p h⟩,lift_controlA⟩

private theorem member_controlB : localLiftB siteControl ∈ alphabet := by
  refine ⟨false,controlB,⟨fun p => (profile_controls.2 p).1 p, fun p h =>
    (profile_controls.2 p).2 p h⟩,lift_controlB⟩

private theorem local_control_active : ¬ HasDiagonalMediatorOrbit siteControl := by
  intro h
  have hAt := h pauliX 0 1 u v (by decide)
  norm_num [siteControl, pauliX, reflection, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fin.sum_univ_two, Fintype.sum_prod_type,
    Complex.star_def] at hAt

private theorem terminal_effect (a b : ℝ) (c : ℂ) (K : Mat) (i : M) :
    (compressedEffect (source a b c) (localLiftA siteControl) i * K).trace =
      (a : ℂ) * K i i + (1 - (a : ℂ)) * (reflection * K * reflection) i i := by
  rw [compressedEffect_trace_eq_diag_sum, lift_controlA]
  have hA (p : Path) :
      (controlled (Equiv.refl Path) controlA * (source a b c ⊗ₖ K) *
        (controlled (Equiv.refl Path) controlA)ᴴ) (p,i) (p,i) =
      source a b c p p * (controlA p * K * (controlA p)ᴴ) i i :=
    sandwich_entry _ _ _ _ p p i i
  simp only [hA, source, if_true, controlA, weight, Fintype.sum_prod_type,
    Fin.sum_univ_two, one_ne_zero, if_false, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one, reflection_adj]
  ring

private theorem reflection_at_u (K : Mat) :
    (reflection * K * reflection) u u =
      (9/25) * K u u + (16/25) * K v v + (12/25) * (K u v + K v u) := by
  norm_num [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, reflection]
  ring

private theorem reflection_at_s (K : Mat) : (reflection * K * reflection) s s = K s s := by
  norm_num [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, reflection]

private theorem reflection_at_t (K : Mat) : (reflection * K * reflection) t t = K t t := by
  norm_num [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, reflection]

private theorem phase_test (K : Mat) : (phase * K).trace = K u v + K v u := by
  rw [phase, Matrix.add_mul, Matrix.trace_add, Matrix.trace_mul_comm (Matrix.single u v _),
    Matrix.trace_mul_comm (Matrix.single v u _)]
  simp [Matrix.trace_mul_single, add_comm]

private theorem order_test_zero (K : Mat) : (orderProj 0 * K).trace = K u u + K s s := by
  norm_num [orderProj, Matrix.diagonal_mul, Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem order_test_one (K : Mat) : (orderProj 1 * K).trace = K v v + K t t := by
  norm_num [orderProj, Matrix.diagonal_mul, Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem terminal_kernel (a b : ℝ) (ha : a < 1) (c : ℂ) (K : Mat) :
    InQuantumShadowKernel (source a b c) (localLiftA siteControl) K ↔
      (∀ i, K i i = 0) ∧ (phase * K).trace = 0 := by
  rw [phase_test]
  constructor
  · rintro ⟨hPop,hOrd⟩
    have hs := hPop s
    have ht := hPop t
    rw [terminal_effect, reflection_at_s] at hs
    rw [terminal_effect, reflection_at_t] at ht
    have hs' : K s s = 0 := by linear_combination hs
    have ht' : K t t = 0 := by linear_combination ht
    have h0 := hOrd 0
    have h1 := hOrd 1
    rw [order_test_zero, hs', add_zero] at h0
    rw [order_test_one, ht', add_zero] at h1
    have he := hPop u
    rw [terminal_effect, reflection_at_u, h0, h1] at he
    have hN : 1 - (a : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ha.ne')
    refine ⟨?_, ?_⟩
    · rintro ⟨i,j⟩
      fin_cases i <;> fin_cases j
      · exact h0
      · exact hs'
      · exact h1
      · exact ht'
    · have hx : ((1 - (a : ℂ)) * (12/25)) * (K u v + K v u) = 0 := by
        linear_combination he
      exact (mul_eq_zero.mp hx).resolve_left (mul_ne_zero hN (by norm_num))
  · rintro ⟨hDiag,hSkew⟩
    exact ⟨(alphabet_ann a b c _ member_controlA K hDiag hSkew).2,
      fun i => by fin_cases i <;> simp [order_test_zero, order_test_one, hDiag]⟩

private def realWeight (a : ℝ) (i : Qubit) : ℝ := if i = 0 then a else 1-a

private theorem weight_eq (a : ℝ) (i : Qubit) : weight a i = (realWeight a i : ℂ) := by
  by_cases h : i = 0 <;> simp [weight, realWeight, h]

private theorem positive_pattern (a b c : ℝ) (hc : 0 ≤ c)
    (hdiag : ∀ p : Path, c ≤ realWeight a p.1 * realWeight b p.2)
    (P : Path → Prop) [DecidablePred P] :
    Matrix.PosSemidef (fun p q : Path =>
      if p = q then weight a p.1 * weight b p.2
      else if P p ∧ P q then (c : ℂ) else 0) := by
  let f : Path → ℂ := fun p => if P p then 1 else 0
  let d : Path → ℝ := fun p => realWeight a p.1 * realWeight b p.2 - if P p then c else 0
  have hD : (Matrix.diagonal fun p => (d p : ℂ)).PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro p
    rw [Complex.le_def]
    refine ⟨?_, by simp⟩
    simp only [Complex.zero_re, Complex.ofReal_re]
    dsimp only [d]
    split
    · exact sub_nonneg.mpr (hdiag p)
    · exact sub_nonneg.mpr (hc.trans (hdiag p))
  have hV : (Matrix.vecMulVec f (star f)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star f
  have hC : 0 ≤ (c : ℂ) := by exact_mod_cast hc
  convert hD.add (hV.smul hC) using 1
  ext p q
  simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, Pi.star_apply, weight_eq, ← Complex.ofReal_mul]
  by_cases h : p = q
  · subst q
    by_cases hp : P p <;> simp [d, f, hp]
  · by_cases hp : P p <;> by_cases hq : P q <;> simp [f, hp, hq, h]

private theorem source_trace (a b : ℝ) (c : ℂ) : (source a b c).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, source, if_true, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num [weight]
  ring

private theorem source_pt (a b c : ℝ) :
    Classification.partialTranspose (source a b (c : ℂ)) =
      (fun p q : Path => if p = q then weight a p.1 * weight b p.2
        else if p.1 ≠ p.2 ∧ q.1 ≠ q.2 then (c : ℂ) else 0) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [Classification.partialTranspose, source]

private theorem source_sep (a b c : ℝ) (hc : 0 ≤ c)
    (hdiag : ∀ p : Path, c ≤ realWeight a p.1 * realWeight b p.2) :
    Classification.SeparableMatrix (source a b (c : ℂ)) := by
  have hP : (source a b (c : ℂ)).PosSemidef :=
    positive_pattern a b c hc hdiag (fun p => p.1 = p.2)
  have hPT : (Classification.partialTranspose (source a b (c : ℂ))).PosSemidef := by
    rw [source_pt]
    exact positive_pattern a b c hc hdiag (fun p => p.1 ≠ p.2)
  exact (PPT2x2.native_ppt_iff_separable _ hP (source_trace a b c)).mp hPT

private def LA (i : Qubit) : CMatrix Qubit Qubit := if i = 0 then pauliX else pauliY
private def LB (i : Qubit) : CMatrix Qubit Qubit := if i = 0 then pauliX else -pauliY

private theorem clock_units : (∀ i, (LA i)ᴴ * LA i = 1 ∧ LA i * (LA i)ᴴ = 1) ∧
    (∀ i, (LB i)ᴴ * LB i = 1 ∧ LB i * (LB i)ᴴ = 1) := by
  have hX : pauliXᴴ * pauliX = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pauliX, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.one_apply, Complex.star_def]
  have hY : pauliYᴴ * pauliY = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pauliY, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.one_apply, Complex.star_def, Complex.I_mul_I]
  constructor
  · intro i
    fin_cases i
    · exact ⟨hX,mul_eq_one_comm.mp hX⟩
    · exact ⟨hY,mul_eq_one_comm.mp hY⟩
  · intro i
    fin_cases i
    · exact ⟨hX,mul_eq_one_comm.mp hX⟩
    · have h : (LB 1)ᴴ * LB 1 = 1 := by
        simpa [LB, Matrix.conjTranspose_neg] using hY
      exact ⟨h,mul_eq_one_comm.mp h⟩

private theorem clock_similar (z : ℂ) (hz : star z * z = 1)
    (AB : Qubit → CMatrix Qubit Qubit) (h0 : AB 0 = pauliX)
    (h1 : AB 1 = !![0, star z; z, 0]) :
    ∃ U : CMatrix Qubit Qubit, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ AB 1 = U * AB 0 * Uᴴ := by
  let U : CMatrix Qubit Qubit := Matrix.diagonal (fun i : Qubit => if i = 0 then 1 else z)
  have hu : Uᴴ * U = 1 := by
    rw [show Uᴴ = Matrix.diagonal (fun i => if i = 0 then 1 else star z) by
      simp [U, Matrix.diagonal_conjTranspose, apply_ite]]
    change Matrix.diagonal _ * Matrix.diagonal _ = _
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    exact hz
  refine ⟨U,hu,mul_eq_one_comm.mp hu,?_⟩
  rw [h0,h1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U, pauliX, Matrix.mul_apply, Matrix.diagonal_apply]

private theorem clock_eq :
    sharedTemporalOp (B := Qubit) LA LB =
      controlled (flip true) (fun p => if p.1 = p.2 then 1 else sign) := by
  ext ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
  by_cases h : i = j
  · subst j
    rcases i with ⟨k,l⟩
    fin_cases k <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [sharedTemporalOp, Fin.sum_univ_two, Matrix.sum_apply, LA, LB, pauliX, pauliY,
        orderProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, controlled, sign,
        Matrix.one_apply, flip, Equiv.swap_apply_self, Equiv.swap_apply_right, Complex.I_mul_I]
  · by_cases he : c = d <;>
      simp [sharedTemporalOp, LA, LB, orderProj, Matrix.kroneckerMap_apply,
        controlled, sign, he, h]

private theorem clock_member : sharedTemporalOp (B := Qubit) LA LB ∈ alphabet := by
  refine ⟨true, _, ⟨fun p => ?_,fun p h => Or.inl (by simp [h])⟩, clock_eq⟩
  by_cases h : p.1 = p.2
  · simpa [h] using profile_one.1 p
  · simp only [h, if_false]
    exact ⟨by rw [sign_adj,sign_sq],sign_block,sign_real⟩

private theorem clock_y_form (z : ℂ) (hz : z = Complex.I ∨ z = -Complex.I) :
    star z * z = 1 ∧ z ≠ star z := by
  rcases hz with rfl | rfl
  · constructor
    · simp [Complex.I_mul_I]
    · intro h
      have e := congrArg Complex.im h
      norm_num at e
  · constructor
    · simp [Complex.I_mul_I]
    · intro h
      have e := congrArg Complex.im h
      norm_num at e

private theorem clock_A_form : LA 0 = pauliX ∧
    LA 1 = !![0, star Complex.I; Complex.I, 0] := by
  refine ⟨rfl,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LA, pauliY]

private theorem clock_B_form : LB 0 = pauliX ∧
    LB 1 = !![0, star (-Complex.I); -Complex.I, 0] := by
  refine ⟨rfl,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LB, pauliY]

private theorem clock_ray (z : ℂ) (hz : z ≠ star z)
    (L : Qubit → CMatrix Qubit Qubit)
    (hL : L 0 = pauliX ∧ L 1 = !![0, star z; z, 0])
    (x : Qubit → ℂ) (μ : ℂ) (h : (L 0).mulVec x = μ • (L 1).mulVec x) :
    x 0 = 0 ∨ x 1 = 0 := by
  by_contra! hn
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [hL.1, hL.2, pauliX, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  change x 1 = μ * (star z * x 1) at h0
  have E : μ * star z = 1 := mul_right_cancel₀ hn.2 (by linear_combination -h0)
  have E' : μ * z = 1 := mul_right_cancel₀ hn.1 (by linear_combination -h1)
  have hμ : μ ≠ 0 := left_ne_zero_of_mul (E.trans_ne one_ne_zero)
  exact hz (mul_left_cancel₀ hμ (E'.trans E.symm))

private theorem clock_nonprop (z : ℂ) (hz : z ≠ star z)
    (L : Qubit → CMatrix Qubit Qubit)
    (hL : L 0 = pauliX ∧ L 1 = !![0, star z; z, 0]) :
    ∀ μ : ℂ, L 0 ≠ μ • L 1 := by
  intro μ h
  let x : Qubit → ℂ := fun _ => 1
  have hx : (L 0).mulVec x = μ • (L 1).mulVec x := by
    rw [h, Matrix.smul_mulVec]
  simpa only [x, one_ne_zero, or_self] using clock_ray z hz L hL x μ hx

private theorem source_coherence (a b : ℝ) (c : ℂ) : source a b c p₀ p₁ = c := by
  norm_num [source]

private theorem clock_sourceA (a b : ℝ) (c : ℂ) (hc : c ≠ 0)
    (x : Qubit → Qubit → ℂ) (τ : Qubit → CMatrix Qubit Qubit)
    (hω : source a b c = ∑ i : Qubit, Matrix.vecMulVec (x i) (star (x i)) ⊗ₖ τ i)
    (hSame : ∀ i, ∃ μ : ℂ, (LA 0).mulVec (x i) = μ • (LA 1).mulVec (x i)) : False := by
  have hv (i : Qubit) : x i 0 * star (x i 1) = 0 := by
    obtain ⟨μ,hμ⟩ := hSame i
    rcases clock_ray Complex.I (clock_y_form _ (Or.inl rfl)).2 LA clock_A_form _ _ hμ with h | h <;>
      simp [h]
  have hv' (i : Qubit) : x i 0 * (starRingEnd ℂ) (x i 1) = 0 := hv i
  have e := congrFun (congrFun hω p₀) p₁
  apply hc
  simpa [source_coherence, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, hv'] using e

private theorem clock_sourceB (a b : ℝ) (c : ℂ) (hc : c ≠ 0)
    (σ : Qubit → CMatrix Qubit Qubit) (x : Qubit → Qubit → ℂ)
    (hω : source a b c = ∑ i : Qubit, σ i ⊗ₖ Matrix.vecMulVec (x i) (star (x i)))
    (hSame : ∀ i, ∃ μ : ℂ, (LB 0).mulVec (x i) = μ • (LB 1).mulVec (x i)) : False := by
  have hv (i : Qubit) : x i 0 * star (x i 1) = 0 := by
    obtain ⟨μ,hμ⟩ := hSame i
    rcases clock_ray (-Complex.I) (clock_y_form _ (Or.inr rfl)).2 LB clock_B_form _ _ hμ with h | h <;>
      simp [h]
  have hv' (i : Qubit) : x i 0 * (starRingEnd ℂ) (x i 1) = 0 := hv i
  have e := congrFun (congrFun hω p₀) p₁
  apply hc
  simpa [source_coherence, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, hv'] using e

private def comparison (a b c : ℝ) (ha : a < 1) (hc : 0 < c)
    (hdiag : ∀ p : Path, c ≤ realWeight a p.1 * realWeight b p.2) : QuantumContext Qubit where
  ω := ⟨source a b c, positive_pattern a b c hc.le hdiag _, source_trace a b c⟩
  hSep := source_sep a b c hc.le hdiag
  LA := LA
  LB := LB
  hLA_unit := clock_units.1
  hLB_unit := clock_units.2
  hLA_sim := clock_similar _ (clock_y_form _ (Or.inl rfl)).1 _ clock_A_form.1 clock_A_form.2
  hLB_sim := clock_similar _ (clock_y_form _ (Or.inr rfl)).1 _ clock_B_form.1 clock_B_form.2
  hTO_not_prop := ⟨clock_nonprop _ (clock_y_form _ (Or.inl rfl)).2 LA clock_A_form,
    clock_nonprop _ (clock_y_form _ (Or.inr rfl)).2 LB clock_B_form⟩
  hTO_not_same_ray_A := fun x τ _ hω h => clock_sourceA a b c (by exact_mod_cast hc.ne') x τ hω h
  hTO_not_same_ray_B := fun σ x _ hω h => clock_sourceB a b c (by exact_mod_cast hc.ne') σ x hω h
  G := alphabet
  hG_unit := alphabet_unit
  hG_one := alphabet_one
  hG_mul := fun W hW V hV => alphabet_mul W V hW hV
  hG_adj := alphabet_adj
  hD_mem := clock_member
  T := localLiftA siteControl
  hT_mem := member_controlA
  hAnn := fun W hW K hX => by
    obtain ⟨hD,hS⟩ := (terminal_kernel a b ha c K).mp hX
    exact alphabet_ann a b c W hW K hD ((phase_test K ▸ hS))

private theorem source_slice_formula (a b : ℝ) (c : ℂ) (Z : CMatrix Qubit Qubit) :
    sliceA_r3 (source a b c) Z =
      !![(a : ℂ) * ((b : ℂ) * Z 0 0 + (1 - (b : ℂ)) * Z 1 1), c * Z 1 0;
        c * Z 0 1, (1 - (a : ℂ)) * ((b : ℂ) * Z 0 0 + (1 - (b : ℂ)) * Z 1 1)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sliceA_r3, source, weight, Fin.sum_univ_two] <;> ring

private theorem source_slice (a b : ℝ) (c : ℂ) (ha : a < 1) (hb : 0 < b) (hc : c ≠ 0)
    (Y : CMatrix Qubit Qubit) :
    Y ∈ sliceSubspaceA_r3 (source a b c) ↔ (1 - (a : ℂ)) * Y 0 0 = (a : ℂ) * Y 1 1 := by
  have hn : (1 - (a : ℂ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ha.ne')
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  change (∃ Z : CMatrix Qubit Qubit, sliceA_r3 (source a b c) Z = Y) ↔ _
  constructor
  · rintro ⟨Z,rfl⟩
    rw [source_slice_formula]
    simp
    ring
  · intro h
    let Z : CMatrix Qubit Qubit :=
      !![Y 1 1 / ((1 - (a : ℂ)) * (b : ℂ)), Y 1 0 / c; Y 0 1 / c, 0]
    have h11 : (1 - (a : ℂ)) * ((b : ℂ) * Z 0 0) = Y 1 1 := by
      simp only [Z, Matrix.of_apply, Matrix.cons_val_zero]
      field_simp
    have h00 : (a : ℂ) * ((b : ℂ) * Z 0 0) = Y 0 0 := by
      apply mul_left_cancel₀ hn
      linear_combination (a : ℂ) * h11 - h
    refine ⟨Z,?_⟩
    rw [source_slice_formula]
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [show Z 1 1 = 0 from rfl] using h00
    · change c * (Y 0 1 / c) = Y 0 1
      field_simp
    · change c * (Y 1 0 / c) = Y 1 0
      field_simp
    · simpa [show Z 1 1 = 0 from rfl] using h11

private theorem source_swap (a b : ℝ) (c : ℂ) :
    swapPathMatrix (source a b c) = source b a c := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [swapPathMatrix, source] <;> ring

private theorem phase_hermitian : phase.IsHermitian := by
  rw [Matrix.IsHermitian, phase, Matrix.conjTranspose_add]
  simp [Matrix.conjTranspose_single, add_comm]

private theorem phase_diagonal (i : M) : phase i i = 0 := by
  have huv : u ≠ v := by decide
  have h₁ : ¬ (u = i ∧ v = i) := fun h => huv (h.1.trans h.2.symm)
  have h₂ : ¬ (v = i ∧ u = i) := fun h => h₁ ⟨h.2,h.1⟩
  simp [phase, h₁,h₂]

private theorem phase_at_edge : phase u v = 1 := by
  norm_num [phase, Matrix.single_apply]

private theorem phase_support (i j : M) (h : phase i j ≠ 0) :
    (i = u ∧ j = v) ∨ (i = v ∧ j = u) := by
  by_contra hn
  have h1 : ¬ (i = u ∧ j = v) := fun h' => hn (Or.inl h')
  have h2 : ¬ (i = v ∧ j = u) := fun h' => hn (Or.inr h')
  apply h
  simp [phase, eq_comm (a := u), eq_comm (a := v), h1, h2]

private theorem phase_reach (i j : M) (h : graphReach phase i j) :
    i = j ∨ i ∈ ({u,v} : Finset M) ∧ j ∈ ({u,v} : Finset M) := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail k j _ hStep ih =>
    have he := phase_support _ _ hStep.2
    have hEnds : k ∈ ({u,v} : Finset M) ∧ j ∈ ({u,v} : Finset M) := by
      rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
    exact Or.inr ⟨ih.elim (fun e => e ▸ hEnds.1) And.left, hEnds.2⟩

private theorem component_at_edge :
    compSet phase phase_hermitian (compOf phase phase_hermitian u) = {u,v} := by
  ext i
  simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and, compOf_eq_iff]
  constructor
  · intro h
    rcases phase_reach i u h with rfl | he
    · simp
    · exact he.1
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl)
    · exact Relation.ReflTransGen.refl
    · apply Relation.ReflTransGen.single
      refine ⟨by decide,?_⟩
      norm_num [phase, Matrix.single_apply]

private theorem component_at_other (i : M) (hi : i ∉ ({u,v} : Finset M)) :
    compSet phase phase_hermitian (compOf phase phase_hermitian i) = {i} := by
  ext j
  simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and, compOf_eq_iff, Finset.mem_singleton]
  exact ⟨fun h => (phase_reach j i h).resolve_right (fun e => hi e.2), fun h => h ▸
    Relation.ReflTransGen.refl⟩

private theorem phase_components (c : GraphComp phase phase_hermitian) :
    (compSet phase phase_hermitian c).card ≤ 2 ∧
    ((compSet phase phase_hermitian c).card = 2 ↔ c = compOf phase phase_hermitian u) := by
  obtain ⟨i,rfl⟩ := compOf_surjective phase phase_hermitian c
  by_cases hi : i ∈ ({u,v} : Finset M)
  · have hm : i ∈ compSet phase phase_hermitian (compOf phase phase_hermitian u) := by
      rwa [component_at_edge]
    have he : compOf phase phase_hermitian i = compOf phase phase_hermitian u :=
      (Finset.mem_filter.mp hm).2
    rw [he,component_at_edge,Finset.card_pair (by decide : u ≠ v)]
    simp
  · have he : compOf phase phase_hermitian i ≠ compOf phase phase_hermitian u := by
      intro h
      apply hi
      rw [← component_at_edge, ← h]
      simp [compSet]
    rw [component_at_other i hi, Finset.card_singleton]
    simp [he]

private theorem phase_edge_count :
    (Finset.univ.filter (fun j => (compSet phase phase_hermitian j).card = 2)).card = 1 := by
  have he : Finset.univ.filter (fun j => (compSet phase phase_hermitian j).card = 2)
      = {compOf phase phase_hermitian u} := by
    ext j
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using
      (phase_components j).2
  rw [he, Finset.card_singleton]

private theorem source_xstate (a b : ℝ) (c : ℂ) :
    ∀ p q : Path, p ≠ q → ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2) → source a b c p q = 0 := by
  intro p q hpq hn
  have he : ¬ (p.1 = p.2 ∧ q.1 = q.2) := by
    intro h
    obtain ⟨hp,hq⟩ := h
    have hf : p.1 ≠ q.1 := by
      intro e
      exact hpq (Prod.ext e (hp.symm.trans (e.trans hq)))
    exact hn ⟨hf,fun e => hf (hp.trans (e.trans hq.symm))⟩
  simp [source,hpq,he]

open private PreservesMatterLabels matter_diagonal_gate_ppt undoMatterPermutation
  undoMatterPermutation_ppt preservesMatterLabels_mul from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close

private theorem controlled_ppt (ctx : QuantumContext Qubit)
    (hX : ∀ p q : Path, p ≠ q → ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2) → ctx.ω.matrix p q = 0)
    (πA πB : Qubit ≃ Qubit) (F : Path → Mat) (hF : ∀ p, (F p)ᴴ * F p = 1)
    (ρ : Mat) (hρ : ρ.PosSemidef) :
    let W := controlled (πA.prodCongr πB) F
    (Classification.partialTranspose
      (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  let U := controlled (Equiv.refl Path) F
  have hU : Uᴴ * U = 1 := by
    dsimp only [U]
    rw [controlled_adj, controlled_mul]
    simpa [hF] using controlled_one
  have hLab : PreservesMatterLabels U := fun p q i j h => by simp [U,controlled,h]
  apply undoMatterPermutation_ppt (πA := πA) (πB := πB)
  let π := πA.prodCongr πB
  have e : undoMatterPermutation π (controlled π F) = U := by
    ext ⟨p,i⟩ ⟨q,j⟩
    change (if π p = π q then F q i j else 0) = if p = q then F q i j else 0
    by_cases h : p = q
    · simp [h]
    · simp [h,π.injective.ne h]
  change (Classification.partialTranspose
    (partialTraceRight (undoMatterPermutation π (controlled π F) * (ctx.ω.matrix ⊗ₖ ρ) *
      (undoMatterPermutation π (controlled π F))ᴴ))).PosSemidef
  rw [e]
  exact matter_diagonal_gate_ppt ctx hX U hU hLab ρ hρ

private theorem comparison_ppt (a b c : ℝ) (ha : a < 1) (hc : 0 < c)
    (hdiag : ∀ p : Path, c ≤ realWeight a p.1 * realWeight b p.2)
    (W : Gate) (hW : W ∈ alphabet) (ρ : Mat) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (W * (source a b c ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  obtain ⟨d,F,hF,rfl⟩ := hW
  let ctx := comparison a b c ha hc hdiag
  have hX : ∀ p q : Path, p ≠ q → ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2) → ctx.ω.matrix p q = 0 :=
    source_xstate a b c
  cases d
  · exact controlled_ppt ctx hX (Equiv.refl Qubit) (Equiv.refl Qubit) F
      (fun p => (hF.1 p).1) ρ hρ
  · exact controlled_ppt ctx hX bitFlip bitFlip F (fun p => (hF.1 p).1) ρ hρ

private theorem flip_p₀ : flip true p₀ = p₁ := by
  simp [flip, Equiv.swap_apply_left]

private theorem letter_preserves_labels {l : LocalLetter Qubit} (hl : l.toMatrix ∈ alphabet) :
    PreservesMatterLabels l.toMatrix := by
  obtain ⟨d,F,hF,hEq⟩ := hl
  cases d
  · intro p q i j h
    simp [hEq, flip, controlled, h]
  · exfalso
    have hZero : F p₀ = 0 := by
      ext i j
      have e := congrFun (congrFun hEq (p₁,i)) (p₀,j)
      cases l <;> simpa [LocalLetter.toMatrix, controlled, flip_p₀] using e.symm
    have h := congrFun (congrFun (hF.1 p₀).1 u) u
    simp [hZero] at h

private theorem clock_not_local_word (word : List (LocalLetter Qubit))
    (hWord : ∀ l ∈ word, l.toMatrix ∈ alphabet) :
    localCircuit word ≠ sharedTemporalOp (B := Qubit) LA LB := by
  have hW : PreservesMatterLabels (localCircuit word) := by
    induction word with
    | nil =>
        intro p q i j hpq
        exact Matrix.one_apply_ne (fun e => hpq (congrArg Prod.fst e))
    | cons l word ih =>
        exact preservesMatterLabels_mul _ _ (ih (fun r hr => hWord r (List.mem_cons_of_mem _ hr)))
          (letter_preserves_labels (hWord l (List.mem_cons_self ..)))
  have h := hW p₁ p₀ u u (by decide)
  intro e
  rw [e,clock_eq] at h
  simp [controlled, flip_p₀] at h

private def coherentWeight (a b : ℝ) : ℝ := (a * (1-a)) * (b * (1-b))

private theorem coherentWeight_pos (a b : ℝ) (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hb' : b < 1) : 0 < coherentWeight a b :=
  mul_pos (mul_pos ha (sub_pos.mpr ha')) (mul_pos hb (sub_pos.mpr hb'))

private theorem coherentWeight_le (a b : ℝ) (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hb' : b < 1) (p : Path) :
    coherentWeight a b ≤ realWeight a p.1 * realWeight b p.2 := by
  have h (x : ℝ) (hx : 0 < x) (hx' : x < 1) (i : Qubit) :
      x * (1-x) ≤ realWeight x i := by
    fin_cases i
    · simpa [realWeight] using mul_le_of_le_one_right hx.le (by linarith : 1-x ≤ 1)
    · simpa [realWeight] using mul_le_of_le_one_left (by linarith : 0 ≤ 1-x) hx'.le
  have hh (x : ℝ) (hx : 0 < x) (hx' : x < 1) (i : Qubit) : 0 ≤ realWeight x i := by
    fin_cases i
    · simpa [realWeight] using hx.le
    · simpa [realWeight] using sub_nonneg.mpr hx'.le
  exact mul_le_mul (h a ha ha' p.1) (h b hb hb' p.2) (mul_nonneg hb.le (sub_nonneg.mpr hb'.le))
    (hh a ha ha' p.1)

private theorem slice_ratio (a b : ℝ) (c : ℂ) (ha : a < 1)
    (hb : 0 < b) (hc : c ≠ 0) (Y : CMatrix Qubit Qubit) :
    Y ∈ sliceSubspaceA_r3 (source a b c) ↔
      Y 0 0 + ((-a / (1-a) : ℝ) : ℂ) * Y 1 1 = 0 := by
  rw [source_slice a b c ha hb hc Y]
  have hn : (1 - (a : ℂ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ha.ne')
  push_cast
  constructor <;> intro h
  · field_simp
    linear_combination h
  · field_simp at h
    linear_combination h

/-- A cross-order, one-edge context with an active admitted letter on each
site, a one-letter strict terminal and PPT for every admitted unitary.
The source parameters run through tilted and equatorial slices. In this
context the clock itself is admitted, and no local word realizes it. -/
theorem r3_cross_order_active_terminal_witness
    (a b : ℝ) (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1) :
    ∃ (ctx : QuantumContext Qubit) (H : CMatrix (Qubit × Qubit) (Qubit × Qubit)) (hH : H.IsHermitian),
      (∀ i, H i i = 0) ∧ H (0,0) (1,0) ≠ 0 ∧
      (∀ c, (compSet H hH c).card ≤ 2) ∧
      ((Finset.univ.filter (fun c => (compSet H hH c).card = 2)).card = 1) ∧
      (∀ K, InQuantumShadowKernel ctx.ω.matrix ctx.T K ↔
        (∀ i, K i i = 0) ∧ (H * K).trace = 0) ∧
      (∀ Y, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
        Y 0 0 + ((-a / (1-a) : ℝ) : ℂ) * Y 1 1 = 0) ∧
      (∀ Y, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
        Y 0 0 + ((-b / (1-b) : ℝ) : ℂ) * Y 1 1 = 0) ∧
      (∃ g, ¬ HasDiagonalMediatorOrbit g ∧ localLiftA g ∈ ctx.G ∧ localLiftB g ∈ ctx.G ∧
        localCircuit [.siteA g] = ctx.T) ∧
      (∀ W ∈ ctx.G, ∀ ρ : CMatrix (Qubit × Qubit) (Qubit × Qubit), ρ.PosSemidef →
        (Classification.partialTranspose
          (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ))).PosSemidef) ∧
      (∀ word : List (LocalLetter Qubit), (∀ l ∈ word, l.toMatrix ∈ ctx.G) →
        localCircuit word ≠ sharedTemporalOp (B := Qubit) ctx.LA ctx.LB) := by
  let c := coherentWeight a b
  have hc := coherentWeight_pos a b ha ha' hb hb'
  have hd := coherentWeight_le a b ha ha' hb hb'
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  let ctx := comparison a b c ha' hc hd
  refine ⟨ctx,phase,phase_hermitian,phase_diagonal,by simp [phase_at_edge],
    fun j => (phase_components j).1,phase_edge_count, terminal_kernel a b ha' c,
    slice_ratio a b c ha' hb hc',?_,
    ⟨siteControl,local_control_active,member_controlA,member_controlB,by simp [localCircuit,LocalLetter.toMatrix,ctx,comparison]⟩,
    comparison_ppt a b c ha' hc hd,clock_not_local_word⟩
  · intro Y
    change Y ∈ sliceSubspaceA_r3 (swapPathMatrix (source a b c)) ↔ _
    rw [source_swap]
    exact slice_ratio b a c hb' ha hc' Y

private theorem bitFlip_eq_of_ne {i j : Qubit} (h : i ≠ j) : bitFlip i = j := by
  fin_cases i <;> fin_cases j <;> simp_all [Equiv.swap_apply_left,Equiv.swap_apply_right]

private theorem bitFlip_ne (i : Qubit) : i ≠ bitFlip i := by
  fin_cases i <;> decide

private theorem bitFlip_comm (π : Qubit ≃ Qubit) (i : Qubit) :
    bitFlip (π i) = π (bitFlip i) :=
  bitFlip_eq_of_ne (π.injective.ne (bitFlip_ne i))

private theorem flips_comm (πA πB : Qubit ≃ Qubit) (p : Path) :
    flip true ((πA.prodCongr πB) p) = (πA.prodCongr πB) (flip true p) :=
  Prod.ext (bitFlip_comm πA p.1) (bitFlip_comm πB p.2)

/-- The mediator operations on antipodal matter paths are complex conjugates. -/
private def ConjugateProfile (F : Path → Mat) : Prop :=
  (∀ p, (F p)ᴴ * F p = 1 ∧ OnBlocks (F p)) ∧
    ∀ p i j, F (flip true p) i j = star (F p i j)

private theorem conjugate_profile_one : ConjugateProfile fun _ => 1 :=
  ⟨fun _ => ⟨by simp,one_block⟩,fun _ i j => (one_real i j).symm⟩

private theorem conjugate_profile_mul {F G : Path → Mat} (πA πB : Qubit ≃ Qubit)
    (hF : ConjugateProfile F) (hG : ConjugateProfile G) :
    ConjugateProfile fun p => F ((πA.prodCongr πB) p) * G p := by
  let π := πA.prodCongr πB
  refine ⟨fun p => ⟨?_, (hF.1 (π p)).2.mul (hG.1 p).2⟩, fun p i j => ?_⟩
  · change (F (π p) * G p)ᴴ * (F (π p) * G p) = 1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (F (π p))ᴴ,
      (hF.1 (π p)).1, Matrix.one_mul, (hG.1 p).1]
  · change (F (π (flip true p)) * G (flip true p)) i j = star ((F (π p) * G p) i j)
    rw [← flips_comm πA πB p]
    simp only [Matrix.mul_apply, star_sum, star_mul']
    exact Finset.sum_congr rfl fun k _ => by rw [hF.2 (π p) i k,hG.2 p k j]

private theorem conjugate_profile_adj {F : Path → Mat} (πA πB : Qubit ≃ Qubit)
    (hF : ConjugateProfile F) :
    ConjugateProfile fun p => (F ((πA.prodCongr πB) p))ᴴ := by
  refine ⟨fun p => ⟨?_, (hF.1 _).2.adj⟩, fun p i j => ?_⟩
  · rw [Matrix.conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp (hF.1 _).1
  · change star (F ((πA.prodCongr πB) (flip true p)) j i) = star (star (F ((πA.prodCongr πB) p) j i))
    rw [← flips_comm, hF.2]

private def conjugateAlphabet : Set Gate :=
  {W | ∃ (πA πB : Qubit ≃ Qubit) (F : Path → Mat),
    ConjugateProfile F ∧ W = controlled (πA.prodCongr πB) F}

private theorem conjugate_one : (1 : Gate) ∈ conjugateAlphabet :=
  ⟨Equiv.refl _,Equiv.refl _,fun _ => 1,conjugate_profile_one,controlled_one.symm⟩

private theorem conjugate_mul (W V : Gate) (hW : W ∈ conjugateAlphabet)
    (hV : V ∈ conjugateAlphabet) : W * V ∈ conjugateAlphabet := by
  obtain ⟨πA,πB,F,hF,rfl⟩ := hW
  obtain ⟨σA,σB,G,hG,rfl⟩ := hV
  exact ⟨σA.trans πA,σB.trans πB,fun p => F ((σA.prodCongr σB) p) * G p,
    conjugate_profile_mul σA σB hF hG, controlled_mul _ _ _ _⟩

private theorem conjugate_adj (W : Gate) (hW : W ∈ conjugateAlphabet) :
    Wᴴ ∈ conjugateAlphabet := by
  obtain ⟨πA,πB,F,hF,rfl⟩ := hW
  exact ⟨πA.symm,πB.symm,fun p => (F ((πA.symm.prodCongr πB.symm) p))ᴴ,
    conjugate_profile_adj πA.symm πB.symm hF,controlled_adj _ _⟩

private theorem conjugate_unit (W : Gate) (hW : W ∈ conjugateAlphabet) :
    Wᴴ * W = 1 ∧ W * Wᴴ = 1 := by
  obtain ⟨πA,πB,F,hF,rfl⟩ := hW
  suffices h : (controlled (πA.prodCongr πB) F)ᴴ * controlled (πA.prodCongr πB) F = 1 from
    ⟨h,mul_eq_one_comm.mp h⟩
  let π := πA.prodCongr πB
  change (controlled π F)ᴴ * controlled π F = 1
  rw [controlled_adj,controlled_mul,Equiv.self_trans_symm]
  simpa only [Equiv.symm_apply_apply,(hF.1 _).1] using controlled_one

private theorem source_uniform (c : ℂ) (p : Path) :
    source (1/2) (1/2) c p p = 1/4 := by
  rcases p with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> norm_num [source,weight]

private theorem opposite_paths {p q : Path} (hn : p ≠ q) (h : p.1 = p.2 ∧ q.1 = q.2) :
    q = flip true p := by
  have hf : p.1 ≠ q.1 := fun e => hn (Prod.ext e (h.1.symm.trans (e.trans h.2)))
  exact Prod.ext (bitFlip_eq_of_ne hf).symm
    (bitFlip_eq_of_ne (fun e => hf (h.1.trans (e.trans h.2.symm)))).symm

private theorem conjugate_ann (c : ℂ) (W : Gate) (hW : W ∈ conjugateAlphabet)
    (K : Mat) (hK : ∀ i, K i i = 0) (hS : K u v + K v u = 0) :
    partialTraceRight (W * (source (1/2) (1/2) c ⊗ₖ K) * Wᴴ) = 0 ∧
    ∀ i, (compressedEffect (source (1/2) (1/2) c) W i * K).trace = 0 := by
  obtain ⟨πA,πB,F,hF,rfl⟩ := hW
  let π := πA.prodCongr πB
  constructor
  · ext p q
    let p' := π.symm p
    let q' := π.symm q
    have hPQ : π p' = p ∧ π q' = q := ⟨π.apply_symm_apply p,π.apply_symm_apply q⟩
    rw [← hPQ.1, ← hPQ.2]
    change (∑ i, (controlled π F * (source (1/2) (1/2) c ⊗ₖ K) * (controlled π F)ᴴ)
      (π p',i) (π q',i)) = 0
    simp only [sandwich_entry, ← Finset.mul_sum]
    change source (1/2) (1/2) c p' q' * (F p' * K * (F q')ᴴ).trace = 0
    by_cases h : p' = q'
    · rw [← h, Matrix.trace_mul_comm, ← Matrix.mul_assoc, (hF.1 p').1, Matrix.one_mul]
      simp [Matrix.trace,hK]
    · by_cases hE : p'.1 = p'.2 ∧ q'.1 = q'.2
      · rw [opposite_paths h hE]
        have hz (i : M) : (F p' * K * (F (flip true p'))ᴴ) i i = 0 := by
          rw [sandwich_bus_diagonal (hF.1 p').2 (hF.1 (flip true p')).2 K hK i,
            hF.2 p' i u, hF.2 p' i v, star_star, star_star]
          linear_combination (F p' i u * F p' i v) * hS
        simp [Matrix.trace,hz]
      · simp [source,h,hE]
  · intro i
    rw [compressedEffect_trace_eq_diag_sum]
    let Z := controlled π F * (source (1/2) (1/2) c ⊗ₖ K) * (controlled π F)ᴴ
    change (∑ p : Path, Z (p,i) (p,i)) = 0
    rw [← Equiv.sum_comp π (fun p => Z (p,i) (p,i))]
    simp only [Z, sandwich_entry, source_uniform, ← Finset.mul_sum]
    let f (p : Path) := (F p * K * (F p)ᴴ) i i
    have he (p : Path) : f (flip true p) = -f p := by
      change (F (flip true p) * K * (F (flip true p))ᴴ) i i = -((F p * K * (F p)ᴴ) i i)
      rw [sandwich_bus_diagonal (hF.1 (flip true p)).2 (hF.1 (flip true p)).2 K hK i,
        sandwich_bus_diagonal (hF.1 p).2 (hF.1 p).2 K hK i, hF.2 p i u, hF.2 p i v,
        star_star, star_star]
      linear_combination (F p i u * star (F p i v) + F p i v * star (F p i u)) * hS
    have hs : (∑ p, f p) = -(∑ p, f p) := calc
      (∑ p, f p) = ∑ p, f (flip true p) := (Equiv.sum_comp (flip true) f).symm
      _ = _ := by simp [he,Finset.sum_neg_distrib]
    have h0 : (∑ p, f p) = 0 := by linear_combination (1/2 : ℂ) * hs
    change (1/4 : ℂ) * (∑ p, f p) = 0
    rw [h0,mul_zero]

private def clockBus (z : ℂ) (x : Qubit) : Mat :=
  Matrix.diagonal (fun i : M => if i.1 = 0 then 1 else if x = 0 then z else star z)

private theorem clockBus_unit (z : ℂ) (hz : star z * z = 1) (x : Qubit) :
    (clockBus z x)ᴴ * clockBus z x = 1 := by
  let d (i : M) := if i.1 = 0 then (1 : ℂ) else if x = 0 then z else star z
  change (Matrix.diagonal d)ᴴ * Matrix.diagonal d = _
  rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
  have he (i : M) : star (d i) * d i = 1 := by
    by_cases hi : i.1 = 0
    · simp [d,hi]
    · by_cases hx : x = 0
      · simpa only [d,hi,hx,if_false,if_true] using hz
      · simpa only [d,hi,hx,if_false,star_star] using (mul_comm z (star z)).trans hz
  exact (congrArg Matrix.diagonal (funext he)).trans Matrix.diagonal_one

private theorem clockBus_block (z : ℂ) (x : Qubit) : OnBlocks (clockBus z x) :=
  fun _ _ hij _ => Matrix.diagonal_apply_ne _ hij

private theorem clockBus_flip (z : ℂ) (x : Qubit) (i j : M) :
    clockBus z (bitFlip x) i j = star (clockBus z x i j) := by
  by_cases h : i = j
  · subst j
    fin_cases x <;> by_cases hi : i.1 = 0 <;>
      simp [clockBus, hi, Equiv.swap_apply_left, Equiv.swap_apply_right]
  · simp [clockBus,Matrix.diagonal_apply_ne _ h]

private def localClock (L : Qubit → CMatrix Qubit Qubit) :
    CMatrix (Qubit × M) (Qubit × M) :=
  fun i j => if i.2 = j.2 then L i.2.1 i.1 j.1 else 0

private theorem localClock_entry (z : ℂ) (L : Qubit → CMatrix Qubit Qubit)
    (hL : L 0 = pauliX ∧ L 1 = !![0, star z; z, 0]) (a b : Qubit) (i j : M) :
    localClock L (a,i) (b,j) = if a = bitFlip b then clockBus z b i j else 0 := by
  by_cases h : i = j
  · subst j
    rcases i with ⟨k,l⟩
    fin_cases a <;> fin_cases b <;> fin_cases k <;>
      simp [localClock,clockBus,hL.1,hL.2,pauliX,Equiv.swap_apply_left,Equiv.swap_apply_right]
  · simp [localClock,clockBus,h]

private theorem localClockA_form : localLiftA (localClock LA) =
    controlled (bitFlip.prodCongr (Equiv.refl Qubit)) (fun p => clockBus Complex.I p.1) := by
  ext ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
  rw [HeadlineShadowGQFTExclusion.localLiftA_apply,localClock_entry _ _ clock_A_form]
  by_cases h₁ : a = bitFlip c <;> by_cases h₂ : b = d <;>
    simp [controlled,h₁,h₂]

private theorem localClockB_form : localLiftB (localClock LB) =
    controlled ((Equiv.refl Qubit).prodCongr bitFlip) (fun p => clockBus (-Complex.I) p.2) := by
  ext ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
  rw [HeadlineShadowGQFTExclusion.localLiftB_apply,localClock_entry _ _ clock_B_form]
  by_cases h₁ : a = c <;> by_cases h₂ : b = bitFlip d <;>
    simp [controlled,h₁,h₂]

private theorem localClockA_admitted : localLiftA (localClock LA) ∈ conjugateAlphabet := by
  refine ⟨bitFlip,Equiv.refl Qubit,fun p => clockBus Complex.I p.1,
    ⟨fun p => ⟨clockBus_unit _ (clock_y_form _ (Or.inl rfl)).1 p.1,clockBus_block _ _⟩,
      fun p => clockBus_flip _ p.1⟩,localClockA_form⟩

private theorem localClockB_admitted : localLiftB (localClock LB) ∈ conjugateAlphabet := by
  refine ⟨Equiv.refl Qubit,bitFlip,fun p => clockBus (-Complex.I) p.2,
    ⟨fun p => ⟨clockBus_unit _ (clock_y_form _ (Or.inr rfl)).1 p.2,clockBus_block _ _⟩,
      fun p => clockBus_flip _ p.2⟩,localClockB_form⟩

private theorem clockBus_join (p : Path) :
    clockBus Complex.I p.1 * clockBus (-Complex.I) p.2 = if p.1 = p.2 then 1 else sign := by
  rcases p with ⟨a,b⟩
  rw [clockBus,clockBus,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    fin_cases a <;> fin_cases b <;> by_cases hi : i.1 = 0 <;>
      norm_num [sign,Matrix.one_apply,hi,Complex.I_mul_I]
  · fin_cases a <;> fin_cases b <;>
      simp [sign,h]

private theorem clock_two_letters :
    localCircuit [.siteB (localClock LB),.siteA (localClock LA)] =
      sharedTemporalOp (B := Qubit) LA LB := by
  simp only [localCircuit,LocalLetter.toMatrix,Matrix.one_mul]
  rw [localClockA_form,localClockB_form,controlled_mul,clock_eq]
  exact congrArg (controlled (flip true)) (funext clockBus_join)

private def equatorialGate : CMatrix (Qubit × M) (Qubit × M) :=
  (1 : CMatrix Qubit Qubit) ⊗ₖ reflection

private theorem equatorialGate_form : localLiftA equatorialGate =
    controlled (Equiv.refl Path) (fun _ => reflection) := by
  ext ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
  by_cases h₁ : a = c <;> by_cases h₂ : b = d <;>
    simp [equatorialGate,controlled,Matrix.kroneckerMap_apply,h₁,h₂]

private theorem equatorialGate_admitted : localLiftA equatorialGate ∈ conjugateAlphabet :=
  ⟨Equiv.refl Qubit,Equiv.refl Qubit,fun _ => reflection,
    ⟨fun _ => ⟨by rw [reflection_adj,reflection_sq],reflection_block⟩,
      fun _ i j => (reflection_real i j).symm⟩,equatorialGate_form⟩

private theorem equatorial_effect (c : ℂ) (K : Mat) (i : M) :
    (compressedEffect (source (1/2) (1/2) c) (localLiftA equatorialGate) i * K).trace =
      (reflection * K * reflection) i i := by
  rw [compressedEffect_trace_eq_diag_sum,equatorialGate_form]
  have H (p : Path) := sandwich_entry (Equiv.refl Path) (fun _ => reflection)
    (source (1/2) (1/2) c) K p p i i
  simp only [Equiv.refl_apply] at H
  rw [Finset.sum_congr rfl (fun p _ => H p)]
  simp only [source_uniform,reflection_adj,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin,nsmul_eq_mul]
  ring

private theorem equatorial_kernel (c : ℂ) (K : Mat) :
    InQuantumShadowKernel (source (1/2) (1/2) c) (localLiftA equatorialGate) K ↔
      (∀ i, K i i = 0) ∧ (phase * K).trace = 0 := by
  have he : InQuantumShadowKernel (source (1/2) (1/2) c) (localLiftA equatorialGate) K ↔
      InQuantumShadowKernel (source 0 0 0) (localLiftA siteControl) K := by
    simp only [InQuantumShadowKernel,equatorial_effect,terminal_effect,Complex.ofReal_zero,
      zero_mul,sub_zero,one_mul,zero_add]
  exact he.trans (terminal_kernel 0 0 (by norm_num) 0 K)

private abbrev equatorialWeight : ℝ := coherentWeight (1/2) (1/2)

private theorem equatorialWeight_pos : 0 < equatorialWeight :=
  coherentWeight_pos _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private def equatorialComparison : QuantumContext Qubit :=
  let ctx := comparison (1/2) (1/2) equatorialWeight (by norm_num) equatorialWeight_pos
    (coherentWeight_le _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  {ctx with
    G := conjugateAlphabet
    hG_unit := conjugate_unit
    hG_one := conjugate_one
    hG_mul := fun W hW V hV => conjugate_mul W V hW hV
    hG_adj := conjugate_adj
    hD_mem := by
      change sharedTemporalOp LA LB ∈ conjugateAlphabet
      rw [← clock_two_letters]
      simpa only [localCircuit,LocalLetter.toMatrix,Matrix.one_mul] using
        conjugate_mul _ _ localClockA_admitted localClockB_admitted
    T := localLiftA equatorialGate
    hT_mem := equatorialGate_admitted
    hAnn := fun W hW K hK => by
      obtain ⟨hD,hP⟩ := (equatorial_kernel equatorialWeight K).mp hK
      exact conjugate_ann equatorialWeight W hW K hD (phase_test K ▸ hP) }

private theorem equatorial_slice (Y : CMatrix Qubit Qubit) :
    Y ∈ sliceSubspaceA_r3 (source (1/2) (1/2) equatorialWeight) ↔ Y 0 0 = Y 1 1 := by
  have hn : (equatorialWeight : ℂ) ≠ 0 := by exact_mod_cast equatorialWeight_pos.ne'
  rw [source_slice _ _ _ (by norm_num) (by norm_num) hn]
  norm_num

set_option maxHeartbeats 3000000 in
private theorem equatorial_active_letter :
    ∃ g, ¬ HasDiagonalMediatorOrbit g ∧ localLiftA g ∈ equatorialComparison.G := by
  let R := equatorialGate
  let S := localClock LA
  let X := pauliX ⊗ₖ (1 : Mat)
  refine ⟨R * S * R, ?_, ?_⟩
  · have hR : Rᴴ = R := by
      simp [R,equatorialGate,Matrix.conjTranspose_kronecker,reflection_adj]
    have hRX : R * X * R = X := by
      simp only [R,X,equatorialGate,← Matrix.mul_kronecker_mul,Matrix.one_mul,
        Matrix.mul_one,reflection_sq]
    have hSX : Sᴴ * X * S = pauliX ⊗ₖ sign := by
      ext ⟨a,⟨i,k⟩⟩ ⟨b,⟨j,l⟩⟩
      fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
        fin_cases k <;> fin_cases l <;>
        norm_num [S,X,localClock,LA,pauliX,pauliY,sign,Matrix.mul_apply,
          Matrix.conjTranspose_apply,Matrix.kroneckerMap_apply,Matrix.one_apply,
          Fintype.sum_prod_type,Fin.sum_univ_two,Complex.I_mul_I]
    have he : (R * S * R)ᴴ * X * (R * S * R) = pauliX ⊗ₖ (reflection * sign * reflection) := by
      calc
        _ = R * (Sᴴ * (R * X * R) * S) * R := by
          simp only [Matrix.conjTranspose_mul,hR,Matrix.mul_assoc]
        _ = _ := by
          rw [hRX,hSX]
          simp only [R,equatorialGate,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
    intro h
    have hz := h pauliX 0 1 u v (by decide)
    change ((R * S * R)ᴴ * X * (R * S * R)) (0,u) (1,v) = 0 at hz
    rw [he] at hz
    norm_num [pauliX,Matrix.kroneckerMap_apply,sign,Matrix.mul_apply,reflection,
      Fintype.sum_prod_type,Fin.sum_univ_two] at hz
  · change localLiftA (R * S * R) ∈ conjugateAlphabet
    simp only [← HeadlineShadowGQFTExclusion.localLiftA_mul]
    exact conjugate_mul _ _ (conjugate_mul _ _ equatorialGate_admitted localClockA_admitted)
      equatorialGate_admitted

/-- Equatorial slices admit a full-rank cross-order one-edge terminal even
when the shared clock is itself a legal local word. The conjugation
invariant proves PPT for the entire admitted group. -/
theorem r3_equatorial_equatorial_local_clock_terminal_witness :
    ∃ (ctx : QuantumContext Qubit) (H : CMatrix (Qubit × Qubit) (Qubit × Qubit)) (hH : H.IsHermitian),
      (∀ i, H i i = 0) ∧ H (0,0) (1,0) ≠ 0 ∧
      (∀ c, (compSet H hH c).card ≤ 2) ∧
      ((Finset.univ.filter (fun c => (compSet H hH c).card = 2)).card = 1) ∧
      (∀ K, InQuantumShadowKernel ctx.ω.matrix ctx.T K ↔
        (∀ i, K i i = 0) ∧ (H * K).trace = 0) ∧
      (∀ Y, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔ Y 0 0 = Y 1 1) ∧
      (∀ Y, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔ Y 0 0 = Y 1 1) ∧
      (∃ word : List (LocalLetter Qubit), (∀ l ∈ word, l.toMatrix ∈ ctx.G) ∧ localCircuit word = ctx.T) ∧
      (∃ word : List (LocalLetter Qubit), (∀ l ∈ word, l.toMatrix ∈ ctx.G) ∧
        localCircuit word = sharedTemporalOp (B := Qubit) ctx.LA ctx.LB) ∧
      (∃ g, ¬ HasDiagonalMediatorOrbit g ∧ localLiftA g ∈ ctx.G) ∧
      (∀ W ∈ ctx.G, ∀ ρ : CMatrix (Qubit × Qubit) (Qubit × Qubit), ρ.PosSemidef →
        (Classification.partialTranspose
          (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ))).PosSemidef) := by
  refine ⟨equatorialComparison,phase,phase_hermitian,phase_diagonal,by simp [phase_at_edge],
    fun j => (phase_components j).1,phase_edge_count,equatorial_kernel equatorialWeight,equatorial_slice,?_,?_,?_,equatorial_active_letter,?_⟩
  · intro Y
    change Y ∈ sliceSubspaceA_r3 (swapPathMatrix (source (1/2) (1/2) equatorialWeight)) ↔ _
    rw [source_swap]
    exact equatorial_slice Y
  · refine ⟨[.siteA equatorialGate],?_,by simp [localCircuit,LocalLetter.toMatrix,equatorialComparison]⟩
    intro l hl
    have h : l = .siteA equatorialGate := by simpa only [List.mem_singleton] using hl
    subst l
    exact equatorialGate_admitted
  · refine ⟨[.siteB (localClock LB),.siteA (localClock LA)],?_,clock_two_letters⟩
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact localClockB_admitted
    · exact localClockA_admitted
  · intro W hW ρ hρ
    change W ∈ conjugateAlphabet at hW
    obtain ⟨πA,πB,F,hF,rfl⟩ := hW
    exact controlled_ppt equatorialComparison (source_xstate _ _ _) πA πB F (fun p => (hF.1 p).1) ρ hρ


section SpectatorWitness

private def SeparatesSpectator (W : Gate) : Prop :=
  ∀ (p q : Path) (i j : M), ¬ (i = t ↔ j = t) → W (p,i) (q,j) = 0

private def spectatorBlock (W : Gate) : CMatrix Path Path := fun p q => W (p,t) (q,t)

private def replaceSpectator (W : Gate) (S : CMatrix Path Path) : Gate :=
  fun i j => if i.2 = t ∧ j.2 = t then S i.1 j.1 else W i j

private theorem alphabet_separates (W : Gate) (hW : W ∈ alphabet) : SeparatesSpectator W := by
  obtain ⟨d,F,hF,rfl⟩ := hW
  intro p q i j h
  have hij : i ≠ j := fun e => h (e ▸ Iff.rfl)
  have hn : ¬ (i.2 = 0 ∧ j.2 = 0) := by
    rintro ⟨hi,hj⟩
    exact h ⟨fun e => by simp [e] at hi, fun e => by simp [e] at hj⟩
  simp [controlled, (hF.1 q).2.1 i j hij hn]

private theorem separates_adj (W : Gate) (hW : SeparatesSpectator W) :
    SeparatesSpectator Wᴴ := by
  intro p q i j h
  simp [Matrix.conjTranspose_apply, hW q p j i (fun e => h e.symm)]

private theorem replace_separates (W : Gate) (hW : SeparatesSpectator W)
    (S : CMatrix Path Path) : SeparatesSpectator (replaceSpectator W S) := by
  intro p q i j h
  have hn : ¬ (i = t ∧ j = t) := fun e => h (iff_of_true e.1 e.2)
  simp [replaceSpectator,hn,hW p q i j h]

private theorem replace_adj (W : Gate) (S : CMatrix Path Path) :
    (replaceSpectator W S)ᴴ = replaceSpectator Wᴴ Sᴴ := by
  ext ⟨p,i⟩ ⟨q,j⟩
  by_cases hi : i = t <;> by_cases hj : j = t <;>
    simp [replaceSpectator,Matrix.conjTranspose_apply,hi,hj]

private theorem replace_mul (W V : Gate) (hW : SeparatesSpectator W) (hV : SeparatesSpectator V)
    (S U : CMatrix Path Path) :
    replaceSpectator W S * replaceSpectator V U = replaceSpectator (W * V) (S * U) := by
  ext ⟨p,i⟩ ⟨q,j⟩
  simp only [replaceSpectator, Matrix.mul_apply,
    Fintype.sum_prod_type (f := fun v : Whole M => _)]
  by_cases hi : i = t <;> by_cases hj : j = t
  · subst i; subst j
    simp only [true_and, and_true, if_true]
    exact Finset.sum_congr rfl fun a _ => by
      rw [Finset.sum_eq_single t]
      · simp
      · intro k _ hk
        simp [hk, hW p a t k (by simp [hk])]
      · simp
  · simp only [hi,hj,true_and,and_false,if_false]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = t
    · simp [hk,hV a q t j (by simp [hj])]
    · simp [hk]
  · simp only [hi,hj,false_and,and_true,if_false]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = t
    · simp [hk,hW p a i t (by simp [hi])]
    · simp [hk]
  · simp [hi,hj]

private theorem replace_base (W : Gate) : replaceSpectator W (spectatorBlock W) = W := by
  ext ⟨p,i⟩ ⟨q,j⟩
  by_cases h : i = t ∧ j = t
  · obtain ⟨rfl,rfl⟩ := h
    simp [replaceSpectator,spectatorBlock]
  · simp [replaceSpectator,h]

private theorem replace_one : replaceSpectator 1 1 = 1 := by
  have h : spectatorBlock (1 : Gate) = 1 := by
    ext p q
    simp [spectatorBlock,Matrix.one_apply]
  simpa only [h] using replace_base (1 : Gate)

private theorem spectator_unit (W : Gate) (hW : SeparatesSpectator W) (hU : Wᴴ * W = 1) :
    (spectatorBlock W)ᴴ * spectatorBlock W = 1 := by
  have h := replace_mul Wᴴ W (separates_adj W hW) hW (spectatorBlock W)ᴴ (spectatorBlock W)
  rw [← replace_adj, replace_base, hU] at h
  ext p q
  simpa [replaceSpectator, Matrix.one_apply] using congrFun (congrFun h.symm (p,t)) (q,t)

private def spectatorAlphabet : Set Gate :=
  {W | ∃ (V : Gate) (S : CMatrix Path Path), V ∈ alphabet ∧ Sᴴ * S = 1 ∧
    W = replaceSpectator V S}

private theorem spectatorAlphabet_of_alphabet (W : Gate) (hW : W ∈ alphabet) :
    W ∈ spectatorAlphabet :=
  ⟨W,spectatorBlock W,hW,spectator_unit W (alphabet_separates W hW) (alphabet_unit W hW).1,
    (replace_base W).symm⟩

private theorem spectatorAlphabet_unit (W : Gate) (hW : W ∈ spectatorAlphabet) :
    Wᴴ * W = 1 ∧ W * Wᴴ = 1 := by
  obtain ⟨V,S,hV,hS,rfl⟩ := hW
  have hSep := alphabet_separates V hV
  have h : (replaceSpectator V S)ᴴ * replaceSpectator V S = 1 := by
    rw [replace_adj,replace_mul _ _ (separates_adj V hSep) hSep,(alphabet_unit V hV).1,hS,
      replace_one]
  exact ⟨h,mul_eq_one_comm.mp h⟩

private theorem spectatorAlphabet_mul (W V : Gate) (hW : W ∈ spectatorAlphabet)
    (hV : V ∈ spectatorAlphabet) : W * V ∈ spectatorAlphabet := by
  obtain ⟨A,S,hA,hS,rfl⟩ := hW
  obtain ⟨D,U,hD,hU,rfl⟩ := hV
  refine ⟨A * D,S * U,alphabet_mul _ _ hA hD,?_,
    replace_mul _ _ (alphabet_separates _ hA) (alphabet_separates _ hD) _ _⟩
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Sᴴ S,hS,Matrix.one_mul,hU]

private theorem spectatorAlphabet_adj (W : Gate) (hW : W ∈ spectatorAlphabet) :
    Wᴴ ∈ spectatorAlphabet := by
  obtain ⟨V,S,hV,hS,rfl⟩ := hW
  exact ⟨Vᴴ,Sᴴ,alphabet_adj _ hV,by simpa using mul_eq_one_comm.mp hS,replace_adj _ _⟩

private theorem spectator_sandwich (W : Gate)
    (ω : CMatrix Path Path) (K : Mat) (p q : Path) (i : M) :
    (W * (ω ⊗ₖ K) * Wᴴ) (p,i) (q,i) =
      ∑ b : Path, ∑ k : M, ∑ a : Path, ∑ j : M,
        (W (p,i) (a,j) * (ω a b * K j k)) * star (W (q,i) (b,k)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type (f := fun v : Whole M => _), Finset.sum_mul]

private theorem replace_sandwich (W : Gate) (hW : SeparatesSpectator W)
    (S : CMatrix Path Path) (ω : CMatrix Path Path) (K : Mat) (p q : Path) (i : M) :
    let V := replaceSpectator W S
    (V * (ω ⊗ₖ K) * Vᴴ) (p,i) (q,i) =
      if i = t then (S * ω * Sᴴ) p q * K t t else (W * (ω ⊗ₖ K) * Wᴴ) (p,i) (q,i) := by
  dsimp only
  by_cases hi : i = t
  · subst i
    rw [if_pos rfl,spectator_sandwich]
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single t]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single t]
      · simp [replaceSpectator]
        ring
      · intro j _ hj
        simp [(replace_separates _ hW S) p a t j (by simp [hj])]
      · simp
    · intro k _ hk
      simp [(replace_separates _ hW S) q b t k (by simp [hk])]
    · simp
  · rw [if_neg hi,spectator_sandwich (replaceSpectator W S),spectator_sandwich W]
    simp only [replaceSpectator,hi,false_and,if_false]

private theorem replace_readouts (W : Gate) (hW : SeparatesSpectator W)
    (S : CMatrix Path Path) (ω : CMatrix Path Path) (K : Mat) (hK : K t t = 0) :
    let V := replaceSpectator W S
    partialTraceRight (V * (ω ⊗ₖ K) * Vᴴ) =
        partialTraceRight (W * (ω ⊗ₖ K) * Wᴴ) ∧
      ∀ i, (compressedEffect ω V i * K).trace = (compressedEffect ω W i * K).trace := by
  have hc (p q : Path) (i : M) :
      (replaceSpectator W S * (ω ⊗ₖ K) * (replaceSpectator W S)ᴴ) (p,i) (q,i) =
        (W * (ω ⊗ₖ K) * Wᴴ) (p,i) (q,i) := by
    have e := replace_sandwich W hW (spectatorBlock W) ω K p q i
    rw [replace_base] at e
    rw [replace_sandwich W hW,e]
    by_cases hi : i = t <;> simp [hi,hK]
  refine ⟨?_,?_⟩
  · ext p q
    exact Finset.sum_congr rfl fun i _ => hc p q i
  · intro i
    rw [compressedEffect_trace_eq_diag_sum,compressedEffect_trace_eq_diag_sum]
    exact Finset.sum_congr rfl fun p _ => hc p p i


private def matterReflection : CMatrix Qubit Qubit :=
  !![(3/5 : ℂ),4/5;4/5,-(3/5)]

private theorem matterReflection_unit : matterReflectionᴴ * matterReflection = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [matterReflection,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,
      Complex.star_def,Matrix.one_apply] <;>
    simp only [Complex.conj_ofNat] <;> norm_num

private abbrev spectatorMatter : CMatrix Path Path :=
  matterReflection ⊗ₖ (1 : CMatrix Qubit Qubit)

private theorem spectatorMatter_unit : spectatorMatterᴴ * spectatorMatter = 1 := by
  simp [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,matterReflection_unit]

private def spectatorPulse : CMatrix (Qubit × M) (Qubit × M) := fun i j =>
  if i.2 = t ∧ j.2 = t then matterReflection i.1 j.1 else (1 : CMatrix (Qubit × M) (Qubit × M)) i j

private theorem spectatorPulse_form :
    localLiftA spectatorPulse = replaceSpectator 1 spectatorMatter := by
  ext ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
  by_cases h : i = t ∧ j = t <;> by_cases hb : b = d <;>
    simp [HeadlineShadowGQFTExclusion.localLiftA_apply,spectatorPulse,replaceSpectator,h,
      hb,Matrix.kroneckerMap_apply,Matrix.one_apply,Prod.ext_iff]

private def pairControl : Gate := localLiftB siteControl * localLiftA siteControl

private def parityControl (p : Path) : Mat := if p.1 = p.2 then 1 else reflection

private theorem pairControl_form : pairControl = controlled (Equiv.refl Path) parityControl := by
  rw [pairControl,lift_controlA,lift_controlB,controlled_mul]
  congr 1
  funext ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> simp [controlA,controlB,parityControl,reflection_sq]

private theorem pairControl_mem : pairControl ∈ alphabet :=
  alphabet_mul _ _ member_controlB member_controlA

private theorem pairControl_spectator : spectatorBlock pairControl = 1 := by
  ext p q
  by_cases h : p = q
  · subst q
    by_cases e : p.1 = p.2 <;>
      simp [spectatorBlock,pairControl_form,controlled,parityControl,e,reflection]
  · simp [spectatorBlock,pairControl_form,controlled,h]

private def spectatorWord : List (LocalLetter Qubit) :=
  [.siteA siteControl,.siteB siteControl,.siteA spectatorPulse]

private theorem spectatorWord_form :
    localCircuit spectatorWord = replaceSpectator pairControl spectatorMatter := by
  simp only [spectatorWord,localCircuit,LocalLetter.toMatrix,Matrix.one_mul,spectatorPulse_form]
  rw [Matrix.mul_assoc]
  change replaceSpectator 1 spectatorMatter * pairControl = _
  conv_lhs =>
    arg 2
    rw [← replace_base pairControl,pairControl_spectator]
  rw [replace_mul _ _ (alphabet_separates _ alphabet_one)
    (alphabet_separates _ pairControl_mem),Matrix.one_mul,Matrix.mul_one]

private theorem spectatorWord_mem : ∀ l ∈ spectatorWord, l.toMatrix ∈ spectatorAlphabet := by
  intro l hl
  simp only [spectatorWord,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact spectatorAlphabet_of_alphabet _ member_controlA
  · exact spectatorAlphabet_of_alphabet _ member_controlB
  · exact ⟨1,spectatorMatter,alphabet_one,spectatorMatter_unit,spectatorPulse_form⟩

private theorem replace_population (W : Gate) (hW : SeparatesSpectator W) (hUnit : Wᴴ * W = 1)
    (S : CMatrix Path Path) (hS : Sᴴ * S = 1) (ω : CMatrix Path Path) (K : Mat) (i : M) :
    (compressedEffect ω (replaceSpectator W S) i * K).trace =
      (compressedEffect ω W i * K).trace := by
  have hU := spectator_unit W hW hUnit
  -- Both terms retain the original populations away from the spectator.
  simp only [compressedEffect_trace_eq_diag_sum]
  by_cases hi : i = t
  · subst i
    have hBlock (U : CMatrix Path Path) (hU : Uᴴ * U = 1) :
        ∑ p : Path, (replaceSpectator W U * (ω ⊗ₖ K) *
          (replaceSpectator W U)ᴴ) (p,t) (p,t) = ω.trace * K t t := by
      simp only [replace_sandwich W hW,if_true,← Finset.sum_mul]
      congr 1
      change (U * ω * Uᴴ).trace = ω.trace
      rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,hU,Matrix.one_mul]
    rw [hBlock S hS]
    conv_rhs =>
      rw [← replace_base W]
    exact (hBlock (spectatorBlock W) hU).symm
  · exact Finset.sum_congr rfl fun p _ => by rw [replace_sandwich W hW,if_neg hi]

private theorem pairControl_effect (K : Mat) (i : M) :
    (compressedEffect (source (1/3) (1/4) ((1/32 : ℝ) : ℂ)) pairControl i * K).trace =
      (compressedEffect (source (7/12) 0 0) (localLiftA siteControl) i * K).trace := by
  rw [terminal_effect,compressedEffect_trace_eq_diag_sum,pairControl_form]
  have he (p : Path) := sandwich_entry (Equiv.refl Path) parityControl
    (source (1/3) (1/4) ((1/32 : ℝ) : ℂ)) K p p i i
  simp only [Equiv.refl_apply] at he
  simp only [he,source,if_true,parityControl,weight,
    Fintype.sum_prod_type,Fin.sum_univ_two,zero_ne_one,one_ne_zero,if_false,
    Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one,reflection_adj]
  push_cast
  ring

private theorem spectator_kernel (K : Mat) :
    InQuantumShadowKernel (source (1/3) (1/4) ((1/32 : ℝ) : ℂ)) (localCircuit spectatorWord) K ↔
      (∀ i, K i i = 0) ∧ (phase * K).trace = 0 := by
  have hK :
      InQuantumShadowKernel (source (1/3) (1/4) ((1/32 : ℝ) : ℂ)) (localCircuit spectatorWord) K ↔
        InQuantumShadowKernel (source (7/12) 0 0) (localLiftA siteControl) K := by
    simp only [spectatorWord_form,InQuantumShadowKernel,
      replace_population pairControl (alphabet_separates _ pairControl_mem)
        (alphabet_unit _ pairControl_mem).1 _ spectatorMatter_unit,
      pairControl_effect]
  exact hK.trans (terminal_kernel _ _ (by norm_num) _ K)

set_option maxHeartbeats 2200000 in
private def spectatorComparison : QuantumContext Qubit :=
  let ctx := comparison (1/3) (1/4) (1/32) (by norm_num) (by norm_num)
    (by rintro ⟨a,b⟩; fin_cases a <;> fin_cases b <;> norm_num [realWeight])
  {ctx with
    G := spectatorAlphabet
    hG_unit := spectatorAlphabet_unit
    hG_one := spectatorAlphabet_of_alphabet _ alphabet_one
    hG_mul := fun W hW V hV => spectatorAlphabet_mul W V hW hV
    hG_adj := spectatorAlphabet_adj
    hD_mem := spectatorAlphabet_of_alphabet _ clock_member
    T := localCircuit spectatorWord
    hT_mem := by
      rw [spectatorWord_form]
      exact ⟨_,_,pairControl_mem,spectatorMatter_unit,rfl⟩
    hAnn := fun W hW K hK => by
      obtain ⟨V,S,hV,_,rfl⟩ := hW
      change InQuantumShadowKernel (source (1/3) (1/4) ((1/32 : ℝ) : ℂ))
        (localCircuit spectatorWord) K at hK
      obtain ⟨hDiag,hPhase⟩ := (spectator_kernel K).mp hK
      have hEq := replace_readouts V (alphabet_separates _ hV) S
        (source (1/3) (1/4) ((1/32 : ℝ) : ℂ)) K (hDiag t)
      have hAnn := alphabet_ann (1/3) (1/4) ((1/32 : ℝ) : ℂ) V hV K hDiag (phase_test K ▸ hPhase)
      exact ⟨hEq.1.trans hAnn.1,fun i => (hEq.2 i).trans (hAnn.2 i)⟩ }

set_option maxHeartbeats 2200000 in
private def spectatorMatching : TiltedMatchingContext spectatorComparison where
  H := phase
  hermitian := phase_hermitian
  diagonal_zero := phase_diagonal
  nonzero := by
    intro h
    have e := congrFun (congrFun h u) v
    change phase u v = 0 at e
    rw [phase_at_edge] at e
    exact one_ne_zero e
  kernel := spectator_kernel
  small := fun j => (phase_components j).1
  lamA := -1/2
  lamB := -1/3
  hloA := by norm_num
  hhiA := by norm_num
  hloB := by norm_num
  hhiB := by norm_num
  sliceA := fun Y => by
    change Y ∈ sliceSubspaceA_r3 (source (1/3) (1/4) ((1/32 : ℝ) : ℂ)) ↔ _
    simpa only [show (-(1/3 : ℝ) / (1-1/3)) = -1/2 by norm_num] using
      (slice_ratio (1/3) (1/4) ((1/32 : ℝ) : ℂ) (by norm_num) (by norm_num) (by norm_num) Y)
  sliceB := fun Y => by
    change Y ∈ sliceSubspaceA_r3 (swapPathMatrix (source (1/3) (1/4) ((1/32 : ℝ) : ℂ))) ↔ _
    rw [source_swap]
    simpa only [show (-(1/4 : ℝ) / (1-1/4)) = -1/3 by norm_num] using
      (slice_ratio (1/4) (1/3) ((1/32 : ℝ) : ℂ) (by norm_num) (by norm_num) (by norm_num) Y)


open HeadlineShadowGQuantumB2R3G16AndLe2
open private pureB wholeSupportProj_diag from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2

private theorem factor_route_minor (word : List (LocalLetter Qubit))
    (C : Finset M) (hu : u ∈ C) (hv : v ∈ C) (h : SiteBFactorRoute word C) :
    let T := localCircuit word
    T ((0,0),u) ((0,0),u) * T ((0,1),u) ((0,1),v) =
      T ((0,1),u) ((0,1),u) * T ((0,0),u) ((0,0),v) := by
  obtain ⟨V,U,he⟩ := r3_siteB_factor_route_circuit word C h
  have hentry (b : Qubit) (i : M) (hi : i ∈ C) :
      localCircuit word ((0,b),u) ((0,b),i) = V b b * U (0,u) (0,i) := by
    have e := congrFun (congrFun he ((0,b),u)) ((0,b),i)
    rw [wholeSupportProj_diag,Matrix.mul_diagonal] at e
    simp only [hi,if_true,mul_one] at e
    rw [e]
    simp [pureB,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,
      Matrix.one_apply,ite_mul,mul_ite]
  dsimp only
  rw [hentry 0 u hu,hentry 1 v hv,hentry 1 u hu,hentry 0 v hv]
  ring

private theorem spectator_not_factor :
    ¬ SiteBFactorRoute spectatorWord ({u,v} : Finset M) ∧
      ¬ SiteBFactorRoute (spectatorWord.map LocalLetter.swap) ({u,v} : Finset M) := by
  have hu : u ∈ ({u,v} : Finset M) := by simp
  have hv : v ∈ ({u,v} : Finset M) := by simp
  constructor
  · intro h
    have e := factor_route_minor _ _ hu hv h
    dsimp only at e
    rw [spectatorWord_form] at e
    norm_num [replaceSpectator,pairControl_form,controlled,parityControl,reflection,
      Matrix.one_apply] at e
  · intro h
    have e := factor_route_minor _ _ hu hv h
    dsimp only at e
    rw [← localCircuit_swap,spectatorWord_form] at e
    norm_num [swapWholeMatrix,swapWholeEquiv,replaceSpectator,pairControl_form,controlled,
      parityControl,reflection,Matrix.one_apply] at e


private theorem spectator_source_bound (p : Path) :
    1/32 ≤ realWeight (1/3) p.1 * realWeight (1/4) p.2 := by
  obtain ⟨a,b⟩ := p
  fin_cases a <;> fin_cases b <;> norm_num [realWeight]

set_option maxHeartbeats 2200000 in
private theorem spectator_terminal_ppt (ρ : Mat) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (spectatorComparison.T * (spectatorComparison.ω.matrix ⊗ₖ ρ) *
        spectatorComparison.Tᴴ))).PosSemidef := by
  let f := compOf phase phase_hermitian
  let W := spectatorComparison.T
  let ω := spectatorComparison.ω.matrix
  change (Classification.partialTranspose (partialTraceRight (W * (ω ⊗ₖ ρ) * Wᴴ))).PosSemidef
  rw [partialTraceRight_eq_sum_componentPinch spectatorComparison phase spectator_kernel f
    (fun _ _ h => H_eq_zero_across_comp phase phase_hermitian h) W spectatorComparison.hT_mem ρ]
  have hPT (F : GraphComp phase phase_hermitian → CMatrix Path Path) :
      Classification.partialTranspose (∑ c, F c) = ∑ c, Classification.partialTranspose (F c) := by
    ext ⟨a,b⟩ ⟨d,g⟩
    simp only [Classification.partialTranspose, Matrix.sum_apply]
  rw [hPT]
  apply Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ => h₁.add h₂) Matrix.PosSemidef.zero
  intro c _
  let ρc := componentBlock f c ρ
  change (Classification.partialTranspose (partialTraceRight (W * (ω ⊗ₖ ρc) * Wᴴ))).PosSemidef
  rw [show W = replaceSpectator pairControl spectatorMatter from spectatorWord_form]
  have hSep := alphabet_separates _ pairControl_mem
  by_cases hc : c = f t
  · have hS : ∀ i, f i = c ↔ i = t := by
      intro i
      rw [hc]
      have ht : compSet phase phase_hermitian (f t) = {t} :=
        component_at_other t (by decide)
      have he : i ∈ compSet phase phase_hermitian (f t) ↔ f i = f t := by simp [compSet,f]
      rw [ht] at he
      simpa only [Finset.mem_singleton] using he.symm
    have hRead : partialTraceRight
        (replaceSpectator pairControl spectatorMatter * (ω ⊗ₖ ρc) *
          (replaceSpectator pairControl spectatorMatter)ᴴ) =
        ρ t t • (spectatorMatter * ω * spectatorMatterᴴ) := by
      ext p q
      change (∑ i : M, (replaceSpectator pairControl spectatorMatter * (ω ⊗ₖ ρc) *
          (replaceSpectator pairControl spectatorMatter)ᴴ) (p,i) (q,i)) = _
      simp only [replace_sandwich pairControl hSep,Matrix.smul_apply,smul_eq_mul]
      rw [Finset.sum_eq_single t]
      · simp [ρc,componentBlock_apply,hS,mul_comm]
      · intro i _ hi
        rw [if_neg hi,spectator_sandwich]
        apply Finset.sum_eq_zero
        intro b _
        apply Finset.sum_eq_zero
        intro k _
        apply Finset.sum_eq_zero
        intro a _
        apply Finset.sum_eq_zero
        intro j _
        by_cases hj : j = t
        · subst j
          simp [hSep p a i t (by simp [hi])]
        · simp [ρc,componentBlock_apply,hS,hj]
      · simp
    rw [hRead]
    have hp : (Classification.partialTranspose ω).PosSemidef := by
      change (Classification.partialTranspose (source (1/3) (1/4) ((1/32 : ℝ) : ℂ))).PosSemidef
      rw [source_pt]
      exact positive_pattern _ _ _ (by norm_num) spectator_source_bound _
    have hConj := partialTranspose_conj_local_posSemidef matterReflection 1 ω hp
    have hh (R : CMatrix Path Path) : Classification.partialTranspose (ρ t t • R) =
        ρ t t • Classification.partialTranspose R := by
      ext ⟨a,b⟩ ⟨d,g⟩
      rfl
    rw [hh]
    exact hConj.smul (hρ.diag_nonneg (i := t))
  · have ht : ρc t t = 0 := by
      simp [ρc,componentBlock_apply,Ne.symm hc]
    rw [(replace_readouts pairControl hSep spectatorMatter ω ρc ht).1]
    exact comparison_ppt (1/3) (1/4) (1/32) (by norm_num) (by norm_num)
      spectator_source_bound pairControl pairControl_mem ρc (componentBlock_posSemidef f c ρ hρ)

set_option maxHeartbeats 2200000 in
/-- One legal tilted–tilted terminal has full strict shadow rank while
neither the product matter-permutation representation nor the frozen
factor/split dispatch applies to its full word. -/
theorem r3_cross_order_active_terminal_outside_two_ppt_routes :
    ∃ (ctx : QuantumContext Qubit) (h : TiltedMatchingContext ctx)
      (word : List (LocalLetter Qubit)),
      h.edgeCount = 1 ∧ h.H (0,0) (1,0) ≠ 0 ∧
      localCircuit word = ctx.T ∧ (∀ l ∈ word, l.toMatrix ∈ ctx.G) ∧
      (∃ g, ¬ HasDiagonalMediatorOrbit g ∧ localLiftA g ∈ ctx.G ∧ localLiftB g ∈ ctx.G) ∧
      (¬ ∃ (πA πB : Qubit ≃ Qubit) (F : Path → CMatrix M M),
        ∀ (p q : Path) (i j : M), ctx.T (p,i) (q,j) =
          if p = (πA.prodCongr πB) q then F q i j else 0) ∧
      (let C := compSet h.H h.hermitian (compOf h.H h.hermitian (0,0))
       ¬ (SiteBFactorRoute word C ∨
         SiteBFactorRoute (word.map LocalLetter.swap) C ∨
         Nonempty (SplitComponentRoute ctx h.H C word) ∨
         Nonempty (SplitComponentRoute ctx.swap h.H C (word.map LocalLetter.swap)))) ∧
      (∀ ρ : CMatrix M M, ρ.PosSemidef →
        (Classification.partialTranspose (partialTraceRight
          (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ))).PosSemidef) := by
  refine ⟨spectatorComparison,spectatorMatching,spectatorWord,phase_edge_count,by simp [spectatorMatching,phase_at_edge],
    rfl,spectatorWord_mem,⟨siteControl,local_control_active,
      spectatorAlphabet_of_alphabet _ member_controlA,spectatorAlphabet_of_alphabet _ member_controlB⟩,
    ?_,?_,spectator_terminal_ppt⟩
  · rintro ⟨πA,πB,F,hF⟩
    have hEntries (p : Path) :
        spectatorComparison.T (p,t) ((0,0),t) = spectatorMatter p (0,0) := by
      change localCircuit spectatorWord (p,t) ((0,0),t) = _
      rw [spectatorWord_form]
      simp [replaceSpectator]
    have h00 : (0,0) = (πA.prodCongr πB) (0,0) := by
      by_contra hn
      have e := hF (0,0) (0,0) t t
      rw [hEntries,if_neg hn] at e
      norm_num [matterReflection,Matrix.kroneckerMap_apply] at e
    have e := hF (1,0) (0,0) t t
    rw [hEntries,← h00,if_neg (by decide : ((1,0) : Path) ≠ (0,0))] at e
    norm_num [matterReflection,Matrix.kroneckerMap_apply] at e
  · change ¬ (SiteBFactorRoute spectatorWord (compSet phase phase_hermitian (compOf phase phase_hermitian u)) ∨
      SiteBFactorRoute (spectatorWord.map LocalLetter.swap) (compSet phase phase_hermitian (compOf phase phase_hermitian u)) ∨
      Nonempty (SplitComponentRoute spectatorComparison phase (compSet phase phase_hermitian (compOf phase phase_hermitian u)) spectatorWord) ∨
      Nonempty (SplitComponentRoute spectatorComparison.swap phase (compSet phase phase_hermitian (compOf phase phase_hermitian u))
        (spectatorWord.map LocalLetter.swap)))
    rw [component_at_edge]
    rintro (h | h | h | h)
    · exact spectator_not_factor.1 h
    · exact spectator_not_factor.2 h
    · obtain ⟨h⟩ := h
      have e := h.equalBlocks 0 0
      change source (1/3) (1/4) ((1/32 : ℝ) : ℂ) (1,0) (1,0) =
        source (1/3) (1/4) ((1/32 : ℝ) : ℂ) (0,0) (0,0) at e
      norm_num [source,weight] at e
    · obtain ⟨h⟩ := h
      have e := h.equalBlocks 0 0
      change source (1/3) (1/4) ((1/32 : ℝ) : ℂ) (0,1) (0,1) =
        source (1/3) (1/4) ((1/32 : ℝ) : ℂ) (0,0) (0,0) at e
      norm_num [source,weight] at e

end SpectatorWitness

section TiltedEdgeFrame

open HeadlineShadowGQuantumB2R3G16AndLe2
open private swapped_word_ppt from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2

private abbrev p₂ : Path := (0, 1)

private def edgeSource : CMatrix Path Path := fun p q =>
  source (1/3) (1/4) (7/2048) p q +
    if (p = p₂ ∧ q = p₁) ∨ (p = p₁ ∧ q = p₂) then 3/128 else 0

private theorem edgeSource_coherence : edgeSource p₀ p₁ = 7/2048 := by
  norm_num [edgeSource, source]

private theorem edgeSource_trace : edgeSource.trace = 1 := by
  have h (p : Path) : edgeSource p p = source (1/3) (1/4) (7/2048) p p := by
    rcases p with ⟨a,b⟩
    fin_cases a <;> fin_cases b <;> norm_num [edgeSource]
  simpa only [Matrix.trace, Matrix.diag_apply, h] using source_trace (1/3) (1/4) (7/2048)

private theorem edgeSource_positive (b : Bool) :
    (if b then Classification.partialTranspose edgeSource else edgeSource).PosSemidef := by
  let f : Path → ℂ := fun p => if (p.1 = p.2) ↔ b = false then 1 else 0
  let g : Path → ℂ := fun p => if p.2 = 1 then 1 else 0
  let d : Path → ℝ := fun p =>
    realWeight (1/3) p.1 * realWeight (1/4) p.2 -
      (if (p.1 = p.2) ↔ b = false then 7/2048 else 0) -
      (if p.2 = 1 then 3/128 else 0)
  have hd : (Matrix.diagonal fun p => (d p : ℂ)).PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    rintro ⟨a,c⟩
    cases b <;> fin_cases a <;> fin_cases c <;>
      norm_num [d, realWeight, Complex.le_def]
  have hf := (Matrix.posSemidef_vecMulVec_self_star f).smul
    (show (0 : ℂ) ≤ 7/2048 by norm_num [Complex.le_def])
  have hg := (Matrix.posSemidef_vecMulVec_self_star g).smul
    (show (0 : ℂ) ≤ 3/128 by norm_num [Complex.le_def])
  convert (hd.add hf).add hg using 1
  ext ⟨a,c⟩ ⟨a',c'⟩
  cases b <;> fin_cases a <;> fin_cases c <;> fin_cases a' <;> fin_cases c' <;>
    norm_num [edgeSource, source, Classification.partialTranspose, f, g, d, weight,
      realWeight, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]

private def edgeClock : Gate := sharedTemporalOp (B := Qubit) LA LB

private def edgeControl (b c : Bool) (p : Path) : Mat :=
  if p.2 = 1 then (if b then reflection else 1)
  else if c then (if p.1 = 0 then reflection else sign * reflection * sign) else 1

private def edgeBase (b c : Bool) : Gate := controlled (Equiv.refl Path) (edgeControl b c)

private theorem signed_reflection_sq : (sign * reflection * sign) * (sign * reflection * sign) = 1 := by
  calc
    _ = sign * reflection * (sign * sign) * reflection * sign := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [sign_sq, Matrix.mul_one, Matrix.mul_assoc sign reflection reflection,
      reflection_sq, Matrix.mul_one, sign_sq]

private theorem edgeBase_mul (b c e f : Bool) :
    edgeBase b c * edgeBase e f = edgeBase (b ^^ e) (c ^^ f) := by
  rw [edgeBase, edgeBase, controlled_mul]
  change controlled (Equiv.refl Path) (fun p => edgeControl b c p * edgeControl e f p) =
    controlled (Equiv.refl Path) (edgeControl (b ^^ e) (c ^^ f))
  congr 1
  funext p
  cases b <;> cases c <;> cases e <;> cases f <;>
    rcases p with ⟨a,d⟩ <;> fin_cases a <;> fin_cases d <;>
    simp [edgeControl, reflection_sq, signed_reflection_sq]

private theorem edgeBase_one : edgeBase false false = 1 := by
  rw [edgeBase, ← controlled_one]
  congr 1
  funext p
  simp [edgeControl]

private theorem edgeBase_control : edgeBase true false = localLiftB siteControl := by
  rw [lift_controlB, edgeBase]
  congr 1
  funext p
  rcases p with ⟨a,b⟩
  fin_cases b <;> simp [edgeControl, controlB]

private theorem edgeClock_sq : edgeClock * edgeClock = 1 := by
  rw [edgeClock, clock_eq, controlled_mul, flip_trans]
  change controlled (Equiv.refl Path)
    (fun p => (if (flip true p).1 = (flip true p).2 then 1 else sign) *
      (if p.1 = p.2 then 1 else sign)) = 1
  rw [← controlled_one]
  congr 1
  funext p
  rw [if_congr (flip_equal true p) rfl rfl]
  split <;> simp [sign_sq]

private theorem edgeBase_clock (b c : Bool) :
    edgeBase b c * edgeClock = edgeClock * edgeBase c b := by
  rw [edgeBase, edgeBase, edgeClock, clock_eq, controlled_mul, controlled_mul]
  change controlled (flip true)
    (fun p => edgeControl b c (flip true p) * (if p.1 = p.2 then 1 else sign)) =
    controlled (flip true) (fun p => (if p.1 = p.2 then 1 else sign) * edgeControl c b p)
  congr 1
  funext p
  cases b <;> cases c <;> rcases p with ⟨a,d⟩ <;> fin_cases a <;> fin_cases d <;>
    simp [edgeControl, flip, Equiv.swap_apply_left, Equiv.swap_apply_right,
      ← Matrix.mul_assoc, sign_sq]
  all_goals rw [Matrix.mul_assoc (sign * reflection), sign_sq, Matrix.mul_one]

private def edgeWordGate (a b c : Bool) : Gate :=
  (if a then edgeClock else 1) * edgeBase b c

private def edgeAlphabet : Set Gate := {W | ∃ a b c : Bool, W = edgeWordGate a b c}

private theorem edgeWordGate_mul (a b c d e f : Bool) :
    edgeWordGate a b c * edgeWordGate d e f =
      edgeWordGate (a ^^ d) ((if d then c else b) ^^ e) ((if d then b else c) ^^ f) := by
  cases d
  · simp [edgeWordGate, Matrix.mul_assoc, edgeBase_mul]
  cases a
  · simp only [edgeWordGate, Bool.false_eq_true, if_false, if_true, Matrix.one_mul,
      Bool.false_xor]
    rw [← Matrix.mul_assoc, edgeBase_clock, Matrix.mul_assoc, edgeBase_mul]
  · simp only [edgeWordGate, if_true]
    change (edgeClock * edgeBase b c) * (edgeClock * edgeBase e f) =
      (1 : Gate) * edgeBase (c ^^ e) (b ^^ f)
    rw [Matrix.one_mul]
    calc
      _ = edgeClock * (edgeBase b c * edgeClock) * edgeBase e f := by simp only [Matrix.mul_assoc]
      _ = edgeBase c b * edgeBase e f := by
        rw [edgeBase_clock, ← Matrix.mul_assoc edgeClock edgeClock, edgeClock_sq, Matrix.one_mul]
      _ = _ := edgeBase_mul _ _ _ _

private theorem edgeWordGate_profile (a b c : Bool) :
    edgeWordGate a b c = controlled (flip a)
      (fun p => (if a = true ∧ p.1 ≠ p.2 then sign else 1) * edgeControl b c p) := by
  cases a
  · simp [edgeWordGate, edgeBase, flip]
  · simp only [edgeWordGate, if_true, edgeBase, edgeClock, clock_eq, controlled_mul,
      Equiv.refl_trans, Equiv.refl_apply, true_and]
    congr 1
    funext p
    by_cases h : p.1 = p.2 <;> simp [h]

private theorem edgeControl_profile (b c : Bool) : Profile (edgeControl b c) := by
  have hr : reflectionᴴ * reflection = 1 := by rw [reflection_adj, reflection_sq]
  have hs : (sign * reflection * sign)ᴴ * (sign * reflection * sign) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, sign_adj, reflection_adj,
      ← Matrix.mul_assoc sign reflection sign, signed_reflection_sq]
  constructor
  · intro p
    by_cases hp : p.2 = 1
    · cases b
      · simpa [edgeControl,hp] using profile_one.1 p
      · simpa [edgeControl,hp] using And.intro hr (And.intro reflection_block reflection_real)
    · cases c
      · simpa [edgeControl,hp] using profile_one.1 p
      · by_cases ha : p.1 = 0
        · simpa [edgeControl,hp,ha] using And.intro hr (And.intro reflection_block reflection_real)
        · simpa [edgeControl,hp,ha] using
            And.intro hs (And.intro ((sign_block.mul reflection_block).mul sign_block)
              ((sign_real.mul reflection_real).mul sign_real))
  · rintro ⟨a,d⟩ h
    have e : a = d := h
    subst d
    fin_cases a <;> cases b <;> cases c <;> simp [edgeControl]

private theorem edgeAlphabet_sub (W : Gate) (hW : W ∈ edgeAlphabet) : W ∈ alphabet := by
  obtain ⟨a,b,c,rfl⟩ := hW
  have hB : edgeBase b c ∈ alphabet := by
    exact ⟨false,edgeControl b c,edgeControl_profile b c,rfl⟩
  apply alphabet_mul _ _ _ hB
  cases a
  · exact alphabet_one
  · exact clock_member

private theorem edgeAlphabet_one : (1 : Gate) ∈ edgeAlphabet :=
  ⟨false,false,false,by simp [edgeWordGate, edgeBase_one]⟩

private theorem edgeAlphabet_mul (W V : Gate) (hW : W ∈ edgeAlphabet) (hV : V ∈ edgeAlphabet) :
    W * V ∈ edgeAlphabet := by
  obtain ⟨a,b,c,rfl⟩ := hW
  obtain ⟨d,e,f,rfl⟩ := hV
  exact ⟨_,_,_,edgeWordGate_mul a b c d e f⟩

private theorem edgeAlphabet_adj (W : Gate) (hW : W ∈ edgeAlphabet) : Wᴴ ∈ edgeAlphabet := by
  obtain ⟨a,b,c,rfl⟩ := hW
  let U := edgeWordGate a (if a then c else b) (if a then b else c)
  have h : U * edgeWordGate a b c = 1 := by
    dsimp only [U]
    rw [edgeWordGate_mul]
    cases a <;> simp [edgeWordGate, edgeBase_one]
  have hU : U = (edgeWordGate a b c)ᴴ := by
    have hR := (alphabet_unit _ (edgeAlphabet_sub _ ⟨a,b,c,rfl⟩)).2
    rw [← Matrix.mul_one U, ← hR, ← Matrix.mul_assoc, h, Matrix.one_mul]
  exact ⟨a,_,_,hU.symm⟩

private theorem edgeAlphabet_clock : edgeClock ∈ edgeAlphabet :=
  ⟨true,false,false,by simp [edgeWordGate, edgeBase_one]⟩

private theorem edgeAlphabet_control : localLiftB siteControl ∈ edgeAlphabet :=
  ⟨false,true,false,by simp [edgeWordGate, edgeBase_control]⟩

private def edgeProfile (a b c : Bool) (p : Path) : Mat :=
  (if a = true ∧ p.1 ≠ p.2 then sign else 1) * edgeControl b c p

private theorem edgeProfile_mem (a b c : Bool) : Profile (edgeProfile a b c) := by
  cases a
  · have h : edgeProfile false b c = edgeControl b c := by
      funext p
      simp [edgeProfile]
    rw [h]
    exact edgeControl_profile b c
  · let F : Path → Mat := fun p => if p.1 = p.2 then 1 else sign
    have hF : Profile F := by
      refine ⟨fun p => ?_, fun p hp => Or.inl (if_pos hp)⟩
      by_cases hp : p.1 = p.2
      · simpa [F,hp] using profile_one.1 p
      · simpa [F,hp] using
          (show signᴴ * sign = 1 ∧ OnBlocks sign ∧ RealEntries sign from
            ⟨by rw [sign_adj, sign_sq], sign_block, sign_real⟩)
    have h : edgeProfile true b c = fun p => F (flip false p) * edgeControl b c p := by
      funext p
      by_cases hp : p.1 = p.2 <;> simp [edgeProfile, F, flip, hp]
    rw [h]
    exact profile_mul false hF (edgeControl_profile b c)

private theorem edgeProfile_extra (a b c : Bool) (K : Mat) (hD : ∀ i, K i i = 0)
    (hS : K u v + K v u = 0) :
    (edgeProfile a b c p₂ * K * (edgeProfile a b c p₁)ᴴ).trace = 0 ∧
    (edgeProfile a b c p₁ * K * (edgeProfile a b c p₂)ᴴ).trace = 0 := by
  let F : Mat := if b then reflection else 1
  have hF : OnBlocks F ∧ RealEntries F := by
    cases b
    · exact ⟨one_block, one_real⟩
    · exact ⟨reflection_block, reflection_real⟩
  have h₁ : edgeProfile a b c p₁ = F := by simp [edgeProfile, edgeControl, F]
  have h₂ : edgeProfile a b c p₂ = (if a then sign else 1) * F := by
    simp [edgeProfile, edgeControl, F]
  have hDiag := skew_diagonal hF.1 hF.2 K hD hS
  rw [h₁,h₂]
  cases a
  · simp [Matrix.trace, hDiag]
  · simp only [if_true, Matrix.conjTranspose_mul, sign_adj]
    rw [Matrix.mul_assoc sign F K, Matrix.mul_assoc sign (F * K) Fᴴ,
      ← Matrix.mul_assoc (F * K) Fᴴ sign]
    simp [sign, Matrix.trace, Matrix.diagonal_mul, Matrix.mul_diagonal, hDiag]

private theorem edgeSource_ann (W : Gate) (hW : W ∈ edgeAlphabet)
    (K : Mat) (hD : ∀ i, K i i = 0) (hS : K u v + K v u = 0) :
    partialTraceRight (W * (edgeSource ⊗ₖ K) * Wᴴ) = 0 ∧
      ∀ i, (compressedEffect edgeSource W i * K).trace = 0 := by
  obtain ⟨a,b,c,rfl⟩ := hW
  rw [edgeWordGate_profile]
  let π := flip a
  let F := edgeProfile a b c
  have hF := edgeProfile_mem a b c
  change partialTraceRight (controlled π F * (edgeSource ⊗ₖ K) * (controlled π F)ᴴ) = 0 ∧ _
  have hZero (p : Path) (i : M) : (F p * K * (F p)ᴴ) i i = 0 :=
    skew_diagonal (hF.1 p).2.1 (hF.1 p).2.2 K hD hS i
  constructor
  · ext p q
    obtain ⟨p,rfl⟩ := π.surjective p
    obtain ⟨q,rfl⟩ := π.surjective q
    change (∑ i, (controlled π F * (edgeSource ⊗ₖ K) * (controlled π F)ᴴ)
      (π p,i) (π q,i)) = 0
    simp only [sandwich_entry, ← Finset.mul_sum]
    change edgeSource p q * (F p * K * (F q)ᴴ).trace = 0
    by_cases hpq : p = q
    · subst q
      simp [Matrix.trace, hZero]
    by_cases h : p.1 = p.2 ∧ q.1 = q.2
    · rw [skew_trace_even _ _ K (hF.2 _ h.1) (hF.2 _ h.2) hD hS, mul_zero]
    by_cases he : (p = p₂ ∧ q = p₁) ∨ (p = p₁ ∧ q = p₂)
    · rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rw [(edgeProfile_extra a b c K hD hS).1, mul_zero]
      · rw [(edgeProfile_extra a b c K hD hS).2, mul_zero]
    · simp [edgeSource, source, hpq, h, he]
  · intro i
    rw [compressedEffect_trace_eq_diag_sum]
    apply Finset.sum_eq_zero
    intro p _
    obtain ⟨p,rfl⟩ := π.surjective p
    change (controlled π F * (edgeSource ⊗ₖ K) * (controlled π F)ᴴ)
      (π p,i) (π p,i) = 0
    rw [sandwich_entry, hZero, mul_zero]

private theorem edge_terminal_effect (K : Mat) (i : M) :
    (compressedEffect edgeSource (localLiftB siteControl) i * K).trace =
      (compressedEffect (source (1/4) (1/3) (7/2048)) (localLiftA siteControl) i * K).trace := by
  rw [terminal_effect, compressedEffect_trace_eq_diag_sum, lift_controlB]
  have h (p : Path) :
      (controlled (Equiv.refl Path) controlB * (edgeSource ⊗ₖ K) *
        (controlled (Equiv.refl Path) controlB)ᴴ) (p,i) (p,i) =
      edgeSource p p * (controlB p * K * (controlB p)ᴴ) i i :=
    sandwich_entry _ _ _ _ p p i i
  simp only [h, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num [edgeSource, source, controlB, weight, reflection_adj]
  ring

private theorem edge_terminal_kernel (K : Mat) :
    InQuantumShadowKernel edgeSource (localLiftB siteControl) K ↔
      (∀ i, K i i = 0) ∧ (phase * K).trace = 0 := by
  simpa only [InQuantumShadowKernel, edge_terminal_effect] using
    terminal_kernel (1/4) (1/3) (by norm_num) (7/2048) K

private theorem edgeClock_sourceA (x : Qubit → Qubit → ℂ) (τ : Qubit → CMatrix Qubit Qubit)
    (hω : edgeSource = ∑ i : Qubit, Matrix.vecMulVec (x i) (star (x i)) ⊗ₖ τ i)
    (hSame : ∀ i, ∃ μ : ℂ, (LA 0).mulVec (x i) = μ • (LA 1).mulVec (x i)) : False := by
  have hv (i : Qubit) : x i 0 * (starRingEnd ℂ) (x i 1) = 0 := by
    obtain ⟨μ,hμ⟩ := hSame i
    rcases clock_ray Complex.I (clock_y_form _ (Or.inl rfl)).2 LA clock_A_form _ _ hμ with h | h <;>
      simp [h]
  have e := congrFun (congrFun hω p₀) p₁
  norm_num [edgeSource_coherence, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, ← mul_assoc, hv] at e

private theorem edgeClock_sourceB (σ : Qubit → CMatrix Qubit Qubit) (x : Qubit → Qubit → ℂ)
    (hω : edgeSource = ∑ i : Qubit, σ i ⊗ₖ Matrix.vecMulVec (x i) (star (x i)))
    (hSame : ∀ i, ∃ μ : ℂ, (LB 0).mulVec (x i) = μ • (LB 1).mulVec (x i)) : False := by
  have hv (i : Qubit) : x i 0 * (starRingEnd ℂ) (x i 1) = 0 := by
    obtain ⟨μ,hμ⟩ := hSame i
    rcases clock_ray (-Complex.I) (clock_y_form _ (Or.inr rfl)).2 LB clock_B_form _ _ hμ with h | h <;>
      simp [h]
  have e := congrFun (congrFun hω p₀) p₁
  norm_num [edgeSource_coherence, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, hv] at e

private def edgeComparison : QuantumContext Qubit :=
  let ctx := comparison (1/3) (1/4) (1/32) (by norm_num) (by norm_num)
    (by rintro ⟨a,b⟩; fin_cases a <;> fin_cases b <;> norm_num [realWeight])
  {ctx with
    ω := ⟨edgeSource, by simpa using edgeSource_positive false, edgeSource_trace⟩
    hSep := (PPT2x2.native_ppt_iff_separable _
      (by simpa using edgeSource_positive false) edgeSource_trace).mp
      (by simpa using edgeSource_positive true)
    hTO_not_same_ray_A := fun x τ _ => edgeClock_sourceA x τ
    hTO_not_same_ray_B := fun σ x _ => edgeClock_sourceB σ x
    G := edgeAlphabet
    hG_unit := fun W hW => alphabet_unit W (edgeAlphabet_sub W hW)
    hG_one := edgeAlphabet_one
    hG_mul := fun W hW V hV => edgeAlphabet_mul W V hW hV
    hG_adj := edgeAlphabet_adj
    hD_mem := edgeAlphabet_clock
    T := localLiftB siteControl
    hT_mem := edgeAlphabet_control
    hAnn := fun W hW K hK => by
      obtain ⟨hD,hP⟩ := (edge_terminal_kernel K).mp hK
      exact edgeSource_ann W hW K hD (phase_test K ▸ hP) }

private theorem edge_sliceA_formula (Z : CMatrix Qubit Qubit) :
    sliceA_r3 edgeSource Z =
      !![Z 0 0 / 12 + Z 1 1 / 4, (7/2048) * Z 1 0 + (3/128) * Z 1 1;
        (7/2048) * Z 0 1 + (3/128) * Z 1 1, Z 0 0 / 6 + Z 1 1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sliceA_r3, edgeSource, source, weight, Fin.sum_univ_two] <;> ring

private theorem edge_sliceB_formula (Z : CMatrix Qubit Qubit) :
    sliceA_r3 (swapPathMatrix edgeSource) Z =
      !![Z 0 0 / 12 + Z 1 1 / 6, (7/2048) * Z 1 0;
        (7/2048) * Z 0 1, Z 0 0 / 4 + Z 1 1 / 2 + (3/128) * (Z 0 1 + Z 1 0)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sliceA_r3, swapPathMatrix, edgeSource, source, weight, Fin.sum_univ_two] <;> ring

private theorem edge_sliceA (Y : CMatrix Qubit Qubit) :
    Y ∈ sliceSubspaceA_r3 edgeSource ↔ Y 0 0 + (-1/2 : ℂ) * Y 1 1 = 0 := by
  change (∃ Z, sliceA_r3 edgeSource Z = Y) ↔ _
  constructor
  · rintro ⟨Z,rfl⟩
    rw [edge_sliceA_formula]
    norm_num
    ring
  · intro h
    refine ⟨!![12 * Y 0 0, (2048/7) * Y 1 0; (2048/7) * Y 0 1, 0], ?_⟩
    rw [edge_sliceA_formula]
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num
    all_goals try ring_nf
    linear_combination 2 * h

private theorem edge_sliceB (Y : CMatrix Qubit Qubit) :
    Y ∈ sliceSubspaceA_r3 (swapPathMatrix edgeSource) ↔
      Y 1 1 - 3 * Y 0 0 - (48/7 : ℂ) * (Y 0 1 + Y 1 0) = 0 := by
  change (∃ Z, sliceA_r3 (swapPathMatrix edgeSource) Z = Y) ↔ _
  constructor
  · rintro ⟨Z,rfl⟩
    rw [edge_sliceB_formula]
    norm_num
    ring
  · intro h
    refine ⟨!![12 * Y 0 0, (2048/7) * Y 1 0; (2048/7) * Y 0 1, 0], ?_⟩
    rw [edge_sliceB_formula]
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num
    all_goals try ring_nf
    linear_combination -h

private def edgeFrame : CMatrix Qubit Qubit := !![4/5,3/5;3/5,-(4/5)]

private theorem edgeFrame_adj : edgeFrameᴴ = edgeFrame := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [edgeFrame, Matrix.conjTranspose_apply, Complex.star_def]

private theorem edgeFrame_unit : edgeFrameᴴ * edgeFrame = 1 ∧ edgeFrame * edgeFrameᴴ = 1 := by
  rw [edgeFrame_adj]
  suffices h : edgeFrame * edgeFrame = 1 from ⟨h,h⟩
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [edgeFrame, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.one_apply]

private theorem edgeFrame_slice (Y : CMatrix Qubit Qubit) :
    let V := edgeFrameᴴ * Y * edgeFrame
    V 1 1 - 3 * V 0 0 - (48/7 : ℂ) * (V 0 1 + V 1 0) =
      (-57/7 : ℂ) * (Y 0 0 + (-43/57 : ℂ) * Y 1 1) := by
  rw [edgeFrame_adj]
  norm_num [edgeFrame, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

private theorem one_qubit_unit :
    (1 : CMatrix Qubit Qubit)ᴴ * 1 = 1 ∧ (1 : CMatrix Qubit Qubit) * 1ᴴ = 1 := by
  simp

private def framedComparison : QuantumContext Qubit :=
  ctxConjLocalAB_r3 edgeComparison 1 edgeFrame one_qubit_unit edgeFrame_unit

private def framedComparison_props :=
  ctxConjLocalAB_r3_props edgeComparison 1 edgeFrame one_qubit_unit edgeFrame_unit

private def framedMatching : TiltedMatchingContext framedComparison where
  H := phase
  hermitian := phase_hermitian
  diagonal_zero := phase_diagonal
  nonzero := by
    intro h
    have e := congrFun (congrFun h u) v
    change phase u v = 0 at e
    rw [phase_at_edge] at e
    exact one_ne_zero e
  kernel := fun K => (framedComparison_props.1 K).trans (edge_terminal_kernel K)
  small := fun j => (phase_components j).1
  lamA := -1/2
  lamB := -43/57
  hloA := by norm_num
  hhiA := by norm_num
  hloB := by norm_num
  hhiB := by norm_num
  sliceA := fun Y => by
    rw [framedComparison, framedComparison_props.2.2.2.1 Y]
    simpa using edge_sliceA Y
  sliceB := fun Y => by
    rw [framedComparison, framedComparison_props.2.2.2.2.1 Y]
    change edgeFrameᴴ * Y * edgeFrame ∈ sliceSubspaceA_r3 (swapPathMatrix edgeSource) ↔ _
    rw [edge_sliceB, edgeFrame_slice]
    norm_num [mul_eq_zero]

private def framedWord : List (LocalLetter Qubit) :=
  [LocalLetter.siteB siteControl].map (localLetterConjAB 1 edgeFrame)

private theorem framedWord_eq : localCircuit framedWord = framedComparison.T := by
  rw [framedWord, localCircuit_conjAB _ _ one_qubit_unit edgeFrame_unit]
  change _ = ((1 : CMatrix Qubit Qubit) ⊗ₖ edgeFrame) ⊗ₖ (1 : Mat) *
    localLiftB siteControl *
    (((1 : CMatrix Qubit Qubit) ⊗ₖ edgeFrame) ⊗ₖ (1 : Mat))ᴴ
  simp [localCircuit, LocalLetter.toMatrix]

private theorem framedWord_mem : ∀ l ∈ framedWord, l.toMatrix ∈ framedComparison.G :=
  (framedComparison_props.2.2.2.2.2 [LocalLetter.siteB siteControl] (by
    intro l hl
    simpa using (show l.toMatrix ∈ edgeAlphabet from by
      have e := List.mem_singleton.mp hl
      subst l
      exact edgeAlphabet_control))).1

private def framedSite : CMatrix (Qubit × M) (Qubit × M) :=
  (edgeFrame ⊗ₖ (1 : Mat)) * siteControl * (edgeFrame ⊗ₖ (1 : Mat))ᴴ

private theorem framedWord_single : framedWord = [LocalLetter.siteB framedSite] := rfl

private theorem framedSite_mem : localLiftB framedSite ∈ framedComparison.G := by
  apply framedWord_mem (LocalLetter.siteB framedSite)
  rw [framedWord_single]
  exact List.mem_cons_self ..

private theorem framedTerminal_eq : framedComparison.T = localLiftB framedSite := by
  rw [← framedWord_eq, framedWord_single]
  simp [localCircuit, LocalLetter.toMatrix]

private theorem framedSite_entry (a b : Qubit) (i j : M) :
    framedSite (a,i) (b,j) =
      edgeFrame a 0 * star (edgeFrame b 0) * (1 : Mat) i j +
        edgeFrame a 1 * star (edgeFrame b 1) * reflection i j := by
  let P (k : Qubit) := Matrix.single k k (1 : ℂ)
  have hSite : siteControl = P 0 ⊗ₖ (1 : Mat) + P 1 ⊗ₖ reflection := by
    ext ⟨a,i⟩ ⟨b,j⟩
    fin_cases a <;> fin_cases b <;>
      simp [siteControl, P, Matrix.add_apply, Matrix.kroneckerMap_apply]
  have h (k : Qubit) :
      (edgeFrame * P k * edgeFrameᴴ) a b = edgeFrame a k * star (edgeFrame b k) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · simp [P, Matrix.conjTranspose_apply]
    · intro q _ hq
      dsimp only [P]
      rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hq, zero_mul]
    · simp
  rw [framedSite, hSite, Matrix.mul_add, Matrix.add_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]
  simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.add_apply, Matrix.kroneckerMap_apply, h]

private theorem framedSite_active : ¬ HasDiagonalMediatorOrbit framedSite := by
  intro h
  have he := h pauliZ 0 0 u v (by decide)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    framedSite_entry, Fintype.sum_prod_type, Fin.sum_univ_two] at he
  norm_num [edgeFrame, pauliZ, Matrix.one_apply, reflection, Complex.star_def] at he

private theorem framedTerminal_entries :
    framedComparison.T ((0,0),v) ((0,0),u) = 36/125 ∧
    framedComparison.T ((0,1),v) ((0,0),u) = -(48/125) := by
  rw [framedTerminal_eq]
  constructor <;>
    norm_num [HeadlineShadowGQFTExclusion.localLiftB_apply, framedSite_entry,
      edgeFrame, reflection, Matrix.one_apply, Complex.star_def]

private theorem framedTerminal_rank :
    LinearIndependent ℝ
      (Option.elim' (orderProj (B := Qubit) 0)
        (compressedEffect framedComparison.ω.matrix framedComparison.T)) := by
  rcases quantum_shadow_dichotomy framedComparison with h | ⟨_,_,_,_,_,_,h⟩
  · have hk := h u v (by decide)
    have hp := ((framedComparison_props.1 _).mp hk)
    change InQuantumShadowKernel edgeSource (localLiftB siteControl) (Matrix.single u v 1) at hp
    have hz := ((edge_terminal_kernel _).mp hp).2
    norm_num [Matrix.trace_mul_single, phase, Matrix.single_apply] at hz
  · exact h

private theorem framedTerminal_ppt (ρ : Mat) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (framedComparison.T * (framedComparison.ω.matrix ⊗ₖ ρ) *
        framedComparison.Tᴴ))).PosSemidef := by
  rw [← framedWord_eq]
  apply swapped_word_ppt framedComparison framedWord ρ
  rw [framedWord_single]
  change (Classification.partialTranspose (partialTraceRight
    (localCircuit [LocalLetter.siteA framedSite] * (framedComparison.swap.ω.matrix ⊗ₖ ρ) *
      (localCircuit [LocalLetter.siteA framedSite])ᴴ))).PosSemidef
  have hRoute : SiteBFactorRoute [LocalLetter.siteA framedSite] Finset.univ := by
    refine SiteBFactorRoute.siteA framedSite [] Finset.univ Finset.univ ?_ (.nil _)
    have h : (mediatorSupportProj (Finset.univ : Finset M) : Mat) = 1 := by
      simp [mediatorSupportProj]
    change ((1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj (Finset.univ : Finset M)) * _ = _
    simp [h]
  exact r3_support_ppt_of_siteB_factor_route framedComparison.swap _ _ hRoute ρ hρ (by simp)

/-- A full-rank cross-order terminal with both slices tilted can fail the
controlled matter-permutation form already on its unique phase component.
The single admitted Site-B letter has two different matter outputs at
one mediator arrival for the same phase-edge input. -/
theorem r3_cross_order_tilted_terminal_not_component_controlled :
    ∃ (ctx : QuantumContext Qubit) (h : TiltedMatchingContext ctx)
      (word : List (LocalLetter Qubit)),
      h.edgeCount = 1 ∧ h.H u v ≠ 0 ∧
      h.lamA = -1/2 ∧ h.lamB = -43/57 ∧
      word.length = 1 ∧ localCircuit word = ctx.T ∧ (∀ l ∈ word, l.toMatrix ∈ ctx.G) ∧
      (∃ g, ¬ HasDiagonalMediatorOrbit g ∧ localLiftB g ∈ ctx.G) ∧
      LinearIndependent ℝ (Option.elim' (orderProj (B := Qubit) 0)
        (compressedEffect ctx.ω.matrix ctx.T)) ∧
      ctx.T ((0,0),v) ((0,0),u) = 36/125 ∧
      ctx.T ((0,1),v) ((0,0),u) = -(48/125) ∧
      (∀ ρ : Mat, ρ.PosSemidef →
        (Classification.partialTranspose (partialTraceRight
          (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ))).PosSemidef) ∧
      (let C := compSet h.H h.hermitian (compOf h.H h.hermitian u)
       ¬ ∃ (πA πB : Qubit ≃ Qubit) (F : Path → Mat),
        ∀ (p q : Path) (i j : M), i ∈ C → j ∈ C → ctx.T (p,i) (q,j) =
          if p = (πA.prodCongr πB) q then F q i j else 0) := by
  refine ⟨framedComparison,framedMatching,framedWord,phase_edge_count,
    by simp [framedMatching, phase_at_edge],rfl,rfl,rfl,framedWord_eq,framedWord_mem,
    ⟨framedSite,framedSite_active,framedSite_mem⟩,framedTerminal_rank,
    framedTerminal_entries.1,framedTerminal_entries.2,framedTerminal_ppt,?_⟩
  change ¬ ∃ (πA πB : Qubit ≃ Qubit) (F : Path → Mat),
    ∀ (p q : Path) (i j : M),
      i ∈ compSet phase phase_hermitian (compOf phase phase_hermitian u) →
      j ∈ compSet phase phase_hermitian (compOf phase phase_hermitian u) →
      framedComparison.T (p,i) (q,j) =
      if p = (πA.prodCongr πB) q then F q i j else 0
  rintro ⟨πA,πB,F,hF⟩
  have hu : u ∈ compSet phase phase_hermitian (compOf phase phase_hermitian u) := by
    simp [compSet]
  have hv : v ∈ compSet phase phase_hermitian (compOf phase phase_hermitian u) := by
    rw [component_at_edge]
    simp
  have h₀ : ((0,0) : Path) = (πA.prodCongr πB) (0,0) := by
    by_contra hn
    have hz := hF (0,0) (0,0) v u hv hu
    rw [if_neg hn, framedTerminal_entries.1] at hz
    norm_num at hz
  have h₁ : ((0,1) : Path) = (πA.prodCongr πB) (0,0) := by
    by_contra hn
    have hz := hF (0,1) (0,0) v u hv hu
    rw [if_neg hn, framedTerminal_entries.2] at hz
    norm_num at hz
  exact (by decide : ((0,0) : Path) ≠ (0,1)) (h₀.trans h₁.symm)

end TiltedEdgeFrame

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2CloseAll
