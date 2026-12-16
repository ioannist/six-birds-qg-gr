import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16TwoSiteClose
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16TiltedUncond

/-! Transport of the Alice orbit through coherent monomial Bob letters. -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix Kronecker Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16ConjugateClose

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full
open HeadlineShadowGQuantumB2R3G16Close
open HeadlineShadowGQuantumB2R3G16AndLe2 HeadlineShadowGQuantumB2R3G16TiltedUncond

open private compSet_map_edge_permutation from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Close
open private whole_siteA_transport from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Master
open private bob_projector_transport from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16TiltedUncond

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "M" => Qubit × B
local notation "QMat" => CMatrix Qubit Qubit
local notation "Gate" => CMatrix (Qubit × M) (Qubit × M)
local notation "WMat" => CMatrix (Whole M) (Whole M)
local notation "Qproj" => fun S : Finset M =>
  (1 : QMat) ⊗ₖ mediatorSupportProj S
local notation "Wproj" => fun S : Finset M =>
  (1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj S

omit [Nonempty B] in
private theorem bob_conjugate_entry (b q : Gate) (π : M ≃ M) (V : M → QMat)
    (hCols : ∀ p j r i, b (p,j) (r,i) = if j = π i then V i p r else 0)
    (a u d v : Qubit) (k i : M) :
    (localLiftB b * localLiftA q * (localLiftB b)ᴴ) ((a,u),π k) ((d,v),π i) =
      q (a,k) (d,i) * (V k * (V i)ᴴ) u v := by
  have hFirst (a u d v : Qubit) (k i : M) :
      (localLiftB b * localLiftA q) ((a,u),π k) ((d,v),i) =
        V k u v * q (a,k) (d,i) := by
    rw [HeadlineShadowGQuantumB2FourVertexClose.localLiftB_mul_localLiftA_apply,
      Matrix.mul_apply]
    change (∑ j : M, b (u,π k) (v,j) * q (a,j) (d,i)) = _
    simp [hCols]
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single i]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single d, Matrix.mul_apply, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hFirst, Matrix.conjTranspose_apply,
        HeadlineShadowGQFTExclusion.localLiftB_apply, if_true, one_mul, hCols]
      ring
    · intro a' _ ha'
      simp only [Matrix.conjTranspose_apply, HeadlineShadowGQFTExclusion.localLiftB_apply,
        if_neg (Ne.symm ha'), zero_mul, star_zero, mul_zero, Finset.sum_const_zero]
    · simp
  · intro j _ hj
    rw [Fintype.sum_prod_type]
    simp only [Matrix.conjTranspose_apply, HeadlineShadowGQFTExclusion.localLiftB_apply,
      hCols, if_neg (π.injective.ne (Ne.symm hj)), mul_zero, star_zero, Finset.sum_const_zero]
  · simp

omit [Nonempty B] in
private theorem bob_conjugate_lift (b q : Gate) (π : M ≃ M) (V : M → QMat)
    (hV : ∀ i, (V i)ᴴ * V i = 1)
    (hCols : ∀ p j r i, b (p,j) (r,i) = if j = π i then V i p r else 0)
    (hCoh : ∀ (p r : Qubit) (k i : M), k ≠ i → q (p,k) (r,i) ≠ 0 →
      ∃ scalar : ℂ, V k * (V i)ᴴ = scalar • 1) :
    ∃ a : Gate, localLiftB b * localLiftA q * (localLiftB b)ᴴ = localLiftA a := by
  let a : Gate := fun x y =>
    q (x.1,π.symm x.2) (y.1,π.symm y.2) *
      (V (π.symm x.2) * (V (π.symm y.2))ᴴ) 0 0
  refine ⟨a, ?_⟩
  ext ⟨⟨p,u⟩,j⟩ ⟨⟨r,v⟩,l⟩
  obtain ⟨k,rfl⟩ := π.surjective j
  obtain ⟨i,rfl⟩ := π.surjective l
  rw [bob_conjugate_entry b q π V hCols, HeadlineShadowGQFTExclusion.localLiftA_apply]
  simp only [a, Equiv.symm_apply_apply]
  have finish (scalar : ℂ) (h : V k * (V i)ᴴ = scalar • 1) :
      q (p,k) (r,i) * (V k * (V i)ᴴ) u v =
        (if u = v then (1 : ℂ) else 0) *
          (q (p,k) (r,i) * (V k * (V i)ᴴ) 0 0) := by
    rw [h]
    by_cases he : u = v <;> simp [Matrix.smul_apply, he, mul_comm]
  by_cases hki : k = i
  · subst k
    exact finish 1 (by simpa only [one_smul] using (mul_eq_one_comm.mp (hV i)))
  · by_cases hq : q (p,k) (r,i) = 0
    · simp [hq]
    · obtain ⟨scalar,hscalar⟩ := hCoh p r k i hki hq
      exact finish scalar hscalar

/-- An admitted graph-permuting Bob letter sends the Alice orbit to itself
when relative Bob controls are scalar along the actual Alice witness's
nonzero blocks. The returned Alice witness is the literal Bob conjugate. -/
theorem bob_conjugate_alice_orbit (ctx : QuantumContext B)
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (b q : Gate)
    (hb : localLiftB b ∈ ctx.G) (hq : localLiftA q ∈ ctx.G)
    (π : M ≃ M) (V : M → QMat) (hV : ∀ i, (V i)ᴴ * V i = 1)
    (hCols : ∀ p j r i, b (p,j) (r,i) = if j = π i then V i p r else 0)
    (d : GraphComp H hH) (hd : 3 ≤ (compSet H hH d).card) (S : Finset M)
    (hMove : q * Qproj (compSet H hH d) * qᴴ = Qproj S)
    (hCoh : ∀ (p r : Qubit) (k i : M), k ≠ i → q (p,k) (r,i) ≠ 0 →
      ∃ scalar : ℂ, V k * (V i)ᴴ = scalar • 1) :
    ∃ a : Gate, localLiftB b * localLiftA q * (localLiftB b)ᴴ = localLiftA a ∧
      localLiftA a ∈ ctx.G ∧
      a * Qproj ((compSet H hH d).map π.toEmbedding) * aᴴ = Qproj (S.map π.toEmbedding) ∧
      AliceOrbit ctx H hH (S.map π.toEmbedding) := by
  obtain ⟨a,ha⟩ := bob_conjugate_lift b q π V hV hCols hCoh
  have haG : localLiftA a ∈ ctx.G := by
    rw [← ha]
    exact ctx.hG_mul _ (ctx.hG_mul _ hb _ hq) _ (ctx.hG_adj _ hb)
  let L := localLiftB b
  let Q := localLiftA q
  have hL : Lᴴ * L = 1 := (ctx.hG_unit _ hb).1
  have hD := bob_projector_transport ctx b hb π V hCols (compSet H hH d)
  have hS := bob_projector_transport ctx b hb π V hCols S
  have hw :
      localLiftA a * Wproj ((compSet H hH d).map π.toEmbedding) * (localLiftA a)ᴴ =
        Wproj (S.map π.toEmbedding) := by
    rw [← ha, ← hD, ← hS]
    change (L * Q * Lᴴ) * (L * Wproj (compSet H hH d) * Lᴴ) * (L * Q * Lᴴ)ᴴ =
      L * Wproj S * Lᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul]
    rw [show (L * Q * Lᴴ) * (L * Wproj (compSet H hH d) * Lᴴ) * (L * (Qᴴ * Lᴴ)) =
        L * (Q * Wproj (compSet H hH d) * Qᴴ) * Lᴴ by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Lᴴ L, hL, Matrix.one_mul]]
    rw [whole_siteA_transport q _ _ hMove]
  have hLocal :
      a * Qproj ((compSet H hH d).map π.toEmbedding) * aᴴ = Qproj (S.map π.toEmbedding) := by
    have hProj (U : Finset M) : localLiftA (Qproj U) = Wproj U := by
      rw [localLiftA_kronecker, Matrix.one_kronecker_one]
    rw [← hProj, ← hProj, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
      HeadlineShadowGQFTExclusion.localLiftA_mul,
      HeadlineShadowGQFTExclusion.localLiftA_mul] at hw
    ext ⟨p,j⟩ ⟨r,i⟩
    have hh := congrFun (congrFun hw ((p,0),j)) ((r,0),i)
    simpa only [HeadlineShadowGQFTExclusion.localLiftA_apply, if_true, one_mul] using hh
  have hGraph :=
    (r3_g16_monomial_siteB_edge_law ctx H hH hDiag hNe hKern hSlice g b hg hb hG π V hV hCols).1
  obtain ⟨i,hi⟩ := compSet_nonempty H hH d
  let d' := compOf H hH (π i)
  have hMap : (compSet H hH d).map π.toEmbedding = compSet H hH d' := by
    simpa only [(Finset.mem_filter.mp hi).2] using compSet_map_edge_permutation H hH π hGraph i
  have hd' : 3 ≤ (compSet H hH d').card := by rwa [← hMap, Finset.card_map]
  exact ⟨a,ha,haG,hLocal,d',hd',a,haG,by simpa only [hMap] using hLocal⟩

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16ConjugateClose
