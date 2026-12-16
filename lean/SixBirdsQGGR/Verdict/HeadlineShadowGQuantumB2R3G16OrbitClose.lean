import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16ConjugateClose
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16TiltedUncond
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16CloseAll

/-! Graph support and spectator transport for the G16 Alice orbit. -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix Kronecker Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16OrbitClose

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full
open HeadlineShadowGQuantumB2R3G16Close HeadlineShadowGQuantumB2R3G16Uncond
open HeadlineShadowGQuantumB2R3G16TiltedUncond HeadlineShadowGQuantumB2R3G16LeafClose
open HeadlineShadowGQuantumB2R3G16AndLe2

open private g16_pauli_edge_blocks kronecker_support_diagonal
  component_inside_closed_set compSet_map_edge_permutation from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Close
open private coordinate_support_injective whole_siteB_transport from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Master
open private local_support_transport from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16LeafClose
open private liftA_mem_swap_iff from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "M" => Qubit × B
local notation "QMat" => CMatrix Qubit Qubit
local notation "Gate" => CMatrix (Qubit × M) (Qubit × M)
local notation "WMat" => CMatrix (Whole M) (Whole M)
local notation "Qproj" => fun S : Finset M => (1 : QMat) ⊗ₖ mediatorSupportProj S
local notation "Wproj" => fun S : Finset M =>
  (1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj S

/-- An admitted identity word has every off-diagonal matrix unit in its own
population-and-order kernel, including the units detected by the strict phase. -/
theorem r3_g16_id_kernel_has_phase_edge (ctx : QuantumContext B)
    (H : CMatrix M M) (i j : M) (hij : i ≠ j) (he : H i j ≠ 0) :
    ∃ X, InQuantumShadowKernel ctx.ω.matrix (1 : WMat) X ∧ (H * X).trace ≠ 0 := by
  refine ⟨Matrix.single j i 1, ⟨?_, ?_⟩, ?_⟩
  · intro k
    rw [compressedEffect_one ctx.ω.matrix ctx.ω.trace_one, Matrix.trace_mul_single]
    by_cases h : k = i
    · subst k
      simp [hij]
    · simp [h]
  · intro c
    rw [Matrix.trace_mul_single]
    simp [orderProj, Matrix.diagonal_apply_ne _ hij]
  · simpa [Matrix.trace_mul_single] using he

omit [Nonempty B] in
private theorem site_projector_mul (S U : Finset M) :
    Qproj S * Qproj U = Qproj (S ∩ U) := by
  change ((1 : QMat) ⊗ₖ mediatorSupportProj S) * ((1 : QMat) ⊗ₖ mediatorSupportProj U) =
    (1 : QMat) ⊗ₖ mediatorSupportProj (S ∩ U)
  rw [kronecker_support_diagonal S, kronecker_support_diagonal U,
    kronecker_support_diagonal (S ∩ U), Matrix.diagonal_mul_diagonal]
  congr 1
  funext p
  by_cases hs : p.2 ∈ S <;> by_cases hu : p.2 ∈ U <;> simp [hs, hu]

section Orbit

variable (ctx : QuantumContext B)
variable (H : CMatrix (Qubit × B) (Qubit × B))
variable (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
  (∀ i, X i i = 0) ∧ (H * X).trace = 0)
variable (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
variable (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
variable (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)

include hG in
private theorem source_closed_of_g16_support_transport
    (S U : Finset M) (hMove : g * Qproj S * gᴴ = Qproj U) :
    ∀ i ∈ S, ∀ j ∉ S, H i j = 0 := by
  obtain ⟨P, κ, hκ, hProbe⟩ := g16_pauli_edge_blocks ctx H hH hDiag hNe hKern hSlice g hg hG
  let L : Gate := P ⊗ₖ (1 : CMatrix M M)
  have hgU := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hInt : Qproj U * g = g * Qproj S := by
    rw [← hMove, Matrix.mul_assoc (g * Qproj S), hgU, Matrix.mul_one]
  have hAdj : Qproj S * gᴴ = gᴴ * Qproj U := by
    rw [← hMove]
    simp only [← Matrix.mul_assoc, hgU, Matrix.one_mul]
  have hComm : Qproj U * L = L * Qproj U := by
    dsimp only [L]
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hPull : Qproj S * (gᴴ * L * g) = (gᴴ * L * g) * Qproj S := by
    calc
      _ = gᴴ * ((Qproj U * L) * g) := by
        rw [← Matrix.mul_assoc (Qproj S), ← Matrix.mul_assoc (Qproj S), hAdj]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hComm]; simp only [Matrix.mul_assoc, hInt]
  intro i hi j hj
  by_contra he
  have hz := congrFun (congrFun hPull (0,i)) (0,j)
  change (((1 : QMat) ⊗ₖ mediatorSupportProj S) * (gᴴ * L * g)) (0,i) (0,j) =
    ((gᴴ * L * g) * ((1 : QMat) ⊗ₖ mediatorSupportProj S)) (0,i) (0,j) at hz
  rw [kronecker_support_diagonal S, Matrix.diagonal_mul, Matrix.mul_diagonal,
    if_pos hi, if_neg hj, one_mul, mul_zero] at hz
  exact mul_ne_zero hκ he (by
    simpa only [L, hProbe i j he, Matrix.one_apply_eq, one_mul] using hz)

include hr hG in
/-- Each Alice-reachable coordinate support is a union of phase-graph components. -/
theorem r3_g16_alice_orbit_edge_closed (S : Finset M) (hS : AliceOrbit ctx H hH S) :
    ∀ i ∈ S, ∀ j ∉ S, H i j = 0 := by
  obtain ⟨d,hd,a,ha,hMove⟩ := hS
  have hga : localLiftA (g*a) ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]
    exact ctx.hG_mul _ hg _ ha
  obtain ⟨U,_,hU⟩ := r3_ge3_g16A_coordinate_siteA_orbit ctx H hH hDiag hNe hKern
    hSlice hr d hd g (g*a) hg hga hG
  apply source_closed_of_g16_support_transport ctx H hH hDiag hNe hKern hSlice g hg hG S U
  rw [← hMove, ← hU, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

include hr hG in
/-- A nonempty intersection of two Alice-orbit supports makes them equal.
Thus a Bob permutation producing a proper overlap cannot have an alternate
admitted Alice witness for that image. -/
theorem r3_g16_alice_orbit_eq_or_disjoint (S U : Finset M)
    (hS : AliceOrbit ctx H hH S) (hU : AliceOrbit ctx H hH U) :
    S = U ∨ Disjoint S U := by
  obtain ⟨c,hc,a,ha,hA⟩ := hS
  obtain ⟨d,hd,b,hb,hB⟩ := hU
  let u := aᴴ*b
  have hu : localLiftA u ∈ ctx.G := by
    rw [show u = aᴴ*b from rfl, ← HeadlineShadowGQFTExclusion.localLiftA_mul,
      ← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact ctx.hG_mul _ (ctx.hG_adj _ ha) _ hb
  obtain ⟨R,hRcard,hR⟩ := r3_ge3_g16A_coordinate_siteA_orbit ctx H hH hDiag hNe hKern
    hSlice hr d hd g u hg hu hG
  have hRC := r3_g16_alice_orbit_edge_closed ctx H hH hDiag hNe hKern hSlice hr g hg hG R
    ⟨d,hd,u,hu,hR⟩
  have hBack : a*u = b := by
    simp only [u, ← Matrix.mul_assoc, localLiftA_unitary_right a (ctx.hG_unit _ ha).2, Matrix.one_mul]
  have hAU : a * Qproj R * aᴴ = Qproj U := by
    calc
      _ = (a*u) * Qproj (compSet H hH d) * (a*u)ᴴ := by
        simp only [← hR, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hBack, hB]
  by_cases h : ∃ i ∈ compSet H hH c, i ∈ R
  · obtain ⟨i,hi,hiR⟩ := h
    have hSub : compSet H hH c ⊆ R := by
      simpa only [(Finset.mem_filter.mp hi).2] using
        component_inside_closed_set H hH R hRC i hiR
    have hc4 := (r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c hc g hg hG).1
    have hEq := Finset.eq_of_subset_of_card_le hSub (by rw [hc4,hRcard])
    exact Or.inl (coordinate_support_injective (hA.symm.trans (hEq ▸ hAU)))
  · right
    have hDisj : Disjoint (compSet H hH c) R := by
      exact Finset.disjoint_left.mpr fun i hi hiR => h ⟨i,hi,hiR⟩
    have he : Qproj (S ∩ U) = Qproj (∅ : Finset M) := by
      have hI : compSet H hH c ∩ R = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hDisj
      rw [← site_projector_mul S U, ← hA, ← hAU]
      have hAL := localLiftA_unitary_left a (ctx.hG_unit _ ha).1
      calc
        _ = a * (Qproj (compSet H hH c) * Qproj R) * aᴴ := by
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ a, hAL, Matrix.one_mul]
        _ = _ := by rw [site_projector_mul, hI]; simp [mediatorSupportProj]
    exact Finset.disjoint_iff_inter_eq_empty.mpr (coordinate_support_injective he)

include hG in
/-- The large-component case of the permutation return uses the original
admitted identity on the transported component. -/
theorem r3_g16_bob_permutation_preserves_large_alice_orbit
    (b : Gate) (hb : localLiftB b ∈ ctx.G) (π : M ≃ M) (V : M → QMat)
    (hV : ∀ i, (V i)ᴴ * V i = 1)
    (hCols : ∀ p j r i, b (p,j) (r,i) = if j = π i then V i p r else 0)
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card) :
    AliceOrbit ctx H hH ((compSet H hH c).map π.toEmbedding) := by
  have hGraph :=
    (r3_g16_monomial_siteB_edge_law ctx H hH hDiag hNe hKern hSlice g b hg hb hG π V hV hCols).1
  obtain ⟨i,hi⟩ := compSet_nonempty H hH c
  have hm : (compSet H hH c).map π.toEmbedding = compSet H hH (compOf H hH (π i)) := by
    simpa only [(Finset.mem_filter.mp hi).2] using compSet_map_edge_permutation H hH π hGraph i
  have hd : 3 ≤ (compSet H hH (compOf H hH (π i))).card := by rwa [← hm, Finset.card_map]
  refine ⟨_,hd,1,by simpa only [localLiftA_one] using ctx.hG_one,?_⟩
  rw [hm]
  simp

include hr hG in
/-- In the active-local alternative only columns on the transported support
are used. The chart may split on isolated labels. -/
theorem r3_g16_bob_active_support_transport
    (b : Gate) (hb : localLiftB b ∈ ctx.G)
    (hLocal : ∀ i, Active H i → ∃ (k : M) (U : QMat), Uᴴ * U = 1 ∧ LocalColumn b i k U) :
    ∃ π : M ≃ M, (∀ i j, ‖H (π i) (π j)‖ = ‖H i j‖) ∧
      ∀ S : Finset M, (∀ i ∈ S, Active H i) →
        localLiftB b * Wproj S * (localLiftB b)ᴴ = Wproj (S.map π.toEmbedding) := by
  obtain ⟨π,V,hV,hCols,hNorm⟩ := r3_g16_active_local_bob_permutation ctx H hH hDiag hNe
    hKern hSlice hr g hg hG b hb hLocal
  have hBR := localLiftA_unitary_right b
    (ctx.swap.hG_unit _ ((liftA_mem_swap_iff ctx b).mpr hb)).2
  refine ⟨π,hNorm, fun S hS => whole_siteB_transport b _ _ ?_⟩
  exact local_support_transport b hBR π V hV S (fun i hi => hCols i (hS i hi))

end Orbit

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16OrbitClose
