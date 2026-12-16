import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close

/-!
Clock criteria for the strict one-phase kernel. Single-order phases inherit
the global one-site containment and component-size bound. For phases that
occupy several rectangles, a coupled clock space of codimension at most one
forces diagonal one-site Heisenberg blocks.
-/

noncomputable section
set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12ActiveClose

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGQuantumContext HeadlineShadowGDecision HeadlineShadowGQFTExclusion
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR12Master HeadlineShadowGQuantumB2NativeR12Close

open private coupled_heisenberg_entry clockHeisenbergSlice_matUnit siteBSlice trace_partialTrace_pairing
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Master
open private inQuantumShadowKernel_swap_iff swapWholeMatrix_localLiftA nativeMatterReadout_single matterBlock_adjoint
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close
open private nativeMatterReadoutLinear matterBlock matterBlock_mul matterBlock_kronecker temporal_pow_block
  terminalMatter_trace terminalMatter_positive sum_over_embedding_of_support pt_hermitian
  comparisonReflection comparisonReflection_hermitian compressedEffect_commutes_of_reflection
  diagonal_commute_entry
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private activeUnitary_of_admitted_lift temporal_power_mem two_qubit_kronecker_pow local_power_adjoint_mul
  labelMatrix labelMatrix_one labelMatrix_mul labelMatrix_conj_readout_block terminal_population_contrast
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private theorem localLiftB_mem_swap (ctx : QuantumContext B)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G) :
    localLiftB g ∈ ctx.swap.G := by
  change swapWholeMatrix (localLiftB g) ∈ ctx.G
  rwa [← swapWholeMatrix_localLiftA, swapWholeMatrix_involutive]

/-- Full individual rectangle slices at both sites give the global test for
a phase wholly supported in one physical order. -/
theorem ctx_clock_single_order_global_entrywise_in_L (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (a : Qubit) (hSupport : ∀ i j, H i j ≠ 0 → i.1 = a ∧ j.1 = a)
    (hFullA : ∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤)
    (hFullB : ∀ a b, matterClockSliceSubspace ctx a b = ⊤) :
    (∀ g, localLiftA g ∈ ctx.G → ∀ O u v, InStrictB2L H (activeHeisenbergBlock g O u v)) ∧
    (∀ g, localLiftB g ∈ ctx.G → ∀ O u v, InStrictB2L H (activeHeisenbergBlock g O u v)) := by
  constructor
  · intro g hg O u v
    exact ctx_clock_siteB_global_entrywise_in_L_of_single_rectangle ctx.swap H hDiag
      (fun X => (inQuantumShadowKernel_swap_iff ctx X).trans (hKer X))
      g (localLiftB_mem_swap ctx g hg) a a hSupport hFullA O u v
  · intro g hg O u v
    exact ctx_clock_siteB_global_entrywise_in_L_of_single_rectangle ctx H hDiag hKer
      g hg a a hSupport hFullB O u v

private theorem reducedB_swap (ctx : QuantumContext B) :
    partialTraceLeftQ ctx.swap.ω.matrix = matterMarginalA ctx.ω.matrix := by
  ext i j
  rfl

/-- Under the individual full spans, any admitted active letter for a
single-order phase forces every phase component to have at most two vertices. -/
theorem ctx_clock_single_order_active_component_card_le_two (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (a : Qubit) (hSupport : ∀ i j, H i j ≠ 0 → i.1 = a ∧ j.1 = a)
    (hFullA : ∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤)
    (hFullB : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (hρA : (matterMarginalA ctx.ω.matrix).PosDef)
    (hρB : (partialTraceLeftQ ctx.ω.matrix).PosDef)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G ∨ localLiftB g ∈ ctx.G)
    (hActive : ∃ (O : CMatrix Qubit Qubit) (u v : Qubit) (i j : Qubit × B), i ≠ j ∧
      activeHeisenbergBlock g O u v i j ≠ 0) :
    ∀ c : GraphComp H hH, Fintype.card {i // compOf H hH i = c} ≤ 2 := by
  have hL := ctx_clock_single_order_global_entrywise_in_L ctx H hDiag hKer
    a hSupport hFullA hFullB
  rcases hg with hg | hg
  · exact ctx_siteB_choi_component_card_le_two ctx.swap H hH hDiag
      (fun X => (inQuantumShadowKernel_swap_iff ctx X).trans (hKer X)) g
      (localLiftB_mem_swap ctx g hg) (hL.1 g hg) (by rwa [reducedB_swap]) hActive
  · exact ctx_siteB_choi_component_card_le_two ctx H hH hDiag hKer g hg (hL.2 g hg) hρB hActive

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- A nonzero Hermitian phase either occupies several physical rectangles
or is supported in a single same-order rectangle. -/
theorem phase_multirectangle_or_single_order
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hNe : H ≠ 0) :
    (∀ a b : Qubit, ∃ i j, (i.1, j.1) ≠ (a, b) ∧ H i j ≠ 0) ∨
      ∃ a : Qubit, ∀ i j, H i j ≠ 0 → i.1 = a ∧ j.1 = a := by
  by_cases h : ∀ a b : Qubit, ∃ i j, (i.1, j.1) ≠ (a, b) ∧ H i j ≠ 0
  · exact Or.inl h
  · push_neg at h
    obtain ⟨a, b, hs⟩ := h
    have hn : ∃ i j, H i j ≠ 0 := by
      by_contra! hz
      exact hNe (Matrix.ext hz)
    obtain ⟨i, j, hn⟩ := hn
    have hr : H j i ≠ 0 := by
      intro hz
      exact hn (by simpa [Matrix.conjTranspose_apply, hz] using (congrFun (congrFun hH.eq i) j).symm)
    have hrect (k l : Qubit × B) (hk : H k l ≠ 0) : (k.1, l.1) = (a, b) :=
      not_ne_iff.mp (fun hne => hk (hs k l hne))
    have hav := hrect i j hn
    have hbv := hrect j i hr
    have hab : a = b := (congrArg Prod.fst hav).symm.trans (congrArg Prod.snd hbv)
    subst b
    exact Or.inr ⟨a, fun k l hk =>
      ⟨congrArg Prod.fst (hrect k l hk), congrArg Prod.snd (hrect k l hk)⟩⟩

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Every non-singleton component of a single-order phase lies in that
physical order. A vertex outside the order is isolated. -/
theorem single_order_phase_component_support
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (a : Qubit) (hSupport : ∀ i j, H i j ≠ 0 → i.1 = a ∧ j.1 = a)
    {i j : Qubit × B} (hSame : compOf H hH i = compOf H hH j) :
    i = j ∨ (i.1 = a ∧ j.1 = a) := by
  have h := (compOf_eq_iff H hH i j).mp hSame
  clear hSame
  induction h with
  | refl => exact Or.inl rfl
  | @tail k l _ hkl ih =>
    have hp := hSupport k l hkl.2
    rcases ih with e | e
    · exact Or.inr ⟨(congrArg Prod.fst e).trans hp.1, hp.2⟩
    · exact Or.inr ⟨e.1, hp.2⟩

private abbrev ClockTuple := (Qubit × Qubit) → CMatrix Qubit Qubit

private theorem clockTuple_finrank : Module.finrank ℂ ClockTuple = 16 := by
  simp [ClockTuple, Module.finrank_pi_fintype, Module.finrank_matrix, Qubit]

private def clockPairing {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (O : CMatrix Qubit Qubit) (i j : M) :
    CMatrix Qubit Qubit →ₗ[ℂ] ℂ where
  toFun S := clockHeisenbergSlice g S O i j
  map_add' S T := by simp [clockHeisenbergSlice, add_mul, Finset.sum_add_distrib]
  map_smul' c S := by
    simp [clockHeisenbergSlice, Matrix.smul_apply, smul_eq_mul, mul_assoc]
    ring

private theorem clockPairing_matUnit {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (O : CMatrix Qubit Qubit) (i j : M)
    (u v : Qubit) :
    clockPairing g O i j (matUnit v u) = activeHeisenbergBlock g O u v i j :=
  congrFun (congrFun (clockHeisenbergSlice_matUnit g O u v) i) j

private def edgeDifference
    (H : CMatrix (Qubit × B) (Qubit × B))
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (i j k l : Qubit × B) (O : CMatrix Qubit Qubit) : ClockTuple →ₗ[ℂ] ℂ :=
  H k l • (clockPairing g O i j).comp (LinearMap.proj (j.1, i.1)) -
    H i j • (clockPairing g O k l).comp (LinearMap.proj (l.1, k.1))

private theorem edgeDifference_vanishes (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftB g ∈ ctx.G)
    (i j k l : Qubit × B) (hij : i ≠ j) (hkl : k ≠ l) (O : CMatrix Qubit Qubit) :
    coupledClockSliceSubspace ctx ≤ LinearMap.ker (edgeDifference H g i j k l O) := by
  intro S hS
  obtain ⟨d, z, hEq⟩ := ctx_clock_siteB_coupled_heisenberg_in_L ctx H hDiag hKer g hg S hS O
  have he (x y : Qubit × B) (hxy : x ≠ y) :
      clockHeisenbergSlice g (S (y.1, x.1)) O x y = z * H x y := by
    have h := congrFun (congrFun hEq x) y
    rw [coupled_heisenberg_entry] at h
    simpa only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hxy, zero_add,
      Matrix.smul_apply, smul_eq_mul] using h
  apply LinearMap.mem_ker.mpr
  change H k l * clockHeisenbergSlice g (S (j.1, i.1)) O i j -
    H i j * clockHeisenbergSlice g (S (l.1, k.1)) O k l = 0
  rw [he _ _ hij, he _ _ hkl]
  ring

private theorem quotient_functional_proportional
    (S : Submodule ℂ ClockTuple) (hDim : Module.finrank ℂ (ClockTuple ⧸ S) ≤ 1)
    (f g : ClockTuple →ₗ[ℂ] ℂ) (hf : S ≤ LinearMap.ker f) (hg : S ≤ LinearMap.ker g)
    (hnez : f ≠ 0) : ∃ c : ℂ, g = c • f := by
  obtain ⟨x, hx⟩ := (finrank_le_one_iff (K := ℂ) (V := ClockTuple ⧸ S)).mp hDim
  obtain ⟨X, hX⟩ := S.mkQ_surjective x
  have hfx : f X ≠ 0 := by
    intro hz
    apply hnez
    apply LinearMap.ext
    intro Y
    obtain ⟨c, hc⟩ := hx (S.mkQ Y)
    have h := congrArg (S.liftQ f hf) ((congrArg (c • ·) hX).trans hc)
    simpa [Submodule.mkQ_apply, hz] using h.symm
  refine ⟨g X / f X, ?_⟩
  apply LinearMap.ext
  intro Y
  obtain ⟨c, hc⟩ := hx (S.mkQ Y)
  have hq : c • S.mkQ X = S.mkQ Y := (congrArg (c • ·) hX).trans hc
  have he (L : ClockTuple →ₗ[ℂ] ℂ) (hL : S ≤ LinearMap.ker L) : c * L X = L Y := by
    simpa [Submodule.mkQ_apply] using congrArg (S.liftQ L hL) hq
  change g Y = (g X / f X) * f Y
  rw [← he g hg, ← he f hf]
  field_simp [hfx]

omit [Nonempty B] in
private theorem edgeDifference_impulse
    (H : CMatrix (Qubit × B) (Qubit × B))
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (i j k l : Qubit × B) (hd : (j.1, i.1) ≠ (l.1, k.1))
    (O : CMatrix Qubit Qubit) (u v : Qubit) :
    edgeDifference H g i j k l O (fun r => if r = (j.1, i.1) then matUnit v u else 0) =
      H k l * activeHeisenbergBlock g O u v i j := by
  simp [edgeDifference, hd.symm, clockPairing_matUnit]

private theorem cyclic_pauli_kernel_impossible
    (f : CMatrix Qubit Qubit →ₗ[ℂ] ℂ)
    (hMul : ∀ A B, f A = 0 → f B = 0 → f (A * B) = 0)
    (hAdj : ∀ A, f A = 0 → f Aᴴ = 0)
    (P Q R : CMatrix Qubit Qubit)
    (hP : Pᴴ = P) (hQ : Qᴴ = Q) (hR : Rᴴ = R)
    (hPQ : P * Q - Q * P = (2 * Complex.I) • R)
    (hQR : Q * R - R * Q = (2 * Complex.I) • P)
    (hRP : R * P - P * R = (2 * Complex.I) • Q)
    (hRne : f R ≠ 0) : False := by
  let a := f P / f R
  let b := f Q / f R
  have ha : f P = a * f R := (div_mul_cancel₀ _ hRne).symm
  have hb : f Q = b * f R := (div_mul_cancel₀ _ hRne).symm
  have h0P : f (P - a • R) = 0 := by simp [ha]
  have h0Q : f (Q - b • R) = 0 := by simp [hb]
  have hReal (A : CMatrix Qubit Qubit) (hA : Aᴴ = A) (c : ℂ)
      (h0 : f (A - c • R) = 0) : (star c : ℂ) = c := by
    have hStar := hAdj _ h0
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hA, hR] at hStar
    simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0 hStar
    exact mul_right_cancel₀ hRne (hStar.symm.trans h0)
  have haIm : a.im = 0 := by
    have h := congrArg Complex.im (hReal P hP a h0P)
    simp at h
    linarith
  have hbIm : b.im = 0 := by
    have h := congrArg Complex.im (hReal Q hQ b h0Q)
    simp at h
    linarith
  have hComm : (P - a • R) * (Q - b • R) - (Q - b • R) * (P - a • R) =
      (P * Q - Q * P) + a • (Q * R - R * Q) + b • (R * P - P * R) := by
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      smul_sub]
    rw [mul_comm a b]
    abel
  have h := congrArg f hComm
  rw [hPQ, hQR, hRP] at h
  simp only [map_add, map_sub, map_smul, hMul _ _ h0P h0Q, hMul _ _ h0Q h0P,
    sub_self, smul_eq_mul] at h
  have hEq : (2 * Complex.I * f R) * (1 + a ^ 2 + b ^ 2) = 0 := by
    rw [ha, hb] at h
    linear_combination -h
  have hz := (mul_eq_zero.mp hEq).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hRne)
  have hp : (1 + a ^ 2 + b ^ 2).re = 0 := by rw [hz]; rfl
  simp [pow_two, Complex.mul_re, haIm, hbIm] at hp
  nlinarith [sq_nonneg a.re, sq_nonneg b.re]

private def pauliX : CMatrix Qubit Qubit := !![0, 1; 1, 0]
private def pauliY : CMatrix Qubit Qubit := !![0, -Complex.I; Complex.I, 0]
private def pauliZ : CMatrix Qubit Qubit := !![1, 0; 0, -1]

private theorem qubit_unital_star_closed_hyperplane
    (f : CMatrix Qubit Qubit →ₗ[ℂ] ℂ) (hOne : f 1 = 0)
    (hMul : ∀ A B, f A = 0 → f B = 0 → f (A * B) = 0)
    (hAdj : ∀ A, f A = 0 → f Aᴴ = 0)
    (O : CMatrix Qubit Qubit) : f O = 0 := by
  have hX : pauliXᴴ = pauliX := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliX]
  have hY : pauliYᴴ = pauliY := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliY]
  have hZ : pauliZᴴ = pauliZ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliZ]
  have hXY : pauliX * pauliY - pauliY * pauliX = (2 * Complex.I) • pauliZ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliX, pauliY, pauliZ] <;> ring_nf
  have hYZ : pauliY * pauliZ - pauliZ * pauliY = (2 * Complex.I) • pauliX := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliX, pauliY, pauliZ] <;> ring_nf
  have hZX : pauliZ * pauliX - pauliX * pauliZ = (2 * Complex.I) • pauliY := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliX, pauliY, pauliZ] <;> ring_nf <;> norm_num [Complex.I_sq]
  have hx : f pauliX = 0 := by
    by_contra hn
    exact cyclic_pauli_kernel_impossible f hMul hAdj _ _ _ hY hZ hX hYZ hZX hXY hn
  have hy : f pauliY = 0 := by
    by_contra hn
    exact cyclic_pauli_kernel_impossible f hMul hAdj _ _ _ hZ hX hY hZX hXY hYZ hn
  have hz : f pauliZ = 0 := by
    by_contra hn
    exact cyclic_pauli_kernel_impossible f hMul hAdj _ _ _ hX hY hZ hXY hYZ hZX hn
  have hO : O =
      ((O 0 0 + O 1 1) / 2) • (1 : CMatrix Qubit Qubit) +
      ((O 0 1 + O 1 0) / 2) • pauliX +
      (Complex.I * (O 0 1 - O 1 0) / 2) • pauliY +
      ((O 0 0 - O 1 1) / 2) • pauliZ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliX, pauliY, pauliZ] <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring
  conv_lhs => rw [hO]
  simp [hOne, hx, hy, hz]

private def observablePullback {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) :
    CMatrix Qubit Qubit →ₗ[ℂ] CMatrix (Qubit × M) (Qubit × M) where
  toFun O := gᴴ * (O ⊗ₖ (1 : CMatrix M M)) * g
  map_add' O P := by simp [Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul]
  map_smul' c O := by simp [Matrix.smul_kronecker]

private theorem observablePullback_ker_criterion
    {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (hg : gᴴ * g = 1) (hg' : g * gᴴ = 1)
    (f : CMatrix Qubit Qubit →ₗ[ℂ] ℂ)
    (hKer : ∀ O, f O = 0 ↔ ∀ u v i j, i ≠ j → activeHeisenbergBlock g O u v i j = 0)
    (O : CMatrix Qubit Qubit) : f O = 0 := by
  apply qubit_unital_star_closed_hyperplane f ?_ ?_ ?_ O
  · apply (hKer 1).mpr
    intro u v i j hij
    simp [activeHeisenbergBlock, hg,
      show (u,i) ≠ (v,j) from fun h => hij (congrArg Prod.snd h)]
  · intro A D ha hd
    apply (hKer _).mpr
    intro u v i j hij
    have he : observablePullback g (A * D) = observablePullback g A * observablePullback g D := by
      change gᴴ * ((A * D) ⊗ₖ (1 : CMatrix M M)) * g =
        (gᴴ * (A ⊗ₖ (1 : CMatrix M M)) * g) * (gᴴ * (D ⊗ₖ (1 : CMatrix M M)) * g)
      have hk : (A * D) ⊗ₖ (1 : CMatrix M M) =
          (A ⊗ₖ (1 : CMatrix M M)) * (D ⊗ₖ (1 : CMatrix M M)) := by
        simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul]
      rw [hk]
      calc
        _ = (gᴴ * (A ⊗ₖ (1 : CMatrix M M))) * (g * gᴴ) *
          (D ⊗ₖ (1 : CMatrix M M)) * g := by simp only [hg', Matrix.mul_one, Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    change observablePullback g (A * D) (u,i) (v,j) = 0
    rw [he, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro p _
    by_cases hp : i = p.2
    · exact mul_eq_zero.mpr (Or.inr ((hKer D).mp hd _ _ _ _ (hp ▸ hij)))
    · exact mul_eq_zero.mpr (Or.inl ((hKer A).mp ha _ _ _ _ hp))
  · intro A ha
    apply (hKer _).mpr
    intro u v i j hij
    have he : observablePullback g Aᴴ = (observablePullback g A)ᴴ := by
      change gᴴ * (Aᴴ ⊗ₖ (1 : CMatrix M M)) * g = (gᴴ * (A ⊗ₖ (1 : CMatrix M M)) * g)ᴴ
      simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.mul_assoc]
    change observablePullback g Aᴴ (u,i) (v,j) = 0
    rw [he, Matrix.conjTranspose_apply]
    exact (star_eq_zero).mpr ((hKer A).mp ha v u j i hij.symm)

/-- A coupled clock space of codimension at most one cannot support an
active one-site Heisenberg block when the phase occupies several rectangles.
The quotient forces a one-dimensional family of off-diagonal blocks.
Its vanishing observables form a unital star-closed subalgebra of qubit
matrices, which rules out the resulting hyperplane. -/
theorem ctx_clock_siteB_diagonal_of_coupled_codim_le_one
    (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSupport : ∀ a b : Qubit, ∃ i j, (i.1, j.1) ≠ (a, b) ∧ H i j ≠ 0)
    (hFull : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (hRank : 15 ≤ Module.finrank ℂ (coupledClockSliceSubspace ctx))
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftB g ∈ ctx.G)
    (O₀ : CMatrix Qubit Qubit) (u₀ v₀ : Qubit) (i₀ j₀ : Qubit × B) (hi₀j₀ : i₀ ≠ j₀) :
    activeHeisenbergBlock g O₀ u₀ v₀ i₀ j₀ = 0 := by
  by_contra hRef
  have pairFlip (i j k l : Qubit × B) (h : (i.1, j.1) ≠ (k.1, l.1)) :
      (j.1, i.1) ≠ (l.1, k.1) := fun he => h (congrArg (Equiv.prodComm Qubit Qubit) he)
  have hDim : Module.finrank ℂ (ClockTuple ⧸ coupledClockSliceSubspace ctx) ≤ 1 := by
    have h := (coupledClockSliceSubspace ctx).finrank_quotient_add_finrank
    rw [clockTuple_finrank] at h
    change Module.finrank ℂ (((Qubit × Qubit) → CMatrix Qubit Qubit) ⧸
      coupledClockSliceSubspace ctx) ≤ 1
    omega
  have hSame (O : CMatrix Qubit Qubit) (u v : Qubit) (a b : Qubit) :
      ∃ z : ℂ, ∀ i j : Qubit × B, i ≠ j → i.1 = b → j.1 = a →
        activeHeisenbergBlock g O u v i j = z * H i j := by
    obtain ⟨d, z, hz⟩ := ctx_clock_siteB_rectangle_entrywise_in_L ctx H hDiag hKer g hg a b
      (hFull a b) O u v
    exact ⟨z, fun i j hij hi hj => by
      simpa [sourceOrderBlock, hi, hj, hij] using congrFun (congrFun hz i) j⟩
  have hSupported (O : CMatrix Qubit Qubit) (u v : Qubit) (i j : Qubit × B)
      (hij : i ≠ j) (h : H i j = 0) : activeHeisenbergBlock g O u v i j = 0 := by
    obtain ⟨z, hz⟩ := hSame O u v j.1 i.1
    rw [hz i j hij rfl rfl, h, mul_zero]
  have hH₀ : H i₀ j₀ ≠ 0 := fun h => hRef (hSupported O₀ u₀ v₀ i₀ j₀ hi₀j₀ h)
  let f : CMatrix Qubit Qubit →ₗ[ℂ] ℂ :=
    (activeHeisenbergBlock g O₀ u₀ v₀ i₀ j₀)⁻¹ •
      ((LinearMap.proj (v₀,j₀)).comp ((LinearMap.proj (u₀,i₀)).comp (observablePullback g)))
  have hf (O : CMatrix Qubit Qubit) :
      f O = (activeHeisenbergBlock g O₀ u₀ v₀ i₀ j₀)⁻¹ *
        activeHeisenbergBlock g O u₀ v₀ i₀ j₀ := rfl
  have hScale_pair (O : CMatrix Qubit Qubit) (k l : Qubit × B) (hkl : H k l ≠ 0)
      (hrect : (i₀.1, j₀.1) ≠ (k.1, l.1)) :
      ∀ u v,
        activeHeisenbergBlock g O u v i₀ j₀ = f O * activeHeisenbergBlock g O₀ u v i₀ j₀ ∧
        activeHeisenbergBlock g O u v k l = f O * activeHeisenbergBlock g O₀ u v k l := by
    have hkl' : k ≠ l := fun h => hkl (h ▸ hDiag k)
    have hFlip := pairFlip i₀ j₀ k l hrect
    have hD : edgeDifference H g i₀ j₀ k l O₀ ≠ 0 := by
      intro h
      have he := LinearMap.congr_fun h (fun r => if r = (j₀.1, i₀.1) then matUnit v₀ u₀ else 0)
      rw [edgeDifference_impulse H g _ _ _ _ hFlip] at he
      exact (mul_ne_zero hkl hRef) he
    obtain ⟨c, hc⟩ := quotient_functional_proportional (coupledClockSliceSubspace ctx) hDim
      _ _ (edgeDifference_vanishes ctx H hDiag hKer g hg _ _ _ _ hi₀j₀ hkl' O₀)
      (edgeDifference_vanishes ctx H hDiag hKer g hg _ _ _ _ hi₀j₀ hkl' O) hD
    have hLeft (u v : Qubit) :
        activeHeisenbergBlock g O u v i₀ j₀ = c * activeHeisenbergBlock g O₀ u v i₀ j₀ := by
      have he := LinearMap.congr_fun hc (fun r => if r = (j₀.1, i₀.1) then matUnit v u else 0)
      simp only [LinearMap.smul_apply, smul_eq_mul, edgeDifference_impulse H g _ _ _ _ hFlip] at he
      apply mul_left_cancel₀ hkl
      rw [he, mul_left_comm c]
    have hCoeff : c = f O := by
      rw [hf, hLeft, ← mul_assoc, mul_comm _ c, mul_assoc, inv_mul_cancel₀ hRef, mul_one]
    subst c
    intro u v
    refine ⟨hLeft u v, ?_⟩
    have hSwap (P : CMatrix Qubit Qubit) : edgeDifference H g k l i₀ j₀ P =
        -edgeDifference H g i₀ j₀ k l P := by simp [edgeDifference]
    have h' : edgeDifference H g k l i₀ j₀ O = f O • edgeDifference H g k l i₀ j₀ O₀ := by
      rw [hSwap O, hSwap O₀, hc, smul_neg]
    have he := LinearMap.congr_fun h' (fun r => if r = (l.1, k.1) then matUnit v u else 0)
    simp only [LinearMap.smul_apply, smul_eq_mul, edgeDifference_impulse H g _ _ _ _ hFlip.symm] at he
    apply mul_left_cancel₀ hH₀
    rw [he, mul_left_comm (f O)]
  obtain ⟨k, l, hRect, hkl⟩ := hSupport i₀.1 j₀.1
  have hScale (O : CMatrix Qubit Qubit) (u v : Qubit) (i j : Qubit × B) (hij : i ≠ j) :
      activeHeisenbergBlock g O u v i j = f O * activeHeisenbergBlock g O₀ u v i j := by
    by_cases hH : H i j = 0
    · rw [hSupported O u v i j hij hH, hSupported O₀ u v i j hij hH, mul_zero]
    by_cases hr : (i.1, j.1) = (i₀.1, j₀.1)
    · obtain ⟨z, hz⟩ := hSame O u v j₀.1 i₀.1
      obtain ⟨z₀, hz₀⟩ := hSame O₀ u v j₀.1 i₀.1
      have he := (hScale_pair O k l hkl hRect.symm u v).1
      rw [hz i₀ j₀ hi₀j₀ rfl rfl, hz₀ i₀ j₀ hi₀j₀ rfl rfl, ← mul_assoc] at he
      have hCoeff := mul_right_cancel₀ hH₀ he
      have hi : i.1 = i₀.1 := congrArg (fun p : Qubit × Qubit => p.1) hr
      have hj : j.1 = j₀.1 := congrArg (fun p : Qubit × Qubit => p.2) hr
      rw [hz i j hij hi hj, hz₀ i j hij hi hj, hCoeff, mul_assoc]
    · exact (hScale_pair O i j hH (Ne.symm hr) u v).2
  have hK (O : CMatrix Qubit Qubit) :
      f O = 0 ↔ ∀ u v i j, i ≠ j → activeHeisenbergBlock g O u v i j = 0 := by
    constructor
    · intro hz u v i j hij
      rw [hScale O u v i j hij, hz, zero_mul]
    · intro hz
      rw [hf, hz u₀ v₀ i₀ j₀ hi₀j₀, mul_zero]
  have hU := activeUnitary_of_admitted_lift ctx g (Or.inr hg)
  exact hRef ((hK O₀).mp (observablePullback_ker_criterion g hU (mul_eq_one_comm.mp hU) f hK O₀)
    u₀ v₀ i₀ j₀ hi₀j₀)

/-- Arbitrary-depth separability for a multi-rectangle phase at both sites
with full individual spans and coupled rank at least 15. In particular,
the `15/7/8` profile satisfies the rank premise directly. -/
theorem ctx_clock_rank_ge_fifteen_multirectangle_sep
    (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSupport : ∀ a b : Qubit, ∃ i j, (i.1, j.1) ≠ (a, b) ∧ H i j ≠ 0)
    (hFullA : ∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤)
    (hFullB : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (hRankA : 15 ≤ Module.finrank ℂ (coupledClockSliceSubspace ctx.swap))
    (hRankB : 15 ≤ Module.finrank ℂ (coupledClockSliceSubspace ctx))
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : Density (Qubit × B)) :
    IsPSDProductSum (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ)) := by
  have hNe : H ≠ 0 := by
    obtain ⟨i, j, _, hn⟩ := hSupport 0 0
    intro h
    exact hn (by simp [h])
  refine ctx_clock_diagonal_onesite_sep ctx hFullB hFullA H hH hDiag hNe hKer ?_
    (ctx_clock_siteB_diagonal_of_coupled_codim_le_one ctx H hDiag hKer hSupport hFullB hRankB)
    word hWord ρM
  intro g hg
  exact ctx_clock_siteB_diagonal_of_coupled_codim_le_one ctx.swap H hDiag
    (fun X => (inQuantumShadowKernel_swap_iff ctx X).trans (hKer X)) hSupport hFullA hRankA
    g (localLiftB_mem_swap ctx g hg)

/-- PPT and the literal GIE threshold return for the rank-15
multi-rectangle branch. -/
theorem quantum_model_clock_rank_ge_fifteen_multirectangle_ppt_not_gie
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSupport : ∀ a b : Qubit, ∃ i j, (i.1, j.1) ≠ (a, b) ∧ H i j ≠ 0)
    (hFullA : ∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤)
    (hFullB : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (hRankA : 15 ≤ Module.finrank ℂ (coupledClockSliceSubspace ctx.swap))
    (hRankB : 15 ≤ Module.finrank ℂ (coupledClockSliceSubspace ctx))
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : Density (Qubit × B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ)) :
    (Classification.partialTranspose
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix).PosSemidef ∧
      ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  have hP : (Classification.partialTranspose
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix).PosSemidef := by
    rw [hOut]
    exact isPSDProductSum_ppt (ctx_clock_rank_ge_fifteen_multirectangle_sep ctx H hH hDiag hKer
      hSupport hFullA hFullB hRankA hRankB word hWord ρM)
  exact ⟨hP, not_gie_of_ppt_return m hP⟩


/-- The edge and its reverse in one physical order receive the very same
clocked matter matrix for every admitted word. The kernel fixes their
weighted difference, including for words with letters from both sites. -/
theorem ctx_clock_same_order_pair_readout (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B))
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (i j : Qubit × B) (hij : i ≠ j) (hOrd : i.1 = j.1) (n : ℕ) :
    H i j • nativeMatterReadout W (clockedMatter ctx i.1 i.1 n) (Matrix.single i j 1) =
    H j i • nativeMatterReadout W (clockedMatter ctx i.1 i.1 n) (Matrix.single j i 1) := by
  let X : CMatrix (Qubit × B) (Qubit × B) :=
    H i j • Matrix.single i j 1 - H j i • Matrix.single j i 1
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
    apply (hKer X).mpr
    constructor
    · intro k
      have hz (u v : Qubit × B) (huv : u ≠ v) : Matrix.single u v (1 : ℂ) k k = 0 :=
        Matrix.single_apply_of_ne _ _ _ _ _ (fun h => huv (h.1.trans h.2.symm))
      simp only [X, Matrix.sub_apply, Matrix.smul_apply, hz i j hij, hz j i hij.symm, smul_zero, sub_self]
    · simp only [X, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_mul_single, MulOpposite.op_one, one_smul, smul_eq_mul]
      ring
  have hSupport (k l : Qubit × B) (hne : X k l ≠ 0) : k.1 = i.1 ∧ l.1 = i.1 := by
    by_contra! h
    have h1 : ¬ (i = k ∧ j = l) := by
      rintro ⟨rfl, rfl⟩
      exact h rfl hOrd.symm
    have h2 : ¬ (j = k ∧ i = l) := by
      rintro ⟨he, rfl⟩
      exact h ((congrArg Prod.fst he).symm.trans hOrd.symm) rfl
    exact hne (by simp [X, Matrix.single_apply_of_ne _ _ _ _ _ h1,
      Matrix.single_apply_of_ne _ _ _ _ _ h2])
  let L := nativeMatterReadoutLinear W (clockedMatter ctx i.1 i.1 n)
  have h := ctx_clock_right_supported_annihilation ctx W hW X hX i.1 i.1 hSupport n
  change L X = 0 at h
  change H i j • L (Matrix.single i j 1) = H j i • L (Matrix.single j i 1)
  exact sub_eq_zero.mp (by simpa only [X, map_sub, map_smul] using h)

/-- When a single-order phase has a component of size at least three, full
individual spans suffice for arbitrary-depth separability. An active
letter at either site would contradict the component bound. -/
theorem ctx_clock_single_order_large_component_sep
    (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (a : Qubit) (hSupport : ∀ i j, H i j ≠ 0 → i.1 = a ∧ j.1 = a)
    (hFullA : ∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤)
    (hFullB : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (hρA : (matterMarginalA ctx.ω.matrix).PosDef)
    (hρB : (partialTraceLeftQ ctx.ω.matrix).PosDef)
    (c : GraphComp H hH) (hc : 3 ≤ Fintype.card {i // compOf H hH i = c})
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : Density (Qubit × B)) :
    IsPSDProductSum (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ)) := by
  have hd (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
      (hg : localLiftA g ∈ ctx.G ∨ localLiftB g ∈ ctx.G)
      (O : CMatrix Qubit Qubit) (u v : Qubit) (i j : Qubit × B) (hij : i ≠ j) :
      activeHeisenbergBlock g O u v i j = 0 := by
    by_contra hne
    have h := ctx_clock_single_order_active_component_card_le_two ctx H hH hDiag hKer
      a hSupport hFullA hFullB hρA hρB g hg ⟨O, u, v, i, j, hij, hne⟩ c
    omega
  exact ctx_clock_diagonal_onesite_sep ctx hFullB hFullA H hH hDiag hNe hKer
    (fun g hg => hd g (Or.inl hg)) (fun g hg => hd g (Or.inr hg)) word hWord ρM

/-- At coupled rank at least 15 with full individual spans, any failure
of arbitrary-depth separability requires a single-order phase, a matching
of active edges, and at least one active one-site letter in the context. -/
theorem ctx_clock_rank_ge_fifteen_nonseparable_obstruction
    (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFullA : ∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤)
    (hFullB : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (hRankA : 15 ≤ Module.finrank ℂ (coupledClockSliceSubspace ctx.swap))
    (hRankB : 15 ≤ Module.finrank ℂ (coupledClockSliceSubspace ctx))
    (hρA : (matterMarginalA ctx.ω.matrix).PosDef)
    (hρB : (partialTraceLeftQ ctx.ω.matrix).PosDef)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : Density (Qubit × B))
    (hFail : ¬ IsPSDProductSum (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ))) :
    (∃ a : Qubit, ∀ i j, H i j ≠ 0 → i.1 = a ∧ j.1 = a) ∧
    (∀ c : GraphComp H hH, Fintype.card {i // compOf H hH i = c} ≤ 2) ∧
    ∃ (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))),
      (localLiftA g ∈ ctx.G ∨ localLiftB g ∈ ctx.G) ∧
      ∃ (O : CMatrix Qubit Qubit) (u v : Qubit) (i j : Qubit × B), i ≠ j ∧
        activeHeisenbergBlock g O u v i j ≠ 0 := by
  rcases phase_multirectangle_or_single_order H hH hNe with hMulti | ⟨a, ha⟩
  · exact (hFail (ctx_clock_rank_ge_fifteen_multirectangle_sep ctx H hH hDiag hKer
      hMulti hFullA hFullB hRankA hRankB word hWord ρM)).elim
  have hEx : ∃ (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))),
      (localLiftA g ∈ ctx.G ∨ localLiftB g ∈ ctx.G) ∧
      ∃ (O : CMatrix Qubit Qubit) (u v : Qubit) (i j : Qubit × B), i ≠ j ∧
        activeHeisenbergBlock g O u v i j ≠ 0 := by
    by_contra hn
    apply hFail
    have hd (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
        (hg : localLiftA g ∈ ctx.G ∨ localLiftB g ∈ ctx.G)
        (O : CMatrix Qubit Qubit) (u v : Qubit) (i j : Qubit × B) (hij : i ≠ j) :
        activeHeisenbergBlock g O u v i j = 0 := by
      by_contra hne
      exact hn ⟨g, hg, O, u, v, i, j, hij, hne⟩
    exact ctx_clock_diagonal_onesite_sep ctx hFullB hFullA H hH hDiag hNe hKer
      (fun g hg => hd g (Or.inl hg)) (fun g hg => hd g (Or.inr hg)) word hWord ρM
  obtain ⟨g, hg, hActive⟩ := hEx
  exact ⟨⟨a, ha⟩, ctx_clock_single_order_active_component_card_le_two ctx H hH hDiag hKer
    a ha hFullA hFullB hρA hρB g hg hActive, g, hg, hActive⟩


private theorem trace_pair_tensor (ω : CMatrix Path Path) (E C : CMatrix Qubit Qubit) :
    (ω * (E ⊗ₖ C)).trace = (clockSlicePairing ω C * E).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, clockSlicePairing, siteBSlice, Fin.sum_univ_two]
  ring

private theorem trace_pair_columns (ω : CMatrix Path Path)
    (A D U V E O : CMatrix Qubit Qubit) :
    ((E ⊗ₖ O) * ((A ⊗ₖ U) * ω * (D ⊗ₖ V)ᴴ)).trace =
      (ω * ((Dᴴ * E * A) ⊗ₖ (Vᴴ * O * U))).trace := by
  calc
    _ = ((((E ⊗ₖ O) * (A ⊗ₖ U)) * ω) * (D ⊗ₖ V)ᴴ).trace := by
      simp only [Matrix.mul_assoc]
    _ = ((D ⊗ₖ V)ᴴ * (((E ⊗ₖ O) * (A ⊗ₖ U)) * ω)).trace := Matrix.trace_mul_comm _ _
    _ = (ω * ((D ⊗ₖ V)ᴴ * (E ⊗ₖ O) * (A ⊗ₖ U))).trace := by
      rw [Matrix.trace_mul_comm ω]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul]

omit [DecidableEq B] [Nonempty B] in
private theorem two_letter_factored_column
    (g₀ h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (x k : Qubit × B) (C : CMatrix Qubit Qubit) (z : (Qubit × B) → ℂ)
    (hz : ∀ a b t, g₀ (a,t) (b,x) = z t * C a b) :
    matterBlock (localLiftB h * localLiftA g₀) k x = C ⊗ₖ ∑ t, z t • (show CMatrix Qubit Qubit from fun a b => h (a,k) (b,t)) := by
  rw [matterBlock_mul]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Fintype.sum_prod_type, matterBlock, Matrix.submatrix_apply,
    HeadlineShadowGQFTExclusion.localLiftB_apply, HeadlineShadowGQFTExclusion.localLiftA_apply, hz]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => by ring

set_option maxHeartbeats 1500000 in
/-- The single-order clock version of the mixed two-column identity.
A change of input frame preserving the antisymmetric pair probe can
be removed before using the fixed matter factor on its physical rectangle.
The column hypotheses describe the first letter in that frame. The second
letter is arbitrary at the other site. -/
theorem ctx_clock_same_order_two_letter_identity
    (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B))
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g g₀ h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (F : CMatrix (Qubit × B) (Qubit × B))
    (hFrame : localLiftA g = localLiftA g₀ * ((1 : CMatrix Path Path) ⊗ₖ F))
    (i j : Qubit × B) (hij : i ≠ j) (hOrd : i.1 = j.1)
    (hEdge : H i j ≠ 0) (hSym : H j i = H i j)
    (hSkew :
      let Y : CMatrix (Qubit × B) (Qubit × B) := Matrix.single i j 1 - Matrix.single j i 1
      F * Y * Fᴴ = Y)
    (A D : CMatrix Qubit Qubit) (hA : Aᴴ * A = 1) (hD : Dᴴ * D = 1)
    (u v : (Qubit × B) → ℂ)
    (hColsI : ∀ a b k, g₀ (a,k) (b,i) = u k * A a b)
    (hColsJ : ∀ a b k, g₀ (a,k) (b,j) = v k * D a b)
    (O : CMatrix Qubit Qubit) (n : ℕ) :
    let ω := clockedMatter ctx i.1 i.1 n
    let U k : CMatrix Qubit Qubit := ∑ t, u t • (fun a b => h (a,k) (b,t))
    let V k : CMatrix Qubit Qubit := ∑ t, v t • (fun a b => h (a,k) (b,t))
    let R := Aᴴ * D
    clockSlicePairing ω (∑ k, (V k)ᴴ * O * U k) =
      R * clockSlicePairing ω (∑ k, (U k)ᴴ * O * V k) * R := by
  intro ω U V R
  let W := localLiftB h * localLiftA g
  let W₀ := localLiftB h * localLiftA g₀
  let Y : CMatrix (Qubit × B) (Qubit × B) := Matrix.single i j 1 - Matrix.single j i 1
  have hW : W ∈ ctx.G := ctx.hG_mul _ hh _ hg
  have hRead := ctx_clock_same_order_pair_readout ctx H hKer W hW i j hij hOrd n
  rw [hSym] at hRead
  have hzero : nativeMatterReadout W ω Y = 0 := by
    let L := nativeMatterReadoutLinear W ω
    change L Y = 0
    rw [show Y = Matrix.single i j 1 - Matrix.single j i 1 from rfl, map_sub, sub_eq_zero]
    exact smul_right_injective _ hEdge hRead
  have hW₀ : W = W₀ * ((1 : CMatrix Path Path) ⊗ₖ F) := by
    change localLiftB h * localLiftA g = (localLiftB h * localLiftA g₀) * (1 ⊗ₖ F)
    rw [hFrame, Matrix.mul_assoc]
  have hTransport : (W * (ω ⊗ₖ Y)) * Wᴴ = (W₀ * (ω ⊗ₖ Y)) * W₀ᴴ := by
    let J : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) := (1 : CMatrix Path Path) ⊗ₖ F
    have hJ : J * (ω ⊗ₖ Y) * Jᴴ = ω ⊗ₖ Y := by
      simp only [J, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      rw [show F * Y * Fᴴ = Y from hSkew]
    calc
      _ = W₀ * (J * (ω ⊗ₖ Y) * Jᴴ) * W₀ᴴ := by
        rw [hW₀, Matrix.conjTranspose_mul]
        simp only [J, Matrix.mul_assoc]
      _ = _ := by rw [hJ]
  have hzero₀ : nativeMatterReadout W₀ ω Y = 0 := by
    change partialTraceRight ((W₀ * (ω ⊗ₖ Y)) * W₀ᴴ) = 0
    rw [← hTransport]
    exact hzero
  have hPair : nativeMatterReadout W₀ ω (Matrix.single i j 1) =
      nativeMatterReadout W₀ ω (Matrix.single j i 1) := by
    let L := nativeMatterReadoutLinear W₀ ω
    change L (Matrix.single i j 1) = L (Matrix.single j i 1)
    change L Y = 0 at hzero₀
    exact sub_eq_zero.mp (by simpa only [Y, map_sub] using hzero₀)
  rw [nativeMatterReadout_single, nativeMatterReadout_single] at hPair
  dsimp only [W₀] at hPair
  simp_rw [two_letter_factored_column g₀ h i _ A u hColsI,
    two_letter_factored_column g₀ h j _ D v hColsJ] at hPair
  change (∑ k, (A ⊗ₖ U k) * ω * (D ⊗ₖ V k)ᴴ) =
    ∑ k, (D ⊗ₖ V k) * ω * (A ⊗ₖ U k)ᴴ at hPair
  have hTrace (E : CMatrix Qubit Qubit) :
      (clockSlicePairing ω (∑ k, (V k)ᴴ * O * U k) * E).trace =
      (clockSlicePairing ω (∑ k, (U k)ᴴ * O * V k) * (R * E * R)).trace := by
    let Q := D * E * Aᴴ
    have hLeft : Dᴴ * Q * A = E := by
      calc _ = (Dᴴ * D) * E * (Aᴴ * A) := by simp only [Q, Matrix.mul_assoc]
           _ = _ := by rw [hD, hA, Matrix.one_mul, Matrix.mul_one]
    have hRight : Aᴴ * Q * D = R * E * R := by simp only [Q, R, Matrix.mul_assoc]
    have he := congrArg (fun M : CMatrix Path Path => ((Q ⊗ₖ O) * M).trace) hPair
    simp only [Matrix.mul_sum, Matrix.trace_sum, trace_pair_columns, hLeft, hRight] at he
    have hSum (E : CMatrix Qubit Qubit) (K : (Qubit × B) → CMatrix Qubit Qubit) :
        (E ⊗ₖ ∑ k, K k) = ∑ k, E ⊗ₖ K k := by
      ext r s
      simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
    rw [← trace_pair_tensor, ← trace_pair_tensor, hSum, hSum]
    simpa only [Matrix.mul_sum, Matrix.trace_sum] using he
  ext a b
  let E := Matrix.single b a (1 : ℂ)
  let K := clockSlicePairing ω (∑ k, (U k)ᴴ * O * V k)
  have he := hTrace E
  change _ = (K * (R * E * R)).trace at he
  have hCycle : (K * (R * E * R)).trace = ((R * K * R) * E).trace := by
    calc
      _ = (K * R * E * R).trace := by simp only [Matrix.mul_assoc]
      _ = (R * (K * R * E)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hCycle] at he
  dsimp only [E, K] at he
  simpa [Matrix.trace_mul_single] using he


/-- The active-qubit matrix at a fixed output and input mediator label. -/
def siteBBlock
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (i j : Qubit × B) :
    CMatrix Qubit Qubit :=
  fun u v => g (u,i) (v,j)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem localLiftB_matterBlock
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (i j : Qubit × B) :
    matterBlock (localLiftB g) i j = (1 : CMatrix Qubit Qubit) ⊗ₖ siteBBlock g i j := by
  ext ⟨a,u⟩ ⟨b,v⟩
  simp [matterBlock, siteBBlock, Matrix.kroneckerMap_apply, Matrix.one_apply]

private theorem clock_conjugate_matterBlock (ctx : QuantumContext B) (n : ℕ)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (i j : Qubit × B) :
    let V := sharedTemporalOp (B := B) ctx.LA ctx.LB ^ n
    matterBlock (V * W * Vᴴ) i j =
      ((ctx.LA i.1 ^ n) ⊗ₖ (ctx.LB i.1 ^ n)) * matterBlock W i j *
        ((ctx.LA j.1 ^ n) ⊗ₖ (ctx.LB j.1 ^ n))ᴴ := by
  intro V
  have hLeft (k : Qubit × B) : matterBlock (V * W) i k =
      (ctx.LA i.1 ⊗ₖ ctx.LB i.1) ^ n * matterBlock W i k := by
    rw [matterBlock_mul, Finset.sum_eq_single i]
    · simp only [V, temporal_pow_block, if_true]
    · intro t _ ht
      simp [V, temporal_pow_block, ht.symm]
    · simp
  rw [matterBlock_mul, Finset.sum_eq_single j]
  · rw [hLeft, matterBlock_adjoint]
    simp only [V, temporal_pow_block, if_true, two_qubit_kronecker_pow]
  · intro t _ ht
    rw [matterBlock_adjoint]
    have hz : matterBlock V j t = 0 := by simp [V, temporal_pow_block, ht.symm]
    rw [hz, Matrix.conjTranspose_zero, Matrix.mul_zero]
  · simp

/-- The exact two-sided clock formula. On a cross-order transition the
spectator contributes `LA(i)^n * (LA(j)^n)ᴴ`. -/
theorem ctx_clock_conjugated_siteB_block (ctx : QuantumContext B) (n : ℕ)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (i j : Qubit × B) :
    let V := sharedTemporalOp (B := B) ctx.LA ctx.LB ^ n
    matterBlock (V * localLiftB g * Vᴴ) i j =
      (ctx.LA i.1 ^ n * (ctx.LA j.1 ^ n)ᴴ) ⊗ₖ
        (ctx.LB i.1 ^ n * siteBBlock g i j * (ctx.LB j.1 ^ n)ᴴ) := by
  dsimp only
  rw [clock_conjugate_matterBlock, localLiftB_matterBlock, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

private theorem qubit_tensor_spectator_scalar (S C E : CMatrix Qubit Qubit) (hC : C ≠ 0)
    (h : S ⊗ₖ C = (1 : CMatrix Qubit Qubit) ⊗ₖ E) : ∃ μ : ℂ, S = μ • 1 := by
  have hEx : ∃ u v, C u v ≠ 0 := by
    by_contra! hz
    exact hC (Matrix.ext hz)
  obtain ⟨u, v, huv⟩ := hEx
  refine ⟨E u v / C u v, ?_⟩
  ext a b
  apply mul_right_cancel₀ huv
  have he := congrFun (congrFun h (a,u)) (b,v)
  change S a b * C u v = (1 : CMatrix Qubit Qubit) a b * E u v at he
  rw [he, Matrix.smul_apply, smul_eq_mul, mul_comm (_ / _), mul_assoc, div_mul_cancel₀ _ huv]

private theorem clock_spectator_ne_scalar (ctx : QuantumContext B)
    (a b : Qubit) (hab : a ≠ b) (μ : ℂ) : ctx.LA a * (ctx.LA b)ᴴ ≠ μ • 1 := by
  intro h
  have he : ctx.LA a = μ • ctx.LA b := by
    have he := congrArg (fun M : CMatrix Qubit Qubit => M * ctx.LA b) h
    simpa only [Matrix.mul_assoc, (ctx.hLA_unit b).1, Matrix.mul_one, Matrix.smul_mul,
      Matrix.one_mul] using he
  have hc (c : Qubit) : c = 0 ∨ c = 1 := by fin_cases c <;> decide
  rcases hc a with rfl | rfl <;> rcases hc b with rfl | rfl
  · exact hab rfl
  · exact ctx.hTO_not_prop.1 μ he
  · have hμ : μ ≠ 0 := by
      intro hz
      simp only [hz, zero_smul] at he
      have h := (ctx.hLA_unit 1).1
      rw [he, Matrix.mul_zero] at h
      exact zero_ne_one h
    have hswap : ctx.LA 0 = μ⁻¹ • ctx.LA 1 := by rw [he, smul_smul, inv_mul_cancel₀ hμ, one_smul]
    exact ctx.hTO_not_prop.1 μ⁻¹ hswap
  · exact hab rfl

/-- Preserving physical order gives an admitted one-site clock conjugate
at every power, with the same input and output label blocks. -/
theorem ctx_clock_conjugate_order_preserving_siteB (ctx : QuantumContext B) (n : ℕ)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftB g ∈ ctx.G)
    (hOrder : ∀ i j, i.1 ≠ j.1 → siteBBlock g i j = 0) :
    let g' : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) :=
      fun x y => (ctx.LB x.2.1 ^ n * siteBBlock g x.2 y.2 * (ctx.LB y.2.1 ^ n)ᴴ) x.1 y.1
    localLiftB g' ∈ ctx.G ∧
      sharedTemporalOp ctx.LA ctx.LB ^ n * localLiftB g *
        (sharedTemporalOp ctx.LA ctx.LB ^ n)ᴴ = localLiftB g' := by
  intro g'
  let V := sharedTemporalOp (B := B) ctx.LA ctx.LB ^ n
  have heq : ∀ i j, matterBlock (V * localLiftB g * Vᴴ) i j =
      matterBlock (localLiftB g') i j := by
    intro i j
    rw [ctx_clock_conjugated_siteB_block, localLiftB_matterBlock]
    change _ = _ ⊗ₖ (ctx.LB i.1 ^ n * siteBBlock g i j * (ctx.LB j.1 ^ n)ᴴ)
    by_cases h : i.1 = j.1
    · rw [← h, mul_eq_one_comm.mp (local_power_adjoint_mul _ (ctx.hLA_unit i.1).1 n)]
    · simp [hOrder i j h]
  have he : V * localLiftB g * Vᴴ = localLiftB g' := by
    ext ⟨p,i⟩ ⟨q,j⟩
    exact congrFun (congrFun (heq i j) p) q
  have hV := temporal_power_mem ctx n
  exact ⟨he ▸ ctx.hG_mul _ (ctx.hG_mul _ hV _ hg) _ (ctx.hG_adj _ hV), he⟩

/-- A one-step conjugate can remain on Site B only when the input gate
preserves physical order. This uses the context's spectator
nonproportionality guard. -/
theorem ctx_clock_conjugate_siteB_preserves_order (ctx : QuantumContext B)
    (g g' : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hLift : sharedTemporalOp ctx.LA ctx.LB * localLiftB g *
      (sharedTemporalOp ctx.LA ctx.LB)ᴴ = localLiftB g') :
    ∀ i j, i.1 ≠ j.1 → siteBBlock g i j = 0 := by
  intro i j hij
  by_contra hne
  let C := ctx.LB i.1 * siteBBlock g i j * (ctx.LB j.1)ᴴ
  have hC : C ≠ 0 := by
    intro h0
    apply hne
    calc siteBBlock g i j = (ctx.LB i.1)ᴴ * C * ctx.LB j.1 := by
           simp only [C, Matrix.mul_assoc, (ctx.hLB_unit j.1).1, Matrix.mul_one]
           rw [← Matrix.mul_assoc, (ctx.hLB_unit i.1).1, Matrix.one_mul]
         _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  have he := ctx_clock_conjugated_siteB_block ctx 1 g i j
  simp only [pow_one, hLift, localLiftB_matterBlock] at he
  obtain ⟨μ, hμ⟩ := qubit_tensor_spectator_scalar _ C _ hC he.symm
  exact clock_spectator_ne_scalar ctx i.1 j.1 hij μ hμ


omit [Nonempty B] in
private theorem framed_matrix_unit_apply
    (F : CMatrix (Qubit × B) (Qubit × B)) (i j r s : Qubit × B) :
    (F * Matrix.single i j (1 : ℂ) * Fᴴ) r s = F r i * star (F s j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_single_apply_same, Matrix.conjTranspose_apply, mul_one]
  · intro k _ hk
    rw [Matrix.mul_single_apply_of_ne (1 : ℂ) i j r k hk F, zero_mul]
  · simp

/-- A component-preserving frame sends a probe between distinct components
to the kernel, supported on the physical order rectangle of its two labels. -/
theorem ctx_single_order_framed_cross_component_probe (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (a : Qubit) (hSupport : ∀ i j, H i j ≠ 0 → i.1 = a ∧ j.1 = a)
    (F : CMatrix (Qubit × B) (Qubit × B))
    (hF : ∀ r s, compOf H hH r ≠ compOf H hH s → F r s = 0)
    (i j : Qubit × B) (hij : compOf H hH i ≠ compOf H hH j) :
    let X : CMatrix (Qubit × B) (Qubit × B) := F * Matrix.single i j 1 * Fᴴ
    InQuantumShadowKernel ctx.ω.matrix ctx.T X ∧
      (∀ r s, X r s ≠ 0 → r.1 = i.1 ∧ s.1 = j.1) := by
  intro X
  have hSame (r s : Qubit × B) (hn : X r s ≠ 0) :
      compOf H hH r = compOf H hH i ∧ compOf H hH s = compOf H hH j := by
    rw [show X r s = F r i * star (F s j) from framed_matrix_unit_apply F i j r s] at hn
    refine ⟨?_, ?_⟩
    · by_contra hr
      exact hn (by rw [hF r i hr, zero_mul])
    · by_contra hs
      exact hn (by rw [hF s j hs, star_zero, mul_zero])
  constructor
  · apply (hKer X).mpr
    constructor
    · intro r
      by_contra hn
      obtain ⟨hr, hs⟩ := hSame r r hn
      exact hij (hr.symm.trans hs)
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
      by_cases hn : X s r = 0
      · rw [hn, mul_zero]
      · obtain ⟨hs, hr⟩ := hSame s r hn
        have hEq : H r s = 0 := by
          by_contra hne
          have hrs : compOf H hH r = compOf H hH s := by
            by_cases h : r = s
            · subst s; rfl
            · exact (compOf_eq_iff H hH r s).mpr (Relation.ReflTransGen.single ⟨h, hne⟩)
          exact hij (hs.symm.trans (hrs.symm.trans hr))
        rw [hEq, zero_mul]
  · intro r s hn
    obtain ⟨hr, hs⟩ := hSame r s hn
    have hOrd (x y : Qubit × B) (hxy : compOf H hH x = compOf H hH y) : x.1 = y.1 := by
      rcases single_order_phase_component_support H hH a hSupport hxy with e | ⟨hx, hy⟩
      · exact congrArg Prod.fst e
      · exact hx.trans hy.symm
    exact ⟨hOrd r i hr, hOrd s j hs⟩

omit [DecidableEq B] [Nonempty B] in
private theorem trace_pair_tensor_sum (ω : CMatrix Path Path)
    (E : CMatrix Qubit Qubit) (K : (Qubit × B) → CMatrix Qubit Qubit) :
    (clockSlicePairing ω (∑ k, K k) * E).trace = ∑ k, (ω * (E ⊗ₖ K k)).trace := by
  have he : (E ⊗ₖ ∑ k, K k) = ∑ k, E ⊗ₖ K k := by
    ext r s
    simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  rw [← trace_pair_tensor, he, Matrix.mul_sum, Matrix.trace_sum]

set_option maxHeartbeats 1200000 in
/-- The off-component half of the mixed-word comparison from §4.
The input frame respects the phase components, and the first letter's
two frame columns are factored. Full clock span on the rectangle of
the two components makes the opposite-site comparison vanish. -/
theorem ctx_clock_two_letter_cross_component_zero (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (a : Qubit) (hSupport : ∀ i j, H i j ≠ 0 → i.1 = a ∧ j.1 = a)
    (g g₀ h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (F : CMatrix (Qubit × B) (Qubit × B)) (hUnit : Fᴴ * F = 1)
    (hFrame : localLiftA g = localLiftA g₀ * ((1 : CMatrix Path Path) ⊗ₖ Fᴴ))
    (hF : ∀ r s, compOf H hH r ≠ compOf H hH s → F r s = 0)
    (i j : Qubit × B) (hij : compOf H hH i ≠ compOf H hH j)
    (hFull : matterClockSliceSubspace ctx i.1 j.1 = ⊤)
    (A D : CMatrix Qubit Qubit) (hA : Aᴴ * A = 1) (hD : Dᴴ * D = 1)
    (u v : (Qubit × B) → ℂ)
    (hColsI : ∀ a b k, g₀ (a,k) (b,i) = u k * A a b)
    (hColsJ : ∀ a b k, g₀ (a,k) (b,j) = v k * D a b)
    (O : CMatrix Qubit Qubit) :
    let U k : CMatrix Qubit Qubit := ∑ t, u t • (fun a b => h (a,k) (b,t))
    let V k : CMatrix Qubit Qubit := ∑ t, v t • (fun a b => h (a,k) (b,t))
    ∑ k, (V k)ᴴ * O * U k = 0 := by
  intro U V
  let K := ∑ k, (V k)ᴴ * O * U k
  apply clockSlicePairing_injective_at_zero ctx i.1 j.1 hFull K
  intro n
  let W := localLiftB h * localLiftA g
  let W₀ := localLiftB h * localLiftA g₀
  let E : CMatrix (Qubit × B) (Qubit × B) := Matrix.single i j 1
  let X := F * E * Fᴴ
  let ω := clockedMatter ctx i.1 j.1 n
  have hW : W ∈ ctx.G := ctx.hG_mul _ hh _ hg
  obtain ⟨hX, hRect⟩ := ctx_single_order_framed_cross_component_probe ctx H hH hKer
    a hSupport F hF i j hij
  have hAnn := ctx_clock_right_supported_annihilation ctx W hW X hX i.1 j.1 hRect n
  have hW₀ : W = W₀ * ((1 : CMatrix Path Path) ⊗ₖ Fᴴ) := by
    change localLiftB h * localLiftA g = (localLiftB h * localLiftA g₀) * (1 ⊗ₖ Fᴴ)
    rw [hFrame, Matrix.mul_assoc]
  have hFconj : Fᴴ * X * F = E := by
    calc _ = (Fᴴ * F) * E * (Fᴴ * F) := by simp only [X, Matrix.mul_assoc]
         _ = _ := by rw [hUnit, Matrix.one_mul, Matrix.mul_one]
  have hAnn₀ : nativeMatterReadout W₀ ω (Matrix.single i j 1) = 0 := by
    change partialTraceRight (W * (ω ⊗ₖ X) * Wᴴ) = 0 at hAnn
    let J : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) := (1 : CMatrix Path Path) ⊗ₖ Fᴴ
    have hJ : J * (ω ⊗ₖ X) * Jᴴ = ω ⊗ₖ E := by
      simp only [J, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        Matrix.conjTranspose_conjTranspose, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        Matrix.mul_one, hFconj]
    have he : W * (ω ⊗ₖ X) * Wᴴ = W₀ * (ω ⊗ₖ E) * W₀ᴴ := by
      rw [← hJ, hW₀, Matrix.conjTranspose_mul]
      simp only [J, Matrix.mul_assoc]
    rw [he] at hAnn
    exact hAnn
  rw [nativeMatterReadout_single] at hAnn₀
  dsimp only [W₀] at hAnn₀
  simp_rw [two_letter_factored_column g₀ h i _ A u hColsI,
    two_letter_factored_column g₀ h j _ D v hColsJ] at hAnn₀
  change (∑ k, (A ⊗ₖ U k) * ω * (D ⊗ₖ V k)ᴴ) = 0 at hAnn₀
  have hTrace (P : CMatrix Qubit Qubit) : (clockSlicePairing ω K * P).trace = 0 := by
    let Q := D * P * Aᴴ
    have hQ : Dᴴ * Q * A = P := by
      calc _ = (Dᴴ * D) * P * (Aᴴ * A) := by simp only [Q, Matrix.mul_assoc]
           _ = _ := by rw [hD, hA, Matrix.one_mul, Matrix.mul_one]
    have he := congrArg (fun M : CMatrix Path Path => ((Q ⊗ₖ O) * M).trace) hAnn₀
    simp only [Matrix.mul_sum, Matrix.trace_sum, trace_pair_columns, hQ,
      Matrix.mul_zero, Matrix.trace_zero] at he
    rw [show (clockSlicePairing ω K * P).trace =
      ∑ k, (ω * (P ⊗ₖ ((V k)ᴴ * O * U k))).trace from trace_pair_tensor_sum ω P _]
    exact he
  ext x y
  simpa [Matrix.trace_mul_single] using hTrace (Matrix.single y x 1)


omit [Nonempty B] in
private theorem partialTraceRight_mediator_frame
    (F : CMatrix (Qubit × B) (Qubit × B)) (hF : Fᴴ * F = 1)
    (Z : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) :
    let J := (1 : CMatrix Path Path) ⊗ₖ F
    partialTraceRight (J * Z * Jᴴ) = partialTraceRight Z := by
  intro J
  have h (O : CMatrix Path Path) :
      (O * partialTraceRight (J * Z * Jᴴ)).trace =
        (O * partialTraceRight Z).trace := by
    rw [← trace_partialTrace_pairing, ← trace_partialTrace_pairing]
    let E := O ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))
    have he : Jᴴ * E * J = E := by
      simp only [J, E, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hF]
    change (E * (J * Z * Jᴴ)).trace = _
    calc _ = (E * J * Z * Jᴴ).trace := by simp only [Matrix.mul_assoc]
         _ = (Jᴴ * (E * J * Z)).trace := Matrix.trace_mul_comm _ _
         _ = ((Jᴴ * E * J) * Z).trace := by simp only [Matrix.mul_assoc]
         _ = _ := by rw [he]
  ext i j
  simpa [Matrix.trace_single_mul] using h (Matrix.single j i 1)

omit [Nonempty B] in
/-- A shared mediator frame permits different permutations for the
letters. The word still has a single product matter action at each input
label and a separable readout for every positive mediator matrix. -/
theorem localCircuit_common_frame_permutations_sep
    (F : CMatrix (Qubit × B) (Qubit × B)) (hF : Fᴴ * F = 1)
    (ω : CMatrix Path Path) (hSep : IsPSDProductSum ω)
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef)
    (word : List (LocalLetter B))
    (hLetters : ∀ l ∈ word,
      ∃ (π : Equiv.Perm (Qubit × B)) (A D : (Qubit × B) → CMatrix Qubit Qubit),
        ∀ (p q : Path) (i j : Qubit × B),
          (((1 : CMatrix Path Path) ⊗ₖ F)ᴴ * l.toMatrix * ((1 : CMatrix Path Path) ⊗ₖ F))
            (p,i) (q,j) = if i = π j then (A j ⊗ₖ D j) p q else 0) :
    IsPSDProductSum (partialTraceRight (localCircuit word * (ω ⊗ₖ ρ) * (localCircuit word)ᴴ)) := by
  let J := (1 : CMatrix Path Path) ⊗ₖ F
  have hJ : Jᴴ * J = 1 := by
    simp only [J, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, hF, Matrix.one_kronecker_one]
  have hJ' : J * Jᴴ = 1 := mul_eq_one_comm.mp hJ
  have hWord : ∃ (π : Equiv.Perm (Qubit × B)) (A D : (Qubit × B) → CMatrix Qubit Qubit),
      Jᴴ * localCircuit word * J = labelMatrix π (fun j => A j ⊗ₖ D j) := by
    induction word with
    | nil =>
      refine ⟨Equiv.refl _, fun _ => 1, fun _ => 1, ?_⟩
      simp only [localCircuit, Matrix.mul_one, hJ, Matrix.one_kronecker_one, labelMatrix_one]
    | cons l word ih =>
      obtain ⟨π, U, V, hTail⟩ := ih (fun k hk => hLetters k (List.mem_cons_of_mem _ hk))
      obtain ⟨σ, C, E, hEntry⟩ := hLetters l (List.mem_cons_self ..)
      have hL : Jᴴ * l.toMatrix * J = labelMatrix σ (fun j => C j ⊗ₖ E j) := by
        ext ⟨p,i⟩ ⟨q,j⟩
        exact hEntry p q i j
      refine ⟨σ.trans π, (fun j => U (σ j) * C j), (fun j => V (σ j) * E j), ?_⟩
      calc
        _ = (Jᴴ * localCircuit word * J) * (Jᴴ * l.toMatrix * J) := by
          rw [localCircuit]
          symm
          calc
            _ = Jᴴ * localCircuit word * (J * Jᴴ) * l.toMatrix * J := by
              simp only [Matrix.mul_assoc]
            _ = _ := by rw [hJ', Matrix.mul_one, Matrix.mul_assoc (Jᴴ)]
        _ = _ := by rw [hTail, hL, labelMatrix_mul]; simp only [← Matrix.mul_kronecker_mul]
  obtain ⟨π, U, V, h⟩ := hWord
  let W := labelMatrix π (fun j => U j ⊗ₖ V j)
  let ρ₀ := Fᴴ * ρ * F
  have hρ₀ : ρ₀.PosSemidef := by
    simpa only [ρ₀, Matrix.conjTranspose_conjTranspose] using hρ.mul_mul_conjTranspose_same Fᴴ
  have hIn : Jᴴ * (ω ⊗ₖ ρ) * J = ω ⊗ₖ ρ₀ := by
    simp only [J, ρ₀, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hW : localCircuit word = J * W * Jᴴ := by
    change Jᴴ * localCircuit word * J = W at h
    calc _ = (J * Jᴴ) * localCircuit word * (J * Jᴴ) := by rw [hJ', Matrix.one_mul, Matrix.mul_one]
         _ = _ := by rw [← h]; simp only [Matrix.mul_assoc]
  have hOutput :
      partialTraceRight (localCircuit word * (ω ⊗ₖ ρ) * (localCircuit word)ᴴ) =
        partialTraceRight (W * (ω ⊗ₖ ρ₀) * Wᴴ) := by
    rw [hW, ← hIn]
    have he :
        J * W * Jᴴ * (ω ⊗ₖ ρ) * (J * W * Jᴴ)ᴴ =
          J * (W * (Jᴴ * (ω ⊗ₖ ρ) * J) * Wᴴ) * Jᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [he]
    exact partialTraceRight_mediator_frame F hF _
  have hRead :
      partialTraceRight (W * (ω ⊗ₖ ρ₀) * Wᴴ) =
        ∑ j, (ρ₀ j j).re • ((U j ⊗ₖ V j) * ω * (U j ⊗ₖ V j)ᴴ) := by
    ext p q
    change (∑ i, (W * (ω ⊗ₖ ρ₀) * Wᴴ) (p,i) (q,i)) = _
    rw [← Equiv.sum_comp π]
    simp only [W, labelMatrix_conj_readout_block, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : ρ₀ j j = ((ρ₀ j j).re : ℂ) := by
      apply Complex.ext
      · simp
      · simpa using (Complex.nonneg_iff.mp (hρ₀.diag_nonneg (i := j))).2.symm
    rw [← hj]
  rw [hOutput, hRead]
  refine Finset.sum_induction _ IsPSDProductSum
    (fun _ _ hx hy => isPSDProductSum_add hx hy) isPSDProductSum_zero fun i _ => ?_
  exact isPSDProductSum_smul (Complex.nonneg_iff.mp (hρ₀.diag_nonneg (i := i))).1
    (isPSDProductSum_conj_local (U i) (V i) hSep)


private theorem factored_frame_columns
    {C : Type*} [Fintype C] [DecidableEq C] (T : CMatrix C C) (hT : T * Tᴴ = 1)
    (d e : C → ℂ) (i : C) :
    ∑ r : C, (∑ j : C, T j r * d j * e j) * star (T i r) = d i * e i := by
  calc
    _ = ∑ r : C, ∑ j : C, (T j r * d j * e j) * star (T i r) := by
      simp only [Finset.sum_mul]
    _ = ∑ j : C, (T * Tᴴ) j i * d j * e j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ => by ring
    _ = _ := by simp [hT, Matrix.one_apply, ite_mul]

/-- The admitted one-site orbit gives a simultaneous unitary input
frame with one block per phase component and a product column on
every frame label. The frame belongs to the chosen gate. -/
theorem ctx_siteB_component_column_frame (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftB g ∈ ctx.G)
    (hL : ∀ O u v, InStrictB2L H (activeHeisenbergBlock g O u v)) :
    ∃ (F V : CMatrix (Qubit × B) (Qubit × B)) (A : (Qubit × B) → CMatrix Qubit Qubit),
      Fᴴ * F = 1 ∧
      (∀ r s, compOf H hH r ≠ compOf H hH s → F r s = 0) ∧
      (∀ i, (A i)ᴴ * A i = 1) ∧
      ∀ a b k i, (g * ((1 : CMatrix Qubit Qubit) ⊗ₖ F)) (a,k) (b,i) = V k i * A i a b := by
  let M := Qubit × B
  let c := compOf H hH
  let C (d : GraphComp H hH) := {i : M // c i = d}
  have hex (d : GraphComp H hH) :
      ∃ (T : CMatrix (C d) (C d)) (E : CMatrix (C d) M) (A : C d → CMatrix Qubit Qubit),
        Tᴴ * T = 1 ∧ E * Eᴴ = 1 ∧ (∀ j, (A j)ᴴ * A j = 1) ∧
        ∀ (r a : Qubit) (k : M) (i : C d),
          g (r,k) (a,i.val) = ∑ j : C d, T j i * A j r a * E j k :=
    ctx_siteB_unitary_choi_component_frame ctx H hH hDiag g hg hL d
  choose T E A specification using hex
  have hT (d : GraphComp H hH) : T d * (T d)ᴴ = 1 :=
    mul_eq_one_comm.mp (specification d).1
  let ex := (Equiv.sigmaFiberEquiv c).symm
  let F₀ := Matrix.blockDiagonal' (fun d => (T d)ᴴ)
  let F : CMatrix M M := F₀.submatrix ex ex
  have hF₀ : F₀ᴴ * F₀ = 1 := by
    simp only [F₀, Matrix.blockDiagonal'_conjTranspose, Matrix.conjTranspose_conjTranspose,
      ← Matrix.blockDiagonal'_mul, hT]
    exact Matrix.blockDiagonal'_one
  have hF : Fᴴ * F = 1 := by
    change (F₀.submatrix ex ex)ᴴ * (F₀.submatrix ex ex) = 1
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ ex ex ex, hF₀]
    exact Matrix.submatrix_one_equiv ex
  have hFsame (d : GraphComp H hH) (r s : C d) :
      F r.val s.val = star (T d s r) := by
    have he (x : C d) : ex x.val = (⟨d, x⟩ : Σ d, C d) :=
      ex.apply_eq_iff_eq_symm_apply.mpr rfl
    change F₀ (ex r.val) (ex s.val) = _
    rw [he r, he s]
    exact Matrix.blockDiagonal'_apply_eq (fun d => (T d)ᴴ) d r s
  have hFoff (r s : M) (hne : c r ≠ c s) : F r s = 0 := by
    change F₀ ⟨c r, ⟨r, rfl⟩⟩ ⟨c s, ⟨s, rfl⟩⟩ = 0
    exact Matrix.blockDiagonal'_apply_ne _ _ _ hne
  let V (k i : M) := E (c i) ⟨i, rfl⟩ k
  let U (i : M) := A (c i) ⟨i, rfl⟩
  refine ⟨F, V, U, hF, hFoff, fun i => (specification (c i)).2.2.1 _, ?_⟩
  intro a b k i
  let d := c i
  let x : C d := ⟨i, rfl⟩
  have hMul :
      (g * ((1 : CMatrix Qubit Qubit) ⊗ₖ F)) (a,k) (b,i) =
        ∑ r : M, g (a,k) (b,r) * F r i := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, ite_mul]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [hMul, ← Equiv.sum_comp (Equiv.sigmaFiberEquiv c)]
  change (∑ y : Σ d, C d, g (a,k) (b,y.2.val) * F y.2.val i) = _
  rw [Fintype.sum_sigma (fun y : Σ d, C d => g (a,k) (b,y.2.val) * F y.2.val i),
    Finset.sum_eq_single d]
  · change (∑ r : C d, g (a,k) (b,r.val) * F r.val x.val) = _
    simp_rw [(specification d).2.2.2 a b k, hFsame d _ x]
    change _ = E d x k * A d x a b
    rw [factored_frame_columns (T d) (hT d) (fun j => A d j a b) (fun j => E d j k) x, mul_comm]
  · intro d' _ hne
    apply Finset.sum_eq_zero
    intro r _
    have hr : c r.val ≠ c i := fun e => hne (r.property.symm.trans e)
    change g (a,k) (b,r.val) * F r.val i = 0
    rw [hFoff _ _ hr, mul_zero]
  · simp

/-- The off-component comparison for admitted letters without a supplied
input frame. The frame is built from the first letter's component Choi
column factorizations. -/
theorem ctx_clock_single_order_two_letter_block_diag (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (a : Qubit) (hSupport : ∀ i j, H i j ≠ 0 → i.1 = a ∧ j.1 = a)
    (hFullA : ∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤)
    (hFullB : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G) :
    ∃ (F V : CMatrix (Qubit × B) (Qubit × B)) (A : (Qubit × B) → CMatrix Qubit Qubit),
      Fᴴ * F = 1 ∧
      (∀ r s, compOf H hH r ≠ compOf H hH s → F r s = 0) ∧
      (∀ i, (A i)ᴴ * A i = 1) ∧
      (∀ a b k i, (g * ((1 : CMatrix Qubit Qubit) ⊗ₖ F)) (a,k) (b,i) = V k i * A i a b) ∧
      ∀ (i j : Qubit × B), compOf H hH i ≠ compOf H hH j → ∀ O : CMatrix Qubit Qubit,
        let U (k : Qubit × B) (i : Qubit × B) : CMatrix Qubit Qubit :=
          ∑ t, V t i • (fun a b => h (a,k) (b,t))
        ∑ k, (U k j)ᴴ * O * U k i = 0 := by
  have hgL := (ctx_clock_single_order_global_entrywise_in_L ctx H hDiag hKer a hSupport hFullA
    hFullB).1 g hg
  obtain ⟨F, V, A, hF, hSupp, hA, hCols⟩ := ctx_siteB_component_column_frame
    ctx.swap H hH hDiag g (localLiftB_mem_swap ctx g hg) hgL
  refine ⟨F, V, A, hF, hSupp, hA, hCols, ?_⟩
  intro i j hij O
  let g₀ := g * ((1 : CMatrix Qubit Qubit) ⊗ₖ F)
  have hFrame : localLiftA g = localLiftA g₀ * ((1 : CMatrix Path Path) ⊗ₖ Fᴴ) := by
    dsimp only [g₀]
    rw [← HeadlineShadowGQFTExclusion.localLiftA_mul, localLiftA_kronecker, Matrix.one_kronecker_one,
      Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, mul_eq_one_comm.mp hF,
      Matrix.one_mul, Matrix.one_kronecker_one, Matrix.mul_one]
  exact ctx_clock_two_letter_cross_component_zero ctx H hH hKer a hSupport g g₀ h hg hh
    F hF hFrame hSupp i j hij (hFullB i.1 j.1) (A i) (A j) (hA i) (hA j)
    (fun k => V k i) (fun k => V k j) (fun a b k => hCols a b k i) (fun a b k => hCols a b k j) O


/-- Every mediator matrix supported within the phase components of a
single-order phase commutes with the shared clock. This applies to the
component projectors and to changes of input frame. -/
theorem ctx_clock_commutes_single_order_component_matrix (ctx : QuantumContext B) (n : ℕ)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (a : Qubit) (hSupport : ∀ i j, H i j ≠ 0 → i.1 = a ∧ j.1 = a)
    (F : CMatrix (Qubit × B) (Qubit × B))
    (hF : ∀ i j, compOf H hH i ≠ compOf H hH j → F i j = 0) :
    Commute (sharedTemporalOp (B := B) ctx.LA ctx.LB ^ n) ((1 : CMatrix Path Path) ⊗ₖ F) := by
  let V := sharedTemporalOp (B := B) ctx.LA ctx.LB ^ n
  let J := (1 : CMatrix Path Path) ⊗ₖ F
  show V * J = J * V
  have hs (i j : Qubit × B) : matterBlock (V * J) i j = matterBlock (J * V) i j := by
    rw [matterBlock_mul, matterBlock_mul, Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · have hi : matterBlock V i i = (ctx.LA i.1 ⊗ₖ ctx.LB i.1) ^ n := by
          simp [V, temporal_pow_block]
        have hj : matterBlock V j j = (ctx.LA j.1 ⊗ₖ ctx.LB j.1) ^ n := by
          simp [V, temporal_pow_block]
        rw [hi, hj]
        change _ * matterBlock ((1 : CMatrix Path Path) ⊗ₖ F) i j = _
        rw [show matterBlock J i j = F i j • (1 : CMatrix Path Path) from matterBlock_kronecker _ _ _ _]
        by_cases hh : compOf H hH i = compOf H hH j
        · have hOrd : i.1 = j.1 := by
            rcases single_order_phase_component_support H hH a hSupport hh with e | ⟨hi, hj⟩
            · exact congrArg Prod.fst e
            · exact hi.trans hj.symm
          rw [hOrd, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one]
        · simp [hF i j hh]
      · intro k _ hk
        have hz : matterBlock V k j = 0 := by simp [V, temporal_pow_block, hk]
        rw [hz, Matrix.mul_zero]
      · simp
    · intro k _ hk
      have hz : matterBlock V i k = 0 := by simp [V, temporal_pow_block, hk.symm]
      rw [hz, Matrix.zero_mul]
    · simp
  ext ⟨p,i⟩ ⟨q,j⟩
  exact congrFun (congrFun (hs i j) p) q


/-- The X-state return when the two matter labels follow independent
permutations at each step. The mediator action may depend on both
labels and may be an arbitrary unitary on the full finite bus. -/
theorem ctx_clock_xstate_matter_permutation_word_ppt (ctx : QuantumContext B)
    (hX : ∀ p q : Path, p ≠ q → ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2) → ctx.ω.matrix p q = 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hLetters : ∀ l ∈ word, ∃ α β : Equiv.Perm Qubit,
      ∀ (p q : Path) (i j : Qubit × B), p ≠ (α q.1, β q.2) → l.toMatrix (p,i) (q,j) = 0)
    (ρ : Density (Qubit × B)) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ.matrix) * (localCircuit word)ᴴ))).PosSemidef := by
  have hW : localCircuit word ∈ ctx.G := by
    clear hLetters
    induction word with
    | nil => exact ctx.hG_one
    | cons l w ih =>
      exact ctx.hG_mul _ (ih (fun k hk => hWord k (List.mem_cons_of_mem _ hk)))
        _ (hWord l (List.mem_cons_self ..))
  have hSupp : ∃ α β : Equiv.Perm Qubit,
      ∀ (p q : Path) (i j : Qubit × B), p ≠ (α q.1, β q.2) → localCircuit word (p,i) (q,j) = 0 := by
    clear hW hWord
    induction word with
    | nil =>
      refine ⟨Equiv.refl _, Equiv.refl _, ?_⟩
      intro p q i j hp
      exact Matrix.one_apply_ne (fun h => hp (congrArg Prod.fst h))
    | cons l w ih =>
      obtain ⟨α, β, ht⟩ := ih (fun k hk => hLetters k (List.mem_cons_of_mem _ hk))
      obtain ⟨γ, δ, hl⟩ := hLetters l (List.mem_cons_self ..)
      refine ⟨γ.trans α, δ.trans β, ?_⟩
      intro p q i j hp
      rw [localCircuit, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro ⟨r,k⟩ _
      by_cases hr : r = (γ q.1, δ q.2)
      · subst r
        rw [ht p (γ q.1, δ q.2) i k hp, zero_mul]
      · rw [hl _ _ _ _ hr, mul_zero]
  obtain ⟨α, β, hs⟩ := hSupp
  let W := localCircuit word
  let e := Equiv.prodCongr α β
  let f := Equiv.prodCongr e (Equiv.refl (Qubit × B))
  let W₀ := W.submatrix f id
  have hUnit : W₀ᴴ * W₀ = 1 := by
    change (W.submatrix f (Equiv.refl _))ᴴ * W.submatrix f (Equiv.refl _) = 1
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ (Equiv.refl _) f
      (Equiv.refl _), (ctx.hG_unit _ hW).1]
    exact Matrix.submatrix_one_equiv _
  have hz (p q : Path) (i j : Qubit × B) (hp : p ≠ q) : W₀ (p,i) (q,j) = 0 :=
    hs (e p) q i j (e.injective.ne hp)
  let V (p : Path) : CMatrix (Qubit × B) (Qubit × B) := fun i j => W₀ (p,i) (p,j)
  have hV (p : Path) : (V p)ᴴ * V p = 1 := by
    ext i j
    have he := congrFun (congrFun hUnit (p,i)) (p,j)
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p] at he
    · simpa only [Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq, true_and,
        Matrix.mul_apply, V] using he
    · intro q _ hq
      exact Finset.sum_eq_zero fun k _ => by
        rw [Matrix.conjTranspose_apply, hz q p k i hq, star_zero, zero_mul]
    · simp
  have hForm : W₀ = fun (x y : Whole (Qubit × B)) =>
      if x.1 = y.1 then V x.1 x.2 y.2 else 0 := by
    ext ⟨p,i⟩ ⟨q,j⟩
    by_cases hp : p = q
    · subst q; simp [V]
    · simp [hp, hz p q i j hp]
  obtain ⟨hd, h1, h2⟩ := isSeparable_xstate_ppt_bounds ctx.ω ctx.hSep
  have hP : (Classification.partialTranspose
      (partialTraceRight (W₀ * (ctx.ω.matrix ⊗ₖ ρ.matrix) * W₀ᴴ))).PosSemidef := by
    rw [hForm]
    exact general_xstate_controlled_ppt ctx.ω.matrix ctx.ω.positive.isHermitian hX hd h1 h2
      (fun a b => V (a,b)) (fun a b => hV (a,b)) ρ
  let R := partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ.matrix) * Wᴴ)
  have hRo : partialTraceRight (W₀ * (ctx.ω.matrix ⊗ₖ ρ.matrix) * W₀ᴴ) =
      R.submatrix e e := by
    have he : W₀ * (ctx.ω.matrix ⊗ₖ ρ.matrix) * W₀ᴴ =
        (W * (ctx.ω.matrix ⊗ₖ ρ.matrix) * Wᴴ).submatrix f f := by
      simp only [W₀, Matrix.conjTranspose_submatrix]
      change (W.submatrix f (Equiv.refl _) * (ctx.ω.matrix ⊗ₖ ρ.matrix).submatrix
        (Equiv.refl _) (Equiv.refl _)) * Wᴴ.submatrix (Equiv.refl _) f = _
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    rw [he]
    rfl
  rw [hRo, show Classification.partialTranspose (R.submatrix e e) =
      (Classification.partialTranspose R).submatrix e e from rfl] at hP
  have he : ((Classification.partialTranspose R).submatrix e e).submatrix e.symm e.symm =
      Classification.partialTranspose R := by
    ext i j
    simp [Matrix.submatrix_apply]
  have hf := hP.submatrix e.symm
  rwa [he] at hf

section TerminalIsometry

variable {C M : Type*} [Fintype C] [DecidableEq C] [Fintype M] [DecidableEq M]

omit [DecidableEq C] [DecidableEq M] in
private theorem terminal_diagonal_blocks_readout
    (ω : CMatrix Path Path) (ρ : CMatrix C C) (V : Path → CMatrix M C) :
    let T : CMatrix (Whole M) (Whole C) :=
      fun x y => if x.1 = y.1 then V x.1 x.2 y.2 else 0
    ∀ p q, partialTraceRight (T * (ω ⊗ₖ ρ) * Tᴴ) p q =
      ω p q * (V p * ρ * (V q)ᴴ).trace := by
  intro T p q
  simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.trace, Matrix.diag_apply, T]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single q]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single p]
    · simp only [ite_true, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    · intro r _ hr
      apply Finset.sum_eq_zero
      intro i _
      simp [Ne.symm hr]
    · simp
  · intro r _ hr
    apply Finset.sum_eq_zero
    intro j _
    simp [Ne.symm hr]
  · simp

omit [Fintype C] [DecidableEq M] in
private theorem terminal_diagonal_blocks_isometry
    (V : Path → CMatrix M C)
    (hT : let T : CMatrix (Whole M) (Whole C) :=
      fun x y => if x.1 = y.1 then V x.1 x.2 y.2 else 0
      Tᴴ * T = 1)
    (p : Path) : (V p)ᴴ * V p = 1 := by
  ext i j
  have h := congrFun (congrFun hT (p,i)) (p,j)
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p] at h
  · simpa only [Matrix.conjTranspose_apply, Matrix.mul_apply, ite_true, Matrix.one_apply,
      Prod.mk.injEq, true_and] using h
  · intro q _ hq
    simp [Matrix.conjTranspose_apply, hq]
  · simp

omit [DecidableEq M] in
/-- The Hilbert–Schmidt Gram matrix of the rectangular terminal blocks,
weighted by any normalized input density, has unit diagonal. -/
theorem terminal_pair_isometry_gram (V : Path → CMatrix M C)
    (hV : ∀ p, (V p)ᴴ * V p = 1) (ρ : Density C) :
    let G : CMatrix Path Path := fun p q => (V p * ρ.matrix * (V q)ᴴ).trace
    G.PosSemidef ∧ (∀ p, G p p = 1) ∧ ∀ p q, ‖G p q‖ ≤ 1 := by
  intro G
  let F : CMatrix (Whole M) C := fun x i => V x.1 x.2 i
  have hEq : G = partialTraceRight (F * ρ.matrix * Fᴴ) := rfl
  have hG : G.PosSemidef := hEq ▸
    partialTraceRight_positive _ (ρ.positive.mul_mul_conjTranspose_same F)
  have hd (p : Path) : G p p = 1 := by
    change (V p * ρ.matrix * (V p)ᴴ).trace = 1
    rw [Matrix.trace_mul_cycle, hV, Matrix.one_mul, ρ.trace_one]
  refine ⟨hG, hd, fun p q => ?_⟩
  have hs := (posSemidef_two_by_two_minor G hG p q).2
  rw [hd p, hd q, Complex.one_re, mul_one] at hs
  nlinarith [norm_nonneg (G p q)]

private theorem xstate_ppt_of_unit_diagonal_gram
    (ω G : CMatrix Path Path)
    (hω : (Classification.partialTranspose ω).PosSemidef)
    (hX : ∀ p q : Path, p ≠ q → ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2) → ω p q = 0)
    (hG : G.PosSemidef) (hDiag : ∀ p, G p p = 1) :
    (Classification.partialTranspose (fun p q => ω p q * G p q)).PosSemidef := by
  let flip : Qubit → Qubit := fun b => if b = 0 then 1 else 0
  let e : Path → Path := fun p => (p.1, flip p.2)
  have hf (b d : Qubit) (h : b ≠ d) : flip b = d := by
    fin_cases b <;> fin_cases d <;> simp_all [flip]
  let f : Path → Path × Path := fun p => (p, e p)
  have heq : Classification.partialTranspose (fun p q => ω p q * G p q) =
      ((Classification.partialTranspose ω) ⊗ₖ G).submatrix f f := by
    ext ⟨a,b⟩ ⟨c,d⟩
    change ω (a,d) (c,b) * G (a,d) (c,b) = ω (a,d) (c,b) * G (a,flip b) (c,flip d)
    by_cases ha : a = c <;> by_cases hb : b = d
    · subst c; subst d
      rw [hDiag, hDiag]
    · rw [hX _ _ (fun h => hb (congrArg Prod.snd h).symm) (fun h => h.1 ha), zero_mul, zero_mul]
    · rw [hX _ _ (fun h => ha (congrArg Prod.fst h)) (fun h => h.2 hb.symm), zero_mul, zero_mul]
    · rw [hf b d hb, hf d b (Ne.symm hb)]
  exact heq ▸ (hω.kronecker hG).submatrix f

omit [DecidableEq M] in
/-- Diagonal matter blocks at the terminal contract X-state coherences.
The rectangular blocks may have distinct ranges and arbitrary complex
Hilbert–Schmidt overlaps. -/
theorem terminal_pair_isometry_xstate_ppt
    (ω : Density Path) (hSep : Classification.SeparableMatrix ω.matrix)
    (hX : ∀ p q : Path, p ≠ q → ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2) → ω.matrix p q = 0)
    (V : Path → CMatrix M C) (hV : ∀ p, (V p)ᴴ * V p = 1) (ρ : Density C) :
    let T : CMatrix (Whole M) (Whole C) :=
      fun x y => if x.1 = y.1 then V x.1 x.2 y.2 else 0
    let R := partialTraceRight (T * (ω.matrix ⊗ₖ ρ.matrix) * Tᴴ)
    (∀ p q, R p q = ω.matrix p q * (V p * ρ.matrix * (V q)ᴴ).trace) ∧
    (∀ p, R p p = ω.matrix p p) ∧
    (∀ p q, ‖(V p * ρ.matrix * (V q)ᴴ).trace‖ ≤ 1) ∧
    (Classification.partialTranspose R).PosSemidef := by
  intro T R
  let G : CMatrix Path Path := fun p q => (V p * ρ.matrix * (V q)ᴴ).trace
  obtain ⟨hG, hd, hNorm⟩ := terminal_pair_isometry_gram V hV ρ
  have hRead : ∀ p q, R p q = ω.matrix p q * G p q :=
    terminal_diagonal_blocks_readout ω.matrix ρ.matrix V
  have hGd (p : Path) : G p p = 1 := hd p
  refine ⟨hRead, fun p => by rw [hRead, hGd p, mul_one], hNorm, ?_⟩
  rw [show R = (fun p q => ω.matrix p q * G p q) from Matrix.ext hRead]
  exact xstate_ppt_of_unit_diagonal_gram ω.matrix G
    (Classification.separable_partialTranspose_positive _ hSep) hX hG hd

end TerminalIsometry

private theorem partialTranspose_local_conj_pos
    (A D : CMatrix Qubit Qubit) (R : CMatrix Path Path)
    (hR : (Classification.partialTranspose R).PosSemidef) :
    (Classification.partialTranspose ((A ⊗ₖ D) * R * (A ⊗ₖ D)ᴴ)).PosSemidef := by
  let E : CMatrix Qubit Qubit := fun i j => star (D i j)
  have heq : Classification.partialTranspose ((A ⊗ₖ D) * R * (A ⊗ₖ D)ᴴ) =
      (A ⊗ₖ E) * Classification.partialTranspose R * (A ⊗ₖ E)ᴴ := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp only [Classification.partialTranspose, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, E, star_mul', star_star,
      Fin.sum_univ_two]
    ring
  rw [heq]
  exact hR.mul_mul_conjTranspose_same _

private theorem partialTraceRight_matter_conj
    {M : Type*} [Fintype M] [DecidableEq M] (U : CMatrix Path Path)
    (X : CMatrix (Whole M) (Whole M)) :
    partialTraceRight ((U ⊗ₖ (1 : CMatrix M M)) * X * (U ⊗ₖ (1 : CMatrix M M))ᴴ) =
      U * partialTraceRight X * Uᴴ := by
  ext p q
  simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply]
  simp only [Fintype.sum_prod_type (f := fun x : Path × M => _), Matrix.one_apply,
    mul_ite, ite_mul, mul_one, mul_zero, zero_mul, apply_ite (star : ℂ → ℂ),
    star_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  exact Finset.sum_comm

/-- A rectangular restriction can use its own local output frame. The
isometry of the whole restriction supplies the four block isometries. -/
theorem terminal_isometry_local_output_frame_xstate_ppt
    {C M : Type*} [Fintype C] [DecidableEq C] [Fintype M] [DecidableEq M]
    (ω : Density Path) (hSep : Classification.SeparableMatrix ω.matrix)
    (hX : ∀ p q : Path, p ≠ q → ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2) → ω.matrix p q = 0)
    (T : CMatrix (Whole M) (Whole C)) (hT : Tᴴ * T = 1)
    (A D : CMatrix Qubit Qubit) (hA : A * Aᴴ = 1) (hD : D * Dᴴ = 1)
    (hSupp : ∀ (p q : Path) (i : M) (j : C), p ≠ q →
      (((A ⊗ₖ D)ᴴ ⊗ₖ (1 : CMatrix M M)) * T) (p,i) (q,j) = 0)
    (ρ : Density C) :
    (Classification.partialTranspose (partialTraceRight (T * (ω.matrix ⊗ₖ ρ.matrix) * Tᴴ))).PosSemidef := by
  let U := A ⊗ₖ D
  let L := U ⊗ₖ (1 : CMatrix M M)
  let T₀ := Lᴴ * T
  have hLL : L * Lᴴ = 1 := by
    dsimp only [L, U]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hA, hD,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  have hT₀ : T₀ᴴ * T₀ = 1 := by
    dsimp only [T₀]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc L, hLL, Matrix.one_mul, hT]
  let V (p : Path) : CMatrix M C := fun i j => T₀ (p,i) (p,j)
  have hForm : T₀ = fun (x : Whole M) (y : Whole C) =>
      if x.1 = y.1 then V x.1 x.2 y.2 else 0 := by
    ext ⟨p,i⟩ ⟨q,j⟩
    by_cases hp : p = q
    · subst q
      simp [V]
    · have hz : T₀ (p,i) (q,j) = 0 := by
        simpa only [T₀, L, U, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
          using hSupp p q i j hp
      simpa only [if_neg hp] using hz
  have hV := terminal_diagonal_blocks_isometry V (hForm ▸ hT₀)
  have hP : (Classification.partialTranspose
      (partialTraceRight (T₀ * (ω.matrix ⊗ₖ ρ.matrix) * T₀ᴴ))).PosSemidef := by
    rw [hForm]
    exact (terminal_pair_isometry_xstate_ppt ω hSep hX V hV ρ).2.2.2
  have ht : L * T₀ = T := by
    rw [show T₀ = Lᴴ * T from rfl, ← Matrix.mul_assoc, hLL, Matrix.one_mul]
  have hConj : T * (ω.matrix ⊗ₖ ρ.matrix) * Tᴴ =
      L * (T₀ * (ω.matrix ⊗ₖ ρ.matrix) * T₀ᴴ) * Lᴴ := by
    rw [← ht, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hConj]
  change (Classification.partialTranspose (partialTraceRight
    ((U ⊗ₖ (1 : CMatrix M M)) * (T₀ * (ω.matrix ⊗ₖ ρ.matrix) * T₀ᴴ) *
      (U ⊗ₖ (1 : CMatrix M M))ᴴ))).PosSemidef
  rw [partialTraceRight_matter_conj]
  exact partialTranspose_local_conj_pos A D _ hP

omit [Nonempty B] in
private theorem componentBlock_normalizedComponent
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (ρ : Density (Qubit × B)) (c : GraphComp H hH) (hc : 0 < componentWeight H hH ρ c) :
    componentBlock (compOf H hH) c (normalizedComponent H hH ρ c hc).matrix =
      (normalizedComponent H hH ρ c hc).matrix := by
  ext i j
  by_cases h : compOf H hH i = c ∧ compOf H hH j = c
  · simp only [componentBlock_apply, if_pos h]
  · simp [normalizedComponent, Matrix.smul_apply, componentBlock_apply, h]

/-- The actual terminal restriction to one positive-weight component can
use the full native mediator destination and an output frame specific to
the component. -/
theorem ctx_terminal_component_local_output_frame_xstate_ppt
    (ctx : QuantumContext B)
    (hX : ∀ p q : Path, p ≠ q → ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2) → ctx.ω.matrix p q = 0)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (ρ : Density (Qubit × B)) (c : GraphComp H hH) (hc : 0 < componentWeight H hH ρ c)
    (A D : CMatrix Qubit Qubit) (hA : A * Aᴴ = 1) (hD : D * Dᴴ = 1)
    (hSupp : ∀ (p q : Path) (i j : Qubit × B), compOf H hH j = c → p ≠ q →
      (((A ⊗ₖ D)ᴴ ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * ctx.T) (p,i) (q,j) = 0) :
    (Classification.partialTranspose
      (terminalMatter ctx (normalizedComponent H hH ρ c hc).matrix)).PosSemidef := by
  let M := Qubit × B
  let C := {i : M // compOf H hH i = c}
  let e : C ↪ M := ⟨Subtype.val, Subtype.val_injective⟩
  let Y := normalizedComponent H hH ρ c hc
  have hOut (p q : Path) (j : M) (i : C) (hj : j ∉ Set.range (Function.Embedding.refl M)) :
      ctx.T (p,j) (q,i.val) = 0 := (hj ⟨j,rfl⟩).elim
  let T₀ := componentRestriction e (Function.Embedding.refl M) ctx.T
  obtain ⟨hT, hRead⟩ := ctx_terminal_component_restriction ctx H hH c
    (Function.Embedding.refl M) hOut Y
  change T₀ᴴ * T₀ = 1 at hT
  change terminalMatter ctx (componentBlock (compOf H hH) c Y.matrix) =
    partialTraceRight (T₀ * (ctx.ω.matrix ⊗ₖ Y.matrix.submatrix e e) * T₀ᴴ) at hRead
  rw [componentBlock_normalizedComponent] at hRead
  let ρ₀ : Density C := ⟨Y.matrix.submatrix e e, Y.positive.submatrix e, by
    rw [← Y.trace_one]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    symm
    apply sum_over_embedding_of_support e
    intro j hj
    have hne : compOf H hH j ≠ c := fun h => hj ⟨⟨j,h⟩,rfl⟩
    simp [Y, normalizedComponent, Matrix.smul_apply, componentBlock_apply, hne]⟩
  change terminalMatter ctx Y.matrix = partialTraceRight
    (T₀ * (ctx.ω.matrix ⊗ₖ ρ₀.matrix) * T₀ᴴ) at hRead
  rw [hRead]
  apply terminal_isometry_local_output_frame_xstate_ppt ctx.ω ctx.hSep hX T₀ hT A D hA hD _ ρ₀
  intro p q i j hpq
  change (((A ⊗ₖ D)ᴴ ⊗ₖ (1 : CMatrix M M)) * ctx.T) (p,i) (q,j.val) = 0
  exact hSupp p q i j.val j.property hpq

/-- Positive-weight components with PPT outputs give a PPT terminal
matter state by the exact strict-kernel pinching identity. -/
theorem ctx_terminal_ppt_of_component_ppt
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Qubit × B))
    (hP : ∀ c (hc : 0 < componentWeight H hH ρ c), (Classification.partialTranspose
      (terminalMatter ctx (normalizedComponent H hH ρ c hc).matrix)).PosSemidef) :
    (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef := by
  rw [ctx_terminalMatter_eq_weighted_components ctx H hH hKer ρ, Classification.partialTranspose_sum]
  apply Matrix.posSemidef_sum
  intro c _
  split
  · rename_i hc
    rw [Classification.partialTranspose_smul]
    exact (hP c hc).smul hc.le
  · exact Matrix.PosSemidef.zero

private theorem strict_phase_not_diagonal (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ¬ IsDiagonalB1 ctx := by
  intro hB1
  apply hNe
  ext i j
  by_cases h : i = j
  · subst j
    exact hDiag i
  · have he := ((hKer _).mp (hB1 j i (Ne.symm h))).2
    rwa [trace_mul_matUnit] at he

/-- For a strict terminal, the comparison sign cannot be constant on
either physical input order. Its weighted population contrast would
otherwise put the physical order projector in the population span. -/
theorem ctx_strict_terminal_comparison_sign_nonconstant
    (ctx : QuantumContext B) (hStrict : ¬ IsDiagonalB1 ctx)
    (A : CMatrix Path Path) (hA : A.IsHermitian) (f : Qubit × B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b, f (0,b) = -f (1,b))
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) =
      A ⊗ₖ Matrix.diagonal f) (a : Qubit) :
    ∃ b c : B, f (a,b) ≠ f (a,c) := by
  rcases quantum_shadow_dichotomy ctx with h | ⟨_,_,_,_,_,_,hInd⟩
  · exact (hStrict h).elim
  by_contra! hConst
  let b₀ : B := Classical.choice inferInstance
  let z := f (0,b₀)
  let s (i : Qubit × B) : ℝ := if i.1 = 0 then 1 else -1
  let r : ℝ := (A.trace * z).re
  let E := compressedEffect ctx.ω.matrix ctx.T
  let P := orderProj (B := B) 0
  have hConst₀ (b : B) : f (0,b) = z := by
    fin_cases a
    · exact hConst b b₀
    · change f (0,b) = f (0,b₀)
      rw [hOpp b, hOpp b₀]
      exact congrArg Neg.neg (hConst b b₀)
  have hsign (i : Qubit × B) : f i = (s i : ℂ) * z := by
    rcases i with ⟨c,b⟩
    fin_cases c
    · simpa [s] using hConst₀ b
    · have h := hOpp b
      rw [hConst₀ b] at h
      simpa [s] using congrArg Neg.neg h.symm
  have hz : z ≠ 0 := by
    rcases hf (0,b₀) with h | h <;> simp [z,h]
  have hBias : A.trace ≠ 0 := fun h =>
    hStrict (ctx_zero_weighted_comparison_bias_isDiagonalB1 ctx A f hCompare h)
  have hReal : (r : ℂ) = A.trace * z := by
    have ht : star A.trace = A.trace := by rw [← Matrix.trace_conjTranspose, hA.eq]
    have ht' : (A.trace.im : ℝ) = 0 := by
      have hi := congrArg Complex.im ht
      rw [Complex.star_def, Complex.conj_im] at hi
      linarith
    have hz' : z.im = 0 := by
      rcases hf (0,b₀) with h | h <;> simp [z,h]
    exact Complex.ext (by simp [r]) (by simp [Complex.mul_im, ht', hz'])
  have hr : r ≠ 0 := fun h => by
    rw [h, Complex.ofReal_zero] at hReal
    exact (mul_ne_zero hBias hz) hReal.symm
  have hSigned : ∑ i, s i • E i = r • ((2 : ℝ) • P - 1) := by
    ext i j
    have h := terminal_population_contrast ctx A f hCompare (matUnit j i)
    simp only [trace_mul_matUnit] at h
    have he (k : Qubit × B) : (if k.1 = 0 then (1 : ℂ) else -1) = (s k : ℂ) := by
      by_cases hk : k.1 = 0 <;> simp [s,hk]
    simp_rw [he] at h
    have hsignP (i : Qubit × B) : (s i : ℂ) = ((2 : ℝ) • P - 1) i i := by
      by_cases hi : i.1 = 0 <;>
        norm_num [s, P, orderProj, hi, Matrix.sub_apply, Matrix.smul_apply]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
    rw [h, hReal]
    by_cases hij : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq, hsign, ← hsignP]
      ring
    · simp [P, orderProj, Matrix.sub_apply, Matrix.smul_apply, hij]
  have hSum : ∑ i, E i = 1 :=
    sum_compressedEffect_univ ctx.ω.matrix ctx.ω.trace_one ctx.T (ctx.hG_unit _ ctx.hT_mem).1
  let coeff : Option (Qubit × B) → ℝ := Option.elim' (-(r * 2)) (fun i => s i + r)
  have hc : ∑ i, coeff i • Option.elim' P E i = 0 := by
    rw [Fintype.sum_option]
    change (-(r * 2)) • P + ∑ i, (s i + r) • E i = 0
    simp_rw [add_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hSigned, hSum]
    rw [smul_sub, smul_smul, neg_smul, sub_add_cancel, neg_add_cancel]
  have hf₀ := (Fintype.linearIndependent_iff.mp hInd) coeff hc none
  change -(r * 2) = 0 at hf₀
  exact hr (by linarith)

/-- A uniform reached matter sign and an order covered by the phase
edges are incompatible with exact strictness on the actual terminal.
This applies to a perfect matching of one physical order. -/
theorem ctx_terminal_order_not_covered_of_uniform_comparison
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : CMatrix Path Path) (f : Qubit × B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b, f (0,b) = -f (1,b))
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hUniform : K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix)
    (a : Qubit) :
    ∃ b : B, ∀ j, compOf H hH j = compOf H hH (a,b) → j = (a,b) := by
  have hA : (K * ctx.ω.matrix).IsHermitian := by
    rcases hUniform with h | h
    · rw [h]
      exact ctx.ω.positive.isHermitian
    · rw [h]
      exact ctx.ω.positive.isHermitian.neg
  obtain ⟨s,hs,_,_,hIso⟩ :=
    ctx_uniform_comparison_single_sign_edges ctx H hH hDiag hNe hKer K f hf hOpp hCompare hUniform
  obtain ⟨b,c,hbc⟩ := ctx_strict_terminal_comparison_sign_nonconstant ctx
    (strict_phase_not_diagonal ctx H hDiag hNe hKer) (K * ctx.ω.matrix) hA f hf hOpp hCompare a
  have hcase (d : B) : f (a,d) = s ∨ f (a,d) = -s := by
    rcases hs with h | h <;> rcases hf (a,d) with hd | hd <;> simp [h,hd]
  rcases hcase b with hb | hb
  · exact ⟨c, hIso _ ((hcase c).resolve_left fun hc => hbc (hb.trans hc.symm))⟩
  · exact ⟨b, hIso _ hb⟩

section ShiftedNegativity

private def pathVectorDet (x : Path → ℂ) : ℂ :=
  x (0,0) * x (1,1) - x (0,1) * x (1,0)

private theorem pathVector_product_of_det_zero (x : Path → ℂ) (h : pathVectorDet x = 0) :
    ∃ u v : Qubit → ℂ, ∀ p : Path, x p = u p.1 * v p.2 := by
  unfold pathVectorDet at h
  by_cases h₀ : x (0,0) = 0
  · by_cases h₁ : x (0,1) = 0
    · refine ⟨fun a => if a = 0 then 0 else 1, fun b => x (1,b), ?_⟩
      rintro ⟨a,b⟩
      fin_cases a <;> fin_cases b <;> simp [h₀,h₁]
    have h₁₀ : x (1,0) = 0 := by
      have hh : x (0,1) * x (1,0) = 0 := by simpa [h₀] using h
      exact (mul_eq_zero.mp hh).resolve_left h₁
    refine ⟨fun a => if a = 0 then 1 else x (1,1) / x (0,1), fun b => x (0,b), ?_⟩
    rintro ⟨a,b⟩
    fin_cases a <;> fin_cases b <;> simp [h₀,h₁,h₁₀]
  · refine ⟨fun a => if a = 0 then 1 else x (1,0) / x (0,0), fun b => x (0,b), ?_⟩
    rintro ⟨a,b⟩
    fin_cases a <;> fin_cases b <;> simp [h₀]
    field_simp
    linear_combination h

private theorem exists_det_zero_in_path_line (u v : Path → ℂ) (hv : pathVectorDet v ≠ 0) :
    ∃ t : ℂ, pathVectorDet (u + t • v) = 0 := by
  let a := pathVectorDet v
  let b := u (0,0) * v (1,1) + v (0,0) * u (1,1) -
    u (0,1) * v (1,0) - v (0,1) * u (1,0)
  let c := pathVectorDet u
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (b ^ 2 - 4 * a * c) zero_lt_two
  let t := (z - b) / (2 * a)
  have ht : 2 * a * t + b = z := by
    dsimp only [t]
    field_simp [show a ≠ 0 from hv]
    ring
  have hquad : a * t ^ 2 + b * t + c = 0 := by
    have hz' : (2 * a * t + b) ^ 2 = b ^ 2 - 4 * a * c := by rwa [ht]
    apply (mul_eq_zero.mp (show (4 * a) * (a * t ^ 2 + b * t + c) = 0 by
      linear_combination hz')).resolve_left (mul_ne_zero (by norm_num) hv)
  refine ⟨t, ?_⟩
  unfold a b c pathVectorDet at hquad
  simp only [pathVectorDet, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination hquad

private theorem pt_quad_nonnegative_on_product
    (R : CMatrix Path Path) (hR : R.PosSemidef)
    (x : Path → ℂ) (hd : pathVectorDet x = 0) :
    0 ≤ star x ⬝ᵥ (Classification.partialTranspose R *ᵥ x) := by
  obtain ⟨u,v,hx⟩ := pathVector_product_of_det_zero x hd
  let y : Path → ℂ := fun p => u p.1 * star (v p.2)
  have heq : star x ⬝ᵥ (Classification.partialTranspose R *ᵥ x) = star y ⬝ᵥ (R *ᵥ y) := by
    simp only [dotProduct, Matrix.mulVec, Classification.partialTranspose, Fintype.sum_prod_type,
      Fin.sum_univ_two, Pi.star_apply, hx, y, star_mul', star_star]
    ring
  rw [heq]
  exact hR.dotProduct_mulVec_nonneg y

private theorem pt_eigenvalue_neg_unique (R : CMatrix Path Path) (hR : R.PosSemidef)
    (A : CMatrix Path Path) (hA : A = Classification.partialTranspose R)
    (U : CMatrix Path Path) (d : Path → ℝ)
    (hU : Uᴴ * A * U = Matrix.diagonal fun i => (d i : ℂ)) :
    ∀ i j, d i < 0 → d j < 0 → i = j := by
  intro i j hi hj
  by_contra hij
  let coeff (s t : ℂ) (k : Path) : ℂ := if k = i then s else if k = j then t else 0
  let v s t := U *ᵥ coeff s t
  have hneg (s t : ℂ) (hn : s ≠ 0 ∨ t ≠ 0) :
      (star (v s t) ⬝ᵥ (A *ᵥ v s t)).re < 0 := by
    let x := coeff s t
    have hq : star (U *ᵥ x) ⬝ᵥ (A *ᵥ (U *ᵥ x)) =
        star x ⬝ᵥ ((Uᴴ * A * U) *ᵥ x) := by
      simp only [Matrix.star_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.mul_assoc]
    change (star (U *ᵥ x) ⬝ᵥ (A *ᵥ (U *ᵥ x))).re < 0
    rw [hq, hU]
    have hexp : star x ⬝ᵥ (Matrix.diagonal (fun k => (d k : ℂ)) *ᵥ x) =
        star s * ((d i : ℂ) * s) + star t * ((d j : ℂ) * t) := by
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
      have hs (k : Path) : star (x k) * ((d k : ℂ) * x k) =
          (if k = i then star s * ((d i : ℂ) * s) else 0) +
          (if k = j then star t * ((d j : ℂ) * t) else 0) := by
        by_cases hi' : k = i
        · subst k
          simp [x,coeff,hij]
        · by_cases hj' : k = j
          · subst k
            simp [x,coeff,hi']
          · simp [x,coeff,hi',hj']
      change (∑ k, star (x k) * ((d k : ℂ) * x k)) = _
      simp only [hs, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hexp]
    have hterm (a : ℂ) (b : ℝ) : (star a * ((b : ℂ) * a)).re = b * ‖a‖ ^ 2 := by
      rw [show star a * ((b : ℂ) * a) = (b : ℂ) * (a * star a) by ring,
        Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    rw [Complex.add_re, hterm, hterm]
    rcases hn with hn | hn
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos hi (sq_pos_of_pos (norm_pos_iff.mpr hn)))
        (mul_nonpos_of_nonpos_of_nonneg hj.le (sq_nonneg _))
    · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonpos_of_nonneg hi.le (sq_nonneg _))
        (mul_neg_of_neg_of_pos hj (sq_pos_of_pos (norm_pos_iff.mpr hn)))
  have hn (s t : ℂ) (hs : s ≠ 0 ∨ t ≠ 0) : pathVectorDet (v s t) ≠ 0 := by
    intro hz
    have hp := pt_quad_nonnegative_on_product R hR (v s t) hz
    rw [← hA] at hp
    exact (not_lt_of_ge (Complex.nonneg_iff.mp hp).1) (hneg s t hs)
  obtain ⟨t, ht⟩ := exists_det_zero_in_path_line (v 1 0) (v 0 1) (hn 0 1 (Or.inr one_ne_zero))
  have he : v 1 0 + t • v 0 1 = v 1 t := by
    dsimp only [v]
    rw [← Matrix.mulVec_smul, ← Matrix.mulVec_add]
    congr 1
    funext k
    by_cases hi' : k = i <;> by_cases hj' : k = j <;>
      simp [coeff, hi', hj', Ne.symm hij]
  rw [he] at ht
  exact hn 1 t (Or.inl one_ne_zero) ht

/-- For a normalized two-qubit state the scalar PPT shift bounds the
whole negativity. Every two-dimensional complex subspace contains a
product vector, so the partial transpose has at most one negative eigenvalue. -/
theorem two_qubit_negativity_le_ppt_shift (ρ : Density Path) (ε : ℝ) (hε : 0 ≤ ε)
    (hShift : (Classification.partialTranspose ρ.matrix +
      ε • (1 : CMatrix Path Path)).PosSemidef) :
    negativity (Classification.partialTranspose ρ.matrix) ≤ ε := by
  let A := Classification.partialTranspose ρ.matrix
  have hA : A.IsHermitian := pt_hermitian ρ.positive.isHermitian
  let U : CMatrix Path Path := hA.eigenvectorUnitary
  let d := hA.eigenvalues
  have hU : Uᴴ * A * U = Matrix.diagonal fun i => (d i : ℂ) := by
    simpa only [U, d, Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose, Function.comp_apply] using hA.conjStarAlgAut_star_eigenvectorUnitary
  have hId : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hShift' : (Matrix.diagonal (fun i => (d i : ℂ)) +
      ε • (1 : CMatrix Path Path)).PosSemidef := by
    have h := hShift.conjTranspose_mul_mul_same U
    rw [Matrix.mul_add, Matrix.add_mul, hU, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hId] at h
    exact h
  have hbound (i : Path) : -d i ≤ ε := by
    have h := (Complex.nonneg_iff.mp (hShift'.diag_nonneg (i := i))).1
    simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
      Complex.real_smul, mul_one, Complex.add_re, Complex.ofReal_re] at h
    linarith
  change negativity A ≤ ε
  rw [negativity_eq_sum_negative A hA ((partialTranspose_trace ρ.matrix).trans ρ.trace_one)]
  change (∑ i : Path, max 0 (-d i)) ≤ ε
  by_cases hn : ∃ i, d i < 0
  · obtain ⟨i,hi⟩ := hn
    rw [Finset.sum_eq_single i]
    · exact max_le hε (hbound i)
    · intro j _ hij
      have hj : 0 ≤ d j := le_of_not_gt (fun hj =>
        hij (pt_eigenvalue_neg_unique ρ.matrix ρ.positive A rfl U d hU j i hj hi))
      exact max_eq_left (neg_nonpos.mpr hj)
    · simp
  · push_neg at hn
    simpa only [max_eq_left (neg_nonpos.mpr (hn _)), Finset.sum_const_zero] using hε

end ShiftedNegativity

/-- The scalar PPT shifts can be spent independently across the actual
terminal components. A PPT component can take shift zero. -/
theorem ctx_not_gie_of_weighted_component_ppt_shifts
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Qubit × B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix = terminalMatter ctx ρ.matrix)
    (ε : GraphComp H hH → ℝ) (hε : ∀ c, 0 ≤ ε c)
    (hShift : ∀ c (hc : 0 < componentWeight H hH ρ c),
      (Classification.partialTranspose (terminalMatter ctx (normalizedComponent H hH ρ c hc).matrix) +
        ε c • (1 : CMatrix Path Path)).PosSemidef)
    (hBudget : ∑ c, componentWeight H hH ρ c * ε c ≤ 11 / 1000) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply ctx_not_gie_of_weighted_component_negativity m ctx H hH hKer ρ hOut ε _ hBudget
  intro c hc
  let Y := normalizedComponent H hH ρ c hc
  let η : Density Path :=
    ⟨terminalMatter ctx Y.matrix, terminalMatter_positive ctx Y.positive,
      (terminalMatter_trace ctx _).trans Y.trace_one⟩
  exact two_qubit_negativity_le_ppt_shift η (ε c) (hε c) (hShift c hc)

/-- If a phase edge lies in a single physical order, its terminal
destination needs at least one more native label than its source
component. On that component the order readout supplies only trace, so
the populations must distinguish the diagonal coordinates and the phase. -/
theorem ctx_strict_terminal_component_destination_card
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (a : Qubit) (c : GraphComp H hH)
    (hOrder : ∀ j, compOf H hH j = c → j.1 = a)
    (x y : {j // compOf H hH j = c}) (hEdge : H y.val x.val ≠ 0)
    {O : Type*} [Fintype O] (eOut : O ↪ Qubit × B)
    (hSupp : ∀ (p q : Path) (k j : Qubit × B), compOf H hH j = c →
      k ∉ Set.range eOut → ctx.T (p,k) (q,j) = 0) :
    Fintype.card {j // compOf H hH j = c} + 1 ≤ Fintype.card O := by
  let M := Qubit × B
  let C := {j : M // compOf H hH j = c}
  let E := compressedEffect ctx.ω.matrix ctx.T
  have hxy : x.val ≠ y.val := by
    intro h
    exact hEdge (by rw [h, hDiag])
  have hUnitDiag (i : M) : matUnit x.val y.val i i = 0 := by
    by_cases hi : i = x.val
    · subst i
      simp [matUnit,hxy]
    · simp [matUnit,hi]
  let gen : Option C → CMatrix M M :=
    Option.elim' (matUnit x.val y.val) (fun i => matUnit i.val i.val)
  let X := Fintype.linearCombination ℂ gen
  let F : (Option C → ℂ) →ₗ[ℂ] (O → ℂ) :=
    { toFun := fun v k => (E (eOut k) * X v).trace
      map_add' := by intro v w; funext k; simp [map_add, Matrix.mul_add, Matrix.trace_add]
      map_smul' := by intro z v; funext k; simp [map_smul, Matrix.trace_smul] }
  have hX (v : Option C → ℂ) :
      X v = v none • matUnit x.val y.val + ∑ i : C, v (some i) • matUnit i.val i.val := by
    rw [Fintype.linearCombination_apply, Fintype.sum_option]
    rfl
  have hz (v : Option C → ℂ) (i j : M) (h : compOf H hH i ≠ c ∨ compOf H hH j ≠ c) :
      X v i j = 0 := by
    rw [hX]
    have hEntry (u w : C) : matUnit u.val w.val i j = 0 := by
      rcases h with hi | hj
      · exact by simp [matUnit, show i ≠ u.val from fun h => hi (h ▸ u.property)]
      · exact by simp [matUnit, show j ≠ w.val from fun h => hj (h ▸ w.property)]
    simp [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, hEntry]
  have hPop (v : Option C → ℂ) (hF : F v = 0) (k : M) : (E k * X v).trace = 0 := by
    by_cases hk : k ∈ Set.range eOut
    · obtain ⟨l,rfl⟩ := hk
      exact congrFun hF l
    · change (compressedEffect ctx.ω.matrix ctx.T k * X v).trace = 0
      rw [compressedEffect_trace_eq_diag_sum]
      apply Finset.sum_eq_zero
      intro p _
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      rintro ⟨q,j⟩ _
      by_cases hj : compOf H hH j = c
      · rw [Matrix.conjTranspose_apply, hSupp p q k j hj hk, star_zero, mul_zero]
      · have hzero : (ctx.T * (ctx.ω.matrix ⊗ₖ X v)) (p,k) (q,j) = 0 := by
          rw [Matrix.mul_apply]
          apply Finset.sum_eq_zero
          intro l _
          rw [Matrix.kroneckerMap_apply, hz v l.2 j (Or.inr hj), mul_zero, mul_zero]
        rw [hzero, zero_mul]
  have hF : Function.Injective F := by
    have hzero (v : Option C → ℂ) (hv : F v = 0) : v = 0 := by
      have ht : (X v).trace = 0 := by
        conv_lhs => rw [← Matrix.one_mul (X v),
          ← sum_compressedEffect_univ ctx.ω.matrix ctx.ω.trace_one ctx.T
            (ctx.hG_unit _ ctx.hT_mem).1, Matrix.sum_mul, Matrix.trace_sum]
        exact Finset.sum_eq_zero fun k _ => hPop v hv k
      have hb (b : Qubit) (hb : b ≠ a) (j : B) : X v (b,j) (b,j) = 0 :=
        hz v _ _ (Or.inl (fun hc => hb (hOrder _ hc)))
      have hK : InQuantumShadowKernel ctx.ω.matrix ctx.T (X v) := by
        refine ⟨hPop v hv, fun b => ?_⟩
        rw [trace_orderProj_mul]
        by_cases hba : b = a
        · subst b
          rw [Matrix.trace, Fintype.sum_prod_type, Finset.sum_eq_single a] at ht
          · exact ht
          · intro b _ hb'
            exact Finset.sum_eq_zero fun j _ => hb b hb' j
          · simp
        · exact Finset.sum_eq_zero fun j _ => hb b hba j
      obtain ⟨hd, hTr⟩ := (hKer _).mp hK
      have hs (i : C) : v (some i) = 0 := by
        have hi := hd i.val
        rw [hX] at hi
        simp only [Matrix.add_apply, Matrix.smul_apply, hUnitDiag, smul_zero, zero_add,
          Matrix.sum_apply] at hi
        rw [Finset.sum_eq_single i] at hi
        · simpa [matUnit] using hi
        · intro j _ hji
          have hne : i.val ≠ j.val := fun h => hji (Subtype.ext h.symm)
          simp [matUnit,hne]
        · simp
      have hn : v none = 0 := by
        have he : X v = v none • matUnit x.val y.val := by simp [hX,hs]
        rw [he, Matrix.mul_smul, Matrix.trace_smul, trace_mul_matUnit, smul_eq_mul] at hTr
        exact (mul_eq_zero.mp hTr).resolve_right hEdge
      funext i
      cases i with
      | none => exact hn
      | some j => exact hs j
    intro v w h
    exact sub_eq_zero.mp (hzero (v - w) (by rw [map_sub,h,sub_self]))
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_option] using
    LinearMap.finrank_le_finrank_of_injective hF

/-- A terminal word whose letters send each component into a single
component cannot realize a strict single-order matching. The component
of an edge has two independent diagonal probes and a phase probe, but
every proposed destination supplies at most two population readouts. -/
theorem ctx_strict_single_order_matching_no_component_word_transport
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (a : Qubit) (hOrder : ∀ i j, H i j ≠ 0 → i.1 = a ∧ j.1 = a)
    (hSmall : ∀ c : GraphComp H hH, Fintype.card {i // compOf H hH i = c} ≤ 2)
    (word : List (LocalLetter B)) (hT : localCircuit word = ctx.T)
    (hRoute : ∀ l ∈ word, ∀ c : GraphComp H hH, ∃ d : GraphComp H hH,
      ∀ (p q : Path) (i j : Qubit × B), compOf H hH j = c → compOf H hH i ≠ d →
        l.toMatrix (p,i) (q,j) = 0) :
    False := by
  have hWhole : ∀ c : GraphComp H hH, ∃ d : GraphComp H hH,
      ∀ (p q : Path) (i j : Qubit × B), compOf H hH j = c → compOf H hH i ≠ d →
        localCircuit word (p,i) (q,j) = 0 := by
    clear hT
    induction word with
    | nil =>
      intro c
      refine ⟨c, fun p q i j hj hi => Matrix.one_apply_ne ?_⟩
      intro h
      exact hi (congrArg (fun t : Whole (Qubit × B) => compOf H hH t.2) h |>.trans hj)
    | cons l word ih =>
      intro c
      obtain ⟨e,he⟩ := hRoute l (List.mem_cons_self ..) c
      obtain ⟨d,hd⟩ := ih (fun k hk => hRoute k (List.mem_cons_of_mem _ hk)) e
      refine ⟨d, fun p q i j hj hi => ?_⟩
      rw [localCircuit, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      rintro ⟨r,k⟩ _
      by_cases hk : compOf H hH k = e
      · rw [hd p r i k hk hi, zero_mul]
      · rw [he r q k j hj hk, mul_zero]
  have hExists : ∃ i j, H i j ≠ 0 := by
    by_contra! hn
    exact hNe (Matrix.ext hn)
  obtain ⟨y,x,hEdge⟩ := hExists
  have hyx : y ≠ x := fun h => hEdge (h ▸ hDiag y)
  let c := compOf H hH y
  have hx : compOf H hH x = c := ((compOf_eq_iff H hH y x).mpr
    (Relation.ReflTransGen.single ⟨hyx,hEdge⟩)).symm
  let x₀ : {j // compOf H hH j = c} := ⟨x,hx⟩
  let y₀ : {j // compOf H hH j = c} := ⟨y,rfl⟩
  have hSource : 1 < Fintype.card {j // compOf H hH j = c} :=
    Fintype.one_lt_card_iff.mpr ⟨y₀,x₀,fun h => hyx (congrArg Subtype.val h)⟩
  obtain ⟨d,hd⟩ := hWhole c
  rw [hT] at hd
  let e : {i // compOf H hH i = d} ↪ Qubit × B := ⟨Subtype.val, Subtype.val_injective⟩
  have hOrderC (i : Qubit × B) (hi : compOf H hH i = c) : i.1 = a := by
    rcases single_order_phase_component_support H hH a hOrder hi with h | ⟨h,_⟩
    · exact (congrArg Prod.fst h).trans (hOrder y x hEdge).1
    · exact h
  have hDest := ctx_strict_terminal_component_destination_card ctx H hH hDiag hKer
    a c hOrderC x₀ y₀ hEdge e (fun p q i j hj hi =>
      hd p q i j hj (fun h => hi ⟨⟨i,h⟩,rfl⟩))
  have hTwo := hSmall d
  omega

/-- The same literal comparison sign that divides every original bus
label into opposite signs is mixed on each physical order in strict B2.
Every phase edge joins two vertices of the same comparison sign. -/
theorem ctx_strict_reached_comparison_mixed_order_signs
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ∃ f : Qubit × Fin rest → ℂ, (∀ i, f i = 1 ∨ f i = -1) ∧ (∀ b, f (0,b) = -f (1,b)) ∧
      (∀ a : Qubit, ∃ b c : Fin rest, f (a,b) ≠ f (a,c)) ∧
      ∀ i j, H i j ≠ 0 → f i = f j := by
  obtain ⟨K,f,hf,hOpp,hK,hComm,hSq,hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hB hG hBg e hOrder ctx hω hT
  let M := Qubit × Fin rest
  let J := reachedOrderReflection ctx
  let F : CMatrix M M := Matrix.diagonal f
  let ω := ctx.ω.matrix
  have hA : (K * ω).IsHermitian := by
    show (K * ω)ᴴ = K * ω
    rw [Matrix.conjTranspose_mul, hK.eq, ctx.ω.positive.isHermitian.eq, hComm.eq]
  have hF : Fᴴ = F := by
    rw [show F = Matrix.diagonal f from rfl, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    rcases hf i with h | h <;> simp [h]
  have hJ : Jᴴ = J := (comparisonReflection_hermitian ctx).eq
  change J * (ω ⊗ₖ (1 : CMatrix M M)) = (K * ω) ⊗ₖ F at hCompare
  have hRight : (ω ⊗ₖ (1 : CMatrix M M)) * J = (K * ω) ⊗ₖ F := by
    have h := congrArg Matrix.conjTranspose hCompare
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, hJ, ctx.ω.positive.isHermitian.eq,
      Matrix.conjTranspose_one, hA.eq, hF] at h
  have hFactor (X : CMatrix M M) : J * (ω ⊗ₖ X) * J = ω ⊗ₖ (F * X * F) := by
    calc
      _ = (J * (ω ⊗ₖ (1 : CMatrix M M))) * ((1 : CMatrix Path Path) ⊗ₖ X) * J := by
        have hx : (ω ⊗ₖ (1 : CMatrix M M)) * ((1 : CMatrix Path Path) ⊗ₖ X) = ω ⊗ₖ X := by
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
        rw [← hx]
        simp only [Matrix.mul_assoc]
      _ = ((K * ω) ⊗ₖ (F * X)) * J := by
        rw [hCompare, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      _ = (K ⊗ₖ (F * X)) * ((ω ⊗ₖ (1 : CMatrix M M)) * J) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      _ = _ := by
        rw [hRight, ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, hSq]
  have hE := compressedEffect_commutes_of_reflection ctx f hf hFactor
  refine ⟨f,hf,hOpp,ctx_strict_terminal_comparison_sign_nonconstant ctx
    (strict_phase_not_diagonal ctx H hDiag hNe hKer) (K * ω) hA f hf hOpp hCompare, ?_⟩
  intro i j hij
  by_contra hn
  have hne : j ≠ i := fun he => hn (congrArg f he.symm)
  have hdiag (k : M) : matUnit j i k k = 0 := by
    by_cases hk : k = j
    · subst k
      simp [matUnit,hne]
    · simp [matUnit,hk]
  have hIn : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit j i) := by
    constructor
    · intro k
      rw [trace_mul_matUnit]
      exact not_not.mp (fun h => hn (diagonal_commute_entry (hE k) h))
    · intro a
      rw [trace_orderProj_mul]
      exact Finset.sum_eq_zero fun k _ => hdiag (a,k)
  exact hij (by simpa only [trace_mul_matUnit] using ((hKer _).mp hIn).2)

/-- Across two bus values, a same-order edge would exhaust a physical
order with a single comparison sign. All strict phase edges on the
literal four-label carrier cross physical orders. -/
theorem quantum_model_strict_two_bus_only_cross_order_edges
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin 2) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext (Fin 2)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : CMatrix (Qubit × Fin 2) (Qubit × Fin 2)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ∀ i j, H i j ≠ 0 → i.1 ≠ j.1 := by
  rintro ⟨a,x⟩ ⟨q,y⟩ hxy hSameOrder
  change a = q at hSameOrder
  subst q
  obtain ⟨f,_,_,hMixed,hEdge⟩ :=
    ctx_strict_reached_comparison_mixed_order_signs kappa m hB hG hBg e hOrder ctx hω hT
      H hDiag hNe hKer
  have hSame := hEdge (a,x) (a,y) hxy
  have hne : x ≠ y := fun h => hxy (h ▸ hDiag (a,x))
  obtain ⟨u,v,huv⟩ := hMixed a
  have hAll (k : Fin 2) : f (a,k) = f (a,x) := by
    by_cases hx : k = x
    · rw [hx]
    · have hy : k = y := by omega
      rw [hy,hSame]
  exact huv ((hAll u).trans (hAll v).symm)

/-- The rank-fifteen conclusion covers every strict phase on the literal
four-label carrier. The comparison alone excludes the single-order case. -/
theorem quantum_model_clock_rank_ge_fifteen_two_bus_ppt_not_gie
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin 2) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext (Fin 2)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : CMatrix (Qubit × Fin 2) (Qubit × Fin 2)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFullA : ∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤)
    (hFullB : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (hRankA : 15 ≤ Module.finrank ℂ (coupledClockSliceSubspace ctx.swap))
    (hRankB : 15 ≤ Module.finrank ℂ (coupledClockSliceSubspace ctx))
    (word : List (LocalLetter (Fin 2))) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hCirc : localCircuit word = ctx.T) (ρ : Density (Qubit × Fin 2))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix = terminalMatter ctx ρ.matrix) :
    (Classification.partialTranspose (nativeOutput m.core m.point).marginalRight.matrix).PosSemidef ∧
      ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  have hOnlyCross := quantum_model_strict_two_bus_only_cross_order_edges kappa m hB hG hBg
    e hOrder ctx hω hT H hDiag hNe hKer
  have hSupport := (phase_multirectangle_or_single_order H hH hNe).resolve_right (by
    rintro ⟨a,ha⟩
    have he : ∃ i j, H i j ≠ 0 := by
      by_contra! h
      exact hNe (Matrix.ext h)
    obtain ⟨i,j,hij⟩ := he
    exact hOnlyCross i j hij ((ha i j hij).1.trans (ha i j hij).2.symm))
  exact quantum_model_clock_rank_ge_fifteen_multirectangle_ppt_not_gie
    m ctx H hH hDiag hKer hSupport hFullA hFullB hRankA hRankB word hWord ρ (by
      rw [hOut,hCirc,terminalMatter])

/-- The rank-fifteen terminal return uses component-dependent output
frames only in the single-order matching branch. On each positive-weight
component the frame condition applies to the actual full-destination
terminal, regardless of the intermediate letter frames. -/
theorem ctx_clock_rank_ge_fifteen_terminal_ppt_of_component_frames
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFullA : ∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤)
    (hFullB : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (hRankA : 15 ≤ Module.finrank ℂ (coupledClockSliceSubspace ctx.swap))
    (hRankB : 15 ≤ Module.finrank ℂ (coupledClockSliceSubspace ctx))
    (hρA : (matterMarginalA ctx.ω.matrix).PosDef)
    (hρB : (partialTraceLeftQ ctx.ω.matrix).PosDef)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) (ρ : Density (Qubit × B))
    (hFrames : ∀ a : Qubit, (∀ i j, H i j ≠ 0 → i.1 = a ∧ j.1 = a) →
      (∀ c : GraphComp H hH, Fintype.card {i // compOf H hH i = c} ≤ 2) →
      (∀ p q : Path, p ≠ q → ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2) → ctx.ω.matrix p q = 0) ∧
      ∀ c, 0 < componentWeight H hH ρ c →
      ∃ A D : CMatrix Qubit Qubit, A * Aᴴ = 1 ∧ D * Dᴴ = 1 ∧
        ∀ (p q : Path) (i j : Qubit × B), compOf H hH j = c → p ≠ q →
          (((A ⊗ₖ D)ᴴ ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * ctx.T) (p,i) (q,j) = 0) :
    (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef := by
  by_cases hSep : IsPSDProductSum (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ.matrix) * (localCircuit word)ᴴ))
  · rw [hT, ← terminalMatter] at hSep
    exact isPSDProductSum_ppt hSep
  · obtain ⟨⟨a,ha⟩,hSmall,_,_,_⟩ := ctx_clock_rank_ge_fifteen_nonseparable_obstruction
      ctx H hH hDiag hNe hKer hFullA hFullB hRankA hRankB hρA hρB word hWord ρ hSep
    obtain ⟨hX,hF⟩ := hFrames a ha hSmall
    apply ctx_terminal_ppt_of_component_ppt ctx H hH hKer ρ
    intro c hc
    obtain ⟨A,D,hA,hD,hSupp⟩ := hF c hc
    exact ctx_terminal_component_local_output_frame_xstate_ppt ctx hX H hH ρ c hc
      A D hA hD hSupp

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12ActiveClose
