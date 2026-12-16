import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossFinish

/-! The signed order orbit when the terminal factors across a spectator qubit. -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix Kronecker Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossComplete

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR12Close HeadlineShadowGQuantumB2NativeR12Master
open HeadlineShadowGQuantumB2NativeR1MixedMaster HeadlineShadowGQuantumB2NativeR2NoCrossFinish
open HeadlineShadowGQuantumB2R3

open private partialTraceRight_matter_conj from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12ActiveClose
open private activeReadoutLinear siteBSlice siteB_readout_slice clockHeisenberg_pairing
  clockHeisenbergSlice_matUnit from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Master
open private clock_projection_eq_rectangle from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedFinish
open private forbidden_single_kernel localLiftB_mediator_tensor from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedMaster
open private mixed_cross_full site_powers_admitted from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossFinish
open private inQuantumShadowKernel_swap_iff from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)
private abbrev QMat := CMatrix Qubit Qubit
private abbrev Matter := CMatrix Path Path

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Embed a tensor product across Alice and (Bob, mediator) in the native layout. -/
def spectatorTensor (U : QMat) (g : SiteGate B) : Gate B :=
  (U ⊗ₖ g).submatrix bgLayout bgLayout

omit [DecidableEq B] [Nonempty B] in
private theorem spectatorTensor_mul (U V : QMat) (g h : SiteGate B) :
    spectatorTensor U g * spectatorTensor V h = spectatorTensor (U * V) (g * h) := by
  simp only [spectatorTensor, Matrix.submatrix_mul_equiv, Matrix.mul_kronecker_mul]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem spectatorTensor_adjoint (U : QMat) (g : SiteGate B) :
    (spectatorTensor U g)ᴴ = spectatorTensor Uᴴ gᴴ := by
  simp only [spectatorTensor, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem spectatorTensor_mediator (P : BusMat B) :
    spectatorTensor (1 : QMat) ((1 : QMat) ⊗ₖ P) = (1 : Matter) ⊗ₖ P :=
  localLiftB_mediator_tensor P

omit [Fintype B] [Nonempty B] in
private theorem spectatorTensor_output (U : QMat) :
    spectatorTensor U (1 : SiteGate B) = (U ⊗ₖ (1 : QMat)) ⊗ₖ (1 : BusMat B) := by
  ext ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
  by_cases hb : b = d <;> by_cases hi : i = j <;>
    simp [spectatorTensor, bgLayout, Matrix.kroneckerMap_apply, hb, hi]

omit [Fintype B] [Nonempty B] in
private theorem spectatorTensor_one :
    spectatorTensor (1 : QMat) (1 : SiteGate B) = 1 := by
  rw [spectatorTensor_output, Matrix.one_kronecker_one, Matrix.one_kronecker_one]

omit [Nonempty B] in
private theorem spectatorTensor_pow (U : QMat) (g : SiteGate B) (n : ℕ) :
    spectatorTensor U g ^ n = spectatorTensor (U ^ n) (g ^ n) := by
  induction n with
  | zero => simp only [pow_zero, spectatorTensor_one]
  | succ n ih => rw [pow_succ, ih, spectatorTensor_mul, pow_succ, pow_succ]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem spectatorTensor_one_left_injective :
    Function.Injective (spectatorTensor (1 : QMat) : SiteGate B → Gate B) := by
  intro g h he
  ext ⟨b,i⟩ ⟨d,j⟩
  simpa [spectatorTensor, bgLayout, Matrix.kroneckerMap_apply] using
    congrFun (congrFun he (((0 : Qubit), b), i)) (((0 : Qubit), d), j)

omit [Nonempty B] in
private theorem readout_of_spectatorTensor_zero (U : QMat) (hU : Uᴴ * U = 1)
    (g : SiteGate B) (ω : Matter) (X : BusMat B)
    (h : nativeMatterReadout (spectatorTensor U g) ω X = 0) :
    nativeMatterReadout (localLiftB g) ω X = 0 := by
  let A := U ⊗ₖ (1 : QMat)
  let L := A ⊗ₖ (1 : BusMat B)
  have hL : spectatorTensor U g = L * localLiftB g := by
    rw [show L = spectatorTensor U (1 : SiteGate B) from (spectatorTensor_output U).symm]
    change _ = spectatorTensor U 1 * spectatorTensor 1 g
    rw [spectatorTensor_mul, mul_one, one_mul]
  have hAu : Aᴴ * A = 1 := by
    simp only [A, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hU, Matrix.one_mul, Matrix.one_kronecker_one]
  let R := localLiftB g * (ω ⊗ₖ X) * (localLiftB g)ᴴ
  have hForm : spectatorTensor U g * (ω ⊗ₖ X) * (spectatorTensor U g)ᴴ =
      L * R * Lᴴ := by
    rw [hL, Matrix.conjTranspose_mul]
    simp only [R, Matrix.mul_assoc]
  change partialTraceRight (_ * _ * _) = 0 at h
  rw [hForm] at h
  change partialTraceRight ((A ⊗ₖ (1 : BusMat B)) * R *
    (A ⊗ₖ (1 : BusMat B))ᴴ) = 0 at h
  rw [partialTraceRight_matter_conj] at h
  let Y := partialTraceRight R
  change A * Y * Aᴴ = 0 at h
  change Y = 0
  calc
    Y = (Aᴴ * A) * Y * (Aᴴ * A) := by rw [hAu, Matrix.one_mul, Matrix.mul_one]
    _ = Aᴴ * (A * Y * Aᴴ) * A := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]

private theorem spectatorTensor_cross_heisenberg_zero (ctx : QuantumContext B)
    (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (hFull : ∀ a b, a ≠ b → matterClockSliceSubspace ctx a b = ⊤)
    (U : QMat) (hU : Uᴴ * U = 1) (g : SiteGate B)
    (hW : spectatorTensor U g ∈ ctx.G) (O : QMat) (u v : Qubit)
    (i j : Label B) (hij : i.1 ≠ j.1) :
    activeHeisenbergBlock g O u v i j = 0 := by
  let X : BusMat B := Matrix.single j i 1
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X :=
    forbidden_single_kernel ctx H hk j i (fun h => hij (congrArg Prod.fst h.symm)) (hCross i j hij)
  have hSupp (r s : Label B) (h : X r s ≠ 0) : r.1 = j.1 ∧ s.1 = i.1 := by
    by_contra hb
    apply h
    exact Matrix.single_apply_of_ne _ _ _ _ _ (fun e => hb
      ⟨congrArg Prod.fst e.1.symm, congrArg Prod.fst e.2.symm⟩)
  have hNative (n : ℕ) :
      nativeMatterReadout (localLiftB g) (clockedMatter ctx j.1 i.1 n) X = 0 :=
    readout_of_spectatorTensor_zero U hU g _ X
      (ctx_clock_right_supported_annihilation ctx _ hW X hX j.1 i.1 hSupp n)
  let F := activeReadoutLinear g X
  have hSpan : matterClockSliceSubspace ctx j.1 i.1 ≤ LinearMap.ker F := by
    rw [← clock_projection_eq_rectangle]
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨n,r,s⟩,rfl⟩
    change F (siteBSlice (clockedMatter ctx j.1 i.1 n) r s) = 0
    rw [show F (siteBSlice (clockedMatter ctx j.1 i.1 n) r s) =
      siteBSlice (nativeMatterReadout (localLiftB g) (clockedMatter ctx j.1 i.1 n) X) r s
      from (siteB_readout_slice g _ X r s).symm, hNative]
    rfl
  have hMem : matUnit v u ∈ matterClockSliceSubspace ctx j.1 i.1 := by
    rw [hFull _ _ hij.symm]
    trivial
  have hRead : activeMatterReadout g (matUnit v u) X = 0 :=
    LinearMap.mem_ker.mp (hSpan hMem)
  have h := clockHeisenberg_pairing g (matUnit v u) O X
  change _ = (O * activeMatterReadout g (matUnit v u) X).trace at h
  rwa [hRead, Matrix.mul_zero, Matrix.trace_zero, clockHeisenbergSlice_matUnit,
    Matrix.trace_mul_single, MulOpposite.op_one, one_smul] at h

/-- The clock probes test an admitted tensor-factored word in the whole native group.
The active factor itself need not be a group element. -/
theorem ctx_spectatorTensor_transports_order (ctx : QuantumContext B)
    (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (hFull : ∀ a b, a ≠ b → matterClockSliceSubspace ctx a b = ⊤)
    (U : QMat) (hU : Uᴴ * U = 1) (g : SiteGate B)
    (hW : spectatorTensor U g ∈ ctx.G) (a : Qubit) :
    ∃ D : BusMat B, spectatorTensor U g * ((1 : Matter) ⊗ₖ orderProj a) *
      (spectatorTensor U g)ᴴ = (1 : Matter) ⊗ₖ D := by
  have hg : gᴴ * g = 1 := by
    apply spectatorTensor_one_left_injective
    simpa only [spectatorTensor_adjoint, spectatorTensor_mul, hU, spectatorTensor_one] using
      (ctx.hG_unit _ hW).1
  obtain ⟨D, _, _, hD⟩ := active_transports_order_projector g hg
    (spectatorTensor_cross_heisenberg_zero ctx H hk hCross hFull U hU g hW) a
  refine ⟨D, ?_⟩
  rw [← spectatorTensor_mediator (orderProj a), spectatorTensor_adjoint,
    spectatorTensor_mul, spectatorTensor_mul, mul_one, mul_eq_one_comm.mp hU, hD,
    spectatorTensor_mediator]

/-- No strict no-cross phase can occur when the terminal factors across the
spectator qubit, even if the literal letters on opposite sites fail to commute. -/
theorem ctx_no_strict_b2_of_spectator_factorization (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (hFull : ∀ a b, a ≠ b → matterClockSliceSubspace ctx a b = ⊤)
    (U : QMat) (hU : Uᴴ * U = 1) (g : SiteGate B)
    (hT : ctx.T = spectatorTensor U g) : False := by
  apply ctx_no_strict_b2_of_mediator_order_history ctx H hH hd hn hk hCross
  intro n
  have hP := site_powers_admitted ctx ctx.T ctx.hT_mem n
  have he : ctx.Tᴴ ^ n = spectatorTensor (Uᴴ ^ n) (gᴴ ^ n) := by
    rw [hT, spectatorTensor_adjoint, spectatorTensor_pow]
  have hUn : (Uᴴ ^ n)ᴴ * Uᴴ ^ n = 1 := by
    rw [Matrix.conjTranspose_pow, Matrix.conjTranspose_conjTranspose,
      ← (show Commute U Uᴴ from (mul_eq_one_comm.mp hU).trans hU.symm).mul_pow,
      mul_eq_one_comm.mp hU, one_pow]
  rw [he]
  exact ctx_spectatorTensor_transports_order ctx H hk hCross hFull _ hUn _ (he ▸ hP) 0

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem siteA_factor_is_spectatorTensor (U : QMat) (V : BusMat B) :
    localLiftA (U ⊗ₖ V) = spectatorTensor U ((1 : QMat) ⊗ₖ V) := by
  ext ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
  by_cases h : b = d <;>
    simp [spectatorTensor, bgLayout, Matrix.kroneckerMap_apply, h]

omit [Nonempty B] in
private theorem circuit_spectatorTensor (word : List (LocalLetter B))
    (hA : ∀ g, LocalLetter.siteA g ∈ word → ∃ (U : QMat) (V : BusMat B),
      Uᴴ * U = 1 ∧ g = U ⊗ₖ V) :
    ∃ (U : QMat) (g : SiteGate B), Uᴴ * U = 1 ∧ localCircuit word = spectatorTensor U g := by
  induction word with
  | nil =>
    exact ⟨1, 1, by simp, spectatorTensor_one.symm⟩
  | cons l word ih =>
    obtain ⟨U, g, hU, hg⟩ := ih (fun k hk => hA k (List.mem_cons_of_mem _ hk))
    cases l with
    | siteA M =>
      obtain ⟨V, N, hV, rfl⟩ := hA M List.mem_cons_self
      refine ⟨U * V, g * (1 ⊗ₖ N), ?_, ?_⟩
      · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Vᴴ, ← Matrix.mul_assoc Uᴴ,
          hU, Matrix.one_mul, hV]
      · simp only [localCircuit, hg, LocalLetter.toMatrix, siteA_factor_is_spectatorTensor,
          spectatorTensor_mul]
    | siteB M =>
      refine ⟨U, g * M, hU, ?_⟩
      rw [localCircuit, hg]
      change spectatorTensor U g * spectatorTensor 1 M = _
      rw [spectatorTensor_mul, mul_one]

private theorem profile_full_cross (ctx : QuantumContext B)
    (hProfile :
      (MixedClockProfile ctx.swap ∧ (∀ a b, matterClockSliceSubspace ctx a b = ⊤)) ∨
      (MixedClockProfile ctx ∧ (∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤))) :
    (∀ a b, a ≠ b → matterClockSliceSubspace ctx a b = ⊤) ∧
      (∀ a b, a ≠ b → matterClockSliceSubspace ctx.swap a b = ⊤) := by
  rcases hProfile with ⟨h, hf⟩ | ⟨h, hf⟩
  · exact ⟨fun a b _ => hf a b, mixed_cross_full ctx.swap h⟩
  · exact ⟨mixed_cross_full ctx h, fun a b _ => hf a b⟩

/-- In either IG/GI orientation the terminal can factor across neither matter
qubit in a strict no-cross context. The word may use both sites. -/
theorem ctx_no_strict_b2_iggi_nocross_of_factored_terminal (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (hProfile :
      (MixedClockProfile ctx.swap ∧ (∀ a b, matterClockSliceSubspace ctx a b = ⊤)) ∨
      (MixedClockProfile ctx ∧ (∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤)))
    (hFactor :
      (∃ (U : QMat) (g : SiteGate B), Uᴴ * U = 1 ∧ ctx.T = spectatorTensor U g) ∨
      (∃ (U : QMat) (g : SiteGate B), Uᴴ * U = 1 ∧ ctx.swap.T = spectatorTensor U g)) :
    False := by
  obtain ⟨hFull, hFullSwap⟩ := profile_full_cross ctx hProfile
  rcases hFactor with ⟨U, g, hU, he⟩ | ⟨U, g, hU, he⟩
  · exact ctx_no_strict_b2_of_spectator_factorization ctx H hH hd hn hk hCross hFull U hU g he
  · exact ctx_no_strict_b2_of_spectator_factorization ctx.swap H hH hd hn
      (fun X => (inQuantumShadowKernel_swap_iff ctx X).trans (hk X))
      hCross hFullSwap U hU g he

/-- Arbitrarily long IG/GI words with tensor-product letters throughout
one site are excluded. Shared mediator factors can make the interleaving
noncommuting. -/
theorem ctx_no_strict_b2_iggi_nocross_of_factored_site_letters (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (hProfile :
      (MixedClockProfile ctx.swap ∧ (∀ a b, matterClockSliceSubspace ctx a b = ⊤)) ∨
      (MixedClockProfile ctx ∧ (∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤)))
    (word : List (LocalLetter B)) (hT : localCircuit word = ctx.T)
    (hLetters :
      (∀ g, LocalLetter.siteA g ∈ word → ∃ (U : QMat) (V : BusMat B),
        Uᴴ * U = 1 ∧ g = U ⊗ₖ V) ∨
      (∀ g, LocalLetter.siteB g ∈ word → ∃ (U : QMat) (V : BusMat B),
        Uᴴ * U = 1 ∧ g = U ⊗ₖ V)) : False := by
  apply ctx_no_strict_b2_iggi_nocross_of_factored_terminal ctx H hH hd hn hk hCross hProfile
  rcases hLetters with hA | hB
  · obtain ⟨U, g, hU, hg⟩ := circuit_spectatorTensor word hA
    exact Or.inl ⟨U, g, hU, hT.symm.trans hg⟩
  · let swapped := word.map LocalLetter.swap
    have hA (g : SiteGate B) (hg : LocalLetter.siteA g ∈ swapped) :
        ∃ (U : QMat) (V : BusMat B), Uᴴ * U = 1 ∧ g = U ⊗ₖ V := by
      obtain ⟨l, hl, he⟩ := List.mem_map.mp hg
      cases l with
      | siteA f => simp [LocalLetter.swap] at he
      | siteB f =>
        have hf : f = g := LocalLetter.siteA.inj he
        subst f
        exact hB _ hl
    obtain ⟨U, g, hU, hg⟩ := circuit_spectatorTensor swapped hA
    have hSwap : localCircuit swapped = ctx.swap.T := by
      change localCircuit (word.map LocalLetter.swap) = swapWholeMatrix ctx.T
      rw [← localCircuit_swap, hT]
    exact Or.inr ⟨U, g, hU, hSwap.symm.trans hg⟩

/-- Native threshold exclusion for strict IG/GI terminals factoring across
either matter qubit. The contradiction is independent of the comparison
density and the size of the finite bus. -/
theorem quantum_strict_b2_r2_iggi_nocross_not_gie_of_factored_terminal
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (hProfile :
      (MixedClockProfile ctx.swap ∧ (∀ a b, matterClockSliceSubspace ctx a b = ⊤)) ∨
      (MixedClockProfile ctx ∧ (∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤)))
    (hFactor :
      (∃ (U : QMat) (g : SiteGate B), Uᴴ * U = 1 ∧ ctx.T = spectatorTensor U g) ∨
      (∃ (U : QMat) (g : SiteGate B), Uᴴ * U = 1 ∧ ctx.swap.T = spectatorTensor U g)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (ctx_no_strict_b2_iggi_nocross_of_factored_terminal ctx H hH hd hn hk hCross hProfile hFactor).elim

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossComplete
