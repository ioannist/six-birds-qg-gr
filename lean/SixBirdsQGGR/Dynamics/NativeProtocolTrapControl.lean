import SixBirdsQGGR.Operational.L0.TotalDomain
import SixBirdsQGGR.Dynamics.D1MixingLabelControl

/-! SOURCE ONLY. A bounded ProtocolTrap control on the actual native finite
permutation orbit of one normalized switch seed. The finite presentation need
not be injective. Both random-scan branches project to actual native updates;
their randomization is an implemented complete two-report Kraus instrument.
The internal reversible phase clock is part of this control, not a claim that
the separate deterministic append-log dispatcher is reversible. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Classical

namespace SixBirdsQGGR.Dynamics.NativeProtocolTrapControl
open Process Operational.History Operational.Experiments
open Operational.Experiments.Physical

abbrev Presentation := Equiv.Perm Final
abbrev Phase := Qubit
abbrev Control := Presentation × Phase

def permutationChannel (g : Presentation) : KrausChannel Final :=
  KrausChannel.ofIsometry (D1MixingLabelControl.permutationMatrix g)
    (D1MixingLabelControl.permutationMatrix_valid g)

def permute (g : Presentation) (W : CMatrix Wire Wire) : CMatrix Wire Wire :=
  FinalOperations.apply (permutationChannel g).operator W

theorem permute_entry (g : Presentation) (W : CMatrix Wire Wire)
    (a b : Lab) (f h : Final) :
    permute g W (attach a f) (attach b h) = W (attach a (g f)) (attach b (g h)) := by
  have hk : krausMap (permutationChannel g).operator (FinalOperations.block W a b) =
      D1MixingLabelControl.permutationMatrix g * FinalOperations.block W a b *
        (D1MixingLabelControl.permutationMatrix g)ᴴ := by
    simp [permutationChannel, KrausChannel.ofIsometry, krausMap]
  change krausMap (permutationChannel g).operator (FinalOperations.block W a b) f h = _
  rw [hk, D1MixingLabelControl.permutationMatrix_conjugation]
  rfl

theorem permute_trans (a g : Presentation) (W : CMatrix Wire Wire) :
    permute a (permute g W) = permute (a.trans g) W := by
  ext ⟨ai,ao,bi,bo,t,c⟩ ⟨ai',ao',bi',bo',t',c'⟩
  change permute a (permute g W) (attach (ai,ao,bi,bo) (t,c))
      (attach (ai',ao',bi',bo') (t',c')) =
    permute (a.trans g) W (attach (ai,ao,bi,bo) (t,c))
      (attach (ai',ao',bi',bo') (t',c'))
  simp only [permute_entry,Equiv.trans_apply]

theorem permute_refl (W : CMatrix Wire Wire) : permute (Equiv.refl Final) W = W := by
  ext ⟨ai,ao,bi,bo,t,c⟩ ⟨ai',ao',bi',bo',t',c'⟩
  exact permute_entry (Equiv.refl Final) W (ai,ao,bi,bo) (ai',ao',bi',bo') (t,c) (t',c')

def seedMatrix : CMatrix Wire Wire := switch WitnessModel.target (sectorDensity 0).matrix

def seedPoint : ContinuationDomains.TotalCarrier := by
  let p := Preparation.ofDensity (sectorDensity 0) WitnessModel.target WitnessModel.target_normalized
  exact ⟨state (ContinuationDomains.preparedTotal p []),p,[],rfl⟩

theorem seed_matrix : Physical.matrix seedPoint.val = seedMatrix := by
  change (ContinuationDomains.preparedTotal
    (Preparation.ofDensity (sectorDensity 0) WitnessModel.target WitnessModel.target_normalized) []).raw = _
  rw [ContinuationDomains.prepared_total_raw, Continuation.run_nil]
  change switch WitnessModel.target
      (Preparation.ofDensity (sectorDensity 0) WitnessModel.target WitnessModel.target_normalized).control.matrix = _
  rw [Preparation.of_density_control] <;> rfl

def nativePoint (g : Presentation) : ContinuationDomains.TotalCarrier :=
  ContinuationDomains.completeUpdate seedPoint (permutationChannel g)

def nativeOrbit : Set ContinuationDomains.TotalCarrier := Set.range nativePoint

theorem presentation_card : Fintype.card Presentation = 24 := by
  rw [Fintype.card_perm]
  norm_num [Final,Qubit,Fintype.card_prod]

theorem native_orbit_finite : nativeOrbit.Finite := Set.finite_range nativePoint

theorem native_update_matrix (p : ContinuationDomains.TotalCarrier) (g : Presentation) :
    Physical.matrix (ContinuationDomains.completeUpdate p (permutationChannel g)).val =
      permute g (Physical.matrix p.val) :=
  ContinuationDomains.complete_update_square p (permutationChannel g)

theorem native_point_matrix (g : Presentation) :
    Physical.matrix (nativePoint g).val = permute g seedMatrix := by
  rw [nativePoint, native_update_matrix, seed_matrix]

/-- Exact action on the actual native point; no presentation injectivity. -/
theorem native_point_action (a g : Presentation) :
    ContinuationDomains.completeUpdate (nativePoint g) (permutationChannel a) =
      nativePoint (a.trans g) := by
  apply Subtype.ext
  apply Physical.matrix_injective
  rw [native_update_matrix, native_point_matrix, native_point_matrix, permute_trans]

theorem native_orbit_closed (a : Presentation) (p : ContinuationDomains.TotalCarrier)
    (hp : p ∈ nativeOrbit) : ContinuationDomains.completeUpdate p (permutationChannel a) ∈ nativeOrbit := by
  obtain ⟨g,rfl⟩ := hp
  exact ⟨a.trans g,(native_point_action a g).symm⟩

theorem native_point_refl : nativePoint (Equiv.refl Final) = seedPoint := by
  apply Subtype.ext
  apply Physical.matrix_injective
  rw [native_point_matrix, permute_refl, seed_matrix]

def basis0 : Final := (0,0)
def basis1 : Final := (0,1)
def basis2 : Final := (1,0)
def leftSwap : Presentation := Equiv.swap basis0 basis1
def rightSwap : Presentation := Equiv.swap basis1 basis2
def zeroLab : Lab := (0,0,0,0)
def comparisonIndex : Wire := attach zeroLab basis2

theorem left_then_right_entry :
    permute rightSwap (permute leftSwap seedMatrix) comparisonIndex comparisonIndex = 1 := by
  change permute rightSwap (permute leftSwap seedMatrix)
    (attach zeroLab basis2) (attach zeroLab basis2) = 1
  simp only [permute_entry]
  norm_num [leftSwap, rightSwap, basis0, basis1, basis2, Equiv.swap_apply_def,
    zeroLab, seedMatrix, switch_entry, amplitude, gamma, WitnessModel.target,
    sectorDensity_entry, attach]

theorem right_then_left_entry :
    permute leftSwap (permute rightSwap seedMatrix) comparisonIndex comparisonIndex = 0 := by
  change permute leftSwap (permute rightSwap seedMatrix)
    (attach zeroLab basis2) (attach zeroLab basis2) = 0
  simp only [permute_entry]
  norm_num [leftSwap, rightSwap, basis0, basis1, basis2, Equiv.swap_apply_def,
    zeroLab, seedMatrix, switch_entry, amplitude, gamma, WitnessModel.target,
    sectorDensity_entry, attach]

/-- Noncommutation on an actual generated physical process, not only syntax. -/
theorem actual_native_noncommutation :
    ContinuationDomains.completeUpdate
      (ContinuationDomains.completeUpdate seedPoint (permutationChannel leftSwap))
      (permutationChannel rightSwap) ≠
    ContinuationDomains.completeUpdate
      (ContinuationDomains.completeUpdate seedPoint (permutationChannel rightSwap))
      (permutationChannel leftSwap) := by
  intro he
  have h := congrArg (fun p : ContinuationDomains.TotalCarrier =>
    Physical.matrix p.val comparisonIndex comparisonIndex) he
  simp only [native_update_matrix, seed_matrix] at h
  rw [left_then_right_entry, right_then_left_entry] at h
  norm_num at h

def phasePermutation (φ : Phase) : Presentation := if φ=0 then leftSwap else rightSwap

theorem phase_permutation_involutive (φ : Phase) : Function.Involutive (phasePermutation φ) := by
  intro f
  by_cases h : φ=0 <;> simp [phasePermutation,h,leftSwap,rightSwap]

def clockStep (z : Control) : Control := (z.1, Equiv.swap 0 1 z.2)
def stateStep (z : Control) : Control := ((phasePermutation z.2).trans z.1,z.2)

theorem clock_involutive : Function.Involutive clockStep := by
  rintro ⟨g,φ⟩
  apply Prod.ext
  · rfl
  · exact Equiv.swap_apply_self 0 1 φ

theorem state_involutive : Function.Involutive stateStep := by
  rintro ⟨g,φ⟩
  apply Prod.ext
  · apply Equiv.ext
    intro f
    change g (phasePermutation φ (phasePermutation φ f)) = g f
    rw [phase_permutation_involutive φ f]
  · rfl

def clockKernel (φ ψ : Phase) : ℝ := if ψ=Equiv.swap 0 1 φ then 1 else 0

def phaseKernel (φ : Phase) (g h : Presentation) : ℝ := by
  classical
  exact if h=(phasePermutation φ).trans g then 1 else 0

theorem clock_kernel_row (φ : Phase) : ∑ ψ,clockKernel φ ψ = 1 := by
  simp [clockKernel]

theorem clock_kernel_nonnegative (φ ψ : Phase) : 0 ≤ clockKernel φ ψ := by
  unfold clockKernel
  split_ifs <;> norm_num

theorem phase_kernel_row (φ : Phase) (g : Presentation) : ∑ h,phaseKernel φ g h = 1 := by
  classical
  simp [phaseKernel]

theorem phase_kernel_nonnegative (φ : Phase) (g h : Presentation) : 0 ≤ phaseKernel φ g h := by
  classical
  unfold phaseKernel
  split_ifs <;> norm_num

theorem clock_kernel_symmetric (φ ψ : Phase) : clockKernel φ ψ=clockKernel ψ φ := by
  have he : ψ=Equiv.swap 0 1 φ ↔ φ=Equiv.swap 0 1 ψ := by
    constructor
    · intro h; rw [h]; simp
    · intro h; rw [h]; simp
  simp only [clockKernel,he]

theorem phase_kernel_symmetric (φ : Phase) (g h : Presentation) :
    phaseKernel φ g h=phaseKernel φ h g := by
  classical
  have hinv (q : Presentation) :
      (phasePermutation φ).trans ((phasePermutation φ).trans q)=q := by
    apply Equiv.ext
    intro f
    change q (phasePermutation φ (phasePermutation φ f)) = q f
    rw [phase_permutation_involutive]
  have he : h=(phasePermutation φ).trans g ↔ g=(phasePermutation φ).trans h := by
    constructor
    · intro hh; rw [hh]; exact (hinv g).symm
    · intro hg; rw [hg]; exact (hinv h).symm
  simp only [phaseKernel,he]

def branchAction (b : Qubit) (z : Control) : Control := if b=0 then clockStep z else stateStep z
def nativeProjection (z : Control) : ContinuationDomains.TotalCarrier × Phase := (nativePoint z.1,z.2)

def nativeBranch (b : Qubit) (p : ContinuationDomains.TotalCarrier × Phase) :
    ContinuationDomains.TotalCarrier × Phase :=
  if b=0 then (p.1,Equiv.swap 0 1 p.2)
  else (ContinuationDomains.completeUpdate p.1 (permutationChannel (phasePermutation p.2)),p.2)

theorem native_branch_square (b : Qubit) (z : Control) :
    nativeProjection (branchAction b z) = nativeBranch b (nativeProjection z) := by
  by_cases h : b=0
  · simp only [branchAction,nativeBranch,h,ite_true,clockStep,nativeProjection]
  · simp only [branchAction,nativeBranch,h,ite_false,stateStep,nativeProjection]
    exact Prod.ext (native_point_action (phasePermutation z.2) z.1).symm rfl

/-- Equal native presentations have equal physical successors in each branch. -/
theorem native_branch_fiber (b : Qubit) (z w : Control)
    (h : nativeProjection z = nativeProjection w) :
    nativeProjection (branchAction b z) = nativeProjection (branchAction b w) := by
  rw [native_branch_square,native_branch_square,h]

universe ua ub uc va vb vc
theorem native_valid (z : Control) :
    ProjectorValid (Physical.matrix (nativePoint z.1).val) ∧
      ProbabilityValid.{ua,ub,uc,va,vb,vc} (Physical.matrix (nativePoint z.1).val) := by
  have h := ContinuationDomains.total_reachable (nativePoint z.1)
  exact ⟨Continuation.reachable_projector_valid _ h,Continuation.reachable_probability_valid _ h⟩

/-- Two rational hidden copies realize each exact one-half choice branch. -/
def choiceOperator (φ : Phase) (b k : Qubit) : CMatrix Final Final :=
  (1/2 : ℂ) • (if b=0 then 1 else D1MixingLabelControl.permutationMatrix (phasePermutation φ))

theorem choice_complete (φ : Phase) :
    (∑ b : Qubit, ∑ k : Qubit, (choiceOperator φ b k)ᴴ * choiceOperator φ b k) = 1 := by
  have hu := D1MixingLabelControl.permutationMatrix_valid (phasePermutation φ)
  change (∑ b : Qubit, ∑ k : Qubit, (choiceOperator φ b k)ᴴ * choiceOperator φ b k) = _
  simp only [choiceOperator,Fin.sum_univ_two]
  norm_num [Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,show
      (D1MixingLabelControl.permutationMatrix (phasePermutation φ))ᴴ *
        D1MixingLabelControl.permutationMatrix (phasePermutation φ)=1 from hu] <;> module

def choiceInstrument (φ : Phase) : FinalOperations.Instrument :=
  ⟨2,2,choiceOperator φ,choice_complete φ⟩

theorem two_half_kraus (U X : CMatrix Final Final) :
    krausMap (fun _ : Qubit => (1/2 : ℂ) • U) X = (1/2 : ℂ) • (U*X*Uᴴ) := by
  simp only [krausMap,Fin.sum_univ_two,Matrix.conjTranspose_smul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  norm_num <;> module

theorem choice_branch_matrix (φ b : Qubit) (W : CMatrix Wire Wire) :
    (choiceInstrument φ).branch b W =
      (1/2 : ℂ) • (if b=0 then W else permute (phasePermutation φ) W) := by
  ext i j
  change krausMap (fun k : Qubit => choiceOperator φ b k)
      (FinalOperations.block W (labIndex i) (labIndex j)) (finalIndex i) (finalIndex j) = _
  by_cases h : b=0
  · simp only [choiceOperator,h,ite_true]
    rw [two_half_kraus]
    simp [FinalOperations.block,Matrix.one_mul,Matrix.mul_one,Matrix.conjTranspose_one,
      Matrix.smul_apply,attach]
  · simp only [choiceOperator,h,ite_false]
    rw [two_half_kraus]
    have hk : krausMap (permutationChannel (phasePermutation φ)).operator
        (FinalOperations.block W (labIndex i) (labIndex j)) =
        D1MixingLabelControl.permutationMatrix (phasePermutation φ) *
          FinalOperations.block W (labIndex i) (labIndex j) *
          (D1MixingLabelControl.permutationMatrix (phasePermutation φ))ᴴ := by
      simp [permutationChannel,KrausChannel.ofIsometry,krausMap]
    simp only [permute,FinalOperations.apply,hk,Matrix.smul_apply,smul_eq_mul]

/-- Actual complete local testers give probability one half for each report. -/
theorem choice_report_probability (p : ContinuationDomains.TotalCarrier) (φ b : Qubit)
    (M N : Choi) (hM : ChoiTP M) (hN : ChoiTP N) :
    born M N ((choiceInstrument φ).branch b (Physical.matrix p.val)) = (1/2 : ℂ) := by
  rw [choice_branch_matrix,born_smul_process]
  by_cases h : b=0
  · rw [if_pos h,ContinuationDomains.total_test_normalized p M N hM hN]
    ring
  · rw [if_neg h,← native_update_matrix]
    rw [ContinuationDomains.total_test_normalized _ M N hM hN]
    ring

/-- The implemented selected branch is one half of the very same native
successor used in the stochastic control, including the phase-only branch. -/
theorem choice_native_branch_return (p : ContinuationDomains.TotalCarrier × Phase) (b : Qubit) :
    (choiceInstrument p.2).branch b (Physical.matrix p.1.val) =
      (1/2 : ℂ) • Physical.matrix (nativeBranch b p).1.val := by
  rw [choice_branch_matrix]
  by_cases h : b=0
  · simp only [nativeBranch,h,ite_true]
  · simp only [nativeBranch,h,ite_false]
    rw [native_update_matrix]

def delta (f : Control → Control) (z w : Control) : ℝ := by
  classical
  exact if w=f z then 1 else 0
def kernel (z w : Control) : ℝ := (1/2)*delta clockStep z w + (1/2)*delta stateStep z w

theorem delta_symmetric (f : Control → Control) (hf : Function.Involutive f) (z w : Control) :
    delta f z w = delta f w z := by
  have he : w=f z ↔ z=f w := by
    constructor
    · intro h; rw [h]; exact (hf z).symm
    · intro h; rw [h]; exact (hf w).symm
  simp only [delta,he]

theorem delta_row (f : Control → Control) (z : Control) : ∑ w, delta f z w = 1 := by
  classical
  simp [delta]

theorem kernel_nonnegative (z w : Control) : 0 ≤ kernel z w := by
  unfold kernel delta
  split_ifs <;> norm_num

theorem kernel_row (z : Control) : ∑ w, kernel z w = 1 := by
  simp only [kernel,Finset.sum_add_distrib,← Finset.mul_sum,delta_row]
  norm_num

theorem kernel_symmetric (z w : Control) : kernel z w = kernel w z := by
  rw [kernel,kernel,delta_symmetric clockStep clock_involutive,
    delta_symmetric stateStep state_involutive]

/-- The exact ProtocolTrap asynchronous lift on the native presentation. -/
theorem lifted_formula (g h : Presentation) (φ ψ : Phase) :
    kernel (g,φ) (h,ψ) =
      (1/2 : ℝ)*(if h=g then clockKernel φ ψ else 0) +
      (1/2 : ℝ)*(if ψ=φ then phaseKernel φ g h else 0) := by
  classical
  by_cases hg : h=g <;> by_cases hp : ψ=φ <;>
    simp [kernel,delta,clockStep,stateStep,clockKernel,
      phaseKernel,Prod.mk.injEq,hg,hp]

/-- Exact asynchronous mixture, with no external time argument. -/
theorem random_scan_choice (z w : Control) :
    kernel z w = ∑ b : Qubit, if branchAction b z=w then (1/2 : ℝ) else 0 := by
  classical
  by_cases hc : w=clockStep z <;> by_cases hs : w=stateStep z <;>
    norm_num [Fin.sum_univ_two,branchAction,delta,kernel,hc,hs,eq_comm]

/-- A positive transition always has one of the proved actual native branches. -/
theorem positive_transition_native (z w : Control) (hp : 0<kernel z w) :
    ∃ b : Qubit,nativeProjection w=nativeBranch b (nativeProjection z) := by
  classical
  by_cases hc : w=clockStep z
  · refine ⟨0,?_⟩
    rw [hc]
    simpa only [branchAction,ite_true] using native_branch_square 0 z
  · by_cases hs : w=stateStep z
    · refine ⟨1,?_⟩
      rw [hs]
      simpa only [branchAction,show (1 : Qubit)≠0 by decide,ite_false] using native_branch_square 1 z
    · have hz : kernel z w=0 := by simp [kernel,delta,hc,hs]
      rw [hz] at hp
      exact False.elim ((lt_irrefl 0) hp)

def nativeKernel (p q : ContinuationDomains.TotalCarrier × Phase) : ℝ := by
  classical
  exact (if nativeBranch 0 p=q then 1/2 else 0) +
    (if nativeBranch 1 p=q then 1/2 else 0)

theorem delta_projection (f : Control → Control) (z : Control)
    (q : ContinuationDomains.TotalCarrier × Phase) :
    (∑ w : Control,if nativeProjection w=q then delta f z w else 0) =
      if nativeProjection (f z)=q then 1 else 0 := by
  classical
  rw [Finset.sum_eq_single (f z)]
  · simp [delta]
  · intro w _ hw
    simp [delta,hw]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- Exact fiber-summed kernel square, so presentation aliases cause no
hidden multiplicity or uniform-on-image assumption. -/
theorem native_kernel_projection (z : Control)
    (q : ContinuationDomains.TotalCarrier × Phase) :
    (∑ w : Control,if nativeProjection w=q then kernel z w else 0) =
      nativeKernel (nativeProjection z) q := by
  classical
  have hd (w : Control) :
      (if nativeProjection w=q then kernel z w else 0) =
        (1/2)*(if nativeProjection w=q then delta clockStep z w else 0) +
        (1/2)*(if nativeProjection w=q then delta stateStep z w else 0) := by
    by_cases h : nativeProjection w=q <;> simp [kernel,h]
  simp_rw [hd]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    delta_projection,delta_projection]
  have hc : nativeProjection (clockStep z)=nativeBranch 0 (nativeProjection z) := by
    simpa [branchAction] using native_branch_square 0 z
  have hs : nativeProjection (stateStep z)=nativeBranch 1 (nativeProjection z) := by
    simpa [branchAction] using native_branch_square 1 z
  rw [hc,hs]
  by_cases h0 : nativeBranch 0 (nativeProjection z)=q <;>
    by_cases h1 : nativeBranch 1 (nativeProjection z)=q <;> simp [nativeKernel,h0,h1]

theorem native_kernel_lumpability (z w : Control)
    (h : nativeProjection z=nativeProjection w)
    (q : ContinuationDomains.TotalCarrier × Phase) :
    (∑ v : Control,if nativeProjection v=q then kernel z v else 0) =
      ∑ v : Control,if nativeProjection v=q then kernel w v else 0 := by
  classical
  rw [native_kernel_projection,native_kernel_projection,h]

def stateLaw (_ : Presentation) : ℝ := (Fintype.card Presentation : ℝ)⁻¹
def phaseLaw (_ : Phase) : ℝ := 1/2
def productLaw (z : Control) : ℝ := stateLaw z.1 * phaseLaw z.2

theorem state_law_mass : ∑ g : Presentation, stateLaw g = 1 := by
  have hc : (Fintype.card Presentation : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simpa only [stateLaw,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using mul_inv_cancel₀ hc

theorem phase_law_mass : ∑ φ : Phase, phaseLaw φ = 1 := by norm_num [phaseLaw,Fin.sum_univ_two]

theorem clock_common_law (φ ψ : Phase) :
    phaseLaw φ*clockKernel φ ψ=phaseLaw ψ*clockKernel ψ φ := by
  rw [clock_kernel_symmetric φ ψ] <;> rfl

theorem phase_common_law (φ : Phase) (g h : Presentation) :
    stateLaw g*phaseKernel φ g h=stateLaw h*phaseKernel φ h g := by
  rw [phase_kernel_symmetric φ g h] <;> rfl

theorem product_law_nonnegative (z : Control) : 0 ≤ productLaw z := by
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (by norm_num [phaseLaw])

theorem product_law_mass : ∑ z : Control, productLaw z = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [productLaw,← Finset.mul_sum,phase_law_mass,mul_one,state_law_mass]

theorem detailed_balance (z w : Control) : productLaw z * kernel z w = productLaw w * kernel w z := by
  rw [kernel_symmetric z w] <;> rfl

theorem product_stationary (w : Control) : ∑ z, productLaw z * kernel z w = productLaw w := by
  calc
    _ = ∑ z, productLaw w * kernel w z := Finset.sum_congr rfl (fun z _ => detailed_balance z w)
    _ = _ := by rw [← Finset.mul_sum,kernel_row,mul_one]

/-! The finite path argument is specialized to this actual control. Its local
proofs port the inspected ProtocolTrap path proofs, not its 4.27 binaries. -/

def transitionWeight : Control → List Control → ℝ := fun z u =>
  List.rec (motive := fun _ => Control → ℝ)
    (fun _ => 1) (fun w _ tail z => kernel z w * tail w) u z

def forwardWeight (z : Control) (u : List Control) : ℝ := productLaw z * transitionWeight z u

def backwardWeight : Control → List Control → ℝ := fun z u =>
  List.rec (motive := fun _ => Control → ℝ)
    productLaw (fun w _ tail z => kernel w z * tail w) u z

theorem transition_nonnegative : ∀ u z, 0 ≤ transitionWeight z u := by
  intro u
  induction u with
  | nil => intro z; exact zero_le_one
  | cons w u ih => intro z; exact mul_nonneg (kernel_nonnegative z w) (ih w)

theorem forward_backward : ∀ u z, forwardWeight z u = backwardWeight z u := by
  intro u
  induction u with
  | nil => intro z; simp [forwardWeight,transitionWeight,backwardWeight]
  | cons w u ih =>
    intro z
    calc
      forwardWeight z (w::u) = (productLaw z * kernel z w) * transitionWeight w u := by
        simp only [forwardWeight,transitionWeight]; ring
      _ = (productLaw w * kernel w z) * transitionWeight w u := by rw [detailed_balance]
      _ = kernel w z * forwardWeight w u := by rw [forwardWeight]; ring
      _ = kernel w z * backwardWeight w u := congrArg (fun r => kernel w z*r) (ih w)
      _ = backwardWeight z (w::u) := rfl

theorem sum_paths_cons (T : ℕ) (f : (Fin (T+1) → Control) → ℝ) :
    (∑ p,f p) = ∑ z,∑ u : Fin T → Control,f (Fin.cons z u) := by
  rw [← (Fin.consEquiv (fun _ : Fin (T+1) => Control)).sum_comp f,Fintype.sum_prod_type]
  rfl

theorem transition_mass :
    ∀ T z, (∑ u : Fin T → Control,transitionWeight z (List.ofFn u)) = 1 := by
  intro T
  induction T with
  | zero => intro z; simp [transitionWeight]
  | succ T ih =>
    intro z
    rw [sum_paths_cons]
    simp only [List.ofFn_cons]
    change (∑ w : Control, ∑ u : Fin T → Control,
      kernel z w * transitionWeight w (List.ofFn u)) = 1
    simp only [← Finset.mul_sum,ih,mul_one]
    exact kernel_row z

def pathLaw (T : ℕ) (p : Fin (T+1) → Control) : ℝ :=
  forwardWeight (p 0) (List.ofFn (fun t : Fin T => p t.succ))

theorem path_zero (p : Fin 1 → Control) : pathLaw 0 p = productLaw (p 0) := by
  simp [pathLaw,forwardWeight,transitionWeight]

theorem path_nonnegative (T : ℕ) (p : Fin (T+1) → Control) : 0 ≤ pathLaw T p :=
  mul_nonneg (product_law_nonnegative _) (transition_nonnegative _ _)

theorem path_mass (T : ℕ) : (∑ p : Fin (T+1) → Control,pathLaw T p) = 1 := by
  rw [sum_paths_cons]
  simp only [pathLaw,Fin.cons_zero,Fin.cons_succ,forwardWeight]
  simp_rw [← Finset.mul_sum,transition_mass,mul_one]
  exact product_law_mass

def listLaw : List Control → ℝ
  | [] => 0
  | z::u => forwardWeight z u

theorem transition_append (u : List Control) (z w : Control) :
    transitionWeight z (u++[w]) = transitionWeight z u * kernel (u.getLastD z) w := by
  induction u generalizing z with
  | nil => simp [transitionWeight]
  | cons a u ih =>
    change kernel z a * transitionWeight a (u++[w]) =
      (kernel z a * transitionWeight a u) * kernel ((a::u).getLastD z) w
    simp only [List.getLastD_cons,ih,mul_assoc]

theorem forward_append (u : List Control) (z w : Control) :
    forwardWeight z (u++[w]) = forwardWeight z u * kernel (u.getLastD z) w := by
  simp only [forwardWeight,transition_append]
  ring

theorem list_append (u : List Control) (hu : u≠[]) (w : Control) :
    listLaw (u++[w]) = listLaw u * kernel (u.getLastD w) w := by
  cases u with
  | nil => contradiction
  | cons z u =>
    simp only [List.cons_append,listLaw,forward_append,List.getLastD_cons]

theorem backward_reversed_list : ∀ u z, backwardWeight z u = listLaw (u.reverse++[z]) := by
  intro u
  induction u with
  | nil => intro z; simp [backwardWeight,listLaw,forwardWeight,transitionWeight]
  | cons w u ih =>
    intro z
    change kernel w z * backwardWeight w u = listLaw ((w::u).reverse++[z])
    rw [ih w,List.reverse_cons,List.append_assoc]
    rw [← List.append_assoc,list_append (u.reverse++[w]) (by simp) z]
    simp [mul_comm]

def reversePath {Y : Type*} {T : ℕ} (p : Fin (T+1) → Y) : Fin (T+1) → Y := fun t => p t.rev

theorem reverse_involutive {Y : Type*} {T : ℕ} (p : Fin (T+1) → Y) :
    reversePath (reversePath p) = p := by
  ext t
  simp [reversePath]

theorem ofFn_reverse {T : ℕ} (p : Fin (T+1) → Control) :
    List.ofFn (reversePath p) = (List.ofFn p).reverse := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.length_ofFn,List.length_reverse] at hi hj
    simp only [List.getElem_ofFn,List.getElem_reverse,List.length_ofFn,reversePath]
    congr 1
    apply Fin.ext
    simp only [Fin.rev,Fin.val_mk]
    omega

theorem list_ofFn (T : ℕ) (p : Fin (T+1) → Control) : listLaw (List.ofFn p) = pathLaw T p := by
  rw [List.ofFn_succ]
  rfl

theorem backward_path_reverse (T : ℕ) (p : Fin (T+1) → Control) :
    backwardWeight (p 0) (List.ofFn (fun t : Fin T => p t.succ)) = pathLaw T (reversePath p) := by
  rw [backward_reversed_list,← list_ofFn,ofFn_reverse,List.ofFn_succ,List.reverse_cons]

theorem path_reversal (T : ℕ) (p : Fin (T+1) → Control) :
    pathLaw T (reversePath p) = pathLaw T p := by
  rw [← backward_path_reverse]
  exact (forward_backward _ _).symm

section Observations
variable {Y : Type*} [DecidableEq Y]

def pathMap (f : Control → Y) {T : ℕ} (p : Fin (T+1) → Control) : Fin (T+1) → Y := fun t => f (p t)

def observedLaw (f : Control → Y) (T : ℕ) (y : Fin (T+1) → Y) : ℝ :=
  ∑ p : Fin (T+1) → Control,if pathMap f p=y then pathLaw T p else 0

theorem observed_nonnegative (f : Control → Y) (T : ℕ) (y : Fin (T+1) → Y) :
    0 ≤ observedLaw f T y := by
  apply Finset.sum_nonneg
  intro p _
  split_ifs
  · exact path_nonnegative T p
  · exact le_rfl

def observedSupport (f : Control → Y) (T : ℕ) : Finset (Fin (T+1) → Y) :=
  Finset.univ.image (pathMap f)

theorem observed_mass (f : Control → Y) (T : ℕ) :
    (∑ y ∈ observedSupport f T,observedLaw f T y) = 1 := by
  unfold observedLaw
  rw [Finset.sum_comm]
  have hinner (p : Fin (T+1) → Control) :
      (∑ y ∈ observedSupport f T,if pathMap f p=y then pathLaw T p else 0) = pathLaw T p := by
    have hm : pathMap f p ∈ observedSupport f T := Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩
    rw [Finset.sum_ite_eq,if_pos hm]
  simp_rw [hinner]
  exact path_mass T

theorem observed_reversal (f : Control → Y) (T : ℕ) (y : Fin (T+1) → Y) :
    observedLaw f T (reversePath y) = observedLaw f T y := by
  have heq {p q : Fin (T+1) → Y} : reversePath p=reversePath q ↔ p=q := by
    constructor
    · intro h; simpa only [reverse_involutive] using congrArg reversePath h
    · exact congrArg reversePath
  let e : Equiv.Perm (Fin (T+1) → Control) :=
    ⟨reversePath,reversePath,reverse_involutive,reverse_involutive⟩
  unfold observedLaw
  calc
    (∑ p,if pathMap f p=reversePath y then pathLaw T p else 0) =
        ∑ p,if pathMap f (reversePath p)=reversePath y then pathLaw T (reversePath p) else 0 := by
      exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
    _ = ∑ p,if pathMap f p=y then pathLaw T p else 0 := by
      change (∑ p,if reversePath (pathMap f p)=reversePath y then pathLaw T (reversePath p) else 0) = _
      simp only [heq,path_reversal]

end Observations

abbrev PhysicalReadout := Phase × (ContinuationReadouts.QueryTable ×
  ((Qubit → ℝ) × CMatrix Wire Wire))

/-- The phase and full actual physical query parents/refinement, not a log. -/
def nativeReadout (p : ContinuationDomains.TotalCarrier × Phase) : PhysicalReadout :=
  (p.2,(ContinuationReadouts.quantum p.1.val,
    (ContinuationReadouts.geometry p.1.val,dephase (Physical.matrix p.1.val))))

def physicalReadout (z : Control) : PhysicalReadout := nativeReadout (nativeProjection z)

theorem readout_factorization (z : Control) : physicalReadout z = nativeReadout (nativeProjection z) := rfl

theorem physical_branch_return (b : Qubit) (z : Control) :
    physicalReadout (branchAction b z) = nativeReadout (nativeBranch b (nativeProjection z)) := by
  rw [physicalReadout,native_branch_square]

/-- All finite horizons, actual entire native quantum/geometry/refinement
recordings. Decidable equality is classical on this finite-support observation. -/
theorem actual_observed_reversal (T : ℕ) (y : Fin (T+1) → PhysicalReadout) :
    @observedLaw PhysicalReadout (Classical.decEq _) physicalReadout T (reversePath y) =
      @observedLaw PhysicalReadout (Classical.decEq _) physicalReadout T y :=
  @observed_reversal PhysicalReadout (Classical.decEq _) physicalReadout T y

/-- Even the full actual native point and internal phase have reversible
recordings. This does not include an append-only history/log observation. -/
theorem actual_native_reversal (T : ℕ)
    (y : Fin (T+1) → ContinuationDomains.TotalCarrier × Phase) :
    @observedLaw (ContinuationDomains.TotalCarrier × Phase) (Classical.decEq _)
      nativeProjection T (reversePath y) =
    @observedLaw (ContinuationDomains.TotalCarrier × Phase) (Classical.decEq _)
      nativeProjection T y :=
  @observed_reversal (ContinuationDomains.TotalCarrier × Phase) (Classical.decEq _)
    nativeProjection T y

theorem actual_observed_probability (T : ℕ) :
    (∀ y,0 ≤ @observedLaw PhysicalReadout (Classical.decEq _) physicalReadout T y) ∧
      (∑ y ∈ @observedSupport PhysicalReadout (Classical.decEq _) physicalReadout T,
        @observedLaw PhysicalReadout (Classical.decEq _) physicalReadout T y) = 1 :=
  ⟨@observed_nonnegative PhysicalReadout (Classical.decEq _) physicalReadout T,
    @observed_mass PhysicalReadout (Classical.decEq _) physicalReadout T⟩

end SixBirdsQGGR.Dynamics.NativeProtocolTrapControl

#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.permute_entry
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.permute_trans
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.permute_refl
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.seed_matrix
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.presentation_card
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.native_orbit_finite
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.native_update_matrix
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.native_point_matrix
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.native_point_action
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.native_orbit_closed
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.native_point_refl
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.left_then_right_entry
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.right_then_left_entry
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.actual_native_noncommutation
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.phase_permutation_involutive
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.clock_involutive
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.state_involutive
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.clock_kernel_row
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.clock_kernel_nonnegative
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.phase_kernel_row
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.phase_kernel_nonnegative
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.clock_kernel_symmetric
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.phase_kernel_symmetric
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.native_branch_square
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.native_branch_fiber
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.native_valid
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.choice_complete
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.two_half_kraus
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.choice_branch_matrix
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.choice_report_probability
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.choice_native_branch_return
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.delta_symmetric
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.delta_row
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.kernel_nonnegative
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.kernel_row
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.kernel_symmetric
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.lifted_formula
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.random_scan_choice
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.positive_transition_native
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.delta_projection
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.native_kernel_projection
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.native_kernel_lumpability
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.state_law_mass
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.phase_law_mass
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.clock_common_law
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.phase_common_law
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.product_law_nonnegative
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.product_law_mass
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.detailed_balance
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.product_stationary
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.transition_nonnegative
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.forward_backward
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.sum_paths_cons
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.transition_mass
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.path_zero
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.path_nonnegative
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.path_mass
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.transition_append
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.forward_append
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.list_append
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.backward_reversed_list
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.reverse_involutive
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.ofFn_reverse
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.list_ofFn
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.backward_path_reverse
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.path_reversal
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.observed_nonnegative
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.observed_mass
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.observed_reversal
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.readout_factorization
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.physical_branch_return
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.actual_observed_reversal
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.actual_native_reversal
#print axioms SixBirdsQGGR.Dynamics.NativeProtocolTrapControl.actual_observed_probability
