import SixBirdsQGGR.Dynamics.NativeDynamicsApplication
import SixBirdsQGGR.Operational.HistoryIdentityOutput
import SixBirdsQGGR.Stage2.NativeD3Bridge

/-!
SOURCE ONLY. One actual complete final channel and one original continuation
query on the fixed interior NativeD3 family. Laboratory words are empty, with
their actual identity-channel Choi matrices. The queried normalizer is never
identified with the raw process-sector trace. No all-embedding C1 claim.
-/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker
namespace SixBirdsQGGR.Continuum.InteriorContinuationContext
open Process

def halfAmplitude : ℂ := (Real.sqrt (1 / 2 : ℝ) : ℂ)

theorem star_halfAmplitude : star halfAmplitude = halfAmplitude := by
  simp only [halfAmplitude, Complex.star_def, Complex.conj_ofReal]

theorem halfAmplitude_sq : halfAmplitude ^ 2 = (1 / 2 : ℂ) := by
  have h : (Real.sqrt (1 / 2 : ℝ)) ^ 2 = 1 / 2 :=
    Real.sq_sqrt (by norm_num)
  dsimp only [halfAmplitude]
  calc
    (Real.sqrt (1 / 2 : ℝ) : ℂ) ^ 2 =
        (((Real.sqrt (1 / 2 : ℝ)) ^ 2 : ℝ) : ℂ) := (Complex.ofReal_pow _ _).symm
    _ = ((1 / 2 : ℝ) : ℂ) := congrArg Complex.ofReal h
    _ = (1 / 2 : ℂ) := by
      norm_num only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]

/-- Real coefficients of the two orthonormal target measurement vectors. -/
def sign (o t : Qubit) : ℂ := if o = 0 then 1 else if t = 0 then 1 else -1

/-- K(o,c)=|0,o><chi_o,c|, with the old flag c erased. -/
def operator (r : Qubit × Qubit) : CMatrix Final Final := fun f g =>
  if f.1 = 0 ∧ f.2 = r.1 ∧ g.2 = r.2 then halfAmplitude * sign r.1 g.1 else 0

theorem operator_complete : ∑ r : Qubit × Qubit, (operator r)ᴴ * operator r = 1 := by
  ext ⟨t,c⟩ ⟨u,d⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases t <;> fin_cases c <;> fin_cases u <;> fin_cases d <;>
    norm_num [operator, sign, star_mul, star_halfAmplitude, Matrix.one_apply] <;>
    ring_nf <;> norm_num [halfAmplitude_sq]

def channel : KrausChannel Final := KrausChannel.ofFamily operator operator_complete

theorem channel_is_complete : ∑ r, (channel.operator r)ᴴ * channel.operator r = 1 :=
  channel.complete

def update (W : CMatrix Wire Wire) : CMatrix Wire Wire :=
  FinalOperations.apply channel.operator W

theorem update_positive (W : CMatrix Wire Wire) (hW : W.PosSemidef) :
    (update W).PosSemidef := FinalOperations.apply_positive _ _ hW

theorem update_trace (W : CMatrix Wire Wire) : Matrix.trace (update W) = Matrix.trace W :=
  FinalOperations.apply_trace _ channel.complete W

def amplitude (ψ : Qubit → ℂ) (o : Qubit) : ℂ :=
  if o = 0 then ψ 0 + ψ 1 else ψ 0 - ψ 1

def mass (ψ : Qubit → ℂ) (o : Qubit) : ℂ :=
  (1 / 2 : ℂ) * amplitude ψ o * star (amplitude ψ o)

def outputModel (ψ : Qubit → ℂ) : CMatrix Final Final :=
  Matrix.diagonal (fun f => if f.1 = 0 then mass ψ f.2 else 0)

/-- Full output equality, with an arbitrary complex target and arbitrary
control matrix of trace one. Off-diagonal control entries are erased by the
actual Kraus sum; no target probability is an input field. -/
theorem operator_product_output (ψ : Qubit → ℂ) (R : CMatrix Qubit Qubit)
    (hR : R 0 0 + R 1 1 = 1) :
    krausMap operator (Operational.History.Output.targetOuter ψ ⊗ₖ R) = outputModel ψ := by
  have h0 : (R 0 0 + R 1 1) * mass ψ 0 = mass ψ 0 := by rw [hR, one_mul]
  have h1 : (R 0 0 + R 1 1) * mass ψ 1 = mass ψ 1 := by rw [hR, one_mul]
  norm_num [mass, amplitude, Fin.mk_eq_zero, star_add, star_sub] at h0 h1
  ext ⟨t,c⟩ ⟨u,d⟩
  dsimp only [krausMap]
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply]
  dsimp only [Operational.History.Output.targetOuter]
  fin_cases t <;> fin_cases c <;> fin_cases u <;> fin_cases d <;>
    norm_num [operator, sign, outputModel, mass, amplitude,
      Matrix.diagonal_apply, star_mul, star_halfAmplitude, star_add, star_sub] <;>
    try ring
  all_goals
    ring_nf at h0 h1 ⊢
    norm_num only [halfAmplitude_sq]
    first | linear_combination h0 | linear_combination h1

theorem density_identity_output (ψ : Qubit → ℂ) (ρ : Density Qubit) :
    Operational.History.Output.processOutput identityChoi identityChoi (switch ψ ρ.matrix) =
      Operational.History.Output.targetOuter ψ ⊗ₖ ρ.matrix := by
  have hm := Operational.History.matrix_from_hermitian ρ.matrix ρ.positive.isHermitian
  simpa only [hm] using Operational.History.Output.identity_output (Operational.History.fromMatrix ρ.matrix) ψ

theorem updated_identity_output (ψ : Qubit → ℂ) (ρ : Density Qubit) :
    Operational.History.Output.processOutput identityChoi identityChoi (update (switch ψ ρ.matrix)) = outputModel ψ := by
  have hR : ρ.matrix 0 0 + ρ.matrix 1 1 = 1 := by
    have ht := ρ.trace_one
    change (∑ i : Qubit, ρ.matrix i i) = 1 at ht
    simpa only [Fin.sum_univ_two] using ht
  rw [update, Operational.History.Output.process_output_update, density_identity_output, Operational.History.Output.evolve_return]
  change krausMap (KrausChannel.ofFamily operator operator_complete).operator
    (Operational.History.Output.targetOuter ψ ⊗ₖ ρ.matrix) = _
  rw [KrausChannel.ofFamily_krausMap, operator_product_output ψ ρ.matrix hR]

def outputBlock (X : CMatrix Final Final) (c : Qubit) : CMatrix Final Final :=
  fun f g => if f.2 = c ∧ g.2 = c then X f g else 0

/-- Sector restriction commutes with the actual lab contraction, for every
process, every pair of lab Choi matrices, and every flag. -/
theorem output_sectorBlock (M N' : Choi) (W : CMatrix Wire Wire) (c : Qubit) :
    Operational.History.Output.processOutput M N' (sectorBlock W c) = outputBlock (Operational.History.Output.processOutput M N' W) c := by
  ext f g
  change (∑ i : Lab, ∑ j : Lab, labTest M N' i j *
    (if f.2 = c ∧ g.2 = c then W (attach j f) (attach i g) else 0)) =
      if f.2 = c ∧ g.2 = c then
        (∑ i : Lab, ∑ j : Lab, labTest M N' i j * W (attach j f) (attach i g))
      else 0
  by_cases h : f.2 = c ∧ g.2 = c
  · simp only [if_pos h]
  · simp only [if_neg h, mul_zero, Finset.sum_const_zero]

theorem model_flag_one (ψ : Qubit → ℂ) :
    outputBlock (outputModel ψ) 1 = Matrix.single (0,1) (0,1) (mass ψ 1) := by
  ext ⟨t,c⟩ ⟨u,d⟩
  fin_cases t <;> fin_cases c <;> fin_cases u <;> fin_cases d <;>
    norm_num [outputBlock, outputModel, Matrix.diagonal_apply, Matrix.single_apply]

theorem model_sector_pairing (ψ : Qubit → ℂ) :
    Matrix.trace (sectorEffect 1 * outputModel ψ) = mass ψ 1 := by
  change Matrix.trace (Matrix.diagonal (fun f : Final => if f.2 = 1 then (1 : ℂ) else 0) *
    Matrix.diagonal (fun f : Final => if f.1 = 0 then mass ψ f.2 else 0)) = _
  rw [Matrix.diagonal_mul_diagonal]
  simp only [Matrix.trace_diagonal, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

theorem selected_effect_entry : LocalFrame.finalEffect 3 1 (0,1) (0,1) = 1 := by
  change (1 - (1 / 2 : ℂ) • LocalFrame.projector 3) (0,1) (0,1) = 1
  have hv : LocalFrame.vector 3 (0,1) = 0 := by rfl
  have hp : LocalFrame.projector 3 (0,1) (0,1) = 0 := by
    change LocalFrame.weight 3 * (LocalFrame.vector 3 (0,1) *
      star (LocalFrame.vector 3 (0,1))) = 0
    rw [hv, zero_mul, mul_zero]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, hp,
    mul_zero, sub_zero]

theorem model_selected_pairing (ψ : Qubit → ℂ) :
    Matrix.trace (LocalFrame.finalEffect 3 1 * outputBlock (outputModel ψ) 1) = mass ψ 1 := by
  rw [model_flag_one, Matrix.trace_mul_single, selected_effect_entry]
  change (1 : ℂ) * mass ψ 1 = mass ψ 1
  exact one_mul _

theorem empty_lab_total :
    (∑ w : Operational.TrustedLab.Outcomes [], Operational.TrustedLab.wordChoi [] w) = identityChoi := by
  have hs : (∑ w : Operational.TrustedLab.Outcomes [], Operational.TrustedLab.wordChoi [] w) =
      Operational.TrustedLab.wordChoi [] () := by
    change (∑ w : Unit, Operational.TrustedLab.wordChoi [] w) = _
    exact Fintype.sum_unique _
  rw [hs]
  exact (Operational.History.Output.identity_choi).symm

theorem identity_context_normalizer (ψ : Qubit → ℂ) (ρ : Density Qubit)
    (r : LocalFrame.Setting) :
    Operational.History.ContinuationReadouts.processNormalizer (update (switch ψ ρ.matrix)) 1 [] [] r = (mass ψ 1).re := by
  rw [Operational.History.ContinuationReadouts.process_normalizer_formula, empty_lab_total, Operational.History.Output.process_output_pairing,
    updated_identity_output, model_sector_pairing]

theorem identity_context_numerator (ψ : Qubit → ℂ) (ρ : Density Qubit) :
    Operational.History.ContinuationReadouts.processWeighted (update (switch ψ ρ.matrix)) 1 [] [] () () 3 1 = (mass ψ 1).re := by
  change (bornFinal (Operational.TrustedLab.wordChoi [] ()) (Operational.TrustedLab.wordChoi [] ())
    (LocalFrame.finalEffect 3 1) (sectorBlock (update (switch ψ ρ.matrix)) 1)).re = _
  rw [show Operational.TrustedLab.wordChoi [] () = identityChoi from Operational.History.Output.identity_choi.symm,
    Operational.History.Output.process_output_pairing, output_sectorBlock, updated_identity_output, model_selected_pairing]

theorem identity_context_query (ψ : Qubit → ℂ) (ρ : Density Qubit) :
    Operational.History.ContinuationReadouts.processQuantum (update (switch ψ ρ.matrix)) 1 [] [] () () 3 1 =
      if (mass ψ 1).re = 0 then 0 else 1 := by
  change Operational.History.ContinuationReadouts.processWeighted _ 1 [] [] () () 3 1 / Operational.History.ContinuationReadouts.processNormalizer _ 1 [] [] 3 = _
  rw [identity_context_numerator, identity_context_normalizer]
  split_ifs with h
  · rw [h, div_zero]
  · exact div_self h

def minusMass (p : ℝ) : ℝ := (Real.sqrt p - Real.sqrt (1-p)) ^ 2 / 2

def rawTarget (p : ℝ) : Qubit → ℂ := fun i =>
  if i = 0 then (Real.sqrt p : ℂ) else (Real.sqrt (1-p) : ℂ)

theorem rawTarget_continuous : Continuous rawTarget := by
  apply continuous_pi
  intro i
  by_cases h : i = 0
  · simp only [rawTarget, if_pos h]
    fun_prop
  · simp only [rawTarget, if_neg h]
    fun_prop

theorem target_eq_rawTarget (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) :
    Stage2.NativeD3Bridge.target p = rawTarget p := by
  funext i
  change (Real.sqrt (D3CountingMatter.weight p i) : ℂ) = _
  dsimp only [D3CountingMatter.weight]
  rw [D3CountingMatter.safe_eq hp]
  fin_cases i <;> rfl

theorem target_minus_mass (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) :
    (mass (Stage2.NativeD3Bridge.target p) 1).re = minusMass p := by
  have h0 : Stage2.NativeD3Bridge.target p 0 = (Real.sqrt p : ℂ) := by
    change (Real.sqrt (D3CountingMatter.weight p 0) : ℂ) = _
    dsimp only [D3CountingMatter.weight]
    rw [D3CountingMatter.safe_eq hp, Matrix.cons_val_zero]
  have h1 : Stage2.NativeD3Bridge.target p 1 = (Real.sqrt (1-p) : ℂ) := by
    change (Real.sqrt (D3CountingMatter.weight p 1) : ℂ) = _
    dsimp only [D3CountingMatter.weight]
    rw [D3CountingMatter.safe_eq hp, Matrix.cons_val_one, Matrix.cons_val_zero]
  dsimp only [mass, amplitude]
  norm_num only [Fin.isValue, show (1 : Qubit) ≠ 0 by decide, ite_false]
  rw [h0, h1]
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
  simp only [← Complex.ofReal_sub, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  dsimp only [minusMass]
  ring

theorem minusMass_half : minusMass (1/2) = 0 := by
  norm_num [minusMass]

theorem minusMass_positive (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (hne : p ≠ 1/2) :
    0 < minusMass p := by
  have hs : Real.sqrt p - Real.sqrt (1-p) ≠ 0 := by
    intro h
    have he : Real.sqrt p = Real.sqrt (1-p) := sub_eq_zero.mp h
    have he2 := congrArg (fun x : ℝ => x ^ 2) he
    change (Real.sqrt p) ^ 2 = (Real.sqrt (1-p)) ^ 2 at he2
    rw [Real.sq_sqrt hp.1, Real.sq_sqrt (sub_nonneg.mpr hp.2)] at he2
    apply hne
    linarith
  exact div_pos (sq_pos_of_ne_zero hs) (by norm_num)

def fixedControl : Density Qubit := Parents.diagonalMix (1/4) (by norm_num) (by norm_num)

def input (p : ℝ) : CMatrix Wire Wire := switch (Stage2.NativeD3Bridge.target p) fixedControl.matrix
def query (p : ℝ) : ℝ := Operational.History.ContinuationReadouts.processQuantum (update (input p)) 1 [] [] () () 3 1

theorem raw_input_continuous :
    Continuous (fun p : ℝ => switch (rawTarget p) fixedControl.matrix) := by
  have hg : Continuous (fun p : ℝ => gamma (rawTarget p)) := by
    apply continuous_matrix
    intro i c
    dsimp only [gamma]
    split_ifs
    · exact (continuous_apply i.1).comp rawTarget_continuous
    · exact continuous_const
    · exact (continuous_apply i.2.2.1).comp rawTarget_continuous
    · exact continuous_const
  exact (hg.matrix_mul continuous_const).matrix_mul hg.matrix_conjTranspose

/-- Continuity here is in the actual finite complex matrix carrier, with its
canonical product topology. It is not a physical-norm equivalence claim. -/
theorem input_continuousOn : ContinuousOn input (Set.Icc (1/8 : ℝ) (7/8)) := by
  apply raw_input_continuous.continuousOn.congr
  intro p hp
  change switch (Stage2.NativeD3Bridge.target p) fixedControl.matrix = _
  rw [target_eq_rawTarget p ⟨by linarith [hp.1],by linarith [hp.2]⟩]

theorem query_formula (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) :
    query p = if minusMass p = 0 then 0 else 1 := by
  change Operational.History.ContinuationReadouts.processQuantum (update (switch (Stage2.NativeD3Bridge.target p) fixedControl.matrix))
    1 [] [] () () 3 1 = _
  rw [identity_context_query, target_minus_mass p hp]

theorem query_at_half : query (1/2) = 0 := by
  rw [query_formula _ (by norm_num), minusMass_half, if_pos rfl]

theorem query_off_half (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (hne : p ≠ 1/2) : query p = 1 := by
  rw [query_formula p hp, if_neg (minusMass_positive p hp hne).ne']

/-- The actual fixed delta=1/8 chart, in NativeD3's original (control,target)
orientation. The control coordinate 1/4 also avoids the original min-cut tie. -/
def chart (p : ℝ) (hp : 1/8 ≤ p ∧ p ≤ 7/8) : Stage2.NativeD3Bridge.Chart :=
  ⟨(1/4,p), by change 0 < (1/4 : ℝ) ∧ (1/4 : ℝ) < 1 ∧ 0 < p ∧ p < 1
               refine ⟨by norm_num, by norm_num, ?_, ?_⟩ <;> linarith [hp.1,hp.2]⟩

theorem chart_native_matrix (p : ℝ) (hp : 1/8 ≤ p ∧ p ≤ 7/8) :
    Stage2.NativeD3Bridge.nativeMatrix (chart p hp) = input p := rfl

theorem chart_full_d3_return (p : ℝ) (hp : 1/8 ≤ p ∧ p ≤ 7/8) :
    Stage2.NativeD3Bridge.fullAdapter (input p) = (D3CountingMatter.fullState (1/4) p).matrix := by
  exact Stage2.NativeD3Bridge.fullAdapter_native (chart p hp)

theorem input_flag_weights (p : ℝ) (c : Qubit) :
    sectorWeight (input p) c = if c = 0 then (1/4 : ℂ) else 3/4 := by
  rw [show input p = switch (Stage2.NativeD3Bridge.target p) fixedControl.matrix from rfl,
    sectorWeight_switch _ (Stage2.NativeD3Bridge.target_normalized _)]
  change fixedControl.matrix c c = _
  have h : fixedControl.matrix c c =
      if c = 0 then ((1/4 : ℝ) : ℂ) else 1 - ((1/4 : ℝ) : ℂ) :=
    Parents.diagonalMix_diag (1/4 : ℝ) (by norm_num) (by norm_num) c
  rw [h]
  split_ifs <;> norm_num

def continued (p : ℝ) (hp : 1/8 ≤ p ∧ p ≤ 7/8) : Operational.History.ContinuationDomains.TotalCarrier :=
  Operational.History.ContinuationDomains.completeUpdate (Dynamics.NativeDynamicsApplication.nominalPoint
    (Stage2.NativeD3Bridge.nativeSource (chart p hp)).val) channel

theorem continued_matrix (p : ℝ) (hp : 1/8 ≤ p ∧ p ≤ 7/8) :
    Operational.Experiments.Physical.matrix (continued p hp).val = update (input p) := by
  have h := Operational.History.ContinuationDomains.complete_update_square (Dynamics.NativeDynamicsApplication.nominalPoint
    (Stage2.NativeD3Bridge.nativeSource (chart p hp)).val) channel
  change Operational.Experiments.Physical.matrix (continued p hp).val =
    FinalOperations.apply channel.operator (Operational.Experiments.Physical.matrix (Stage2.NativeD3Bridge.nativeSource (chart p hp)).val.val) at h
  rw [h, Stage2.NativeD3Bridge.native_source_matrix, chart_native_matrix]
  rfl

theorem continued_normalizer (p : ℝ) (hp : 1/8 ≤ p ∧ p ≤ 7/8)
    (r : LocalFrame.Setting) : Operational.History.ContinuationReadouts.normalizer (continued p hp).val 1 [] [] r = minusMass p := by
  rw [Operational.History.ContinuationReadouts.normalizer_return, continued_matrix]
  exact (identity_context_normalizer (Stage2.NativeD3Bridge.target p) fixedControl r).trans
    (target_minus_mass p ⟨by linarith [hp.1],by linarith [hp.2]⟩)

theorem continued_selected_query (p : ℝ) (hp : 1/8 ≤ p ∧ p ≤ 7/8) :
    Operational.History.ContinuationReadouts.quantum (continued p hp).val 1 [] [] () () 3 1 = query p := by
  rw [Operational.History.ContinuationReadouts.quantum_return, continued_matrix]
  rfl

theorem continued_half_zero :
    Operational.History.ContinuationReadouts.normalizer (continued (1/2) (by norm_num)).val 1 [] [] 3 = 0 ∧
    Operational.History.ContinuationReadouts.quantum (continued (1/2) (by norm_num)).val 1 [] [] () () 3 1 = 0 := by
  constructor
  · rw [continued_normalizer, minusMass_half]
  · rw [continued_selected_query, query_at_half]

theorem continued_half_zero_context :
    ∀ (w : Operational.TrustedLab.Outcomes []) (v : Operational.TrustedLab.Outcomes [])
      (o : Qubit),
      Operational.History.ContinuationReadouts.weighted
        (continued (1/2) (by norm_num)).val 1 [] [] w v 3 o = 0 ∧
      Operational.History.ContinuationReadouts.quantum
        (continued (1/2) (by norm_num)).val 1 [] [] w v 3 o = 0 :=
  Operational.History.ContinuationReadouts.zero_context_kept
    (continued (1/2) (by norm_num)).val 1 [] [] 3 continued_half_zero.1

theorem continued_is_one_letter (p : ℝ) (hp : 1/8 ≤ p ∧ p ≤ 7/8) :
    Operational.History.ContinuationDomains.wordUpdate
      (Dynamics.NativeDynamicsApplication.nominalPoint
        (Stage2.NativeD3Bridge.nativeSource (chart p hp)).val) [channel] = continued p hp := rfl

/-- Arbitrarily close actual inputs inside the same declared delta box have
positive context mass and conditional value 1, while the half-point returns 0.
This is a scoped query jump, without an all-admissible-embedding conclusion. -/
theorem arbitrarily_close_positive_context (ε : ℝ) (hε : 0 < ε) :
    ∃ p : ℝ, ∃ hp : 1/8 ≤ p ∧ p ≤ 7/8,
      0 < p - 1/2 ∧ p - 1/2 < ε ∧
      0 < Operational.History.ContinuationReadouts.normalizer (continued p hp).val 1 [] [] 3 ∧
      Operational.History.ContinuationReadouts.quantum (continued p hp).val 1 [] [] () () 3 1 = 1 := by
  let t : ℝ := min (ε/2) (1/8)
  have ht : 0 < t := lt_min (by linarith) (by norm_num)
  have htε : t < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have htmax : t ≤ 1/8 := min_le_right _ _
  have hp : 1/8 ≤ (1/2 : ℝ) + t ∧ (1/2 : ℝ) + t ≤ 7/8 := by constructor <;> linarith
  refine ⟨1/2+t,hp,by linarith,by linarith,?_,?_⟩
  · rw [continued_normalizer]
    exact minusMass_positive _ ⟨by linarith,by linarith⟩ (by linarith)
  · rw [continued_selected_query]
    exact query_off_half _ ⟨by linarith,by linarith⟩ (by linarith)

/-- A parameterized operational query is discontinuous on this declared
interior source family, despite the preceding matrix-continuity theorem. -/
theorem query_not_continuousWithinAt :
    ¬ ContinuousWithinAt query (Set.Icc (1/8 : ℝ) (7/8)) (1/2) := by
  intro hc
  obtain ⟨d,hd,h⟩ := Metric.continuousWithinAt_iff.mp hc (1/2) (by norm_num)
  obtain ⟨p,hp,hpos,hclose,_,hq⟩ := arbitrarily_close_positive_context d hd
  have hdist : dist p (1/2 : ℝ) < d := by
    rw [Real.dist_eq, abs_of_pos hpos]
    exact hclose
  have hbad := h hp hdist
  rw [continued_selected_query] at hq
  rw [hq, query_at_half] at hbad
  norm_num [Real.dist_eq] at hbad

end SixBirdsQGGR.Continuum.InteriorContinuationContext
