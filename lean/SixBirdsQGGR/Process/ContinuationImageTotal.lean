import SixBirdsQGGR.Process.ContinuationImage

/-! Complete-channel recognition uses equality of Lab marginals. Strict
domination recognizes selected events only. Ordinary process trace stays four
on the complete-channel carrier, independently of operational event mass. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.ContinuationImage
open FinalOperations

theorem instrument_residual_positive (I : Instrument) (o : Fin I.reports)
    (W : CMatrix Wire Wire) (hW : W.PosSemidef) : (I.total W-I.branch o W).PosSemidef := by
  have he : (∑ k ∈ Finset.univ.erase o, I.branch k W)=I.total W-I.branch o W := by
    apply eq_sub_iff_add_eq.mpr
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ o),I.forget]
  rw [← he]
  exact Matrix.posSemidef_sum _ (fun k _ => I.branch_positive k W hW)

theorem equal_marginal_reachable (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit)
    (W : CMatrix Wire Wire) (hW : W.PosSemidef)
    (hm : discardFinal (switch ψ ρ.matrix)=discardFinal W) : Continuation.Reachable W := by
  have hd : (discardFinal (switch ψ ρ.matrix)-discardFinal W).PosSemidef := by
    rw [hm,sub_self]
    exact Matrix.PosSemidef.zero
  obtain ⟨I,o,he⟩ := exists_instrument ψ ρ W hW hd
  let S := switch ψ (pureControl ρ).matrix
  have hp : (I.total S-W).PosSemidef := by
    rw [← he]
    exact instrument_residual_positive I o S (switch_positive ψ (pureControl ρ))
  have ht : Matrix.trace (I.total S-W)=0 := by
    rw [← discardFinal_trace,discard_sub]
    have hh : discardFinal (I.total S)=discardFinal W :=
      (discard_apply I.totalFamily I.total_complete S).trans ((pureControl_marginal ψ ρ).trans hm)
    rw [hh,sub_self,Matrix.trace_zero]
  have hz : I.total S-W=0 :=
    (psd_real_trace_zero_iff _ hp).mp (by rw [ht]; rfl)
  have heq : I.total S=W := sub_eq_zero.mp hz
  refine ⟨ψ,hψ,pureControl ρ,[I.channel],?_⟩
  change W=apply I.channel.operator S
  rw [← heq]
  ext i j
  exact (congrArg (fun M : CMatrix Final Final => M (finalIndex i) (finalIndex j))
    (KrausChannel.ofFamily_krausMap I.totalFamily I.total_complete
      (block S (labIndex i) (labIndex j)))).symm

theorem reachable_iff_equal_marginal (W : CMatrix Wire Wire) : Continuation.Reachable W ↔
    W.PosSemidef ∧ ∃ (ψ : Qubit → ℂ) (_ : Normalized ψ) (ρ : Density Qubit),
      discardFinal W=discardFinal (switch ψ ρ.matrix) := by
  constructor
  · rintro ⟨ψ,hψ,ρ,w,rfl⟩
    exact ⟨Continuation.run_positive _ (switch_positive ψ ρ) w,ψ,hψ,ρ,
      Continuation.run_discard _ w⟩
  · rintro ⟨hp,ψ,hψ,ρ,hm⟩
    exact equal_marginal_reachable ψ hψ ρ W hp hm.symm

theorem recognized_trace_bound (W : CMatrix Wire Wire) (hW : Recognized W) :
    0 ≤ (Matrix.trace W).re ∧ (Matrix.trace W).re ≤ 4 := by
  obtain ⟨hp,ψ,hψ,ρ,hd⟩ := hW
  refine ⟨psd_real_trace_nonneg W hp,?_⟩
  have hn := psd_real_trace_nonneg _ hd
  rw [Matrix.trace_sub,discardFinal_trace,discardFinal_trace,switch_trace ψ hψ ρ,
    Complex.sub_re] at hn
  norm_num at hn
  linarith

theorem recognized_trace_four_iff (W : CMatrix Wire Wire) (hW : Recognized W) :
    Continuation.Reachable W ↔ Matrix.trace W=4 := by
  constructor
  · intro h
    exact (Continuation.reachable_projector_valid W h).2.1
  · intro ht
    obtain ⟨hp,ψ,hψ,ρ,hd⟩ := hW
    have hz : discardFinal (switch ψ ρ.matrix)-discardFinal W=0 := by
      apply (psd_real_trace_zero_iff _ hd).mp
      rw [Matrix.trace_sub,discardFinal_trace,discardFinal_trace,switch_trace ψ hψ ρ,ht,sub_self]
      rfl
    exact equal_marginal_reachable ψ hψ ρ W hp (sub_eq_zero.mp hz)

end SixBirdsQGGR.Process.ContinuationImage
