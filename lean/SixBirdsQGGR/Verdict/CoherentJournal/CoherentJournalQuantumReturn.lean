import SixBirdsQGGR.Verdict.CoherentJournal.CoherentJournalNativeWord

/-! Recovery of the original represented state from the actual native matter
marginal of the coherent journal. The same reached cut is used for both parents. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open scoped BigOperators ComplexOrder Matrix MatrixOrder Kronecker

namespace SixBirdsQGGR.Verdict.CoherentJournal
open Matrix Process Mediation ConcreteSemantics

def matterChannel (X : CMatrix Matter Matter) : CMatrix Matter Matter :=
  ∑ j : Label, branch j * X * (branch j)ᴴ

private theorem branch_posDef (j : Label) : (branch j).PosDef :=
  ((effect_posDef j.1).isStrictlyPositive.sqrt.posDef).kronecker
    ((effect_posDef j.2).isStrictlyPositive.sqrt.posDef)

private theorem congruence_trace (K X : CMatrix Matter Matter) (hK : K.PosDef) :
    (Xᴴ * (K * X * Kᴴ)).trace =
      let L := CFC.sqrt K
      ((L * X * L)ᴴ * (L * X * L)).trace := by
  let L := CFC.sqrt K
  change _ = ((L * X * L)ᴴ * (L * X * L)).trace
  have hL : L.IsHermitian := (CFC.sqrt_nonneg K).posSemidef.isHermitian
  have hsq : L * L = K := CFC.sqrt_mul_sqrt_self K hK.posSemidef.nonneg
  calc
    (Xᴴ * (K * X * Kᴴ)).trace = (Xᴴ * (L * L) * X * L * L).trace := by
      rw [hK.isHermitian.eq, ← hsq]
      simp only [mul_assoc]
    _ = (L * (Xᴴ * (L * L) * X * L)).trace := Matrix.trace_mul_comm _ _
    _ = ((L * X * L)ᴴ * (L * X * L)).trace := by
      simp only [Matrix.conjTranspose_mul, hL.eq, mul_assoc]

theorem matterChannel_injective : Function.Injective matterChannel := by
  intro R S h
  let X := R - S
  have hX : matterChannel X = 0 := by
    change (∑ j : Label, branch j * (R - S) * (branch j)ᴴ) = 0
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
    change matterChannel R - matterChannel S = 0
    rw [h, sub_self]
  let L (j : Label) := CFC.sqrt (branch j)
  let v (j : Label) := ((L j * X * L j)ᴴ * (L j * X * L j)).trace
  have hv : ∑ j : Label, v j = 0 := by
    calc
      ∑ j : Label, v j = ∑ j : Label, (Xᴴ * (branch j * X * (branch j)ᴴ)).trace := by
        exact Finset.sum_congr rfl (fun j _ => (congruence_trace (branch j) X (branch_posDef j)).symm)
      _ = (Xᴴ * matterChannel X).trace := by
        simp only [matterChannel, Matrix.mul_sum, Matrix.trace_sum]
      _ = 0 := by rw [hX, Matrix.mul_zero, Matrix.trace_zero]
  let j : Label := (0,0)
  have hz : L j * X * L j = 0 :=
    Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
        (Matrix.posSemidef_conjTranspose_mul_self (L i * X * L i)).trace_nonneg)).mp hv
        j (Finset.mem_univ j))
  obtain ⟨U,hU⟩ := (branch_posDef j).isStrictlyPositive.sqrt.posDef.isUnit
  change ↑U = L j at hU
  rw [← hU] at hz
  have hzero : X = 0 := by
    calc
      X = ((↑U⁻¹ : CMatrix Matter Matter) * ↑U) * X * (↑U * ↑U⁻¹) := by
        simp only [Units.inv_mul, Units.mul_inv, one_mul, mul_one]
      _ = (↑U⁻¹ : CMatrix Matter Matter) * (↑U * X * ↑U) * ↑U⁻¹ := by
        simp only [mul_assoc]
      _ = 0 := by rw [hz, Matrix.mul_zero, Matrix.zero_mul]
  exact sub_eq_zero.mp hzero

theorem marginal_relabel (m : Model) (e : Fin m.core.mediatorSize ≃ Label)
    (R : CMatrix Matter Matter) :
    partialTraceRight (relabel m e (journalOutput R)) = matterChannel R := by
  ext a b
  change (∑ j : Fin m.core.mediatorSize, journalOutput R (a,e j) (b,e j)) =
    (∑ j : Label, branch j * R * (branch j)ᴴ) a b
  rw [e.sum_comp (fun j : Label => journalOutput R (a,j) (b,j))]
  simp only [Matrix.sum_apply]
  exact Finset.sum_congr rfl (fun j _ => congrFun (congrFun (native_block R j j) a) b)

theorem represented_quantum_injective (m : Model) (e : Fin m.core.mediatorSize ≃ Label)
    (W : CMatrix Wire Wire) (hcut : ∀ j : State m, ∃ R : Density Matter,
      j.val.1 = relabel m e (journalDensity R).matrix ∧ j.val.2 = W) :
    Function.Injective (quantum m) := by
  intro j k h
  obtain ⟨R,hRj,hWj⟩ := hcut j
  obtain ⟨S,hSk,hWk⟩ := hcut k
  have hm := congrArg Prod.fst h
  change partialTraceRight j.val.1 = partialTraceRight k.val.1 at hm
  rw [hRj,hSk] at hm
  change partialTraceRight (relabel m e (journalOutput R.matrix)) =
    partialTraceRight (relabel m e (journalOutput S.matrix)) at hm
  rw [marginal_relabel, marginal_relabel] at hm
  have hmat := matterChannel_injective hm
  apply Subtype.ext
  apply Prod.ext
  · rw [hRj,hSk]
    change relabel m e (journalOutput R.matrix) = relabel m e (journalOutput S.matrix)
    rw [hmat]
  · exact hWj.trans hWk.symm

theorem original_dynamics_through_journal_quantum (m : Model) (e : Fin m.core.mediatorSize ≃ Label)
    (W : CMatrix Wire Wire) (hcut : ∀ j : State m, ∃ R : Density Matter,
      j.val.1 = relabel m e (journalDensity R).matrix ∧ j.val.2 = W) :
    DynamicsThroughQ m := by
  intro u v
  have hinj := represented_quantum_injective m e W hcut
  refine ⟨fun q => let j := Classical.choose q.property
      (futureQuantum m u v j, futureGeometry m u v j), ?_⟩
  intro j
  let q : Set.range (quantum m) := ⟨quantum m j,j,rfl⟩
  have he : Classical.choose q.property = j := hinj (Classical.choose_spec q.property)
  change (futureQuantum m u v (Classical.choose q.property),
    futureGeometry m u v (Classical.choose q.property)) = _
  rw [he]

theorem journal_model_original_quantum_dynamics (control : Density Qubit)
    (target : {v : Qubit → ℂ // Normalized v}) (force : ForceSource)
    (spectral : SpectralSource) (temporal : TemporalSource) :
    DynamicsThroughQ (representedModel control target force spectral temporal) :=
  original_dynamics_through_journal_quantum _ labelLayout _ (model_cut control target force spectral temporal)

#print axioms matterChannel_injective
#print axioms marginal_relabel
#print axioms represented_quantum_injective
#print axioms original_dynamics_through_journal_quantum
#print axioms journal_model_original_quantum_dynamics

end SixBirdsQGGR.Verdict.CoherentJournal
