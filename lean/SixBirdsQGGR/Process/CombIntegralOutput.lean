import SixBirdsQGGR.Process.CombMeasureSelectors

/-! Every full tester output and calibrated witness statistic commutes with
an arbitrary integrable selector. Returns hold on all complex shared inputs,
including selected non-TP outcomes. Complete totals are normalized separately. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.Elementwise
open scoped SixBirdsQGGR.MatrixIntegral
open MeasureTheory
namespace SixBirdsQGGR.Process.Comb.Selector
variable {X α β γ : Type*} [MeasurableSpace X] [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq γ] {μ : Measure X} {W : X → CMatrix Wire Wire}

def traceProduct {I : Type*} [Fintype I] (F : CMatrix I I) : CMatrix I I →ₗ[ℂ] ℂ where
  toFun M := Matrix.trace (F*M)
  map_add' M N := by simp [Matrix.mul_add,Matrix.trace_add]
  map_smul' c M := by simp [Matrix.mul_smul,Matrix.trace_smul]

theorem tester_output_add (U V : CMatrix Wire Wire) (M : AncChoi α) (N : AncChoi β)
    (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) :
    testerOutput (U+V) M N σ=testerOutput U M N σ+testerOutput V M N σ := by
  simpa [Fin.sum_univ_two] using
    tester_output_sum (fun i:Qubit => if i=0 then U else V) M N σ

def testerLinear (M : AncChoi α) (N : AncChoi β)
    (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) :
    CMatrix Wire Wire →ₗ[ℂ] CMatrix (γ×Final) (γ×Final) where
  toFun U := testerOutput U M N σ
  map_add' U V := tester_output_add U V M N σ
  map_smul' c U := tester_output_smul c U M N σ

theorem output_integrable (hi : Integrable W μ) (M : AncChoi α) (N : AncChoi β)
    (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) :
    Integrable (fun x => testerOutput (W x) M N σ) μ :=
  MatrixIntegral.linear_integrable (testerLinear M N σ) hi

theorem output_return (hi : Integrable W μ) (M : AncChoi α) (N : AncChoi β)
    (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) :
    testerOutput (barycenter μ W) M N σ=∫ x,testerOutput (W x) M N σ ∂μ :=
  MatrixIntegral.linear_return (testerLinear M N σ) hi

def outcomeLinear (M : AncChoi α) (N : AncChoi β)
    (F : CMatrix (γ×Final) (γ×Final)) (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) :
    CMatrix Wire Wire →ₗ[ℂ] ℂ := (traceProduct F).comp (testerLinear M N σ)

theorem outcome_integrable (hi : Integrable W μ) (M : AncChoi α) (N : AncChoi β)
    (F : CMatrix (γ×Final) (γ×Final)) (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) :
    Integrable (fun x => outcomeProbability M N F σ (W x)) μ := by
  simpa only [outcomeLinear,traceProduct,testerLinear,LinearMap.comp_apply,
    LinearMap.coe_mk,AddHom.coe_mk,tester_output_pairing] using
      MatrixIntegral.linear_integrable (outcomeLinear M N F σ) hi

theorem outcome_return (hi : Integrable W μ) (M : AncChoi α) (N : AncChoi β)
    (F : CMatrix (γ×Final) (γ×Final)) (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) :
    outcomeProbability M N F σ (barycenter μ W)=∫ x,outcomeProbability M N F σ (W x) ∂μ := by
  simpa only [outcomeLinear,traceProduct,testerLinear,LinearMap.comp_apply,
    LinearMap.coe_mk,AddHom.coe_mk,tester_output_pairing,barycenter] using
      MatrixIntegral.linear_return (outcomeLinear M N F σ) hi

theorem measured_integrable (hi : Integrable W μ) :
    Integrable (fun x => MeasurementReturn.measured WitnessModel.witness (W x)) μ := by
  simpa only [MeasurementReturn.witness_return,WitnessModel.readout] using
    MatrixIntegral.linear_integrable (traceProduct WitnessModel.witness) hi

theorem measured_return (hi : Integrable W μ) :
    MeasurementReturn.measured WitnessModel.witness (barycenter μ W)=
      ∫ x,MeasurementReturn.measured WitnessModel.witness (W x) ∂μ := by
  simpa only [MeasurementReturn.witness_return,WitnessModel.readout,barycenter] using
    MatrixIntegral.linear_return (traceProduct WitnessModel.witness) hi

theorem ordered_identity_trace (U : CMatrix Wire Wire) (hp : U.PosSemidef)
    (ho : OrderedAB U ∨ OrderedBA U) (ht : Matrix.trace U=4)
    (M : AncChoi α) (N : AncChoi β) (σ : CMatrix ((α×β)×γ) ((α×β)×γ))
    (hM : AncTP M) (hN : AncTP N) : outcomeProbability M N 1 σ U=Matrix.trace σ := by
  rw [← Abstract.realize_branch_return U hp ho ht]
  exact branch_identity_trace _ M N σ hM hN

theorem selector_identity_trace [IsProbabilityMeasure μ] (hi : Integrable W μ)
    (hp : ∀ᵐ x ∂μ,(W x).PosSemidef)
    (ho : ∀ᵐ x ∂μ,OrderedAB (W x) ∨ OrderedBA (W x))
    (ht : ∀ᵐ x ∂μ,Matrix.trace (W x)=4)
    (M : AncChoi α) (N : AncChoi β) (σ : CMatrix ((α×β)×γ) ((α×β)×γ))
    (hM : AncTP M) (hN : AncTP N) :
    outcomeProbability M N 1 σ (barycenter μ W)=Matrix.trace σ := by
  rw [outcome_return hi]
  have he : (fun x => outcomeProbability M N 1 σ (W x))=ᵐ[μ] fun _ => Matrix.trace σ := by
    filter_upwards [hp,ho,ht] with x hpx hox htx
    exact ordered_identity_trace (W x) hpx hox htx M N σ hM hN
  rw [integral_congr_ae he]
  simp

theorem probability_valid [IsProbabilityMeasure μ] (hm : Measurable W)
    (hp : ∀ᵐ x ∂μ,(W x).PosSemidef)
    (ho : ∀ᵐ x ∂μ,OrderedAB (W x) ∨ OrderedBA (W x))
    (ht : ∀ᵐ x ∂μ,Matrix.trace (W x)=4) : ProbabilityValid (barycenter μ W) := by
  have hi := integrable hm hp ht
  have hpos := barycenter_positive hi hp
  intro α β γ A B F _ _ _ _ _ _ _ σ M N E hpM hpN hpE hM hN hE
  apply joint_law_of_identity _ hpos σ M N E hpM hpN hpE hE
  rw [selector_identity_trace hi hp ho ht (∑ a,M a) (∑ b,N b) σ.matrix hM hN,σ.trace_one]

variable {A B : Type*} [Fintype A] [Fintype B]

theorem branch_output_integrable (hi : Integrable W μ) (bs : X → Branch)
    (hb : ∀ᵐ x ∂μ,(bs x).matrix=W x)
    (K : A → CMatrix Qubit (α×Qubit)) (L : B → CMatrix Qubit (β×Qubit))
    (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) :
    Integrable (fun x => branchOutput (bs x) K L σ) μ := by
  apply (output_integrable hi (sourceChoi K) (sourceChoi L) σ).congr
  filter_upwards [hb] with x hx
  rw [Comb.branch_output_return,hx]

theorem branch_output_return (hi : Integrable W μ) (bs : X → Branch)
    (hb : ∀ᵐ x ∂μ,(bs x).matrix=W x)
    (K : A → CMatrix Qubit (α×Qubit)) (L : B → CMatrix Qubit (β×Qubit))
    (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) :
    (∫ x,branchOutput (bs x) K L σ ∂μ)=testerOutput (barycenter μ W) (sourceChoi K) (sourceChoi L) σ := by
  rw [output_return hi]
  apply integral_congr_ae
  filter_upwards [hb] with x hx
  rw [Comb.branch_output_return,hx]

end SixBirdsQGGR.Process.Comb.Selector
