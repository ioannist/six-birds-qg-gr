import SixBirdsQGGR.Mediation.NativeGPTProcessApplication
import SixBirdsQGGR.Mediation.Tier3AdmissionAdapter

/-! P2985 UNEXECUTED SOURCE. Same-original-M, same-alphabet/schedule
composition of the native classicality exclusion with the CONSTRUCTED Tier3
adapter. The generic Returns consumers are explicitly conditional; the final
theorem obtains those Returns from the actual named constructive parent.
No universal physical availability, CQ law or stability is inferred.
-/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsQGGR.Mediation.AllMTier3GPTReturn
open FixedMediatorWords ProcessEmbedding Tier3AdmissionAdapter HermitianGPTSeparability
open NativeClassicalWire (PreservesClassical)
open NativeGPTProcessApplication (jointPhi DiagonalMediator actual_diagonal_native_separable)

universe u v w z c d
variable {M : Type u} [Fintype M] [DecidableEq M]
variable {K : Type v} [Fintype K] [DecidableEq K]
variable {F : K → Type w} [∀ k, Fintype (F k)] [∀ k, DecidableEq (F k)]
variable {O : Type z} [Fintype O]

/-- Conditional return consumer on EVERY original finite M, including the
singleton branch whenever its actual adapter supplies Returns. -/
theorem returned_schur_separable {Code : Type c}
    (A : NativeAlphabet Code M) (schedule : List Code)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x)) (C : Convention M F O)
    (hr : Returns A schedule U hU C) (declared : Set Code)
    (hcq : ∀ c ∈ declared, PreservesClassical (jointPhi A c))
    (hs : ∀ c ∈ schedule, c ∈ declared)
    (rho : Density Path) (hsep : Classification.SeparableMatrix rho.matrix)
    (sigma : Density M) (hdiag : DiagonalMediator sigma) :
    Classification.SeparableMatrix
      (ControlledSchur.schur (ControlledSchur.gram sigma.matrix U) rho.matrix) := by
  have hn := actual_diagonal_native_separable A declared hcq schedule hs rho hsep sigma hdiag
  change Classification.SeparableMatrix (partialTraceRight
    (circuit A schedule * (rho.matrix ⊗ₖ sigma.matrix) * (circuit A schedule)ᴴ)) at hn
  rw [hr.all_schur rho.matrix sigma.matrix] at hn
  exact hn

theorem returned_channel_separable {Code : Type c}
    (A : NativeAlphabet Code M) (schedule : List Code)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x)) (C : Convention M F O)
    (hr : Returns A schedule U hU C) (declared : Set Code)
    (hcq : ∀ c ∈ declared, PreservesClassical (jointPhi A c))
    (hs : ∀ c ∈ schedule, c ∈ declared)
    (rho : Density Path) (hsep : Classification.SeparableMatrix rho.matrix)
    (sigma : Density M) (hdiag : DiagonalMediator sigma) :
    Classification.SeparableMatrix (((ControlledSchur.channel sigma U hU).apply rho).matrix) := by
  rw [← hr.channel rho sigma]
  exact actual_diagonal_native_separable A declared hcq schedule hs rho hsep sigma hdiag

/-- Framework Ent is read on the SAME physical output Density; its matching
to native mixed separability is the proved Hermitian dictionary. -/
theorem returned_channel_no_entanglement {Code : Type c}
    (A : NativeAlphabet Code M) (schedule : List Code)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x)) (C : Convention M F O)
    (hr : Returns A schedule U hU C) (declared : Set Code)
    (hcq : ∀ c ∈ declared, PreservesClassical (jointPhi A c))
    (hs : ∀ c ∈ schedule, c ∈ declared)
    (rho : Density Path) (hsep : Classification.SeparableMatrix rho.matrix)
    (sigma : Density M) (hdiag : DiagonalMediator sigma) :
    ¬ FiniteGPTOperationalDictionary.FrameworkEntangled (system Qubit) (system Qubit)
      (system Path) (product Qubit Qubit)
      (ofDensity ((ControlledSchur.channel sigma U hU).apply rho)) := by
  intro he
  exact ((two_qubit_density_entangled_iff _).mp he)
    (returned_channel_separable A schedule U hU C hr declared hcq hs rho hsep sigma hdiag)

/-- Constructive ALL-original-M Stage0/Tier3 consumer. The root and one
schedule are obtained BEFORE external lab/matrix/admission/CQ hypotheses.
All Returns fields, including original record/task/time conventions, remain
the constructed parent's OUTPUT; no desired circuit/channel record is input. -/
theorem exists_external_classical_tier3_return (hM : 2 ≤ Fintype.card M)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x)) (C : Convention M F O) :
    ∃ (S : CMatrix M M) (hS : IsEncoding S),
      S*S = ArbitraryBranchNativeSynthesis.residual U ∧
      ∀ {ExternalCode : Type d} [DecidableEq ExternalCode]
        (B : NativeAlphabet ExternalCode M)
        (f : ArbitraryNativeBridge.Code WeylNativeCnot.Code → ExternalCode)
        (declared : Finset ExternalCode)
        (admitted : Lab → CMatrix (Qubit × M) (Qubit × M) → Prop),
        (∀ c ∈ ArbitraryNativeBridge.finiteSchedule M,
          B.lab (f c) = (ArbitraryNativeBridge.finiteAlphabet hM U hU S hS).lab c) →
        (∀ c ∈ ArbitraryNativeBridge.finiteSchedule M,
          B.operation (f c) = (ArbitraryNativeBridge.finiteAlphabet hM U hU S hS).operation c) →
        ScheduledAdmission B ((ArbitraryNativeBridge.finiteSchedule M).map f) declared admitted →
        (∀ c ∈ (ArbitraryNativeBridge.finiteSchedule M).map f,
          c ∈ declared ∧ admitted (B.lab c) (B.operation c) ∧
          IsEncoding (globalOperation B c) ∧
          (globalOperation B c = ((1 : CMatrix Qubit Qubit) ⊗ₖ B.operation c).submatrix agLayout agLayout ∨
           globalOperation B c = ((1 : CMatrix Qubit Qubit) ⊗ₖ B.operation c).submatrix bgLayout bgLayout)) ∧
        Returns B ((ArbitraryNativeBridge.finiteSchedule M).map f) U hU C ∧
        ((∀ c ∈ declared, PreservesClassical (jointPhi B c)) →
          ∀ (rho : Density Path), Classification.SeparableMatrix rho.matrix →
          ∀ (sigma : Density M), DiagonalMediator sigma →
            Classification.SeparableMatrix
              (ControlledSchur.schur (ControlledSchur.gram sigma.matrix U) rho.matrix) ∧
            Classification.SeparableMatrix (((ControlledSchur.channel sigma U hU).apply rho).matrix) ∧
            ¬ FiniteGPTOperationalDictionary.FrameworkEntangled (system Qubit) (system Qubit)
              (system Path) (product Qubit Qubit)
              (ofDensity ((ControlledSchur.channel sigma U hU).apply rho))) := by
  obtain ⟨S,hS,hSq,hconstruct⟩ := exists_external_tier3_adapter hM U hU C
  refine ⟨S,hS,hSq,?_⟩
  intro ExternalCode inst B f declared admitted hl ho ha
  obtain ⟨hlocal,hr⟩ := hconstruct B f declared admitted hl ho ha
  refine ⟨hlocal,hr,?_⟩
  intro hcq rho hsep sigma hdiag
  have hs : ∀ c ∈ (ArbitraryNativeBridge.finiteSchedule M).map f, c ∈ (declared : Set ExternalCode) :=
    ha.1
  have hcq' : ∀ c ∈ (declared : Set ExternalCode), PreservesClassical (jointPhi B c) := hcq
  exact ⟨returned_schur_separable B _ U hU C hr (declared : Set ExternalCode) hcq' hs rho hsep sigma hdiag,
    returned_channel_separable B _ U hU C hr (declared : Set ExternalCode) hcq' hs rho hsep sigma hdiag,
    returned_channel_no_entanglement B _ U hU C hr (declared : Set ExternalCode) hcq' hs rho hsep sigma hdiag⟩

end SixBirdsQGGR.Mediation.AllMTier3GPTReturn

#print axioms SixBirdsQGGR.Mediation.AllMTier3GPTReturn.returned_schur_separable
#print axioms SixBirdsQGGR.Mediation.AllMTier3GPTReturn.returned_channel_separable
#print axioms SixBirdsQGGR.Mediation.AllMTier3GPTReturn.returned_channel_no_entanglement
#print axioms SixBirdsQGGR.Mediation.AllMTier3GPTReturn.exists_external_classical_tier3_return
end
