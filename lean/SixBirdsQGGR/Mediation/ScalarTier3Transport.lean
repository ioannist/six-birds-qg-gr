import SixBirdsQGGR.Mediation.SingletonCarrierCriterion
import SixBirdsQGGR.Mediation.FullTier3RecordTransport

/-! P2820 UNEXECUTED SOURCE. The positive singleton branch of the SAME-M
Tier3 adapter. The actual two native gates are constructed from U; their
controlled operator and conditional return are derived from residual U=I.
Fragment layouts/access/POVMs, recovery conventions, eligibility, dynamics
and persistence remain independently declared. Equality across labels is
proved for actual states/readouts; no arbitrary-metric no-record verdict. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Mediation.ScalarTier3Transport
open FixedMediatorWords ProcessEmbedding FullTier3RecordTransport

universe u v w z
variable {M : Type u} [Fintype M] [DecidableEq M]
variable {K : Type v} [Fintype K] [DecidableEq K]
variable {F : K → Type w} [∀ k, Fintype (F k)] [∀ k, DecidableEq (F k)]
variable {O : Type z} [Fintype O]

/-- Cardinality and trace normalization alone determine every matrix entry. -/
theorem singleton_density_entry (hM : Fintype.card M = 1) (sigma : Density M) (m n : M) :
    sigma.matrix m n = 1 := by
  have ht := (sigma.reindex (SingletonCarrierCriterion.coordinates hM)).trace_one
  change (∑ i : Fin 1, sigma.matrix
    ((SingletonCarrierCriterion.coordinates hM).symm i)
    ((SingletonCarrierCriterion.coordinates hM).symm i)) = 1 at ht
  rw [Fin.sum_univ_one] at ht
  change sigma.matrix (SingletonCarrierCriterion.point hM)
    (SingletonCarrierCriterion.point hM) = 1 at ht
  have hp : sigma.matrix (SingletonCarrierCriterion.point hM)
      (SingletonCarrierCriterion.point hM) = 1 := ht
  rw [SingletonCarrierCriterion.point_unique hM m,
    SingletonCarrierCriterion.point_unique hM n]
  exact hp

theorem singleton_density_unique (hM : Fintype.card M = 1) (sigma tau : Density M) :
    sigma.matrix = tau.matrix := by
  ext m n
  rw [singleton_density_entry hM sigma m n, singleton_density_entry hM tau m n]

/-- All unitary conditionals on this carrier are the original density. This
does not assert that arbitrary scalar controlled channels are mediated. -/
theorem stage0_conditional_same (hM : Fintype.card M = 1)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x)) (sigma : Density M) (x : Path) :
    (stage0Conditional U hU sigma x).matrix = sigma.matrix :=
  singleton_density_unique hM _ sigma

theorem two_gate_length : SingletonCarrierCriterion.twoSchedule.length = 2 :=
  SingletonCarrierCriterion.twoSchedule_length

theorem two_gate_local (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x)) (c : Qubit) :
    globalOperation (SingletonCarrierCriterion.twoAlphabet U hU) c =
      ((1 : CMatrix Qubit Qubit) ⊗ₖ SingletonCarrierCriterion.twoOperation U c).submatrix agLayout agLayout ∨
    globalOperation (SingletonCarrierCriterion.twoAlphabet U hU) c =
      ((1 : CMatrix Qubit Qubit) ⊗ₖ SingletonCarrierCriterion.twoOperation U c).submatrix bgLayout bgLayout :=
  SingletonCarrierCriterion.two_primitive_local U hU c

/-- The return is derived from the positive criterion, never a readout field. -/
theorem two_conditional_return (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (hr : SingletonCarrierCriterion.residual U = 1) (sigma : Density M) (x : Path) :
    nativeBlocks (SingletonCarrierCriterion.twoAlphabet U hU)
      SingletonCarrierCriterion.twoSchedule sigma x = (stage0Conditional U hU sigma x).matrix := by
  change pathBlock (circuit (SingletonCarrierCriterion.twoAlphabet U hU)
    SingletonCarrierCriterion.twoSchedule * ((pathDensity x).matrix ⊗ₖ sigma.matrix) *
      (circuit (SingletonCarrierCriterion.twoAlphabet U hU) SingletonCarrierCriterion.twoSchedule)ᴴ) x = _
  rw [SingletonCarrierCriterion.two_circuit_dictionary U hU hr]
  ext m n
  change (ControlledSchur.controlled U * ((pathDensity x).matrix ⊗ₖ sigma.matrix) *
    (ControlledSchur.controlled U)ᴴ) (x,m) (x,n) = _
  rw [ControlledSchur.controlled_conjugation_entry]
  change ((if x=x then (1 : ℂ) else 0) * star (if x=x then (1 : ℂ) else 0)) *
    (U x * sigma.matrix * (U x)ᴴ) m n = (U x * sigma.matrix * (U x)ᴴ) m n
  simp only [if_pos rfl, ite_true, star_one, one_mul]

theorem two_conditional_same (hM : Fintype.card M = 1)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (hr : SingletonCarrierCriterion.residual U = 1) (sigma : Density M) (x : Path) :
    nativeBlocks (SingletonCarrierCriterion.twoAlphabet U hU)
      SingletonCarrierCriterion.twoSchedule sigma x = sigma.matrix :=
  (two_conditional_return U hU hr sigma x).trans (stage0_conditional_same hM U hU sigma x)

theorem two_accessed_labels_equal (hM : Fintype.card M = 1)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (hr : SingletonCarrierCriterion.residual U = 1) (sigma : Density M)
    (D : Readouts M F O) (future : ℕ → KrausChannel M) (n : ℕ) (s : Finset K) (x y : Path) :
    observations D future
      (nativeBlocks (SingletonCarrierCriterion.twoAlphabet U hU) SingletonCarrierCriterion.twoSchedule sigma) n s x =
    observations D future
      (nativeBlocks (SingletonCarrierCriterion.twoAlphabet U hU) SingletonCarrierCriterion.twoSchedule sigma) n s y := by
  change accessMatrix (D n s) (krausMap (future n).operator
    (nativeBlocks (SingletonCarrierCriterion.twoAlphabet U hU) SingletonCarrierCriterion.twoSchedule sigma x)) =
      accessMatrix (D n s) (krausMap (future n).operator
        (nativeBlocks (SingletonCarrierCriterion.twoAlphabet U hU) SingletonCarrierCriterion.twoSchedule sigma y))
  rw [two_conditional_same hM U hU hr sigma x, two_conditional_same hM U hU hr sigma y]

/-- One and the same readout has identical outcome distributions for all
labels. This is not a verdict for an unspecified information functional. -/
theorem two_readout_labels_equal (hM : Fintype.card M = 1)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (hr : SingletonCarrierCriterion.residual U = 1) (sigma : Density M)
    (D : Readouts M F O) (future : ℕ → KrausChannel M) (n : ℕ) (s : Finset K) (x y : Path) (o : O) :
    probabilityTable D future
      (nativeBlocks (SingletonCarrierCriterion.twoAlphabet U hU) SingletonCarrierCriterion.twoSchedule sigma) n s x o =
    probabilityTable D future
      (nativeBlocks (SingletonCarrierCriterion.twoAlphabet U hU) SingletonCarrierCriterion.twoSchedule sigma) n s y o := by
  change (D n s).probability (krausMap (future n).operator
    (nativeBlocks (SingletonCarrierCriterion.twoAlphabet U hU) SingletonCarrierCriterion.twoSchedule sigma x)) o =
      (D n s).probability (krausMap (future n).operator
        (nativeBlocks (SingletonCarrierCriterion.twoAlphabet U hU) SingletonCarrierCriterion.twoSchedule sigma y)) o
  rw [two_conditional_same hM U hU hr sigma x, two_conditional_same hM U hU hr sigma y]

/-- Positive card-one adapter. Every return is paid by the explicit two-gate
circuit; the factorization/access/metric data do not assume its conclusion. -/
theorem two_gate_tier3_return (hM : Fintype.card M = 1)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (hr : SingletonCarrierCriterion.residual U = 1)
    (e : M ≃ ∀ k, F k)
    (access : ℕ → ∀ s : Finset K, KrausChannel (Fragment F s))
    (effect : ℕ → ∀ s : Finset K, O → CMatrix (Fragment F s) (Fragment F s))
    (legal : ∀ n s, Classification.LegalPOVM (effect n s))
    (future : ℕ → KrausChannel M) (loss : ℕ → Loss F)
    (eligible : Finset (Finset K)) (tolerance : ℝ) :
    circuit (SingletonCarrierCriterion.twoAlphabet U hU) SingletonCarrierCriterion.twoSchedule =
      ControlledSchur.controlled U ∧
    ∀ sigma : Density M,
      (∀ x, nativeBlocks (SingletonCarrierCriterion.twoAlphabet U hU)
        SingletonCarrierCriterion.twoSchedule sigma x = (stage0Conditional U hU sigma x).matrix) ∧
      (observations (readoutFamily e access effect legal) future
        (nativeBlocks (SingletonCarrierCriterion.twoAlphabet U hU) SingletonCarrierCriterion.twoSchedule sigma) =
      observations (readoutFamily e access effect legal) future
        (fun x => (stage0Conditional U hU sigma x).matrix)) ∧
      (∀ n s x o, probabilityTable (readoutFamily e access effect legal) future
        (nativeBlocks (SingletonCarrierCriterion.twoAlphabet U hU) SingletonCarrierCriterion.twoSchedule sigma) n s x o =
      Classification.born ((readoutFamily e access effect legal n s).accessState
        ((future n).apply (stage0Conditional U hU sigma x))) (effect n s o)) ∧
      (∀ n s, Recoverable (loss n)
        (observations (readoutFamily e access effect legal) future
          (nativeBlocks (SingletonCarrierCriterion.twoAlphabet U hU) SingletonCarrierCriterion.twoSchedule sigma) n)
        tolerance s ↔ Recoverable (loss n)
        (observations (readoutFamily e access effect legal) future
          (fun x => (stage0Conditional U hU sigma x).matrix) n) tolerance s) ∧
      (∀ n, redundancy eligible (Recoverable (loss n)
        (observations (readoutFamily e access effect legal) future
          (nativeBlocks (SingletonCarrierCriterion.twoAlphabet U hU) SingletonCarrierCriterion.twoSchedule sigma) n)
        tolerance) = redundancy eligible (Recoverable (loss n)
        (observations (readoutFamily e access effect legal) future
          (fun x => (stage0Conditional U hU sigma x).matrix) n) tolerance)) ∧
      (∀ n s x y, observations (readoutFamily e access effect legal) future
        (nativeBlocks (SingletonCarrierCriterion.twoAlphabet U hU) SingletonCarrierCriterion.twoSchedule sigma) n s x =
      observations (readoutFamily e access effect legal) future
        (nativeBlocks (SingletonCarrierCriterion.twoAlphabet U hU) SingletonCarrierCriterion.twoSchedule sigma) n s y) := by
  refine ⟨SingletonCarrierCriterion.two_circuit_dictionary U hU hr,?_⟩
  intro sigma
  have hc := two_conditional_return U hU hr sigma
  refine ⟨hc,?_,?_,?_,?_,?_⟩
  · exact native_observations _ _ U hU sigma hc _ future
  · exact native_probability _ _ U hU sigma hc _ future
  · exact native_recoverable _ _ U hU sigma hc _ future loss tolerance
  · exact native_redundancy _ _ U hU sigma hc _ future loss eligible tolerance
  · exact two_accessed_labels_equal hM U hU hr sigma _ future

end SixBirdsQGGR.Mediation.ScalarTier3Transport

#print axioms SixBirdsQGGR.Mediation.ScalarTier3Transport.singleton_density_entry
#print axioms SixBirdsQGGR.Mediation.ScalarTier3Transport.singleton_density_unique
#print axioms SixBirdsQGGR.Mediation.ScalarTier3Transport.stage0_conditional_same
#print axioms SixBirdsQGGR.Mediation.ScalarTier3Transport.two_gate_length
#print axioms SixBirdsQGGR.Mediation.ScalarTier3Transport.two_gate_local
#print axioms SixBirdsQGGR.Mediation.ScalarTier3Transport.two_conditional_return
#print axioms SixBirdsQGGR.Mediation.ScalarTier3Transport.two_conditional_same
#print axioms SixBirdsQGGR.Mediation.ScalarTier3Transport.two_accessed_labels_equal
#print axioms SixBirdsQGGR.Mediation.ScalarTier3Transport.two_readout_labels_equal
#print axioms SixBirdsQGGR.Mediation.ScalarTier3Transport.two_gate_tier3_return
end
