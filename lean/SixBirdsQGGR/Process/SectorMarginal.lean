import SixBirdsQGGR.Operational.Represent
import SixBirdsQGGR.Operational.L0.ConditionalParents

/-! Original L3(d): arbitrary finite local outcome families, complete totals,
final target traced. The source is one fixed normalized independent target and
one fixed control density, not a setting-indexed preparation. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker
namespace SixBirdsQGGR.Process.SectorMarginal
open Operational.History

variable {A B : Type*} [Fintype A] [Fintype B]

def mass (M : A → Choi) (N : B → Choi) (W : CMatrix Wire Wire) (c : Qubit) : ℂ :=
  ∑ a, ∑ b, bornFinal (M a) (N b) (sectorEffect c) W

theorem mass_total (M : A → Choi) (N : B → Choi) (W : CMatrix Wire Wire) (c : Qubit) :
    mass M N W c = bornFinal (∑ a, M a) (∑ b, N b) (sectorEffect c) W := by
  simp_rw [mass,← Wiring.born_sum_right]
  rw [← Operational.TrustedFilter.born_sum_left]

/-- Stronger algebraic form: only the TP equations of the complete local sums
are used. For an actual CPTP instrument its individual outcomes are PSD. -/
theorem represented_marginal (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit)
    (M : A → Choi) (N : B → Choi)
    (hM : ChoiTP (∑ a, M a)) (hN : ChoiTP (∑ b, N b)) (c : Qubit) :
    mass M N (switch ψ ρ.matrix) c = ρ.matrix c c := by
  rw [mass_total]
  exact bornFinal_sector_switch ψ hψ ρ _ _ hM hN c

theorem represented_total (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit)
    (M : A → Choi) (N : B → Choi)
    (hM : ChoiTP (∑ a, M a)) (hN : ChoiTP (∑ b, N b)) :
    (∑ c : Qubit, mass M N (switch ψ ρ.matrix) c) = 1 := by
  simp_rw [represented_marginal ψ hψ ρ M N hM hN]
  exact ρ.trace_one

theorem outcome_nonnegative (ψ : Qubit → ℂ) (ρ : Density Qubit)
    (M N : Choi) (hM : M.PosSemidef) (hN : N.PosSemidef) (c : Qubit) :
    0 ≤ bornFinal M N (sectorEffect c) (switch ψ ρ.matrix) :=
  trace_psd_pairing _ _ ((Operational.TrustedFilter.lab_positive _ _ hM hN).kronecker
    (sectorEffect_positive c)) ((switch_positive ψ ρ).submatrix _)

/-- The complete nonselective CPTP experiment is a physical probability law
and has the declared computational marginal, for every report cardinality. -/
theorem cptp_instrument_marginal (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit)
    (M : A → Choi) (N : B → Choi)
    (hMp : ∀ a, (M a).PosSemidef) (hNp : ∀ b, (N b).PosSemidef)
    (hM : ChoiTP (∑ a, M a)) (hN : ChoiTP (∑ b, N b)) :
    (∀ a b c, 0 ≤ bornFinal (M a) (N b) (sectorEffect c) (switch ψ ρ.matrix)) ∧
    (∀ c, mass M N (switch ψ ρ.matrix) c = ρ.matrix c c) ∧
    (∑ c, mass M N (switch ψ ρ.matrix) c) = 1 :=
  ⟨fun a b c => outcome_nonnegative ψ ρ _ _ (hMp a) (hNp b) c,
    represented_marginal ψ hψ ρ M N hM hN, represented_total ψ hψ ρ M N hM hN⟩

/-- Each source is fixed before any tested setting. X/Y can be arbitrary;
there is no source argument depending on either queried setting. -/
theorem fixed_source_settings {X Y : Type*}
    (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit)
    (M : X → A → Choi) (N : Y → B → Choi)
    (hM : ∀ x, ChoiTP (∑ a, M x a)) (hN : ∀ y, ChoiTP (∑ b, N y b)) :
    ∀ x y c, mass (M x) (N y) (switch ψ ρ.matrix) c = ρ.matrix c c :=
  fun x y c => represented_marginal ψ hψ ρ (M x) (N y) (hM x) (hN y) c

/-- Every finite complete Kraus instrument is an instance, not an assumed
marginal certificate. Hidden labels are incoherently summed in sourceChoi. -/
theorem kraus_report_total_tp {H : Type*} [Fintype H]
    (K : A → H → CMatrix Qubit Qubit)
    (hK : (∑ a, ∑ h, (K a h).conjTranspose * K a h) = 1) :
    ChoiTP (∑ a, sourceChoi (K a)) := by
  classical
  have he : (∑ a, sourceChoi (K a)) = sourceChoi (fun p : A × H => K p.1 p.2) := by
    ext ⟨i,x⟩ ⟨j,y⟩
    simp [sourceChoi_entry,Matrix.sum_apply,Fintype.sum_prod_type]
  rw [he]
  exact sourceChoi_qubit_tp _ (by simpa only [Fintype.sum_prod_type] using hK)

end SixBirdsQGGR.Process.SectorMarginal
