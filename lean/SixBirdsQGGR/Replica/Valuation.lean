import SixBirdsQGGR.Replica.PositiveGluing.Native

/-! Positive expressions have a finite labelled term carrier. Addition uses a
sum carrier; multiplication uses a product carrier. Thus every multiplicity is
retained. The empty carrier is zero; finite valuation is only defined for an
explicit nonempty support. No cancellation quotient is taken. -/
noncomputable section
open scoped BigOperators
open Filter Topology
namespace SixBirdsQGGR.Replica.PositiveGluing
open Real FiniteSoftMin
variable {A B : Type*} [Fintype A] [Fintype B]

def evaluate (C : A→ℝ) (ε : ℝ) : ℝ := ∑ a,exp (-C a/ε)
def evaluateQ (C : A→ℝ) (q : ℝ) : ℝ := ∑ a,exp (-C a*log q)
def freeQ (C : A→ℝ) (q : ℝ) : ℝ := -log (evaluateQ C q)/log q

theorem evaluate_zero (C : Fin 0→ℝ) (ε : ℝ) : evaluate C ε=0 := by simp [evaluate]

theorem evaluate_positive [Nonempty A] (C : A→ℝ) (ε : ℝ) : 0<evaluate C ε :=
  partition_positive C ε

theorem evaluate_sum (C : A→ℝ) (D : B→ℝ) (ε : ℝ) :
    evaluate (Sum.elim C D) ε=evaluate C ε+evaluate D ε := by
  simp only [evaluate,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

theorem evaluate_product (C : A→ℝ) (D : B→ℝ) (ε : ℝ) :
    evaluate (fun p : A×B => C p.1+D p.2) ε=evaluate C ε*evaluate D ε := by
  unfold evaluate
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [← exp_add]
  congr 1
  ring

theorem zero_product (C : A→ℝ) (ε : ℝ) :
    evaluate (fun p : A×Fin 0 => C p.1) ε=0 := by simp [evaluate]

theorem evaluateQ_rpow (C : A→ℝ) (q : ℝ) (hq : 0<q) :
    evaluateQ C q=∑ a,q^(-C a) := by
  unfold evaluateQ
  apply Finset.sum_congr rfl
  intro a _
  rw [Real.rpow_def_of_pos hq]
  congr 1
  ring

theorem evaluateQ_temperature (C : A→ℝ) (q : ℝ) :
    evaluateQ C q=evaluate C (log q)⁻¹ := by
  simp [evaluateQ,evaluate,div_eq_mul_inv]

theorem freeQ_temperature [Nonempty A] (C : A→ℝ) (q : ℝ) :
    freeQ C q=freeEnergy C (log q)⁻¹ := by
  rw [freeQ,evaluateQ_temperature]
  unfold freeEnergy partition evaluate
  ring

/-- Actual logarithmic valuation limit at fixed finite support and real costs.
No growing support or graph-uniform convergence is inferred. -/
theorem valuation_limit [Nonempty A] (C : A→ℝ) :
    Tendsto (freeQ C) atTop (𝓝 (minimum C)) := by
  have h := (positive_temperature_limit C).comp
    (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_log_atTop)
  convert h using 1
  funext q
  exact freeQ_temperature C q

theorem finite_q_error [Nonempty A] (C : A→ℝ) (q : ℝ) (hq : 1<q) :
    |freeQ C q-minimum C|≤log (Fintype.card A)/log q := by
  rw [freeQ_temperature]
  have h := (absolute_value_error C (log q)⁻¹ (inv_pos.mpr (log_pos hq))).2
  simpa only [div_eq_mul_inv,mul_comm] using h

theorem minimum_reindex [Nonempty A] [Nonempty B] (e : A≃B) (C : B→ℝ) :
    minimum (fun a => C (e a))=minimum C := by
  obtain ⟨b,hb⟩ := minimum_attained C
  rw [minimum_eq_of_le _ (e.symm b) (fun a => by
    simpa [hb] using minimum_le C (e a))]
  simpa using hb

theorem valuation_sum [Nonempty A] [Nonempty B] (C : A→ℝ) (D : B→ℝ) :
    minimum (Sum.elim C D)=min (minimum C) (minimum D) := by
  obtain ⟨a,ha⟩ := minimum_attained C
  obtain ⟨b,hb⟩ := minimum_attained D
  apply le_antisymm
  · apply le_min
    · simpa [ha] using minimum_le (Sum.elim C D) (Sum.inl a)
    · simpa [hb] using minimum_le (Sum.elim C D) (Sum.inr b)
  · apply Finset.le_inf'
    intro s _
    cases s with
    | inl a => exact (min_le_left _ _).trans (minimum_le C a)
    | inr b => exact (min_le_right _ _).trans (minimum_le D b)

theorem valuation_product [Nonempty A] [Nonempty B] (C : A→ℝ) (D : B→ℝ) :
    minimum (fun p : A×B => C p.1+D p.2)=minimum C+minimum D := by
  obtain ⟨a,ha⟩ := minimum_attained C
  obtain ⟨b,hb⟩ := minimum_attained D
  rw [minimum_eq_of_le _ (a,b) (fun p => by
    dsimp
    rw [ha,hb]
    exact add_le_add (minimum_le C p.1) (minimum_le D p.2)),ha,hb]

theorem valuation_nested [Nonempty A] [Nonempty B] (C : A→B→ℝ) :
    minimum (fun p : A×B => C p.1 p.2)=minimum (fun a => minimum (C a)) := by
  obtain ⟨a,ha⟩ := minimum_attained (fun a => minimum (C a))
  obtain ⟨b,hb⟩ := minimum_attained (C a)
  rw [minimum_eq_of_le _ (a,b) (fun p => by
    dsimp
    rw [hb,ha]
    exact (minimum_le (fun a => minimum (C a)) p.1).trans (minimum_le (C p.1) p.2)),hb,ha]
end SixBirdsQGGR.Replica.PositiveGluing

namespace SixBirdsQGGR.Replica.PositiveGluing
open FiniteSoftMin
variable {A : Type*} [Fintype A] [Nonempty A]

/-- Zero-support coordinates remain zero algebraically; if addition yields a
nonempty support its finite valuation returns the surviving support. -/
theorem valuation_zero_add (C : Fin 0→ℝ) (D : A→ℝ) :
    minimum (Sum.elim C D)=minimum D := by
  obtain ⟨a,ha⟩ := minimum_attained D
  rw [minimum_eq_of_le _ (Sum.inr a) (fun s => by
    cases s with
    | inl z => exact Fin.elim0 z
    | inr b => simpa [ha] using minimum_le D b)]
  exact ha
end SixBirdsQGGR.Replica.PositiveGluing
