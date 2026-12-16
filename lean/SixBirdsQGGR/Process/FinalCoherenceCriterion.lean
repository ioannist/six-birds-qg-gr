import SixBirdsQGGR.Process.FinalInstrumentControls

/-! Raw sector blocks are determined by the original pair of parent readouts.
The crossed switch block tests every target entry of a final channel. -/
noncomputable section
set_option autoImplicit false
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.FinalCoherenceCriterion
open FinalOperations

theorem sector_block_positive (W : CMatrix Wire Wire) (hW : W.PosSemidef) (c : Qubit) :
    (sectorBlock W c).PosSemidef := by
  rw [← sector_apply]
  exact apply_positive _ _ hW

theorem zero_weight_block (W : CMatrix Wire Wire) (hW : W.PosSemidef) (c : Qubit)
    (h : sectorWeight W c = 0) : sectorBlock W c = 0 := by
  have ht : Matrix.trace (sectorBlock W c) = 0 := by
    exact (div_eq_zero_iff.mp h).resolve_right (by norm_num)
  exact (sector_block_positive W hW c).trace_eq_zero_iff.mp ht

theorem weight_mul_conditional (W : CMatrix Wire Wire) (hW : W.PosSemidef) (c : Qubit) :
    sectorWeight W c • conditionalComb W c = sectorBlock W c := by
  by_cases hc : sectorWeight W c = 0
  · rw [hc, zero_smul, zero_weight_block W hW c hc]
  · simp [conditionalComb, hc, smul_smul]

theorem dephase_eq_of_parent_pair (W V : CMatrix Wire Wire) (hW : W.PosSemidef)
    (hV : V.PosSemidef) (hw : sectorWeight W = sectorWeight V)
    (hc : conditionalComb W = conditionalComb V) : dephase W = dephase V := by
  have blocks (c : Qubit) : sectorBlock W c = sectorBlock V c := by
    rw [← weight_mul_conditional W hW c, ← weight_mul_conditional V hV c, hw, hc]
  rw [← computational_total W, ← computational_total V, ← Instrument.forget, ← Instrument.forget]
  exact Finset.sum_congr rfl fun c _ => by rw [computational_branch, computational_branch, blocks]

theorem parent_pair_of_dephase_eq (W V : CMatrix Wire Wire) (he : dephase W = dephase V) :
    sectorWeight W = sectorWeight V ∧ conditionalComb W = conditionalComb V := by
  have hblock (X : CMatrix Wire Wire) (c : Qubit) :
      sectorBlock (dephase X) c = sectorBlock X c := by
    ext i j
    by_cases hi : i.2.2.2.2.2 = c <;> by_cases hj : j.2.2.2.2.2 = c <;>
      simp_all [sectorBlock, dephase]
  have hs (c : Qubit) : sectorBlock W c = sectorBlock V c := by
    rw [← hblock W c, ← hblock V c, he]
  have hw : sectorWeight W = sectorWeight V := by
    funext c
    unfold sectorWeight
    rw [hs]
  refine ⟨hw, ?_⟩
  funext c
  simp only [conditionalComb,hw,hs]

/-- Every ordered pair of final target indices occurs in a single crossed
laboratory block even for a fixed target preparation. -/
theorem crossed_switch_block (ψ : Qubit → ℂ) (p s t : Qubit) :
    block (switch ψ (Matrix.single 0 1 (1 : ℂ))) (p,0,0,s) (0,t,p,0) =
    (ψ p * star (ψ p)) • Matrix.single (s,0) (t,1) (1 : ℂ) := by
  ext ⟨a,c⟩ ⟨b,d⟩
  fin_cases c <;> fin_cases d <;> by_cases ha : s = a <;> by_cases hb : t = b <;>
    simp [block, attach, switch_entry, amplitude, gamma, Matrix.single,
      Matrix.of_apply, Matrix.smul_apply, ha, hb, Prod.ext_iff, and_comm]

def finalDephase (A : CMatrix Final Final) : CMatrix Final Final :=
  fun i j => if i.2 = j.2 then A i j else 0

/-- A dephased one-letter crossed switch determines every dephased final
crossed matrix unit for that same channel. -/
theorem crossed_unit_hidden (C : KrausChannel Final) (ψ : Qubit → ℂ) (p s t : Qubit)
    (hp : ψ p ≠ 0)
    (hidden : dephase (apply C.operator (switch ψ (Matrix.single 0 1 (1 : ℂ)))) = 0) :
    finalDephase (krausMap C.operator (Matrix.single (s,0) (t,1) (1 : ℂ))) = 0 := by
  have h := congrArg (fun A => block A (p,0,0,s) (0,t,p,0)) hidden
  change finalDephase (krausMap C.operator
    (block (switch ψ (Matrix.single 0 1 (1 : ℂ))) (p,0,0,s) (0,t,p,0))) = 0 at h
  rw [crossed_switch_block] at h
  have smul_commutes (a : ℂ) (A : CMatrix Final Final) :
      finalDephase (krausMap C.operator (a • A)) =
      a • finalDephase (krausMap C.operator A) := by
    simp only [krausMap, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum]
    ext i j
    by_cases hij : i.2 = j.2 <;> simp [finalDephase, hij]
  rw [smul_commutes] at h
  exact (smul_eq_zero.mp h).resolve_left (mul_ne_zero hp (star_ne_zero.mpr hp))

def PreservesFlagReadout (C : KrausChannel Final) : Prop :=
  ∀ A B : CMatrix Final Final, finalDephase A = finalDephase B →
    finalDephase (krausMap C.operator A) = finalDephase (krausMap C.operator B)

theorem preservesFlagReadout_iff (C : KrausChannel Final) :
    PreservesFlagReadout C ↔ ∀ A, finalDephase (krausMap C.operator A) =
      finalDephase (krausMap C.operator (finalDephase A)) := by
  constructor
  · intro h A
    apply h
    ext i j
    by_cases hij : i.2 = j.2 <;> simp [finalDephase, hij]
  · intro h A B hAB
    rw [h A, h B, hAB]

theorem dephase_apply_eq (C : KrausChannel Final) (hC : PreservesFlagReadout C)
    (W V : CMatrix Wire Wire) (h : dephase W = dephase V) :
    dephase (apply C.operator W) = dephase (apply C.operator V) := by
  ext ⟨ai,ao,bi,bo,s,c⟩ ⟨aj,ap,bj,bp,t,d⟩
  let i : Lab := (ai,ao,bi,bo)
  let j : Lab := (aj,ap,bj,bp)
  have he : finalDephase (block W i j) = finalDephase (block V i j) :=
    congrArg (fun A => block A i j) h
  exact congrArg (fun A : CMatrix Final Final => A (s,c) (t,d))
    (hC (block W i j) (block V i j) he)

theorem dephase_run_eq (W V : CMatrix Wire Wire) (h : dephase W = dephase V)
    (word : List (KrausChannel Final)) (valid : ∀ C ∈ word, PreservesFlagReadout C) :
    dephase (Continuation.run W word) = dephase (Continuation.run V word) := by
  induction word generalizing W V with
  | nil => exact h
  | cons C rest ih =>
    exact ih _ _ (dephase_apply_eq C (valid C (by simp)) W V h)
      (fun D hD => valid D (List.mem_cons_of_mem _ hD))

end SixBirdsQGGR.Process.FinalCoherenceCriterion
