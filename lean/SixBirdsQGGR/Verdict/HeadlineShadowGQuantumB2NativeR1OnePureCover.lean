import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureFinal
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIClockSpan

/-! A strict rank-one phase cannot admit a matter–mediator factored multiport
or a coherent two-port relay to a different pair of labels. -/

noncomputable section
set_option autoImplicit false

open scoped Classical Kronecker Matrix

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureCover

open Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2GraphDispatch

open private factored_population_entry from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedMaster

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Matter := CMatrix Path Path

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private theorem factored_adjoint_mem (ctx : QuantumContext B) (R : BusMat B)
    (U : Matter) (hR : U ⊗ₖ R ∈ ctx.G) : Uᴴ ⊗ₖ Rᴴ ∈ ctx.G := by
  simpa only [Matrix.conjTranspose_kronecker] using ctx.hG_adj _ hR

private theorem factored_mediator_unitary (ctx : QuantumContext B) (R : BusMat B)
    (U : Matter) (hU : Uᴴ * U = 1) (hR : U ⊗ₖ R ∈ ctx.G) :
    Rᴴ * R = 1 ∧ R * Rᴴ = 1 := by
  obtain ⟨hl, hr⟩ := ctx.hG_unit _ hR
  simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    hU, mul_eq_one_comm.mp hU] at hl hr
  constructor <;> ext i j
  · have h := congrFun (congrFun hl ((0, 0), i)) ((0, 0), j)
    simpa [Matrix.kroneckerMap_apply, Matrix.one_apply] using h
  · have h := congrFun (congrFun hr ((0, 0), i)) ((0, 0), j)
    simpa [Matrix.kroneckerMap_apply, Matrix.one_apply] using h

private theorem factored_row_phase (ctx : QuantumContext B) (H R : BusMat B)
    (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (U : Matter) (hU : Uᴴ * U = 1) (hR : U ⊗ₖ R ∈ ctx.G) (k : Label B) :
    ∃ z : ℂ, ∀ i j, i ≠ j → R k j * star (R k i) = z * H i j := by
  obtain ⟨d, z, he⟩ := mem_L_complex_of_ann_kern H hd hn
    (compressedEffect ctx.ω.matrix (U ⊗ₖ R) k)
    (fun X hXd hXt => (ctx.hAnn _ hR X ((hk X).mpr ⟨hXd, hXt⟩)).2 k)
  refine ⟨z, fun i j hij => ?_⟩
  have h := congrFun (congrFun he i) j
  simpa [factored_population_entry ctx.ω U hU, hij] using h

private theorem factored_column_phase (ctx : QuantumContext B) (H R : BusMat B)
    (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (U : Matter) (hU : Uᴴ * U = 1) (hR : U ⊗ₖ R ∈ ctx.G) (k : Label B) :
    ∃ z : ℂ, ∀ i j, i ≠ j → R i k * star (R j k) = z * H i j := by
  have hU' : (Uᴴ)ᴴ * Uᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp hU
  obtain ⟨z, hz⟩ := factored_row_phase ctx H Rᴴ hd hn hk Uᴴ hU' (factored_adjoint_mem ctx R U hR) k
  exact ⟨z, fun i j hij => by simpa [Matrix.conjTranspose_apply, mul_comm] using hz i j hij⟩

/-- No admitted factored matter–mediator operation can have a column with three
different nonzero output labels under the strict one-phase kernel. -/
theorem strictB2_mediator_three_output_ports_false (ctx : QuantumContext B) (H R : BusMat B)
    (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (U : Matter) (hU : Uᴴ * U = 1) (hR : U ⊗ₖ R ∈ ctx.G)
    (k a b c : Label B) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : R a k ≠ 0) (hb : R b k ≠ 0) (hc : R c k ≠ 0) : False := by
  obtain ⟨hLeft, hRight⟩ := factored_mediator_unitary ctx R U hU hR
  obtain ⟨l, hl, hla, hlb⟩ : ∃ l, l ≠ k ∧ R a l ≠ 0 ∧ R b l ≠ 0 := by
    by_contra! h
    have hz := congrFun (congrFun hRight a) b
    change (∑ l, R a l * star (R b l)) = (1 : BusMat B) a b at hz
    rw [Matrix.one_apply_ne hab, Finset.sum_eq_single k] at hz
    · exact (mul_ne_zero ha (star_ne_zero.mpr hb)) hz
    · intro l _ hl
      by_cases hal : R a l = 0
      · rw [hal, zero_mul]
      · rw [h l hl hal, star_zero, mul_zero]
    · simp
  obtain ⟨x, hx⟩ := factored_column_phase ctx H R hd hn hk U hU hR k
  obtain ⟨y, hy⟩ := factored_column_phase ctx H R hd hn hk U hU hR l
  have hx0 : x ≠ 0 := by
    intro he
    exact (mul_ne_zero ha (star_ne_zero.mpr hb)) (by simpa [he] using hx a b hab)
  let d := y / x
  have hp (i j : Label B) (hij : i ≠ j) :
      R i l * star (R j l) = d * (R i k * star (R j k)) := by
    rw [hy i j hij, hx i j hij]
    dsimp only [d]
    field_simp [hx0]
  let q := d * star (R a k) / star (R a l)
  have hq (i : Label B) (hia : i ≠ a) : R i l = q * R i k := by
    calc
      R i l = d * (R i k * star (R a k)) / star (R a l) :=
        (eq_div_iff (star_ne_zero.mpr hla)).mpr (hp i a hia)
      _ = q * R i k := by dsimp only [q]; ring
  have hq0 : q ≠ 0 := by
    intro he
    exact hlb (by simpa [he] using hq b hab.symm)
  have hdq : q * star q = d := by
    have hs := hp b c hbc
    rw [hq b hab.symm, hq c hac.symm, star_mul] at hs
    apply mul_right_cancel₀ (mul_ne_zero hb (star_ne_zero.mpr hc))
    calc
      (q * star q) * (R b k * star (R c k)) =
          (q * R b k) * (star (R c k) * star q) := by ring
      _ = d * (R b k * star (R c k)) := hs
  have ha' : R a l = q * R a k := by
    have hs := hp a b hab
    rw [hq b hab.symm, star_mul, ← hdq] at hs
    apply mul_right_cancel₀ (mul_ne_zero (star_ne_zero.mpr hb) (star_ne_zero.mpr hq0))
    calc
      R a l * (star (R b k) * star q) = (q * star q) * (R a k * star (R b k)) := hs
      _ = (q * R a k) * (star (R b k) * star q) := by ring
  have hscale (i : Label B) : R i l = q * R i k := by
    by_cases hi : i = a
    · simpa only [hi] using ha'
    · exact hq i hi
  have hoff := congrFun (congrFun hLeft k) l
  have hnorm := congrFun (congrFun hLeft k) k
  change (∑ i, star (R i k) * R i l) = (1 : BusMat B) k l at hoff
  change (∑ i, star (R i k) * R i k) = (1 : BusMat B) k k at hnorm
  rw [Matrix.one_apply_ne hl.symm] at hoff
  rw [Matrix.one_apply_eq] at hnorm
  apply hq0
  calc
    q = q * ∑ i, star (R i k) * R i k := by rw [hnorm, mul_one]
    _ = ∑ i, star (R i k) * R i l := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hscale]
      ring
    _ = 0 := hoff

/-- By the signed inverse, an admitted factored matter–mediator operation cannot
have a row with three distinct nonzero input labels either. -/
theorem strictB2_mediator_three_input_ports_false (ctx : QuantumContext B) (H R : BusMat B)
    (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (U : Matter) (hU : Uᴴ * U = 1) (hR : U ⊗ₖ R ∈ ctx.G)
    (k a b c : Label B) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : R k a ≠ 0) (hb : R k b ≠ 0) (hc : R k c ≠ 0) : False := by
  have hU' : (Uᴴ)ᴴ * Uᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp hU
  exact strictB2_mediator_three_output_ports_false ctx H Rᴴ hd hn hk Uᴴ hU'
    (factored_adjoint_mem ctx R U hR) k a b c hab hac hbc
    (star_ne_zero.mpr ha) (star_ne_zero.mpr hb) (star_ne_zero.mpr hc)

/-- A coherent row and a coherent column of a factored matter–mediator operation
must pick the same unordered label pair. In particular a split-and-route
letter with different input and output pairs excludes a strict context,
on every finite nonempty bus. -/
theorem strictB2_mediator_split_and_route_false (ctx : QuantumContext B) (H R : BusMat B)
    (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (U : Matter) (hU : Uᴴ * U = 1) (hR : U ⊗ₖ R ∈ ctx.G)
    (row col i j a b : Label B) (hij : i ≠ j) (hab : a ≠ b)
    (hi : R row i ≠ 0) (hj : R row j ≠ 0) (ha : R a col ≠ 0) (hb : R b col ≠ 0)
    (hPairs : ({i, j} : Set (Label B)) ≠ {a, b}) : False := by
  obtain ⟨x, hx⟩ := factored_row_phase ctx H R hd hn hk U hU hR row
  obtain ⟨y, hy⟩ := factored_column_phase ctx H R hd hn hk U hU hR col
  have hx0 : x ≠ 0 := by
    intro he
    exact (mul_ne_zero hj (star_ne_zero.mpr hi)) (by simpa [he] using hx i j hij)
  have hHab : H a b ≠ 0 := by
    intro he
    exact (mul_ne_zero ha (star_ne_zero.mpr hb)) (by simpa [he] using hy a b hab)
  have hprod : R row b * star (R row a) ≠ 0 := by
    rw [hx a b hab]
    exact mul_ne_zero hx0 hHab
  have ha' : R row a ≠ 0 := fun h => hprod (by rw [h, star_zero, mul_zero])
  have hb' : R row b ≠ 0 := fun h => hprod (by rw [h, zero_mul])
  have hs (r : Label B) (hr : R row r ≠ 0) : r = i ∨ r = j := by
    by_contra! h
    exact strictB2_mediator_three_input_ports_false ctx H R hd hn hk U hU hR
      row i j r hij h.1.symm h.2.symm hi hj hr
  apply hPairs
  rcases hs a ha' with hai | haj <;> rcases hs b hb' with hbi | hbj
  · exact (hab (hai.trans hbi.symm)).elim
  · rw [hai, hbj]
  · rw [haj, hbi, Set.pair_comm]
  · exact (hab (haj.trans hbj.symm)).elim

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureCover
