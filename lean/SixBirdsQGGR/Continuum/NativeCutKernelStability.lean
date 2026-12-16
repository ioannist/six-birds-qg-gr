import SixBirdsQGGR.Continuum.KerrNativePathCapacity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
P5922 / V2.C2.CONSUMPTION. SOURCE ONLY; root owns compilation/acceptance.

Two independently delimited returns:
* finite zero-diagonal weighted block blow-ups have EXACT full cut minimum
  equal to the quotient minimum, including empty/zero-mass blocks;
* the ORIGINAL native Channel/Cut/Boundary network has a two-sided full-minimum
  perturbation estimate, with its original minimum recovered at coefficient 1.

No identification of native causal incidence with a nontrivial block kernel is
assumed or claimed. No full original continuum limit, BH patch identification,
area/entropy conversion, evaporation, or original139 promotion is claimed.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open scoped Classical BigOperators

namespace SixBirdsQGGR.Continuum.C2NativeCutKernelStability

/-! Finite attained minima: no optimum/certificate is an input field. -/
section Minimum
variable {X : Type*} [Fintype X] [Nonempty X]

theorem minimizer_exists (f : X → ℝ) : ∃ x, ∀ y, f x ≤ f y := by
  obtain ⟨x, _, hx⟩ := Finset.exists_min_image (Finset.univ : Finset X) f
    ⟨Classical.arbitrary X, Finset.mem_univ _⟩
  exact ⟨x, fun y => hx y (Finset.mem_univ y)⟩

def argmin (f : X → ℝ) : X := Classical.choose (minimizer_exists f)
def minimum (f : X → ℝ) : ℝ := f (argmin f)

theorem minimum_le (f : X → ℝ) (x : X) : minimum f ≤ f x :=
  Classical.choose_spec (minimizer_exists f) x

theorem le_minimum (f : X → ℝ) (r : ℝ) (h : ∀ x, r ≤ f x) : r ≤ minimum f :=
  h (argmin f)

theorem minimum_abs_sub_le (f g : X → ℝ) (ε : ℝ)
    (h : ∀ x, |f x - g x| ≤ ε) : |minimum f - minimum g| ≤ ε := by
  apply abs_le.mpr
  constructor
  · have hf := minimum_le g (argmin f)
    have hh := (abs_le.mp (h (argmin f))).1
    change -ε ≤ f (argmin f) - g (argmin g)
    change g (argmin g) ≤ g (argmin f) at hf
    linarith
  · have hg := minimum_le f (argmin g)
    have hh := (abs_le.mp (h (argmin g))).2
    change f (argmin f) - g (argmin g) ≤ ε
    change f (argmin f) ≤ f (argmin g) at hg
    linarith
end Minimum

/-! The independent law: multiaffine rounding on a finite unit cube. -/
section Rounding
variable {B : Type*} [Fintype B] [DecidableEq B]

def energy (D : B → B → ℝ) (x : B → ℝ) : ℝ :=
  ∑ i, ∑ j, D i j * x i * (1 - x j)

def Box (x : B → ℝ) : Prop := ∀ i, 0 ≤ x i ∧ x i ≤ 1
def Endpoint (x : B → ℝ) (i : B) : Prop := x i = 0 ∨ x i = 1

theorem energy_coordinate_affine (D : B → B → ℝ) (hd : ∀ i, D i i = 0)
    (x : B → ℝ) (b : B) (t : ℝ) :
    energy D (Function.update x b t) =
      (1 - t) * energy D (Function.update x b 0) +
        t * energy D (Function.update x b 1) := by
  unfold energy
  simp_rw (config := {congrConsts := false}) [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : i = b <;> by_cases hj : j = b
  · subst i; subst j; simp (config := {congrConsts := false}) [hd]
  · subst i; simp (config := {congrConsts := false}) only [Function.update_self, Function.update_of_ne hj]; ring
  · subst j; simp (config := {congrConsts := false}) only [Function.update_self, Function.update_of_ne hi]; ring
  · simp (config := {congrConsts := false}) only [Function.update_of_ne hi, Function.update_of_ne hj]; ring

theorem endpoint_choice (D : B → B → ℝ) (hd : ∀ i, D i i = 0)
    (x : B → ℝ) (hx : Box x) (b : B) :
    ∃ t : ℝ, (t = 0 ∨ t = 1) ∧ energy D (Function.update x b t) ≤ energy D x := by
  have he := energy_coordinate_affine D hd x b (x b)
  rw [Function.update_eq_self] at he
  by_cases h : energy D (Function.update x b 0) ≤ energy D (Function.update x b 1)
  · refine ⟨0, Or.inl rfl, ?_⟩
    have hn := mul_nonneg (hx b).1 (sub_nonneg.mpr h)
    nlinarith
  · refine ⟨1, Or.inr rfl, ?_⟩
    have hn := mul_nonneg (sub_nonneg.mpr (hx b).2)
      (sub_nonneg.mpr (le_of_not_ge h))
    nlinarith

/-- Old endpoints are preserved, so forced source/sink blocks never move. -/
theorem round_coordinate (D : B → B → ℝ) (hd : ∀ i, D i i = 0)
    (x : B → ℝ) (hx : Box x) (b : B) :
    ∃ y : B → ℝ, energy D y ≤ energy D x ∧ Box y ∧ Endpoint y b ∧
      (∀ i, Endpoint x i → y i = x i) := by
  by_cases hb : Endpoint x b
  · exact ⟨x, le_rfl, hx, hb, fun _ _ => rfl⟩
  obtain ⟨t, ht, he⟩ := endpoint_choice D hd x hx b
  refine ⟨Function.update x b t, he, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = b
    · subst i; simp (config := {congrConsts := false}) only [Function.update_self]; rcases ht with rfl | rfl <;> norm_num
    · simpa (config := {congrConsts := false}) only [Function.update_of_ne hi] using hx i
  · simpa (config := {congrConsts := false}) only [Endpoint, Function.update_self] using ht
  · intro i hi
    have hib : i ≠ b := by intro h; subst i; exact hb hi
    exact Function.update_of_ne hib t x

theorem round_finset (D : B → B → ℝ) (hd : ∀ i, D i i = 0)
    (s : Finset B) (x : B → ℝ) (hx : Box x) :
    ∃ y : B → ℝ, energy D y ≤ energy D x ∧ Box y ∧
      (∀ i ∈ s, Endpoint y i) ∧ (∀ i, Endpoint x i → y i = x i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨x, le_rfl, hx, by simp, fun _ _ => rfl⟩
  | @insert b s hb ih =>
    obtain ⟨y, hy, hbox, hs, hp⟩ := ih
    obtain ⟨z, hz, hzbox, hzb, hzp⟩ := round_coordinate D hd y hbox b
    refine ⟨z, hz.trans hy, hzbox, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hzb
      · change z i = 0 ∨ z i = 1
        rw [hzp i (hs i hi)]
        exact hs i hi
    · intro i hi
      have hyi := hp i hi
      have hei : Endpoint y i := by simpa (config := {congrConsts := false}) only [Endpoint, hyi] using hi
      exact (hzp i hei).trans hyi

def bit (q : B → Bool) (i : B) : ℝ := if q i = true then 1 else 0

theorem bit_box (q : B → Bool) : Box (bit q) := by
  intro i
  cases h : q i <;> simp (config := {congrConsts := false}) [bit, h]

theorem round_to_bits (D : B → B → ℝ) (hd : ∀ i, D i i = 0)
    (x : B → ℝ) (hx : Box x) :
    ∃ q : B → Bool, energy D (bit q) ≤ energy D x ∧
      (∀ i, x i = 0 → q i = false) ∧ (∀ i, x i = 1 → q i = true) := by
  obtain ⟨y, hy, _, he, hp⟩ := round_finset D hd Finset.univ x hx
  let q : B → Bool := fun i => decide (y i = 1)
  have hq : bit q = y := by
    funext i
    rcases he i (Finset.mem_univ i) with h | h
    · simp (config := {congrConsts := false}) [bit, q, h]
    · simp (config := {congrConsts := false}) [bit, q, h]
  refine ⟨q, ?_, ?_, ?_⟩
  · rw [hq]; exact hy
  · intro i hi
    have hh := hp i (Or.inl hi)
    simp (config := {congrConsts := false}) [q, hh, hi]
  · intro i hi
    have hh := hp i (Or.inr hi)
    simp (config := {congrConsts := false}) [q, hh, hi]

/-- Uniform over ALL fractional cuts; no minimizer appears in the premise. -/
theorem energy_abs_sub_le (D L : B → B → ℝ) (x : B → ℝ) (hx : Box x) :
    |energy D x - energy L x| ≤ ∑ i, ∑ j, |D i j - L i j| := by
  have he : energy D x - energy L x =
      ∑ i, ∑ j, (D i j - L i j) * x i * (1 - x j) := by
    simp (config := {congrConsts := false}) only [energy, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul, abs_mul, abs_of_nonneg (hx i).1,
    abs_of_nonneg (sub_nonneg.mpr (hx j).2)]
  have hp : x i * (1 - x j) ≤ 1 := by
    calc
      x i * (1 - x j) ≤ 1 * 1 :=
        mul_le_mul (hx i).2 (by linarith [(hx j).1])
          (sub_nonneg.mpr (hx j).2) (by norm_num)
      _ = 1 := by ring
  have hn := mul_nonneg (abs_nonneg (D i j - L i j)) (sub_nonneg.mpr hp)
  nlinarith
end Rounding

/-! Full blow-up law. Sigma coordinates are a finite partition, with no
surjectivity/nonemptiness/positive-mass requirements on its blocks. -/
section Blocks
variable {B : Type*} [Fintype B] [DecidableEq B]
variable (V : B → Type*) [∀ i, Fintype (V i)]

structure BlockBoundary where
  sources : Finset B
  sinks : Finset B
  separated : Disjoint sources sinks

variable (b : BlockBoundary (B := B))

def LegalBlock (q : B → Bool) : Prop :=
  (∀ i ∈ b.sources, q i = true) ∧ (∀ i ∈ b.sinks, q i = false)
def LegalAtom (c : (Sigma V) → Bool) : Prop :=
  (∀ i ∈ b.sources, ∀ v : V i, c ⟨i,v⟩ = true) ∧
    (∀ i ∈ b.sinks, ∀ v : V i, c ⟨i,v⟩ = false)

abbrev BlockCut := {q : B → Bool // LegalBlock b q}
abbrev AtomCut := {c : (Sigma V) → Bool // LegalAtom V b c}

instance blockCut_fintype : Fintype (BlockCut b) := Fintype.ofFinite _
instance atomCut_fintype : Fintype (AtomCut V b) := Fintype.ofFinite _

def blockSourceCut : BlockCut b := by
  refine ⟨fun i => decide (i ∈ b.sources), ?_, ?_⟩
  · intro i hi; simp (config := {congrConsts := false}) [hi]
  · intro i hi
    have hn : i ∉ b.sources := fun hs => Finset.disjoint_left.mp b.separated hs hi
    simp (config := {congrConsts := false}) [hn]

def liftCut (q : BlockCut b) : AtomCut V b :=
  ⟨fun v => q.val v.1, (fun i hi _ => q.property.1 i hi),
    (fun i hi _ => q.property.2 i hi)⟩

instance blockCut_nonempty : Nonempty (BlockCut b) := ⟨blockSourceCut b⟩
instance atomCut_nonempty : Nonempty (AtomCut V b) := ⟨liftCut V b (blockSourceCut b)⟩

variable (w : (i : B) → V i → ℝ)

def totalMass (i : B) : ℝ := ∑ v : V i, w i v
def cutMass (c : (Sigma V) → Bool) (i : B) : ℝ :=
  ∑ v : V i, if c ⟨i,v⟩ = true then w i v else 0

/-- The declared FULL atomic graph: every ordered atom pair, not just a forced
rectangle. Directed capacity is w(i,v) w(j,u) K(i,j). -/
def atomCost (K : B → B → ℝ) (c : (Sigma V) → Bool) : ℝ :=
  ∑ i, ∑ j, ∑ v : V i, ∑ u : V j,
    if c ⟨i,v⟩ = true ∧ c ⟨j,u⟩ = false then w i v * w j u * K i j else 0

def scaledKernel (K : B → B → ℝ) (i j : B) : ℝ :=
  totalMass V w i * totalMass V w j * K i j
def blockCost (K : B → B → ℝ) (q : B → Bool) : ℝ :=
  energy (scaledKernel V w K) (bit q)

theorem complement_mass (c : (Sigma V) → Bool) (i : B) :
    (∑ v : V i, if c ⟨i,v⟩ = false then w i v else 0) =
      totalMass V w i - cutMass V w c i := by
  rw [totalMass, cutMass, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  cases h : c ⟨i,v⟩ <;> simp (config := {congrConsts := false}) [h]

theorem atom_cost_mass_formula (K : B → B → ℝ) (c : (Sigma V) → Bool) :
    atomCost V w K c =
      ∑ i, ∑ j, K i j * cutMass V w c i * (totalMass V w j - cutMass V w c j) := by
  unfold atomCost
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  calc
    (∑ v : V i, ∑ u : V j,
      if c ⟨i,v⟩ = true ∧ c ⟨j,u⟩ = false then w i v * w j u * K i j else 0) =
        (∑ v : V i, ∑ u : V j,
          (if c ⟨i,v⟩ = true then w i v else 0) *
          (if c ⟨j,u⟩ = false then w j u else 0) * K i j) := by
            apply Finset.sum_congr rfl
            intro v _
            apply Finset.sum_congr rfl
            intro u _
            cases hi : c ⟨i,v⟩ <;> cases hj : c ⟨j,u⟩ <;> simp (config := {congrConsts := false}) [hi,hj]
    _ = cutMass V w c i *
          (∑ u : V j, if c ⟨j,u⟩ = false then w j u else 0) * K i j := by
            simp (config := {congrConsts := false}) only [cutMass, Fintype.sum_mul_sum, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_comm
    _ = K i j * cutMass V w c i * (totalMass V w j - cutMass V w c j) := by
      rw [complement_mass V w c j]; ring

theorem mass_bounds (hw : ∀ i v, 0 ≤ w i v) (c : (Sigma V) → Bool) (i : B) :
    0 ≤ cutMass V w c i ∧ cutMass V w c i ≤ totalMass V w i := by
  constructor
  · apply Finset.sum_nonneg; intro v _; split_ifs <;> simp (config := {congrConsts := false}) [hw]
  · apply Finset.sum_le_sum; intro v _; split_ifs <;> simp (config := {congrConsts := false}) [hw]

/-- Empty source blocks still have fraction 1 and empty sink blocks fraction 0.
This retains boundary DATA without dividing by zero or deleting original labels. -/
def fraction (c : (Sigma V) → Bool) (i : B) : ℝ :=
  if totalMass V w i = 0 then (if i ∈ b.sources then 1 else 0)
    else cutMass V w c i / totalMass V w i

theorem fraction_laws (hw : ∀ i v, 0 ≤ w i v) (c : AtomCut V b) :
    Box (fraction V b w c.val) ∧
    (∀ i, totalMass V w i * fraction V b w c.val i = cutMass V w c.val i) ∧
    (∀ i ∈ b.sources, fraction V b w c.val i = 1) ∧
    (∀ i ∈ b.sinks, fraction V b w c.val i = 0) := by
  have hm := mass_bounds V w hw c.val
  have hW : ∀ i, 0 ≤ totalMass V w i :=
    fun i => Finset.sum_nonneg (fun v _ => hw i v)
  have hsource : ∀ i ∈ b.sources, cutMass V w c.val i = totalMass V w i := by
    intro i hi; simp (config := {congrConsts := false}) [cutMass, totalMass, c.property.1 i hi]
  have hsink : ∀ i ∈ b.sinks, cutMass V w c.val i = 0 := by
    intro i hi; simp (config := {congrConsts := false}) [cutMass, c.property.2 i hi]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    unfold fraction
    by_cases hz : totalMass V w i = 0
    · simp (config := {congrConsts := false}) only [hz, ↓reduceIte]; split_ifs <;> norm_num
    · have hp : 0 < totalMass V w i := lt_of_le_of_ne (hW i) (Ne.symm hz)
      simp (config := {congrConsts := false}) only [hz, ↓reduceIte]
      exact ⟨div_nonneg (hm i).1 (hW i), (div_le_one hp).mpr (hm i).2⟩
  · intro i
    unfold fraction
    by_cases hz : totalMass V w i = 0
    · have hc : cutMass V w c.val i = 0 := le_antisymm (by simpa (config := {congrConsts := false}) [hz] using (hm i).2) (hm i).1
      simp (config := {congrConsts := false}) [hz, hc]
    · simp (config := {congrConsts := false}) only [hz, ↓reduceIte]
      exact mul_div_cancel₀ _ hz
  · intro i hi
    unfold fraction
    by_cases hz : totalMass V w i = 0 <;> simp (config := {congrConsts := false}) [hz, hi, hsource i hi]
  · intro i hi
    have hn : i ∉ b.sources := fun hs => Finset.disjoint_left.mp b.separated hs hi
    unfold fraction
    by_cases hz : totalMass V w i = 0 <;> simp (config := {congrConsts := false}) [hz, hn, hsink i hi]

theorem atom_cost_fraction (hw : ∀ i v, 0 ≤ w i v)
    (K : B → B → ℝ) (c : AtomCut V b) :
    atomCost V w K c.val = energy (scaledKernel V w K) (fraction V b w c.val) := by
  have hm := (fraction_laws V b w hw c).2.1
  rw [atom_cost_mass_formula]
  unfold energy scaledKernel
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← hm i, ← hm j]
  ring

theorem lift_cost (K : B → B → ℝ) (q : BlockCut b) :
    atomCost V w K (liftCut V b q).val = blockCost V w K q.val := by
  rw [atom_cost_mass_formula]
  unfold blockCost energy scaledKernel
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hm : ∀ k, cutMass V w (liftCut V b q).val k = totalMass V w k * bit q.val k := by
    intro k
    cases hk : q.val k <;> simp (config := {congrConsts := false}) [cutMass, totalMass, liftCut, bit, hk]
  rw [hm i, hm j]
  ring

/-- Every legal atom cut, including cuts splitting many blocks, has a legal
whole-block cut with no larger cost. The proof rounds earned mass fractions. -/
theorem block_rounding (hw : ∀ i v, 0 ≤ w i v) (K : B → B → ℝ)
    (hd : ∀ i, K i i = 0) (c : AtomCut V b) :
    ∃ q : BlockCut b, blockCost V w K q.val ≤ atomCost V w K c.val := by
  obtain ⟨hbox, _, hsrc, hsnk⟩ := fraction_laws V b w hw c
  have hdiag : ∀ i, scaledKernel V w K i i = 0 := by
    intro i; simp (config := {congrConsts := false}) [scaledKernel, hd i]
  obtain ⟨q, he, hzero, hone⟩ := round_to_bits (scaledKernel V w K) hdiag
    (fraction V b w c.val) hbox
  let Q : BlockCut b := ⟨q, (fun i hi => hone i (hsrc i hi)),
    (fun i hi => hzero i (hsnk i hi))⟩
  refine ⟨Q, ?_⟩
  rw [atom_cost_fraction V b w hw K c]
  exact he

def atomMinimum (K : B → B → ℝ) : ℝ :=
  minimum (fun c : AtomCut V b => atomCost V w K c.val)
def blockMinimum (K : B → B → ℝ) : ℝ :=
  minimum (fun q : BlockCut b => blockCost V w K q.val)

/-- Exact FULL minimum law. Nonnegativity makes these graph capacities;
rounding itself only needs the diagonal-zero hypothesis. -/
theorem full_blowup_minimum_eq (hw : ∀ i v, 0 ≤ w i v)
    (K : B → B → ℝ) (_hK : ∀ i j, 0 ≤ K i j) (hd : ∀ i, K i i = 0) :
    atomMinimum V b w K = blockMinimum V b w K := by
  apply le_antisymm
  · apply le_minimum
    intro q
    have h := minimum_le (fun c : AtomCut V b => atomCost V w K c.val) (liftCut V b q)
    simpa (config := {congrConsts := false}) only [atomMinimum, lift_cost V b w K q] using h
  · apply le_minimum
    intro c
    obtain ⟨q,hq⟩ := block_rounding V b w hw K hd c
    exact (minimum_le (fun q : BlockCut b => blockCost V w K q.val) q).trans hq

/-- Uniform coefficient/kernel stability of the FULL atom minimum, after exact
quotient descent. No target minimum or convergence law is a record field. -/
theorem full_blowup_minimum_stability (hw : ∀ i v, 0 ≤ w i v)
    (K L : B → B → ℝ) (hK : ∀ i j, 0 ≤ K i j) (hL : ∀ i j, 0 ≤ L i j)
    (hdK : ∀ i, K i i = 0) (hdL : ∀ i, L i i = 0) :
    |atomMinimum V b w K - atomMinimum V b w L| ≤
      ∑ i, ∑ j, totalMass V w i * totalMass V w j * |K i j - L i j| := by
  rw [full_blowup_minimum_eq V b w hw K hK hdK,
    full_blowup_minimum_eq V b w hw L hL hdL]
  have herr : (∑ i, ∑ j, |scaledKernel V w K i j - scaledKernel V w L i j|) =
      ∑ i, ∑ j, totalMass V w i * totalMass V w j * |K i j - L i j| := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hi : 0 ≤ totalMass V w i := Finset.sum_nonneg (fun v _ => hw i v)
    have hj : 0 ≤ totalMass V w j := Finset.sum_nonneg (fun v _ => hw j v)
    unfold scaledKernel
    rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg hi hj)]
  unfold blockMinimum
  apply minimum_abs_sub_le
  intro q
  rw [← herr]
  exact energy_abs_sub_le _ _ _ (bit_box q.val)
end Blocks

/-! Actual original native instance: SAME original graph, paths, observation
domain, retained vertices, legal cuts and boundary. Only edge coefficients vary.
Coefficient 1 recovers the literal original full minimum. -/
section Native
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrNativePathCapacity C2KerrAllChartLocalConnection C2KerrNativeLocalOrders
variable (P : Parameters) (a : Piece) (p : Sphere) (u0 : Coord) (n : ℕ)
variable {U : Set (Attached P)} (b : Boundary P a p u0 n U)

def nativeProfile (κ : Channel P a p u0 n → ℝ) (c : Cut P a p u0 n b) : ℝ :=
  ∑ e ∈ crossingChannels P a p u0 n U c.val, channelWeight P a p u0 n e * κ e

def nativeMinimum (κ : Channel P a p u0 n → ℝ) : ℝ :=
  minimum (nativeProfile P a p u0 n b κ)

theorem native_profile_one (c : Cut P a p u0 n b) :
    nativeProfile P a p u0 n b (fun _ => 1) c = cutProfile P a p u0 n b c := by
  change (∑ e ∈ crossingChannels P a p u0 n U c.val, channelWeight P a p u0 n e * (1 : ℝ)) =
    ∑ e ∈ crossingChannels P a p u0 n U c.val, channelWeight P a p u0 n e
  simp only [mul_one]

/-- This equality returns to the original full minimum, with no new graph. -/
theorem native_minimum_one :
    nativeMinimum P a p u0 n b (fun _ => 1) = minimumValue P a p u0 n b := by
  apply le_antisymm
  · have h := minimum_le (nativeProfile P a p u0 n b (fun _ => 1))
      (minimumCut P a p u0 n b)
    change minimum (nativeProfile P a p u0 n b (fun _ => 1)) ≤
      cutProfile P a p u0 n b (minimumCut P a p u0 n b)
    simpa only [native_profile_one] using h
  · apply le_minimum
    intro c
    rw [native_profile_one]
    exact minimum_lower_bound P a p u0 n b c

/-- A primitive edge L1 error, computed before minimization, is uniform over
EVERY legal cut on the original network. No positivity is required for comparison. -/
theorem native_profile_stability (κ κ' : Channel P a p u0 n → ℝ)
    (c : Cut P a p u0 n b) :
    |nativeProfile P a p u0 n b κ c - nativeProfile P a p u0 n b κ' c| ≤
      ∑ e : Channel P a p u0 n, channelWeight P a p u0 n e * |κ e - κ' e| := by
  have he : nativeProfile P a p u0 n b κ c - nativeProfile P a p u0 n b κ' c =
      ∑ e ∈ crossingChannels P a p u0 n U c.val,
        channelWeight P a p u0 n e * (κ e - κ' e) := by
    simp (config := {congrConsts := false}) only [nativeProfile, ← Finset.sum_sub_distrib, mul_sub]
  rw [he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    (∑ e ∈ crossingChannels P a p u0 n U c.val,
      |channelWeight P a p u0 n e * (κ e - κ' e)|) =
        ∑ e ∈ crossingChannels P a p u0 n U c.val,
          channelWeight P a p u0 n e * |κ e - κ' e| := by
            apply Finset.sum_congr rfl
            intro e _
            rw [abs_mul, abs_of_nonneg (channel_weight_nonneg P a p u0 n e)]
    _ ≤ ∑ e : Channel P a p u0 n, channelWeight P a p u0 n e * |κ e - κ' e| := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro e _ _
      exact mul_nonneg (channel_weight_nonneg P a p u0 n e) (abs_nonneg _)

theorem native_minimum_stability (κ κ' : Channel P a p u0 n → ℝ) :
    |nativeMinimum P a p u0 n b κ - nativeMinimum P a p u0 n b κ'| ≤
      ∑ e : Channel P a p u0 n, channelWeight P a p u0 n e * |κ e - κ' e| := by
  exact minimum_abs_sub_le _ _ _ (native_profile_stability P a p u0 n b κ κ')

/-- Two-sided estimate on the FULL ORIGINAL attained minimum, not a forced
rectangle bound. Applicability is earned on the actual original Channel/Cut.
For a useful continuum limit the primitive edge error still must be proved. -/
theorem original_full_minimum_kernel_estimate (κ : Channel P a p u0 n → ℝ) :
    |minimumValue P a p u0 n b - nativeMinimum P a p u0 n b κ| ≤
      ∑ e : Channel P a p u0 n, channelWeight P a p u0 n e * |1 - κ e| := by
  rw [← native_minimum_one P a p u0 n b]
  exact native_minimum_stability P a p u0 n b (fun _ => 1) κ

/-! The vertex-pair form below also compares kernels with support DIFFERENT
from the native causal edge set. False-positive approximate edges are charged
in the same L1 error. The original legal Cut type is never changed. -/

def vertexWeight (i : SiteIndex P a p u0 n) : ℝ :=
  (C2KerrNativeSampling.weight P n i.val).toReal

def nativePair (ij : SiteIndex P a p u0 n × SiteIndex P a p u0 n) : Prop :=
  ij.1 ≠ ij.2 ∧ C2KerrNativeLocalOrders.LocalReach P a p u0
    (C2KerrNativeSampling.patchSite P a p u0 n ij.1)
    (C2KerrNativeSampling.patchSite P a p u0 n ij.2)

def extendChannel (f : Channel P a p u0 n → ℝ)
    (ij : SiteIndex P a p u0 n × SiteIndex P a p u0 n) : ℝ :=
  if h : nativePair P a p u0 n ij then f ⟨ij,h⟩ else 0

theorem sum_extend_channel (f : Channel P a p u0 n → ℝ) :
    (∑ i, ∑ j, extendChannel P a p u0 n f (i,j)) = ∑ e, f e := by
  rw [← Fintype.sum_prod_type]
  calc
    (∑ ij, extendChannel P a p u0 n f ij) =
        ∑ ij ∈ Finset.univ.filter (nativePair P a p u0 n),
          extendChannel P a p u0 n f ij := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro ij _
      by_cases h : nativePair P a p u0 n ij <;> simp (config := {congrConsts := false}) [extendChannel, h]
    _ = ∑ e : Channel P a p u0 n, extendChannel P a p u0 n f e.val :=
      Finset.sum_subtype _ (by
        intro ij
        change (ij ∈ Finset.univ.filter (nativePair P a p u0 n)) ↔ nativePair P a p u0 n ij
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]) _
    _ = ∑ e, f e := by
      apply Finset.sum_congr rfl
      intro e _
      simp (config := {congrConsts := false}) [extendChannel, show nativePair P a p u0 n e.val from e.property]

/-- Actual native causal/whole-trace kernel, on ALL original ordered pairs.
The chosen path is the original prechosen path; U only filters its full trace. -/
def originalKernel (i j : SiteIndex P a p u0 n) : ℝ :=
  extendChannel P a p u0 n
    (fun e => if e ∈ retainedChannels P a p u0 n U then 1 else 0) (i,j)

def cutVector (c : Cut P a p u0 n b) (i : SiteIndex P a p u0 n) : ℝ :=
  if i ∈ c.val then 1 else 0

def vertexProfile (K : SiteIndex P a p u0 n → SiteIndex P a p u0 n → ℝ)
    (c : Cut P a p u0 n b) : ℝ :=
  energy (fun i j => vertexWeight P a p u0 n i * vertexWeight P a p u0 n j * K i j)
    (cutVector P a p u0 n b c)

def vertexMinimum (K : SiteIndex P a p u0 n → SiteIndex P a p u0 n → ℝ) : ℝ :=
  minimum (vertexProfile P a p u0 n b K)

theorem original_kernel_profile (c : Cut P a p u0 n b) :
    vertexProfile P a p u0 n b (originalKernel P a p u0 n (U := U)) c =
      cutProfile P a p u0 n b c := by
  let f : Channel P a p u0 n → ℝ := fun e =>
    channelWeight P a p u0 n e *
      (if e ∈ retainedChannels P a p u0 n U then 1 else 0) *
        cutVector P a p u0 n b c e.val.1 * (1 - cutVector P a p u0 n b c e.val.2)
  have he : vertexProfile P a p u0 n b (originalKernel P a p u0 n (U := U)) c =
      ∑ i, ∑ j, extendChannel P a p u0 n f (i,j) := by
    unfold vertexProfile energy
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold originalKernel extendChannel
    dsimp only
    by_cases h : nativePair P a p u0 n (i,j)
    · simp only [dif_pos h]
      rfl
    · simp only [dif_neg h,mul_zero,zero_mul]
  rw [he, sum_extend_channel]
  change (∑ e, f e) = ∑ e ∈ crossingChannels P a p u0 n U c.val,
    channelWeight P a p u0 n e
  rw [crossingChannels, Finset.sum_filter]
  have hfilter : retainedChannels P a p u0 n U =
      Finset.univ.filter (fun e => e ∈ retainedChannels P a p u0 n U) := by
    ext e; simp (config := {congrConsts := false})
  rw [hfilter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hr : e ∈ retainedChannels P a p u0 n U <;>
    by_cases hi : e.val.1 ∈ c.val <;> by_cases hj : e.val.2 ∈ c.val <;>
      simp (config := {congrConsts := false}) [f, cutVector, hr, hi, hj]

theorem original_kernel_minimum :
    vertexMinimum P a p u0 n b (originalKernel P a p u0 n (U := U)) =
      minimumValue P a p u0 n b := by
  apply le_antisymm
  · have h := minimum_le
      (vertexProfile P a p u0 n b (originalKernel P a p u0 n (U := U)))
      (minimumCut P a p u0 n b)
    change minimum (vertexProfile P a p u0 n b (originalKernel P a p u0 n (U := U))) ≤
      cutProfile P a p u0 n b (minimumCut P a p u0 n b)
    simpa only [original_kernel_profile] using h
  · apply le_minimum
    intro c
    rw [original_kernel_profile]
    exact minimum_lower_bound P a p u0 n b c

theorem original_kernel_diagonal (i : SiteIndex P a p u0 n) :
    originalKernel P a p u0 n (U := U) i i = 0 := by
  simp (config := {congrConsts := false}) [originalKernel, extendChannel, nativePair]

theorem original_kernel_nonneg (i j : SiteIndex P a p u0 n) :
    0 ≤ originalKernel P a p u0 n (U := U) i j := by
  unfold originalKernel extendChannel
  dsimp only
  split_ifs <;> norm_num

theorem vertex_profile_stability
    (K L : SiteIndex P a p u0 n → SiteIndex P a p u0 n → ℝ)
    (c : Cut P a p u0 n b) :
    |vertexProfile P a p u0 n b K c - vertexProfile P a p u0 n b L c| ≤
      ∑ i, ∑ j, vertexWeight P a p u0 n i * vertexWeight P a p u0 n j * |K i j - L i j| := by
  have hbox : Box (cutVector P a p u0 n b c) := by
    intro i; unfold cutVector; split_ifs <;> norm_num
  have herr : (∑ i, ∑ j,
      |vertexWeight P a p u0 n i * vertexWeight P a p u0 n j * K i j -
        vertexWeight P a p u0 n i * vertexWeight P a p u0 n j * L i j|) =
      ∑ i, ∑ j, vertexWeight P a p u0 n i * vertexWeight P a p u0 n j * |K i j - L i j| := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_sub, abs_mul, abs_of_nonneg]
    exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  rw [← herr]
  exact energy_abs_sub_le _ _ _ hbox

/-- Native full-minimum L1 estimate against ANY reference vertex kernel,
including kernels with additional/missing edges. Primitive same-boundary error
is charged before optimization, over ALL original site pairs and labels. -/
theorem original_vertex_kernel_estimate
    (K : SiteIndex P a p u0 n → SiteIndex P a p u0 n → ℝ) :
    |minimumValue P a p u0 n b - vertexMinimum P a p u0 n b K| ≤
      ∑ i, ∑ j, vertexWeight P a p u0 n i * vertexWeight P a p u0 n j *
        |originalKernel P a p u0 n (U := U) i j - K i j| := by
  rw [← original_kernel_minimum P a p u0 n b]
  exact minimum_abs_sub_le _ _ _
    (vertex_profile_stability P a p u0 n b (originalKernel P a p u0 n (U := U)) K)
end Native

end SixBirdsQGGR.Continuum.C2NativeCutKernelStability
end
