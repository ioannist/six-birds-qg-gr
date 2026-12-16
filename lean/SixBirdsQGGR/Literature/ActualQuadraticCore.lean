import SixBirdsQGGR.Literature.ActualGaussianCore

/-! Actual finite-mode quadratic on the SAME unrestricted occupation core.
No U, convergence, CCR, graph-preservation or norm estimate is an input.
SOURCE ONLY: ROOT owns compilation and qualification.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators

namespace SixBirdsQGGR.Literature.ActualQuadraticCore
open ActualGaussianCore

variable (ι : Type*) [Fintype ι] [DecidableEq ι]
abbrev JointOcc := Occ ι × Occ ι

def degree (p : JointOcc ι) : ℕ := weight ι p.1 + weight ι p.2

/-- Equivalent to support containment; no occupation cap in the carrier. -/
def DegreeLE (n : ℕ) (x : JointCore ι) : Prop :=
  ∀ p, n < degree ι p → x p = 0

def entry (a : Bool) (i : ι) (p : JointOcc ι) : ℕ :=
  if a then p.1 i else p.2 i

def up (a : Bool) (i : ι) (p : JointOcc ι) : JointOcc ι :=
  if a then (p.1 + unit ι i,p.2) else (p.1,p.2 + unit ι i)

def down (a : Bool) (i : ι) (p : JointOcc ι) : JointOcc ι :=
  if a then (p.1 - unit ι i,p.2) else (p.1,p.2 - unit ι i)

theorem down_up (a : Bool) (i : ι) (p : JointOcc ι) :
    down ι a i (up ι a i p) = p := by
  cases a <;> simp (config := {congrConsts := false}) only [up,down,Bool.false_eq_true,if_false,if_true]
  · rw [add_unit_sub_unit]
  · rw [add_unit_sub_unit]

theorem up_down (a : Bool) (i : ι) (p : JointOcc ι)
    (hp : entry ι a i p ≠ 0) : up ι a i (down ι a i p) = p := by
  cases a <;> simp (config := {congrConsts := false}) only [entry,Bool.false_eq_true,if_false,if_true] at hp
  · simp (config := {congrConsts := false}) only [up,down,Bool.false_eq_true,if_false]
    rw [sub_unit_add_unit ι p.2 i hp]
  · simp (config := {congrConsts := false}) only [up,down,if_true]
    rw [sub_unit_add_unit ι p.1 i hp]

theorem entry_up (a : Bool) (i : ι) (p : JointOcc ι) :
    entry ι a i (up ι a i p) = entry ι a i p + 1 := by
  cases a <;> simp (config := {congrConsts := false}) [entry,up,unit,Pi.add_apply]

theorem degree_up (a : Bool) (i : ι) (p : JointOcc ι) :
    degree ι (up ι a i p) = degree ι p + 1 := by
  cases a <;> simp (config := {congrConsts := false}) only [up,degree,Bool.false_eq_true,if_false,if_true]
  · rw [weight_add_unit]
    omega
  · rw [weight_add_unit]
    omega

theorem entry_le_degree (a : Bool) (i : ι) (p : JointOcc ι) :
    entry ι a i p ≤ degree ι p := by
  have h1 : p.1 i ≤ weight ι p.1 :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (p.1 j)) (Finset.mem_univ i)
  have h2 : p.2 i ≤ weight ι p.2 :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (p.2 j)) (Finset.mem_univ i)
  cases a <;> simp (config := {congrConsts := false}) only [entry,degree,Bool.false_eq_true,if_false,if_true] <;> omega

theorem up_injective (a : Bool) (i : ι) : Function.Injective (up ι a i) := by
  intro p q hpq
  have h := congrArg (down ι a i) hpq
  simpa (config := {congrConsts := false}) only [down_up] using h

private theorem root_zero : root 0 = 0 := by
  change (Real.sqrt ((0 : ℕ) : ℝ) : ℂ) = 0
  norm_num

theorem root_norm (n : ℕ) : ‖root n‖ = Real.sqrt (n : ℝ) := by
  change ‖(Real.sqrt (n : ℝ) : ℂ)‖ = Real.sqrt (n : ℝ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]

theorem root_index_ne_zero {n : ℕ} (h : root n ≠ 0) : n ≠ 0 := by
  intro hn
  apply h
  rw [hn,root_zero]

/-- Both canonical creations, with particle=true and antiparticle=false. -/
def raising (a : Bool) (i : ι) : JointCore ι →ₗ[ℂ] JointCore ι :=
  Finsupp.linearCombination ℂ (fun p =>
    root (entry ι a i p + 1) • Finsupp.single (up ι a i p) 1)

/-- The natural-subtraction boundary is killed by its actual zero root. -/
def lowering (a : Bool) (i : ι) : JointCore ι →ₗ[ℂ] JointCore ι :=
  Finsupp.linearCombination ℂ (fun p =>
    root (entry ι a i p) • Finsupp.single (down ι a i p) 1)

theorem raising_particle_eq (i : ι) : raising ι true i = ActualGaussianCore.raiseA ι i := rfl
theorem lowering_antiparticle_eq (i : ι) : lowering ι false i = ActualGaussianCore.lowerB ι i := rfl

theorem raising_single_coordinate (a : Bool) (i : ι) (p q : JointOcc ι) (z : ℂ) :
    raising ι a i (Finsupp.single p z) q =
      root (entry ι a i q) * (Finsupp.single p z) (down ι a i q) := by
  by_cases hq : q = up ι a i p
  · subst q
    simp (config := {congrConsts := false}) [raising,down_up,entry_up,mul_comm]
  · by_cases hz : entry ι a i q = 0
    · simp (config := {congrConsts := false}) [raising,Finsupp.single_apply,hq,Ne.symm hq,hz,root_zero]
    · have hp : p ≠ down ι a i q := by
        intro hp
        have hu := up_down ι a i q hz
        rw [← hp] at hu
        exact hq hu.symm
      simp (config := {congrConsts := false}) [raising,Finsupp.single_apply,hq,Ne.symm hq,hp,Ne.symm hp]

theorem lowering_single_coordinate (a : Bool) (i : ι) (p q : JointOcc ι) (z : ℂ) :
    lowering ι a i (Finsupp.single p z) q =
      root (entry ι a i q + 1) * (Finsupp.single p z) (up ι a i q) := by
  by_cases hp : p = up ι a i q
  · subst p
    simp (config := {congrConsts := false}) [lowering,down_up,entry_up,mul_comm]
  · by_cases hz : entry ι a i p = 0
    · simp (config := {congrConsts := false}) [lowering,Finsupp.single_apply,hp,Ne.symm hp,hz,root_zero]
    · have hq : down ι a i p ≠ q := by
        intro hq
        have hu := up_down ι a i p hz
        rw [hq] at hu
        exact hp hu.symm
      simp (config := {congrConsts := false}) [lowering,Finsupp.single_apply,hp,Ne.symm hp,hq,Ne.symm hq]

theorem raising_coordinate (a : Bool) (i : ι) (x : JointCore ι) (q : JointOcc ι) :
    raising ι a i x q = root (entry ι a i q) * x (down ι a i q) := by
  induction x using Finsupp.induction_linear with
  | zero => simp (config := {congrConsts := false})
  | add x y hx hy => simp (config := {congrConsts := false}) only [map_add,Finsupp.add_apply,hx,hy,mul_add]
  | single p z => exact raising_single_coordinate ι a i p q z

theorem lowering_coordinate (a : Bool) (i : ι) (x : JointCore ι) (q : JointOcc ι) :
    lowering ι a i x q = root (entry ι a i q + 1) * x (up ι a i q) := by
  induction x using Finsupp.induction_linear with
  | zero => simp (config := {congrConsts := false})
  | add x y hx hy => simp (config := {congrConsts := false}) only [map_add,Finsupp.add_apply,hx,hy,mul_add]
  | single p z => exact lowering_single_coordinate ι a i p q z

theorem degreeLE_of_ne {n : ℕ} {x : JointCore ι} (hx : DegreeLE ι n x)
    {q : JointOcc ι} (hq : x q ≠ 0) : degree ι q ≤ n := by
  by_contra h
  exact hq (hx q (Nat.lt_of_not_ge h))

theorem degreeLE_mono {n m : ℕ} (hnm : n ≤ m) {x : JointCore ι}
    (hx : DegreeLE ι n x) : DegreeLE ι m x := by
  intro q hq
  exact hx q (lt_of_le_of_lt hnm hq)

theorem raising_degree {n : ℕ} {x : JointCore ι} (hx : DegreeLE ι n x)
    (a : Bool) (i : ι) : DegreeLE ι (n+1) (raising ι a i x) := by
  intro q hq
  rw [raising_coordinate]
  by_cases hz : entry ι a i q = 0
  · simp (config := {congrConsts := false}) [hz,root_zero]
  · have hu := degree_up ι a i (down ι a i q)
    rw [up_down ι a i q hz] at hu
    have hd : n < degree ι (down ι a i q) := by omega
    rw [hx _ hd,mul_zero]

theorem lowering_degree {n : ℕ} {x : JointCore ι} (hx : DegreeLE ι n x)
    (a : Bool) (i : ι) : DegreeLE ι (n+1) (lowering ι a i x) := by
  intro q hq
  rw [lowering_coordinate]
  have hu := degree_up ι a i q
  have hd : n < degree ι (up ι a i q) := by omega
  rw [hx _ hd,mul_zero]

/-- Actual l2 norm identity on this general finite-mode joint core. -/
theorem inclusion_norm_square (x : JointCore ι) :
    ‖inclusion ι x‖^2 = ∑ q ∈ x.support, ‖x q‖^2 := by
  have hs : inclusion ι x = ∑ q ∈ x.support, lp.single 2 q (x q) := by
    apply lp.ext
    funext q
    simp (config := {congrConsts := false}) only [inclusion_apply,lp.coeFn_sum,Finset.sum_apply,lp.single_apply]
    simpa (config := {congrConsts := false}) only [Finset.sum_pi_single] using
      (show x q = (if q ∈ x.support then x q else 0) by
        by_cases h : q ∈ x.support
        · simp (config := {congrConsts := false}) [h]
        · simp (config := {congrConsts := false}) [h,Finsupp.notMem_support_iff.mp h])
  rw [hs]
  simpa (config := {congrConsts := false}) only [ENNReal.toReal_ofNat,Real.rpow_two] using
    lp.norm_sum_single (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
      (fun q : JointOcc ι => x q) x.support

/-- Reindex only nonzero output coordinates. No false global injectivity of
natural subtraction and no l1/cardinality estimate is used. -/
private theorem coordinate_injection_bound (x y : JointCore ι)
    (c : JointOcc ι → ℂ) (tau : JointOcc ι → JointOcc ι) (M : ℝ)
    (hM : 0 ≤ M) (hcoord : ∀ q, y q = c q * x (tau q))
    (hinj : Set.InjOn tau (y.support : Set (JointOcc ι)))
    (hc : ∀ q ∈ y.support, ‖c q‖ ≤ M) :
    ‖inclusion ι y‖ ≤ M * ‖inclusion ι x‖ := by
  have hsum : (∑ q ∈ y.support, ‖x (tau q)‖^2) ≤ ‖inclusion ι x‖^2 := by
    have hi : (∑ p ∈ y.support.image tau, ‖x p‖^2) =
        ∑ q ∈ y.support, ‖x (tau q)‖^2 :=
      Finset.sum_image (fun p hp q hq hpq => hinj hp hq hpq)
    rw [← hi]
    simpa (config := {congrConsts := false}) only [ENNReal.toReal_ofNat,Real.rpow_two,inclusion_apply] using
      lp.sum_rpow_le_norm_rpow
        (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
        (inclusion ι x) (y.support.image tau)
  have hsq : ‖inclusion ι y‖^2 ≤ M^2 * ‖inclusion ι x‖^2 := by
    rw [inclusion_norm_square]
    calc
      (∑ q ∈ y.support, ‖y q‖^2)
          ≤ ∑ q ∈ y.support, M^2 * ‖x (tau q)‖^2 := by
            apply Finset.sum_le_sum
            intro q hq
            rw [hcoord,norm_mul,mul_pow]
            exact mul_le_mul_of_nonneg_right
              ((sq_le_sq₀ (norm_nonneg _) hM).2 (hc q hq)) (sq_nonneg _)
      _ = M^2 * ∑ q ∈ y.support, ‖x (tau q)‖^2 := by rw [Finset.mul_sum]
      _ ≤ M^2 * ‖inclusion ι x‖^2 :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg M)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).1
  simpa (config := {congrConsts := false}) only [mul_pow] using hsq

theorem raising_norm {n : ℕ} {x : JointCore ι} (hx : DegreeLE ι n x)
    (a : Bool) (i : ι) :
    ‖inclusion ι (raising ι a i x)‖ ≤
      Real.sqrt ((n+1 : ℕ) : ℝ) * ‖inclusion ι x‖ := by
  let y := raising ι a i x
  have hentry : ∀ q ∈ y.support, entry ι a i q ≠ 0 := by
    intro q hq
    have hy : y q ≠ 0 := Finsupp.mem_support_iff.mp hq
    rw [show y q = root (entry ι a i q) * x (down ι a i q) from
      raising_coordinate ι a i x q] at hy
    exact root_index_ne_zero (mul_ne_zero_iff.mp hy).1
  apply coordinate_injection_bound ι x y (fun q => root (entry ι a i q))
    (down ι a i) (Real.sqrt ((n+1 : ℕ) : ℝ)) (Real.sqrt_nonneg _)
    (raising_coordinate ι a i x)
  · intro p hp q hq hpq
    have hu := congrArg (up ι a i) hpq
    simpa (config := {congrConsts := false}) only [up_down ι a i p (hentry p hp),up_down ι a i q (hentry q hq)] using hu
  · intro q hq
    rw [root_norm]
    apply Real.sqrt_le_sqrt
    have hd := degreeLE_of_ne ι (raising_degree ι hx a i)
      (Finsupp.mem_support_iff.mp hq)
    have he := entry_le_degree ι a i q
    exact_mod_cast (he.trans hd)

theorem lowering_norm {n : ℕ} {x : JointCore ι} (hx : DegreeLE ι n x)
    (a : Bool) (i : ι) :
    ‖inclusion ι (lowering ι a i x)‖ ≤
      Real.sqrt ((n+1 : ℕ) : ℝ) * ‖inclusion ι x‖ := by
  let y := lowering ι a i x
  apply coordinate_injection_bound ι x y (fun q => root (entry ι a i q + 1))
    (up ι a i) (Real.sqrt ((n+1 : ℕ) : ℝ)) (Real.sqrt_nonneg _)
    (lowering_coordinate ι a i x)
  · exact fun p _ q _ hpq => up_injective ι a i hpq
  · intro q hq
    rw [root_norm]
    apply Real.sqrt_le_sqrt
    have hy : y q ≠ 0 := Finsupp.mem_support_iff.mp hq
    rw [show y q = root (entry ι a i q + 1) * x (up ι a i q) from
      lowering_coordinate ι a i x q] at hy
    have hd := degreeLE_of_ne ι hx (mul_ne_zero_iff.mp hy).2
    have hu := degree_up ι a i q
    have he := entry_le_degree ι a i q
    have hn : entry ι a i q + 1 ≤ n+1 := by omega
    exact_mod_cast hn

def ladder (create particle : Bool) (i : ι) : JointCore ι →ₗ[ℂ] JointCore ι :=
  if create then raising ι particle i else lowering ι particle i

def rawLadder (create particle : Bool) (i : ι) (x : JointRaw ι) (q : JointOcc ι) : ℂ :=
  if create then root (entry ι particle i q) * x (down ι particle i q)
  else root (entry ι particle i q + 1) * x (up ι particle i q)

theorem ladder_coordinate (c a : Bool) (i : ι) (x : JointCore ι) (q : JointOcc ι) :
    ladder ι c a i x q = rawLadder ι c a i (fun p => x p) q := by
  cases c <;> simp (config := {congrConsts := false}) only [ladder,rawLadder,Bool.false_eq_true,if_false,if_true]
  · exact lowering_coordinate ι a i x q
  · exact raising_coordinate ι a i x q

theorem ladder_degree {n : ℕ} {x : JointCore ι} (hx : DegreeLE ι n x)
    (c a : Bool) (i : ι) : DegreeLE ι (n+1) (ladder ι c a i x) := by
  cases c <;> simp (config := {congrConsts := false}) only [ladder,Bool.false_eq_true,if_false,if_true]
  · exact lowering_degree ι hx a i
  · exact raising_degree ι hx a i

theorem ladder_norm {n : ℕ} {x : JointCore ι} (hx : DegreeLE ι n x)
    (c a : Bool) (i : ι) : ‖inclusion ι (ladder ι c a i x)‖ ≤
      Real.sqrt ((n+1 : ℕ) : ℝ) * ‖inclusion ι x‖ := by
  cases c <;> simp (config := {congrConsts := false}) only [ladder,Bool.false_eq_true,if_false,if_true]
  · exact lowering_norm ι hx a i
  · exact raising_norm ι hx a i

def quadraticMonomial (c a : Bool) (i : ι) (d b : Bool) (j : ι) :
    JointCore ι →ₗ[ℂ] JointCore ι := (ladder ι c a i).comp (ladder ι d b j)

theorem quadraticMonomial_coordinate (c a : Bool) (i : ι) (d b : Bool) (j : ι)
    (x : JointCore ι) (q : JointOcc ι) :
    quadraticMonomial ι c a i d b j x q =
      rawLadder ι c a i (rawLadder ι d b j (fun p => x p)) q := by
  change ladder ι c a i (ladder ι d b j x) q = _
  rw [ladder_coordinate]
  have he : (fun p => ladder ι d b j x p) = rawLadder ι d b j (fun p => x p) := by
    funext p
    exact ladder_coordinate ι d b j x p
  rw [he]

theorem quadraticMonomial_degree {n : ℕ} {x : JointCore ι} (hx : DegreeLE ι n x)
    (c a : Bool) (i : ι) (d b : Bool) (j : ι) :
    DegreeLE ι (n+2) (quadraticMonomial ι c a i d b j x) := by
  simpa (config := {congrConsts := false}) only [quadraticMonomial,LinearMap.comp_apply,Nat.add_assoc] using
    ladder_degree ι (ladder_degree ι hx d b j) c a i

theorem quadraticMonomial_norm {n : ℕ} {x : JointCore ι} (hx : DegreeLE ι n x)
    (c a : Bool) (i : ι) (d b : Bool) (j : ι) :
    ‖inclusion ι (quadraticMonomial ι c a i d b j x)‖ ≤
      ((n+2 : ℕ) : ℝ) * ‖inclusion ι x‖ := by
  have h1 := ladder_norm ι hx d b j
  have h2 := ladder_norm ι (ladder_degree ι hx d b j) c a i
  have hs : Real.sqrt ((n+1 : ℕ) : ℝ) ≤ Real.sqrt ((n+2 : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ (n+1))
  have hp : Real.sqrt ((n+2 : ℕ) : ℝ) * Real.sqrt ((n+1 : ℕ) : ℝ) ≤
      ((n+2 : ℕ) : ℝ) := by
    calc
      _ ≤ Real.sqrt ((n+2 : ℕ) : ℝ) * Real.sqrt ((n+2 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt (by positivity)
  change ‖inclusion ι (ladder ι c a i (ladder ι d b j x))‖ ≤ _
  calc
    _ ≤ Real.sqrt ((n+2 : ℕ) : ℝ) * ‖inclusion ι (ladder ι d b j x)‖ := by
      simpa (config := {congrConsts := false}) only [Nat.add_assoc] using h2
    _ ≤ Real.sqrt ((n+2 : ℕ) : ℝ) *
          (Real.sqrt ((n+1 : ℕ) : ℝ) * ‖inclusion ι x‖) :=
      mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    _ = (Real.sqrt ((n+2 : ℕ) : ℝ) * Real.sqrt ((n+1 : ℕ) : ℝ)) *
          ‖inclusion ι x‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hp (norm_nonneg _)

inductive Kind | numberA | numberB | pairCreate | pairAnnihilate
  deriving DecidableEq, Fintype

abbrev Alphabet := Option (Kind × ι × ι)

def monomial : Alphabet ι → (JointCore ι →ₗ[ℂ] JointCore ι)
  | none => LinearMap.id
  | some (.numberA,i,j) => quadraticMonomial ι true true i false true j
  | some (.numberB,i,j) => quadraticMonomial ι true false i false false j
  | some (.pairCreate,i,j) => quadraticMonomial ι true true i true false j
  | some (.pairAnnihilate,i,j) => quadraticMonomial ι false false j false true i

def coefficient (A B C : ι → ι → ℂ) (nu : ℝ) : Alphabet ι → ℂ
  | none => (nu : ℂ)
  | some (.numberA,i,j) => A i j
  | some (.numberB,i,j) => B i j
  | some (.pairCreate,i,j) => C i j
  | some (.pairAnnihilate,i,j) => star (C i j)

/-- The literal fixed finite monomial alphabet, including BOTH pair terms. -/
def Hcore (A B C : ι → ι → ℂ) (nu : ℝ) : JointCore ι →ₗ[ℂ] JointCore ι :=
  ∑ e : Alphabet ι, coefficient ι A B C nu e • monomial ι e

/-- Explicit finite scalar coefficient budget; independent of occupation. -/
def coefficientBudget (A B C : ι → ι → ℂ) (nu : ℝ) : ℝ :=
  ∑ e : Alphabet ι, ‖coefficient ι A B C nu e‖

def rawMonomial : Alphabet ι → JointRaw ι → JointRaw ι
  | none => id
  | some (.numberA,i,j) => fun x => rawLadder ι true true i (rawLadder ι false true j x)
  | some (.numberB,i,j) => fun x => rawLadder ι true false i (rawLadder ι false false j x)
  | some (.pairCreate,i,j) => fun x => rawLadder ι true true i (rawLadder ι true false j x)
  | some (.pairAnnihilate,i,j) => fun x => rawLadder ι false false j (rawLadder ι false true i x)

theorem monomial_coordinate (e : Alphabet ι) (x : JointCore ι) (q : JointOcc ι) :
    monomial ι e x q = rawMonomial ι e (fun p => x p) q := by
  cases e with
  | none => rfl
  | some e =>
    rcases e with ⟨k,i,j⟩
    cases k <;> exact quadraticMonomial_coordinate ι _ _ _ _ _ _ x q

/-- All joint inputs/all outputs, with every natural-subtraction boundary
resolved by the actual ladder coordinates above. -/
theorem Hcore_coordinate (A B C : ι → ι → ℂ) (nu : ℝ)
    (x : JointCore ι) (q : JointOcc ι) :
    Hcore ι A B C nu x q = ∑ e : Alphabet ι,
      coefficient ι A B C nu e * rawMonomial ι e (fun p => x p) q := by
  simp (config := {congrConsts := false}) only [Hcore,LinearMap.sum_apply,LinearMap.smul_apply,
    Finsupp.finset_sum_apply,Finsupp.smul_apply,smul_eq_mul,monomial_coordinate]

theorem monomial_degree {n : ℕ} {x : JointCore ι} (hx : DegreeLE ι n x)
    (e : Alphabet ι) : DegreeLE ι (n+2) (monomial ι e x) := by
  cases e with
  | none => exact degreeLE_mono ι (by omega) hx
  | some e =>
    rcases e with ⟨k,i,j⟩
    cases k <;> exact quadraticMonomial_degree ι hx _ _ _ _ _ _

theorem monomial_norm {n : ℕ} {x : JointCore ι} (hx : DegreeLE ι n x)
    (e : Alphabet ι) : ‖inclusion ι (monomial ι e x)‖ ≤
      ((n+2 : ℕ) : ℝ) * ‖inclusion ι x‖ := by
  cases e with
  | none =>
    change ‖inclusion ι x‖ ≤ ((n+2 : ℕ) : ℝ) * ‖inclusion ι x‖
    have hn : (1 : ℝ) ≤ ((n+2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n+2 by omega)
    simpa (config := {congrConsts := false}) only [one_mul] using mul_le_mul_of_nonneg_right hn (norm_nonneg (inclusion ι x))
  | some e =>
    rcases e with ⟨k,i,j⟩
    cases k <;> exact quadraticMonomial_norm ι hx _ _ _ _ _ _

theorem Hcore_degreeBand (A B C : ι → ι → ℂ) (nu : ℝ)
    {n : ℕ} {x : JointCore ι} (hx : DegreeLE ι n x) :
    DegreeLE ι (n+2) (Hcore ι A B C nu x) := by
  intro q hq
  rw [Hcore_coordinate]
  apply Finset.sum_eq_zero
  intro e _
  have hz := monomial_degree ι hx e q hq
  rw [monomial_coordinate] at hz
  rw [hz,mul_zero]

/-- Actual Hilbert estimate, linear in the occupation degree. The constant
budget is finite before n is chosen; this retains a common Dyson radius. -/
theorem Hcore_norm_on_degree (A B C : ι → ι → ℂ) (nu : ℝ)
    {n : ℕ} {x : JointCore ι} (hx : DegreeLE ι n x) :
    ‖inclusion ι (Hcore ι A B C nu x)‖ ≤
      coefficientBudget ι A B C nu * ((n+2 : ℕ) : ℝ) * ‖inclusion ι x‖ := by
  simp (config := {congrConsts := false}) only [Hcore,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  calc
    ‖∑ e : Alphabet ι, coefficient ι A B C nu e • inclusion ι (monomial ι e x)‖
        ≤ ∑ e : Alphabet ι, ‖coefficient ι A B C nu e • inclusion ι (monomial ι e x)‖ :=
          norm_sum_le _ _
    _ = ∑ e : Alphabet ι, ‖coefficient ι A B C nu e‖ * ‖inclusion ι (monomial ι e x)‖ := by
      simp (config := {congrConsts := false}) only [norm_smul]
    _ ≤ ∑ e : Alphabet ι, ‖coefficient ι A B C nu e‖ *
          (((n+2 : ℕ) : ℝ) * ‖inclusion ι x‖) := by
      apply Finset.sum_le_sum
      intro e _
      exact mul_le_mul_of_nonneg_left (monomial_norm ι hx e) (norm_nonneg _)
    _ = _ := by
      rw [← Finset.sum_mul]
      simp (config := {congrConsts := false}) only [coefficientBudget]
      ring

end SixBirdsQGGR.Literature.ActualQuadraticCore
end
