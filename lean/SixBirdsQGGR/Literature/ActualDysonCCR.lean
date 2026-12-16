import SixBirdsQGGR.Literature.ActualQuadraticCore
import SixBirdsQGGR.Literature.ActualDysonEvolution

/- Assembled from archived-development-record -/
/-! Literal canonical quadratic commutators on the unrestricted JointCore.
SOURCE ONLY: ROOT alone compiles. No CCR, Hermiticity, propagator, occupation
cap or graph-regularity premise is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators

namespace SixBirdsQGGR.Literature.ActualDysonCCR.CanonicalCommutator
open ActualGaussianCore ActualQuadraticCore

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

private theorem root_zero : root 0 = 0 := by
  change (Real.sqrt ((0 : ℕ) : ℝ) : ℂ) = 0
  norm_num

private theorem root_mul_self (n : ℕ) : root n * root n = (n : ℂ) := by
  simpa (config := {congrConsts := false}) only [pow_two] using ActualOccupationWickReturn.root_sq n

private theorem entry_down (a : Bool) (i : ι) (p : JointOcc ι) :
    entry ι a i (down ι a i p) = entry ι a i p - 1 := by
  cases a <;> simp (config := {congrConsts := false}) [entry,down,ActualGaussianCore.unit,Pi.sub_apply]

private theorem entry_up_other {a b : Bool} {i j : ι}
    (h : (a,i) ≠ (b,j)) (p : JointOcc ι) :
    entry ι a i (up ι b j p) = entry ι a i p := by
  by_cases hab : a = b
  · subst b
    have hij : i ≠ j := by intro hij; exact h (by simp (config := {congrConsts := false}) [hij])
    cases a <;> simp (config := {congrConsts := false}) [entry,up,ActualGaussianCore.unit,Pi.add_apply,hij,Ne.symm hij]
  · cases a <;> cases b <;> simp_all (config := {congrConsts := false}) [entry,up]

private theorem entry_down_other {a b : Bool} {i j : ι}
    (h : (a,i) ≠ (b,j)) (p : JointOcc ι) :
    entry ι a i (down ι b j p) = entry ι a i p := by
  by_cases hab : a = b
  · subst b
    have hij : i ≠ j := by intro hij; exact h (by simp (config := {congrConsts := false}) [hij])
    cases a <;> simp (config := {congrConsts := false}) [entry,down,ActualGaussianCore.unit,Pi.sub_apply,hij,Ne.symm hij]
  · cases a <;> cases b <;> simp_all (config := {congrConsts := false}) [entry,down]

private theorem up_up (a b : Bool) (i j : ι) (p : JointOcc ι) :
    up ι a i (up ι b j p) = up ι b j (up ι a i p) := by
  cases a <;> cases b <;>
    simp (config := {congrConsts := false}) only [up,Bool.false_eq_true,if_false,if_true] <;>
    ext k <;> simp (config := {congrConsts := false}) [Pi.add_apply,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem down_down (a b : Bool) (i j : ι) (p : JointOcc ι) :
    down ι a i (down ι b j p) = down ι b j (down ι a i p) := by
  cases a <;> cases b <;>
    simp (config := {congrConsts := false}) only [down,Bool.false_eq_true,if_false,if_true] <;>
    ext k <;> simp (config := {congrConsts := false}) [Pi.sub_apply,Nat.sub_sub,Nat.add_comm]

private theorem occ_up_down_other (p : Occ ι) {i j : ι} (hij : i ≠ j) :
    (p - unit ι j) + unit ι i = (p + unit ι i) - unit ι j := by
  funext k
  by_cases hki : k = i
  · subst k
    simp (config := {congrConsts := false}) [ActualGaussianCore.unit,Pi.add_apply,Pi.sub_apply,hij,Ne.symm hij]
  · by_cases hkj : k = j
    · subst k
      simp (config := {congrConsts := false}) [ActualGaussianCore.unit,Pi.add_apply,Pi.sub_apply,hij,Ne.symm hij]
    · simp (config := {congrConsts := false}) [ActualGaussianCore.unit,Pi.add_apply,Pi.sub_apply,
        hki,Ne.symm hki,hkj,Ne.symm hkj]

private theorem up_down_other {a b : Bool} {i j : ι}
    (h : (a,i) ≠ (b,j)) (p : JointOcc ι) :
    up ι a i (down ι b j p) = down ι b j (up ι a i p) := by
  by_cases hab : a = b
  · subst b
    have hij : i ≠ j := by intro hij; exact h (by simp (config := {congrConsts := false}) [hij])
    cases a <;>
      simp (config := {congrConsts := false}) only [up,down,Bool.false_eq_true,if_false,if_true] <;>
      simp (config := {congrConsts := false}) only [occ_up_down_other ι _ hij]
  · cases a <;> cases b <;> simp_all (config := {congrConsts := false}) [up,down]

/-- The actual same-mode zero-boundary calculation. At occupation zero the
backward term vanishes by root 0=0, rather than an illegal subtraction inverse. -/
theorem lowering_raising_same (a : Bool) (i : ι) (x : JointCore ι) :
    lowering ι a i (raising ι a i x) = raising ι a i (lowering ι a i x) + x := by
  ext q
  simp (config := {congrConsts := false}) only [lowering_coordinate,raising_coordinate,Finsupp.add_apply,entry_up,down_up]
  by_cases hz : entry ι a i q = 0
  · simp (config := {congrConsts := false}) only [hz,root_zero,zero_mul,zero_add]
    rw [← mul_assoc,root_mul_self]
    norm_num
  · have hd : entry ι a i (down ι a i q) + 1 = entry ι a i q := by
      rw [entry_down]
      exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hz)
    rw [hd,up_down ι a i q hz,← mul_assoc,root_mul_self,← mul_assoc,root_mul_self]
    push_cast
    ring

theorem lowering_raising_other {a b : Bool} {i j : ι}
    (h : (a,i) ≠ (b,j)) (x : JointCore ι) :
    lowering ι a i (raising ι b j x) = raising ι b j (lowering ι a i x) := by
  ext q
  simp (config := {congrConsts := false}) only [lowering_coordinate,raising_coordinate,
    entry_up_other ι (Ne.symm h),entry_down_other ι h,up_down_other ι h]
  ring

theorem lowering_lowering (a b : Bool) (i j : ι) (x : JointCore ι) :
    lowering ι a i (lowering ι b j x) = lowering ι b j (lowering ι a i x) := by
  by_cases h : (a,i) = (b,j)
  · have hab : a = b := congrArg Prod.fst h
    have hij : i = j := congrArg Prod.snd h
    subst b; subst j; rfl
  · ext q
    simp (config := {congrConsts := false}) only [lowering_coordinate,entry_up_other ι h,entry_up_other ι (Ne.symm h),up_up]
    ring

theorem raising_raising (a b : Bool) (i j : ι) (x : JointCore ι) :
    raising ι a i (raising ι b j x) = raising ι b j (raising ι a i x) := by
  by_cases h : (a,i) = (b,j)
  · have hab : a = b := congrArg Prod.fst h
    have hij : i = j := congrArg Prod.snd h
    subst b; subst j; rfl
  · ext q
    simp (config := {congrConsts := false}) only [raising_coordinate,entry_down_other ι h,entry_down_other ι (Ne.symm h),down_down]
    ring

abbrev End := JointCore ι →ₗ[ℂ] JointCore ι

def bracket (L R : End ι) : End ι := L.comp R - R.comp L

private theorem bracket_comp (L P Q : End ι) :
    bracket ι L (P.comp Q) = (bracket ι L P).comp Q + P.comp (bracket ι L Q) := by
  apply LinearMap.ext
  intro x
  apply Finsupp.ext
  intro q
  simp (config := {congrConsts := false}) only [bracket,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,
    map_sub,Finsupp.sub_apply,Finsupp.add_apply]
  ring

private theorem bracket_antisymm (L R : End ι) : bracket ι L R = -bracket ι R L := by
  apply LinearMap.ext
  intro x
  apply Finsupp.ext
  intro q
  simp (config := {congrConsts := false}) only [bracket,LinearMap.sub_apply,LinearMap.neg_apply,Finsupp.sub_apply,Finsupp.neg_apply]
  ring

private theorem lowering_raising_bracket (a b : Bool) (i j : ι) :
    bracket ι (lowering ι a i) (raising ι b j) =
      if (a,i) = (b,j) then LinearMap.id else 0 := by
  by_cases h : (a,i) = (b,j)
  · have hab : a = b := congrArg Prod.fst h
    have hij : i = j := congrArg Prod.snd h
    subst b; subst j
    rw [if_pos rfl]
    apply LinearMap.ext
    intro x
    change lowering ι a i (raising ι a i x) - raising ι a i (lowering ι a i x) = x
    rw [lowering_raising_same]
    abel
  · apply LinearMap.ext
    intro x
    change lowering ι a i (raising ι b j x) - raising ι b j (lowering ι a i x) = (if (a,i)=(b,j) then LinearMap.id else 0) x
    rw [if_neg h,LinearMap.zero_apply,lowering_raising_other ι h,sub_self]

private theorem raising_lowering_bracket (a b : Bool) (i j : ι) :
    bracket ι (raising ι a i) (lowering ι b j) =
      if (a,i) = (b,j) then -LinearMap.id else 0 := by
  rw [bracket_antisymm,lowering_raising_bracket]
  by_cases h : (a,i) = (b,j)
  · simp (config := {congrConsts := false}) only [if_pos h.symm,if_pos h]
  · rw [if_neg (Ne.symm h),if_neg h]
    apply LinearMap.ext
    intro x
    apply Finsupp.ext
    intro q
    change -(0 : ℂ) = 0
    norm_num

private theorem lowering_lowering_bracket (a b : Bool) (i j : ι) :
    bracket ι (lowering ι a i) (lowering ι b j) = 0 := by
  apply LinearMap.ext
  intro x
  change lowering ι a i (lowering ι b j x) - lowering ι b j (lowering ι a i x) = 0
  rw [lowering_lowering,sub_self]

private theorem raising_raising_bracket (a b : Bool) (i j : ι) :
    bracket ι (raising ι a i) (raising ι b j) = 0 := by
  apply LinearMap.ext
  intro x
  change raising ι a i (raising ι b j x) - raising ι b j (raising ι a i x) = 0
  rw [raising_raising,sub_self]

private theorem bracket_id (L : End ι) : bracket ι L LinearMap.id = 0 := by
  apply LinearMap.ext
  intro x
  simp (config := {congrConsts := false}) [bracket]

private theorem loweringA_monomial_bracket (i : ι) (e : Alphabet ι) :
    bracket ι (lowering ι true i) (monomial ι e) =
      match e with
      | none => 0
      | some (.numberA,j,k) => if i=j then lowering ι true k else 0
      | some (.numberB,_,_) => 0
      | some (.pairCreate,j,k) => if i=j then raising ι false k else 0
      | some (.pairAnnihilate,_,_) => 0 := by
  cases e with
  | none => exact bracket_id ι _
  | some e =>
    rcases e with ⟨kind,j,k⟩
    cases kind
    · change bracket ι (lowering ι true i)
        ((raising ι true j).comp (lowering ι true k)) =
        if i=j then lowering ι true k else 0
      simp (config := {congrConsts := false}) only [bracket_comp,lowering_raising_bracket,lowering_lowering_bracket,
      Prod.mk.injEq,true_and,false_and,Bool.true_eq_false_eq_False,Bool.false_eq_true_eq_False] <;> by_cases hij : i=j <;> simp (config := {congrConsts := false}) [hij]
    · change bracket ι (lowering ι true i)
        ((raising ι false j).comp (lowering ι false k)) = 0
      simp (config := {congrConsts := false}) only [bracket_comp,lowering_raising_bracket,lowering_lowering_bracket,
      Prod.mk.injEq,true_and,false_and,Bool.true_eq_false_eq_False,Bool.false_eq_true_eq_False] <;> by_cases hij : i=j <;> simp (config := {congrConsts := false}) [hij]
    · change bracket ι (lowering ι true i)
        ((raising ι true j).comp (raising ι false k)) =
        if i=j then raising ι false k else 0
      simp (config := {congrConsts := false}) only [bracket_comp,lowering_raising_bracket,lowering_lowering_bracket,
      Prod.mk.injEq,true_and,false_and,Bool.true_eq_false_eq_False,Bool.false_eq_true_eq_False] <;> by_cases hij : i=j <;> simp (config := {congrConsts := false}) [hij]
    · change bracket ι (lowering ι true i)
        ((lowering ι false k).comp (lowering ι true j)) = 0
      simp (config := {congrConsts := false}) only [bracket_comp,lowering_raising_bracket,lowering_lowering_bracket,
      Prod.mk.injEq,true_and,false_and,Bool.true_eq_false_eq_False,Bool.false_eq_true_eq_False] <;> by_cases hij : i=j <;> simp (config := {congrConsts := false}) [hij]

private theorem raisingB_monomial_bracket (i : ι) (e : Alphabet ι) :
    bracket ι (raising ι false i) (monomial ι e) =
      match e with
      | none => 0
      | some (.numberA,_,_) => 0
      | some (.numberB,j,k) => if i=k then -raising ι false j else 0
      | some (.pairCreate,_,_) => 0
      | some (.pairAnnihilate,j,k) => if i=k then -lowering ι true j else 0 := by
  cases e with
  | none => exact bracket_id ι _
  | some e =>
    rcases e with ⟨kind,j,k⟩
    cases kind
    · change bracket ι (raising ι false i)
        ((raising ι true j).comp (lowering ι true k)) = 0
      simp (config := {congrConsts := false}) only [bracket_comp,raising_lowering_bracket,raising_raising_bracket,
      Prod.mk.injEq,true_and,false_and,Bool.true_eq_false_eq_False,Bool.false_eq_true_eq_False] <;> by_cases hik : i=k <;> simp (config := {congrConsts := false}) [hik]
    · change bracket ι (raising ι false i)
        ((raising ι false j).comp (lowering ι false k)) =
        if i=k then -raising ι false j else 0
      simp (config := {congrConsts := false}) only [bracket_comp,raising_lowering_bracket,raising_raising_bracket,
      Prod.mk.injEq,true_and,false_and,Bool.true_eq_false_eq_False,Bool.false_eq_true_eq_False] <;> by_cases hik : i=k <;> simp (config := {congrConsts := false}) [hik]
    · change bracket ι (raising ι false i)
        ((raising ι true j).comp (raising ι false k)) = 0
      simp (config := {congrConsts := false}) only [bracket_comp,raising_lowering_bracket,raising_raising_bracket,
      Prod.mk.injEq,true_and,false_and,Bool.true_eq_false_eq_False,Bool.false_eq_true_eq_False] <;> by_cases hik : i=k <;> simp (config := {congrConsts := false}) [hik]
    · change bracket ι (raising ι false i)
        ((lowering ι false k).comp (lowering ι true j)) =
        if i=k then -lowering ι true j else 0
      simp (config := {congrConsts := false}) only [bracket_comp,raising_lowering_bracket,raising_raising_bracket,
      Prod.mk.injEq,true_and,false_and,Bool.true_eq_false_eq_False,Bool.false_eq_true_eq_False] <;> by_cases hik : i=k <;> simp (config := {congrConsts := false}) [hik]

private def kindEquiv : Kind ≃ Fin 4 where
  toFun
    | .numberA => 0
    | .numberB => 1
    | .pairCreate => 2
    | .pairAnnihilate => 3
  invFun k := if k=0 then .numberA else if k=1 then .numberB else
    if k=2 then .pairCreate else .pairAnnihilate
  left_inv k := by cases k <;> decide
  right_inv k := by fin_cases k <;> decide

private theorem sum_kind {V : Type*} [AddCommMonoid V] (f : Kind → V) :
    ∑ k, f k = f .numberA + f .numberB + f .pairCreate + f .pairAnnihilate := by
  rw [Fintype.sum_equiv kindEquiv f (fun k => f (kindEquiv.symm k)) (by intro k; simp)]
  simp (config := {congrConsts := false}) [Fin.sum_univ_succ,kindEquiv,add_assoc]

private theorem bracket_Hcore (L : End ι) (A B C : ι → ι → ℂ) (nu : ℝ) :
    bracket ι L (Hcore ι A B C nu) =
      ∑ e : Alphabet ι, coefficient ι A B C nu e • bracket ι L (monomial ι e) := by
  apply LinearMap.ext
  intro x
  apply Finsupp.ext
  intro q
  simp (config := {congrConsts := false}) only [bracket,Hcore,LinearMap.sub_apply,LinearMap.comp_apply,
    LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
    Finsupp.finset_sum_apply,Finsupp.smul_apply,Finsupp.sub_apply,
    Finset.sum_sub_distrib,smul_eq_mul,mul_sub]

private theorem loweringA_Hcore_bracket (A B C : ι → ι → ℂ) (nu : ℝ) (i : ι) :
    bracket ι (lowering ι true i) (Hcore ι A B C nu) =
      (∑ j, A i j • lowering ι true j) + (∑ j, C i j • raising ι false j) := by
  have hNA : ∀ j k, coefficient ι A B C nu (some (.numberA,j,k)) = A j k := fun _ _ => rfl
  have hPC : ∀ j k, coefficient ι A B C nu (some (.pairCreate,j,k)) = C j k := fun _ _ => rfl
  rw [bracket_Hcore,Fintype.sum_option]
  simp (config := {congrConsts := false}) only [loweringA_monomial_bracket,smul_zero,zero_add]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [sum_kind]
  simp (config := {congrConsts := false}) [hNA,hPC,smul_ite,Finset.sum_ite_irrel,eq_comm]

private theorem raisingB_Hcore_bracket (A B C : ι → ι → ℂ) (nu : ℝ) (i : ι) :
    bracket ι (raising ι false i) (Hcore ι A B C nu) =
      -(∑ j, star (C j i) • lowering ι true j) - (∑ j, B j i • raising ι false j) := by
  have hNB : ∀ j k, coefficient ι A B C nu (some (.numberB,j,k)) = B j k := fun _ _ => rfl
  have hPA : ∀ j k, coefficient ι A B C nu (some (.pairAnnihilate,j,k)) = star (C j k) := fun _ _ => rfl
  rw [bracket_Hcore,Fintype.sum_option]
  simp (config := {congrConsts := false}) only [raisingB_monomial_bracket,smul_zero,zero_add]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [sum_kind]
  simp (config := {congrConsts := false}) only [hNB,hPA,Finset.sum_const_zero,zero_add,add_zero,smul_ite,smul_zero,
    Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true,neg_one_smul,
    smul_neg,Finset.sum_neg_distrib]
  apply LinearMap.ext
  intro x
  apply Finsupp.ext
  intro q
  simp (config := {congrConsts := false}) only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.neg_apply,
    LinearMap.sum_apply,LinearMap.smul_apply,Finsupp.add_apply,Finsupp.sub_apply,
    Finsupp.neg_apply,Finsupp.finset_sum_apply,Finsupp.smul_apply,smul_eq_mul,
    neg_one_smul,mul_neg,neg_mul,Finset.sum_neg_distrib] <;> ring

/-- Literal particle annihilator commutator. All finite core inputs and
arbitrary complex A/B/C; no Hermiticity or CCR input. -/
theorem loweringA_Hcore_commutator (A B C : ι → ι → ℂ) (nu : ℝ)
    (i : ι) (x : JointCore ι) :
    lowering ι true i (Hcore ι A B C nu x) -
        Hcore ι A B C nu (lowering ι true i x) =
      (∑ j, A i j • lowering ι true j x) + (∑ j, C i j • raising ι false j x) := by
  have h := congrArg (fun L : End ι => L x) (loweringA_Hcore_bracket ι A B C nu i)
  simpa (config := {congrConsts := false}) only [bracket,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.add_apply,
    LinearMap.sum_apply,LinearMap.smul_apply] using h

/-- Literal antiparticle creator commutator. The transposed B index and
conjugated pair index are derived, not hypotheses. -/
theorem raisingB_Hcore_commutator (A B C : ι → ι → ℂ) (nu : ℝ)
    (i : ι) (x : JointCore ι) :
    raising ι false i (Hcore ι A B C nu x) -
        Hcore ι A B C nu (raising ι false i x) =
      -(∑ j, star (C j i) • lowering ι true j x) -
        (∑ j, B j i • raising ι false j x) := by
  have h := congrArg (fun L : End ι => L x) (raisingB_Hcore_bracket ι A B C nu i)
  simpa (config := {congrConsts := false}) only [bracket,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.neg_apply,
    LinearMap.sum_apply,LinearMap.smul_apply] using h

end SixBirdsQGGR.Literature.ActualDysonCCR.CanonicalCommutator
end

/- Assembled from archived-development-record -/
/-! P6363 SOURCE CANDIDATE; ROOT alone compiles.
Actual ladder graph/derivative regularity for the constructed P6357 curve.
The ladder is never treated as a bounded Hilbert-space operator.
This packet imports the eventual canonical P6357 module, not a second U.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Topology
open Set MeasureTheory

namespace SixBirdsQGGR.Literature.ActualDysonCCR
open ActualGaussianCore ActualQuadraticCore ActualDysonEvolution

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

private theorem sqrt_nat_le_succ (n : ℕ) :
    Real.sqrt (n : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · push_cast
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith [sq_nonneg (n : ℝ)]

theorem ladderTerm_bound (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    {H T t : ℝ} (hH : 0 ≤ H)
    (hc : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H) (ht : t ∈ Icc 0 T)
    {n : ℕ} {x : JointCore ι} (hx : DegreeLE ι n x)
    (create particle : Bool) (i : ι) (k : ℕ) :
    ‖inclusion ι (ladder ι create particle i (dysonTerm ι c g hbar k t x))‖ ≤
      ((n+2*k+2 : ℕ) : ℝ) *
        orderMajorant n (radiusParameter ι g hbar H T) ‖inclusion ι x‖ k := by
  have hl := ladder_norm ι (dysonTerm_degree ι c g hbar k t hx) create particle i
  have hd := dysonTerm_binomial_bound ι c g hbar k hH hc ht hx
  have hs := sqrt_nat_le_succ (n+2*k+1)
  calc
    _ ≤ Real.sqrt ((n+2*k+1 : ℕ) : ℝ) *
          ‖inclusion ι (dysonTerm ι c g hbar k t x)‖ := hl
    _ ≤ ((n+2*k+2 : ℕ) : ℝ) *
          ‖inclusion ι (dysonTerm ι c g hbar k t x)‖ := by
      exact mul_le_mul_of_nonneg_right (by simpa (config := {congrConsts := false}) only [Nat.add_assoc] using hs) (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)

theorem ladder_terms_summable (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    {H T t : ℝ} (hH : 0 ≤ H)
    (hc : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H) (ht : t ∈ Icc 0 T)
    (hq : radiusParameter ι g hbar H T < 1) (x : JointCore ι)
    (create particle : Bool) (i : ι) :
    Summable (fun k => inclusion ι
      (ladder ι create particle i (dysonTerm ι c g hbar k t x))) := by
  obtain ⟨n,hx⟩ := every_core_has_degree ι x
  have hq0 : 0 ≤ radiusParameter ι g hbar H T := by
    have hT0 : 0 ≤ T := ht.1.trans ht.2
    unfold radiusParameter
    positivity
  have hqn : ‖radiusParameter ι g hbar H T‖ < 1 := by
    simpa (config := {congrConsts := false}) only [Real.norm_eq_abs,abs_of_nonneg hq0] using hq
  exact Summable.of_norm_bounded
    (weighted_orderMajorant_summable n hq0 (norm_nonneg _) hqn)
    (fun k => ladderTerm_bound ι c g hbar hH hc ht hx create particle i k)

def ladderSeries (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    (create particle : Bool) (i : ι) (x : JointCore ι) (t : ℝ) : Hilbert ι :=
  ∑' k, inclusion ι (ladder ι create particle i (dysonTerm ι c g hbar k t x))

/-- Independently specified closure of the ACTUAL canonical core ladder. -/
def ladderGraph (create particle : Bool) (i : ι) : Set (Hilbert ι × Hilbert ι) :=
  closure (Set.range (fun x : JointCore ι =>
    (inclusion ι x,inclusion ι (ladder ι create particle i x))))

theorem dysonCurve_mem_ladderGraph (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    {H T t : ℝ} (hH : 0 ≤ H)
    (hc : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H) (ht : t ∈ Icc 0 T)
    (hq : radiusParameter ι g hbar H T < 1) (x : JointCore ι)
    (create particle : Bool) (i : ι) :
    (dysonCurve ι c g hbar x t,ladderSeries ι c g hbar create particle i x t) ∈
      ladderGraph ι create particle i := by
  have hxsum := (dyson_terms_summable ι c g hbar hH hc ht hq x).hasSum.tendsto_sum_nat
  have hlsum := (ladder_terms_summable ι c g hbar hH hc ht hq x create particle i).hasSum.tendsto_sum_nat
  apply mem_closure_of_tendsto (hxsum.prodMk_nhds hlsum)
  apply Filter.Eventually.of_forall
  intro m
  refine ⟨partialCore ι c g hbar m t x,?_⟩
  simp (config := {congrConsts := false}) only [partialCore,map_sum]

/-- Coordinate evaluation uses the existing actual lp Hilbert instance. -/
theorem coordinate_continuous (q : JointOcc ι) :
    Continuous (fun v : Hilbert ι => v q) := by
  have h : Continuous (fun v : Hilbert ι => inner ℂ (lp.single 2 q 1) v) :=
    continuous_const.inner continuous_id
  simpa (config := {congrConsts := false}) [lp.inner_single_left,RCLike.inner_apply'] using h

theorem ladderGraph_coordinate (create particle : Bool) (i : ι)
    {v w : Hilbert ι} (hvw : (v,w) ∈ ladderGraph ι create particle i)
    (q : JointOcc ι) :
    w q = rawLadder ι create particle i (fun p => v p) q := by
  have hleft : Continuous (fun p : Hilbert ι × Hilbert ι => p.2 q) :=
    (coordinate_continuous ι q).comp continuous_snd
  have hright : Continuous (fun p : Hilbert ι × Hilbert ι =>
      rawLadder ι create particle i (fun s => p.1 s) q) := by
    cases create with
    | false =>
      simpa (config := {congrConsts := false}) only [rawLadder,Bool.false_eq_true,if_false] using
        continuous_const.mul ((coordinate_continuous ι (up ι particle i q)).comp continuous_fst)
    | true =>
      simpa (config := {congrConsts := false}) only [rawLadder,if_true] using
        continuous_const.mul ((coordinate_continuous ι (down ι particle i q)).comp continuous_fst)
  apply (closure_minimal ?_ (isClosed_eq hleft hright)) hvw
  rintro _ ⟨x,rfl⟩
  exact ladder_coordinate ι create particle i x q

theorem ladderGraph_singlevalued (create particle : Bool) (i : ι)
    {v w w' : Hilbert ι} (h : (v,w) ∈ ladderGraph ι create particle i)
    (h' : (v,w') ∈ ladderGraph ι create particle i) : w=w' := by
  apply lp.ext
  funext q
  exact (ladderGraph_coordinate ι create particle i h q).trans
    (ladderGraph_coordinate ι create particle i h' q).symm

/-- Literal all-output canonical graph action on the constructed curve. -/
theorem ladderSeries_coordinate (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    {H T t : ℝ} (hH : 0 ≤ H)
    (hc : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H) (ht : t ∈ Icc 0 T)
    (hq : radiusParameter ι g hbar H T < 1) (x : JointCore ι)
    (create particle : Bool) (i : ι) (q : JointOcc ι) :
    ladderSeries ι c g hbar create particle i x t q =
      rawLadder ι create particle i (fun p => dysonCurve ι c g hbar x t p) q :=
  ladderGraph_coordinate ι create particle i
    (dysonCurve_mem_ladderGraph ι c g hbar hH hc ht hq x create particle i) q

theorem ladderSeries_initial (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    (create particle : Bool) (i : ι) (x : JointCore ι) :
    ladderSeries ι c g hbar create particle i x 0 =
      inclusion ι (ladder ι create particle i x) := by
  unfold ladderSeries
  rw [tsum_eq_single 0]
  · rw [dysonTerm_zero,LinearMap.id_apply]
  · intro k hk
    cases k with
    | zero => exact False.elim (hk rfl)
    | succ k => rw [dysonTerm_succ_at_zero,LinearMap.zero_apply,map_zero,map_zero]

theorem core_ladder_adjoint (create particle : Bool) (i : ι) (x y : JointCore ι) :
    inner ℂ (inclusion ι (ladder ι create particle i x)) (inclusion ι y) =
      inner ℂ (inclusion ι x) (inclusion ι (ladder ι (!create) particle i y)) := by
  cases create with
  | false => exact lowering_raising_inner ι particle i x y
  | true => exact raising_lowering_inner ι particle i x y

theorem ladderGraph_adjoint (create particle : Bool) (i : ι)
    {v w v' w' : Hilbert ι}
    (h : (v,w) ∈ ladderGraph ι create particle i)
    (h' : (v',w') ∈ ladderGraph ι (!create) particle i) :
    inner ℂ w v' = inner ℂ v w' := by
  have hclosed : IsClosed {p : (Hilbert ι × Hilbert ι) × (Hilbert ι × Hilbert ι) |
      inner ℂ p.1.2 p.2.1 = inner ℂ p.1.1 p.2.2} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have hsub : closure (Set.range (fun x : JointCore ι =>
      (inclusion ι x,inclusion ι (ladder ι create particle i x)))) ×ˢ
      closure (Set.range (fun x : JointCore ι =>
      (inclusion ι x,inclusion ι (ladder ι (!create) particle i x)))) ⊆
      {p : (Hilbert ι × Hilbert ι) × (Hilbert ι × Hilbert ι) |
        inner ℂ p.1.2 p.2.1 = inner ℂ p.1.1 p.2.2} := by
    rw [← closure_prod_eq]
    apply closure_minimal _ hclosed
    rintro ⟨p,p'⟩ ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    cases hx
    cases hy
    exact core_ladder_adjoint ι create particle i x y
  exact @hsub ((v,w),(v',w')) ⟨h,h'⟩

/-- Two polynomial weights still have the SAME radius; this is the exact
extra budget needed for differentiating the canonical ladder series. -/
theorem twice_weighted_orderMajorant_summable (n : ℕ) {q a : ℝ}
    (hq0 : 0 ≤ q) (ha : 0 ≤ a) (hq : ‖q‖ < 1) :
    Summable (fun k => ((n+2*k+4 : ℕ) : ℝ) * ((n+2*k+2 : ℕ) : ℝ) *
      orderMajorant n q a k) := by
  have hs : Summable (fun k => (4*((n+2 : ℕ) : ℝ)*((n+3 : ℕ) : ℝ)*a) *
      (((n+k+3).choose (n+3) : ℝ)*q^k)) := by
    simpa (config := {congrConsts := false}) only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      (summable_choose_mul_geometric_of_norm_lt_one (n+3) hq).mul_left
        (4*((n+2 : ℕ) : ℝ)*((n+3 : ℕ) : ℝ)*a)
  apply Summable.of_nonneg_of_le
    (fun k => by unfold orderMajorant; positivity) (fun k => ?_) hs
  have hc1 : ((n+k+2 : ℕ) : ℝ) * ((n+k+1).choose (n+1) : ℝ) =
      ((n+k+2).choose (n+2) : ℝ) * ((n+2 : ℕ) : ℝ) := by
    have hh := Nat.add_one_mul_choose_eq (n+k+1) (n+1)
    exact_mod_cast (show (n+k+2)*(n+k+1).choose (n+1) =
      (n+k+2).choose (n+2)*(n+2) by simpa (config := {congrConsts := false}) [Nat.add_assoc] using hh)
  have hc2 : ((n+k+3 : ℕ) : ℝ) * ((n+k+2).choose (n+2) : ℝ) =
      ((n+k+3).choose (n+3) : ℝ) * ((n+3 : ℕ) : ℝ) := by
    have hh := Nat.add_one_mul_choose_eq (n+k+2) (n+2)
    exact_mod_cast (show (n+k+3)*(n+k+2).choose (n+2) =
      (n+k+3).choose (n+3)*(n+3) by simpa (config := {congrConsts := false}) [Nat.add_assoc] using hh)
  have h1 : ((n+2*k+2 : ℕ) : ℝ) ≤ 2*((n+k+2 : ℕ) : ℝ) := by
    exact_mod_cast (show n+2*k+2 ≤ 2*(n+k+2) by omega)
  have h2 : ((n+2*k+4 : ℕ) : ℝ) ≤ 2*((n+k+3 : ℕ) : ℝ) := by
    exact_mod_cast (show n+2*k+4 ≤ 2*(n+k+3) by omega)
  calc
    _ ≤ (2*((n+k+3 : ℕ) : ℝ)) * (2*((n+k+2 : ℕ) : ℝ)) *
        orderMajorant n q a k :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul h2 h1 (Nat.cast_nonneg _) (by positivity))
            (orderMajorant_nonneg n hq0 ha k)
    _ = (4*((n+2 : ℕ) : ℝ)*((n+3 : ℕ) : ℝ)*a) *
        (((n+k+3).choose (n+3) : ℝ)*q^k) := by
      unfold orderMajorant
      calc
        _ = 4 * ((n+k+3 : ℕ) : ℝ) *
            (((n+k+2 : ℕ) : ℝ)*((n+k+1).choose (n+1) : ℝ))*q^k*a := by ring
        _ = 4 * ((n+k+3 : ℕ) : ℝ) *
            (((n+k+2).choose (n+2) : ℝ)*((n+2 : ℕ) : ℝ))*q^k*a := by rw [hc1]
        _ = 4 * (((n+k+3 : ℕ) : ℝ)*((n+k+2).choose (n+2) : ℝ))*
            ((n+2 : ℕ) : ℝ)*q^k*a := by ring
        _ = _ := by rw [hc2]; ring

def ladderGeneratorSeries (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    (create particle : Bool) (i : ι) (x : JointCore ι) (t : ℝ) : Hilbert ι :=
  ∑' k, inclusion ι (ladder ι create particle i
    (alphabetHamiltonian ι (c t) (dysonTerm ι c g hbar k t x)))

theorem ladderGeneratorTerm_bound (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    {H T t : ℝ} (hH : 0 ≤ H)
    (hc : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H) (ht : t ∈ Icc 0 T)
    {n : ℕ} {x : JointCore ι} (hx : DegreeLE ι n x)
    (create particle : Bool) (i : ι) (k : ℕ) :
    ‖inclusion ι (ladder ι create particle i
      (alphabetHamiltonian ι (c t) (dysonTerm ι c g hbar k t x)))‖ ≤
      ((Fintype.card (Alphabet ι) : ℝ)*H) *
        (((n+2*k+4 : ℕ) : ℝ)*((n+2*k+2 : ℕ) : ℝ)*
          orderMajorant n (radiusParameter ι g hbar H T) ‖inclusion ι x‖ k) := by
  have htdeg := dysonTerm_degree ι c g hbar k t hx
  have hhdeg : DegreeLE ι (n+2*k+2)
      (alphabetHamiltonian ι (c t) (dysonTerm ι c g hbar k t x)) := by
    intro q hq
    simp (config := {congrConsts := false}) only [alphabetHamiltonian,LinearMap.sum_apply,LinearMap.smul_apply,
      Finsupp.finset_sum_apply,Finsupp.smul_apply,smul_eq_mul]
    apply Finset.sum_eq_zero
    intro e _
    rw [monomial_degree ι htdeg e q hq,mul_zero]
  have hl := ladder_norm ι hhdeg create particle i
  have hs := sqrt_nat_le_succ (n+2*k+3)
  have hh := generatorTerm_bound ι c g hbar hH hc ht hx k
  calc
    _ ≤ Real.sqrt ((n+2*k+3 : ℕ) : ℝ) *
        ‖inclusion ι (alphabetHamiltonian ι (c t) (dysonTerm ι c g hbar k t x))‖ := by
          simpa (config := {congrConsts := false}) only [Nat.add_assoc] using hl
    _ ≤ ((n+2*k+4 : ℕ) : ℝ) *
        ‖inclusion ι (alphabetHamiltonian ι (c t) (dysonTerm ι c g hbar k t x))‖ :=
          mul_le_mul_of_nonneg_right (by simpa (config := {congrConsts := false}) only [Nat.add_assoc] using hs) (norm_nonneg _)
    _ ≤ ((n+2*k+4 : ℕ) : ℝ) *
        (((Fintype.card (Alphabet ι) : ℝ)*H) *
          (((n+2*k+2 : ℕ) : ℝ)*orderMajorant n (radiusParameter ι g hbar H T)
            ‖inclusion ι x‖ k)) := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
    _ = _ := by ring

theorem ladder_generator_terms_summable (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    {H T t : ℝ} (hH : 0 ≤ H)
    (hc : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H) (ht : t ∈ Icc 0 T)
    (hq : radiusParameter ι g hbar H T < 1) (x : JointCore ι)
    (create particle : Bool) (i : ι) :
    Summable (fun k => inclusion ι (ladder ι create particle i
      (alphabetHamiltonian ι (c t) (dysonTerm ι c g hbar k t x)))) := by
  obtain ⟨n,hx⟩ := every_core_has_degree ι x
  have hq0 : 0 ≤ radiusParameter ι g hbar H T := by
    have hT0 : 0 ≤ T := ht.1.trans ht.2
    unfold radiusParameter
    positivity
  have hqn : ‖radiusParameter ι g hbar H T‖ < 1 := by
    simpa (config := {congrConsts := false}) only [Real.norm_eq_abs,abs_of_nonneg hq0] using hq
  exact Summable.of_norm_bounded
    ((twice_weighted_orderMajorant_summable n hq0 (norm_nonneg _) hqn).mul_left
      ((Fintype.card (Alphabet ι) : ℝ)*H))
    (fun k => ladderGeneratorTerm_bound ι c g hbar hH hc ht hx create particle i k)

private theorem derivative_ladder_word_sum_eq (c : ℝ → Alphabet ι → ℂ)
    (g hbar t : ℝ) (create particle : Bool) (i : ι) (k : ℕ) (x : JointCore ι) :
    (∑ w : Fin (k+1) → Alphabet ι,
      (rate g hbar ^ (k+1) *
        (c t (w 0) * wordCoefficient ι c (List.ofFn (fun j => w j.succ)) t)) •
        inclusion ι (ladder ι create particle i (wordAction ι (List.ofFn w) x))) =
      rate g hbar • inclusion ι (ladder ι create particle i
        (alphabetHamiltonian ι (c t) (dysonTerm ι c g hbar k t x))) := by
  rw [sum_function_succ]
  simp (config := {congrConsts := false}) only [Fin.cons_zero,Fin.cons_succ,List.ofFn_cons,wordAction,LinearMap.comp_apply,
    alphabetHamiltonian,dysonTerm,LinearMap.sum_apply,LinearMap.smul_apply,
    map_sum,map_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro v _
  congr 1
  rw [pow_succ]
  ring

/-- Differentiate the FINITE scalar-word expression, never an unbounded
Hilbert operator applied to a previously obtained derivative. -/
theorem ladderTerm_succ_hasDerivAt (c : ℝ → Alphabet ι → ℂ)
    (hc : ∀ e, Continuous (fun t => c t e)) (g hbar : ℝ)
    (create particle : Bool) (i : ι) (k : ℕ) (x : JointCore ι) (t : ℝ) :
    HasDerivAt (fun u => inclusion ι
      (ladder ι create particle i (dysonTerm ι c g hbar (k+1) u x)))
      (rate g hbar • inclusion ι (ladder ι create particle i
        (alphabetHamiltonian ι (c t) (dysonTerm ι c g hbar k t x)))) t := by
  have hword : ∀ w : Fin (k+1) → Alphabet ι,
      HasDerivAt
        (fun u => (rate g hbar ^ (k+1) * wordCoefficient ι c (List.ofFn w) u) •
          inclusion ι (ladder ι create particle i (wordAction ι (List.ofFn w) x)))
        ((rate g hbar ^ (k+1) *
          (c t (w 0) * wordCoefficient ι c (List.ofFn (fun j => w j.succ)) t)) •
          inclusion ι (ladder ι create particle i (wordAction ι (List.ofFn w) x))) t := by
    intro w
    have hs := (wordCoefficient_cons_hasDerivAt ι c hc (w 0)
      (List.ofFn (fun j => w j.succ)) t).const_mul (rate g hbar ^ (k+1))
    have hl : List.ofFn w = w 0 :: List.ofFn (fun j => w j.succ) := List.ofFn_succ
    rw [← hl] at hs
    exact hs.smul_const _
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun w _ => hword w)
  rw [derivative_ladder_word_sum_eq ι c g hbar t create particle i k x] at hsum
  simpa (config := {congrConsts := false}) only [dysonTerm,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul] using hsum

def ladderTermDerivative (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    (create particle : Bool) (i : ι) (x : JointCore ι) : ℕ → ℝ → Hilbert ι
  | 0,_ => 0
  | k+1,t => rate g hbar • inclusion ι (ladder ι create particle i
      (alphabetHamiltonian ι (c t) (dysonTerm ι c g hbar k t x)))

theorem ladderTerm_hasDerivAt (c : ℝ → Alphabet ι → ℂ)
    (hc : ∀ e, Continuous (fun t => c t e)) (g hbar : ℝ)
    (create particle : Bool) (i : ι) (x : JointCore ι) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun u => inclusion ι
      (ladder ι create particle i (dysonTerm ι c g hbar k u x)))
      (ladderTermDerivative ι c g hbar create particle i x k t) t := by
  cases k with
  | zero =>
    simpa (config := {congrConsts := false}) only [dysonTerm_zero,LinearMap.id_apply,ladderTermDerivative] using
      hasDerivAt_const t (inclusion ι (ladder ι create particle i x))
  | succ k => exact ladderTerm_succ_hasDerivAt ι c hc g hbar create particle i k x t

theorem ladderSeries_hasDerivAt (c : ℝ → Alphabet ι → ℂ)
    (hc : ∀ e, Continuous (fun t => c t e))
    {H T t : ℝ} (hH : 0 ≤ H)
    (hbound : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H)
    (ht : t ∈ Ioo 0 T) (g hbar : ℝ)
    (hq : radiusParameter ι g hbar H T < 1)
    (create particle : Bool) (i : ι) (x : JointCore ι) :
    HasDerivAt (ladderSeries ι c g hbar create particle i x)
      (rate g hbar • ladderGeneratorSeries ι c g hbar create particle i x t) t := by
  obtain ⟨n,hx⟩ := every_core_has_degree ι x
  have hq0 : 0 ≤ radiusParameter ι g hbar H T := by
    have hT0 : 0 ≤ T := le_of_lt (ht.1.trans ht.2)
    unfold radiusParameter
    positivity
  have hqn : ‖radiusParameter ι g hbar H T‖ < 1 := by
    simpa (config := {congrConsts := false}) only [Real.norm_eq_abs,abs_of_nonneg hq0] using hq
  let b : ℕ → ℝ := fun k =>
    (‖rate g hbar‖*(Fintype.card (Alphabet ι) : ℝ)*H) *
      (((n+2*k+4 : ℕ) : ℝ)*((n+2*k+2 : ℕ) : ℝ)*
        orderMajorant n (radiusParameter ι g hbar H T) ‖inclusion ι x‖ k)
  let u : ℕ → ℝ := fun k => match k with | 0 => 0 | j+1 => b j
  have hb : Summable b :=
    (twice_weighted_orderMajorant_summable n hq0 (norm_nonneg _) hqn).mul_left _
  have hu : Summable u := (summable_nat_add_iff 1).mp (by simpa (config := {congrConsts := false}) only [u] using hb)
  have hder : ∀ k s, s ∈ Ioo 0 T →
      ‖ladderTermDerivative ι c g hbar create particle i x k s‖ ≤ u k := by
    intro k s hs
    cases k with
    | zero => simp (config := {congrConsts := false}) only [ladderTermDerivative,u,norm_zero,le_refl]
    | succ k =>
      change ‖rate g hbar • inclusion ι (ladder ι create particle i
        (alphabetHamiltonian ι (c s) (dysonTerm ι c g hbar k s x)))‖ ≤ b k
      rw [norm_smul]
      have he := ladderGeneratorTerm_bound ι c g hbar hH hbound
        ⟨le_of_lt hs.1,le_of_lt hs.2⟩ hx create particle i k
      calc
        _ ≤ ‖rate g hbar‖ * (((Fintype.card (Alphabet ι) : ℝ)*H) *
          (((n+2*k+4 : ℕ) : ℝ)*((n+2*k+2 : ℕ) : ℝ)*
            orderMajorant n (radiusParameter ι g hbar H T) ‖inclusion ι x‖ k)) :=
              mul_le_mul_of_nonneg_left he (norm_nonneg _)
        _ = _ := by dsimp [b]; ring
  have h := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (convex_Ioo 0 T).isPreconnected
    (fun k s _ => ladderTerm_hasDerivAt ι c hc g hbar create particle i x k s)
    hder ht (ladder_terms_summable ι c g hbar hH hbound
      ⟨le_of_lt ht.1,le_of_lt ht.2⟩ hq x create particle i) ht
  have hs : Summable (ladderTermDerivative ι c g hbar create particle i x · t) :=
    Summable.of_norm_bounded hu (fun k => hder k t ht)
  have heq : (∑' k, ladderTermDerivative ι c g hbar create particle i x k t) =
      rate g hbar • ladderGeneratorSeries ι c g hbar create particle i x t := by
    rw [hs.tsum_eq_zero_add]
    simp (config := {congrConsts := false}) only [ladderTermDerivative,zero_add]
    exact Summable.tsum_const_smul _
      (ladder_generator_terms_summable ι c g hbar hH hbound
        ⟨le_of_lt ht.1,le_of_lt ht.2⟩ hq x create particle i)
  rw [heq] at h
  exact h

def hamiltonianLadderSeries (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    (create particle : Bool) (i : ι) (x : JointCore ι) (t : ℝ) : Hilbert ι :=
  ∑' k, inclusion ι (alphabetHamiltonian ι (c t)
    (ladder ι create particle i (dysonTerm ι c g hbar k t x)))

theorem hamiltonianLadderTerm_bound (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    {H T t : ℝ} (hH : 0 ≤ H)
    (hc : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H) (ht : t ∈ Icc 0 T)
    {n : ℕ} {x : JointCore ι} (hx : DegreeLE ι n x)
    (create particle : Bool) (i : ι) (k : ℕ) :
    ‖inclusion ι (alphabetHamiltonian ι (c t)
      (ladder ι create particle i (dysonTerm ι c g hbar k t x)))‖ ≤
      ((Fintype.card (Alphabet ι) : ℝ)*H) *
        (((n+2*k+4 : ℕ) : ℝ)*((n+2*k+2 : ℕ) : ℝ)*
          orderMajorant n (radiusParameter ι g hbar H T) ‖inclusion ι x‖ k) := by
  have hd := ladder_degree ι (dysonTerm_degree ι c g hbar k t hx) create particle i
  have hh := alphabetHamiltonian_norm ι hH (fun e => hc e t ht) hd
  have hl := ladderTerm_bound ι c g hbar hH hc ht hx create particle i k
  have hn : ((n+2*k+1+2 : ℕ) : ℝ) ≤ ((n+2*k+4 : ℕ) : ℝ) := by
    exact_mod_cast (show n+2*k+1+2 ≤ n+2*k+4 by omega)
  calc
    _ ≤ (Fintype.card (Alphabet ι) : ℝ)*H*((n+2*k+1+2 : ℕ) : ℝ)*
        ‖inclusion ι (ladder ι create particle i (dysonTerm ι c g hbar k t x))‖ := hh
    _ ≤ (Fintype.card (Alphabet ι) : ℝ)*H*((n+2*k+4 : ℕ) : ℝ)*
        (((n+2*k+2 : ℕ) : ℝ)*orderMajorant n (radiusParameter ι g hbar H T)
          ‖inclusion ι x‖ k) := by gcongr
    _ = _ := by ring

theorem hamiltonian_ladder_terms_summable (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    {H T t : ℝ} (hH : 0 ≤ H)
    (hc : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H) (ht : t ∈ Icc 0 T)
    (hq : radiusParameter ι g hbar H T < 1) (x : JointCore ι)
    (create particle : Bool) (i : ι) :
    Summable (fun k => inclusion ι (alphabetHamiltonian ι (c t)
      (ladder ι create particle i (dysonTerm ι c g hbar k t x)))) := by
  obtain ⟨n,hx⟩ := every_core_has_degree ι x
  have hq0 : 0 ≤ radiusParameter ι g hbar H T := by
    have hT0 : 0 ≤ T := ht.1.trans ht.2
    unfold radiusParameter
    positivity
  have hqn : ‖radiusParameter ι g hbar H T‖ < 1 := by
    simpa (config := {congrConsts := false}) only [Real.norm_eq_abs,abs_of_nonneg hq0] using hq
  exact Summable.of_norm_bounded
    ((twice_weighted_orderMajorant_summable n hq0 (norm_nonneg _) hqn).mul_left
      ((Fintype.card (Alphabet ι) : ℝ)*H))
    (fun k => hamiltonianLadderTerm_bound ι c g hbar hH hc ht hx create particle i k)

/-- The derivative image also lies in the actual ladder graph. -/
theorem generatorSeries_mem_ladderGraph (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    {H T t : ℝ} (hH : 0 ≤ H)
    (hc : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H) (ht : t ∈ Icc 0 T)
    (hq : radiusParameter ι g hbar H T < 1) (x : JointCore ι)
    (create particle : Bool) (i : ι) :
    (generatorSeries ι c g hbar x t,
      ladderGeneratorSeries ι c g hbar create particle i x t) ∈
        ladderGraph ι create particle i := by
  have hhsum := (generator_terms_summable ι c g hbar hH hc ht hq x).hasSum.tendsto_sum_nat
  have hlsum := (ladder_generator_terms_summable ι c g hbar hH hc ht hq x
    create particle i).hasSum.tendsto_sum_nat
  apply mem_closure_of_tendsto (hhsum.prodMk_nhds hlsum)
  apply Filter.Eventually.of_forall
  intro m
  refine ⟨alphabetHamiltonian ι (c t) (partialCore ι c g hbar m t x),?_⟩
  simp (config := {congrConsts := false}) only [partialCore,map_sum]

/-- The ladder-action image lies in the ORIGINAL Hamiltonian graph. -/
theorem ladderSeries_mem_hamiltonianGraph (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    {H T t : ℝ} (hH : 0 ≤ H)
    (hc : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H) (ht : t ∈ Icc 0 T)
    (hq : radiusParameter ι g hbar H T < 1) (x : JointCore ι)
    (create particle : Bool) (i : ι) :
    (ladderSeries ι c g hbar create particle i x t,
      hamiltonianLadderSeries ι c g hbar create particle i x t) ∈
        hamiltonianGraph ι (c t) := by
  have hlsum := (ladder_terms_summable ι c g hbar hH hc ht hq x create particle i).hasSum.tendsto_sum_nat
  have hhsum := (hamiltonian_ladder_terms_summable ι c g hbar hH hc ht hq x
    create particle i).hasSum.tendsto_sum_nat
  apply mem_closure_of_tendsto (hlsum.prodMk_nhds hhsum)
  apply Filter.Eventually.of_forall
  intro m
  refine ⟨ladder ι create particle i (partialCore ι c g hbar m t x),?_⟩
  simp (config := {congrConsts := false}) only [partialCore,map_sum]

def commutatorSeries (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    (create particle : Bool) (i : ι) (x : JointCore ι) (t : ℝ) : Hilbert ι :=
  ladderGeneratorSeries ι c g hbar create particle i x t -
    hamiltonianLadderSeries ι c g hbar create particle i x t

def weakLadderPairing (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    (create particle : Bool) (i : ι) (x y : JointCore ι) (t : ℝ) : ℂ :=
  inner ℂ (dysonCurve ι c g hbar x t) (ladderSeries ι c g hbar create particle i y t)

/-- Actual weak commutator derivative for the CONSTRUCTED curve, on every
joint-core pair, with every unbounded-operator domain earned above. -/
theorem weakLadderPairing_hasDerivAt (c : ℝ → Alphabet ι → ℂ)
    (hc : ∀ e, Continuous (fun t => c t e))
    (hsym : ∀ u e, star (c u e)=c u (adjointLetter ι e))
    {H T t : ℝ} (hH : 0 ≤ H)
    (hbound : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H)
    (ht : t ∈ Ioo 0 T) (g hbar : ℝ)
    (hq : radiusParameter ι g hbar H T < 1)
    (create particle : Bool) (i : ι) (x y : JointCore ι) :
    HasDerivAt (weakLadderPairing ι c g hbar create particle i x y)
      (rate g hbar * inner ℂ (dysonCurve ι c g hbar x t)
        (commutatorSeries ι c g hbar create particle i y t)) t := by
  have hx := dysonCurve_hasDerivAt ι c hc hH hbound ht g hbar hq x
  have hy := ladderSeries_hasDerivAt ι c hc hH hbound ht g hbar hq create particle i y
  have hd := hx.inner ℂ hy
  have htcc : t ∈ Icc 0 T := ⟨le_of_lt ht.1,le_of_lt ht.2⟩
  have hmove := hamiltonianGraph_symmetric ι (c t) (hsym t)
    (dysonCurve_mem_hamiltonianGraph ι c g hbar hH hbound htcc hq x)
    (ladderSeries_mem_hamiltonianGraph ι c g hbar hH hbound htcc hq y create particle i)
  have heq :
      inner ℂ (dysonCurve ι c g hbar x t)
        (rate g hbar • ladderGeneratorSeries ι c g hbar create particle i y t) +
      inner ℂ (rate g hbar • generatorSeries ι c g hbar x t)
        (ladderSeries ι c g hbar create particle i y t) =
      rate g hbar * inner ℂ (dysonCurve ι c g hbar x t)
        (commutatorSeries ι c g hbar create particle i y t) := by
    rw [inner_smul_right,inner_smul_left,hmove]
    have hr : (starRingEnd ℂ) (rate g hbar) = -rate g hbar := star_rate g hbar
    rw [hr]
    simp (config := {congrConsts := false}) only [commutatorSeries,inner_sub_right]
    ring
  rw [heq] at hd
  exact hd

theorem dysonUnitary_mem_ladderGraph (c : ℝ → Alphabet ι → ℂ)
    (hc : ∀ e, Continuous (fun t => c t e))
    (hsym : ∀ u e, star (c u e)=c u (adjointLetter ι e))
    {H T : ℝ} (hH : 0 ≤ H) (hT : 0 ≤ T)
    (hbound : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T < 1)
    (create particle : Bool) (i : ι) (x : JointCore ι) :
    (dysonUnitary ι c hc hsym hH hT hbound g hbar hq (inclusion ι x),
      ladderSeries ι c g hbar create particle i x T) ∈ ladderGraph ι create particle i := by
  rw [dysonUnitary_on_core ι c hc hsym hH hT hbound g hbar hq]
  exact dysonCurve_mem_ladderGraph ι c g hbar hH hbound ⟨hT,le_rfl⟩ hq x create particle i

theorem dysonUnitary_ladder_coordinate (c : ℝ → Alphabet ι → ℂ)
    (hc : ∀ e, Continuous (fun t => c t e))
    (hsym : ∀ u e, star (c u e)=c u (adjointLetter ι e))
    {H T : ℝ} (hH : 0 ≤ H) (hT : 0 ≤ T)
    (hbound : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T < 1)
    (create particle : Bool) (i : ι) (x : JointCore ι) (q : JointOcc ι) :
    ladderSeries ι c g hbar create particle i x T q =
      rawLadder ι create particle i
        (fun p => dysonUnitary ι c hc hsym hH hT hbound g hbar hq (inclusion ι x) p) q :=
  ladderGraph_coordinate ι create particle i
    (dysonUnitary_mem_ladderGraph ι c hc hsym hH hT hbound g hbar hq create particle i x) q

/-- Closed-interval continuity is earned by a uniform majorant, rather
than inferred from interior differentiability at an endpoint. -/
theorem ladderSeries_continuousOn (c : ℝ → Alphabet ι → ℂ)
    (hc : ∀ e, Continuous (fun t => c t e))
    {H T : ℝ} (hH : 0 ≤ H) (hT : 0 ≤ T)
    (hbound : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T < 1)
    (create particle : Bool) (i : ι) (x : JointCore ι) :
    ContinuousOn (ladderSeries ι c g hbar create particle i x) (Icc 0 T) := by
  obtain ⟨n,hx⟩ := every_core_has_degree ι x
  have hq0 : 0 ≤ radiusParameter ι g hbar H T := by unfold radiusParameter; positivity
  have hqn : ‖radiusParameter ι g hbar H T‖ < 1 := by
    simpa (config := {congrConsts := false}) only [Real.norm_eq_abs,abs_of_nonneg hq0] using hq
  refine continuousOn_tsum ?_ (weighted_orderMajorant_summable n hq0 (norm_nonneg (inclusion ι x)) hqn) ?_
  · intro k
    have hcont : Continuous (fun u => inclusion ι
        (ladder ι create particle i (dysonTerm ι c g hbar k u x))) := by
      rw [continuous_iff_continuousAt]
      intro t
      exact (ladderTerm_hasDerivAt ι c hc g hbar create particle i x k t).continuousAt
    exact hcont.continuousOn
  · intro k t ht
    exact ladderTerm_bound ι c g hbar hH hbound ht hx create particle i k

theorem dysonCurve_continuousOn (c : ℝ → Alphabet ι → ℂ)
    (hc : ∀ e, Continuous (fun t => c t e))
    {H T : ℝ} (hH : 0 ≤ H) (hT : 0 ≤ T)
    (hbound : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T < 1) (x : JointCore ι) :
    ContinuousOn (dysonCurve ι c g hbar x) (Icc 0 T) := by
  obtain ⟨n,hx⟩ := every_core_has_degree ι x
  have hq0 : 0 ≤ radiusParameter ι g hbar H T := by unfold radiusParameter; positivity
  have hqn : ‖radiusParameter ι g hbar H T‖ < 1 := by
    simpa (config := {congrConsts := false}) only [Real.norm_eq_abs,abs_of_nonneg hq0] using hq
  refine continuousOn_tsum ?_ (orderMajorant_summable n (a := ‖inclusion ι x‖) hqn) ?_
  · intro k
    have hcont : Continuous (fun u => inclusion ι (dysonTerm ι c g hbar k u x)) := by
      rw [continuous_iff_continuousAt]
      intro t
      exact (dysonTerm_hasDerivAt ι c hc g hbar x k t).continuousAt
    exact hcont.continuousOn
  · intro k t ht
    exact dysonTerm_binomial_bound ι c g hbar k hH hbound ht hx

theorem weakLadderPairing_continuousOn (c : ℝ → Alphabet ι → ℂ)
    (hc : ∀ e, Continuous (fun t => c t e))
    {H T : ℝ} (hH : 0 ≤ H) (hT : 0 ≤ T)
    (hbound : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T < 1)
    (create particle : Bool) (i : ι) (x y : JointCore ι) :
    ContinuousOn (weakLadderPairing ι c g hbar create particle i x y) (Icc 0 T) :=
  (dysonCurve_continuousOn ι c hc hH hT hbound g hbar hq x).inner
    (ladderSeries_continuousOn ι c hc hH hT hbound g hbar hq create particle i y)

theorem weakLadderPairing_initial (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    (create particle : Bool) (i : ι) (x y : JointCore ι) :
    weakLadderPairing ι c g hbar create particle i x y 0 =
      inner ℂ (inclusion ι x) (inclusion ι (ladder ι create particle i y)) := by
  rw [weakLadderPairing,dysonCurve_initial,ladderSeries_initial]

def particleCreationSeries (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    (f : ι → ℂ) (x : JointCore ι) (t : ℝ) : Hilbert ι :=
  ∑ i, f i • ladderSeries ι c g hbar true true i x t

/-- Exact LEFT graph of P6348 CreationCCR on every joint input/output.
The independent Nambu identification of its right side is still separate. -/
theorem particleCreationSeries_unitary_coordinate (c : ℝ → Alphabet ι → ℂ)
    (hc : ∀ e, Continuous (fun t => c t e))
    (hsym : ∀ u e, star (c u e)=c u (adjointLetter ι e))
    {H T : ℝ} (hH : 0 ≤ H) (hT : 0 ≤ T)
    (hbound : ∀ e u, u ∈ Icc 0 T → ‖c u e‖ ≤ H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T < 1)
    (f : ι → ℂ) (x : JointCore ι) (q r : Occ ι) :
    particleCreationSeries ι c g hbar f x T (q,r) =
      ActualGaussianCore.createARaw ι f
        (ActualGaussianCore.evolved ι
          (dysonUnitary ι c hc hsym hH hT hbound g hbar hq) x) q r := by
  simp (config := {congrConsts := false}) only [particleCreationSeries,lp.coeFn_sum,Finset.sum_apply,
    lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  change (∑ i, f i * ladderSeries ι c g hbar true true i x T (q,r)) = _
  simp (config := {congrConsts := false}) only [dysonUnitary_ladder_coordinate ι c hc hsym hH hT hbound g hbar hq,
    rawLadder,entry,down,if_true]
  change (∑ i, f i * (root (q i) *
      dysonUnitary ι c hc hsym hH hT hbound g hbar hq (inclusion ι x)
        (q-ActualGaussianCore.unit ι i,r))) =
    ∑ i, f i * root (q i) *
      dysonUnitary ι c hc hsym hH hT hbound g hbar hq (inclusion ι x)
        (q-ActualGaussianCore.unit ι i,r)
  apply Finset.sum_congr rfl
  intro i _
  ring

end SixBirdsQGGR.Literature.ActualDysonCCR
end

/- Assembled from archived-development-record -/
/-! P6363 ASSEMBLY SOURCE: append after the P6364 CanonicalCommutator
source and ActualDysonCCR.lean in ROOT's ONE actual CCR owner.
All imports are already supplied by those source headers. No helper object.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Topology
open Set MeasureTheory

namespace SixBirdsQGGR.Literature.ActualDysonCCR
open ActualGaussianCore ActualQuadraticCore ActualDysonEvolution
open SixBirdsQGGR.Literature.ActualDysonCCR.CanonicalCommutator

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- Interior derivatives plus closed-interval continuity suffice. This
avoids claiming an unproved derivative at the initial endpoint. -/
theorem zero_curve_of_small_derivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f f' : ℝ → E} {K T : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K) (hsmall : K*T<1)
    (hf : ContinuousOn f (Icc 0 T)) (hf' : ContinuousOn f' (Icc 0 T))
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt f (f' t) t)
    (hzero : f 0=0) (hbound : ∀ t ∈ Icc 0 T, ‖f' t‖≤K*‖f t‖) :
    ∀ t ∈ Icc 0 T, f t=0 := by
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) T).Nonempty from ⟨0,le_rfl,hT⟩) hf.norm
  have hcont : ContinuousOn f (Icc 0 u) := hf.mono
    (fun s hs => ⟨hs.1,hs.2.trans hu.2⟩)
  have hcont' : ContinuousOn f' (Icc 0 u) := hf'.mono
    (fun s hs => ⟨hs.1,hs.2.trans hu.2⟩)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1 hcont
    (fun s hs => hderiv s ⟨hs.1,lt_of_lt_of_le hs.2 hu.2⟩)
    (hcont'.intervalIntegrable_of_Icc hu.1)
  have hint : ‖∫ s in (0 : ℝ)..u, f' s‖ ≤ (K*‖f u‖)*u := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := u) (C := K*‖f u‖) (f := f')
      (fun s hs => by
        have hs' : s ∈ Icc 0 T := by
          rw [uIoc_of_le hu.1] at hs
          exact ⟨le_of_lt hs.1,hs.2.trans hu.2⟩
        exact (hbound s hs').trans (mul_le_mul_of_nonneg_left (hmax hs') hK))
    simpa (config := {congrConsts := false}) only [sub_zero,abs_of_nonneg hu.1] using hh
  rw [hFTC,hzero,sub_zero] at hint
  have hM : ‖f u‖=0 := by
    by_contra hm
    have hp : 0<‖f u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hm)
    have h1 : ‖f u‖≤(K*T)*‖f u‖ := by
      calc
        _ ≤ (K*‖f u‖)*u := hint
        _ ≤ (K*‖f u‖)*T := mul_le_mul_of_nonneg_left hu.2 (mul_nonneg hK (norm_nonneg _))
        _ = _ := by ring
    exact (not_lt_of_ge h1) (by simpa (config := {congrConsts := false}) only [one_mul] using mul_lt_mul_of_pos_right hsmall hp)
  intro t ht
  exact norm_eq_zero.mp (le_antisymm (by simpa (config := {congrConsts := false}) only [hM] using hmax ht) (norm_nonneg _))

def matrixAction {J : Type*} [Fintype J] (M : J → J → ℂ) (v : J → ℂ) : J → ℂ :=
  fun i => ∑ j, M i j * v j

theorem matrixAction_norm {J : Type*} [Fintype J] {M : J → J → ℂ} {H : ℝ}
    (hH : 0≤H) (hM : ∀ i j, ‖M i j‖≤H) (v : J → ℂ) :
    ‖matrixAction M v‖ ≤ (Fintype.card J : ℝ)*H*‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  calc
    _ ≤ ∑ j, ‖M i j*v j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : J, H*‖v‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul (hM i j) (norm_le_pi_norm v j) (norm_nonneg _) hH
    _ = _ := by simp (config := {congrConsts := false}) only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

theorem matrixAction_continuousOn {J : Type*} [Fintype J]
    {M : ℝ → J → J → ℂ} {f : ℝ → J → ℂ} {T : ℝ}
    (hM : ∀ i j, ContinuousOn (fun t => M t i j) (Icc 0 T))
    (hf : ContinuousOn f (Icc 0 T)) :
    ContinuousOn (fun t => matrixAction (M t) (f t)) (Icc 0 T) := by
  apply continuousOn_pi.mpr
  intro i
  exact continuousOn_finset_sum _ (fun j _ =>
    (hM i j).mul ((continuous_apply j).comp_continuousOn hf))

theorem linear_system_unique_small {J : Type*} [Fintype J]
    {M : ℝ → J → J → ℂ} {f g : ℝ → J → ℂ} {H T : ℝ} (r : ℂ)
    (hH : 0≤H) (hT : 0≤T)
    (hsmall : (‖r‖*(Fintype.card J : ℝ)*H)*T<1)
    (hM : ∀ i j, ContinuousOn (fun t => M t i j) (Icc 0 T))
    (hbound : ∀ t ∈ Icc 0 T, ∀ i j, ‖M t i j‖≤H)
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hdf : ∀ t ∈ Ioo 0 T, HasDerivAt f (r • matrixAction (M t) (f t)) t)
    (hdg : ∀ t ∈ Ioo 0 T, HasDerivAt g (r • matrixAction (M t) (g t)) t)
    (hzero : f 0=g 0) : ∀ t ∈ Icc 0 T, f t=g t := by
  have hdiff : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => f s-g s)
      (r • matrixAction (M t) (f t-g t)) t := by
    intro t ht
    have h := (hdf t ht).sub (hdg t ht)
    have he : r • matrixAction (M t) (f t)-r • matrixAction (M t) (g t) =
        r • matrixAction (M t) (f t-g t) := by
      ext i
      simp (config := {congrConsts := false}) only [matrixAction,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,mul_sub,
        Finset.sum_sub_distrib] <;> ring
    rw [he] at h
    exact h
  have hz := zero_curve_of_small_derivative hT (by positivity) hsmall (hf.sub hg)
    ((matrixAction_continuousOn hM (hf.sub hg)).const_smul r) hdiff
    (sub_eq_zero.mpr hzero) (fun t ht => by
      rw [norm_smul]
      calc
        _ ≤ ‖r‖*((Fintype.card J : ℝ)*H*‖f t-g t‖) :=
          mul_le_mul_of_nonneg_left (matrixAction_norm hH (hbound t ht) _) (norm_nonneg _)
        _ = _ := by ring)
  exact fun t ht => sub_eq_zero.mp (hz t ht)

abbrev NambuIndex := Sum ι ι

def nambuLadder : NambuIndex ι → (JointCore ι →ₗ[ℂ] JointCore ι)
  | .inl i => lowering ι true i
  | .inr i => raising ι false i

def nambuSeries (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    (x : JointCore ι) (t : ℝ) : NambuIndex ι → Hilbert ι
  | .inl i => ladderSeries ι c g hbar false true i x t
  | .inr i => ladderSeries ι c g hbar true false i x t

def nambuPairing (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    (x y : JointCore ι) (t : ℝ) : NambuIndex ι → ℂ
  | .inl i => weakLadderPairing ι c g hbar false true i x y t
  | .inr i => weakLadderPairing ι c g hbar true false i x y t

def nambuMatrix (A B C : ι → ι → ℂ) : NambuIndex ι → NambuIndex ι → ℂ
  | .inl i,.inl j => A i j
  | .inl i,.inr j => C i j
  | .inr i,.inl j => -star (C j i)
  | .inr i,.inr j => -B j i

def vacuumCore : JointCore ι := Finsupp.single (0,0) 1
def oneACore (i : ι) : JointCore ι := Finsupp.single (unit ι i,0) 1
def oneBCore (i : ι) : JointCore ι := Finsupp.single (0,unit ι i) 1

def probeLeft : NambuIndex ι → JointCore ι
  | .inl _ => vacuumCore ι
  | .inr i => oneBCore ι i

def probeRight : NambuIndex ι → JointCore ι
  | .inl i => oneACore ι i
  | .inr _ => vacuumCore ι

/-- S is computed from ACTUAL constructed Dyson pairings; no fundamental
matrix or intertwining field is supplied as an input. -/
def probeFundamental (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    (t : ℝ) (i j : NambuIndex ι) : ℂ :=
  nambuPairing ι c g hbar (probeLeft ι j) (probeRight ι j) t i

theorem loweringA_commutatorSeries (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ)
    (g hbar : ℝ) {H T t : ℝ} (hH : 0≤H)
    (hb : ∀ e u, u∈Icc 0 T → ‖sourceCoefficient ι A B C nu u e‖≤H)
    (ht : t∈Icc 0 T) (hq : radiusParameter ι g hbar H T<1)
    (i : ι) (x : JointCore ι) :
    commutatorSeries ι (sourceCoefficient ι A B C nu) g hbar false true i x t =
      (∑ j, A t i j • nambuSeries ι (sourceCoefficient ι A B C nu) g hbar x t (.inl j)) +
      (∑ j, C t i j • nambuSeries ι (sourceCoefficient ι A B C nu) g hbar x t (.inr j)) := by
  let c := sourceCoefficient ι A B C nu
  have hdiff : HasSum (fun k =>
      inclusion ι (lowering ι true i
        (alphabetHamiltonian ι (c t) (dysonTerm ι c g hbar k t x))) -
      inclusion ι (alphabetHamiltonian ι (c t)
        (lowering ι true i (dysonTerm ι c g hbar k t x))))
      (commutatorSeries ι c g hbar false true i x t) :=
    (ladder_generator_terms_summable ι c g hbar hH hb ht hq x false true i).hasSum.sub
      (hamiltonian_ladder_terms_summable ι c g hbar hH hb ht hq x false true i).hasSum
  have ha : HasSum (fun k => ∑ j, A t i j •
      inclusion ι (lowering ι true j (dysonTerm ι c g hbar k t x)))
      (∑ j, A t i j • nambuSeries ι c g hbar x t (.inl j)) :=
    hasSum_sum (fun j _ =>
      (ladder_terms_summable ι c g hbar hH hb ht hq x false true j).hasSum.const_smul (A t i j))
  have hc : HasSum (fun k => ∑ j, C t i j •
      inclusion ι (raising ι false j (dysonTerm ι c g hbar k t x)))
      (∑ j, C t i j • nambuSeries ι c g hbar x t (.inr j)) :=
    hasSum_sum (fun j _ =>
      (ladder_terms_summable ι c g hbar hH hb ht hq x true false j).hasSum.const_smul (C t i j))
  have he : (fun k =>
      inclusion ι (lowering ι true i
        (alphabetHamiltonian ι (c t) (dysonTerm ι c g hbar k t x))) -
      inclusion ι (alphabetHamiltonian ι (c t)
        (lowering ι true i (dysonTerm ι c g hbar k t x)))) =
      (fun k => (∑ j, A t i j • inclusion ι
        (lowering ι true j (dysonTerm ι c g hbar k t x))) +
        (∑ j, C t i j • inclusion ι
          (raising ι false j (dysonTerm ι c g hbar k t x)))) := by
    funext k
    rw [← map_sub]
    change inclusion ι (lowering ι true i (Hcore ι (A t) (B t) (C t) (nu t) _) -
      Hcore ι (A t) (B t) (C t) (nu t) (lowering ι true i _)) = _
    rw [loweringA_Hcore_commutator]
    simp (config := {congrConsts := false}) only [map_add,map_sum,map_smul]
  rw [he] at hdiff
  exact hdiff.unique (ha.add hc)

theorem raisingB_commutatorSeries (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ)
    (g hbar : ℝ) {H T t : ℝ} (hH : 0≤H)
    (hb : ∀ e u, u∈Icc 0 T → ‖sourceCoefficient ι A B C nu u e‖≤H)
    (ht : t∈Icc 0 T) (hq : radiusParameter ι g hbar H T<1)
    (i : ι) (x : JointCore ι) :
    commutatorSeries ι (sourceCoefficient ι A B C nu) g hbar true false i x t =
      -(∑ j, star (C t j i) • nambuSeries ι (sourceCoefficient ι A B C nu) g hbar x t (.inl j)) -
      (∑ j, B t j i • nambuSeries ι (sourceCoefficient ι A B C nu) g hbar x t (.inr j)) := by
  let c := sourceCoefficient ι A B C nu
  have hdiff : HasSum (fun k =>
      inclusion ι (raising ι false i
        (alphabetHamiltonian ι (c t) (dysonTerm ι c g hbar k t x))) -
      inclusion ι (alphabetHamiltonian ι (c t)
        (raising ι false i (dysonTerm ι c g hbar k t x))))
      (commutatorSeries ι c g hbar true false i x t) :=
    (ladder_generator_terms_summable ι c g hbar hH hb ht hq x true false i).hasSum.sub
      (hamiltonian_ladder_terms_summable ι c g hbar hH hb ht hq x true false i).hasSum
  have ha : HasSum (fun k => ∑ j, star (C t j i) •
      inclusion ι (lowering ι true j (dysonTerm ι c g hbar k t x)))
      (∑ j, star (C t j i) • nambuSeries ι c g hbar x t (.inl j)) :=
    hasSum_sum (fun j _ =>
      (ladder_terms_summable ι c g hbar hH hb ht hq x false true j).hasSum.const_smul (star (C t j i)))
  have hb' : HasSum (fun k => ∑ j, B t j i •
      inclusion ι (raising ι false j (dysonTerm ι c g hbar k t x)))
      (∑ j, B t j i • nambuSeries ι c g hbar x t (.inr j)) :=
    hasSum_sum (fun j _ =>
      (ladder_terms_summable ι c g hbar hH hb ht hq x true false j).hasSum.const_smul (B t j i))
  have he : (fun k =>
      inclusion ι (raising ι false i
        (alphabetHamiltonian ι (c t) (dysonTerm ι c g hbar k t x))) -
      inclusion ι (alphabetHamiltonian ι (c t)
        (raising ι false i (dysonTerm ι c g hbar k t x)))) =
      (fun k => -(∑ j, star (C t j i) • inclusion ι
        (lowering ι true j (dysonTerm ι c g hbar k t x))) -
        (∑ j, B t j i • inclusion ι
          (raising ι false j (dysonTerm ι c g hbar k t x)))) := by
    funext k
    rw [← map_sub]
    change inclusion ι (raising ι false i (Hcore ι (A t) (B t) (C t) (nu t) _) -
      Hcore ι (A t) (B t) (C t) (nu t) (raising ι false i _)) = _
    rw [raisingB_Hcore_commutator]
    simp (config := {congrConsts := false}) only [map_sub,map_neg,map_sum,map_smul]
  rw [he] at hdiff
  exact hdiff.unique (ha.neg.sub hb')

theorem nambuPairing_continuousOn (c : ℝ → Alphabet ι → ℂ)
    (hc : ∀ e, Continuous (fun t => c t e))
    {H T : ℝ} (hH : 0≤H) (hT : 0≤T)
    (hb : ∀ e u, u∈Icc 0 T → ‖c u e‖≤H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T<1) (x y : JointCore ι) :
    ContinuousOn (nambuPairing ι c g hbar x y) (Icc 0 T) := by
  apply continuousOn_pi.mpr
  intro i
  cases i with
  | inl i => exact weakLadderPairing_continuousOn ι c hc hH hT hb g hbar hq false true i x y
  | inr i => exact weakLadderPairing_continuousOn ι c hc hH hT hb g hbar hq true false i x y

theorem nambuPairing_hasDerivAt (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ)
    (hc : ∀ e, Continuous (fun t => sourceCoefficient ι A B C nu t e))
    (hsym : ∀ u e, star (sourceCoefficient ι A B C nu u e)=
      sourceCoefficient ι A B C nu u (adjointLetter ι e))
    {H T t : ℝ} (hH : 0≤H)
    (hb : ∀ e u, u∈Icc 0 T → ‖sourceCoefficient ι A B C nu u e‖≤H)
    (ht : t∈Ioo 0 T) (g hbar : ℝ) (hq : radiusParameter ι g hbar H T<1)
    (x y : JointCore ι) :
    HasDerivAt (nambuPairing ι (sourceCoefficient ι A B C nu) g hbar x y)
      (rate g hbar • matrixAction (nambuMatrix ι (A t) (B t) (C t))
        (nambuPairing ι (sourceCoefficient ι A B C nu) g hbar x y t)) t := by
  apply hasDerivAt_pi.mpr
  intro i
  have htcc : t∈Icc 0 T := ⟨le_of_lt ht.1,le_of_lt ht.2⟩
  cases i with
  | inl i =>
    have h := weakLadderPairing_hasDerivAt ι (sourceCoefficient ι A B C nu) hc hsym
      hH hb ht g hbar hq false true i x y
    rw [loweringA_commutatorSeries ι A B C nu g hbar hH hb htcc hq] at h
    simpa (config := {congrConsts := false}) only [matrixAction,Fintype.sum_sum_type,nambuMatrix,nambuPairing,nambuSeries,
      weakLadderPairing,Pi.smul_apply,smul_eq_mul,inner_add_right,inner_sum,
      inner_smul_right,mul_add,Finset.mul_sum] using h
  | inr i =>
    have h := weakLadderPairing_hasDerivAt ι (sourceCoefficient ι A B C nu) hc hsym
      hH hb ht g hbar hq true false i x y
    rw [raisingB_commutatorSeries ι A B C nu g hbar hH hb htcc hq] at h
    simpa (config := {congrConsts := false}) only [matrixAction,Fintype.sum_sum_type,nambuMatrix,nambuPairing,nambuSeries,
      weakLadderPairing,Pi.smul_apply,smul_eq_mul,inner_sub_right,inner_add_right,inner_neg_right,
      inner_sum,inner_smul_right,mul_sub,mul_neg,neg_mul,Finset.mul_sum,
      Finset.sum_neg_distrib,sub_eq_add_neg] using h

/-- The actual probe columns solve the finite Nambu system; combined with
probeFundamental_initial this is a constructed fundamental matrix. -/
theorem probeFundamental_column_hasDerivAt (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ)
    (hc : ∀ e, Continuous (fun t => sourceCoefficient ι A B C nu t e))
    (hsym : ∀ u e, star (sourceCoefficient ι A B C nu u e)=
      sourceCoefficient ι A B C nu u (adjointLetter ι e))
    {H T t : ℝ} (hH : 0≤H)
    (hb : ∀ e u, u∈Icc 0 T → ‖sourceCoefficient ι A B C nu u e‖≤H)
    (ht : t∈Ioo 0 T) (g hbar : ℝ) (hq : radiusParameter ι g hbar H T<1)
    (j : NambuIndex ι) :
    HasDerivAt (fun s i => probeFundamental ι (sourceCoefficient ι A B C nu) g hbar s i j)
      (rate g hbar • matrixAction (nambuMatrix ι (A t) (B t) (C t))
        (fun i => probeFundamental ι (sourceCoefficient ι A B C nu) g hbar t i j)) t :=
  nambuPairing_hasDerivAt ι A B C nu hc hsym hH hb ht g hbar hq
    (probeLeft ι j) (probeRight ι j)

private theorem unit_ne_zero (i : ι) : unit ι i≠0 := by
  intro h
  have hh := congrFun h i
  simp (config := {congrConsts := false}) [ActualGaussianCore.unit] at hh

private theorem unit_eq_unit_iff (i j : ι) : unit ι i=unit ι j ↔ i=j := by
  constructor
  · intro h
    by_contra hij
    have hh := congrFun h i
    simp (config := {congrConsts := false}) [ActualGaussianCore.unit,Pi.single_apply,hij,Ne.symm hij] at hh
  · rintro rfl
    rfl

private theorem root_zero : root 0=0 := by
  change (Real.sqrt ((0 : ℕ) : ℝ) : ℂ)=0
  norm_num

private theorem root_one : root 1=1 := by
  change (Real.sqrt ((1 : ℕ) : ℝ) : ℂ)=1
  norm_num

theorem probeFundamental_initial (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    (i j : NambuIndex ι) : probeFundamental ι c g hbar 0 i j = if i=j then 1 else 0 := by
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp (config := {congrConsts := false}) only [probeFundamental,nambuPairing,probeLeft,probeRight,weakLadderPairing_initial]
      rw [show inclusion ι (vacuumCore ι)=lp.single 2 (0,0) 1 from inclusion_single ι _ _]
      simp (config := {congrConsts := false}) [lp.inner_single_left,RCLike.inner_apply',inclusion_apply,ladder,lowering_coordinate,
        entry,up,oneACore,Finsupp.single_apply,root_one,unit_eq_unit_iff,eq_comm]
    | inr j =>
      simp (config := {congrConsts := false}) only [probeFundamental,nambuPairing,probeLeft,probeRight,weakLadderPairing_initial]
      rw [show inclusion ι (oneBCore ι j)=lp.single 2 (0,unit ι j) 1 from inclusion_single ι _ _]
      simp (config := {congrConsts := false}) [lp.inner_single_left,RCLike.inner_apply',inclusion_apply,ladder,lowering_coordinate,
        entry,up,vacuumCore,Finsupp.single_apply,root_one,unit_ne_zero]
  | inr i =>
    cases j with
    | inl j =>
      simp (config := {congrConsts := false}) only [probeFundamental,nambuPairing,probeLeft,probeRight,weakLadderPairing_initial]
      rw [show inclusion ι (vacuumCore ι)=lp.single 2 (0,0) 1 from inclusion_single ι _ _]
      simp (config := {congrConsts := false}) [lp.inner_single_left,RCLike.inner_apply',inclusion_apply,ladder,raising_coordinate,
        entry,root_zero]
    | inr j =>
      simp (config := {congrConsts := false}) only [probeFundamental,nambuPairing,probeLeft,probeRight,weakLadderPairing_initial]
      rw [show inclusion ι (oneBCore ι j)=lp.single 2 (0,unit ι j) 1 from inclusion_single ι _ _]
      by_cases hij : i=j
      · subst j
        simp (config := {congrConsts := false}) [lp.inner_single_left,RCLike.inner_apply',inclusion_apply,ladder,raising_coordinate,
          entry,down,ActualGaussianCore.unit,Pi.single_apply,vacuumCore,Finsupp.single_apply,root_one]
      · simp (config := {congrConsts := false}) [lp.inner_single_left,RCLike.inner_apply',inclusion_apply,ladder,raising_coordinate,
          entry,ActualGaussianCore.unit,Pi.single_apply,hij,Ne.symm hij,root_zero]

def nambuAlphabetInjection : NambuIndex ι → Alphabet ι
  | .inl i => some (.numberA,i,i)
  | .inr i => some (.numberB,i,i)

theorem nambuAlphabetInjection_injective : Function.Injective (nambuAlphabetInjection ι) := by
  intro i j hij
  cases i <;> cases j <;> simp_all (config := {congrConsts := false}) [nambuAlphabetInjection,Prod.mk.injEq]

theorem nambu_radius_small {g hbar H T : ℝ} (hH : 0≤H) (hT : 0≤T)
    (hq : radiusParameter ι g hbar H T<1) :
    (‖rate g hbar‖*(Fintype.card (NambuIndex ι) : ℝ)*H)*T<1 := by
  have hcard : (Fintype.card (NambuIndex ι) : ℝ) ≤ (Fintype.card (Alphabet ι) : ℝ) := by
    exact_mod_cast Fintype.card_le_of_injective (nambuAlphabetInjection ι)
      (nambuAlphabetInjection_injective ι)
  let v := (Fintype.card (Alphabet ι) : ℝ)*‖rate g hbar‖*H*T
  have hv0 : 0≤v := by dsimp [v]; positivity
  have hv : 2*v<1 := by
    simpa (config := {congrConsts := false}) only [v,radiusParameter,mul_assoc,mul_comm,mul_left_comm] using hq
  have hK : (‖rate g hbar‖*(Fintype.card (NambuIndex ι) : ℝ)*H)*T≤v := by
    dsimp [v]
    calc
      _ ≤ (‖rate g hbar‖*(Fintype.card (Alphabet ι) : ℝ)*H)*T := by gcongr
      _ = _ := by ring
  exact lt_of_le_of_lt hK (by linarith)

theorem nambuMatrix_continuousOn (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ)
    (hc : ∀ e, Continuous (fun t => sourceCoefficient ι A B C nu t e)) (T : ℝ)
    (i j : NambuIndex ι) :
    ContinuousOn (fun t => nambuMatrix ι (A t) (B t) (C t) i j) (Icc 0 T) := by
  cases i <;> cases j
  · exact (hc (some (.numberA,_,_))).continuousOn
  · exact (hc (some (.pairCreate,_,_))).continuousOn
  · exact (hc (some (.pairAnnihilate,_,_))).neg.continuousOn
  · exact (hc (some (.numberB,_,_))).neg.continuousOn

theorem nambuMatrix_bound (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ)
    {H T t : ℝ}
    (hb : ∀ e u, u∈Icc 0 T → ‖sourceCoefficient ι A B C nu u e‖≤H)
    (ht : t∈Icc 0 T) (i j : NambuIndex ι) :
    ‖nambuMatrix ι (A t) (B t) (C t) i j‖≤H := by
  cases i <;> cases j
  · exact hb (some (.numberA,_,_)) t ht
  · exact hb (some (.pairCreate,_,_)) t ht
  · simpa (config := {congrConsts := false}) only [nambuMatrix,norm_neg] using hb (some (.pairAnnihilate,_,_)) t ht
  · simpa (config := {congrConsts := false}) only [nambuMatrix,norm_neg] using hb (some (.numberB,_,_)) t ht

def initialPairing (x y : JointCore ι) (i : NambuIndex ι) : ℂ :=
  inner ℂ (inclusion ι x) (inclusion ι (nambuLadder ι i y))

def reconstructedPairing (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    (x y : JointCore ι) (t : ℝ) (i : NambuIndex ι) : ℂ :=
  ∑ j, probeFundamental ι c g hbar t i j * initialPairing ι x y j

theorem reconstructedPairing_initial (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    (x y : JointCore ι) :
    reconstructedPairing ι c g hbar x y 0 = nambuPairing ι c g hbar x y 0 := by
  funext i
  cases i <;>
    simp (config := {congrConsts := false}) [reconstructedPairing,probeFundamental_initial,nambuPairing,initialPairing,
      nambuLadder,weakLadderPairing_initial,ladder]

theorem reconstructedPairing_continuousOn (c : ℝ → Alphabet ι → ℂ)
    (hc : ∀ e, Continuous (fun t => c t e))
    {H T : ℝ} (hH : 0≤H) (hT : 0≤T)
    (hb : ∀ e u, u∈Icc 0 T → ‖c u e‖≤H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T<1) (x y : JointCore ι) :
    ContinuousOn (reconstructedPairing ι c g hbar x y) (Icc 0 T) := by
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_finset_sum
  intro j _
  have h := nambuPairing_continuousOn ι c hc hH hT hb g hbar hq
    (probeLeft ι j) (probeRight ι j)
  exact ((continuous_apply i).comp_continuousOn h).mul continuousOn_const

theorem reconstructedPairing_hasDerivAt (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ)
    (hc : ∀ e, Continuous (fun t => sourceCoefficient ι A B C nu t e))
    (hsym : ∀ u e, star (sourceCoefficient ι A B C nu u e)=
      sourceCoefficient ι A B C nu u (adjointLetter ι e))
    {H T t : ℝ} (hH : 0≤H)
    (hb : ∀ e u, u∈Icc 0 T → ‖sourceCoefficient ι A B C nu u e‖≤H)
    (ht : t∈Ioo 0 T) (g hbar : ℝ) (hq : radiusParameter ι g hbar H T<1)
    (x y : JointCore ι) :
    HasDerivAt (reconstructedPairing ι (sourceCoefficient ι A B C nu) g hbar x y)
      (rate g hbar • matrixAction (nambuMatrix ι (A t) (B t) (C t))
        (reconstructedPairing ι (sourceCoefficient ι A B C nu) g hbar x y t)) t := by
  let c := sourceCoefficient ι A B C nu
  apply hasDerivAt_pi.mpr
  intro i
  have hcols : ∀ j : NambuIndex ι,
      HasDerivAt (fun s => probeFundamental ι c g hbar s i j * initialPairing ι x y j)
        ((rate g hbar * (∑ k, nambuMatrix ι (A t) (B t) (C t) i k *
          probeFundamental ι c g hbar t k j))*initialPairing ι x y j) t := by
    intro j
    have h := hasDerivAt_pi.mp (nambuPairing_hasDerivAt ι A B C nu hc hsym hH hb ht
      g hbar hq (probeLeft ι j) (probeRight ι j)) i
    exact h.mul_const _
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hcols j)
  have he : (∑ j, (rate g hbar * (∑ k, nambuMatrix ι (A t) (B t) (C t) i k *
      probeFundamental ι c g hbar t k j))*initialPairing ι x y j) =
      rate g hbar * (∑ k, nambuMatrix ι (A t) (B t) (C t) i k *
        reconstructedPairing ι c g hbar x y t k) := by
    simp (config := {congrConsts := false}) only [reconstructedPairing,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he] at hs
  exact hs

/-- Actual finite Nambu intertwining on ALL joint-core pairings, with S
defined by the constructed vacuum/one-excitation trajectories above. -/
theorem actual_nambu_weak_intertwining (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ)
    (hc : ∀ e, Continuous (fun t => sourceCoefficient ι A B C nu t e))
    (hsym : ∀ u e, star (sourceCoefficient ι A B C nu u e)=
      sourceCoefficient ι A B C nu u (adjointLetter ι e))
    {H T t : ℝ} (hH : 0≤H) (hT : 0≤T)
    (hb : ∀ e u, u∈Icc 0 T → ‖sourceCoefficient ι A B C nu u e‖≤H)
    (ht : t∈Icc 0 T) (g hbar : ℝ) (hq : radiusParameter ι g hbar H T<1)
    (x y : JointCore ι) (i : NambuIndex ι) :
    nambuPairing ι (sourceCoefficient ι A B C nu) g hbar x y t i =
      ∑ j, probeFundamental ι (sourceCoefficient ι A B C nu) g hbar t i j *
        initialPairing ι x y j := by
  let c := sourceCoefficient ι A B C nu
  have h := linear_system_unique_small (rate g hbar) hH hT
    (nambu_radius_small ι hH hT hq)
    (nambuMatrix_continuousOn ι A B C nu hc T)
    (fun t ht i j => nambuMatrix_bound ι A B C nu hb ht i j)
    (nambuPairing_continuousOn ι c hc hH hT hb g hbar hq x y)
    (reconstructedPairing_continuousOn ι c hc hH hT hb g hbar hq x y)
    (fun t ht => nambuPairing_hasDerivAt ι A B C nu hc hsym hH hb ht g hbar hq x y)
    (fun t ht => reconstructedPairing_hasDerivAt ι A B C nu hc hsym hH hb ht g hbar hq x y)
    (reconstructedPairing_initial ι c g hbar x y).symm
  exact congrFun (h t ht) i

def adjointNambuLadder : NambuIndex ι → (JointCore ι →ₗ[ℂ] JointCore ι)
  | .inl i => raising ι true i
  | .inr i => lowering ι false i

theorem conjugate_initialPairing (x y : JointCore ι) (j : NambuIndex ι) :
    star (initialPairing ι x y j) =
      inner ℂ (inclusion ι y) (inclusion ι (adjointNambuLadder ι j x)) := by
  cases j with
  | inl j =>
    change (starRingEnd ℂ) (inner ℂ (inclusion ι x) (inclusion ι (lowering ι true j y))) = _
    rw [inner_conj_symm]
    exact lowering_raising_inner ι true j y x
  | inr j =>
    change (starRingEnd ℂ) (inner ℂ (inclusion ι x) (inclusion ι (raising ι false j y))) = _
    rw [inner_conj_symm]
    exact raising_lowering_inner ι false j y x

def adjointInputCore (c : ℝ → Alphabet ι → ℂ) (g hbar T : ℝ)
    (i : ι) (x : JointCore ι) : JointCore ι :=
  ∑ j, star (probeFundamental ι c g hbar T (.inl i) j) • adjointNambuLadder ι j x

/-- Actual particle-creator intertwining on ALL joint core inputs. Its
left-hand unbounded graph is earned; density uses the actual unitary inverse. -/
theorem creationBasis_intertwining (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ)
    (hc : ∀ e, Continuous (fun t => sourceCoefficient ι A B C nu t e))
    (hsym : ∀ u e, star (sourceCoefficient ι A B C nu u e)=
      sourceCoefficient ι A B C nu u (adjointLetter ι e))
    {H T : ℝ} (hH : 0≤H) (hT : 0≤T)
    (hb : ∀ e u, u∈Icc 0 T → ‖sourceCoefficient ι A B C nu u e‖≤H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T<1) (i : ι) (x : JointCore ι) :
    ladderSeries ι (sourceCoefficient ι A B C nu) g hbar true true i x T =
      dysonUnitary ι (sourceCoefficient ι A B C nu) hc hsym hH hT hb g hbar hq
        (inclusion ι (adjointInputCore ι (sourceCoefficient ι A B C nu) g hbar T i x)) := by
  let c := sourceCoefficient ι A B C nu
  let U := dysonUnitary ι c hc hsym hH hT hb g hbar hq
  have hbra : ∀ z : JointCore ι,
      inner ℂ (U (inclusion ι z)) (ladderSeries ι c g hbar true true i x T) =
      inner ℂ (U (inclusion ι z)) (U (inclusion ι (adjointInputCore ι c g hbar T i x))) := by
    intro z
    have hweak := actual_nambu_weak_intertwining ι A B C nu hc hsym hH hT hb
      ⟨hT,le_rfl⟩ g hbar hq x z (.inl i)
    have hconj :
        inner ℂ (ladderSeries ι c g hbar false true i z T) (dysonCurve ι c g hbar x T) =
        ∑ j, star (probeFundamental ι c g hbar T (.inl i) j) *
          inner ℂ (inclusion ι z) (inclusion ι (adjointNambuLadder ι j x)) := by
      have h := congrArg (starRingEnd ℂ) hweak
      have hj : ∀ j, (starRingEnd ℂ) (initialPairing ι x z j) =
          inner ℂ (inclusion ι z) (inclusion ι (adjointNambuLadder ι j x)) :=
        fun j => conjugate_initialPairing ι x z j
      simpa (config := {congrConsts := false}) only [nambuPairing,weakLadderPairing,inner_conj_symm,map_sum,map_mul,hj] using h
    have hmove := ladderGraph_adjoint ι false true i
      (dysonCurve_mem_ladderGraph ι c g hbar hH hb ⟨hT,le_rfl⟩ hq z false true i)
      (dysonCurve_mem_ladderGraph ι c g hbar hH hb ⟨hT,le_rfl⟩ hq x true true i)
    rw [hmove] at hconj
    rw [U.inner_map_map]
    change inner ℂ (dysonUnitary ι c hc hsym hH hT hb g hbar hq (inclusion ι z))
      (ladderSeries ι c g hbar true true i x T) = _
    rw [dysonUnitary_on_core]
    simpa (config := {congrConsts := false}) only [adjointInputCore,map_sum,map_smul,inner_sum,inner_smul_right] using hconj
  apply ext_inner_left ℂ
  intro v
  have hall : ∀ w : Hilbert ι,
      inner ℂ (U w) (ladderSeries ι c g hbar true true i x T) =
      inner ℂ (U w) (U (inclusion ι (adjointInputCore ι c g hbar T i x))) := by
    intro w
    refine (inclusion_dense ι).induction_on w
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro z
    exact hbra z
  simpa (config := {congrConsts := false}) only [U.apply_symm_apply] using hall (U.symm v)

/-- Actual alpha-dagger / beta-dagger test maps, extracted from the
constructed probe matrix rather than supplied in a CCR record. -/
def creationBlock (particle : Bool) (c : ℝ → Alphabet ι → ℂ) (g hbar T : ℝ) :
    (ι → ℂ) →ₗ[ℂ] (ι → ℂ) where
  toFun f j := ∑ i, star (probeFundamental ι c g hbar T (.inl i)
    (if particle then .inl j else .inr j)) * f i
  map_add' f h := by
    funext j
    simp (config := {congrConsts := false}) only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' z f := by
    funext j
    simp (config := {congrConsts := false}) only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem creation_packaging (c : ℝ → Alphabet ι → ℂ) (g hbar T : ℝ)
    (f : ι → ℂ) (x : JointCore ι) :
    (∑ i, f i • adjointInputCore ι c g hbar T i x) =
      createA ι (creationBlock ι true c g hbar T f) x +
        annihilateB ι (creationBlock ι false c g hbar T f) x := by
  have hpart : ∀ particle : Bool,
      (∑ i, ∑ j, (f i * star (probeFundamental ι c g hbar T (.inl i)
          (if particle then .inl j else .inr j))) •
        (if particle then raising ι true j x else lowering ι false j x)) =
      ∑ j, (creationBlock ι particle c g hbar T f j) •
        (if particle then raising ι true j x else lowering ι false j x) := by
    intro particle
    simp (config := {congrConsts := false}) only [creationBlock,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    ring
  simp (config := {congrConsts := false}) only [adjointInputCore,Fintype.sum_sum_type,adjointNambuLadder,smul_add,
    Finset.smul_sum,smul_smul,Finset.sum_add_distrib,createA,annihilateB,
    LinearMap.sum_apply,LinearMap.smul_apply,← raising_particle_eq,← lowering_antiparticle_eq]
  exact congrArg₂ (fun u v : JointCore ι => u+v) (hpart true) (hpart false)

theorem particleCreationSeries_intertwining (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ)
    (hc : ∀ e, Continuous (fun t => sourceCoefficient ι A B C nu t e))
    (hsym : ∀ u e, star (sourceCoefficient ι A B C nu u e)=
      sourceCoefficient ι A B C nu u (adjointLetter ι e))
    {H T : ℝ} (hH : 0≤H) (hT : 0≤T)
    (hb : ∀ e u, u∈Icc 0 T → ‖sourceCoefficient ι A B C nu u e‖≤H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T<1)
    (f : ι → ℂ) (x : JointCore ι) :
    particleCreationSeries ι (sourceCoefficient ι A B C nu) g hbar f x T =
      dysonUnitary ι (sourceCoefficient ι A B C nu) hc hsym hH hT hb g hbar hq
        (inclusion ι (createA ι
          (creationBlock ι true (sourceCoefficient ι A B C nu) g hbar T f) x +
          annihilateB ι (creationBlock ι false (sourceCoefficient ι A B C nu) g hbar T f) x)) := by
  let c := sourceCoefficient ι A B C nu
  calc
    _ = ∑ i, f i • dysonUnitary ι c hc hsym hH hT hb g hbar hq
        (inclusion ι (adjointInputCore ι c g hbar T i x)) := by
      simp (config := {congrConsts := false}) only [c,particleCreationSeries,
        creationBasis_intertwining ι A B C nu hc hsym hH hT hb g hbar hq]
    _ = dysonUnitary ι c hc hsym hH hT hb g hbar hq
        (inclusion ι (∑ i, f i • adjointInputCore ι c g hbar T i x)) := by
      simp (config := {congrConsts := false}) only [map_sum,map_smul]
    _ = _ := by rw [creation_packaging]

/-- Exact canonical P6348 CreationCCR for the ACTUAL constructed unitary.
All joint-core inputs, arbitrary one-particle tests and ALL output coords.
No implementing-unitary, S, CCR, domain or desired sandwich premise. -/
theorem actual_source_CreationCCR (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ)
    (hc : ∀ e, Continuous (fun t => sourceCoefficient ι A B C nu t e))
    (hsym : ∀ u e, star (sourceCoefficient ι A B C nu u e)=
      sourceCoefficient ι A B C nu u (adjointLetter ι e))
    {H T : ℝ} (hH : 0≤H) (hT : 0≤T)
    (hb : ∀ e u, u∈Icc 0 T → ‖sourceCoefficient ι A B C nu u e‖≤H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T<1) :
    ActualGaussianCore.CreationCCR ι
      (dysonUnitary ι (sourceCoefficient ι A B C nu) hc hsym hH hT hb g hbar hq)
      (creationBlock ι true (sourceCoefficient ι A B C nu) g hbar T)
      (creationBlock ι false (sourceCoefficient ι A B C nu) g hbar T) := by
  intro f x q r
  have hcoord := particleCreationSeries_unitary_coordinate ι
    (sourceCoefficient ι A B C nu) hc hsym hH hT hb g hbar hq f x q r
  have hvec := particleCreationSeries_intertwining ι A B C nu hc hsym hH hT hb g hbar hq f x
  exact hcoord.symm.trans (congrArg (fun v : Hilbert ι => v (q,r)) hvec)

theorem sourceDysonUnitary_CreationCCR (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ)
    (hAc : ∀ i j, Continuous (fun t => A t i j))
    (hBc : ∀ i j, Continuous (fun t => B t i j))
    (hCc : ∀ i j, Continuous (fun t => C t i j)) (hnuc : Continuous nu)
    (hA : ∀ t i j, star (A t i j)=A t j i)
    (hB : ∀ t i j, star (B t i j)=B t j i)
    {H T : ℝ} (hH : 0≤H) (hT : 0≤T)
    (hb : ∀ e t, t∈Icc 0 T → ‖sourceCoefficient ι A B C nu t e‖≤H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T<1) :
    ActualGaussianCore.CreationCCR ι
      (sourceDysonUnitary ι A B C nu hAc hBc hCc hnuc hA hB hH hT hb g hbar hq)
      (creationBlock ι true (sourceCoefficient ι A B C nu) g hbar T)
      (creationBlock ι false (sourceCoefficient ι A B C nu) g hbar T) :=
  actual_source_CreationCCR ι A B C nu
    (sourceCoefficient_continuous ι A B C nu hAc hBc hCc hnuc)
    (sourceCoefficient_adjoint ι A B C nu hA hB) hH hT hb g hbar hq

/-- Finite-interval source adapter: SAME actual constructor, without extra
global continuity or Hermiticity hypotheses on the physical data. -/
theorem sourceDysonUnitaryOnInterval_CreationCCR
    (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ)
    {H T : ℝ} (hH : 0≤H) (hT : 0≤T)
    (hAc : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 T))
    (hBc : ∀ i j, ContinuousOn (fun t => B t i j) (Icc 0 T))
    (hCc : ∀ i j, ContinuousOn (fun t => C t i j) (Icc 0 T))
    (hnuc : ContinuousOn nu (Icc 0 T))
    (hA : ∀ t, t∈Icc 0 T → ∀ i j, star (A t i j)=A t j i)
    (hB : ∀ t, t∈Icc 0 T → ∀ i j, star (B t i j)=B t j i)
    (hb : ∀ e t, t∈Icc 0 T → ‖sourceCoefficient ι A B C nu t e‖≤H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T<1) :
    ActualGaussianCore.CreationCCR ι
      (sourceDysonUnitaryOnInterval ι A B C nu hH hT hAc hBc hCc hnuc hA hB hb g hbar hq)
      (creationBlock ι true (intervalCoefficient ι (sourceCoefficient ι A B C nu) T) g hbar T)
      (creationBlock ι false (intervalCoefficient ι (sourceCoefficient ι A B C nu) T) g hbar T) := by
  let A' : ℝ → ι → ι → ℂ := fun u => A (intervalTime T u)
  let B' : ℝ → ι → ι → ℂ := fun u => B (intervalTime T u)
  let C' : ℝ → ι → ι → ℂ := fun u => C (intervalTime T u)
  let nu' : ℝ → ℝ := fun u => nu (intervalTime T u)
  have hc : ∀ e, Continuous (fun u => sourceCoefficient ι A' B' C' nu' u e) := by
    intro e
    exact intervalCoefficient_continuous ι (sourceCoefficient ι A B C nu) hT
      (sourceCoefficient_continuousOn ι A B C nu hAc hBc hCc hnuc) e
  have hsym : ∀ u e, star (sourceCoefficient ι A' B' C' nu' u e)=
      sourceCoefficient ι A' B' C' nu' u (adjointLetter ι e) :=
    sourceCoefficient_adjoint ι A' B' C' nu'
      (fun u i j => hA (intervalTime T u) (intervalTime_mem hT u) i j)
      (fun u i j => hB (intervalTime T u) (intervalTime_mem hT u) i j)
  have hbound : ∀ e u, u∈Icc 0 T → ‖sourceCoefficient ι A' B' C' nu' u e‖≤H :=
    fun e u _ => hb e (intervalTime T u) (intervalTime_mem hT u)
  exact actual_source_CreationCCR ι A' B' C' nu' hc hsym hH hT hbound g hbar hq

end SixBirdsQGGR.Literature.ActualDysonCCR
end

/- Assembled from archived-development-record -/
/-! Actual quadratic charge conservation and the exact VacuumCharge return.
No supplied charge law, propagator, CCR, cap, recurrence or vacuum amplitude.
SOURCE ONLY: ROOT alone compiles. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Topology
open Set

namespace SixBirdsQGGR.Literature.ActualDysonCCR.Charge
open ActualGaussianCore ActualQuadraticCore ActualDysonEvolution

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- Natural offset encoding of one actual particle-minus-antiparticle sector.
Offsets are auxiliary arithmetic parameters, never occupation caps. -/
def Sector (u v : ℕ) (x : JointCore ι) : Prop :=
  ∀ q, weight ι q.1 + v ≠ weight ι q.2 + u → x q = 0

private theorem root_zero : root 0 = 0 := by
  change (Real.sqrt ((0 : ℕ) : ℝ) : ℂ) = 0
  norm_num

private theorem weight_sub_unit (p : Occ ι) (i : ι) (hi : p i ≠ 0) :
    weight ι (p-unit ι i) + 1 = weight ι p := by
  have h := weight_add_unit ι (p-unit ι i) i
  rw [sub_unit_add_unit ι p i hi] at h
  exact h.symm

private theorem sector_shift_cancel {u v : ℕ} {x : JointCore ι}
    (hx : Sector ι (u+1) (v+1) x) : Sector ι u v x := by
  intro q hq
  apply hx q
  intro h
  apply hq
  omega

private theorem raisingA_sector {u v : ℕ} {x : JointCore ι}
    (hx : Sector ι u v x) (i : ι) : Sector ι (u+1) v (raising ι true i x) := by
  intro q hq
  rw [raising_coordinate]
  change root (q.1 i) * x (q.1-unit ι i,q.2) = 0
  by_cases hi : q.1 i = 0
  · rw [hi,root_zero,zero_mul]
  · have hw := weight_sub_unit ι q.1 i hi
    have hneq : weight ι (q.1-unit ι i) + v ≠ weight ι q.2 + u := by
      intro h
      apply hq
      omega
    rw [hx _ hneq,mul_zero]

private theorem raisingB_sector {u v : ℕ} {x : JointCore ι}
    (hx : Sector ι u v x) (i : ι) : Sector ι u (v+1) (raising ι false i x) := by
  intro q hq
  rw [raising_coordinate]
  change root (q.2 i) * x (q.1,q.2-unit ι i) = 0
  by_cases hi : q.2 i = 0
  · rw [hi,root_zero,zero_mul]
  · have hw := weight_sub_unit ι q.2 i hi
    have hneq : weight ι q.1 + v ≠ weight ι (q.2-unit ι i) + u := by
      intro h
      apply hq
      omega
    rw [hx _ hneq,mul_zero]

private theorem loweringA_sector {u v : ℕ} {x : JointCore ι}
    (hx : Sector ι u v x) (i : ι) : Sector ι u (v+1) (lowering ι true i x) := by
  intro q hq
  rw [lowering_coordinate]
  change root (q.1 i+1) * x (q.1+unit ι i,q.2) = 0
  have hw := weight_add_unit ι q.1 i
  have hneq : weight ι (q.1+unit ι i) + v ≠ weight ι q.2 + u := by
    intro h
    apply hq
    omega
  rw [hx _ hneq,mul_zero]

private theorem loweringB_sector {u v : ℕ} {x : JointCore ι}
    (hx : Sector ι u v x) (i : ι) : Sector ι (u+1) v (lowering ι false i x) := by
  intro q hq
  rw [lowering_coordinate]
  change root (q.2 i+1) * x (q.1,q.2+unit ι i) = 0
  have hw := weight_add_unit ι q.2 i
  have hneq : weight ι q.1 + v ≠ weight ι (q.2+unit ι i) + u := by
    intro h
    apply hq
    omega
  rw [hx _ hneq,mul_zero]

/-- Each literal number/pair monomial preserves the same actual charge sector.
Both pair creation and pair annihilation are included. -/
theorem monomial_sector {u v : ℕ} {x : JointCore ι}
    (hx : Sector ι u v x) (e : Alphabet ι) : Sector ι u v (monomial ι e x) := by
  cases e with
  | none => exact hx
  | some e =>
    rcases e with ⟨k,i,j⟩
    cases k with
    | numberA =>
      change Sector ι u v (raising ι true i (lowering ι true j x))
      exact sector_shift_cancel ι (raisingA_sector ι (loweringA_sector ι hx j) i)
    | numberB =>
      change Sector ι u v (raising ι false i (lowering ι false j x))
      exact sector_shift_cancel ι (raisingB_sector ι (loweringB_sector ι hx j) i)
    | pairCreate =>
      change Sector ι u v (raising ι true i (raising ι false j x))
      exact sector_shift_cancel ι (raisingA_sector ι (raisingB_sector ι hx j) i)
    | pairAnnihilate =>
      change Sector ι u v (lowering ι false j (lowering ι true i x))
      exact sector_shift_cancel ι (loweringB_sector ι (loweringA_sector ι hx i) j)

theorem Hcore_sector (A B C : ι → ι → ℂ) (nu : ℝ)
    {u v : ℕ} {x : JointCore ι} (hx : Sector ι u v x) :
    Sector ι u v (Hcore ι A B C nu x) := by
  intro q hq
  simp (config := {congrConsts := false}) only [Hcore,LinearMap.sum_apply,LinearMap.smul_apply,
    Finsupp.finset_sum_apply,Finsupp.smul_apply,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro e _
  rw [monomial_sector ι hx e q hq,mul_zero]

theorem wordAction_sector {u v : ℕ} {x : JointCore ι} (hx : Sector ι u v x)
    (w : List (Alphabet ι)) : Sector ι u v (wordAction ι w x) := by
  induction w with
  | nil => exact hx
  | cons e w ih => exact monomial_sector ι ih e

theorem dysonTerm_sector (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ) (k : ℕ) (t : ℝ)
    {u v : ℕ} {x : JointCore ι} (hx : Sector ι u v x) :
    Sector ι u v (dysonTerm ι c g hbar k t x) := by
  intro q hq
  simp (config := {congrConsts := false}) only [dysonTerm,LinearMap.sum_apply,LinearMap.smul_apply,
    Finsupp.finset_sum_apply,Finsupp.smul_apply,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro w _
  rw [wordAction_sector ι hx (List.ofFn w) q hq,mul_zero]

/-- Bounded coordinate evaluation only; no unbounded ladder is extended by
this map. Its norm bound is the actual lp coordinate estimate. -/
private def coordinate (q : JointOcc ι) : Hilbert ι →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun z => z q
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    1 (fun z => by
      simpa (config := {congrConsts := false}) only [one_mul] using lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) z q)

/-- The actual Hilbert coordinate limit stays in the literal sector. Scalar
coefficient bounds and the unchanged q<1 earn convergence via the parent. -/
theorem dysonCurve_sector (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    {H T t : ℝ} (hH : 0 ≤ H)
    (hbound : ∀ e s, s ∈ Icc 0 T → ‖c s e‖ ≤ H) (ht : t ∈ Icc 0 T)
    (hq : radiusParameter ι g hbar H T < 1)
    {u v : ℕ} {x : JointCore ι} (hx : Sector ι u v x) (p : JointOcc ι)
    (hp : weight ι p.1 + v ≠ weight ι p.2 + u) :
    dysonCurve ι c g hbar x t p = 0 := by
  have hs := dyson_terms_summable ι c g hbar hH hbound ht hq x
  change coordinate ι p (∑' k, inclusion ι (dysonTerm ι c g hbar k t x)) = 0
  rw [(coordinate ι p).map_tsum hs]
  calc
    _ = ∑' _k : ℕ, (0 : ℂ) :=
      tsum_congr (fun k => dysonTerm_sector ι c g hbar k t hx p hp)
    _ = 0 := tsum_zero

theorem pinned_vacuum_sector : Sector ι 0 0 (pin ι (vacuum ι)) := by
  intro q hq
  by_cases hz : q = (0,0)
  · subst q
    exact False.elim (hq (by simp (config := {congrConsts := false}) [weight]))
  · simp (config := {congrConsts := false}) [pin,vacuum,Finsupp.single_apply,hz,Ne.symm hz]

/-- Exact ActualGaussianCore.VacuumCharge, earned for the constructed U.
No supplied vacuum charge law or inverse-annihilator recurrence. -/
theorem dysonUnitary_vacuumCharge (c : ℝ → Alphabet ι → ℂ)
    (hc : ∀ e, Continuous (fun t => c t e))
    (hsym : ∀ t e, star (c t e) = c t (adjointLetter ι e))
    {H T : ℝ} (hH : 0 ≤ H) (hT : 0 ≤ T)
    (hbound : ∀ e t, t ∈ Icc 0 T → ‖c t e‖ ≤ H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T < 1) :
    VacuumCharge ι (dysonUnitary ι c hc hsym hH hT hbound g hbar hq) := by
  intro p r hpr
  change dysonUnitary ι c hc hsym hH hT hbound g hbar hq
    (inclusion ι (pin ι (vacuum ι))) (p,r) = 0
  rw [dysonUnitary_on_core ι c hc hsym hH hT hbound g hbar hq]
  exact dysonCurve_sector ι c g hbar hH hbound ⟨hT,le_rfl⟩ hq
    (pinned_vacuum_sector ι) (p,r) (by simpa (config := {congrConsts := false}) only [add_zero] using hpr)

theorem dysonUnitaryOnInterval_vacuumCharge (c : ℝ → Alphabet ι → ℂ) {H T : ℝ}
    (hH : 0 ≤ H) (hT : 0 ≤ T)
    (hc : ∀ e, ContinuousOn (fun t => c t e) (Icc 0 T))
    (hsym : ∀ t, t ∈ Icc 0 T → ∀ e, star (c t e) = c t (adjointLetter ι e))
    (hbound : ∀ e t, t ∈ Icc 0 T → ‖c t e‖ ≤ H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T < 1) :
    VacuumCharge ι (dysonUnitaryOnInterval ι c hH hT hc hsym hbound g hbar hq) := by
  intro p r hpr
  change dysonUnitaryOnInterval ι c hH hT hc hsym hbound g hbar hq
    (inclusion ι (pin ι (vacuum ι))) (p,r) = 0
  rw [dysonUnitaryOnInterval_on_core ι c hH hT hc hsym hbound g hbar hq]
  exact dysonCurve_sector ι (intervalCoefficient ι c T) g hbar hH
    (fun e s _ => hbound e _ (intervalTime_mem hT s)) ⟨hT,le_rfl⟩ hq
    (pinned_vacuum_sector ι) (p,r) (by simpa (config := {congrConsts := false}) only [add_zero] using hpr)

theorem sourceDysonUnitary_vacuumCharge (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ)
    (hAc : ∀ i j, Continuous (fun t => A t i j))
    (hBc : ∀ i j, Continuous (fun t => B t i j))
    (hCc : ∀ i j, Continuous (fun t => C t i j)) (hnuc : Continuous nu)
    (hA : ∀ t i j, star (A t i j) = A t j i)
    (hB : ∀ t i j, star (B t i j) = B t j i)
    {H T : ℝ} (hH : 0 ≤ H) (hT : 0 ≤ T)
    (hbound : ∀ e t, t ∈ Icc 0 T → ‖sourceCoefficient ι A B C nu t e‖ ≤ H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T < 1) :
    VacuumCharge ι
      (sourceDysonUnitary ι A B C nu hAc hBc hCc hnuc hA hB hH hT hbound g hbar hq) := by
  unfold sourceDysonUnitary
  apply dysonUnitary_vacuumCharge

theorem sourceDysonUnitaryOnInterval_vacuumCharge
    (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ) {H T : ℝ} (hH : 0 ≤ H) (hT : 0 ≤ T)
    (hAc : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 T))
    (hBc : ∀ i j, ContinuousOn (fun t => B t i j) (Icc 0 T))
    (hCc : ∀ i j, ContinuousOn (fun t => C t i j) (Icc 0 T))
    (hnuc : ContinuousOn nu (Icc 0 T))
    (hA : ∀ t, t ∈ Icc 0 T → ∀ i j, star (A t i j) = A t j i)
    (hB : ∀ t, t ∈ Icc 0 T → ∀ i j, star (B t i j) = B t j i)
    (hbound : ∀ e t, t ∈ Icc 0 T → ‖sourceCoefficient ι A B C nu t e‖ ≤ H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T < 1) :
    VacuumCharge ι (sourceDysonUnitaryOnInterval ι A B C nu hH hT
      hAc hBc hCc hnuc hA hB hbound g hbar hq) := by
  unfold sourceDysonUnitaryOnInterval
  apply dysonUnitaryOnInterval_vacuumCharge

end SixBirdsQGGR.Literature.ActualDysonCCR.Charge
end
