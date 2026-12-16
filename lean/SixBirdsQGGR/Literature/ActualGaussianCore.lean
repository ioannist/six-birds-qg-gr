import SixBirdsQGGR.Literature.ActualPairOrbit.FieldHilbertJoin

/-! SOURCE CANDIDATE ONLY. NO COMPILER HAS BEEN RUN.
Finite number of modes, EVERY natural occupation, actual lp Hilbert carrier.
The CCR premises concern all output coordinates and all joint finite-support
inputs. No vacuum-sandwich or permanent is an input. The implementing unitary,
its graph CCR, and identification with the source propagator remain hypotheses.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators

namespace SixBirdsQGGR.Literature.ActualGaussianCore

variable (ι : Type*) [Fintype ι] [DecidableEq ι]
abbrev Occ := ι → ℕ
abbrev Core := Occ ι →₀ ℂ
abbrev JointCore := (Occ ι × Occ ι) →₀ ℂ
abbrev Hilbert := lp (fun _ : Occ ι × Occ ι => ℂ) 2
abbrev Raw := Occ ι → ℂ
abbrev JointRaw := (Occ ι × Occ ι) → ℂ
abbrev root := ActualOccupationWickReturn.root

def weight (p : Occ ι) : ℕ := ∑ i, p i
def unit (i : ι) : Occ ι := Pi.single i 1

theorem weight_add_unit (p : Occ ι) (i : ι) :
    weight ι (p + unit ι i) = weight ι p + 1 := by
  simp (config := {congrConsts := false}) [weight, unit, Pi.add_apply, Finset.sum_add_distrib]

theorem weight_zero_iff (p : Occ ι) : weight ι p = 0 ↔ p = 0 := by
  constructor
  · intro h
    funext i
    have hi : p i ≤ weight ι p :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (p j)) (Finset.mem_univ i)
    have hi0 : p i ≤ 0 := by simpa (config := {congrConsts := false}) [h] using hi
    exact Nat.eq_zero_of_le_zero hi0
  · rintro rfl
    simp (config := {congrConsts := false}) [weight]

theorem root_succ_ne_zero (n : ℕ) : root (n+1) ≠ 0 := by
  intro h
  have hs : root (n+1)^2=((n+1:ℕ):ℂ) := ActualOccupationWickReturn.root_sq (n+1)
  rw [h, zero_pow (by decide)] at hs
  have hn : ((n+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  exact hn hs.symm

/-- Actual finite-support inclusion in full occupation Hilbert space. -/
def inclusion : JointCore ι →ₗ[ℂ] Hilbert ι where
  toFun f := ⟨(fun j => f j),
    (memℓp_zero f.finite_support).of_exponent_ge (by norm_num)⟩
  map_add' f g := by apply lp.ext; rfl
  map_smul' z f := by apply lp.ext; rfl

@[simp] theorem inclusion_apply (x : JointCore ι) (j : Occ ι × Occ ι) :
    inclusion ι x j = x j := rfl

/-- Embed arbitrary finite particle input with exactly antiparticle vacuum. -/
def pin : Core ι →ₗ[ℂ] JointCore ι :=
  Finsupp.linearCombination ℂ (fun p => Finsupp.single (p,0) 1)

def raise (i : ι) : Core ι →ₗ[ℂ] Core ι :=
  Finsupp.linearCombination ℂ (fun p =>
    root (p i+1) • Finsupp.single (p+unit ι i) 1)

def raiseA (i : ι) : JointCore ι →ₗ[ℂ] JointCore ι :=
  Finsupp.linearCombination ℂ (fun p =>
    root (p.1 i+1) • Finsupp.single (p.1+unit ι i,p.2) 1)

def lowerB (i : ι) : JointCore ι →ₗ[ℂ] JointCore ι :=
  Finsupp.linearCombination ℂ (fun p =>
    root (p.2 i) • Finsupp.single (p.1,p.2-unit ι i) 1)

def create (f : ι → ℂ) : Core ι →ₗ[ℂ] Core ι := ∑ i, f i • raise ι i
def createA (f : ι → ℂ) : JointCore ι →ₗ[ℂ] JointCore ι := ∑ i, f i • raiseA ι i
/-- Linear coefficient convention sum f_i b_i, rather than antilinear b(f). -/
def annihilateB (f : ι → ℂ) : JointCore ι →ₗ[ℂ] JointCore ι := ∑ i, f i • lowerB ι i

theorem pin_raise (i : ι) (x : Core ι) :
    pin ι (raise ι i x) = raiseA ι i (pin ι x) := by
  have he : (pin ι).comp (raise ι i) = (raiseA ι i).comp (pin ι) := by
    apply Finsupp.lhom_ext
    intro p z
    simp only [LinearMap.comp_apply,pin,raise,raiseA,
      Finsupp.linearCombination_single,map_smul,one_smul]
  exact LinearMap.congr_fun he x

theorem lowerB_pin (i : ι) (x : Core ι) : lowerB ι i (pin ι x) = 0 := by
  have he : (lowerB ι i).comp (pin ι) = 0 := by
    apply Finsupp.lhom_ext
    intro p z
    have hz : root 0 = 0 := by
      change (Real.sqrt ((0 : ℕ) : ℝ) : ℂ) = 0
      norm_num
    simp (config := {congrConsts := false}) [pin,lowerB,map_smul,hz]
  exact LinearMap.congr_fun he x

theorem pin_create (f : ι → ℂ) (x : Core ι) :
    pin ι (create ι f x) = createA ι f (pin ι x) := by
  simp (config := {congrConsts := false}) only [create,createA,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  simp (config := {congrConsts := false}) only [pin_raise]

theorem annihilateB_pin (f : ι → ℂ) (x : Core ι) :
    annihilateB ι f (pin ι x) = 0 := by
  simp (config := {congrConsts := false}) [annihilateB,lowerB_pin]

/-- Raw coordinates specify an unbounded creation graph; no false bounded
creation operator on all of lp is introduced. -/
def createRaw (f : ι → ℂ) : Raw ι →ₗ[ℂ] Raw ι where
  toFun x q := ∑ i, f i * root (q i) * x (q-unit ι i)
  map_add' x y := by
    funext q
    simp (config := {congrConsts := false}) [mul_add,Finset.sum_add_distrib]
  map_smul' z x := by
    funext q
    simp (config := {congrConsts := false}) only [Pi.smul_apply,smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [RingHom.id_apply]
    ring

def createARaw (f : ι → ℂ) (x : JointRaw ι) (q r : Occ ι) : ℂ :=
  ∑ i, f i * root (q i) * x (q-unit ι i,r)

def evolved (U : Hilbert ι ≃ₗᵢ[ℂ] Hilbert ι) :
    JointCore ι →ₗ[ℂ] JointRaw ι where
  toFun x := fun j => U (inclusion ι x) j
  map_add' x y := by ext j; simp (config := {congrConsts := false}) [map_add,lp.coeFn_add]
  map_smul' z x := by ext j; simp (config := {congrConsts := false}) [map_smul,lp.coeFn_smul]

def condition (U : Hilbert ι ≃ₗᵢ[ℂ] Hilbert ι) : Core ι →ₗ[ℂ] Raw ι where
  toFun x := fun q => evolved ι U (pin ι x) (q,0)
  map_add' x y := by ext q; simp (config := {congrConsts := false})
  map_smul' z x := by ext q; simp (config := {congrConsts := false})

def vacuum : Core ι := Finsupp.single 0 1
def vacuumRaw : Raw ι := fun q => if q=0 then 1 else 0

def wordCore (fs : List (ι → ℂ)) : Core ι :=
  fs.foldr (fun f x => create ι f x) (vacuum ι)

/-- Independently specified symmetric creation-polynomial evaluation. -/
def wordRaw (fs : List (ι → ℂ)) : Raw ι :=
  fs.foldr (fun f x => createRaw ι f x) (vacuumRaw ι)

theorem add_unit_sub_unit (p : Occ ι) (i : ι) :
    (p+unit ι i)-unit ι i=p := by
  funext j
  simp (config := {congrConsts := false}) only [Pi.sub_apply,Pi.add_apply]
  omega

theorem sub_unit_add_unit (q : Occ ι) (i : ι) (hi : q i ≠ 0) :
    (q-unit ι i)+unit ι i=q := by
  funext j
  by_cases hij : j=i
  · subst j
    simp (config := {congrConsts := false}) only [Pi.sub_apply,Pi.add_apply,unit,Pi.single_eq_same]
    omega
  · simp (config := {congrConsts := false}) [unit,Pi.single_apply,hij,Ne.symm hij]

/-- Boundary-aware canonical ladder coefficient, NOT an assumed relation. -/
theorem raise_single_coordinate (i : ι) (p q : Occ ι) (z : ℂ) :
    raise ι i (Finsupp.single p z) q =
      root (q i) * (Finsupp.single p z) (q-unit ι i) := by
  by_cases hq : q=p+unit ι i
  · subst q
    simp (config := {congrConsts := false}) [raise,add_unit_sub_unit,unit,mul_comm,mul_left_comm,mul_assoc]
  · by_cases hi : q i=0
    · have hz : root 0=0 := by
        change (Real.sqrt ((0 : ℕ) : ℝ) : ℂ) = 0
        norm_num
      simp (config := {congrConsts := false}) [raise,Finsupp.single_apply,hq,Ne.symm hq,hi,hz]
    · have hpq : p ≠ q-unit ι i := by
        intro hpq
        have he := sub_unit_add_unit ι q i hi
        rw [← hpq] at he
        exact hq he.symm
      simp (config := {congrConsts := false}) [raise,Finsupp.single_apply,hq,Ne.symm hq,hpq,Ne.symm hpq]

theorem raise_coordinate (i : ι) (x : Core ι) (q : Occ ι) :
    raise ι i x q = root (q i) * x (q-unit ι i) := by
  induction x using Finsupp.induction_linear with
  | zero => simp (config := {congrConsts := false})
  | add x y hx hy =>
    simp (config := {congrConsts := false}) only [map_add,Finsupp.add_apply,hx,hy,mul_add]
  | single p z => exact raise_single_coordinate ι i p q z

theorem create_coordinate (f : ι → ℂ) (x : Core ι) (q : Occ ι) :
    create ι f x q = createRaw ι f (fun p => x p) q := by
  simp (config := {congrConsts := false}) only [create,LinearMap.sum_apply,LinearMap.smul_apply,
    Finsupp.finset_sum_apply,Finsupp.smul_apply,smul_eq_mul,raise_coordinate]
  change (∑ i, f i * (root (q i) * x (q-unit ι i))) =
    ∑ i, f i * root (q i) * x (q-unit ι i)
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The independent raw polynomial is LITERALLY the canonical creation-word
coordinate function. This earns the actual occupation-state output bridge. -/
theorem wordRaw_eq_core_coordinates (fs : List (ι → ℂ)) :
    wordRaw ι fs = fun q => wordCore ι fs q := by
  induction fs with
  | nil =>
    funext q
    simp (config := {congrConsts := false}) [wordRaw,wordCore,vacuumRaw,vacuum,Finsupp.single_apply,eq_comm]
  | cons f fs ih =>
    change createRaw ι f (wordRaw ι fs) = fun q => create ι f (wordCore ι fs) q
    rw [ih]
    funext q
    exact (create_coordinate ι f (wordCore ι fs) q).symm

/-- ALL joint-core inputs and ALL outputs: the independent graph version of
W† a†(f) W = a†(A f) + sum_j (B f)_j b_j. A is alpha-dagger.
This hypothesis does not mention a vacuum projection or desired kernel. -/
def CreationCCR (U : Hilbert ι ≃ₗᵢ[ℂ] Hilbert ι)
    (A B : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) : Prop :=
  ∀ (f : ι → ℂ) (x : JointCore ι) (q r : Occ ι),
    createARaw ι f (evolved ι U x) q r =
      evolved ι U (createA ι (A f) x + annihilateB ι (B f) x) (q,r)

/-- Literal closed-operator graph, expressed without making an unbounded
operator into a total Hilbert-space map. -/
def CreateAGraph (f : ι → ℂ) (v w : Hilbert ι) : Prop :=
  ∀ q r, w (q,r)=createARaw ι f (fun j => v j) q r

theorem creation_graph_from_CCR
    (U : Hilbert ι ≃ₗᵢ[ℂ] Hilbert ι)
    (A B : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (hCCR : CreationCCR ι U A B) (f : ι → ℂ) (x : JointCore ι) :
    CreateAGraph ι f (U (inclusion ι x))
      (U (inclusion ι (createA ι (A f) x + annihilateB ι (B f) x))) := by
  intro q r
  exact (hCCR f x q r).symm

theorem condition_creation
    (U : Hilbert ι ≃ₗᵢ[ℂ] Hilbert ι)
    (A B K : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (hAK : ∀ f, A (K f)=f) (hCCR : CreationCCR ι U A B)
    (f : ι → ℂ) (x : Core ι) :
    condition ι U (create ι f x) = createRaw ι (K f) (condition ι U x) := by
  funext q
  have h := hCCR (K f) (pin ι x) q 0
  rw [hAK,annihilateB_pin,add_zero,← pin_create] at h
  exact h.symm

/-- Charge preservation is only used on the vacuum column here. -/
def VacuumCharge (U : Hilbert ι ≃ₗᵢ[ℂ] Hilbert ι) : Prop :=
  ∀ p r, weight ι p ≠ weight ι r →
    evolved ι U (pin ι (vacuum ι)) (p,r)=0

def vacuumFactor (U : Hilbert ι ≃ₗᵢ[ℂ] Hilbert ι) : ℂ :=
  evolved ι U (pin ι (vacuum ι)) (0,0)

theorem condition_vacuum (U : Hilbert ι ≃ₗᵢ[ℂ] Hilbert ι)
    (hcharge : VacuumCharge ι U) :
    condition ι U (vacuum ι) = vacuumFactor ι U • vacuumRaw ι := by
  funext q
  by_cases hq : q=0
  · subst q
    simp (config := {congrConsts := false}) [condition,vacuumFactor,vacuumRaw]
  · have hw : weight ι q ≠ weight ι (0 : Occ ι) := by
      have hn : weight ι q ≠ 0 := fun hz => hq ((weight_zero_iff ι q).mp hz)
      simpa (config := {congrConsts := false}) [weight] using hn
    simp (config := {congrConsts := false}) [condition,vacuumRaw,hq,hcharge q 0 hw]

/-- Main full-occupation polynomial conditional law. No occupation cap.
The polynomial on the right is constructed WITHOUT U. -/
theorem condition_word
    (U : Hilbert ι ≃ₗᵢ[ℂ] Hilbert ι)
    (A B K : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (hAK : ∀ f, A (K f)=f) (hCCR : CreationCCR ι U A B)
    (hcharge : VacuumCharge ι U) (fs : List (ι → ℂ)) :
    condition ι U (wordCore ι fs) =
      vacuumFactor ι U • wordRaw ι (fs.map K) := by
  induction fs with
  | nil => exact condition_vacuum ι U hcharge
  | cons f fs ih =>
    change condition ι U (create ι f (wordCore ι fs)) =
      vacuumFactor ι U • createRaw ι (K f) (wordRaw ι (fs.map K))
    rw [condition_creation ι U A B K hAK hCCR,ih,map_smul]

/-- Literal actual Hilbert coefficient, with the output identified as the
canonical transformed creation word rather than an unaudited raw polynomial. -/
theorem condition_word_actual_coordinates
    (U : Hilbert ι ≃ₗᵢ[ℂ] Hilbert ι)
    (A B K : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (hAK : ∀ f, A (K f)=f) (hCCR : CreationCCR ι U A B)
    (hcharge : VacuumCharge ι U) (fs : List (ι → ℂ)) (q : Occ ι) :
    U (inclusion ι (pin ι (wordCore ι fs))) (q,0) =
      vacuumFactor ι U * wordCore ι (fs.map K) q := by
  have h := congrFun (condition_word ι U A B K hAK hCCR hcharge fs) q
  rw [wordRaw_eq_core_coordinates] at h
  exact h

/-- The independent inverse-annihilator equation satisfied by W|0>.
R is earned from the inverse Bogoliubov blocks; it is not a vacuum amplitude.
All coordinates are specified, including boundary occupations via root 0=0. -/
def SqueezedVacuumRecurrence (ψ : Hilbert ι) (R : ι → ι → ℂ) : Prop :=
  ∀ (p r : Occ ι) (i : ι),
    root (p i+1) * ψ (p+unit ι i,r) =
      ∑ j, R i j * root (r j) * ψ (p,r-unit ι j)

/-- A finite-mode, all-occupation uniqueness argument. This is the missing
nonzero-normalization bridge, with no determinant/SVD/product theorem. -/
theorem zero_vacuum_forces_zero
    (ψ : Hilbert ι) (R : ι → ι → ℂ)
    (hcharge : ∀ p r, weight ι p ≠ weight ι r → ψ (p,r)=0)
    (hrec : SqueezedVacuumRecurrence ι ψ R)
    (hzero : ψ (0,0)=0) : ψ=0 := by
  have hall : ∀ n (p : Occ ι), weight ι p=n → ∀ r, ψ (p,r)=0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro p hp r
      by_cases hpn : p=0
      · subst p
        by_cases hr : r=0
        · subst r; exact hzero
        · apply hcharge 0 r
          intro hw
          have hw0 : weight ι r=0 := by simpa (config := {congrConsts := false}) [weight] using hw.symm
          exact hr ((weight_zero_iff ι r).mp hw0)
      · obtain ⟨i,hi⟩ : ∃ i, p i ≠ 0 := by
          by_contra h
          apply hpn
          funext i
          push_neg at h
          exact h i
        let p' : Occ ι := p-unit ι i
        have he : p'+unit ι i=p := by
          funext j
          by_cases hij : j=i
          · subst j
            simp (config := {congrConsts := false}) only [p',Pi.add_apply,Pi.sub_apply,unit,Pi.single_eq_same]
            omega
          · simp (config := {congrConsts := false}) [p',unit,Pi.single_apply,hij,Ne.symm hij]
        have hweight := weight_add_unit ι p' i
        rw [he,hp] at hweight
        have hlt : weight ι p'<n := by omega
        have h := hrec p' r i
        rw [he] at h
        have hrhs : (∑ j, R i j * root (r j) * ψ (p',r-unit ι j))=0 := by
          apply Finset.sum_eq_zero
          intro j _
          rw [ih (weight ι p') hlt p' rfl (r-unit ι j),mul_zero]
        rw [hrhs] at h
        exact (mul_eq_zero.mp h).resolve_left (root_succ_ne_zero (p' i))
  apply lp.ext
  funext j
  exact hall (weight ι j.1) j.1 rfl j.2

theorem vacuum_coordinate_ne_zero
    (ψ : Hilbert ι) (hψ : ψ ≠ 0) (R : ι → ι → ℂ)
    (hcharge : ∀ p r, weight ι p ≠ weight ι r → ψ (p,r)=0)
    (hrec : SqueezedVacuumRecurrence ι ψ R) : ψ (0,0) ≠ 0 := by
  intro hz
  exact hψ (zero_vacuum_forces_zero ι ψ R hcharge hrec hz)

/-- The normalization belongs to an ACTUAL Hilbert unitary applied to an
actual vacuum ket. Unitarity, charge, and inverse CCR earn nonvanishing. -/
theorem vacuum_factor_ne_zero
    (U : Hilbert ι ≃ₗᵢ[ℂ] Hilbert ι) (R : ι → ι → ℂ)
    (hcharge : VacuumCharge ι U)
    (hrec : SqueezedVacuumRecurrence ι
      (U (inclusion ι (pin ι (vacuum ι)))) R) : vacuumFactor ι U ≠ 0 := by
  have hv : inclusion ι (pin ι (vacuum ι)) ≠ 0 := by
    intro h
    have hz := congrArg (fun v : Hilbert ι => v (0,0)) h
    simp (config := {congrConsts := false}) [inclusion,pin,vacuum] at hz
  have hUv : U (inclusion ι (pin ι (vacuum ι))) ≠ 0 := by
    intro h
    apply hv
    apply U.injective
    simpa (config := {congrConsts := false}) using h
  exact vacuum_coordinate_ne_zero ι _ hUv R hcharge hrec

theorem vacuum_divided_condition_word
    (U : Hilbert ι ≃ₗᵢ[ℂ] Hilbert ι)
    (A B K : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) (R : ι → ι → ℂ)
    (hAK : ∀ f, A (K f)=f) (hCCR : CreationCCR ι U A B)
    (hcharge : VacuumCharge ι U)
    (hrec : SqueezedVacuumRecurrence ι
      (U (inclusion ι (pin ι (vacuum ι)))) R)
    (fs : List (ι → ℂ)) :
    (vacuumFactor ι U)⁻¹ • condition ι U (wordCore ι fs) =
      wordRaw ι (fs.map K) := by
  have hc := vacuum_factor_ne_zero ι U R hcharge hrec
  rw [condition_word ι U A B K hAK hCCR hcharge,smul_smul,
    inv_mul_cancel₀ hc,one_smul]

end SixBirdsQGGR.Literature.ActualGaussianCore
end
