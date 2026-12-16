import Mathlib

noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Routes.Jensen
universe u

/-- Arbitrary finite real laws retain zero-mass points. -/
structure Law (A : Type u) [Fintype A] where
 mass : A → ℝ
 nonneg : ∀ a, 0 ≤ mass a
 total : ∑ a, mass a = 1

variable {A : Type u} [Fintype A]
def mean (p : Law A) (s : A → ℝ) : ℝ := ∑ a, p.mass a*s a
def variance (p : Law A) (s : A → ℝ) : ℝ := ∑ a, p.mass a*(s a-mean p s)^2
def quadratic (c₀ c₁ κ x : ℝ) : ℝ := c₀+c₁*x+(κ/2)*x^2
def defect (p : Law A) (s : A → ℝ) (f : ℝ → ℝ) : ℝ := ∑ a, p.mass a*f (s a)-f (mean p s)

theorem variance_second_moment (p : Law A) (s : A → ℝ) :
 variance p s = (∑ a, p.mass a*(s a)^2)-(mean p s)^2 := by
 have ht (a : A) : p.mass a*(s a-mean p s)^2 =
  p.mass a*(s a)^2-2*mean p s*(p.mass a*s a)+(mean p s)^2*p.mass a := by ring
 unfold variance
 simp_rw [ht]
 rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,p.total]
 change _-2*mean p s*mean p s+(mean p s)^2*1=_
 ring

theorem quadratic_defect (p : Law A) (s : A → ℝ) (c₀ c₁ κ : ℝ) :
 defect p s (quadratic c₀ c₁ κ) = (κ/2)*variance p s := by
 rw [variance_second_moment]
 have ht (a : A) : p.mass a*quadratic c₀ c₁ κ (s a) =
  c₀*p.mass a+c₁*(p.mass a*s a)+(κ/2)*(p.mass a*(s a)^2) := by unfold quadratic; ring
 unfold defect
 simp_rw [ht]
 rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
  ← Finset.mul_sum,← Finset.mul_sum,p.total]
 change _+c₁*mean p s+_-quadratic c₀ c₁ κ (mean p s)=_
 unfold quadratic
 ring

theorem variance_nonneg (p : Law A) (s : A → ℝ) : 0 ≤ variance p s :=
 Finset.sum_nonneg (fun a _=>mul_nonneg (p.nonneg a) (sq_nonneg _))

theorem variance_zero_iff_support (p : Law A) (s : A → ℝ) :
 variance p s=0 ↔ ∀ a, 0<p.mass a → s a=mean p s := by
 classical
 constructor
 · intro hv a ha
   have he : p.mass a*(s a-mean p s)^2=0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun a _=>mul_nonneg (p.nonneg a) (sq_nonneg _))).mp hv a (Finset.mem_univ a)
   have hz : (s a-mean p s)^2=0 := (mul_eq_zero.mp he).resolve_left (ne_of_gt ha)
   nlinarith [sq_nonneg (s a-mean p s)]
 · intro h
   apply Finset.sum_eq_zero
   intro a _
   by_cases ha : 0<p.mass a
   · rw [h a ha,sub_self,zero_pow (by decide),mul_zero]
   · have hz : p.mass a=0 := le_antisymm (not_lt.mp ha) (p.nonneg a)
     rw [hz,zero_mul]

theorem mean_of_constant_support (p : Law A) (s : A → ℝ) (c : ℝ)
 (h : ∀ a, 0<p.mass a → s a=c) : mean p s=c := by
 have he : ∀ a, p.mass a*s a=p.mass a*c := by
  intro a
  by_cases ha : 0<p.mass a
  · rw [h a ha]
  · have hz : p.mass a=0 := le_antisymm (not_lt.mp ha) (p.nonneg a)
    rw [hz,zero_mul,zero_mul]
 simp only [mean,he,← Finset.sum_mul,p.total,one_mul]

theorem variance_zero_iff_constant (p : Law A) (s : A → ℝ) :
 variance p s=0 ↔ ∃ c, ∀ a, 0<p.mass a → s a=c := by
 rw [variance_zero_iff_support]
 constructor
 · intro h; exact ⟨mean p s,h⟩
 · rintro ⟨c,h⟩ a ha
   rw [mean_of_constant_support p s c h]
   exact h a ha

theorem defect_zero_iff_variance (p : Law A) (s : A → ℝ) (c₀ c₁ κ : ℝ) (hκ : κ≠0) :
 defect p s (quadratic c₀ c₁ κ)=0 ↔ variance p s=0 := by
 rw [quadratic_defect,mul_eq_zero]
 exact or_iff_right (div_ne_zero hκ (by norm_num))

theorem defect_zero_iff_support (p : Law A) (s : A → ℝ) (c₀ c₁ κ : ℝ) (hκ : κ≠0) :
 defect p s (quadratic c₀ c₁ κ)=0 ↔ ∀ a, 0<p.mass a → s a=mean p s := by
 rw [defect_zero_iff_variance p s c₀ c₁ κ hκ,variance_zero_iff_support]

def CenterPure (p : Law A) : Prop := ∃ a, p.mass a=1

theorem positive_mass_exists (p : Law A) : ∃ a, 0<p.mass a := by
 by_contra h
 push_neg at h
 have hz : ∑ a, p.mass a=0 := Finset.sum_eq_zero (fun a _=>le_antisymm (h a) (p.nonneg a))
 rw [p.total] at hz
 norm_num at hz

theorem centerPure_support (p : Law A) (hp : CenterPure p) :
 ∃ a, ∀ b, 0<p.mass b → b=a := by
 classical
 obtain ⟨a,ha⟩:=hp
 refine ⟨a,?_⟩
 intro b hb
 by_contra hba
 have hle := Finset.sum_le_sum_of_subset_of_nonneg
  (show ({a,b}:Finset A) ⊆ Finset.univ by simp) (fun i _ _=>p.nonneg i)
 have hab : a≠b := Ne.symm hba
 simp [hab,ha,p.total] at hle
 linarith

theorem centerPure_variance_zero (p : Law A) (s : A → ℝ) (hp : CenterPure p) : variance p s=0 := by
 obtain ⟨a,ha⟩:=centerPure_support p hp
 apply (variance_zero_iff_constant p s).mpr
 exact ⟨s a,fun b hb=>congrArg s (ha b hb)⟩

theorem variance_zero_iff_centerPure (p : Law A) (s : A → ℝ) (hinj : Function.Injective s) :
 variance p s=0 ↔ CenterPure p := by
 classical
 constructor
 · intro hv
   obtain ⟨a,ha⟩:=positive_mass_exists p
   have hs := (variance_zero_iff_support p s).mp hv
   have hz (b : A) (hb : b≠a) : p.mass b=0 := by
    by_contra hmass
    have hpos := lt_of_le_of_ne (p.nonneg b) (Ne.symm hmass)
    exact hb (hinj ((hs b hpos).trans (hs a ha).symm))
   refine ⟨a,?_⟩
   have ht := p.total
   rw [Finset.sum_eq_single a (fun b _ hb=>hz b hb) (by simp)] at ht
   exact ht
 · exact centerPure_variance_zero p s

theorem affine_defect_zero (p : Law A) (s : A → ℝ) (c₀ c₁ : ℝ) :
 defect p s (quadratic c₀ c₁ 0)=0 := by rw [quadratic_defect]; ring

end SixBirdsQGGR.Routes.Jensen
