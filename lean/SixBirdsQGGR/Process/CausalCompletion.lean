import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Process.CausalCompletion

variable {O : Type*} [Fintype O] [Nonempty O]

/-- Conditional sampling keeps every declared outcome, using one complete fallback
law on zero-mass inputs. No event is rejected. -/
def conditional (p : O → ℝ) (o : O) : ℝ := by
  classical
  exact if (∑ k, p k) = 0 then if o = Classical.choice inferInstance then 1 else 0
  else p o / (∑ k, p k)

theorem zero_mass (p : O → ℝ) (hp : ∀ o, 0 ≤ p o) (hz : ∑ o, p o = 0) (o : O) :
    p o = 0 := by
  have h := Finset.single_le_sum (s := Finset.univ) (fun k _ => hp k) (Finset.mem_univ o)
  rw [hz] at h
  exact le_antisymm h (hp o)

theorem conditional_nonnegative (p : O → ℝ) (hp : ∀ o, 0 ≤ p o) (o : O) :
    0 ≤ conditional p o := by
  unfold conditional
  split_ifs <;> first | positivity | exact div_nonneg (hp o) (Finset.sum_nonneg fun k _ => hp k)

theorem conditional_normalized (p : O → ℝ) : ∑ o, conditional p o = 1 := by
  classical
  by_cases hz : ∑ o, p o = 0
  · simp [conditional,hz]
  · simp only [conditional,hz,ite_false,← Finset.sum_div]
    exact div_self hz

theorem conditional_return (p : O → ℝ) (hp : ∀ o, 0 ≤ p o) (o : O) :
    (∑ k, p k) * conditional p o = p o := by
  by_cases hz : ∑ k, p k = 0
  · simp [conditional,hz,zero_mass p hp hz o]
  · simp only [conditional,hz,ite_false]
    exact mul_div_cancel₀ _ hz

variable {X Y Z A B F : Type*}
  [Fintype A] [Fintype B] [Fintype F] [Nonempty A] [Nonempty B] [Nonempty F]

/-- A genuine sequential classical A-before-B kernel. A sees x only; B sees
both past settings and A's outcome. All local reports are emitted once. -/
structure ABKernel (X Y A B : Type*) [Fintype A] [Fintype B] where
  first : X → A → ℝ
  second : X → Y → A → B → ℝ
  first_nonnegative : ∀ x a, 0 ≤ first x a
  second_nonnegative : ∀ x y a b, 0 ≤ second x y a b
  first_normalized : ∀ x, ∑ a, first x a = 1
  second_normalized : ∀ x y a, ∑ b, second x y a b = 1

def ABKernel.joint (K : ABKernel X Y A B) (x : X) (y : Y) (a : A) (b : B) : ℝ :=
  K.first x a * K.second x y a b

theorem ABKernel.joint_nonnegative (K : ABKernel X Y A B) (x y a b) :
    0 ≤ K.joint x y a b := mul_nonneg (K.first_nonnegative x a) (K.second_nonnegative x y a b)

theorem ABKernel.joint_normalized (K : ABKernel X Y A B) (x y) :
    ∑ a, ∑ b, K.joint x y a b = 1 := by
  simp [ABKernel.joint,← Finset.mul_sum,K.second_normalized,K.first_normalized]

/-- Build the sequential sampler from a nonnegative normalized kernel and its
proved no-backwards-signalling marginal. This is a construction, not a return field. -/
def sequential (k : X → Y → A → B → ℝ) (s : X → A → ℝ)
    (hp : ∀ x y a b, 0 ≤ k x y a b)
    (hs : ∀ x a, 0 ≤ s x a) (hn : ∀ x, ∑ a, s x a = 1)
    (_hm : ∀ x y a, ∑ b, k x y a b = s x a) : ABKernel X Y A B where
  first := s
  second x y a := conditional (k x y a)
  first_nonnegative := hs
  second_nonnegative x y a := conditional_nonnegative _ (hp x y a)
  first_normalized := hn
  second_normalized x y a := conditional_normalized _

theorem sequential_return (k : X → Y → A → B → ℝ) (s : X → A → ℝ)
    (hp : ∀ x y a b, 0 ≤ k x y a b)
    (hs : ∀ x a, 0 ≤ s x a) (hn : ∀ x, ∑ a, s x a = 1)
    (hm : ∀ x y a, ∑ b, k x y a b = s x a) (x y a b) :
    (sequential k s hp hs hn hm).joint x y a b = k x y a b := by
  change s x a * conditional (k x y a) b = _
  rw [← hm x y a]
  exact conditional_return _ (hp x y a) b

/-- Finite sampler: choose the order before settings; emit the two earlier reports
sequentially, then let final F see their full history and its own setting z.
No trusted quantum operation meaning is assigned to the device labels. -/
structure Sampler (X Y Z A B F : Type*) [Fintype A] [Fintype B] [Fintype F] where
  weight : ℝ
  weight_nonnegative : 0 ≤ weight
  weight_le_one : weight ≤ 1
  ab : ABKernel X Y A B
  ba : ABKernel Y X B A
  final : X → Y → Z → A → B → F → ℝ
  final_nonnegative : ∀ x y z a b f, 0 ≤ final x y z a b f
  final_normalized : ∀ x y z a b, ∑ f, final x y z a b f = 1

def Sampler.joint (K : Sampler X Y Z A B F) (x : X) (y : Y) (z : Z) (a : A) (b : B) (f : F) : ℝ :=
  (K.weight * K.ab.joint x y a b + (1-K.weight) * K.ba.joint y x b a) * K.final x y z a b f

def complete (p : X → Y → Z → A → B → F → ℝ)
    (hp : ∀ x y z a b f, 0 ≤ p x y z a b f)
    (w : ℝ) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (ab : ABKernel X Y A B) (ba : ABKernel Y X B A) : Sampler X Y Z A B F where
  weight := w
  weight_nonnegative := hw
  weight_le_one := hw1
  ab := ab
  ba := ba
  final x y z a b := conditional (p x y z a b)
  final_nonnegative x y z a b := conditional_nonnegative _ (hp x y z a b)
  final_normalized x y z a b := conditional_normalized _

theorem complete_return (p : X → Y → Z → A → B → F → ℝ)
    (hp : ∀ x y z a b f, 0 ≤ p x y z a b f)
    (w : ℝ) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (ab : ABKernel X Y A B) (ba : ABKernel Y X B A)
    (hm : ∀ x y z a b, ∑ f, p x y z a b f =
      w * ab.joint x y a b + (1-w) * ba.joint y x b a) (x y z a b f) :
    (complete p hp w hw hw1 ab ba).joint x y z a b f = p x y z a b f := by
  change (w * ab.joint x y a b + (1-w) * ba.joint y x b a) * conditional (p x y z a b) f = _
  rw [← hm x y z a b]
  exact conditional_return _ (hp x y z a b) f

theorem Sampler.joint_nonnegative (K : Sampler X Y Z A B F) (x y z a b f) :
    0 ≤ K.joint x y z a b f := by
  exact mul_nonneg (add_nonneg (mul_nonneg K.weight_nonnegative (K.ab.joint_nonnegative _ _ _ _))
    (mul_nonneg (sub_nonneg.mpr K.weight_le_one) (K.ba.joint_nonnegative _ _ _ _)))
    (K.final_nonnegative _ _ _ _ _ _)

theorem Sampler.joint_normalized (K : Sampler X Y Z A B F) (x y z) :
    ∑ a, ∑ b, ∑ f, K.joint x y z a b f = 1 := by
  simp only [Sampler.joint,← Finset.mul_sum,K.final_normalized,mul_one,
    Finset.sum_add_distrib,← Finset.mul_sum]
  rw [K.ab.joint_normalized]
  have hba : (∑ a, ∑ b, K.ba.joint y x b a) = 1 := by
    rw [Finset.sum_comm]
    exact K.ba.joint_normalized _ _
  rw [hba]
  ring

/-- Order bit is sampled once at the beginning; this joint law keeps that bit
as a separate optional report without altering the external A/B/F labels. -/
def Sampler.orderedJoint (K : Sampler X Y Z A B F) (o : Bool)
    (x : X) (y : Y) (z : Z) (a : A) (b : B) (f : F) : ℝ :=
  (if o then K.weight * K.ab.joint x y a b else (1-K.weight) * K.ba.joint y x b a) *
    K.final x y z a b f

theorem Sampler.erase_order (K : Sampler X Y Z A B F) (x y z a b f) :
    (∑ o : Bool, K.orderedJoint o x y z a b f) = K.joint x y z a b f := by
  simp [Sampler.orderedJoint,Sampler.joint,add_mul]

theorem Sampler.order_true_marginal (K : Sampler X Y Z A B F) (x y z) :
    (∑ a, ∑ b, ∑ f, K.orderedJoint true x y z a b f) = K.weight := by
  simp only [Sampler.orderedJoint,ite_true,← Finset.mul_sum,K.final_normalized,mul_one]
  simp only [← Finset.mul_sum,K.ab.joint_normalized,mul_one]

theorem Sampler.order_false_marginal (K : Sampler X Y Z A B F) (x y z) :
    (∑ a, ∑ b, ∑ f, K.orderedJoint false x y z a b f) = 1-K.weight := by
  simp only [Sampler.orderedJoint,Bool.false_eq_true,ite_false,← Finset.mul_sum,
    K.final_normalized,mul_one]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,K.ba.joint_normalized,mul_one]

theorem Sampler.final_marginal (K : Sampler X Y Z A B F) (x y z a b) :
    (∑ f, K.joint x y z a b f) =
      K.weight * K.ab.joint x y a b + (1-K.weight) * K.ba.joint y x b a := by
  simp only [Sampler.joint,← Finset.mul_sum,K.final_normalized,mul_one]

/-- Causal-control boundary: no such sampler can send F's tested setting into
an earlier A/B report. The full final conditional still has that setting. -/
theorem Sampler.final_setting_independent (K : Sampler X Y Z A B F) (x y z z' a b) :
    (∑ f, K.joint x y z a b f) = (∑ f, K.joint x y z' a b f) := by
  rw [K.final_marginal,K.final_marginal]

/-- A normalized target whose earlier outcome copies the final setting is
excluded; hence the completion theorem is not a universal arbitrary-table return. -/
theorem no_final_to_first_signal :
    ¬ ∃ K : Sampler Unit Unit Bool Bool Unit Unit,
      ∀ z a, K.joint () () z a () () = if a=z then 1 else 0 := by
  rintro ⟨K,h⟩
  have he := K.final_setting_independent () () false true false ()
  simp only [Fintype.sum_unique] at he
  rw [h,h] at he
  norm_num at he

theorem complete_zero_event (p : X → Y → Z → A → B → F → ℝ)
    (hp : ∀ x y z a b f, 0 ≤ p x y z a b f)
    (w : ℝ) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (ab : ABKernel X Y A B) (ba : ABKernel Y X B A)
    (hm : ∀ x y z a b, ∑ f, p x y z a b f =
      w * ab.joint x y a b + (1-w) * ba.joint y x b a)
    (x y z a b f) (hz : p x y z a b f = 0) :
    (complete p hp w hw hw1 ab ba).joint x y z a b f = 0 := by
  rw [complete_return p hp w hw hw1 ab ba hm,hz]

end SixBirdsQGGR.Process.CausalCompletion
