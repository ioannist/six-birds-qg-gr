import Lean.Util.CollectAxioms
import SixBirdsQGGR.Literature.ActualOccupationWickReturn
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Module
import Mathlib.LinearAlgebra.DFinsupp


/-! P6257 first bounded tensor-kernel chunk. SOURCE ONLY / UNCOMPILED.
Actual source L2 one-particle space; genuine positive tensor inner products.
This file does not by itself claim the Fock isometry or ladder return.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
open MeasureTheory Set
open scoped TensorProduct InnerProductSpace BigOperators

namespace SixBirdsQGGR.Literature.SourceModeFockIsometry
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter

abbrev OneParticle := Source.Hilbert

theorem actual_packets_orthogonal {R : ℝ} (A B : Source.Space)
    (hsep : 2*R < dist A B) :
    inner ℂ (Source.packet R A) (Source.packet R B) = 0 := by
  have hd : Disjoint (Metric.ball A R) (Metric.ball B R) := by
    apply Metric.ball_disjoint_ball
    linarith
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [Source.packet_coe R A,Source.packet_coe R B] with x ha hb
  rw [ha,hb]
  by_cases hx : x ∈ Metric.ball A R
  · have hy : x ∉ Metric.ball B R := fun hy => Set.disjoint_left.mp hd hx hy
    simp (config := {congrConsts := false}) [Source.packetRaw,hx,hy]
  · simp (config := {congrConsts := false}) [Source.packetRaw,hx]

def actualPair (R : ℝ) (A B : Source.Space) (i : Fin 2) : OneParticle :=
  if i=0 then Source.packet R A else Source.packet R B

theorem actual_pair_orthonormal {R : ℝ} (A B : Source.Space)
    (hR : 0 < R) (hsep : 2*R < dist A B) :
    Orthonormal ℂ (actualPair R A B) := by
  rw [orthonormal_iff_ite]
  intro i j
  have hab := actual_packets_orthogonal A B hsep
  have hba := actual_packets_orthogonal B A (by simpa [dist_comm] using hsep)
  fin_cases i <;> fin_cases j <;>
    simp (config := {congrConsts := false}) [actualPair,inner_self_eq_norm_sq_to_K,
      Source.packet_norm hR,hab,hba]

/-- A bundle keeps the recursive positive tensor structure definitionally
fixed; no Gram/isometry/ladder statement is a field of this bundle. -/
structure TensorCarrier where
  carrier : Type
  normed : NormedAddCommGroup carrier
  ips : letI := normed; InnerProductSpace ℂ carrier

instance : CoeSort TensorCarrier Type := ⟨TensorCarrier.carrier⟩
instance carrierNormed (E : TensorCarrier) : NormedAddCommGroup E := E.normed
instance carrierInner (E : TensorCarrier) : InnerProductSpace ℂ E := E.ips

def scalarCarrier : TensorCarrier := ⟨ℂ,inferInstance,inferInstance⟩
def sourceCarrier : TensorCarrier := ⟨OneParticle,inferInstance,inferInstance⟩
def tensorCarrier (E F : TensorCarrier) : TensorCarrier :=
  ⟨E ⊗[ℂ] F,inferInstance,inferInstance⟩
def powerCarrier : ℕ → TensorCarrier :=
  Nat.rec scalarCarrier (fun _ previous => tensorCarrier sourceCarrier previous)
abbrev Power (k : ℕ) := (powerCarrier k).carrier
instance powerNormed (k : ℕ) : NormedAddCommGroup (Power k) := (powerCarrier k).normed
instance powerInner (k : ℕ) : InnerProductSpace ℂ (Power k) := (powerCarrier k).ips
instance powerReal (k : ℕ) : NormedSpace ℝ (Power k) :=
  NormedSpace.restrictScalars ℝ ℂ (Power k)
instance completePowerReal (k : ℕ) : NormedSpace ℝ (UniformSpace.Completion (Power k)) :=
  NormedSpace.restrictScalars ℝ ℂ (UniformSpace.Completion (Power k))

/-- Actual unsymmetrized pure tensor, with scalar vacuum in degree zero. -/
def pure : (k : ℕ) → (Fin k → OneParticle) → Power k :=
  @Nat.rec (fun k => (Fin k → OneParticle) → Power k)
    (fun _ => (1 : ℂ))
    (fun k previous f => f 0 ⊗ₜ[ℂ] previous (fun i => f i.succ))

theorem pure_inner : ∀ (k : ℕ) (f g : Fin k → OneParticle),
    inner ℂ (pure k f) (pure k g) = ∏ i,inner ℂ (f i) (g i)
  | 0,f,g => by
    change inner ℂ (1:ℂ) 1 = ∏ i : Fin 0,inner ℂ (f i) (g i)
    simp (config := {congrConsts := false})
  | k+1,f,g => by
    change inner ℂ (f 0 ⊗ₜ[ℂ] pure k (fun i => f i.succ))
      (g 0 ⊗ₜ[ℂ] pure k (fun i => g i.succ)) = _
    rw [TensorProduct.inner_tmul,pure_inner,Fin.prod_univ_succ]

def completePure (k : ℕ) (f : Fin k → OneParticle) :
    UniformSpace.Completion (Power k) := pure k f

theorem complete_pure_inner (k : ℕ) (f g : Fin k → OneParticle) :
    inner ℂ (completePure k f) (completePure k g) = ∏ i,inner ℂ (f i) (g i) := by
  rw [completePure,completePure,UniformSpace.Completion.inner_coe,pure_inner]

/-- Orthogonal projection normalization, not occupation normalization. -/
def symTensor (k : ℕ) (f : Fin k → OneParticle) : UniformSpace.Completion (Power k) :=
  (1/(k.factorial:ℂ)) • ∑ σ : Equiv.Perm (Fin k), completePure k (fun i => f (σ i))

/-- Genuine symmetric Hilbert tensor sector, constructed from actual source
pure tensors and then closed in the positive tensor completion. -/
def symmetricPower (k : ℕ) : Submodule ℂ (UniformSpace.Completion (Power k)) :=
  (Submodule.span ℂ (Set.range (symTensor k))).topologicalClosure
instance symmetricComplete (k : ℕ) : CompleteSpace (symmetricPower k) :=
  (Submodule.isClosed_topologicalClosure (Submodule.span ℂ (Set.range (symTensor k)))).completeSpace_coe
instance symmetricReal (k : ℕ) : NormedSpace ℝ (symmetricPower k) :=
  NormedSpace.restrictScalars ℝ ℂ (symmetricPower k)
abbrev SymmetricFock := lp (fun k : ℕ => symmetricPower k) 2
instance fockReal : NormedSpace ℝ SymmetricFock :=
  NormedSpace.restrictScalars ℝ ℂ SymmetricFock

theorem symTensor_mem (k : ℕ) (f : Fin k → OneParticle) :
    symTensor k f ∈ symmetricPower k := by
  apply Submodule.le_topologicalClosure
  exact Submodule.subset_span ⟨f,rfl⟩

/-- Independently derived finite permutation Gram law in genuine Hilbert
tensor powers. This is an exact equality, not an assumed Gram record. -/
theorem symTensor_inner (k : ℕ) (f g : Fin k → OneParticle) :
    inner ℂ (symTensor k f) (symTensor k g) =
      star (1/(k.factorial:ℂ)) * (1/(k.factorial:ℂ)) *
        ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
          ∏ i,inner ℂ (f (σ i)) (g (τ i)) := by
  simp (config := {congrConsts := false}) only [symTensor,inner_smul_left,
    inner_smul_right,sum_inner,inner_sum,complete_pure_inner,starRingEnd_apply]
  rw [← Finset.mul_sum,Finset.sum_comm]
  ring

def tensorWord (q : Fin 2 → OneParticle) (k : ℕ) (a : Fin k → Fin 2) : Power k :=
  pure k (fun i => q (a i))

theorem tensor_word_inner (q : Fin 2 → OneParticle) (hq : Orthonormal ℂ q)
    (k : ℕ) (a b : Fin k → Fin 2) :
    inner ℂ (tensorWord q k a) (tensorWord q k b) = if a=b then 1 else 0 := by
  rw [tensorWord,tensorWord,pure_inner]
  simp_rw [orthonormal_iff_ite.mp hq]
  rw [Fintype.prod_boole]
  by_cases h : a=b
  · subst b; simp
  · have hn : ¬∀ i,a i=b i := fun he => h (funext he)
    simp (config := {congrConsts := false}) [h,hn]

/-- Actual source-mode symmetric Gram reduces to a FINITE exact
permutation equality count. No occupation coefficient is assumed. -/
theorem sym_word_inner (q : Fin 2 → OneParticle) (hq : Orthonormal ℂ q)
    (k : ℕ) (a b : Fin k → Fin 2) :
    inner ℂ (symTensor k (fun i => q (a i))) (symTensor k (fun i => q (b i))) =
      star (1/(k.factorial:ℂ)) * (1/(k.factorial:ℂ)) *
        ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
          (if (fun i => a (σ i))=(fun i => b (τ i)) then (1:ℂ) else 0) := by
  rw [symTensor_inner]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro τ _
  simpa [tensorWord,pure_inner] using
    tensor_word_inner q hq k (fun i => a (σ i)) (fun i => b (τ i))

end SixBirdsQGGR.Literature.SourceModeFockIsometry
end


/-! P6257 finite exact permutation counts and actual symmetric source
normalization. SOURCE ONLY / UNCOMPILED. No Gram law is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
open scoped BigOperators InnerProductSpace
namespace SixBirdsQGGR.Literature.SourceModeFockIsometry
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter

abbrev Stabilizer {k : ℕ} (a : Fin k → Fin 2) :=
  {σ : Equiv.Perm (Fin k) // a ∘ σ = a}
def stabilizerCard {k : ℕ} (a : Fin k → Fin 2) : ℕ := Fintype.card (Stabilizer a)

def matchingStabilizerEquiv {k : ℕ} (a : Fin k → Fin 2) (σ : Equiv.Perm (Fin k)) :
    {τ : Equiv.Perm (Fin k) // (fun i => a (σ i)) = (fun i => a (τ i))} ≃ Stabilizer a where
  toFun τ := ⟨σ.symm.trans τ.1,by
    funext i
    have h := congrFun τ.2 (σ.symm i)
    simpa using h.symm⟩
  invFun ρ := ⟨σ.trans ρ.1,by
    funext i
    exact (congrFun ρ.2 (σ i)).symm⟩
  left_inv τ := by apply Subtype.ext; ext i; simp
  right_inv ρ := by apply Subtype.ext; ext i; simp

theorem matching_row_count {k : ℕ} (a : Fin k → Fin 2) (σ : Equiv.Perm (Fin k)) :
    (∑ τ : Equiv.Perm (Fin k),
      if (fun i => a (σ i)) = (fun i => a (τ i)) then (1:ℂ) else 0) =
      (stabilizerCard a:ℂ) := by
  have hc := Fintype.card_congr (matchingStabilizerEquiv a σ)
  have hs : (∑ τ : Equiv.Perm (Fin k),
      if (fun i => a (σ i)) = (fun i => a (τ i)) then (1:ℂ) else 0) =
      (Fintype.card {τ : Equiv.Perm (Fin k) //
        (fun i => a (σ i)) = (fun i => a (τ i))}:ℂ) := by
    simp (config := {congrConsts := false}) [Fintype.card_subtype,Finset.sum_boole]
  rw [hs,hc]
  rfl

theorem sym_word_self (q : Fin 2 → OneParticle) (hq : Orthonormal ℂ q)
    (k : ℕ) (a : Fin k → Fin 2) :
    inner ℂ (symTensor k (fun i => q (a i))) (symTensor k (fun i => q (a i))) =
      (stabilizerCard a:ℂ)/(k.factorial:ℂ) := by
  rw [sym_word_inner q hq]
  simp_rw [matching_row_count]
  have hk : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  simp (config := {congrConsts := false}) [Finset.sum_const,Fintype.card_perm,nsmul_eq_mul]
  field_simp [hk]
  <;> ring

def colorCount {k : ℕ} (a : Fin k → Fin 2) (r : Fin 2) : ℕ :=
  ∑ i, if a i=r then 1 else 0

theorem color_count_eq_card {k : ℕ} (a : Fin k → Fin 2) (r : Fin 2) :
    colorCount a r = Fintype.card {i // a i=r} := by
  simp (config := {congrConsts := false}) [colorCount,Fintype.card_subtype,Finset.sum_boole]

theorem color_count_permuted {k : ℕ} (a : Fin k → Fin 2) (r : Fin 2)
    (σ : Equiv.Perm (Fin k)) : colorCount (fun i => a (σ i)) r = colorCount a r := by
  exact Fintype.sum_equiv σ _ _ (fun _ => rfl)

theorem matching_preserves_count {k : ℕ} (a b : Fin k → Fin 2)
    (σ τ : Equiv.Perm (Fin k))
    (h : (fun i => a (σ i)) = (fun i => b (τ i))) (r : Fin 2) :
    colorCount a r = colorCount b r := by
  calc
    _ = colorCount (fun i => a (σ i)) r := (color_count_permuted a r σ).symm
    _ = colorCount (fun i => b (τ i)) r := congrArg (fun f => colorCount f r) h
    _ = _ := color_count_permuted b r τ

theorem sym_word_orthogonal_of_count_ne (q : Fin 2 → OneParticle) (hq : Orthonormal ℂ q)
    (k : ℕ) (a b : Fin k → Fin 2) (r : Fin 2) (h : colorCount a r ≠ colorCount b r) :
    inner ℂ (symTensor k (fun i => q (a i))) (symTensor k (fun i => q (b i))) = 0 := by
  have hn : ∀ σ τ : Equiv.Perm (Fin k),
      (fun i => a (σ i)) ≠ (fun i => b (τ i)) := by
    intro σ τ he
    exact h (matching_preserves_count a b σ τ he r)
  rw [sym_word_inner q hq]
  simp (config := {congrConsts := false}) [hn]

theorem stabilizer_card_positive {k : ℕ} (a : Fin k → Fin 2) : 0 < stabilizerCard a := by
  have : Nonempty (Stabilizer a) := ⟨⟨Equiv.refl _,rfl⟩⟩
  exact Fintype.card_pos

theorem stabilizer_card_colors {k : ℕ} (a : Fin k → Fin 2) :
    stabilizerCard a = (colorCount a 0).factorial * (colorCount a 1).factorial := by
  rw [stabilizerCard,DomMulAct.stabilizer_card]
  simp (config := {congrConsts := false}) only [← color_count_eq_card]
  simp (config := {congrConsts := false}) [Fin.prod_univ_succ]

def blockColor (n m : ℕ) : Fin n ⊕ Fin m → Fin 2
  | .inl _ => 0
  | .inr _ => 1
def blockWord (n m : ℕ) : Fin (n+m) → Fin 2 :=
  blockColor n m ∘ finSumFinEquiv.symm

theorem block_count_zero (n m : ℕ) : colorCount (blockWord n m) 0 = n := by
  calc
    _ = ∑ j : Fin n ⊕ Fin m, if blockColor n m j=0 then 1 else 0 :=
      Fintype.sum_equiv finSumFinEquiv.symm _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_sum_type]
      simp (config := {congrConsts := false}) [blockColor]

theorem block_count_one (n m : ℕ) : colorCount (blockWord n m) 1 = m := by
  calc
    _ = ∑ j : Fin n ⊕ Fin m, if blockColor n m j=1 then 1 else 0 :=
      Fintype.sum_equiv finSumFinEquiv.symm _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_sum_type]
      simp (config := {congrConsts := false}) [blockColor]

theorem block_stabilizer (n m : ℕ) :
    stabilizerCard (blockWord n m) = n.factorial*m.factorial := by
  rw [stabilizer_card_colors,block_count_zero,block_count_one]

def normalization {k : ℕ} (a : Fin k → Fin 2) : ℝ :=
  Real.sqrt ((k.factorial:ℝ)/(stabilizerCard a:ℝ))
def normalizedWord (q : Fin 2 → OneParticle) (k : ℕ) (a : Fin k → Fin 2) :
    UniformSpace.Completion (Power k) :=
  (normalization a:ℂ) • symTensor k (fun i => q (a i))

theorem normalization_sq {k : ℕ} (a : Fin k → Fin 2) :
    (normalization a:ℂ)^2 = (k.factorial:ℂ)/(stabilizerCard a:ℂ) := by
  unfold normalization
  have hh := congrArg (fun t : ℝ => (t:ℂ))
    (Real.sq_sqrt (show (0:ℝ) ≤ (k.factorial:ℝ)/(stabilizerCard a:ℝ) by positivity))
  push_cast at hh
  exact hh

theorem normalized_word_self (q : Fin 2 → OneParticle) (hq : Orthonormal ℂ q)
    (k : ℕ) (a : Fin k → Fin 2) :
    inner ℂ (normalizedWord q k a) (normalizedWord q k a) = 1 := by
  have hk : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have ha : (stabilizerCard a:ℂ) ≠ 0 := by exact_mod_cast (stabilizer_card_positive a).ne'
  rw [normalizedWord,inner_smul_left,inner_smul_right,sym_word_self q hq]
  have hs : star (normalization a:ℂ) = (normalization a:ℂ) := by
    change (starRingEnd ℂ) (normalization a:ℂ) = (normalization a:ℂ)
    exact Complex.conj_ofReal _
  simp (config := {congrConsts := false}) only [starRingEnd_apply]
  rw [hs,← mul_assoc,← pow_two,normalization_sq]
  field_simp [hk,ha]

theorem normalized_word_mem (q : Fin 2 → OneParticle) (k : ℕ) (a : Fin k → Fin 2) :
    normalizedWord q k a ∈ symmetricPower k :=
  (symmetricPower k).smul_mem _ (symTensor_mem k _)

theorem normalized_word_orthogonal_of_count_ne (q : Fin 2 → OneParticle)
    (hq : Orthonormal ℂ q) (k : ℕ) (a b : Fin k → Fin 2) (r : Fin 2)
    (h : colorCount a r ≠ colorCount b r) :
    inner ℂ (normalizedWord q k a) (normalizedWord q k b) = 0 := by
  rw [normalizedWord,normalizedWord,inner_smul_left,inner_smul_right,
    sym_word_orthogonal_of_count_ne q hq k a b r h]
  ring

/-- Actual normalized source symmetric state; no occupation target is read
by its definition. The norm follows from the tensor/permutation laws. -/
def sourceSymmetricState (R : ℝ) (A B : Source.Space) (n m : ℕ) :
    symmetricPower (n+m) :=
  ⟨normalizedWord (actualPair R A B) (n+m) (blockWord n m),normalized_word_mem _ _ _⟩

theorem source_state_normalized {R : ℝ} (A B : Source.Space)
    (hR : 0 < R) (hsep : 2*R < dist A B) (n m : ℕ) :
    inner ℂ (sourceSymmetricState R A B n m) (sourceSymmetricState R A B n m) = 1 :=
  normalized_word_self _ (actual_pair_orthonormal A B hR hsep) _ _

theorem source_state_factorial_formula (R : ℝ) (A B : Source.Space) (n m : ℕ) :
    (sourceSymmetricState R A B n m : UniformSpace.Completion (Power (n+m))) =
      (Real.sqrt (((n+m).factorial:ℝ)/(n.factorial*m.factorial:ℕ)):ℂ) •
        symTensor (n+m) (fun i => actualPair R A B (blockWord n m i)) := by
  simp (config := {congrConsts := false}) [sourceSymmetricState,normalizedWord,
    normalization,block_stabilizer]

end SixBirdsQGGR.Literature.SourceModeFockIsometry
end


/- Source chunk: SourceModeSectorIsometry.lean -/

/-! P6257 actual source symmetric-Fock sector inclusion. SOURCE ONLY /
UNCOMPILED. The creation/deletion identification is a separate continuation
in this same bounded construction, not assumed by the isometry. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
open scoped BigOperators InnerProductSpace
namespace SixBirdsQGGR.Literature.SourceModeFockIsometry
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter

def castWord {k l : ℕ} (h : k=l) (a : Fin k → Fin 2) : Fin l → Fin 2 :=
  fun i => a (Fin.cast h.symm i)
theorem cast_word_count {k l : ℕ} (h : k=l) (a : Fin k → Fin 2) (r : Fin 2) :
    colorCount (castWord h a) r = colorCount a r := by cases h; rfl

def fockWord (q : Fin 2 → OneParticle) (k : ℕ) (a : Fin k → Fin 2) : SymmetricFock :=
  lp.single 2 k ⟨normalizedWord q k a,normalized_word_mem q k a⟩

theorem fock_word_cast (q : Fin 2 → OneParticle) {k l : ℕ}
    (h : k=l) (a : Fin k → Fin 2) : fockWord q l (castWord h a) = fockWord q k a := by
  cases h
  rfl

theorem fock_word_same_inner (q : Fin 2 → OneParticle) (k : ℕ)
    (a b : Fin k → Fin 2) :
    inner ℂ (fockWord q k a) (fockWord q k b) =
      inner ℂ (normalizedWord q k a) (normalizedWord q k b) := by
  simp (config := {congrConsts := false}) [fockWord,lp.inner_single_left,lp.single_apply]

theorem fock_word_different_degrees (q : Fin 2 → OneParticle) (k l : ℕ)
    (a : Fin k → Fin 2) (b : Fin l → Fin 2) (h : k≠l) :
    inner ℂ (fockWord q k a) (fockWord q l b) = 0 := by
  simp (config := {congrConsts := false}) [fockWord,lp.inner_single_left,lp.single_apply,h,h.symm]

def blockFock (q : Fin 2 → OneParticle) (p : ActualOccupationWickReturn.Occupation) :
    SymmetricFock := fockWord q (p.1+p.2) (blockWord p.1 p.2)

theorem block_fock_inner (q : Fin 2 → OneParticle) (hq : Orthonormal ℂ q)
    (n m r s : ℕ) :
    inner ℂ (blockFock q (n,m)) (blockFock q (r,s)) =
      if (n,m)=(r,s) then 1 else 0 := by
  by_cases hp : (n,m)=(r,s)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
    rw [if_pos rfl]
    change inner ℂ (fockWord q (n+m) (blockWord n m))
      (fockWord q (n+m) (blockWord n m)) = 1
    rw [fock_word_same_inner]
    exact normalized_word_self q hq (n+m) (blockWord n m)
  · rw [if_neg hp]
    by_cases hd : n+m=r+s
    · have hn : n≠r := by
        intro he
        have hs : m=s := by omega
        exact hp (Prod.ext he hs)
      change inner ℂ (fockWord q (n+m) (blockWord n m))
        (fockWord q (r+s) (blockWord r s)) = 0
      rw [← fock_word_cast q hd.symm (blockWord r s),fock_word_same_inner]
      apply normalized_word_orthogonal_of_count_ne q hq _ _ _ 0
      simpa [cast_word_count,block_count_zero] using hn
    · exact fock_word_different_degrees q (n+m) (r+s) _ _ hd

theorem block_fock_orthonormal (q : Fin 2 → OneParticle) (hq : Orthonormal ℂ q) :
    Orthonormal ℂ (blockFock q) := by
  rw [orthonormal_iff_ite]
  rintro ⟨n,m⟩ ⟨r,s⟩
  exact block_fock_inner q hq n m r s

def sourceFamily (R : ℝ) (A B : Source.Space)
    (p : Unit × ActualOccupationWickReturn.Occupation) : SymmetricFock :=
  blockFock (actualPair R A B) p.2

theorem source_family_orthonormal {R : ℝ} (A B : Source.Space)
    (hR : 0 < R) (hsep : 2*R < dist A B) : Orthonormal ℂ (sourceFamily R A B) := by
  apply (block_fock_orthonormal _ (actual_pair_orthonormal A B hR hsep)).comp
  rintro ⟨u,p⟩ ⟨v,q⟩ he
  exact Prod.ext (Subsingleton.elim u v) he

/-- Infinite occupation Hilbert -> ACTUAL source symmetric tensor Fock.
Completeness and orthogonality supply this extension; no finite cap. -/
def sourceIsometry {R : ℝ} (A B : Source.Space)
    (hR : 0 < R) (hsep : 2*R < dist A B) :
    ActualOccupationWickReturn.Hilbert →ₗᵢ[ℂ] SymmetricFock :=
  (source_family_orthonormal A B hR hsep).orthogonalFamily.linearIsometry

theorem source_isometry_hket {R : ℝ} (A B : Source.Space)
    (hR : 0 < R) (hsep : 2*R < dist A B) (n m : ℕ) :
    sourceIsometry A B hR hsep (ActualOccupationWickReturn.hket n m) =
      blockFock (actualPair R A B) (n,m) := by
  simp (config := {congrConsts := false}) [sourceIsometry,ActualOccupationWickReturn.hket,
    OrthogonalFamily.linearIsometry_apply_single,LinearIsometry.toSpanSingleton_apply,sourceFamily]

theorem source_isometry_inner {R : ℝ} (A B : Source.Space)
    (hR : 0 < R) (hsep : 2*R < dist A B)
    (u v : ActualOccupationWickReturn.Hilbert) :
    inner ℂ (sourceIsometry A B hR hsep u) (sourceIsometry A B hR hsep v) = inner ℂ u v :=
  (sourceIsometry A B hR hsep).inner_map_map u v

def sourceCore {R : ℝ} (A B : Source.Space) (hR : 0 < R) (hsep : 2*R < dist A B) :
    ActualOccupationWickReturn.Core →ₗ[ℂ] SymmetricFock :=
  (sourceIsometry A B hR hsep).toLinearMap.comp ActualOccupationWickReturn.embed

theorem source_core_ket {R : ℝ} (A B : Source.Space) (hR : 0 < R)
    (hsep : 2*R < dist A B) (n m : ℕ) :
    sourceCore A B hR hsep (ActualOccupationWickReturn.ket n m) =
      blockFock (actualPair R A B) (n,m) := by
  simp (config := {congrConsts := false}) [sourceCore,LinearMap.comp_apply,
    ActualOccupationWickReturn.embed_ket,source_isometry_hket]

theorem occupation_embed_injective : Function.Injective ActualOccupationWickReturn.embed := by
  have ho : Orthonormal ℂ (fun p : ActualOccupationWickReturn.Occupation =>
      ActualOccupationWickReturn.hket p.1 p.2) := by
    rw [orthonormal_iff_ite]
    rintro ⟨n,m⟩ ⟨r,s⟩
    exact ActualOccupationWickReturn.hket_inner n m r s
  exact linearIndependent_iff_injective_finsuppLinearCombination.mp ho.linearIndependent

theorem source_core_injective {R : ℝ} (A B : Source.Space)
    (hR : 0 < R) (hsep : 2*R < dist A B) :
    Function.Injective (sourceCore A B hR hsep) :=
  (sourceIsometry A B hR hsep).injective.comp occupation_embed_injective

/-- Matrix readout return for the independently constructed source-sector
isometry. This is not yet the insertion/deletion operator identification. -/
theorem source_core_matrix_return {R : ℝ} (A B : Source.Space)
    (hR : 0 < R) (hsep : 2*R < dist A B)
    (v w : ActualOccupationWickReturn.Core) :
    inner ℂ (sourceCore A B hR hsep v) (sourceCore A B hR hsep w) =
      inner ℂ (ActualOccupationWickReturn.embed v) (ActualOccupationWickReturn.embed w) :=
  (sourceIsometry A B hR hsep).inner_map_map _ _

end SixBirdsQGGR.Literature.SourceModeFockIsometry
end


/- Source chunk: SourceModeSymmetricCreation.lean -/

/-! Canonical symmetric creation is defined independently as sqrt(k+1)
times orthogonal projection of tensor prepending. SOURCE ONLY / UNCOMPILED.
No occupation operator is used in its definition. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
open scoped BigOperators TensorProduct InnerProductSpace
namespace SixBirdsQGGR.Literature.SourceModeFockIsometry

def postcomposePerm {k : ℕ} (ρ : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin k) where
  toFun σ := σ.trans ρ
  invFun σ := σ.trans ρ.symm
  left_inv σ := by ext i; simp
  right_inv σ := by ext i; simp

theorem symTensor_permuted (k : ℕ) (f : Fin k → OneParticle) (ρ : Equiv.Perm (Fin k)) :
    symTensor k (fun i => f (ρ i)) = symTensor k f := by
  unfold symTensor
  congr 1
  exact Fintype.sum_equiv (postcomposePerm ρ) _ _ (fun _ => rfl)

def precomposePerm {k : ℕ} (ρ : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin k) where
  toFun σ := ρ.trans σ
  invFun σ := ρ.symm.trans σ
  left_inv σ := by ext i; simp
  right_inv σ := by ext i; simp

theorem permanent_second_permuted (k : ℕ) (f g : Fin k → OneParticle)
    (τ : Equiv.Perm (Fin k)) :
    (∑ σ : Equiv.Perm (Fin k), ∏ i,inner ℂ (f (σ i)) (g (τ i))) =
      ∑ σ : Equiv.Perm (Fin k), ∏ i,inner ℂ (f (σ i)) (g i) := by
  apply Fintype.sum_equiv (precomposePerm τ.symm) _ _
  intro σ
  apply Fintype.prod_equiv τ _ _
  intro i
  simp (config := {congrConsts := false}) [precomposePerm]

theorem sym_inner_pure (k : ℕ) (f g : Fin k → OneParticle) :
    inner ℂ (symTensor k f) (symTensor k g) = inner ℂ (symTensor k f) (completePure k g) := by
  rw [symTensor_inner]
  have hk : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [Finset.sum_comm]
  simp_rw [permanent_second_permuted]
  simp (config := {congrConsts := false}) only [symTensor,inner_smul_left,sum_inner,
    complete_pure_inner,Finset.sum_const,Finset.card_univ,Fintype.card_perm,
    Fintype.card_fin,nsmul_eq_mul,starRingEnd_apply]
  field_simp [hk]
  <;> ring

theorem sym_pure_inner (k : ℕ) (f g : Fin k → OneParticle) :
    inner ℂ (symTensor k f) (symTensor k g) = inner ℂ (completePure k f) (symTensor k g) := by
  rw [← inner_conj_symm, sym_inner_pure, ← inner_conj_symm]
  simp only [starRingEnd_apply,star_star]

theorem project_completePure (k : ℕ) (f : Fin k → OneParticle) :
    (symmetricPower k).starProjection (completePure k f) = symTensor k f := by
  apply Submodule.eq_starProjection_of_mem_orthogonal (symTensor_mem k f)
  rw [symmetricPower,Submodule.orthogonal_closure]
  have hspan : Submodule.span ℂ (Set.range (symTensor k)) ≤
      (innerSL ℂ (completePure k f - symTensor k f)).ker := by
    apply Submodule.span_le.mpr
    rintro y ⟨g,rfl⟩
    change inner ℂ (completePure k f - symTensor k f) (symTensor k g) = 0
    rw [inner_sub_left,← sym_pure_inner]
    ring
  rw [Submodule.mem_orthogonal']
  intro y hy
  exact hspan hy

def prependLinear (k : ℕ) (h : OneParticle) : Power k →ₗ[ℂ] Power (k+1) :=
  TensorProduct.mk ℂ OneParticle (Power k) h
def prependContinuous (k : ℕ) (h : OneParticle) : Power k →L[ℂ] Power (k+1) :=
  (prependLinear k h).mkContinuous ‖h‖ (by
    intro z
    change ‖h ⊗ₜ[ℂ] z‖ ≤ ‖h‖*‖z‖
    exact (TensorProduct.norm_tmul h z).le)
def completePrepend (k : ℕ) (h : OneParticle) :
    UniformSpace.Completion (Power k) →L[ℂ] UniformSpace.Completion (Power (k+1)) :=
  (prependContinuous k h).completion

theorem complete_prepend_pure (k : ℕ) (h : OneParticle) (f : Fin k → OneParticle) :
    completePrepend k h (completePure k f) = completePure (k+1) (Fin.cons h f) := by
  rw [completePrepend,completePure,ContinuousLinearMap.completion_apply_coe]
  rfl

def liftPerm {k : ℕ} (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k+1)) :=
  ((finSuccEquiv k).trans (Equiv.optionCongr σ)).trans (finSuccEquiv k).symm

theorem cons_permuted (k : ℕ) (h : OneParticle) (f : Fin k → OneParticle)
    (σ : Equiv.Perm (Fin k)) :
    (Fin.cons h (fun i => f (σ i))) = fun i => (Fin.cons h f : Fin (k+1) → OneParticle) (liftPerm σ i) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp (config := {congrConsts := false}) [liftPerm]
  · intro i
    simp (config := {congrConsts := false}) [liftPerm]

theorem project_prepend_symTensor (k : ℕ) (h : OneParticle) (f : Fin k → OneParticle) :
    (symmetricPower (k+1)).starProjection (completePrepend k h (symTensor k f)) =
      symTensor (k+1) (Fin.cons h f) := by
  rw [symTensor,map_smul,map_sum,map_smul,map_sum]
  simp_rw [complete_prepend_pure,project_completePure,cons_permuted,symTensor_permuted]
  have hk : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul,one_div,inv_mul_cancel₀ hk,one_smul]

/-- Actual degree creation, on the entire symmetric k-particle Hilbert
sector. It is not defined by conjugating an occupation ladder. -/
def createDegree (k : ℕ) (h : OneParticle) : symmetricPower k →L[ℂ] symmetricPower (k+1) :=
  (Real.sqrt (k+1:ℝ):ℂ) •
    ((symmetricPower (k+1)).orthogonalProjection.comp
      ((completePrepend k h).comp (symmetricPower k).subtypeL))

/-- Actual degree annihilation is the Hilbert adjoint of degree creation;
the vacuum annihilator is zero on the graded finite-particle core. -/
def annihilateDegree (k : ℕ) (h : OneParticle) : symmetricPower (k+1) →L[ℂ] symmetricPower k :=
  (createDegree k h).adjoint

theorem create_degree_symTensor (k : ℕ) (h : OneParticle) (f : Fin k → OneParticle) :
    (createDegree k h ⟨symTensor k f,symTensor_mem k f⟩ :
      UniformSpace.Completion (Power (k+1))) =
      (Real.sqrt (k+1:ℝ):ℂ) • symTensor (k+1) (Fin.cons h f) := by
  change (Real.sqrt (k+1:ℝ):ℂ) •
    (symmetricPower (k+1)).starProjection (completePrepend k h (symTensor k f)) = _
  rw [project_prepend_symTensor]

end SixBirdsQGGR.Literature.SourceModeFockIsometry
end


/- Source chunk: SourceModeNormalizedCreation.lean -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
open scoped BigOperators InnerProductSpace
namespace SixBirdsQGGR.Literature.SourceModeFockIsometry

def wordPerm {k : ℕ} (a b : Fin k → Fin 2)
    (h : ∀ r,colorCount a r=colorCount b r) : Equiv.Perm (Fin k) :=
  Equiv.ofFiberEquiv (fun r => Fintype.equivOfCardEq
    ((color_count_eq_card b r).symm.trans ((h r).symm.trans (color_count_eq_card a r))))

theorem word_perm_map {k : ℕ} (a b : Fin k → Fin 2)
    (h : ∀ r,colorCount a r=colorCount b r) (i : Fin k) : a (wordPerm a b h i)=b i :=
  Equiv.ofFiberEquiv_map _ i

theorem normalized_word_eq_of_counts (q : Fin 2 → OneParticle) (k : ℕ)
    (a b : Fin k → Fin 2) (h : ∀ r,colorCount a r=colorCount b r) :
    normalizedWord q k a = normalizedWord q k b := by
  have hs : stabilizerCard a=stabilizerCard b := by
    rw [stabilizer_card_colors,stabilizer_card_colors,h 0,h 1]
  have ht : symTensor k (fun i => q (a i)) = symTensor k (fun i => q (b i)) := by
    have he := symTensor_permuted k (fun i => q (a i)) (wordPerm a b h)
    simpa only [word_perm_map] using he.symm
  simp (config := {congrConsts := false}) [normalizedWord,normalization,hs,ht]

theorem normalization_eq_of_counts {k : ℕ} (a b : Fin k → Fin 2)
    (h : ∀ r,colorCount a r=colorCount b r) : normalization a = normalization b := by
  have hs : stabilizerCard a=stabilizerCard b := by
    rw [stabilizer_card_colors,stabilizer_card_colors,h 0,h 1]
  simp (config := {congrConsts := false}) [normalization,hs]

theorem fock_word_eq_of_counts (q : Fin 2 → OneParticle) (k : ℕ)
    (a b : Fin k → Fin 2) (h : ∀ r,colorCount a r=colorCount b r) :
    fockWord q k a = fockWord q k b := by
  unfold fockWord
  congr 1
  exact Subtype.ext (normalized_word_eq_of_counts q k a b h)

theorem color_count_cons {k : ℕ} (a : Fin k → Fin 2) (r c : Fin 2) :
    colorCount (Fin.cons r a) c = (if r=c then 1 else 0)+colorCount a c := by
  unfold colorCount
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]

theorem stabilizer_cons {k : ℕ} (a : Fin k → Fin 2) (r : Fin 2) :
    stabilizerCard (Fin.cons r a) = (colorCount a r+1)*stabilizerCard a := by
  rw [stabilizer_card_colors,stabilizer_card_colors]
  fin_cases r <;>
    norm_num [color_count_cons,Nat.one_add,Nat.factorial_succ] <;> ring

theorem normalization_real_sq {k : ℕ} (a : Fin k → Fin 2) :
    normalization a ^ 2 = (k.factorial:ℝ)/(stabilizerCard a:ℝ) :=
  Real.sq_sqrt (by positivity)

theorem normalization_ladder {k : ℕ} (a : Fin k → Fin 2) (r : Fin 2) :
    Real.sqrt (k+1:ℝ)*normalization a =
      Real.sqrt (colorCount a r+1:ℝ)*normalization (Fin.cons r a) := by
  have ha : (stabilizerCard a:ℝ) ≠ 0 := by exact_mod_cast (stabilizer_card_positive a).ne'
  have hr : (colorCount a r+1:ℝ) ≠ 0 := by positivity
  apply (sq_eq_sq₀ (by unfold normalization; positivity) (by unfold normalization; positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
    normalization_real_sq,normalization_real_sq,stabilizer_cons,Nat.factorial_succ]
  push_cast
  field_simp [ha,hr]
  <;> ring

theorem create_degree_normalized_word (q : Fin 2 → OneParticle) (k : ℕ)
    (a : Fin k → Fin 2) (r : Fin 2) :
    (createDegree k (q r) ⟨normalizedWord q k a,normalized_word_mem q k a⟩ :
      UniformSpace.Completion (Power (k+1))) =
      (Real.sqrt (colorCount a r+1:ℝ):ℂ) • normalizedWord q (k+1) (Fin.cons r a) := by
  have hv : (⟨normalizedWord q k a,normalized_word_mem q k a⟩ : symmetricPower k) =
      (normalization a:ℂ) • ⟨symTensor k (fun i => q (a i)),symTensor_mem k _⟩ := by
    apply Subtype.ext
    rfl
  rw [hv,map_smul]
  change (normalization a:ℂ) •
    (createDegree k (q r) ⟨symTensor k (fun i => q (a i)),symTensor_mem k _⟩ :
      UniformSpace.Completion (Power (k+1))) = _
  rw [create_degree_symTensor]
  have he : (Fin.cons (q r) (fun i => q (a i))) = fun i => q ((Fin.cons r a : Fin (k+1) → Fin 2) i) := by
    funext i
    refine Fin.cases rfl (fun _ => rfl) i
  rw [he,normalizedWord,smul_smul,smul_smul]
  congr 1
  have hc := congrArg (fun z : ℝ => (z:ℂ)) (normalization_ladder a r)
  push_cast at hc
  simpa [mul_comm] using hc

end SixBirdsQGGR.Literature.SourceModeFockIsometry
end


/- Source chunk: SourceModeSymmetricDeletion.lean -/

/-! Actual contraction/deletion in completed source tensors, before modal
specialization. SOURCE ONLY / UNCOMPILED. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
open scoped BigOperators InnerProductSpace TensorProduct
namespace SixBirdsQGGR.Literature.SourceModeFockIsometry

def deleteEntry {E : Type} {k : ℕ} (f : Fin (k+1) → E) (j : Fin (k+1)) : Fin k → E :=
  fun i => f (Equiv.swap 0 j i.succ)

theorem prepend_adjoint_pure (k : ℕ) (h : OneParticle) (f : Fin (k+1) → OneParticle) :
    (completePrepend k h).adjoint (completePure (k+1) f) =
      inner ℂ h (f 0) • completePure k (fun i => f i.succ) := by
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x =>
    rw [completePrepend,ContinuousLinearMap.completion_apply_coe]
    change inner ℂ (↑(prependContinuous k h x) : UniformSpace.Completion (Power (k+1)))
      (↑(pure (k+1) f) : UniformSpace.Completion (Power (k+1))) = _
    rw [UniformSpace.Completion.inner_coe]
    change inner ℂ (h ⊗ₜ[ℂ] x) (f 0 ⊗ₜ[ℂ] pure k (fun i => f i.succ)) = _
    rw [TensorProduct.inner_tmul,inner_smul_right,completePure,UniformSpace.Completion.inner_coe]

theorem sum_completePure (k : ℕ) (f : Fin k → OneParticle) :
    (∑ σ : Equiv.Perm (Fin k), completePure k (fun i => f (σ i))) =
      (k.factorial:ℂ) • symTensor k f := by
  have hk : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  simp (config := {congrConsts := false}) [symTensor,smul_smul,hk]

/-- Exact actual tensor contraction of the permutation average. This finite
deletion formula pays absence of leakage into orthogonal particle modes. -/
theorem prepend_adjoint_symTensor (k : ℕ) (h : OneParticle) (f : Fin (k+1) → OneParticle) :
    (completePrepend k h).adjoint (symTensor (k+1) f) =
      (1/(k+1:ℂ)) • ∑ j : Fin (k+1),
        inner ℂ h (f j) • symTensor k (deleteEntry f j) := by
  rw [symTensor,map_smul,map_sum]
  simp_rw [prepend_adjoint_pure]
  have he :
      (∑ p : Fin (k+1) × Equiv.Perm (Fin k),
        inner ℂ h (f p.1) • completePure k (fun i => deleteEntry f p.1 (p.2 i))) =
      ∑ σ : Equiv.Perm (Fin (k+1)),
        inner ℂ h (f (σ 0)) • completePure k (fun i => f (σ i.succ)) := by
    apply Fintype.sum_equiv Equiv.Perm.decomposeFin.symm _ _
    rintro ⟨j,τ⟩
    simp (config := {congrConsts := false}) [deleteEntry,
      Equiv.Perm.decomposeFin_symm_apply_zero,Equiv.Perm.decomposeFin_symm_apply_succ]
  rw [← he,Fintype.sum_prod_type]
  simp_rw [← Finset.smul_sum,sum_completePure,smul_smul]
  simp only [Finset.smul_sum,smul_smul]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  have hk : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hk1 : (k+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [Nat.factorial_succ]
  push_cast
  field_simp [hk,hk1]
  <;> ring

theorem prepend_adjoint_symTensor_mem (k : ℕ) (h : OneParticle)
    (f : Fin (k+1) → OneParticle) :
    (completePrepend k h).adjoint (symTensor (k+1) f) ∈ symmetricPower k := by
  rw [prepend_adjoint_symTensor]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro j _
  exact (symmetricPower k).smul_mem _ (symTensor_mem k _)

theorem annihilate_degree_as_contraction (k : ℕ) (h : OneParticle)
    (f : Fin (k+1) → OneParticle) :
    (annihilateDegree k h ⟨symTensor (k+1) f,symTensor_mem (k+1) f⟩ :
      UniformSpace.Completion (Power k)) =
      (Real.sqrt (k+1:ℝ):ℂ) • (completePrepend k h).adjoint (symTensor (k+1) f) := by
  have hv := prepend_adjoint_symTensor_mem k h f
  change ((createDegree k h).adjoint
      ⟨symTensor (k+1) f,symTensor_mem (k+1) f⟩ : UniformSpace.Completion (Power k)) = _
  simp (config := {congrConsts := false}) only [createDegree,map_smulₛₗ,
    ContinuousLinearMap.adjoint_comp,Submodule.adjoint_subtypeL,
    Submodule.adjoint_orthogonalProjection,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,starRingEnd_apply,Complex.conj_ofReal]
  have hs : star (Real.sqrt (k+1:ℝ):ℂ)=(Real.sqrt (k+1:ℝ):ℂ) :=
    Complex.conj_ofReal _
  change star (Real.sqrt (k+1:ℝ):ℂ) •
    ((symmetricPower k).orthogonalProjection
      ((completePrepend k h).adjoint (symTensor (k+1) f)) :
      UniformSpace.Completion (Power k)) = _
  rw [hs,Submodule.orthogonalProjection_mem_subspace_eq_self
    ⟨(completePrepend k h).adjoint (symTensor (k+1) f),hv⟩]

theorem color_count_delete {k : ℕ} (a : Fin (k+1) → Fin 2) (j : Fin (k+1)) (r : Fin 2) :
    colorCount a r = (if a j=r then 1 else 0)+colorCount (deleteEntry a j) r := by
  have hf : Fin.cons (a j) (deleteEntry a j) = fun i => a (Equiv.swap 0 j i) := by
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    simp
  have hc := color_count_permuted a r (Equiv.swap 0 j)
  rw [← hf,color_count_cons] at hc
  exact hc.symm

theorem deleted_words_same_counts {k : ℕ} (a : Fin (k+1) → Fin 2)
    (i j : Fin (k+1)) (h : a i=a j) (r : Fin 2) :
    colorCount (deleteEntry a i) r = colorCount (deleteEntry a j) r := by
  have hi := color_count_delete a i r
  have hj := color_count_delete a j r
  rw [h] at hi
  omega

theorem sym_word_eq_of_counts (q : Fin 2 → OneParticle) (k : ℕ)
    (a b : Fin k → Fin 2) (h : ∀ r,colorCount a r=colorCount b r) :
    symTensor k (fun i => q (a i)) = symTensor k (fun i => q (b i)) := by
  have he := symTensor_permuted k (fun i => q (a i)) (wordPerm a b h)
  simpa only [word_perm_map] using he.symm

/-- Exact no-leakage contraction on arbitrary binary words, before any
normalization. Every deleted term is the same actual symmetric tensor. -/
theorem mode_contraction_sym_word (q : Fin 2 → OneParticle) (hq : Orthonormal ℂ q)
    (k : ℕ) (a : Fin (k+1) → Fin 2) (r : Fin 2)
    (j : Fin (k+1)) (hj : a j=r) :
    (completePrepend k (q r)).adjoint (symTensor (k+1) (fun i => q (a i))) =
      ((colorCount a r:ℂ)/(k+1:ℂ)) • symTensor k (fun i => q (deleteEntry a j i)) := by
  rw [prepend_adjoint_symTensor]
  have hs : (∑ i : Fin (k+1),
      inner ℂ (q r) (q (a i)) •
        symTensor k (deleteEntry (fun x => q (a x)) i)) =
      (colorCount a r:ℂ) • symTensor k (fun i => q (deleteEntry a j i)) := by
    calc
      _ = ∑ i : Fin (k+1), (if a i=r then (1:ℂ) else 0) •
          symTensor k (fun x => q (deleteEntry a j x)) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : a i=r
        · have he := sym_word_eq_of_counts q k (deleteEntry a i) (deleteEntry a j)
            (deleted_words_same_counts a i j (hi.trans hj.symm))
          have hi' : inner ℂ (q r) (q (a i)) = 1 := by
            rw [orthonormal_iff_ite.mp hq,if_pos hi.symm]
          simp only [hi',if_pos hi,one_smul]
          exact he
        · simp (config := {congrConsts := false}) [orthonormal_iff_ite.mp hq,hi,Ne.symm hi]
      _ = _ := by
        rw [← Finset.sum_smul]
        congr 1
        exact_mod_cast (show (∑ i : Fin (k+1), if a i=r then (1:ℕ) else 0)=colorCount a r from rfl)
  rw [hs,smul_smul]
  congr 1
  ring

theorem mode_contraction_zero (q : Fin 2 → OneParticle) (hq : Orthonormal ℂ q)
    (k : ℕ) (a : Fin (k+1) → Fin 2) (r : Fin 2) (hz : colorCount a r=0) :
    (completePrepend k (q r)).adjoint (symTensor (k+1) (fun i => q (a i))) = 0 := by
  have hn : ∀ j,a j≠r := by
    intro j hj
    have hc := color_count_delete a j r
    rw [hz,if_pos hj] at hc
    omega
  rw [prepend_adjoint_symTensor]
  simp (config := {congrConsts := false}) [orthonormal_iff_ite.mp hq,hn,Ne.symm]

end SixBirdsQGGR.Literature.SourceModeFockIsometry
end


/- Source chunk: SourceModeNormalizedAnnihilation.lean -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
open scoped BigOperators InnerProductSpace
namespace SixBirdsQGGR.Literature.SourceModeFockIsometry

theorem normalization_delete {k : ℕ} (a : Fin (k+1) → Fin 2) (r : Fin 2)
    (j : Fin (k+1)) (hj : a j=r) :
    Real.sqrt (k+1:ℝ)*normalization (deleteEntry a j) =
      Real.sqrt (colorCount a r:ℝ)*normalization a := by
  have hc : colorCount (deleteEntry a j) r+1=colorCount a r := by
    have hd := color_count_delete a j r
    simp [hj] at hd
    omega
  have heq : ∀ c,colorCount (Fin.cons r (deleteEntry a j)) c=colorCount a c := by
    intro c
    rw [color_count_cons,← hj,← color_count_delete a j c]
  have he := normalization_ladder (deleteEntry a j) r
  have hcr : (colorCount (deleteEntry a j) r:ℝ)+1=(colorCount a r:ℝ) := by
    exact_mod_cast hc
  rw [hcr,normalization_eq_of_counts _ _ heq] at he
  exact he

theorem annihilation_scalar {k : ℕ} (a : Fin (k+1) → Fin 2) (r : Fin 2)
    (j : Fin (k+1)) (hj : a j=r) :
    normalization a*Real.sqrt (k+1:ℝ)*((colorCount a r:ℝ)/(k+1:ℝ)) =
      Real.sqrt (colorCount a r:ℝ)*normalization (deleteEntry a j) := by
  have he := normalization_delete a r j hj
  have hk : (k+1:ℝ) ≠ 0 := by positivity
  have hs : Real.sqrt (k+1:ℝ)^2=(k+1:ℝ) := Real.sq_sqrt (by positivity)
  have hn : Real.sqrt (colorCount a r:ℝ)^2=(colorCount a r:ℝ) := Real.sq_sqrt (by positivity)
  rw [← mul_div_assoc]
  apply (div_eq_iff hk).mpr
  calc
    _ = (normalization a*Real.sqrt (k+1:ℝ))*Real.sqrt (colorCount a r:ℝ)^2 := by rw [hn]
    _ = (Real.sqrt (colorCount a r:ℝ)*normalization a)*
        (Real.sqrt (colorCount a r:ℝ)*Real.sqrt (k+1:ℝ)) := by ring
    _ = (Real.sqrt (k+1:ℝ)*normalization (deleteEntry a j))*
        (Real.sqrt (colorCount a r:ℝ)*Real.sqrt (k+1:ℝ)) := by rw [he]
    _ = Real.sqrt (colorCount a r:ℝ)*normalization (deleteEntry a j)*
        Real.sqrt (k+1:ℝ)^2 := by ring
    _ = _ := by rw [hs]

theorem annihilate_degree_normalized_word (q : Fin 2 → OneParticle) (hq : Orthonormal ℂ q)
    (k : ℕ) (a : Fin (k+1) → Fin 2) (r : Fin 2) (j : Fin (k+1)) (hj : a j=r) :
    (annihilateDegree k (q r) ⟨normalizedWord q (k+1) a,normalized_word_mem q (k+1) a⟩ :
      UniformSpace.Completion (Power k)) =
      (Real.sqrt (colorCount a r:ℝ):ℂ) • normalizedWord q k (deleteEntry a j) := by
  have hv : (⟨normalizedWord q (k+1) a,normalized_word_mem q (k+1) a⟩ : symmetricPower (k+1)) =
      (normalization a:ℂ) •
        ⟨symTensor (k+1) (fun i => q (a i)),symTensor_mem (k+1) _⟩ := by
    apply Subtype.ext
    rfl
  rw [hv,map_smul]
  change (normalization a:ℂ) •
    (annihilateDegree k (q r) ⟨symTensor (k+1) (fun i => q (a i)),symTensor_mem (k+1) _⟩ :
      UniformSpace.Completion (Power k)) = _
  rw [annihilate_degree_as_contraction,mode_contraction_sym_word q hq k a r j hj,
    normalizedWord,smul_smul,smul_smul,smul_smul]
  congr 1
  have hh := congrArg (fun z : ℝ => (z:ℂ)) (annihilation_scalar a r j hj)
  push_cast at hh ⊢
  exact hh

theorem annihilate_degree_normalized_zero (q : Fin 2 → OneParticle) (hq : Orthonormal ℂ q)
    (k : ℕ) (a : Fin (k+1) → Fin 2) (r : Fin 2) (hz : colorCount a r=0) :
    annihilateDegree k (q r) ⟨normalizedWord q (k+1) a,normalized_word_mem q (k+1) a⟩ = 0 := by
  apply Subtype.ext
  have hv : (⟨normalizedWord q (k+1) a,normalized_word_mem q (k+1) a⟩ : symmetricPower (k+1)) =
      (normalization a:ℂ) •
        ⟨symTensor (k+1) (fun i => q (a i)),symTensor_mem (k+1) _⟩ := by
    apply Subtype.ext
    rfl
  rw [hv,map_smul]
  change (normalization a:ℂ) •
    (annihilateDegree k (q r) ⟨symTensor (k+1) (fun i => q (a i)),symTensor_mem (k+1) _⟩ :
      UniformSpace.Completion (Power k)) = 0
  rw [annihilate_degree_as_contraction,mode_contraction_zero q hq k a r hz]
  simp

end SixBirdsQGGR.Literature.SourceModeFockIsometry
end


/- Source chunk: SourceModeFiniteIntertwining.lean -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
open scoped BigOperators InnerProductSpace
namespace SixBirdsQGGR.Literature.SourceModeFockIsometry
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter

/-- The genuine full finite-particle domain, not an occupation encoding. -/
abbrev FiniteFock := Π₀ k : ℕ,symmetricPower k
instance finiteReal : Module ℝ FiniteFock :=
  DFinsupp.module (γ := ℝ) (β := fun k : ℕ => symmetricPower k)
def finiteEmbedding : FiniteFock →ₗ[ℂ] SymmetricFock :=
  DFinsupp.lsum ℂ (fun k => lp.lsingle (𝕜 := ℂ) (E := fun k : ℕ => symmetricPower k) 2 k)
def createFinite (h : OneParticle) : FiniteFock →ₗ[ℂ] FiniteFock :=
  DFinsupp.lsum ℂ (fun k => (DFinsupp.lsingle (k+1)).comp (createDegree k h).toLinearMap)
def lowerDegree (h : OneParticle) : (k : ℕ) → symmetricPower k →ₗ[ℂ] FiniteFock
  | 0 => 0
  | k+1 => (DFinsupp.lsingle k).comp (annihilateDegree k h).toLinearMap
def annihilateFinite (h : OneParticle) : FiniteFock →ₗ[ℂ] FiniteFock :=
  DFinsupp.lsum ℂ (lowerDegree h)

def finiteWord (q : Fin 2 → OneParticle) (k : ℕ) (a : Fin k → Fin 2) : FiniteFock :=
  DFinsupp.single k ⟨normalizedWord q k a,normalized_word_mem q k a⟩
theorem finite_word_cast (q : Fin 2 → OneParticle) {k l : ℕ} (h : k=l)
    (a : Fin k → Fin 2) : finiteWord q l (castWord h a)=finiteWord q k a := by
  cases h
  rfl
theorem finite_word_eq_of_counts (q : Fin 2 → OneParticle) (k : ℕ)
    (a b : Fin k → Fin 2) (h : ∀ r,colorCount a r=colorCount b r) :
    finiteWord q k a=finiteWord q k b := by
  unfold finiteWord
  congr 1
  exact Subtype.ext (normalized_word_eq_of_counts q k a b h)

theorem finite_word_embedding (q : Fin 2 → OneParticle) (k : ℕ) (a : Fin k → Fin 2) :
    finiteEmbedding (finiteWord q k a)=fockWord q k a := by
  simp (config := {congrConsts := false}) [finiteEmbedding,finiteWord,fockWord,DFinsupp.lsum_single]

theorem create_finite_word (q : Fin 2 → OneParticle) (k : ℕ)
    (a : Fin k → Fin 2) (r : Fin 2) :
    createFinite (q r) (finiteWord q k a)=
      (Real.sqrt (colorCount a r+1:ℝ):ℂ) • finiteWord q (k+1) (Fin.cons r a) := by
  simp (config := {congrConsts := false}) only [createFinite,finiteWord,
    DFinsupp.lsum_single,LinearMap.comp_apply,DFinsupp.lsingle_apply]
  rw [← DFinsupp.single_smul]
  congr 1
  exact Subtype.ext (create_degree_normalized_word q k a r)

theorem annihilate_finite_word (q : Fin 2 → OneParticle) (hq : Orthonormal ℂ q)
    (k : ℕ) (a : Fin (k+1) → Fin 2) (r : Fin 2) (j : Fin (k+1)) (hj : a j=r) :
    annihilateFinite (q r) (finiteWord q (k+1) a)=
      (Real.sqrt (colorCount a r:ℝ):ℂ) • finiteWord q k (deleteEntry a j) := by
  simp (config := {congrConsts := false}) only [annihilateFinite,lowerDegree,finiteWord,
    DFinsupp.lsum_single,LinearMap.comp_apply,DFinsupp.lsingle_apply]
  rw [← DFinsupp.single_smul]
  congr 1
  exact Subtype.ext (annihilate_degree_normalized_word q hq k a r j hj)

theorem annihilate_finite_word_zero (q : Fin 2 → OneParticle) (hq : Orthonormal ℂ q)
    (k : ℕ) (a : Fin (k+1) → Fin 2) (r : Fin 2) (hz : colorCount a r=0) :
    annihilateFinite (q r) (finiteWord q (k+1) a)=0 := by
  simp (config := {congrConsts := false}) [annihilateFinite,lowerDegree,finiteWord,
    DFinsupp.lsum_single,annihilate_degree_normalized_zero q hq k a r hz]

theorem color_count_positive_exists {k : ℕ} (a : Fin k → Fin 2) (r : Fin 2)
    (h : 0 < colorCount a r) : ∃ j,a j=r := by
  by_contra hn
  have he : ∀ j,a j≠r := by simpa using hn
  have hz : colorCount a r=0 := by simp [colorCount,he]
  omega

def finiteBlock (q : Fin 2 → OneParticle) (n m : ℕ) : FiniteFock :=
  finiteWord q (n+m) (blockWord n m)
def bump (r : Fin 2) (n m : ℕ) : ActualOccupationWickReturn.Occupation :=
  if r=0 then (n+1,m) else (n,m+1)

theorem create_finite_block (q : Fin 2 → OneParticle) (n m : ℕ) (r : Fin 2) :
    createFinite (q r) (finiteBlock q n m)=
      (Real.sqrt (colorCount (blockWord n m) r+1:ℝ):ℂ) •
        finiteBlock q (bump r n m).1 (bump r n m).2 := by
  rw [finiteBlock,create_finite_word]
  congr 1
  have hd : (bump r n m).1+(bump r n m).2=n+m+1 := by
    fin_cases r <;> simp [bump] <;> omega
  rw [finiteBlock,← finite_word_cast q hd (blockWord (bump r n m).1 (bump r n m).2)]
  apply finite_word_eq_of_counts
  intro c
  fin_cases r <;> fin_cases c <;>
    simp (config := {congrConsts := false}) [color_count_cons,cast_word_count,
      block_count_zero,block_count_one,bump] <;> omega

theorem annihilate_finite_block_A_succ (q : Fin 2 → OneParticle) (hq : Orthonormal ℂ q)
    (n m : ℕ) :
    annihilateFinite (q 0) (finiteBlock q (n+1) m)=
      (Real.sqrt (n+1:ℝ):ℂ) • finiteBlock q n m := by
  have hd : n+1+m=n+m+1 := by omega
  let a := castWord hd (blockWord (n+1) m)
  have ha0 : colorCount a 0=n+1 := by simp [a,cast_word_count,block_count_zero]
  have ha1 : colorCount a 1=m := by simp [a,cast_word_count,block_count_one]
  obtain ⟨j,hj⟩ := color_count_positive_exists a 0 (by omega)
  have he : finiteBlock q (n+1) m=finiteWord q (n+m+1) a :=
    (finite_word_cast q hd _).symm
  rw [he,annihilate_finite_word q hq (n+m) a 0 j hj,ha0]
  simp only [Nat.cast_add,Nat.cast_one]
  congr 1
  apply finite_word_eq_of_counts
  intro c
  have hc := color_count_delete a j c
  fin_cases c <;> simp [hj,ha0,ha1,block_count_zero,block_count_one] at hc ⊢ <;> omega

theorem annihilate_finite_block_B_succ (q : Fin 2 → OneParticle) (hq : Orthonormal ℂ q)
    (n m : ℕ) :
    annihilateFinite (q 1) (finiteBlock q n (m+1))=
      (Real.sqrt (m+1:ℝ):ℂ) • finiteBlock q n m := by
  have hd : n+(m+1)=n+m+1 := by omega
  let a := castWord hd (blockWord n (m+1))
  have ha0 : colorCount a 0=n := by simp [a,cast_word_count,block_count_zero]
  have ha1 : colorCount a 1=m+1 := by simp [a,cast_word_count,block_count_one]
  obtain ⟨j,hj⟩ := color_count_positive_exists a 1 (by omega)
  have he : finiteBlock q n (m+1)=finiteWord q (n+m+1) a :=
    (finite_word_cast q hd _).symm
  rw [he,annihilate_finite_word q hq (n+m) a 1 j hj,ha1]
  simp only [Nat.cast_add,Nat.cast_one]
  congr 1
  apply finite_word_eq_of_counts
  intro c
  have hc := color_count_delete a j c
  fin_cases c <;> simp [hj,ha0,ha1,block_count_zero,block_count_one] at hc ⊢ <;> omega

theorem annihilate_finite_block_A_zero (q : Fin 2 → OneParticle) (hq : Orthonormal ℂ q)
    (m : ℕ) : annihilateFinite (q 0) (finiteBlock q 0 m)=0 := by
  cases m with
  | zero => simp [finiteBlock,finiteWord,annihilateFinite,lowerDegree,DFinsupp.lsum_single]
  | succ m =>
    let a := castWord (Nat.zero_add (m+1)) (blockWord 0 (m+1))
    have ht : finiteWord q (m+1) a=finiteBlock q 0 (m+1) :=
      finite_word_cast q (Nat.zero_add (m+1)) _
    rw [← ht]
    apply annihilate_finite_word_zero q hq m a 0
    simp only [a,cast_word_count,block_count_zero]

theorem annihilate_finite_block_B_zero (q : Fin 2 → OneParticle) (hq : Orthonormal ℂ q)
    (n : ℕ) : annihilateFinite (q 1) (finiteBlock q n 0)=0 := by
  cases n with
  | zero => simp [finiteBlock,finiteWord,annihilateFinite,lowerDegree,DFinsupp.lsum_single]
  | succ n => exact annihilate_finite_word_zero q hq n (blockWord (n+1) 0) 1 (block_count_one _ _)

def finiteSource (R : ℝ) (A B : Source.Space) : ActualOccupationWickReturn.Core →ₗ[ℂ] FiniteFock :=
  Finsupp.linearCombination ℂ (fun p : ActualOccupationWickReturn.Occupation =>
    finiteBlock (actualPair R A B) p.1 p.2)

theorem finite_source_ket (R : ℝ) (A B : Source.Space) (n m : ℕ) :
    finiteSource R A B (ActualOccupationWickReturn.ket n m)=finiteBlock (actualPair R A B) n m := by
  simp (config := {congrConsts := false}) [finiteSource,ActualOccupationWickReturn.ket]

theorem finite_source_embedding {R : ℝ} (A B : Source.Space)
    (hR : 0 < R) (hsep : 2*R < dist A B) :
    finiteEmbedding.comp (finiteSource R A B)=sourceCore A B hR hsep := by
  apply Finsupp.lhom_ext
  rintro ⟨n,m⟩ a
  have hs : Finsupp.single (n,m) a=a • ActualOccupationWickReturn.ket n m := by
    simp [ActualOccupationWickReturn.ket]
  rw [hs]
  simp (config := {congrConsts := false}) [map_smul,LinearMap.comp_apply,finite_source_ket,
    finiteBlock,finite_word_embedding,source_core_ket,blockFock]

private theorem occupation_root_value (n : ℕ) :
    ActualOccupationWickReturn.root n = (Real.sqrt (n:ℝ):ℂ) := rfl

theorem create_A_intertwining {R : ℝ} (A B : Source.Space)
    (hR : 0 < R) (hsep : 2*R < dist A B) :
    (createFinite (Source.packet R A)).comp (finiteSource R A B)=
      (finiteSource R A B).comp ActualOccupationWickReturn.createA := by
  apply Finsupp.lhom_ext
  rintro ⟨n,m⟩ a
  have hs : Finsupp.single (n,m) a=a • ActualOccupationWickReturn.ket n m := by
    simp [ActualOccupationWickReturn.ket]
  rw [hs]
  have hA : Source.packet R A=actualPair R A B 0 := by simp [actualPair]
  simp (config := {congrConsts := false}) only [LinearMap.comp_apply,map_smul,finite_source_ket,
    hA,create_finite_block,bump,if_pos rfl,ite_true,block_count_zero,ActualOccupationWickReturn.createA_ket,
    occupation_root_value,Nat.cast_add,Nat.cast_one]

theorem create_B_intertwining {R : ℝ} (A B : Source.Space)
    (hR : 0 < R) (hsep : 2*R < dist A B) :
    (createFinite (Source.packet R B)).comp (finiteSource R A B)=
      (finiteSource R A B).comp ActualOccupationWickReturn.createB := by
  apply Finsupp.lhom_ext
  rintro ⟨n,m⟩ a
  have hs : Finsupp.single (n,m) a=a • ActualOccupationWickReturn.ket n m := by
    simp [ActualOccupationWickReturn.ket]
  rw [hs]
  have hB : Source.packet R B=actualPair R A B 1 := by simp [actualPair]
  simp (config := {congrConsts := false}) only [LinearMap.comp_apply,map_smul,finite_source_ket,
    hB,create_finite_block,bump,if_neg (show (1:Fin 2) ≠ 0 by decide),block_count_one,
    ActualOccupationWickReturn.createB_ket,occupation_root_value,Nat.cast_add,Nat.cast_one]

theorem annihilate_A_intertwining {R : ℝ} (A B : Source.Space)
    (hR : 0 < R) (hsep : 2*R < dist A B) :
    (annihilateFinite (Source.packet R A)).comp (finiteSource R A B)=
      (finiteSource R A B).comp ActualOccupationWickReturn.annihilateA := by
  apply Finsupp.lhom_ext
  rintro ⟨n,m⟩ a
  have hs : Finsupp.single (n,m) a=a • ActualOccupationWickReturn.ket n m := by
    simp [ActualOccupationWickReturn.ket]
  rw [hs]
  have hA : Source.packet R A=actualPair R A B 0 := by simp [actualPair]
  cases n <;>
    simp (config := {congrConsts := false}) only [LinearMap.comp_apply,map_smul,finite_source_ket,hA,
      annihilate_finite_block_A_zero _ (actual_pair_orthonormal A B hR hsep),
      annihilate_finite_block_A_succ _ (actual_pair_orthonormal A B hR hsep),
      ActualOccupationWickReturn.annihilateA_zero,ActualOccupationWickReturn.annihilateA_succ,
      occupation_root_value,Nat.cast_add,Nat.cast_one,map_zero,smul_zero]

theorem annihilate_B_intertwining {R : ℝ} (A B : Source.Space)
    (hR : 0 < R) (hsep : 2*R < dist A B) :
    (annihilateFinite (Source.packet R B)).comp (finiteSource R A B)=
      (finiteSource R A B).comp ActualOccupationWickReturn.annihilateB := by
  apply Finsupp.lhom_ext
  rintro ⟨n,m⟩ a
  have hs : Finsupp.single (n,m) a=a • ActualOccupationWickReturn.ket n m := by
    simp [ActualOccupationWickReturn.ket]
  rw [hs]
  have hB : Source.packet R B=actualPair R A B 1 := by simp [actualPair]
  cases m <;>
    simp (config := {congrConsts := false}) only [LinearMap.comp_apply,map_smul,finite_source_ket,hB,
      annihilate_finite_block_B_zero _ (actual_pair_orthonormal A B hR hsep),
      annihilate_finite_block_B_succ _ (actual_pair_orthonormal A B hR hsep),
      ActualOccupationWickReturn.annihilateB_zero,ActualOccupationWickReturn.annihilateB_succ,
      occupation_root_value,Nat.cast_add,Nat.cast_one,map_zero,smul_zero]

end SixBirdsQGGR.Literature.SourceModeFockIsometry
end


/- Source chunk: SourceModeOriginalReturn.lean -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
open scoped BigOperators InnerProductSpace
namespace SixBirdsQGGR.Literature.SourceModeFockIsometry
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter

theorem repeated_creation_A (q : Fin 2 → OneParticle) (n m : ℕ) :
    (createFinite (q 0)^n) (finiteBlock q 0 m)=
      (Real.sqrt (n.factorial:ℝ):ℂ) • finiteBlock q n m := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hf : Real.sqrt ((n+1).factorial:ℝ)=
        Real.sqrt (n+1:ℝ)*Real.sqrt (n.factorial:ℝ) := by
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
        Real.sqrt_mul (by positivity)]
    rw [pow_succ',Module.End.mul_apply,ih,map_smul,create_finite_block]
    simp (config := {congrConsts := false}) only [bump,if_pos rfl,ite_true,block_count_zero,hf,
      smul_smul,Complex.ofReal_mul,mul_comm,Nat.cast_add,Nat.cast_one]

theorem repeated_creation_B (q : Fin 2 → OneParticle) (n m : ℕ) :
    (createFinite (q 1)^m) (finiteBlock q n 0)=
      (Real.sqrt (m.factorial:ℝ):ℂ) • finiteBlock q n m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hf : Real.sqrt ((m+1).factorial:ℝ)=
        Real.sqrt (m+1:ℝ)*Real.sqrt (m.factorial:ℝ) := by
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
        Real.sqrt_mul (by positivity)]
    rw [pow_succ',Module.End.mul_apply,ih,map_smul,create_finite_block]
    simp (config := {congrConsts := false}) only [bump,if_neg (show (1:Fin 2) ≠ 0 by decide),
      block_count_one,hf,smul_smul,Complex.ofReal_mul,mul_comm,Nat.cast_add,Nat.cast_one]

/-- Exact Eq14 repeated-creator normalization, constructed in actual
symmetric tensor Fock, all n,m including zero. -/
theorem source_creator_state (q : Fin 2 → OneParticle) (n m : ℕ) :
    (createFinite (q 0)^n) ((createFinite (q 1)^m) (finiteBlock q 0 0)) =
      (Real.sqrt (n.factorial*m.factorial:ℕ):ℂ) • finiteBlock q n m := by
  rw [repeated_creation_B,map_smul,repeated_creation_A,smul_smul]
  congr 1
  norm_cast
  rw [Nat.cast_mul,Real.sqrt_mul (by positivity)]
  ring

theorem source_creator_state_normalized (q : Fin 2 → OneParticle) (n m : ℕ) :
    finiteBlock q n m = (1/(Real.sqrt (n.factorial*m.factorial:ℕ):ℂ)) •
      (createFinite (q 0)^n) ((createFinite (q 1)^m) (finiteBlock q 0 0)) := by
  have hp : (0:ℝ) < (n.factorial*m.factorial:ℕ) := by positivity
  have hs : (Real.sqrt (n.factorial*m.factorial:ℕ):ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hp).ne'
  rw [source_creator_state,smul_smul]
  simp only [one_div,inv_mul_cancel₀ hs,one_smul]

def balancedFinite (u v : OneParticle) : FiniteFock →ₗ[ℂ] FiniteFock :=
  (createFinite u).comp ((createFinite v).comp
    ((annihilateFinite u).comp (annihilateFinite v)))
def printedFinite (u v : OneParticle) : FiniteFock →ₗ[ℂ] FiniteFock :=
  (createFinite u).comp ((createFinite u).comp
    ((annihilateFinite v).comp (annihilateFinite v)))

theorem balanced_finite_source_intertwining {R : ℝ} (A B : Source.Space)
    (hR : 0 < R) (hsep : 2*R < dist A B) (w : ActualOccupationWickReturn.Core) :
    balancedFinite (Source.packet R A) (Source.packet R B) (finiteSource R A B w) =
      finiteSource R A B (ActualOccupationWickReturn.balanced w) := by
  have hca := LinearMap.congr_fun (create_A_intertwining A B hR hsep)
  have hcb := LinearMap.congr_fun (create_B_intertwining A B hR hsep)
  have haa := LinearMap.congr_fun (annihilate_A_intertwining A B hR hsep)
  have hab := LinearMap.congr_fun (annihilate_B_intertwining A B hR hsep)
  simp only [LinearMap.comp_apply] at hca hcb haa hab
  simp (config := {congrConsts := false}) only [balancedFinite,LinearMap.comp_apply,
    hab,haa,hcb,hca,ActualOccupationWickReturn.balanced]

theorem printed_finite_source_intertwining {R : ℝ} (A B : Source.Space)
    (hR : 0 < R) (hsep : 2*R < dist A B) (w : ActualOccupationWickReturn.Core) :
    printedFinite (Source.packet R A) (Source.packet R B) (finiteSource R A B w) =
      finiteSource R A B (ActualOccupationWickReturn.printed w) := by
  have hca := LinearMap.congr_fun (create_A_intertwining A B hR hsep)
  have hab := LinearMap.congr_fun (annihilate_B_intertwining A B hR hsep)
  simp only [LinearMap.comp_apply] at hca hab
  simp (config := {congrConsts := false}) only [printedFinite,LinearMap.comp_apply,
    hab,hca,ActualOccupationWickReturn.printed]

/-- Original arbitrary-N source matrix element, after actual symmetric
Fock isometry and canonical creation/adjoint-annihilation identification. -/
theorem actual_source_occupation_dictionary {R : ℝ} (A B : Source.Space)
    (hR : 0 < R) (hsep : 2*R < dist A B) (N : ℕ) :
    inner ℂ
      (finiteEmbedding (finiteSource R A B (ActualOccupationWickReturn.ket N N)))
      (finiteEmbedding (balancedFinite (Source.packet R A) (Source.packet R B)
        (finiteSource R A B (ActualOccupationWickReturn.ket N N)))) = (N:ℂ)^2 ∧
    inner ℂ
      (finiteEmbedding (finiteSource R A B (ActualOccupationWickReturn.ket N N)))
      (finiteEmbedding (printedFinite (Source.packet R A) (Source.packet R B)
        (finiteSource R A B (ActualOccupationWickReturn.ket N N)))) = 0 := by
  rw [balanced_finite_source_intertwining A B hR hsep,
    printed_finite_source_intertwining A B hR hsep]
  have he := LinearMap.congr_fun (finite_source_embedding A B hR hsep)
  simp (config := {congrConsts := false}) only [LinearMap.comp_apply] at he
  simp (config := {congrConsts := false}) only [he,source_core_matrix_return A B hR hsep,
    ActualOccupationWickReturn.embed_ket]
  exact ActualOccupationWickReturn.actual_NN_external_dictionary N

end SixBirdsQGGR.Literature.SourceModeFockIsometry
end


/- Source chunk: SourceModeVacuumAndFourier.lean -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
open scoped TensorProduct InnerProductSpace BigOperators
namespace SixBirdsQGGR.Literature.SourceModeFockIsometry
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter

theorem orthogonal_mode_contracts_zero (q : Fin 2 → OneParticle) (h : OneParticle)
    (h0 : inner ℂ h (q 0)=0) (h1 : inner ℂ h (q 1)=0)
    (k : ℕ) (a : Fin (k+1) → Fin 2) :
    (completePrepend k h).adjoint (symTensor (k+1) (fun i => q (a i)))=0 := by
  have hz : ∀ j,inner ℂ h (q (a j))=0 := by
    intro j
    have hc : a j=0 ∨ a j=1 := by omega
    rcases hc with hc | hc <;> rw [hc] <;> assumption
  rw [prepend_adjoint_symTensor]
  simp (config := {congrConsts := false}) [hz]

theorem orthogonal_mode_annihilates (q : Fin 2 → OneParticle) (h : OneParticle)
    (h0 : inner ℂ h (q 0)=0) (h1 : inner ℂ h (q 1)=0)
    (k : ℕ) (a : Fin (k+1) → Fin 2) :
    annihilateDegree k h ⟨normalizedWord q (k+1) a,normalized_word_mem q (k+1) a⟩=0 := by
  apply Subtype.ext
  have hv : (⟨normalizedWord q (k+1) a,normalized_word_mem q (k+1) a⟩ : symmetricPower (k+1)) =
      (normalization a:ℂ) •
        ⟨symTensor (k+1) (fun i => q (a i)),symTensor_mem (k+1) _⟩ := by
    apply Subtype.ext
    rfl
  rw [hv,map_smul]
  change (normalization a:ℂ) •
    (annihilateDegree k h ⟨symTensor (k+1) (fun i => q (a i)),symTensor_mem (k+1) _⟩ :
      UniformSpace.Completion (Power k))=0
  rw [annihilate_degree_as_contraction,orthogonal_mode_contracts_zero q h h0 h1]
  simp

def vacuum : SymmetricFock := fockWord (fun _ => (0:OneParticle)) 0 (fun i => Fin.elim0 i)
theorem vacuum_inner : inner ℂ vacuum vacuum=1 := by
  simp (config := {congrConsts := false}) [vacuum,fockWord,lp.inner_single_left,lp.single_apply,
    normalizedWord,normalization,stabilizer_card_colors,colorCount,symTensor,completePure,pure]
  change ‖(1:ℂ)‖=1 ∨ (‖(1:ℂ)‖:ℂ) = -1
  simp

instance chargedTensorNormed : NormedSpace ℂ (SymmetricFock ⊗[ℂ] SymmetricFock) :=
  (TensorProduct.instInnerProductSpace (𝕜 := ℂ) (E := SymmetricFock)
    (F := SymmetricFock)).toNormedSpace

abbrev ChargedFock := UniformSpace.Completion (SymmetricFock ⊗[ℂ] SymmetricFock)

/-- Particle sector with the antiparticle Fock factor in its ACTUAL
zero-particle vacuum. This is an isometric inclusion, not a species rule
between the two localized particle modes. -/
def antiparticleVacuumInclusion : SymmetricFock →ₗᵢ[ℂ] ChargedFock :=
  { toLinearMap := (UniformSpace.Completion.toComplₗᵢ :
      (SymmetricFock ⊗[ℂ] SymmetricFock) →ₗᵢ[ℂ] ChargedFock).toLinearMap.comp
      ((TensorProduct.mk ℂ SymmetricFock SymmetricFock).flip vacuum)
    norm_map' := by
      intro x
      have hv : ‖vacuum‖=1 := by
        have hs := vacuum_inner
        rw [inner_self_eq_norm_sq_to_K] at hs
        have hr : ‖vacuum‖^2=1 := by
          apply Complex.ofReal_injective
          simpa only [Complex.ofReal_pow,Complex.ofReal_one] using hs
        nlinarith [norm_nonneg vacuum]
      simp (config := {congrConsts := false}) [TensorProduct.norm_tmul,hv] }

def sourceFourierPair (R : ℝ) (A B : Source.Space) (i : Fin 2) : OneParticle :=
  Kernel.fourier (actualPair R A B i)

/-- Accepted actual L2 Fourier isometry uses xi with exp(-2pi i x.xi).
The source q convention is q=2pi xi, dxi=dq/(2pi)^3. No frequency weight
is inserted into the source one-particle state. -/
theorem source_fourier_pair_orthonormal {R : ℝ} (A B : Source.Space)
    (hR : 0 < R) (hsep : 2*R < dist A B) :
    Orthonormal ℂ (sourceFourierPair R A B) :=
  (actual_pair_orthonormal A B hR hsep).comp_linearIsometry Kernel.fourier.toLinearIsometry

end SixBirdsQGGR.Literature.SourceModeFockIsometry
end
