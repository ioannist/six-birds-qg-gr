import SixBirdsQGGR.Literature.ActualCellSourceReturn
import SixBirdsQGGR.Literature.ActualPairOrbit
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.Logic.Equiv.Basic
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
P6309 SOURCE ONLY / UNCOMPILED: actual fixed-degree cell-word Gram map into
completed tensor products of full active pair-cell orbits, and its actual
source-bra kernel. Neither an all-input Fock isomorphism nor a local K kernel
is a premise. Every active cell retains its full infinite occupation space.
ROOT alone qualifies imports/proofs/axioms at unchanged caps.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set
open scoped BigOperators InnerProductSpace TensorProduct

namespace SixBirdsQGGR.Literature.ActualJointSourceContraction
open SixBirdsQGGR.Literature.SourceModeFockIsometry
open SixBirdsQGGR.Literature.ActualCellSourceReturn
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter

abbrev Word (d k : ℕ) := Fin k→Fin d

def counts {d k : ℕ} (a : Word d k) (c : Fin d) : ℕ :=
  ∑ i,if a i=c then 1 else 0

private theorem counts_card {d k : ℕ} (a : Word d k) (c : Fin d) :
    counts a c=Fintype.card {i:Fin k // a i=c} := by
  simp (config := {congrConsts := false}) [counts,Fintype.card_subtype]

private theorem counts_permuted {d k : ℕ} (a : Word d k) (s : Equiv.Perm (Fin k)) :
    counts (fun i => a (s i))=counts a := by
  funext c
  exact Fintype.sum_equiv s _ _ (fun _ => rfl)

def stabilizerCard {d k : ℕ} (a : Word d k) : ℕ :=
  Fintype.card {s:Equiv.Perm (Fin k) // a∘s=a}

private theorem stabilizer_positive {d k : ℕ} (a : Word d k) : 0 < stabilizerCard a := by
  have : Nonempty {s:Equiv.Perm (Fin k) // a∘s=a} := ⟨⟨Equiv.refl _,rfl⟩⟩
  exact Fintype.card_pos

theorem stabilizer_by_counts {d k : ℕ} (a : Word d k) :
    stabilizerCard a=∏ c,(counts a c).factorial := by
  rw [stabilizerCard,DomMulAct.stabilizer_card]
  simp (config := {congrConsts := false}) only [← counts_card]

private def matchingPermutation {d k : ℕ} (a b : Word d k) (h : counts a=counts b) :
    Equiv.Perm (Fin k) :=
  Equiv.ofFiberEquiv (fun c => Fintype.equivOfCardEq
    ((counts_card b c).symm.trans ((congrFun h c).symm.trans (counts_card a c))))

private theorem matchingPermutation_map {d k : ℕ} (a b : Word d k)
    (h : counts a=counts b) : a∘matchingPermutation a b h=b := by
  funext i
  exact Equiv.ofFiberEquiv_map _ i

private def matchingFiberEquiv {d k : ℕ} (a b : Word d k)
    (s0 : Equiv.Perm (Fin k)) (h0 : a∘s0=b) :
    {s:Equiv.Perm (Fin k) // a∘s=b} ≃ {s:Equiv.Perm (Fin k) // a∘s=a} where
  toFun s := ⟨s0.symm.trans s.1,by
    funext i
    have hs := congrFun s.2 (s0.symm i)
    have ht := congrFun h0 (s0.symm i)
    simpa (config := {congrConsts := false}) only [Function.comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply] using hs.trans ht.symm⟩
  invFun s := ⟨s0.trans s.1,by
    funext i
    have hs := congrFun s.2 (s0 i)
    exact hs.trans (congrFun h0 i)⟩
  left_inv s := by apply Subtype.ext; ext i; simp (config := {congrConsts := false})
  right_inv s := by apply Subtype.ext; ext i; simp (config := {congrConsts := false})

private theorem matching_fiber_card {d k : ℕ} (a b : Word d k)
    (h : counts a=counts b) :
    Fintype.card {s:Equiv.Perm (Fin k) // a∘s=b}=stabilizerCard a := by
  exact Fintype.card_congr
    (matchingFiberEquiv a b (matchingPermutation a b h) (matchingPermutation_map a b h))

theorem permutation_gram_sum {d k : ℕ} (a b : Word d k) :
    (∑ s:Equiv.Perm (Fin k),∏ i,if a (s i)=b i then (1:ℂ) else 0)=
      if counts a=counts b then (stabilizerCard a:ℂ) else 0 := by
  have hp : ∀ s:Equiv.Perm (Fin k),
      (∏ i,if a (s i)=b i then (1:ℂ) else 0)=if a∘s=b then 1 else 0 := by
    intro s
    rw [Fintype.prod_boole]
    have he : (∀ i,a (s i)=b i) ↔ a∘s=b := by
      constructor
      · exact fun h => funext h
      · exact fun h i => congrFun h i
    simp (config := {congrConsts := false}) only [he]
  simp_rw (config := {congrConsts := false}) [hp]
  by_cases hab : counts a=counts b
  · rw [if_pos hab]
    have hc : (∑ s:Equiv.Perm (Fin k),if a∘s=b then (1:ℂ) else 0)=
        (Fintype.card {s:Equiv.Perm (Fin k) // a∘s=b}:ℂ) := by
      simp (config := {congrConsts := false}) [Fintype.card_subtype,Finset.sum_boole]
    rw [hc,matching_fiber_card a b hab]
  · rw [if_neg hab]
    apply Finset.sum_eq_zero
    intro s _
    have hn : a∘s≠b := by
      intro hs
      exact hab ((counts_permuted a s).symm.trans (congrArg counts hs))
    simp (config := {congrConsts := false}) [hn]

def wordMass {d k : ℕ} (a : Word d k) : ℝ :=
  (stabilizerCard a:ℝ)/(k.factorial:ℝ)
def wordScale {d k : ℕ} (a : Word d k) : ℝ := Real.sqrt (wordMass a)

private theorem wordMass_pos {d k : ℕ} (a : Word d k) : 0 < wordMass a := by
  apply div_pos
  · exact_mod_cast stabilizer_positive a
  · exact_mod_cast Nat.factorial_pos k

private theorem wordScale_pos {d k : ℕ} (a : Word d k) : 0 < wordScale a :=
  Real.sqrt_pos.2 (wordMass_pos a)

private theorem wordScale_sq {d k : ℕ} (a : Word d k) : wordScale a^2=wordMass a :=
  Real.sq_sqrt (wordMass_pos a).le

private theorem scale_eq_of_counts {d k : ℕ} (a b : Word d k)
    (h : counts a=counts b) : wordScale a=wordScale b := by
  simp (config := {congrConsts := false}) only [wordScale,wordMass,stabilizer_by_counts,h]

def CountIndex (d k : ℕ) := Set.range (counts : Word d k→(Fin d→ℕ))
instance countIndexFintype (d k : ℕ) : Fintype (CountIndex d k) :=
  (Set.finite_range (counts : Word d k→(Fin d→ℕ))).fintype

private def representative {d k : ℕ} (n : CountIndex d k) : Word d k := Classical.choose n.2
private theorem representative_counts {d k : ℕ} (n : CountIndex d k) :
    counts (representative n)=n.1 := Classical.choose_spec n.2

def wordIndex {d k : ℕ} (a : Word d k) : CountIndex d k := ⟨counts a,⟨a,rfl⟩⟩

variable {d k : ℕ} {R : ℝ} {centers : Fin 4→Source.Space}
variable (p : BallPartition R centers (Fin d))

def rawWord (a : Word d k) : UniformSpace.Completion (Power k) :=
  symTensor k (fun i => cellMode p (a i))

theorem actual_word_gram (a b : Word d k) :
    inner ℂ (rawWord p a) (rawWord p b)=
      if counts a=counts b then (wordMass a:ℂ) else 0 := by
  rw [rawWord,rawWord,cell_word_gram,permutation_gram_sum]
  split_ifs with h
  · simp (config := {congrConsts := false}) [wordMass]
    push_cast
    ring
  · simp (config := {congrConsts := false})

private theorem rawWord_eq_of_counts (a b : Word d k) (h : counts a=counts b) :
    rawWord p a=rawWord p b := by
  have hs := matchingPermutation_map a b h
  have he := symTensor_permuted k (fun i => cellMode p (a i)) (matchingPermutation a b h)
  change symTensor k (fun i => cellMode p (a i))=symTensor k (fun i => cellMode p (b i))
  rw [← he]
  congr 1
  funext i
  rw [show a (matchingPermutation a b h i)=b i from congrFun hs i]

def sourceBasis (n : CountIndex d k) : UniformSpace.Completion (Power k) :=
  ((wordScale (representative n):ℝ):ℂ)⁻¹ • rawWord p (representative n)

theorem source_basis_orthonormal : Orthonormal ℂ (sourceBasis p (k:=k)) := by
  rw [orthonormal_iff_ite]
  intro n m
  by_cases hnm : n=m
  · subst m
    have hs : (wordScale (representative n):ℂ)≠0 := by
      exact_mod_cast (wordScale_pos (representative n)).ne'
    have hsq : (wordScale (representative n):ℂ)^2=(wordMass (representative n):ℂ) := by
      exact_mod_cast wordScale_sq (representative n)
    simp (config := {congrConsts := false}) only [sourceBasis,inner_smul_left,inner_smul_right,actual_word_gram,if_pos rfl,
      map_inv₀,Complex.conj_ofReal]
    rw [← hsq]
    field_simp [hs] <;> simp only [ite_true,mul_one]
  · have hc : counts (representative n)≠counts (representative m) := by
      intro he
      apply hnm
      apply Subtype.ext
      simpa (config := {congrConsts := false}) only [representative_counts] using he
    simp (config := {congrConsts := false}) [sourceBasis,inner_smul_left,inner_smul_right,actual_word_gram,hc,hnm]

theorem actual_word_basis_return (a : Word d k) :
    rawWord p a=(wordScale a:ℂ) • sourceBasis p (wordIndex a) := by
  have hc : counts (representative (wordIndex a))=counts a := representative_counts _
  have hw := rawWord_eq_of_counts p (representative (wordIndex a)) a hc
  have hs := scale_eq_of_counts (representative (wordIndex a)) a hc
  have hn : (wordScale a:ℂ)≠0 := by exact_mod_cast (wordScale_pos a).ne'
  simp (config := {congrConsts := false}) only [sourceBasis,hs,hw,smul_smul,mul_inv_cancel₀ hn,one_smul]

/-- Only the actual fixed INITIAL degree is spanned; active outputs are not cut. -/
def InitialSector : Submodule ℂ (UniformSpace.Completion (Power k)) :=
  Submodule.span ℂ (Set.range (sourceBasis p (k:=k)))

theorem actual_word_mem_initial (a : Word d k) : rawWord p a∈InitialSector p (k:=k) := by
  rw [actual_word_basis_return]
  exact (InitialSector p (k:=k)).smul_mem _ (Submodule.subset_span ⟨wordIndex a,rfl⟩)

/- Genuine completed tensor product of the whole one-cell pair Hilberts. -/
def pairCarrier : TensorCarrier := ⟨ActualPairOrbit.Fock,inferInstance,inferInstance⟩
def jointCarrier : ℕ→TensorCarrier :=
  Nat.rec scalarCarrier (fun _ prev => tensorCarrier pairCarrier prev)
abbrev JointPower (n : ℕ) := (jointCarrier n).carrier
instance jointPowerNormed (n : ℕ) : NormedAddCommGroup (JointPower n) := (jointCarrier n).normed
instance jointPowerInner (n : ℕ) : InnerProductSpace ℂ (JointPower n) := (jointCarrier n).ips
abbrev Joint (n : ℕ) := UniformSpace.Completion (JointPower n)

def jointPure : (n : ℕ)→(Fin n→ActualPairOrbit.Fock)→JointPower n :=
  @Nat.rec (fun n => (Fin n→ActualPairOrbit.Fock)→JointPower n)
    (fun _ => (1:ℂ)) (fun n prev f => f 0 ⊗ₜ[ℂ] prev (fun i => f i.succ))

private theorem joint_pure_inner : ∀ n (f g : Fin n→ActualPairOrbit.Fock),
    inner ℂ (jointPure n f) (jointPure n g)=∏ c,inner ℂ (f c) (g c)
  | 0,f,g => by
    change inner ℂ (1:ℂ) 1=∏ c:Fin 0,inner ℂ (f c) (g c)
    norm_num
  | n+1,f,g => by
    change inner ℂ (f 0 ⊗ₜ[ℂ] jointPure n (fun i => f i.succ))
      (g 0 ⊗ₜ[ℂ] jointPure n (fun i => g i.succ))=_
    rw [TensorProduct.inner_tmul,joint_pure_inner,Fin.prod_univ_succ]

def completeJoint (f : Fin d→ActualPairOrbit.Fock) : Joint d := jointPure d f
private theorem complete_joint_inner (f g : Fin d→ActualPairOrbit.Fock) :
    inner ℂ (completeJoint f) (completeJoint g)=∏ c,inner ℂ (f c) (g c) := by
  rw [completeJoint,completeJoint,UniformSpace.Completion.inner_coe,joint_pure_inner]

def cellPhase (s : ActualPairOrbit.Cell) (t : ℝ) : ℂ :=
  Complex.exp (((-s.m*s.Phi*t/s.hbar:ℝ):ℂ)*Complex.I)
def cellVector (s : ActualPairOrbit.Cell) (n : ℕ) (t : ℝ) : ActualPairOrbit.Fock := cellPhase s t • ActualPairOrbit.orbit s n t
def cellVacuum (s : ActualPairOrbit.Cell) (t : ℝ) : ℂ := cellPhase s t*ActualPairOrbit.vacuumFactor s t

private theorem cell_phase_norm (s : ActualPairOrbit.Cell) (t : ℝ) : ‖cellPhase s t‖=1 := by
  simp (config := {congrConsts := false}) [cellPhase,Complex.norm_exp]

private theorem orbit_cross_inner (s : ActualPairOrbit.Cell) (n m : ℕ) (t u : ℝ) (hnm : n≠m) :
    inner ℂ (ActualPairOrbit.orbit s n t) (ActualPairOrbit.orbit s m u)=0 := by
  rw [lp.inner_eq_tsum]
  trans ∑' j:ℕ×ℕ,(0:ℂ)
  · apply tsum_congr
    intro j
    rw [ActualPairOrbit.orbit_coordinate,ActualPairOrbit.orbit_coordinate]
    by_cases hn : j.1=n+j.2
    · have hm : j.1≠m+j.2 := by omega
      simp (config := {congrConsts := false}) [hn,hm,hnm]
    · simp (config := {congrConsts := false}) [hn]
  · exact tsum_zero

theorem cell_vector_inner (s : ActualPairOrbit.Cell) (n m : ℕ) (t : ℝ) :
    inner ℂ (cellVector s n t) (cellVector s m t)=if n=m then 1 else 0 := by
  by_cases hnm : n=m
  · subst m
    have hn : ‖cellVector s n t‖=1 := by
      rw [cellVector,norm_smul,cell_phase_norm,ActualPairOrbit.orbit_norm,mul_one]
    simp (config := {congrConsts := false}) [inner_self_eq_norm_sq_to_K,hn]
  · simp (config := {congrConsts := false}) [cellVector,inner_smul_left,inner_smul_right,orbit_cross_inner s n m t t hnm,hnm]

theorem cell_vector_vacuum_inner (s : ActualPairOrbit.Cell) (n m : ℕ) (t : ℝ) :
    inner ℂ (cellVector s n 0) (cellVector s m t)=
      if n=m then cellVacuum s t*ActualPairOrbit.conditionalMultiplier s t^n else 0 := by
  rw [cellVector,cellVector]
  simp (config := {congrConsts := false}) only [cellPhase,mul_zero,zero_div,Complex.ofReal_zero,zero_mul,Complex.exp_zero,
    one_smul,ActualPairOrbit.orbit_initial,lp.inner_single_left]
  rw [lp.coeFn_smul]
  simp (config := {congrConsts := false}) only [Pi.smul_apply,smul_eq_mul,RCLike.inner_apply',star_one,one_mul]
  rw [ActualPairOrbit.orbit_vacuum_coordinate]
  by_cases hnm : n=m
  · subst m; simp (config := {congrConsts := false}) [cellVacuum,cellPhase,mul_assoc]
  · have hmn : m≠n := Ne.symm hnm
    simp (config := {congrConsts := false}) [hnm,hmn]

def jointOrbit (cells : Fin d→ActualPairOrbit.Cell) (n : Fin d→ℕ) (t : ℝ) : Joint d :=
  completeJoint (fun c => cellVector (cells c) (n c) t)

theorem joint_orbit_inner (cells : Fin d→ActualPairOrbit.Cell) (n m : Fin d→ℕ) (t : ℝ) :
    inner ℂ (jointOrbit cells n t) (jointOrbit cells m t)=if n=m then 1 else 0 := by
  rw [jointOrbit,jointOrbit,complete_joint_inner]
  simp_rw (config := {congrConsts := false}) [cell_vector_inner]
  rw [Fintype.prod_boole]
  have he : (∀ c,n c=m c) ↔ n=m := ⟨fun h => funext h,fun h c => congrFun h c⟩
  simp (config := {congrConsts := false}) only [he]

def vacuumProduct (cells : Fin d→ActualPairOrbit.Cell) (t : ℝ) : ℂ := ∏ c,cellVacuum (cells c) t
def occupationProduct (cells : Fin d→ActualPairOrbit.Cell) (n : Fin d→ℕ) (t : ℝ) : ℂ :=
  ∏ c,ActualPairOrbit.conditionalMultiplier (cells c) t^(n c)

theorem joint_orbit_source_bra (cells : Fin d→ActualPairOrbit.Cell) (n m : Fin d→ℕ) (t : ℝ) :
    inner ℂ (jointOrbit cells n 0) (jointOrbit cells m t)=
      if n=m then vacuumProduct cells t*occupationProduct cells n t else 0 := by
  rw [jointOrbit,jointOrbit,complete_joint_inner]
  simp_rw (config := {congrConsts := false}) [cell_vector_vacuum_inner]
  by_cases hnm : n=m
  · subst m
    simp (config := {congrConsts := false}) only [if_pos rfl,ite_true,vacuumProduct,occupationProduct,Finset.prod_mul_distrib]
  · have hc : ∃ c,n c≠m c := by simpa (config := {congrConsts := false}) only [not_forall,funext_iff] using hnm
    obtain ⟨c,hc⟩ := hc
    rw [if_neg hnm]
    exact Finset.prod_eq_zero (Finset.mem_univ c) (if_neg hc)

private theorem joint_count_basis_orthonormal (cells : Fin d→ActualPairOrbit.Cell) (t : ℝ) :
    Orthonormal ℂ (fun n : CountIndex d k => jointOrbit cells n.1 t) := by
  rw [orthonormal_iff_ite]
  intro n m
  rw [joint_orbit_inner]
  by_cases h : n=m
  · subst m; simp (config := {congrConsts := false})
  · have hv : n.1≠m.1 := fun he => h (Subtype.ext he)
    simp (config := {congrConsts := false}) [h,hv]

private theorem source_basis_resolution (f : UniformSpace.Completion (Power k))
    (hf : f∈InitialSector p (k:=k)) :
    (∑ n:CountIndex d k,inner ℂ (sourceBasis p n) f • sourceBasis p n)=f := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · intro x hx
    obtain ⟨n,rfl⟩ := hx
    simp (config := {congrConsts := false}) [orthonormal_iff_ite.mp (source_basis_orthonormal p)]
  · simp (config := {congrConsts := false})
  · intro x y hx hy hix hiy
    simp (config := {congrConsts := false}) [inner_add_right,add_smul,Finset.sum_add_distrib,hix,hiy]
  · intro c x hx hi
    simp (config := {congrConsts := false}) [inner_smul_right,mul_smul,← Finset.smul_sum,hi]

/-- A finite orthonormal-basis map on the actual INITIAL subspace. Its output
vectors are completed tensor products of full active pair orbits, not a
factorized answer table or an occupation-truncated code. -/
def jointMap (cells : Fin d→ActualPairOrbit.Cell) (t : ℝ) : InitialSector p (k:=k)→ₗ[ℂ] Joint d where
  toFun f := ∑ n:CountIndex d k,inner ℂ (sourceBasis p n) f.1 • jointOrbit cells n.1 t
  map_add' f g := by simp (config := {congrConsts := false}) [inner_add_right,add_smul,Finset.sum_add_distrib]
  map_smul' c f := by simp (config := {congrConsts := false}) [inner_smul_right,mul_smul,Finset.smul_sum]

theorem joint_map_inner (cells : Fin d→ActualPairOrbit.Cell) (t : ℝ)
    (f g : InitialSector p (k:=k)) :
    inner ℂ (jointMap (k:=k) p cells t f) (jointMap (k:=k) p cells t g)=inner ℂ f g := by
  calc
    _=∑ n:CountIndex d k,star (inner ℂ (sourceBasis p n) f.1)*
        inner ℂ (sourceBasis p n) g.1 := by
      change inner ℂ
        (∑ n:CountIndex d k,inner ℂ (sourceBasis p n) f.1 • jointOrbit cells n.1 t)
        (∑ n:CountIndex d k,inner ℂ (sourceBasis p n) g.1 • jointOrbit cells n.1 t)=_
      simpa (config := {congrConsts := false}) using
        (joint_count_basis_orthonormal (k:=k) cells t).inner_sum
          (fun n => inner ℂ (sourceBasis p n) f.1)
          (fun n => inner ℂ (sourceBasis p n) g.1) Finset.univ
    _=inner ℂ
        (∑ n:CountIndex d k,inner ℂ (sourceBasis p n) f.1 • sourceBasis p n)
        (∑ n:CountIndex d k,inner ℂ (sourceBasis p n) g.1 • sourceBasis p n) := by
      symm
      simpa (config := {congrConsts := false}) using (source_basis_orthonormal p (k:=k)).inner_sum
        (fun n => inner ℂ (sourceBasis p n) f.1)
        (fun n => inner ℂ (sourceBasis p n) g.1) Finset.univ
    _=inner ℂ f g := by
      rw [source_basis_resolution p f.1 f.2,source_basis_resolution p g.1 g.2]
      exact (Submodule.coe_inner _ _ _).symm

def sourceJointIsometry (cells : Fin d→ActualPairOrbit.Cell) (t : ℝ) :
    InitialSector p (k:=k)→ₗᵢ[ℂ] Joint d :=
  (jointMap (k:=k) p cells t).isometryOfInner (joint_map_inner (k:=k) p cells t)

def wordInInitial (a : Word d k) : InitialSector p (k:=k) :=
  ⟨rawWord p a,actual_word_mem_initial p a⟩

theorem joint_map_actual_word (cells : Fin d→ActualPairOrbit.Cell) (t : ℝ) (a : Word d k) :
    sourceJointIsometry (k:=k) p cells t (wordInInitial p a)=
      (wordScale a:ℂ) • jointOrbit cells (counts a) t := by
  change (∑ n:CountIndex d k,inner ℂ (sourceBasis p n) (rawWord p a) •
    jointOrbit cells n.1 t)=_
  rw [actual_word_basis_return p a]
  simp (config := {congrConsts := false}) only [inner_smul_right,orthonormal_iff_ite.mp (source_basis_orthonormal p)]
  simp (config := {congrConsts := false}) [mul_comm,wordIndex]

/-- Actual joint-map/no-antiparticle source-bra contraction on every raw cell
word. The local vacuum kernel is derived from active full-Fock curves. -/
theorem joint_word_source_bra (cells : Fin d→ActualPairOrbit.Cell)
    (t : ℝ) (a b : Word d k) :
    inner ℂ (sourceJointIsometry (k:=k) p cells 0 (wordInInitial p a))
      (sourceJointIsometry (k:=k) p cells t (wordInInitial p b))=
      vacuumProduct cells t*occupationProduct cells (counts b) t*
        inner ℂ (rawWord p a) (rawWord p b) := by
  rw [joint_map_actual_word,joint_map_actual_word,inner_smul_left,inner_smul_right,
    joint_orbit_source_bra,actual_word_gram]
  by_cases hab : counts a=counts b
  · have hs := scale_eq_of_counts a b hab
    have hsq : (wordScale a:ℂ)^2=(wordMass a:ℂ) := by exact_mod_cast wordScale_sq a
    simp (config := {congrConsts := false}) only [hab,if_pos rfl,ite_true,Complex.conj_ofReal,hs.symm]
    rw [← hsq]
    ring
  · simp (config := {congrConsts := false}) [hab]

def sourceAmbient (a b : Fin 4) (N : ℕ) : UniformSpace.Completion (Power (N+N)) :=
  sourceSymmetricState R (centers a) (centers b) N N

theorem original_source_mem_initial (hR : 0 < R) (a b : Fin 4) (N : ℕ) :
    sourceAmbient (R:=R) (centers:=centers) a b N∈InitialSector p (k:=N+N) := by
  rw [sourceAmbient,actual_source_sector_cell_expansion p hR a b N]
  apply (InitialSector p (k:=N+N)).smul_mem
  apply (InitialSector p (k:=N+N)).sum_mem
  intro w _
  exact (InitialSector p (k:=N+N)).smul_mem _ (actual_word_mem_initial p w)

def preparedSource (hR : 0 < R) (a b : Fin 4) (N : ℕ) : InitialSector p (k:=N+N) :=
  ⟨sourceAmbient a b N,original_source_mem_initial p hR a b N⟩

def sourceWordCoefficient (a b : Fin 4) (N : ℕ) (w : Word d (N+N)) : ℂ :=
  (normalization (blockWord N N):ℂ)*(∏ i,sourceLegWeight p a b N i (w i))

theorem prepared_source_expansion (hR : 0 < R) (a b : Fin 4) (N : ℕ) :
    preparedSource p hR a b N=
      ∑ w:Word d (N+N),sourceWordCoefficient p a b N w • wordInInitial p w := by
  apply Subtype.ext
  change sourceAmbient a b N=_
  rw [sourceAmbient,actual_source_sector_cell_expansion p hR a b N]
  simp (config := {congrConsts := false}) only [sourceWordCoefficient,wordInInitial,rawWord,Finset.smul_sum,
    smul_smul,Submodule.coe_sum,Submodule.coe_smul]

/-- Actual original L2/Fock source vector sent into the genuine joint Hilbert
output. Its definition reads no desired source amplitude or local-K field. -/
def jointSource (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (a b : Fin 4) (N : ℕ) (t : ℝ) : Joint d :=
  sourceJointIsometry (k:=N+N) p cells t (preparedSource p hR a b N)

/-- The input Gram is the ORIGINAL full symmetric-Fock source Gram, not only
an abstract cell coefficient Gram. The accepted degree injection is reused. -/
theorem source_ambient_cross_inner (a b c e : Fin 4) (N : ℕ) :
    inner ℂ (sourceAmbient (R:=R) (centers:=centers) a b N)
      (sourceAmbient (R:=R) (centers:=centers) c e N)=
      inner ℂ
        (fockWord (actualPair R (centers a) (centers b)) (N+N) (blockWord N N))
        (fockWord (actualPair R (centers c) (centers e)) (N+N) (blockWord N N)) := by
  symm
  exact ActualFreeOccupationReturn.fock_word_cross_inner _ _ _ _ _

theorem actual_source_fock_input_gram (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (a b c e : Fin 4) (N : ℕ) :
    inner ℂ (jointSource p hR cells a b N 0) (jointSource p hR cells c e N 0)=
      inner ℂ
        (fockWord (actualPair R (centers a) (centers b)) (N+N) (blockWord N N))
        (fockWord (actualPair R (centers c) (centers e)) (N+N) (blockWord N N)) := by
  rw [jointSource,jointSource,LinearIsometry.inner_map_map]
  change inner ℂ (sourceAmbient (R:=R) (centers:=centers) a b N)
    (sourceAmbient (R:=R) (centers:=centers) c e N)=_
  exact source_ambient_cross_inner a b c e N

theorem joint_source_norm (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (a b : Fin 4) (hsep : 2*R<dist (centers a) (centers b)) (N : ℕ) (t : ℝ) :
    ‖jointSource p hR cells a b N t‖=1 := by
  rw [jointSource,LinearIsometry.norm_map]
  change ‖sourceAmbient (R:=R) (centers:=centers) a b N‖=1
  have hi := ActualCellSourceReturn.actual_source_NN_normalized
    (centers:=centers) hR a b hsep N
  rw [← source_ambient_cross_inner (R:=R) (centers:=centers) a b a b N,
    inner_self_eq_norm_sq_to_K] at hi
  have hh : ‖sourceAmbient (R:=R) (centers:=centers) a b N‖^2=(1:ℝ) := by
    have hc : ((‖sourceAmbient (R:=R) (centers:=centers) a b N‖^2:ℝ):ℂ)=(1:ℂ) := by
      simpa only [Complex.ofReal_pow] using hi
    exact_mod_cast hc
  nlinarith [norm_nonneg (sourceAmbient (R:=R) (centers:=centers) a b N)]

def sourceAmplitude (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (a b : Fin 4) (N : ℕ) (t : ℝ) : ℂ :=
  inner ℂ (jointSource p hR cells a b N 0) (jointSource p hR cells a b N t)

theorem joint_source_expansion (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (a b : Fin 4) (N : ℕ) (t : ℝ) :
    jointSource p hR cells a b N t=
      ∑ w:Word d (N+N),sourceWordCoefficient p a b N w •
        sourceJointIsometry (k:=N+N) p cells t (wordInInitial p w) := by
  rw [jointSource,prepared_source_expansion,map_sum]
  simp (config := {congrConsts := false}) only [map_smul]

/-- Actual original source-bra contraction, now evaluated by the earned
joint-map kernel. This finite sum is a CONCLUSION, not the amplitude definition. -/
theorem actual_source_bra_contraction (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (a b : Fin 4) (N : ℕ) (t : ℝ) :
    sourceAmplitude p hR cells a b N t=
      vacuumProduct cells t*
        ∑ u:Word d (N+N),∑ v:Word d (N+N),
          star (sourceWordCoefficient p a b N u)*sourceWordCoefficient p a b N v*
          occupationProduct cells (counts v) t*inner ℂ (rawWord p u) (rawWord p v) := by
  rw [sourceAmplitude,joint_source_expansion,joint_source_expansion]
  simp (config := {congrConsts := false}) only
    [sum_inner,inner_sum,inner_smul_left,inner_smul_right,joint_word_source_bra,
      starRingEnd_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

/-- Source-specific physical instantiation; each potential is the actual
P6308 printed-source cell average. No local multiplier is supplied as data. -/
def actualSourceCells {G M m c hbar : ℝ} (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (hm : 0 < m) (hc : 0 < c) (hhbar : 0 < hbar) (hweak : 3*G*M/R < c^2/4) :
    Fin d→ActualPairOrbit.Cell := fun j => actualCell p hG hM hR hm hc hhbar hweak j

def actualSourceAmplitude {G M m c hbar : ℝ} (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (hm : 0 < m) (hc : 0 < c) (hhbar : 0 < hbar) (hweak : 3*G*M/R < c^2/4)
    (a b : Fin 4) (N : ℕ) (t : ℝ) : ℂ :=
  sourceAmplitude p hR (actualSourceCells p hG hM hR hm hc hhbar hweak) a b N t

/-!
REMAINING EXACT FINITE RETURN: the actual map and source-bra contraction above
are now constructed in SOURCE, preserving Gram/norm and all pair outputs.
The remaining reduction is a finite algebraic collapse of the last double word
sum: reindex the established permutation Gram, apply finite product-of-sums,
identify the actual two source packet overlap matrix, and consume the accepted
arbitrary-N block-permanent/binomial theorem with its earned cross entries0.
That yields cPi*a_i^N*b_j^N; positive successful normalization/native pure Neg0
then require their actual nonzero regime. These later conclusions are not
asserted or defined here. No mesh, full-dispersion or physical source verdict
is promoted. ROOT qualifies this SOURCE and exposes first actual failures.
-/

end SixBirdsQGGR.Literature.ActualJointSourceContraction
end
