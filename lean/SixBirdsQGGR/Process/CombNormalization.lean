import SixBirdsQGGR.Process.CombOrder
import SixBirdsQGGR.Process.Ancillary
import SixBirdsQGGR.Process.OutcomeProbability

/-! Universal TP contraction of actual finite-memory sequential circuits.
The scalar identities hold for arbitrary complex local tester matrices and
shared input matrices. Positivity is not substituted for completeness. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.Comb
variable {R E D U V : Type*} [Fintype R] [Fintype E] [Fintype D]
  [Fintype U] [Fintype V] [DecidableEq E] [DecidableEq D]
variable (C : Circuit R E D U V)

theorem born_lab_formula (M N : Choi) :
    bornLab M N (discardFinal (process C)) =
      ∑ a, ∑ b, ∑ x, ∑ z, ∑ p, ∑ q, ∑ y,
        M (a,x) (b,z) * N (p,y) (q,y) * prefixKernel C (b,z,q) (a,x,p) := by
  simp [bornLab,Matrix.trace,Matrix.mul_apply,Fintype.sum_prod_type,labTest,
    discard_process,mul_ite,Fin.sum_univ_two]
  ring

/-- Both local TP scales are contracted using the actual channel-derived
prefix marginal. No assumed process normalization enters the proof. -/
theorem born_lab_scaled (M N : Choi) (s t : ℂ) (hM : ScaledTP s M) (hN : ScaledTP t N) :
    bornLab M N (discardFinal (process C)) = s*t := by
  rw [born_lab_formula]
  have hy (a b x z p q : Qubit) :
      (∑ y, M (a,x) (b,z) * N (p,y) (q,y) * prefixKernel C (b,z,q) (a,x,p)) =
      t * (if p=q then M (a,x) (b,z) * prefixKernel C (b,z,q) (a,x,p) else 0) := by
    rw [← Finset.sum_mul,← Finset.mul_sum,hN p q]
    split_ifs <;> simp <;> ring
  simp_rw [hy]
  have hq (a b x z p : Qubit) :
      (∑ q, t * (if p=q then M (a,x) (b,z) * prefixKernel C (b,z,q) (a,x,p) else 0)) =
        t * M (a,x) (b,z) * prefixKernel C (b,z,p) (a,x,p) := by
    simp [mul_ite,mul_assoc]
  simp_rw [hq]
  have hp (a b x z : Qubit) :
      (∑ p, t * M (a,x) (b,z) * prefixKernel C (b,z,p) (a,x,p)) =
        t * M (a,x) (b,z) * (if z=x then sourceKernel C b a else 0) := by
    rw [← Finset.mul_sum,prefix_discard]
  simp_rw [hp]
  have hz (a b x : Qubit) :
      (∑ z, t * M (a,x) (b,z) * (if z=x then sourceKernel C b a else 0)) =
        t * M (a,x) (b,x) * sourceKernel C b a := by simp [mul_ite]
  simp_rw [hz]
  have hx (a b : Qubit) :
      (∑ x, t * M (a,x) (b,x) * sourceKernel C b a) =
        t*s*(if a=b then sourceKernel C b a else 0) := by
    rw [← Finset.sum_mul,← Finset.mul_sum,hM a b]
    split_ifs <;> simp <;> ring
  simp_rw [hx]
  simp only [Finset.mul_sum,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [← Finset.mul_sum,source_trace,mul_one,mul_comm]

theorem ancillary_trace {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (σ : CMatrix (α×β) (α×β)) (M : AncChoi α) (N : AncChoi β)
    (hM : AncTP M) (hN : AncTP N) :
    ancBornLab M N σ (discardFinal (process C)) = Matrix.trace σ := by
  rw [ancBornLab_blocks]
  have h (u v : α×β) :
      bornLab (choiBlock M u.1 v.1) (choiBlock N u.2 v.2) (discardFinal (process C)) =
        if u=v then 1 else 0 := by
    rw [born_lab_scaled C _ _ _ _ (choiBlock_scaled M hM _ _) (choiBlock_scaled N hN _ _)]
    rcases u with ⟨a,b⟩
    rcases v with ⟨c,d⟩
    by_cases ha : a=c <;> by_cases hb : b=d <;> simp [ha,hb,Prod.ext_iff]
  simp_rw [h]
  simp [mul_ite,Matrix.trace]

/-- Complete local tester totals preserve the trace of every shared input,
including entangled/unnormalized matrices and an arbitrary retained context. -/
theorem outcome_identity_trace {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq γ] (M : AncChoi α) (N : AncChoi β)
    (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) (hM : AncTP M) (hN : AncTP N) :
    outcomeProbability M N 1 σ (process C) = Matrix.trace σ := by
  classical
  rw [outcomeProbability_identity,ancillary_trace C _ _ _ hM hN,trace_partialTraceRight]

end SixBirdsQGGR.Process.Comb
