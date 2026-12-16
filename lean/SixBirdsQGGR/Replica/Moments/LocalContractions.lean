import SixBirdsQGGR.Replica.Moments.PortConstraints

noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Replica.NativeMoments
universe u
open FiniteDesign
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

abbrev Quad (ι : Type*) := ι×ι×ι×ι

def edgeConstraint (s t : Bool) (p : Quad ι) : ℂ :=
  localChoice p.1 p.2.1 p.2.2.1 p.2.2.2 s*
    localChoice p.1 p.2.1 p.2.2.1 p.2.2.2 t

theorem internal_count (s t : Bool) :
    (∑ p : Quad ι,edgeConstraint s t p)=
      if s=t then (dim ι : ℂ)^2 else (dim ι : ℂ) := by
  cases s <;> cases t <;>
    simp [edgeConstraint,localChoice,Fintype.sum_prod_type,ite_and,mul_ite,ite_mul,
      Finset.sum_ite_eq,Finset.sum_ite_eq',dim,eq_comm,pow_two]

/-- The fourth EPR coefficient is D^-2; the actual four-index contraction
returns 1 on matching vertex swaps, and 1/D on a mismatch. -/
theorem normalized_internal (s t : Bool) :
    ((dim ι : ℂ)⁻¹)^2*(∑ p : Quad ι,edgeConstraint s t p)=
      if s=t then (1 : ℂ) else (dim ι : ℂ)⁻¹ := by
  rw [internal_count]
  split_ifs <;> field_simp [dim_ne (ι := ι)]

def outputConstraint (s r : Bool) (p : ι×ι) : ℂ :=
  localChoice p.1 (if r then p.2 else p.1) p.2 (if r then p.1 else p.2) s

/-- Actual physical-leg trace/swap contraction: D² on a matching boundary
swap, D on a mismatch. This factor is not discarded as a boundary field. -/
theorem physical_count (s r : Bool) :
    (∑ p : ι×ι,outputConstraint s r p)=
      if s=r then (dim ι : ℂ)^2 else (dim ι : ℂ) := by
  cases s <;> cases r <;>
    rw [Fintype.sum_prod_type] <;>
    simp [outputConstraint,localChoice,dim,eq_comm,pow_two]

theorem physical_factored (s r : Bool) :
    (∑ p : ι×ι,outputConstraint s r p)=
      (dim ι : ℂ)^2*(if s=r then (1 : ℂ) else (dim ι : ℂ)⁻¹) := by
  rw [physical_count]
  split_ifs <;> field_simp [dim_ne (ι := ι)]
end SixBirdsQGGR.Replica.NativeMoments
