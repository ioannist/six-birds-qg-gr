import SixBirdsQGGR.Process.CombChoiData

/-! Full density/Choi network contraction returns to a constructed finite
circuit. Its causal-cone and probability consequences are derived, not fields
of the network data. The finite carrier coding preserves full outputs. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.Comb

theorem sum_hidden_paths {R U V E D : Type*}
    [Fintype R] [Fintype U] [Fintype V] [Fintype E] [Fintype D]
    (f : R → U → V → E → E → D → D → ℂ) :
    (∑ r, ∑ u, ∑ v, ∑ d, ∑ e, ∑ h, ∑ k, f r u v k e h d) =
      ∑ e, ∑ k, ∑ d, ∑ h, ∑ r, ∑ u, ∑ v, f r u v e k d h := by
  let perm : (E×E×D×D×R×U×V) ≃ (R×U×V×D×E×D×E) :=
    ⟨fun ⟨e,k,d,h,r,u,v⟩ => (r,u,v,h,k,d,e),
     fun ⟨r,u,v,d,e,h,k⟩ => (k,e,h,d,r,u,v),
     fun _ => rfl,fun _ => rfl⟩
  have hs := perm.sum_comp (fun ⟨r,u,v,d,e,h,k⟩ => f r u v k e h d)
  simpa only [Fintype.sum_prod_type,perm] using hs.symm

theorem sum_three_reverse {R U V : Type*} [Fintype R] [Fintype U] [Fintype V]
    (f : R → U → V → ℂ) : (∑ v, ∑ u, ∑ r, f r u v)=∑ r, ∑ u, ∑ v, f r u v := by
  calc
    _ = ∑ u, ∑ v, ∑ r, f r u v := Finset.sum_comm
    _ = ∑ u, ∑ r, ∑ v, f r u v := by
      apply Finset.sum_congr rfl
      intro u _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem circuit_network_return {R E D U V : Type*}
    [Fintype R] [Fintype E] [Fintype D] [Fintype U] [Fintype V]
    [DecidableEq E] [DecidableEq D]
    (C : Circuit R E D U V) (N : ChoiNetwork E D)
    (hs : ∀ i j, (∑ r, C.source r i*star (C.source r j))=N.source.matrix i j)
    (hlink : sourceChoi C.link=N.link.matrix) (hlast : sourceChoi C.last=N.last.matrix) :
    Comb.process C=N.process := by
  ext i j
  rw [Comb.process_entry]
  simp only [Comb.amplitude,Comb.prefixAmplitude,star_sum,star_mul,
    Finset.sum_mul,Finset.mul_sum]
  rw [sum_hidden_paths]
  change _ = ∑ e, ∑ k, ∑ d, ∑ h,
    N.source.matrix (i.1,e) (j.1,k)*
      N.link.matrix ((j.2.1,k),(j.2.2.1,h)) ((i.2.1,e),(i.2.2.1,d))*
        N.last.matrix ((j.2.2.2.1,h),finalIndex j) ((i.2.2.2.1,d),finalIndex i)
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro h _
  have hl := congrArg (fun M => M ((j.2.1,k),(j.2.2.1,h)) ((i.2.1,e),(i.2.2.1,d))) hlink
  have ht := congrArg (fun M => M ((j.2.2.2.1,h),finalIndex j) ((i.2.2.2.1,d),finalIndex i)) hlast
  dsimp only at hl ht
  rw [← hs,← hl,← ht]
  simp only [sourceChoi_entry,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [sum_three_reverse]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

namespace ChoiNetwork
variable {E D : Type*} [Fintype E] [Fintype D] [DecidableEq E] [DecidableEq D]
variable (N : ChoiNetwork E D)

theorem process_return : Comb.process N.circuit=N.process :=
  circuit_network_return N.circuit N N.source_return N.link_return N.last_return

theorem positive : N.process.PosSemidef := by
  rw [← N.process_return]
  exact process_positive N.circuit

theorem ordered : OrderedAB N.process := by
  rw [← N.process_return]
  exact process_ordered N.circuit

theorem trace_four : Matrix.trace N.process=4 := by
  rw [← N.process_return]
  exact process_trace N.circuit

theorem probability_valid : ProbabilityValid N.process := by
  rw [← N.process_return]
  exact circuit_probability_valid N.circuit

def branch : Branch := branchAB N.circuit
def reverseBranch : Branch := branchBA N.circuit

theorem branch_return : N.branch.matrix=N.process :=
  (branchAB_return N.circuit).trans N.process_return

theorem reverse_branch_return : N.reverseBranch.matrix=exchange N.process := by
  rw [reverseBranch,branchBA_return,processBA,N.process_return]

theorem cone : CausalCone N.process := by
  refine ⟨N.process,0,N.positive,N.ordered,Matrix.PosSemidef.zero,ordered_zero.2,?_⟩
  simp

theorem measured_bound : 0 ≤ MeasurementReturn.measured WitnessModel.witness N.process :=
  MeasurementReturn.measured_cone_bound _ N.cone

variable {α β γ A B : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq γ] [Fintype A] [Fintype B]
  (K : A → CMatrix Qubit (α×Qubit)) (L : B → CMatrix Qubit (β×Qubit))
  (σ : CMatrix ((α×β)×γ) ((α×β)×γ))

theorem native_output_return : nativeOutput N.circuit K L σ=
    testerOutput N.process (sourceChoi K) (sourceChoi L) σ := by
  rw [Comb.native_output_return,N.process_return]

theorem branch_output_return : branchOutput N.branch K L σ=
    testerOutput N.process (sourceChoi K) (sourceChoi L) σ := by
  rw [Comb.branch_output_return,N.branch_return]

theorem reverse_output_return : nativeOutputBA N.circuit K L σ=
    testerOutput (exchange N.process) (sourceChoi K) (sourceChoi L) σ := by
  rw [native_output_BA_return,processBA,N.process_return]

end ChoiNetwork
end SixBirdsQGGR.Process.Comb
