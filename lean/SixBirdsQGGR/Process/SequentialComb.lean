import SixBirdsQGGR.Process.CombContraction
import SixBirdsQGGR.Process.Projectors

/-! An actual A→B→F circuit with arbitrary finite inter-visit quantum memory.
The source is a finite subnormalized pure ensemble. The two connecting
channels are finite rectangular Kraus families. Only source normalization
and channel completeness are premises; process positivity/order are derived.
The fixed external interfaces are qubits at A/B and two qubits at final F.
No continuum or geometric region/tangent family is asserted. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.Comb

variable {R E D U V : Type*} [Fintype R] [Fintype E] [Fintype D]
  [Fintype U] [Fintype V] [DecidableEq E] [DecidableEq D]

structure Circuit (R E D U V : Type*) [Fintype R] [Fintype E] [Fintype D]
    [Fintype U] [Fintype V] [DecidableEq E] [DecidableEq D] where
  source : R → (Qubit × E) → ℂ
  source_normalized : ∑ r, ∑ a, ∑ e, source r (a,e) * star (source r (a,e)) = 1
  link : U → CMatrix (Qubit × D) (Qubit × E)
  link_complete : ∑ u, (link u).conjTranspose * link u = 1
  last : V → CMatrix (Qubit × Qubit) (Qubit × D)
  last_complete : ∑ v, (last v).conjTranspose * last v = 1

variable (C : Circuit R E D U V)

def prefixAmplitude (r : R) (u : U) (x : Qubit × Qubit × Qubit) (d : D) : ℂ :=
  ∑ e, C.source r (x.1,e) * C.link u (x.2.2,d) (x.2.1,e)

def amplitude (r : R) (u : U) (v : V) (i : Wire) : ℂ :=
  ∑ d, prefixAmplitude C r u (i.1,i.2.1,i.2.2.1) d *
    C.last v (finalIndex i) (i.2.2.2.1,d)

def process : CMatrix Wire Wire := ∑ r, ∑ u, ∑ v,
  Matrix.vecMulVec (amplitude C r u v) (star (amplitude C r u v))

def prefixKernel (x y : Qubit × Qubit × Qubit) : ℂ :=
  ∑ r, ∑ u, ∑ d, prefixAmplitude C r u x d * star (prefixAmplitude C r u y d)

def sourceKernel (a b : Qubit) : ℂ :=
  ∑ r, ∑ e, C.source r (a,e) * star (C.source r (b,e))

theorem process_entry (i j : Wire) :
    process C i j = ∑ r, ∑ u, ∑ v,
      amplitude C r u v i * star (amplitude C r u v j) := by
  simp [process,Matrix.sum_apply,Matrix.vecMulVec]

theorem process_positive : (process C).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro r _
  apply Matrix.posSemidef_sum
  intro u _
  exact Matrix.posSemidef_sum _ (fun v _ =>
    Matrix.posSemidef_vecMulVec_self_star (amplitude C r u v))

theorem sum_two_three {A B H I J : Type*} [Fintype A] [Fintype B]
    [Fintype H] [Fintype I] [Fintype J] (f : A → B → H → I → J → ℂ) :
    (∑ a, ∑ b, ∑ h, ∑ i, ∑ j, f a b h i j) =
      ∑ h, ∑ i, ∑ j, ∑ a, ∑ b, f a b h i j := by
  calc
    _ = ∑ p : A × B, ∑ q : H × I × J, f p.1 p.2 q.1 q.2.1 q.2.2 := by
      simp only [Fintype.sum_prod_type]
    _ = ∑ q : H × I × J, ∑ p : A × B, f p.1 p.2 q.1 q.2.1 q.2.2 :=
      Finset.sum_comm
    _ = _ := by simp only [Fintype.sum_prod_type]

theorem discard_process (i j : Lab) :
    discardFinal (process C) i j =
      if i.2.2.2 = j.2.2.2 then
        prefixKernel C (i.1,i.2.1,i.2.2.1) (j.1,j.2.1,j.2.2.1) else 0 := by
  simp only [discardFinal,process_entry]
  rw [sum_two_three]
  have h (r : R) (u : U) :
      (∑ v, ∑ t : Qubit, ∑ c : Qubit,
        amplitude C r u v (i.1,i.2.1,i.2.2.1,i.2.2.2,t,c) *
          star (amplitude C r u v (j.1,j.2.1,j.2.2.1,j.2.2.2,t,c))) =
      if i.2.2.2 = j.2.2.2 then
        ∑ d, prefixAmplitude C r u (i.1,i.2.1,i.2.2.1) d *
          star (prefixAmplitude C r u (j.1,j.2.1,j.2.2.1) d) else 0 := by
    simpa only [Fintype.sum_prod_type,amplitude,finalIndex] using
      contract C.last C.last_complete
        (prefixAmplitude C r u (i.1,i.2.1,i.2.2.1))
        (prefixAmplitude C r u (j.1,j.2.1,j.2.2.1)) i.2.2.2 j.2.2.2
  simp_rw [h]
  by_cases h : i.2.2.2 = j.2.2.2 <;> simp [h,prefixKernel]

theorem prefix_discard (a b o p : Qubit) :
    (∑ i : Qubit, prefixKernel C (a,o,i) (b,p,i)) =
      if o = p then sourceKernel C a b else 0 := by
  unfold prefixKernel
  rw [Finset.sum_comm]
  have h (r : R) :
      (∑ i : Qubit, ∑ u, ∑ d, prefixAmplitude C r u (a,o,i) d *
        star (prefixAmplitude C r u (b,p,i) d)) =
      if o = p then ∑ e, C.source r (a,e) * star (C.source r (b,e)) else 0 := by
    rw [Finset.sum_comm]
    simpa only [Fintype.sum_prod_type,prefixAmplitude] using
      contract C.link C.link_complete (fun e => C.source r (a,e))
        (fun e => C.source r (b,e)) o p
  simp_rw [h]
  by_cases h : o = p <;> simp [h,sourceKernel]

end SixBirdsQGGR.Process.Comb
