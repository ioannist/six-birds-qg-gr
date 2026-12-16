import SixBirdsQGGR.Process.CombChoiReturn

/-! Finite Choi-network representation, retaining the actual mixed source,
both memory types and order tag. This covers this declared network syntax;
general fixed-order strategy syntax and general selector support remain separate. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.Comb

namespace ChoiNetwork
variable {R E D U V : Type*} [Fintype R] [Fintype E] [Fintype D] [Fintype U] [Fintype V]
  [DecidableEq E] [DecidableEq D]

def ofCircuit (C : Circuit R E D U V) : ChoiNetwork E D where
  source := C.sourceDensity
  link := ChannelChoi.ofOperators C.link C.link_complete
  last := ChannelChoi.ofOperators C.last C.last_complete

theorem of_circuit_return (C : Circuit R E D U V) : (ofCircuit C).process=Comb.process C := by
  symm
  apply circuit_network_return C
  · intro i j
    exact (C.source_density_return i j).symm
  · rfl
  · rfl

def orderedMatrix (N : ChoiNetwork E D) (reverse : Bool) : CMatrix Wire Wire :=
  if reverse then exchange N.process else N.process

def orderedBranch (N : ChoiNetwork E D) (reverse : Bool) : Branch :=
  if reverse then N.reverseBranch else N.branch

theorem ordered_branch_return (N : ChoiNetwork E D) (reverse : Bool) :
    (N.orderedBranch reverse).matrix=N.orderedMatrix reverse := by
  cases reverse <;> simp only [orderedBranch,orderedMatrix,Bool.false_eq_true,
    if_false,if_true,branch_return,reverse_branch_return]

end ChoiNetwork

variable {J : Type*} [Fintype J] (E D : J → Type*)
  [∀ j, Fintype (E j)] [∀ j, Fintype (D j)]
  [∀ j, DecidableEq (E j)] [∀ j, DecidableEq (D j)]
  (N : ∀ j, ChoiNetwork (E j) (D j)) (reverse : J → Bool) (p : J → ℝ)

def choiMixture : CMatrix Wire Wire := ∑ j, (p j:ℂ) • (N j).orderedMatrix (reverse j)

theorem choi_mixture_return :
    choiMixture E D N reverse p=mixture p (fun j => (N j).orderedBranch (reverse j)) := by
  simp only [choiMixture,mixture,ChoiNetwork.ordered_branch_return]

theorem choi_mixture_cone (hp : ∀ j, 0≤p j) : CausalCone (choiMixture E D N reverse p) := by
  rw [choi_mixture_return]
  exact mixture_cone p hp _

theorem choi_mixture_trace (hs : ∑ j, p j=1) : Matrix.trace (choiMixture E D N reverse p)=4 := by
  rw [choi_mixture_return]
  exact mixture_trace p hs _

theorem choi_mixture_probability_valid (hp : ∀ j, 0≤p j) (hs : ∑ j, p j=1) :
    ProbabilityValid (choiMixture E D N reverse p) := by
  rw [choi_mixture_return]
  exact mixture_probability_valid p hp hs _

theorem choi_mixture_measured_bound (hp : ∀ j, 0≤p j) :
    0≤MeasurementReturn.measured WitnessModel.witness (choiMixture E D N reverse p) :=
  MeasurementReturn.measured_cone_bound _ (choi_mixture_cone E D N reverse p hp)

theorem choi_mixture_not_coherent (hp : ∀ j, 0≤p j) :
    choiMixture E D N reverse p≠WitnessModel.coherent := by
  rw [choi_mixture_return]
  exact mixture_not_coherent p hp _

end SixBirdsQGGR.Process.Comb
