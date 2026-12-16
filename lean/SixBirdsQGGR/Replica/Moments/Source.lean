import SixBirdsQGGR.Replica.Moments.Ports
import SixBirdsQGGR.Tensors.FiniteProduct

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Replica.NativeMoments
universe u
variable {V E B : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype B] [DecidableEq B]
variable {δ : E→Type u} {β : B→Type u}
  [∀ e,Fintype (δ e)] [∀ e,DecidableEq (δ e)] [∀ e,Nonempty (δ e)]
  [∀ b,Fintype (β b)] [∀ b,DecidableEq (β b)] [∀ b,Nonempty (β b)]

def inputVector (G : CutGraph.Graph V E) (attach : B→V) (s : Sample G attach δ β)
    (a : (v : V)→Local G attach δ β v) : ℂ := ∏ v,FiniteDesign.vector (s v) (a v)

theorem input_vector_unit (G : CutGraph.Graph V E) (attach : B→V) (s : Sample G attach δ β) :
    ∑ a : (v : V)→Local G attach δ β v,inputVector G attach s a*star (inputVector G attach s a)=1 := by
  simp only [inputVector,star_prod,← Finset.prod_mul_distrib]
  have h := (Fintype.prod_sum (fun v (a : Local G attach δ β v) =>
    FiniteDesign.vector (s v) a*star (FiniteDesign.vector (s v) a))).symm
  exact h.trans (by simp_rw [FiniteDesign.vector_unit]; simp)

def inputDensity (G : CutGraph.Graph V E) (attach : B→V) (s : Sample G attach δ β) :
    Density ((v : V)→Local G attach δ β v) :=
  Density.pure (inputVector G attach s) (input_vector_unit G attach s)

/-- The actual normalized source is the tensor product of the independently
sampled local rank-one states in the owning finite tensor API. -/
theorem input_density_tensor (G : CutGraph.Graph V E) (attach : B→V) (s : Sample G attach δ β) :
    (inputDensity G attach s).matrix=(FiniteTensor.density (fun v => FiniteDesign.state (s v))).matrix := by
  ext a b
  simp only [inputDensity,Density.pure,Matrix.vecMulVec_apply,Pi.star_apply,inputVector,
    star_prod,FiniteTensor.density,FiniteTensor.matrix,FiniteDesign.state_entry]
  exact (Finset.prod_mul_distrib).symm
theorem epr_real (e : E) (p : δ e×δ e) : star (epr e p)=epr e p := by
  by_cases h : p.1=p.2 <;> simp [epr,h,FiniteDesign.coefficient]

/-- The actual EPR bras contract the actual normalized independent product
source; matching endpoint indices are summed and the raw output is retained. -/
def braContraction (G : CutGraph.Graph V E) (attach : B→V) (s : Sample G attach δ β)
    (x : ∀ b,β b) : ℂ :=
  ∑ k : ∀ e,δ e,(∏ e,star (epr e (k e,k e)))*
    inputVector G attach s (fun v => view G attach (diagonalConfig k x) v)

theorem native_bra_contraction (G : CutGraph.Graph V E) (attach : B→V)
    (s : Sample G attach δ β) (x : ∀ b,β b) :
    braContraction G attach s x=amplitude G attach s x := by
  unfold braContraction
  simp_rw [epr_real]
  simp only [epr,if_true,inputVector]
  rw [← Finset.mul_sum]
  rfl

end SixBirdsQGGR.Replica.NativeMoments
