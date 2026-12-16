import SixBirdsQGGR.Replica.Moments.Ports

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Replica.NativeMoments
universe u
open FiniteDesign
variable {V E B : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype B] [DecidableEq B]
variable {δ : E→Type u} {β : B→Type u}
  [∀ e,Fintype (δ e)] [∀ e,DecidableEq (δ e)] [∀ e,Nonempty (δ e)]
  [∀ b,Fintype (β b)] [∀ b,DecidableEq (β b)] [∀ b,Nonempty (β b)]

/-- The full independent tensor product before any EPR projection. -/
def productVector (G : CutGraph.Graph V E) (attach : B→V) (s : Sample G attach δ β)
    (z : Global δ β) : ℂ := ∏ v,FiniteDesign.vector (s v) (view G attach z v)

def localCoefficient (G : CutGraph.Graph V E) (attach : B→V) (v : V) : ℂ :=
  ((FiniteDesign.dim (Local G attach δ β v) : ℂ)*
    ((FiniteDesign.dim (Local G attach δ β v) : ℂ)+1))⁻¹

def localChoice {ι : Type*} [DecidableEq ι] (a b c d : ι) (s : Bool) : ℂ :=
  if s then (if a=d ∧ c=b then 1 else 0) else (if a=b ∧ c=d then 1 else 0)

theorem product_fourth (G : CutGraph.Graph V E) (attach : B→V) (s : Sample G attach δ β)
    (a b c d : Global δ β) :
    productVector G attach s a*star (productVector G attach s b)*
      productVector G attach s c*star (productVector G attach s d)=
      ∏ v,(FiniteDesign.state (s v)).matrix (view G attach a v) (view G attach b v)*
        (FiniteDesign.state (s v)).matrix (view G attach c v) (view G attach d v) := by
  simp only [productVector,star_prod,← Finset.prod_mul_distrib,FiniteDesign.state_entry]
  apply Finset.prod_congr rfl
  intro v _
  ring

/-- Independence is derived from the actual product law and actual local
projectors, not an input field specifying a global moment. -/
theorem independent_second (G : CutGraph.Graph V E) (attach : B→V)
    (a b c d : (v : V)→Local G attach δ β v) :
    (∑ s : Sample G attach δ β,(probability G attach s : ℂ)*
      ∏ v,(FiniteDesign.state (s v)).matrix (a v) (b v)*
        (FiniteDesign.state (s v)).matrix (c v) (d v))=
      ∏ v,FiniteDesign.secondEntry (a v) (b v) (c v) (d v) := by
  calc
    _ = ∑ s : Sample G attach δ β,∏ v,
        (FiniteDesign.weight (s v) : ℂ)*(FiniteDesign.state (s v)).matrix (a v) (b v)*
          (FiniteDesign.state (s v)).matrix (c v) (d v) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [probability,Complex.ofReal_prod,← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro v _
      ring
    _ = _ := (Fintype.prod_sum (fun v (s : FiniteDesign.Label (Local G attach δ β v)) =>
      (FiniteDesign.weight s : ℂ)*(FiniteDesign.state s).matrix (a v) (b v)*
        (FiniteDesign.state s).matrix (c v) (d v))).symm

theorem independent_spin_sum (G : CutGraph.Graph V E) (attach : B→V)
    (a b c d : (v : V)→Local G attach δ β v) :
    (∑ s : Sample G attach δ β,(probability G attach s : ℂ)*
      ∏ v,(FiniteDesign.state (s v)).matrix (a v) (b v)*
        (FiniteDesign.state (s v)).matrix (c v) (d v))=
      (∏ v,localCoefficient (δ := δ) (β := β) G attach v)*
        ∑ σ : V→Bool,∏ v,localChoice (a v) (b v) (c v) (d v) (σ v) := by
  rw [independent_second]
  have he : ∀ v,FiniteDesign.secondEntry (a v) (b v) (c v) (d v)=
      localCoefficient (δ := δ) (β := β) G attach v*
        ∑ s : Bool,localChoice (a v) (b v) (c v) (d v) s := by
    intro v
    rw [FiniteDesign.second_entry]
    simp only [Fintype.sum_bool,localChoice,Bool.false_eq_true,if_false,if_true,localCoefficient]
    ring
  simp_rw [he]
  rw [Finset.prod_mul_distrib,Fintype.prod_sum]

theorem independent_vector_fourth (G : CutGraph.Graph V E) (attach : B→V)
    (a b c d : Global δ β) :
    (∑ s : Sample G attach δ β,(probability G attach s : ℂ)*
      (productVector G attach s a*star (productVector G attach s b)*
        productVector G attach s c*star (productVector G attach s d)))=
      (∏ v,localCoefficient (δ := δ) (β := β) G attach v)*
        ∑ σ : V→Bool,∏ v,localChoice
          (view G attach a v) (view G attach b v) (view G attach c v) (view G attach d v) (σ v) := by
  simp_rw [product_fourth]
  exact independent_spin_sum G attach _ _ _ _

theorem epr_scale_fourth :
    (eprScale (δ := δ))*star (eprScale (δ := δ))*
      (eprScale (δ := δ))*star (eprScale (δ := δ))=
      ∏ e,(FiniteDesign.dim (δ e) : ℂ)⁻¹^2 := by
  have hs : (eprScale (δ := δ))*star (eprScale (δ := δ))=
      ∏ e,(FiniteDesign.dim (δ e) : ℂ)⁻¹ := by
    simp only [eprScale,star_prod,← Finset.prod_mul_distrib,FiniteDesign.coefficient_square]
  calc
    _ = ((eprScale (δ := δ))*star (eprScale (δ := δ)))^2 := by ring
    _ = _ := by rw [hs,Finset.prod_pow]
end SixBirdsQGGR.Replica.NativeMoments
