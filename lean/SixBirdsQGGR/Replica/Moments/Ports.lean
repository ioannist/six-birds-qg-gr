import SixBirdsQGGR.Replica.Moments.Swap
import SixBirdsQGGR.Cuts.Graph

noncomputable section
open scoped BigOperators ComplexOrder Matrix
namespace SixBirdsQGGR.Replica.NativeMoments
universe u
open FiniteDesign

abbrev Port (E B : Type*) := (E×Bool) ⊕ B

variable {V E B : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype B] [DecidableEq B]
variable {δ : E→Type u} {β : B→Type u}
  [∀ e,Fintype (δ e)] [∀ e,DecidableEq (δ e)] [∀ e,Nonempty (δ e)]
  [∀ b,Fintype (β b)] [∀ b,DecidableEq (β b)] [∀ b,Nonempty (β b)]

def owner (G : CutGraph.Graph V E) (attach : B→V) : Port E B→V
  | .inl (e,false) => G.source e
  | .inl (e,true) => G.target e
  | .inr b => attach b

def PortSpace (δ : E→Type u) (β : B→Type u) : Port E B→Type u
  | .inl (e,_) => δ e
  | .inr b => β b

instance (p : Port E B) : Fintype (PortSpace δ β p) := by
  rcases p with ⟨e,i⟩|b
  · change Fintype (δ e)
    infer_instance
  · change Fintype (β b)
    infer_instance
instance (p : Port E B) : DecidableEq (PortSpace δ β p) := by
  rcases p with ⟨e,i⟩|b
  · change DecidableEq (δ e)
    infer_instance
  · change DecidableEq (β b)
    infer_instance
instance (p : Port E B) : Nonempty (PortSpace δ β p) := by
  rcases p with ⟨e,i⟩|b
  · change Nonempty (δ e)
    infer_instance
  · change Nonempty (β b)
    infer_instance

/-- Every incident port is retained. The two loop ports are distinct even
when they have the same owning vertex. Multiple physical legs retain labels. -/
abbrev Local (G : CutGraph.Graph V E) (attach : B→V) (δ : E→Type u) (β : B→Type u) (v : V) :=
  (p : {p : Port E B // owner G attach p=v})→PortSpace δ β p.val

instance (G : CutGraph.Graph V E) (attach : B→V) (v : V) : Fintype (Local G attach δ β v) :=
  inferInstanceAs (Fintype ((p : {p : Port E B // owner G attach p=v})→PortSpace δ β p.val))
instance (G : CutGraph.Graph V E) (attach : B→V) (v : V) : DecidableEq (Local G attach δ β v) :=
  inferInstanceAs (DecidableEq ((p : {p : Port E B // owner G attach p=v})→PortSpace δ β p.val))
instance (G : CutGraph.Graph V E) (attach : B→V) (v : V) : Nonempty (Local G attach δ β v) := by
  classical
  exact ⟨fun p => Classical.choice inferInstance⟩

theorem local_dimension (G : CutGraph.Graph V E) (attach : B→V) (v : V) :
    Fintype.card (Local G attach δ β v)=
      ∏ p : {p : Port E B // owner G attach p=v},Fintype.card (PortSpace δ β p.val) :=
  Fintype.card_pi

theorem loop_ports_distinct (e : E) :
    (Sum.inl (e,false) : Port E B)≠Sum.inl (e,true) := by simp

abbrev Global (δ : E→Type u) (β : B→Type u) := ((e : E)→δ e×δ e) × ((b : B)→β b)

def coordinate (z : Global δ β) : (p : Port E B)→PortSpace δ β p
  | .inl (e,false) => (z.1 e).1
  | .inl (e,true) => (z.1 e).2
  | .inr b => z.2 b

def view (G : CutGraph.Graph V E) (attach : B→V) (z : Global δ β) (v : V) : Local G attach δ β v :=
  fun p => coordinate z p.val

def diagonalConfig (k : ∀ e,δ e) (x : ∀ b,β b) : Global δ β := (fun e => (k e,k e),x)

abbrev Sample (G : CutGraph.Graph V E) (attach : B→V) (δ : E→Type u) (β : B→Type u) :=
  (v : V)→FiniteDesign.Label (Local G attach δ β v)

def probability (G : CutGraph.Graph V E) (attach : B→V) (s : Sample G attach δ β) : ℝ :=
  ∏ v,FiniteDesign.weight (s v)

theorem probability_positive (G : CutGraph.Graph V E) (attach : B→V) (s : Sample G attach δ β) :
    0<probability G attach s := Finset.prod_pos (fun v _ => FiniteDesign.weight_pos _)

theorem probability_total (G : CutGraph.Graph V E) (attach : B→V) :
    ∑ s : Sample G attach δ β,probability G attach s=1 := by
  unfold probability
  rw [← Fintype.prod_sum]
  simp_rw [FiniteDesign.weight_sum]
  simp

/-- Native normalized EPR ket on the two independently named half-edge ports. -/
def epr (e : E) (p : δ e×δ e) : ℂ :=
  if p.1=p.2 then FiniteDesign.coefficient (δ e) else 0

theorem epr_unit (e : E) : ∑ p : δ e×δ e,epr e p*star (epr e p)=1 := by
  calc
    _ = ∑ a : δ e,∑ b : δ e,if a=b then (FiniteDesign.dim (δ e) : ℂ)⁻¹ else 0 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : a=b
      · simp only [epr,if_pos h]
        exact FiniteDesign.coefficient_square
      · simp [epr,h]
    _ = 1 := by
      simp only [Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true,
        Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      change (FiniteDesign.dim (δ e) : ℂ)*(FiniteDesign.dim (δ e) : ℂ)⁻¹=1
      exact mul_inv_cancel₀ FiniteDesign.dim_ne

def eprScale : ℂ := ∏ e,FiniteDesign.coefficient (δ e)

/-- Actual finite EPR contraction of independently selected local vectors.
This is the raw boundary amplitude, not a desired spin-sum definition. -/
def amplitude (G : CutGraph.Graph V E) (attach : B→V) (s : Sample G attach δ β)
    (x : ∀ b,β b) : ℂ :=
  eprScale (δ := δ) * ∑ k : ∀ e,δ e,
    ∏ v,FiniteDesign.vector (s v) (view G attach (diagonalConfig k x) v)

def boundaryOperator (G : CutGraph.Graph V E) (attach : B→V) (s : Sample G attach δ β) :
    CMatrix (∀ b,β b) (∀ b,β b) := raw (amplitude G attach s)

theorem boundary_positive (G : CutGraph.Graph V E) (attach : B→V) (s : Sample G attach δ β) :
    (boundaryOperator G attach s).PosSemidef := raw_positive _
end SixBirdsQGGR.Replica.NativeMoments
