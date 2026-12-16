import SixBirdsQGGR.Replica.Moments.Expansion

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Replica.NativeMoments
open FiniteDesign
universe u
variable {V E B : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype B] [DecidableEq B]
variable {δ : E→Type u} {β : B→Type u}
  [∀ e,Fintype (δ e)] [∀ e,DecidableEq (δ e)] [∀ e,Nonempty (δ e)]
  [∀ b,Fintype (β b)] [∀ b,DecidableEq (β b)] [∀ b,Nonempty (β b)]

def spinWeight (G : CutGraph.Graph V E) (attach : B→V) (A : Finset B) (σ : V→Bool) : ℂ :=
  (∏ e,if σ (G.source e)=σ (G.target e) then 1 else (dim (δ e) : ℂ)⁻¹)*
  (∏ b,if σ (attach b)=decide (b∈A) then 1 else (dim (β b) : ℂ)⁻¹)

def prefactor (G : CutGraph.Graph V E) (attach : B→V) : ℝ :=
  (∏ v,(dim (Local G attach δ β v)*(dim (Local G attach δ β v)+1))⁻¹)*
    ∏ b,(dim (β b))^2

theorem prefactor_positive (G : CutGraph.Graph V E) (attach : B→V) :
    0<prefactor (δ := δ) (β := β) G attach := by
  apply mul_pos
  · exact Finset.prod_pos (fun v _ => inv_pos.mpr (mul_pos dim_pos (by have := dim_pos (ι := Local G attach δ β v); linarith)))
  · exact Finset.prod_pos (fun b _ => sq_pos_of_pos dim_pos)

theorem prefactor_cast (G : CutGraph.Graph V E) (attach : B→V) :
    ((prefactor (δ := δ) (β := β) G attach : ℝ) : ℂ)=
      (∏ v,localCoefficient (δ := δ) (β := β) G attach v)*
        ∏ b,(dim (β b) : ℂ)^2 := by
  simp [prefactor,localCoefficient,Complex.ofReal_prod]

theorem grouped_replicas (G : CutGraph.Graph V E) (attach : B→V) (A : Finset B)
    (σ : V→Bool) (q : ∀ e,Quad (δ e)) (z : ∀ b,β b×β b) :
    (∏ v,localChoice (view G attach (replica1 q z) v) (view G attach (replica2 A q z) v)
      (view G attach (replica3 q z) v) (view G attach (replica4 A q z) v) (σ v))=
      (∏ e,edgeConstraint (σ (G.source e)) (σ (G.target e)) (q e))*
        ∏ b,outputConstraint (σ (attach b)) (decide (b∈A)) (z b) := by
  rw [vertex_to_ports,ports_group]
  congr 1
  apply Finset.prod_congr rfl
  intro b _
  by_cases hb : b∈A <;> simp [replica1,replica2,replica3,replica4,diagonalConfig,mix,outputConstraint,hb]

theorem replica_contraction (G : CutGraph.Graph V E) (attach : B→V) (A : Finset B) (σ : V→Bool) :
    scaleFourth (δ := δ)*
      (∑ z : ∀ b,β b×β b,∑ q : ∀ e,Quad (δ e),
        ∏ v,localChoice (view G attach (replica1 q z) v) (view G attach (replica2 A q z) v)
          (view G attach (replica3 q z) v) (view G attach (replica4 A q z) v) (σ v))=
      (∏ b,(dim (β b) : ℂ)^2)*spinWeight (δ := δ) (β := β) G attach A σ := by
  simp_rw [grouped_replicas]
  have hf : (∑ z : ∀ b,β b×β b,∑ q : ∀ e,Quad (δ e),
      (∏ e,edgeConstraint (σ (G.source e)) (σ (G.target e)) (q e))*
      ∏ b,outputConstraint (σ (attach b)) (decide (b∈A)) (z b))=
      (∑ q : ∀ e,Quad (δ e),∏ e,edgeConstraint (σ (G.source e)) (σ (G.target e)) (q e))*
      (∑ z : ∀ b,β b×β b,∏ b,outputConstraint (σ (attach b)) (decide (b∈A)) (z b)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [Finset.sum_mul]
  rw [hf,← Fintype.prod_sum,← Fintype.prod_sum]
  have hs : scaleFourth (δ := δ)=∏ e,((dim (δ e) : ℂ)⁻¹)^2 := epr_scale_fourth
  rw [hs]
  calc
    _ = (∏ e,((dim (δ e) : ℂ)⁻¹)^2*
        ∑ p : Quad (δ e),edgeConstraint (σ (G.source e)) (σ (G.target e)) p)*
        (∏ b,∑ p : β b×β b,outputConstraint (σ (attach b)) (decide (b∈A)) p) := by
      rw [Finset.prod_mul_distrib]
      ring
    _ = _ := by
      simp_rw [normalized_internal,physical_factored]
      rw [Finset.prod_mul_distrib]
      unfold spinWeight
      ring

/-- The native EPR amplitude and actual regional quantum readout yield the
spin sum after the actual local design average and all index contractions. -/
theorem native_numerator_spin (G : CutGraph.Graph V E) (attach : B→V) (A : Finset B) :
    mean G attach (fun s : Sample G attach δ β => numerator A (boundaryOperator G attach s))=
      (prefactor (δ := δ) (β := β) G attach : ℂ)*
        ∑ σ : V→Bool,spinWeight (δ := δ) (β := β) G attach A σ := by
  rw [averaged_expansion]
  calc
    _ = (∏ v,localCoefficient (δ := δ) (β := β) G attach v)*
      ∑ σ : V→Bool,scaleFourth (δ := δ)*
        (∑ z : ∀ b,β b×β b,∑ q : ∀ e,Quad (δ e),
          ∏ v,localChoice (view G attach (replica1 q z) v) (view G attach (replica2 A q z) v)
            (view G attach (replica3 q z) v) (view G attach (replica4 A q z) v) (σ v)) := by
      rw [← Finset.mul_sum]
      ring
    _ = _ := by
      simp_rw [replica_contraction]
      rw [← Finset.mul_sum,prefactor_cast]
      ring

theorem native_denominator_spin (G : CutGraph.Graph V E) (attach : B→V) :
    mean G attach (fun s : Sample G attach δ β => denominator (boundaryOperator G attach s))=
      (prefactor (δ := δ) (β := β) G attach : ℂ)*
        ∑ σ : V→Bool,spinWeight (δ := δ) (β := β) G attach ∅ σ := by
  simp_rw [← empty_region_denominator]
  exact native_numerator_spin G attach ∅
end SixBirdsQGGR.Replica.NativeMoments
