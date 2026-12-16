import SixBirdsQGGR.Replica.Moments.CapacityReturn
import SixBirdsQGGR.Replica.Moments.Source

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Replica.NativeMoments
universe u
variable {V E B : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype B] [DecidableEq B]
variable {δ : E→Type u} {β : B→Type u}
  [∀ e,Fintype (δ e)] [∀ e,DecidableEq (δ e)] [∀ e,Nonempty (δ e)]
  [∀ b,Fintype (β b)] [∀ b,DecidableEq (β b)] [∀ b,Nonempty (β b)]

theorem trace_boundary_real (G : CutGraph.Graph V E) (attach : B→V) (s : Sample G attach δ β) :
    (Matrix.trace (boundaryOperator G attach s)).im=0 := by
  have h := congrArg Complex.im (boundary_positive G attach s).isHermitian.trace_eq_sum_eigenvalues
  simpa [Complex.im_sum] using h

theorem denominator_real (G : CutGraph.Graph V E) (attach : B→V) (s : Sample G attach δ β) :
    (denominator (boundaryOperator G attach s)).re=
      (Matrix.trace (boundaryOperator G attach s)).re^2 := by
  rw [denominator,pow_two,Complex.mul_re,trace_boundary_real]
  ring

def numeratorMoment (G : CutGraph.Graph V E) (attach : B→V) (A : Finset B) : ℝ :=
  ∑ s : Sample G attach δ β,probability G attach s*(numerator A (boundaryOperator G attach s)).re

def denominatorMoment (G : CutGraph.Graph V E) (attach : B→V) : ℝ :=
  ∑ s : Sample G attach δ β,probability G attach s*(Matrix.trace (boundaryOperator G attach s)).re^2

theorem actual_real_moments (G : CutGraph.Graph V E) (attach : B→V) (A : Finset B) :
    numeratorMoment (δ := δ) (β := β) G attach A=
      prefactor (δ := δ) (β := β) G attach*nativePartition (δ := δ) (β := β) G attach A ∧
    denominatorMoment (δ := δ) (β := β) G attach=
      prefactor (δ := δ) (β := β) G attach*nativePartition (δ := δ) (β := β) G attach ∅ := by
  have h := actual_quantum_moments (δ := δ) (β := β) G attach A
  constructor
  · have hn := congrArg Complex.re h.1
    simpa [mean,numeratorMoment,Complex.re_sum,Complex.mul_re] using hn
  · have hd := congrArg Complex.re h.2
    simpa [mean,denominatorMoment,Complex.re_sum,Complex.mul_re,denominator_real] using hd

theorem averaged_denominator_positive (G : CutGraph.Graph V E) (attach : B→V) :
    0<denominatorMoment (δ := δ) (β := β) G attach := by
  rw [(actual_real_moments G attach ∅).2]
  exact mul_pos (prefactor_positive G attach) (native_partition_positive G attach ∅)
end SixBirdsQGGR.Replica.NativeMoments
