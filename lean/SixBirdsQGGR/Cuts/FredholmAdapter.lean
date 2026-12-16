import SixBirdsQGGR.Cuts.OperatorBridge
import SixBirdsQGGR.Cuts.Fredholm

noncomputable section
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace SixBirdsQGGR.ModularCut

/-- The already-proved field-linear Fredholm law applied to every column of
the *same* unknown B. Zero dimensions are included. -/
theorem matrix_feasible_iff {k : Type*} [Field k] {m n p : ℕ}
    (Y : Matrix (Fin m) (Fin n) k) (M : Matrix (Fin m) (Fin p) k) :
    (∃ B : Matrix (Fin n) (Fin p) k, Y*B=M) ↔
      ∀ w, Y.transpose.mulVec w=0 → ∀ j, w ⬝ᵥ (fun a => M a j)=0 := by
  constructor
  · rintro ⟨B,hB⟩ w hw j
    apply Linear.dual_vanishes_on_solution Y _ w hw (fun e => B e j)
    ext a
    exact congrFun (congrFun hB a) j
  · intro h
    have hc : ∀ j, ∃ b, Y.mulVec b=fun a => M a j := fun j =>
      (Linear.fredholm Y _).mpr (fun w hw => h w hw j)
    choose b hb using hc
    refine ⟨fun e j => b j e,?_⟩
    ext a j
    exact congrFun (hb j) a

theorem dual_excludes_all_capacity_matrices {A E T : Type*}
    [Fintype A] [Fintype E] [Fintype T]
    (Y : Matrix A E ℝ) (M : Matrix A T ℝ) (w : A → ℝ)
    (hY : Y.transpose.mulVec w=0) (hM : M.transpose.mulVec w≠0) :
    ¬∃ B : Matrix E T ℝ, Y*B=M := by
  rintro ⟨B,hB⟩
  apply hM
  rw [← hB,Matrix.transpose_mul,← Matrix.mulVec_mulVec,hY,Matrix.mulVec_zero]

variable {A E T V : Type*} [Fintype A] [Fintype E] [Fintype T] [DecidableEq T]
  [Fintype V] [DecidableEq V]
variable {ι : A → Type*} [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]

/-- A dual row excludes every capacity map from the original entropy/cut match,
not merely from an unattached matrix equation. -/
theorem dual_excludes_all_matches (G : CutGraph.Graph V E) (boundary : Finset V)
    (region : A → Finset V) (active : ∀ a, CutGraph.Cut boundary (region a))
    (c : E → ℝ)
    (hc : ∀ a, c ∈ FiniteCuts.rowChamber (CutGraph.incidence G boundary (region a)) (active a))
    (σ : ∀ a, Density (ι a)) (hσ : ∀ a, (σ a).matrix.PosDef)
    (R : ∀ a, (T → ℝ) →L[ℝ] EntropyVariation.SelfAdjointMatrix (ι a))
    (hR : ∀ a v, Matrix.trace (R a v : CMatrix (ι a) (ι a))=0)
    (w : A → ℝ)
    (hY : (cutMatrix G boundary region active).transpose.mulVec w=0)
    (hM : (modularMatrix σ R).transpose.mulVec w≠0) :
    ¬∃ B : (T → ℝ) →L[ℝ] (E → ℝ), ∀ a v,
      deriv (entropyAlong (σ a) (R a) v) 0=
        deriv (fun t : ℝ => CutGraph.minCut G boundary (region a) (c+t • B v)) 0 := by
  rintro ⟨B,hB⟩
  apply dual_excludes_all_capacity_matrices _ _ w hY hM
  exact ⟨capacityCoordinates B,
    ((compatibility_iff G boundary region active c hc σ hσ R hR B).mp hB).symm⟩

end SixBirdsQGGR.ModularCut
