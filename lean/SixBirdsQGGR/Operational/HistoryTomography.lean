import SixBirdsQGGR.Operational.HistoryCanonical
import SixBirdsQGGR.Operational.HistoryPreparationControls

/-! Native three-protocol inversion and its discriminating controls. Positivity
of this finite table is deliberately distinct from the all-word event cone. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsQGGR.Operational.History.Wiring
open Process

theorem tomography_inverse (s : Data) (hn : History.Normalized s) :
    s.1 0 = zReadout s ∧ s.1 1 = 1-zReadout s ∧
    s.2.re = xReadout s-1/2 ∧
    s.2.im = xReadout s+1/2-2*contextReadout s := by
  have hm : mass s = 1 := hn
  simp only [z_readout,x_readout,context_readout,hm]
  dsimp [mass] at hm
  constructor
  · trivial
  constructor
  · linarith
  constructor <;> ring

theorem tomography_faithful (s t : Data) (hs : History.Normalized s)
    (ht : History.Normalized t) (hz : zReadout s=zReadout t)
    (hx : xReadout s=xReadout t) (hc : contextReadout s=contextReadout t) : s=t := by
  obtain ⟨sz,sw,sx,sy⟩ := tomography_inverse s hs
  obtain ⟨tz,tw,tx,ty⟩ := tomography_inverse t ht
  apply Prod.ext
  · funext i
    fin_cases i
    · exact sz.trans (hz.trans tz.symm)
    · change s.1 1=t.1 1
      rw [sw,tw,hz]
  · apply Complex.ext
    · rw [sx,tx,hx]
    · rw [sy,ty,hx,hc]

def blochX (s : Data) : ℝ := 2*s.2.re
def blochY (s : Data) : ℝ := -2*s.2.im
def blochZ (s : Data) : ℝ := s.1 0-s.1 1

theorem canonical_bloch_readouts (s : Data) (hn : History.Normalized s) :
    zReadout s = 1/2+blochZ s/2 ∧
    xReadout s = 1/2+blochX s/2 ∧
    contextReadout s = 1/2+(blochX s+blochY s)/4 := by
  have hm : mass s=1 := hn
  simp only [z_readout,x_readout,context_readout,blochX,blochY,blochZ,hm]
  dsimp [mass] at hm
  constructor
  · linarith
  constructor <;> ring

def canonicalJacobian : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0,0,1/2; 1/2,0,0; 1/4,1/4,0]

theorem canonical_jacobian_det : canonicalJacobian.det = 1/16 := by
  norm_num [canonicalJacobian,Matrix.det_fin_three,Matrix.cons_val_two]

theorem imaginary_identity_agree :
    zReadout (ray Complex.I) = zReadout (ray (-Complex.I)) ∧
    xReadout (ray Complex.I) = xReadout (ray (-Complex.I)) := by
  norm_num [z_readout,x_readout,ray,mass,Complex.normSq_apply,
    Complex.div_re,Complex.div_im]

theorem imaginary_context_separates :
    contextReadout (ray (-Complex.I)) = 3/4 ∧
    contextReadout (ray Complex.I) = 1/4 := by
  norm_num [context_readout,ray,mass,Complex.normSq_apply,
    Complex.div_re,Complex.div_im]

theorem ray_valid (z : ℂ) : Positive (ray z) ∧ History.Normalized (ray z) := by
  obtain ⟨p,hp⟩ := ray_limit_preparation z
  rw [← hp]
  exact ⟨evaluate_limit_positive p,evaluate_limit_normalized p⟩

theorem identity_readouts_not_faithful :
    ¬ (∀ s t : Data, Positive s → Positive t → History.Normalized s →
      History.Normalized t → zReadout s=zReadout t → xReadout s=xReadout t → s=t) := by
  intro h
  exact imaginary_rays_distinct (h _ _ (ray_valid _).1 (ray_valid _).1
    (ray_valid _).2 (ray_valid _).2 imaginary_identity_agree.1 imaginary_identity_agree.2)

end SixBirdsQGGR.Operational.History.Wiring
