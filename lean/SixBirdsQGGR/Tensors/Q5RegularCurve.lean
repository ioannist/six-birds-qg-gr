import SixBirdsQGGR.Tensors.Q5Readouts

/-! The declared rational curve has a proved positive support on |t|<1.
Actual physical first laws hold throughout this open interval. This includes
the experiment's smaller interval and requires no interval oracle. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Filter Topology
namespace SixBirdsQGGR.Q5.Curve

theorem amplitude_pos_unit (e i : Fin 3) (t : ℝ) (ht : |t|<1) : 0 < amplitude e t i := by
  obtain ⟨hl,hr⟩ := abs_lt.mp ht
  have hsq : t^2<1 := by
    have hm := mul_pos (sub_pos.mpr hr) (show 0<1+t by linarith)
    nlinarith
  fin_cases i
  · change 0 < amplitude e t 0
    have he : amplitude e t 0=
        (initial e 0*(1-(rate e*t)^2)-2*initial e 1*(rate e*t))/(1+(rate e*t)^2) := by
      simp [amplitude,circleCos,circleSin]
      ring
    rw [he]
    apply div_pos _ (denominator_pos _)
    fin_cases e <;> norm_num [initial,rate,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons] <;> nlinarith
  · change 0 < amplitude e t 1
    have he : amplitude e t 1=
        (2*initial e 0*(rate e*t)+initial e 1*(1-(rate e*t)^2))/(1+(rate e*t)^2) := by
      simp [amplitude,circleCos,circleSin]
      ring
    rw [he]
    apply div_pos _ (denominator_pos _)
    fin_cases e <;> norm_num [initial,rate,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons] <;> nlinarith
  · change 0 < initial e 2
    exact initial_pos e 2

theorem state_posDef_unit (t : ℝ) (ht : |t|<1) (e : Fin 3) : (state t e).matrix.PosDef :=
  Matrix.posDef_diagonal_iff.mpr (fun i => Complex.zero_lt_real.mpr (sq_pos_of_pos (amplitude_pos_unit e i t ht)))

theorem amplitude_differentiableAt (e i : Fin 3) (t : ℝ) : DifferentiableAt ℝ (fun s => amplitude e s i) t := by
  fin_cases i
  · change DifferentiableAt ℝ (fun s => initial e 0*circleCos (rate e*s)-initial e 1*circleSin (rate e*s)) t
    unfold circleCos circleSin
    fun_prop (disch := positivity)
  · change DifferentiableAt ℝ (fun s => initial e 0*circleSin (rate e*s)+initial e 1*circleCos (rate e*s)) t
    unfold circleCos circleSin
    fun_prop (disch := positivity)
  · change DifferentiableAt ℝ (fun _ => initial e 2) t
    exact differentiableAt_const _

theorem probability_differentiableAt (e i : Fin 3) (t : ℝ) : DifferentiableAt ℝ (fun s => probability e s i) t :=
  (amplitude_differentiableAt e i t).pow 2

def probabilitySlope (e : Fin 3) (t : ℝ) (i : Fin 3) : ℝ := deriv (fun s => probability e s i) t
def entropySlopeAt (t : ℝ) (e : Fin 3) : ℝ := -∑ i, probabilitySlope e t i*Real.log (probability e t i)

theorem probabilitySlope_sum (e : Fin 3) (t : ℝ) : ∑ i, probabilitySlope e t i=0 := by
  have hd : HasDerivAt (fun s => ∑ i, probability e s i) (∑ i, probabilitySlope e t i) t :=
    HasDerivAt.fun_sum (fun i _ => (probability_differentiableAt e i t).hasDerivAt)
  have hc : HasDerivAt (fun s => ∑ i, probability e s i) 0 t := by
    apply (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (amplitude_norm e)
  exact hd.unique hc

theorem entropy_hasDerivAt_unit (e : Fin 3) (t : ℝ) (ht : |t|<1) :
    HasDerivAt (fun s => vonNeumannEntropy (state s e).matrix) (entropySlopeAt t e) t := by
  have hd : HasDerivAt (fun s => ∑ i, Real.negMulLog (probability e s i))
      (∑ i, (-Real.log (probability e t i)-1)*probabilitySlope e t i) t := by
    apply HasDerivAt.fun_sum
    intro i _
    have hp : probability e t i≠0 := pow_ne_zero _ (ne_of_gt (amplitude_pos_unit e i t ht))
    exact (Real.hasDerivAt_negMulLog hp).comp t (probability_differentiableAt e i t).hasDerivAt
  have he : (∑ i, (-Real.log (probability e t i)-1)*probabilitySlope e t i)=entropySlopeAt t e := by
    simp only [sub_mul,neg_mul,one_mul,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
      probabilitySlope_sum,sub_zero,entropySlopeAt,mul_comm]
  rw [he] at hd
  convert hd using 1
  funext s
  rw [state,vonNeumannEntropy_diagonal]
  simp [Real.negMulLog,Finset.sum_neg_distrib]

theorem entropySlopeAt_zero (e : Fin 3) : entropySlopeAt 0 e=entropySlope e := by
  unfold entropySlopeAt entropySlope
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hd : probabilitySlope e 0 i=probabilityDot e i := (probability_hasDerivAt_zero e i).deriv
  rw [hd]
  simp only [probability,amplitude_zero]

theorem network_firstLaw_unit (t : ℝ) (ht : |t|<1) :
    HasDerivAt (fun s => vonNeumannEntropy (networkState s).marginalRight.matrix)
      (∑ e, entropySlopeAt t e) t := by
  have hs : HasDerivAt (fun s => ∑ e, vonNeumannEntropy (state s e).matrix)
      (∑ e, entropySlopeAt t e) t := HasDerivAt.fun_sum (fun e _ => entropy_hasDerivAt_unit e t ht)
  apply hs.congr_of_eventuallyEq
  have ho : IsOpen {s : ℝ | |s|<1} := isOpen_lt continuous_abs continuous_const
  filter_upwards [ho.mem_nhds ht] with s hs
  exact bridge_entropy (bond s) (state s) (state_gram s) (state_posDef_unit s hs)

end SixBirdsQGGR.Q5.Curve

namespace SixBirdsQGGR.Q5

theorem l0_entropy_hasDerivAt_unit (t : ℝ) (ht : |t|<1) :
    HasDerivAt (fun s => vonNeumannEntropy (regionalState regionL0 s).marginalRight.matrix)
      (Curve.entropySlopeAt t 0) t := by
  apply (Curve.entropy_hasDerivAt_unit 0 t ht).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall l0_entropy

theorem l01_entropy_hasDerivAt_unit (t : ℝ) (ht : |t|<1) :
    HasDerivAt (fun s => vonNeumannEntropy (regionalState regionL01 s).marginalRight.matrix)
      (Curve.entropySlopeAt t 0+Curve.entropySlopeAt t 1) t := by
  apply ((Curve.entropy_hasDerivAt_unit 0 t ht).add (Curve.entropy_hasDerivAt_unit 1 t ht)).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall l01_entropy

theorem l0r0_entropy_hasDerivAt_unit (t : ℝ) (ht : |t|<1) :
    HasDerivAt (fun s => vonNeumannEntropy (regionalState regionL0R0 s).marginalRight.matrix)
      (Curve.entropySlopeAt t 0) t := by
  apply (Curve.entropy_hasDerivAt_unit 0 t ht).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall l0r0_entropy

end SixBirdsQGGR.Q5
