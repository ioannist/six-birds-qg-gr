import Lean.Util.CollectAxioms
import SixBirdsQGGR.Literature.StationaryWickOrbitReturn
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import SixBirdsQGGR.Literature.SourceModeFockIsometry

/-! Actual canonical source vertex/orbit return. Frozen source packet P6263. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open Set MeasureTheory
open scoped BigOperators Topology InnerProductSpace
namespace SixBirdsQGGR.Literature.CanonicalMomentumOrbit
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.CompleteStationaryExchange
open SixBirdsQGGR.Literature.StationaryExternalLegReturn
open SixBirdsQGGR.Literature.StationaryWickOrbitReturn

inductive VertexKind | mass | momentum deriving DecidableEq, Fintype
inductive CovarianceConvention | literal | hamiltonian deriving DecidableEq, Fintype
inductive TimeOrder | future | past deriving DecidableEq, Fintype
inductive EdgeOrientation | incomingFirst | outgoingFirst deriving DecidableEq, Fintype

def conventionSign : CovarianceConvention → ℝ | .literal => 1 | .hamiltonian => -1
def orderSign : TimeOrder → ℝ | .future => 1 | .past => -1
def externalField : EdgeOrientation → Field | .incomingFirst => .phi | .outgoingFirst => .dagger
def fieldSign (f : Field) : ℝ := signValue (fieldFrequency f)
private theorem opposite_phi_value : opposite Field.phi=Field.dagger := rfl
private theorem opposite_dagger_value : opposite Field.dagger=Field.phi := rfl
private theorem field_sign_phi_value : fieldSign Field.phi= -1 := rfl
private theorem field_sign_dagger_value : fieldSign Field.dagger=1 := rfl

private theorem momentum_symbol_value (gamma L : ℝ) (xi : Kernel.E) :
    Momentum.momentumSymbol gamma L xi=
      (-Complex.I/((2*Kernel.massiveFrequency gamma xi:ℝ):ℂ))*
        ((((2*Kernel.massiveFrequency gamma xi/gamma-1:ℝ):ℂ)^2)*
          Momentum.H L (Kernel.massiveFrequency gamma xi-gamma)+
         (((2*Kernel.massiveFrequency gamma xi/gamma+1:ℝ):ℂ)^2)*
          Momentum.H L (Kernel.massiveFrequency gamma xi+gamma)) := rfl

private theorem density_value (u v : Kernel.H) (xi : Kernel.E) :
    Uniform.density u v xi=⟪Kernel.fourier v xi,Kernel.fourier u xi⟫_ℂ := rfl

private theorem contact_value (gamma L : ℝ) :
    Momentum.contact gamma L=((4*L/gamma^2:ℝ):ℂ) := rfl

private theorem source_line_value {G M R gamma L : ℝ} (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hg : 0 < gamma) (hL : 0 ≤ L)
    (i j : Fin 4) :
    Momentum.sourceMomentumLine centers hG hM hR hg hL i j=
      Momentum.momentumLine gamma L hg hL
        (Source.vertex centers hG hM hR i) (Source.vertex centers hG hM hR j) := rfl

def massCoefficient (gamma : ℝ) : ℂ := ((gamma^2/2:ℝ):ℂ)

/-- Actual supplied Eq28 phase and its derivative, field type retained. -/
def stationaryPhase (gamma : ℝ) (f : Field) (t : ℝ) : ℂ :=
  Momentum.phase (fieldSign f*gamma) t
def externalDerivative (gamma : ℝ) (f : Field) : ℂ :=
  (fieldSign f:ℂ)*Complex.I*(gamma:ℂ)

theorem stationary_phase_derivative (gamma : ℝ) (f : Field) (t : ℝ) :
    HasDerivAt (stationaryPhase gamma f)
      (externalDerivative gamma f*stationaryPhase gamma f t) t := by
  convert Momentum.hasDerivAt_phase (fieldSign f*gamma) t using 1 <;>
    simp only [stationaryPhase,externalDerivative,Complex.ofReal_mul] <;> ring

theorem stationary_pair_phase (gamma : ℝ) (f : Field) (t s : ℝ) :
    stationaryPhase gamma f t*stationaryPhase gamma (opposite f) s=
      stationaryPhase gamma f (t-s) := by
  unfold stationaryPhase Momentum.phase
  rw [← Complex.exp_add]
  cases f <;> simp only [opposite_phi_value,opposite_dagger_value,field_sign_phi_value,field_sign_dagger_value]
  all_goals congr 1 <;> push_cast <;> ring

def covariancePrefactor (c : CovarianceConvention) (e : ℝ) : ℂ :=
  -(conventionSign c:ℂ)*Complex.I/(2*(e:ℂ))
def internalFirstDerivative (c : CovarianceConvention) (o : TimeOrder) (e : ℝ) : ℂ :=
  (conventionSign c:ℂ)*Complex.I*(e:ℂ)*(orderSign o:ℂ)
def greenBranch (c : CovarianceConvention) (o : TimeOrder) (e t : ℝ) : ℂ :=
  covariancePrefactor c e*Momentum.phase (conventionSign c*e*orderSign o) t

theorem green_branch_derivative (c : CovarianceConvention) (o : TimeOrder) (e t : ℝ) :
    HasDerivAt (greenBranch c o e)
      (internalFirstDerivative c o e*greenBranch c o e t) t := by
  convert (Momentum.hasDerivAt_phase (conventionSign c*e*orderSign o) t).const_mul
    (covariancePrefactor c e) using 1 <;>
    simp only [greenBranch,internalFirstDerivative,Complex.ofReal_mul] <;> ring

/-- Both normalized D branches have UNIT derivative jump. Physical
D_H=i*C_H; its conversion back to C_H is kept separate below. -/
theorem canonical_derivative_jump (c : CovarianceConvention) {e : ℝ} (he : 0 < e) :
    internalFirstDerivative c .future e*greenBranch c .future e 0 -
      internalFirstDerivative c .past e*greenBranch c .past e 0 = 1 := by
  have heC : (e:ℂ) ≠ 0 := by exact_mod_cast he.ne'
  cases c <;>
    simp (config := {congrConsts := false}) [internalFirstDerivative,greenBranch,
      covariancePrefactor,conventionSign,orderSign,Momentum.phase]
  all_goals field_simp [heC] <;> ring_nf <;> simp [Complex.I_sq]

theorem canonical_double_derivative (c : CovarianceConvention) (o : TimeOrder) (e : ℝ) :
    internalFirstDerivative c o e*(-internalFirstDerivative c o e)=(e:ℂ)^2 := by
  cases c <;> cases o <;>
    simp (config := {congrConsts := false}) [internalFirstDerivative,conventionSign,orderSign]
  all_goals ring_nf <;> simp [Complex.I_sq]

/-- The actual local Eq44 choice: -a*phi†phi or pi*pi†. The latter
multiplies the differentiated external leg by the INSIDE-time-order
derivative of its remaining internal field. -/
def localVertex (kind : VertexKind) (gamma : ℝ) (f : Field) (d : ℂ) : ℂ :=
  match kind with
  | .mass => -massCoefficient gamma
  | .momentum => externalDerivative gamma f*d

def localPairCoefficient (c : CovarianceConvention) (r : EdgeOrientation) (o : TimeOrder)
    (kl kr : VertexKind) (gamma e : ℝ) : ℂ :=
  localVertex kl gamma (externalField r) (internalFirstDerivative c o e)*
    localVertex kr gamma (opposite (externalField r)) (-internalFirstDerivative c o e) /
      massCoefficient gamma^2

/-- Canonical ordered source point kernel at fixed spatial frequency.
The actual relative time is sign(order)*u; both time orders are included. -/
def orderedPoint (c : CovarianceConvention) (r : EdgeOrientation) (o : TimeOrder)
    (kl kr : VertexKind) (gamma e u : ℝ) : ℂ :=
  localPairCoefficient c r o kl kr gamma e*
    stationaryPhase gamma (externalField r) (orderSign o*u)*
    greenBranch c o e (orderSign o*u)

def orderedFrequency (c : CovarianceConvention) (r : EdgeOrientation) (o : TimeOrder)
    (gamma e : ℝ) : ℝ := conventionSign c*e+fieldSign (externalField r)*gamma*orderSign o

theorem ordered_point_phase (c : CovarianceConvention) (r : EdgeOrientation) (o : TimeOrder)
    (kl kr : VertexKind) (gamma e u : ℝ) :
    orderedPoint c r o kl kr gamma e u =
      (localPairCoefficient c r o kl kr gamma e*covariancePrefactor c e)*
        Momentum.phase (orderedFrequency c r o gamma e) u := by
  have hp : stationaryPhase gamma (externalField r) (orderSign o*u)*
      Momentum.phase (conventionSign c*e*orderSign o) (orderSign o*u)=
      Momentum.phase (orderedFrequency c r o gamma e) u := by
    unfold stationaryPhase Momentum.phase orderedFrequency
    rw [← Complex.exp_add]
    cases o <;> simp only [orderSign]
    all_goals congr 1 <;> push_cast <;> ring
  calc
    _ = (localPairCoefficient c r o kl kr gamma e*covariancePrefactor c e)*
        (stationaryPhase gamma (externalField r) (orderSign o*u)*
          Momentum.phase (conventionSign c*e*orderSign o) (orderSign o*u)) := by
      unfold orderedPoint greenBranch
      ring
    _ = _ := by rw [hp]

def orderedTriangle (c : CovarianceConvention) (r : EdgeOrientation) (o : TimeOrder)
    (kl kr : VertexKind) (gamma e L : ℝ) : ℂ :=
  ∫ t in (0:ℝ)..L, ∫ s in (0:ℝ)..t, orderedPoint c r o kl kr gamma e (t-s)

theorem ordered_point_continuous (c : CovarianceConvention) (r : EdgeOrientation) (o : TimeOrder)
    (kl kr : VertexKind) (gamma e : ℝ) :
    Continuous (orderedPoint c r o kl kr gamma e) := by
  unfold orderedPoint stationaryPhase greenBranch Momentum.phase
  fun_prop

theorem ordered_triangle_return (c : CovarianceConvention) (r : EdgeOrientation) (o : TimeOrder)
    (kl kr : VertexKind) (gamma e L : ℝ) :
    orderedTriangle c r o kl kr gamma e L =
      (localPairCoefficient c r o kl kr gamma e*covariancePrefactor c e)*
        Momentum.H L (orderedFrequency c r o gamma e) := by
  unfold orderedTriangle
  simp_rw [ordered_point_phase,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left]
  simp only [sub_self,sub_zero]
  congr 1
  exact Momentum.primitive_triangle (Momentum.phase _) (Momentum.continuous_phase _) L

def assignedSymbol (c : CovarianceConvention) (r : EdgeOrientation) (k : VertexKind × VertexKind)
    (gamma L : ℝ) (xi : Kernel.E) : ℂ :=
  ∑ o : TimeOrder,orderedTriangle c r o k.1 k.2 gamma (Kernel.massiveFrequency gamma xi) L

def completedLocalSymbol (c : CovarianceConvention) (r : EdgeOrientation)
    (gamma L : ℝ) (xi : Kernel.E) : ℂ :=
  ∑ k : VertexKind × VertexKind,assignedSymbol c r k gamma L xi

/-- Generic square-to-orders law. The two continuous half-kernels may
have DIFFERENT values at zero (mixed derivative jumps are allowed).
The diagonal is assigned once and has Lebesgue measure zero. -/
theorem square_two_orders {L : ℝ} (hL : 0 ≤ L) (f g : ℝ → ℂ)
    (hf : Continuous f) (hg : Continuous g) :
    (∫ t in (0:ℝ)..L,∫ s in (0:ℝ)..L,if s ≤ t then f (t-s) else g (s-t))=
      (∫ t in (0:ℝ)..L,∫ s in (0:ℝ)..t,f (t-s))+
      (∫ t in (0:ℝ)..L,∫ s in (0:ℝ)..t,g (t-s)) := by
  let F : ℝ → ℂ := fun t =>∫ s in (0:ℝ)..t,f s
  let G : ℝ → ℂ := fun t =>∫ s in (0:ℝ)..t,g s
  have hF : Continuous F := (intervalIntegral.differentiable_integral_of_continuous hf).continuous
  have hG : Continuous G := (intervalIntegral.differentiable_integral_of_continuous hg).continuous
  have hinner (t : ℝ) (ht : t ∈ Icc (0:ℝ) L) :
      (∫ s in (0:ℝ)..L,if s ≤ t then f (t-s) else g (s-t))=F t+G (L-t) := by
    have hl : IntervalIntegrable (fun s : ℝ =>if s ≤ t then f (t-s) else g (s-t)) volume 0 t := by
      apply ((hf.comp ((continuous_const : Continuous (fun _ : ℝ => t)).sub continuous_id)).intervalIntegrable 0 t).congr
      intro s hs
      rw [uIoc_of_le ht.1] at hs
      simp [hs.2]
    have hr : IntervalIntegrable (fun s : ℝ =>if s ≤ t then f (t-s) else g (s-t)) volume t L := by
      apply ((hg.comp (continuous_id.sub (continuous_const : Continuous (fun _ : ℝ => t)))).intervalIntegrable t L).congr
      intro s hs
      rw [uIoc_of_le ht.2] at hs
      simp [not_le.mpr hs.1]
    rw [← intervalIntegral.integral_add_adjacent_intervals hl hr]
    have el : (∫ s in (0:ℝ)..t,if s ≤ t then f (t-s) else g (s-t))=
        ∫ s in (0:ℝ)..t,f (t-s) := by
      apply intervalIntegral.integral_congr_ae
      exact ae_of_all _ fun s hs => by rw [uIoc_of_le ht.1] at hs; simp [hs.2]
    have er : (∫ s in t..L,if s ≤ t then f (t-s) else g (s-t))=
        ∫ s in t..L,g (s-t) := by
      apply intervalIntegral.integral_congr_ae
      exact ae_of_all _ fun s hs => by rw [uIoc_of_le ht.2] at hs; simp [not_le.mpr hs.1]
    rw [el,er,intervalIntegral.integral_comp_sub_left,
      intervalIntegral.integral_comp_sub_right]
    simp only [sub_self,sub_zero,F,G]
  have ho : (∫ t in (0:ℝ)..L,∫ s in (0:ℝ)..L,
      if s ≤ t then f (t-s) else g (s-t))=∫ t in (0:ℝ)..L,F t+G (L-t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hL] at ht
    exact hinner t ht
  have hiG : IntervalIntegrable (fun t : ℝ =>G (L-t)) volume 0 L :=
    ((hG.comp ((continuous_const : Continuous (fun _ : ℝ => L)).sub continuous_id)).intervalIntegrable 0 L)
  rw [ho,intervalIntegral.integral_add (hF.intervalIntegrable 0 L) hiG]
  rw [intervalIntegral.integral_comp_sub_left]
  simp only [sub_self,sub_zero,F,G]
  simp_rw [intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]

theorem actual_ordered_square_return {L : ℝ} (hL : 0 ≤ L)
    (c : CovarianceConvention) (r : EdgeOrientation) (k : VertexKind × VertexKind)
    (gamma : ℝ) (xi : Kernel.E) :
    (∫ t in (0:ℝ)..L,∫ s in (0:ℝ)..L,
      if s ≤ t then orderedPoint c r .future k.1 k.2 gamma
        (Kernel.massiveFrequency gamma xi) (t-s)
      else orderedPoint c r .past k.1 k.2 gamma
        (Kernel.massiveFrequency gamma xi) (s-t))=
      assignedSymbol c r k gamma L xi := by
  rw [square_two_orders hL _ _ (ordered_point_continuous _ _ _ _ _ _ _)
    (ordered_point_continuous _ _ _ _ _ _ _)]
  unfold assignedSymbol orderedTriangle
  have h : (Finset.univ : Finset TimeOrder)={.future,.past} := by decide
  rw [h]
  simp

theorem kind_count : Fintype.card VertexKind=2 := by decide
theorem all_vertex_choice_count : Fintype.card (Vertex → VertexKind)=16 := by
  rw [Fintype.card_fun,kind_count]
  have hv : Fintype.card Vertex=4 := by decide
  rw [hv]
  norm_num

end SixBirdsQGGR.Literature.CanonicalMomentumOrbit
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open Set MeasureTheory
open scoped BigOperators Topology InnerProductSpace
namespace SixBirdsQGGR.Literature.CanonicalMomentumOrbit
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.CompleteStationaryExchange
open SixBirdsQGGR.Literature.StationaryExternalLegReturn

lemma sum_kind (f : VertexKind → ℂ) :
    (∑ k,f k)=f .mass+f .momentum := by
  have h : (Finset.univ : Finset VertexKind)={.mass,.momentum} := by decide
  rw [h]
  simp

lemma sum_order (f : TimeOrder → ℂ) :
    (∑ o,f o)=f .future+f .past := by
  have h : (Finset.univ : Finset TimeOrder)={.future,.past} := by decide
  rw [h]
  simp

/-- Sum of the independently differentiated local Eq44 factors. No H,
symbol, or integrated answer occurs in this elementary identity. -/
theorem local_four_choice_sum {gamma : ℝ} (hg : 0 < gamma)
    (c : CovarianceConvention) (r : EdgeOrientation) (o : TimeOrder) (e : ℝ) :
    (∑ k : VertexKind × VertexKind,localPairCoefficient c r o k.1 k.2 gamma e)=
      (1+(fieldSign (externalField r):ℂ)*
        (2*(conventionSign c:ℂ)*(orderSign o:ℂ)*(e:ℂ)/(gamma:ℂ)))^2 := by
  have hn : (gamma:ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  rw [Fintype.sum_prod_type]
  simp_rw [sum_kind]
  cases c <;> cases r <;> cases o <;>
    simp only [localPairCoefficient,localVertex,massCoefficient,externalDerivative,
      internalFirstDerivative,externalField,field_sign_phi_value,field_sign_dagger_value,
      opposite_phi_value,opposite_dagger_value,conventionSign,orderSign]
  all_goals push_cast
  all_goals field_simp [hn]
  all_goals ring_nf <;> simp [Complex.I_sq]
  all_goals ring

theorem complete_local_ordered_return {gamma : ℝ} (hg : 0 < gamma)
    (c : CovarianceConvention) (r : EdgeOrientation) (o : TimeOrder) (e L : ℝ) :
    (∑ k : VertexKind × VertexKind,orderedTriangle c r o k.1 k.2 gamma e L)=
      covariancePrefactor c e *
        (1+(fieldSign (externalField r):ℂ)*
          (2*(conventionSign c:ℂ)*(orderSign o:ℂ)*(e:ℂ)/(gamma:ℂ)))^2 *
        Momentum.H L (orderedFrequency c r o gamma e) := by
  simp_rw [ordered_triangle_return]
  rw [← Finset.sum_mul,← Finset.sum_mul,local_four_choice_sum hg]
  ring

/-- The actual four canonical local choices and both time orders return to
the accepted analytic symbol. This is the source-to-symbol hinge. -/
theorem literal_local_symbol_return {gamma : ℝ} (hg : 0 < gamma)
    (L : ℝ) (xi : Kernel.E) :
    completedLocalSymbol .literal .incomingFirst gamma L xi=
      Momentum.momentumSymbol gamma L xi := by
  unfold completedLocalSymbol assignedSymbol
  rw [Finset.sum_comm]
  simp_rw [complete_local_ordered_return hg]
  rw [sum_order]
  simp only [covariancePrefactor,conventionSign,externalField,
    field_sign_phi_value,field_sign_dagger_value,orderSign,orderedFrequency,momentum_symbol_value]
  push_cast
  ring

/-- Reflection reverses the time-order tag AND the external charge.
Derivative factors are reflected together with the external phase. -/
theorem outgoing_local_symbol_return {gamma : ℝ} (hg : 0 < gamma)
    (c : CovarianceConvention) (L : ℝ) (xi : Kernel.E) :
    completedLocalSymbol c .outgoingFirst gamma L xi=
      completedLocalSymbol c .incomingFirst gamma L xi := by
  unfold completedLocalSymbol assignedSymbol
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  simp_rw [complete_local_ordered_return hg]
  rw [sum_order,sum_order]
  cases c <;>
    simp only [covariancePrefactor,conventionSign,externalField,
      field_sign_phi_value,field_sign_dagger_value,orderSign,orderedFrequency]
  all_goals simp only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul,one_mul,
    mul_one,mul_neg_one,neg_neg]
  all_goals ring

lemma interval_conj (f : ℝ → ℂ) (a b : ℝ) :
    (∫ t in a..b,star (f t))=star (∫ t in a..b,f t) := by
  simp only [intervalIntegral,Complex.star_def,map_sub]
  rw [integral_conj,integral_conj]

lemma phase_conj (b t : ℝ) : star (Momentum.phase b t)=Momentum.phase (-b) t := by
  simp only [Momentum.phase,Complex.star_def,← Complex.exp_conj,map_mul,
    Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
  congr 1
  ring

lemma H_conj (L b : ℝ) : star (Momentum.H L b)=Momentum.H L (-b) := by
  rw [Momentum.H,← interval_conj]
  apply intervalIntegral.integral_congr
  intro t ht
  simpa only [star_mul,star_sub,show ∀ r : ℝ,star (r:ℂ)=(r:ℂ) from fun r => Complex.conj_ofReal r,phase_conj,mul_comm]

/-- Derived from the Hamiltonian ordered local data. Pointwise Green
conjugation alone would give the wrong mixed-derivative rule. -/
theorem hamiltonian_local_symbol_return {gamma : ℝ} (hg : 0 < gamma)
    (L : ℝ) (xi : Kernel.E) :
    completedLocalSymbol .hamiltonian .incomingFirst gamma L xi=
      star (Momentum.momentumSymbol gamma L xi) := by
  unfold completedLocalSymbol assignedSymbol
  rw [Finset.sum_comm]
  simp_rw [complete_local_ordered_return hg]
  rw [sum_order]
  simp only [covariancePrefactor,conventionSign,externalField,
    field_sign_phi_value,field_sign_dagger_value,orderSign,orderedFrequency,momentum_symbol_value,
    Complex.star_def,map_mul,map_add,map_pow,map_div,map_neg,Complex.conj_I,Complex.conj_ofReal]
  simp only [neg_one_mul,one_mul,mul_one,mul_neg_one,neg_neg]
  simp only [← Complex.star_def,H_conj]
  have hminus : -Kernel.massiveFrequency gamma xi + -gamma=
      -(Kernel.massiveFrequency gamma xi+gamma) := by ring
  have hplus : -Kernel.massiveFrequency gamma xi+gamma=
      -(Kernel.massiveFrequency gamma xi-gamma) := by ring
  rw [hminus,hplus]
  simp only [Complex.star_def,map_div,map_neg,map_mul,Complex.conj_I,
    Complex.conj_ofReal]
  push_cast
  ring_nf
  simp only [map_one,map_ratCast,map_mul,map_inv₀,map_div₀,map_div,map_neg,map_ofNat,Complex.conj_I,
    Complex.conj_ofReal]
  all_goals ring

/-- Exact return with the independently constructed scalar square, true
local contact, finite-time endpoints, and the distinct nonlocal cusp.
No term is discarded before spatial pairing. -/
theorem local_contact_boundary_return {gamma L : ℝ} (hg : 0 < gamma) (hL : 0 ≤ L)
    (xi : Kernel.E) :
    completedLocalSymbol .literal .incomingFirst gamma L xi=
      Kernel.massiveSymbol gamma L xi +
        (4*Complex.I/(gamma:ℂ))*Momentum.slopeSymbol gamma L xi -
        (4/(gamma:ℂ)^2)*Momentum.cuspSymbol gamma L xi+Momentum.contact gamma L := by
  rw [literal_local_symbol_return hg]
  exact Momentum.momentumSymbol_decomposition hg hL xi

theorem physical_contact_boundary_return {gamma L : ℝ} (hg : 0 < gamma) (hL : 0 ≤ L)
    (xi : Kernel.E) :
    completedLocalSymbol .hamiltonian .incomingFirst gamma L xi=
      star (Kernel.massiveSymbol gamma L xi) -
        (4*Complex.I/(gamma:ℂ))*star (Momentum.slopeSymbol gamma L xi) -
        (4/(gamma:ℂ)^2)*star (Momentum.cuspSymbol gamma L xi)+Momentum.contact gamma L := by
  rw [hamiltonian_local_symbol_return hg,Momentum.momentumSymbol_decomposition hg hL]
  simp only [Complex.star_def,map_add,map_sub,map_mul,map_div,map_pow,Complex.conj_ofReal,
    Complex.conj_I,contact_value]
  ring_nf
  simp only [map_mul,map_inv₀,map_pow,map_ofNat,Complex.conj_I,Complex.conj_ofReal]
  ring

/-- A discriminating rest-frequency control: the two literal canonical
time-order weights are 1 and 9. -/
theorem rest_weights {gamma : ℝ} (hg : 0 < gamma) :
    (∑ k : VertexKind × VertexKind,
      localPairCoefficient .literal .incomingFirst .future k.1 k.2 gamma gamma)=1 ∧
    (∑ k : VertexKind × VertexKind,
      localPairCoefficient .literal .incomingFirst .past k.1 k.2 gamma gamma)=9 := by
  have hn : (gamma:ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  simp only [local_four_choice_sum hg,externalField,field_sign_phi_value,field_sign_dagger_value,conventionSign,orderSign]
  push_cast
  field_simp [hn]
  norm_num

end SixBirdsQGGR.Literature.CanonicalMomentumOrbit
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open Set MeasureTheory Filter FourierTransform
open scoped BigOperators Topology InnerProductSpace
namespace SixBirdsQGGR.Literature.CanonicalMomentumOrbit
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.CompleteStationaryExchange
open SixBirdsQGGR.Literature.HelmholtzCoordinateReturn

lemma integrable_conjugate {X : Type*} [MeasurableSpace X] {mu : Measure X}
    {f : X → ℂ} (hf : Integrable f mu) : Integrable (fun x =>star (f x)) mu := by
  apply hf.norm.mono' hf.aestronglyMeasurable.star
  exact ae_of_all _ fun x => by simp

/-- Actual Eq11 spatial plane wave in mathlib's cycles-per-length Fourier
variable. Physical momentum is 2*pi*xi, not xi. -/
def spatialWave (xi x : Kernel.E) : ℂ :=
  Complex.exp (((-2*Real.pi*⟪x,xi⟫_ℝ:ℝ):ℂ)*Complex.I)

def rawSpatialPair (G M R : ℝ) (centers : Fin 4 → Source.Space)
    (i j : Fin 4) (xi : Kernel.E) : ℂ :=
  ∫ p : Kernel.E × Kernel.E,
    Source.vertexRaw G M R centers i p.1*spatialWave xi p.1 *
      star (Source.vertexRaw G M R centers j p.2*spatialWave xi p.2)
    ∂((volume:Measure Kernel.E).prod volume)

def rawDensity (G M R : ℝ) (centers : Fin 4 → Source.Space)
    (i j : Fin 4) (xi : Kernel.E) : ℂ :=
  star (𝓕 (Source.vertexRaw G M R centers j) xi)*
    𝓕 (Source.vertexRaw G M R centers i) xi

theorem raw_spatial_pair_fourier (G M R : ℝ) (centers : Fin 4 → Source.Space)
    (i j : Fin 4) (xi : Kernel.E) :
    rawSpatialPair G M R centers i j xi=rawDensity G M R centers i j xi := by
  have hf (k : Fin 4) : (∫ x,Source.vertexRaw G M R centers k x*spatialWave xi x)=
      𝓕 (Source.vertexRaw G M R centers k) xi := by
    simp only [Real.fourier_eq',smul_eq_mul,spatialWave]
    apply integral_congr_ae
    exact ae_of_all _ fun x =>mul_comm _ _
  unfold rawSpatialPair rawDensity
  rw [integral_prod_mul
    (fun x : Kernel.E =>Source.vertexRaw G M R centers i x*spatialWave xi x)
    (fun x : Kernel.E =>star (Source.vertexRaw G M R centers j x*spatialWave xi x))]
  simp only [Complex.star_def]
  rw [integral_conj,hf i,hf j]
  ring

theorem raw_spatial_pair_integrable {G M R : ℝ} (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (i j : Fin 4) (xi : Kernel.E) :
    Integrable (fun p : Kernel.E × Kernel.E =>
      Source.vertexRaw G M R centers i p.1*spatialWave xi p.1 *
        star (Source.vertexRaw G M R centers j p.2*spatialWave xi p.2))
      ((volume:Measure Kernel.E).prod volume) := by
  have hw : ∀ x,‖spatialWave xi x‖ ≤ 1 := by
    intro x
    simp [spatialWave,Complex.norm_exp]
  have hc : Continuous (spatialWave xi) := by unfold spatialWave; fun_prop
  have hi := (FourierReturn.vertexRaw_integrable centers hG hM hR i).mul_bdd
    hc.aestronglyMeasurable (ae_of_all _ hw)
  have hj := (FourierReturn.vertexRaw_integrable centers hG hM hR j).mul_bdd
    hc.aestronglyMeasurable (ae_of_all _ hw)
  exact hi.mul_prod (integrable_conjugate hj)

theorem raw_density_ae {G M R : ℝ} (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (i j : Fin 4) :
    rawDensity G M R centers i j =ᵐ[volume]
      Uniform.density (Source.vertex centers hG hM hR i) (Source.vertex centers hG hM hR j) := by
  filter_upwards [PositiveRay.fourierRaw_ae centers hG hM hR i,
    PositiveRay.fourierRaw_ae centers hG hM hR j] with xi hi hj
  simp only [rawDensity,density_value,RCLike.inner_apply',hi,hj]
  rfl

theorem raw_density_integrable {G M R : ℝ} (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (i j : Fin 4) :
    Integrable (rawDensity G M R centers i j) volume :=
  (Uniform.density_integrable _ _).congr (raw_density_ae centers hG hM hR i j).symm

theorem source_fourier_neg (G M R : ℝ) (centers : Fin 4 → Source.Space)
    (j : Fin 4) (xi : Kernel.E) :
    𝓕 (Source.vertexRaw G M R centers j) (-xi)=
      star (𝓕 (Source.vertexRaw G M R centers j) xi) := by
  simp only [Real.fourier_eq',inner_neg_right,smul_eq_mul,Complex.star_def]
  rw [← integral_conj]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [map_mul,← Complex.exp_conj,Complex.conj_ofReal,Complex.conj_I,
      ← Complex.star_def,PositiveRay.raw_star]
    congr 1
    push_cast
    ring

theorem raw_density_neg (G M R : ℝ) (centers : Fin 4 → Source.Space)
    (i j : Fin 4) (xi : Kernel.E) :
    rawDensity G M R centers i j (-xi)=rawDensity G M R centers j i xi := by
  simp only [rawDensity,source_fourier_neg,star_star]
  ring

theorem actual_real_source_transpose (G M R : ℝ) (centers : Fin 4 → Source.Space)
    (i j : Fin 4) (s : Kernel.E → ℂ) (hs : ∀ xi,s (-xi)=s xi) :
    (∫ xi,s xi*rawDensity G M R centers i j xi)=
      ∫ xi,s xi*rawDensity G M R centers j i xi := by
  rw [← integral_neg_eq_self (fun xi => s xi*rawDensity G M R centers i j xi)]
  simp_rw [hs,raw_density_neg]

theorem momentum_symbol_even (gamma L : ℝ) (xi : Kernel.E) :
    Momentum.momentumSymbol gamma L (-xi)=Momentum.momentumSymbol gamma L xi := by
  have he : Kernel.massiveFrequency gamma (-xi)=Kernel.massiveFrequency gamma xi := by
    change Real.sqrt ((2*Real.pi)^2*‖-xi‖^2+gamma^2)=
      Real.sqrt ((2*Real.pi)^2*‖xi‖^2+gamma^2)
    rw [norm_neg]
  simp only [momentum_symbol_value,he]

def rawCanonicalLine (c : CovarianceConvention) (r : EdgeOrientation)
    (G M R gamma L : ℝ) (centers : Fin 4 → Source.Space) (i j : Fin 4) : ℂ :=
  ∫ xi,rawSpatialPair G M R centers i j xi*completedLocalSymbol c r gamma L xi

theorem literal_raw_line_return {G M R gamma L : ℝ} (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hg : 0 < gamma) (hL : 0 ≤ L)
    (i j : Fin 4) :
    rawCanonicalLine .literal .incomingFirst G M R gamma L centers i j=
      Momentum.sourceMomentumLine centers hG hM hR hg hL i j := by
  rw [rawCanonicalLine,source_line_value,Momentum.momentumLine_eq_integral hg hL]
  apply integral_congr_ae
  filter_upwards [raw_density_ae centers hG hM hR i j] with xi hxi
  rw [raw_spatial_pair_fourier,literal_local_symbol_return hg,hxi]
  simp only [density_value]
  ring

theorem raw_line_transpose {gamma : ℝ} (hg : 0 < gamma) (G M R L : ℝ)
    (centers : Fin 4 → Source.Space) (i j : Fin 4) :
    rawCanonicalLine .literal .incomingFirst G M R gamma L centers i j=
      rawCanonicalLine .literal .incomingFirst G M R gamma L centers j i := by
  simp only [rawCanonicalLine,raw_spatial_pair_fourier,literal_local_symbol_return hg]
  simpa only [mul_comm] using
    actual_real_source_transpose G M R centers i j _ (momentum_symbol_even gamma L)

theorem outgoing_raw_line_return {gamma : ℝ} (hg : 0 < gamma)
    (c : CovarianceConvention) (G M R L : ℝ) (centers : Fin 4 → Source.Space) (i j : Fin 4) :
    rawCanonicalLine c .outgoingFirst G M R gamma L centers i j=
      rawCanonicalLine c .incomingFirst G M R gamma L centers i j := by
  unfold rawCanonicalLine
  simp_rw [outgoing_local_symbol_return hg]

theorem physical_raw_line_return {G M R gamma L : ℝ} (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hg : 0 < gamma) (hL : 0 ≤ L)
    (i j : Fin 4) :
    rawCanonicalLine .hamiltonian .incomingFirst G M R gamma L centers i j=
      star (Momentum.sourceMomentumLine centers hG hM hR hg hL i j) := by
  rw [← literal_raw_line_return centers hG hM hR hg hL i j,
    raw_line_transpose hg G M R L centers i j]
  unfold rawCanonicalLine
  simp_rw [raw_spatial_pair_fourier,literal_local_symbol_return hg,
    hamiltonian_local_symbol_return hg]
  simp only [Complex.star_def]
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with xi
  simp only [rawDensity,Complex.star_def,map_mul,starRingEnd_self_apply]
  ring

end SixBirdsQGGR.Literature.CanonicalMomentumOrbit
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open Set MeasureTheory Filter
open scoped BigOperators Topology InnerProductSpace
namespace SixBirdsQGGR.Literature.CanonicalMomentumOrbit
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.CompleteStationaryExchange
open SixBirdsQGGR.Literature.StationaryExternalLegReturn
open SixBirdsQGGR.Literature.StationaryWickOrbitReturn
open Vertex

/-- Every original labeled vertex has its OWN Eq44 mass/pi mark. The
second edge is anchored w/outgoing,y/incoming; no printed y/w phase used. -/
def choiceEquiv (W : SelectedGraph) :
    (Vertex → VertexKind) ≃ (VertexKind × VertexKind) × (VertexKind × VertexKind) where
  toFun k := ((k (roleMap W x),k (roleMap W z)),(k (roleMap W w),k (roleMap W y)))
  invFun p v := match (roleMap W).symm v with
    | x => p.1.1 | z => p.1.2 | w => p.2.1 | y => p.2.2
  left_inv k := by
    funext v
    conv_rhs => rw [← (roleMap W).apply_symm_apply v]
    cases h : (roleMap W).symm v <;> simp [h]
  right_inv p := by rcases p with ⟨⟨a,b⟩,⟨d,c⟩⟩; simp

/-- Two independent ordered Wick edges, before summing the16 source
choices. All time dependence comes from the differentiated Eq28 and
Eq11 data in orderedTriangle. In particular I_pi is not a primitive. -/
def markedTimeIntegral (W : SelectedGraph) (c : CovarianceConvention)
    (gamma L : ℝ) (k : Vertex → VertexKind) (p : Kernel.E × Kernel.E) : ℂ :=
  (∑ o : TimeOrder,orderedTriangle c .incomingFirst o
    (k (roleMap W x)) (k (roleMap W z)) gamma (Kernel.massiveFrequency gamma p.1) L) *
  (∑ o : TimeOrder,orderedTriangle c .outgoingFirst o
    (k (roleMap W w)) (k (roleMap W y)) gamma (Kernel.massiveFrequency gamma p.2) L)

theorem all_sixteen_time_return (W : SelectedGraph) (c : CovarianceConvention)
    (gamma L : ℝ) (p : Kernel.E × Kernel.E) :
    (∑ k : Vertex → VertexKind,markedTimeIntegral W c gamma L k p)=
      completedLocalSymbol c .incomingFirst gamma L p.1*
        completedLocalSymbol c .outgoingFirst gamma L p.2 := by
  rw [← (choiceEquiv W).symm.sum_comp (fun k =>markedTimeIntegral W c gamma L k p)]
  have h (a : (VertexKind × VertexKind) × (VertexKind × VertexKind)) :
      markedTimeIntegral W c gamma L ((choiceEquiv W).symm a) p=
        assignedSymbol c .incomingFirst a.1 gamma L p.1*
          assignedSymbol c .outgoingFirst a.2 gamma L p.2 := by
    rcases a with ⟨⟨a,b⟩,⟨d,e⟩⟩
    simp [markedTimeIntegral,choiceEquiv,assignedSymbol]
  simp_rw [h]
  rw [Fintype.sum_prod_type]
  exact (Fintype.sum_mul_sum
    (fun k : VertexKind × VertexKind =>assignedSymbol c .incomingFirst k gamma L p.1)
    (fun k : VertexKind × VertexKind =>assignedSymbol c .outgoingFirst k gamma L p.2)).symm

/-- The two physical Hamiltonian edges C_H=-i*D_H contribute (-i)^2.
The literal denominator branch has no such conversion. -/
def covarianceConversion : CovarianceConvention → ℂ
  | .literal => 1 | .hamiltonian => -Complex.I

theorem two_physical_covariances : covarianceConversion .hamiltonian^2= -1 := by
  simp [covarianceConversion,neg_sq,Complex.I_sq]

/-- Actual common Eq44/Dyson coordinate-time vertex. Multiplying its
local mass choice -gamma²/2 returns the previously qualified mass vertex. -/
def commonVertex (hbar c : ℝ) : ℂ := -4*Complex.I/((hbar:ℂ)*(c:ℂ)^3)

theorem common_vertex_mass_return {m hbar c : ℝ}
    (hh : 0 < hbar) (hc : 0 < c) :
    commonVertex hbar c*(-massCoefficient (physicalGamma m hbar c))=
      massVertex (m:ℂ) (hbar:ℂ) (c:ℂ) := by
  have hhC : (hbar:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hcC : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  unfold commonVertex massCoefficient physicalGamma massVertex
  push_cast
  field_simp [hhC,hcC]
  ring

/-- Independent raw normalization before mass rebasing: actual Eq44
common vertex, four Eq28 legs, two Eq11 covariance normalizations, and
the interpreted external normal-word readout, with Dyson1/24. -/
def rawCanonicalWeight (W : SelectedGraph) (m hbar c : ℝ) (N : ℕ) : ℂ :=
  commonVertex hbar c^4 * massCoefficient (physicalGamma m hbar c)^4 *
    stationaryNormalization m hbar^4 *((c:ℂ)*(hbar:ℂ))^2 * graphDiagonal W N N/24

theorem raw_canonical_weight_return {m hbar c : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hc : 0 < c) (W : SelectedGraph) (N : ℕ) :
    rawCanonicalWeight W m hbar c N=sourceQ m hbar c N/24 := by
  have hv := common_vertex_mass_return (m:=m) hh hc
  have hp := congrArg (fun z : ℂ => z^4) hv
  have hn : commonVertex hbar c^4*massCoefficient (physicalGamma m hbar c)^4=
      massVertex (m:ℂ) (hbar:ℂ) (c:ℂ)^4 := by
    calc
      _ = (commonVertex hbar c*(-massCoefficient (physicalGamma m hbar c)))^4 := by ring
      _ = _ := hp
  rw [rawCanonicalWeight,hn]
  exact actual_source_weight hm hh hc W N

/-- INDEPENDENT source local integrand: four actual Phi*packet spatial
vertices under Eq11 plane waves, sixteen actual local derivative choices,
both time orders, actual normalized occupation word and Dyson1/24.
Time triangles and the finite choice sum are evaluated BEFORE the spatial
spectral integral. This is not an unsmeared polynomial-q0 integral. -/
def rawMarkedSpectrum (W : SelectedGraph) (c : CovarianceConvention)
    (m hbar speed G M R L : ℝ) (centers : Fin 4 → Source.Space)
    (i j : Fin 4) (N : ℕ) (p : Kernel.E × Kernel.E) : ℂ :=
  rawCanonicalWeight W m hbar speed N * covarianceConversion c^2 *
    rawSpatialPair G M R centers j i p.1*rawSpatialPair G M R centers i j p.2 *
      ∑ k : Vertex → VertexKind,markedTimeIntegral W c
        (physicalGamma m hbar speed) L k p

def rawMarkedGraph (W : SelectedGraph) (c : CovarianceConvention)
    (m hbar speed G M R L : ℝ) (centers : Fin 4 → Source.Space)
    (i j : Fin 4) (N : ℕ) : ℂ :=
  ∫ p,rawMarkedSpectrum W c m hbar speed G M R L centers i j N p
    ∂((volume:Measure Kernel.E).prod volume)

theorem raw_marked_spectrum_factorization (W : SelectedGraph) (c : CovarianceConvention)
    (m hbar speed G M R L : ℝ) (centers : Fin 4 → Source.Space)
    (i j : Fin 4) (N : ℕ) (p : Kernel.E × Kernel.E) :
    rawMarkedSpectrum W c m hbar speed G M R L centers i j N p=
      (rawCanonicalWeight W m hbar speed N*covarianceConversion c^2)*
      ((rawSpatialPair G M R centers j i p.1*
        completedLocalSymbol c .incomingFirst (physicalGamma m hbar speed) L p.1)*
       (rawSpatialPair G M R centers i j p.2*
        completedLocalSymbol c .outgoingFirst (physicalGamma m hbar speed) L p.2)) := by
  rw [rawMarkedSpectrum,all_sixteen_time_return]
  ring

theorem raw_marked_graph_product (W : SelectedGraph) (c : CovarianceConvention)
    (m hbar speed G M R L : ℝ) (centers : Fin 4 → Source.Space)
    (i j : Fin 4) (N : ℕ) :
    rawMarkedGraph W c m hbar speed G M R L centers i j N=
      rawCanonicalWeight W m hbar speed N*covarianceConversion c^2*
        rawCanonicalLine c .incomingFirst G M R (physicalGamma m hbar speed) L centers j i*
        rawCanonicalLine c .outgoingFirst G M R (physicalGamma m hbar speed) L centers i j := by
  unfold rawMarkedGraph
  simp_rw [raw_marked_spectrum_factorization]
  rw [integral_const_mul,integral_prod_mul
    (fun xi : Kernel.E =>rawSpatialPair G M R centers j i xi*
      completedLocalSymbol c .incomingFirst (physicalGamma m hbar speed) L xi)
    (fun xi : Kernel.E =>rawSpatialPair G M R centers i j xi*
      completedLocalSymbol c .outgoingFirst (physicalGamma m hbar speed) L xi)]
  simp only [rawCanonicalLine]
  ring

def rawCanonicalOrbit (c : CovarianceConvention) (m hbar speed G M R L : ℝ)
    (centers : Fin 4 → Source.Space) (i j : Fin 4) (N : ℕ) : ℂ :=
  ∑ W : SelectedGraph,rawMarkedGraph W c m hbar speed G M R L centers i j N

/-- Literal repaired topology return. The same actual analytic source line
is reached by interpreted local canonical choices, not assumed in a record. -/
theorem literal_canonical_orbit_return {m hbar speed G M R L : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hc : 0 < speed) (hL : 0 ≤ L)
    (centers : Fin 4 → Source.Space) (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (i j : Fin 4) (N : ℕ) :
    rawCanonicalOrbit .literal m hbar speed G M R L centers i j N=
      sourceQ m hbar speed N*
        (Momentum.sourceMomentumLine centers hG hM hR (div_pos (mul_pos hm hc) hh) hL i j)^2 := by
  have hg : 0 < physicalGamma m hbar speed := div_pos (mul_pos hm hc) hh
  unfold rawCanonicalOrbit
  simp_rw [raw_marked_graph_product,raw_canonical_weight_return hm hh hc,
    outgoing_raw_line_return hg,raw_line_transpose hg G M R L centers j i,
    literal_raw_line_return centers hG hM hR hg hL i j]
  simp only [covarianceConversion,one_pow,mul_one,Finset.sum_const,
    Finset.card_univ,actual_selected_graph_count,nsmul_eq_mul]
  ring

/-- ACTUAL Eq11 Hamiltonian covariance return. The minus sign and complex
conjugation both survive. They cannot be replaced by an overall phase. -/
theorem physical_canonical_orbit_return {m hbar speed G M R L : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hc : 0 < speed) (hL : 0 ≤ L)
    (centers : Fin 4 → Source.Space) (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (i j : Fin 4) (N : ℕ) :
    rawCanonicalOrbit .hamiltonian m hbar speed G M R L centers i j N=
      -sourceQ m hbar speed N*
        (star (Momentum.sourceMomentumLine centers hG hM hR
          (div_pos (mul_pos hm hc) hh) hL i j))^2 := by
  have hg : 0 < physicalGamma m hbar speed := div_pos (mul_pos hm hc) hh
  have hs : Momentum.sourceMomentumLine centers hG hM hR hg hL j i=
      Momentum.sourceMomentumLine centers hG hM hR hg hL i j := by
    rw [← literal_raw_line_return centers hG hM hR hg hL j i,
      raw_line_transpose hg G M R L centers j i,
      literal_raw_line_return centers hG hM hR hg hL i j]
  unfold rawCanonicalOrbit
  simp_rw [raw_marked_graph_product,raw_canonical_weight_return hm hh hc,
    outgoing_raw_line_return hg,physical_raw_line_return centers hG hM hR hg hL,
    hs,two_physical_covariances]
  simp only [Finset.sum_const,Finset.card_univ,actual_selected_graph_count,nsmul_eq_mul]
  ring

end SixBirdsQGGR.Literature.CanonicalMomentumOrbit
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open Set MeasureTheory Filter
open scoped BigOperators Topology InnerProductSpace
namespace SixBirdsQGGR.Literature.CanonicalMomentumOrbit
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.CompleteStationaryExchange

/-- Distributional second derivative of the actual triangular window:
the jumps of its piecewise constant slope are +1,-2,+1. Proved by FTC,
not assumed as a delta law or a target-valued record. -/
theorem triangle_second_action (L : ℝ) (f f' : ℝ → ℂ)
    (hd : ∀ t,HasDerivAt f (f' t) t)
    (hl : IntervalIntegrable f' volume (-L) 0)
    (hr : IntervalIntegrable f' volume 0 L) :
    -((∫ t in -L..(0:ℝ),f' t)-(∫ t in (0:ℝ)..L,f' t))=
      f (-L)-2*f 0+f L := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hl,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hr]
  ring

/-- The actual weak mixed derivative on the finite triangular window.
The two regular half-window pieces and all three h'' atoms are explicit.
This is -<D,(exp(-i*gamma*t)*h_L)''>, not a chosen momentum symbol.
The atom at0 is the TRIANGLE CUSP, not the canonical contact. -/
def ordinaryMixedWindow (gamma e L : ℝ) : ℂ :=
  covariancePrefactor .literal e *
    ((∫ u in (0:ℝ)..L,
      ((gamma:ℂ)^2*((L:ℂ)-(u:ℂ))-2*Complex.I*(gamma:ℂ))*
        Momentum.phase (e-gamma) u) +
     (∫ u in (0:ℝ)..L,
      ((gamma:ℂ)^2*((L:ℂ)-(u:ℂ))+2*Complex.I*(gamma:ℂ))*
        Momentum.phase (e+gamma) u) -
     (Momentum.phase (e-gamma) L-2+Momentum.phase (e+gamma) L))

/-- Independently integrated derivative-jump/contact law on the EXACT
finite-window family. No resonance division by E-gamma is used. -/
theorem ordinary_mixed_plus_contact {e : ℝ} (he : 0 < e) (gamma L : ℝ) :
    ordinaryMixedWindow gamma e L+(L:ℂ)=
      (e:ℂ)^2*covariancePrefactor .literal e*
        (Momentum.H L (e-gamma)+Momentum.H L (e+gamma)) := by
  have heC : (e:ℂ) ≠ 0 := by exact_mod_cast he.ne'
  have hm := Momentum.frequency_H_without_I L (e-gamma)
  have hp := Momentum.frequency_H_without_I L (e+gamma)
  have am := Momentum.frequency_mul_A L (e-gamma)
  have ap := Momentum.frequency_mul_A L (e+gamma)
  push_cast at hm hp am ap
  have hpoly : (e:ℂ)^2*(Momentum.H L (e-gamma)+Momentum.H L (e+gamma))=
      (gamma:ℂ)^2*(Momentum.H L (e-gamma)+Momentum.H L (e+gamma))-
        Complex.I*(((e:ℂ)+(gamma:ℂ))*(Momentum.A L (e-gamma)-(L:ℂ))+
          ((e:ℂ)-(gamma:ℂ))*(Momentum.A L (e+gamma)-(L:ℂ))) := by
    linear_combination ((e:ℂ)+(gamma:ℂ))*hm+((e:ℂ)-(gamma:ℂ))*hp
  have hends : Momentum.phase (e-gamma) L-2+Momentum.phase (e+gamma) L=
      Complex.I*(((e:ℂ)-(gamma:ℂ))*Momentum.A L (e-gamma)+
        ((e:ℂ)+(gamma:ℂ))*Momentum.A L (e+gamma)) := by
    linear_combination -(am+ap)
  have hi (b : ℝ) (d : ℂ) :
      (∫ u in (0:ℝ)..L,((gamma:ℂ)^2*((L:ℂ)-(u:ℂ))+d)*Momentum.phase b u)=
        (gamma:ℂ)^2*Momentum.H L b+d*Momentum.A L b := by
    have hf : IntervalIntegrable (fun u : ℝ =>
        (gamma:ℂ)^2*(((L:ℂ)-(u:ℂ))*Momentum.phase b u)) volume 0 L := by
      apply Continuous.intervalIntegrable
      exact continuous_const.mul ((continuous_const.sub Complex.continuous_ofReal).mul
        (Momentum.continuous_phase b))
    have hg' : IntervalIntegrable (fun u : ℝ =>d*Momentum.phase b u) volume 0 L := by
      apply Continuous.intervalIntegrable
      exact continuous_const.mul (Momentum.continuous_phase b)
    rw [show (fun u : ℝ =>((gamma:ℂ)^2*((L:ℂ)-(u:ℂ))+d)*Momentum.phase b u)=
      (fun u : ℝ =>(gamma:ℂ)^2*(((L:ℂ)-(u:ℂ))*Momentum.phase b u)+d*Momentum.phase b u) by
        funext u; ring]
    rw [intervalIntegral.integral_add hf hg',intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    rfl
  unfold ordinaryMixedWindow
  rw [show (fun u : ℝ =>((gamma:ℂ)^2*((L:ℂ)-(u:ℂ))-2*Complex.I*(gamma:ℂ))*
      Momentum.phase (e-gamma) u)=
    (fun u : ℝ =>((gamma:ℂ)^2*((L:ℂ)-(u:ℂ))+(-2*Complex.I*(gamma:ℂ)))*
      Momentum.phase (e-gamma) u) by funext u; ring,
    hi (e-gamma) (-2*Complex.I*(gamma:ℂ)),hi (e+gamma) (2*Complex.I*(gamma:ℂ))]
  rw [hends]
  have hr : (e:ℂ)^2*covariancePrefactor .literal e*
      (Momentum.H L (e-gamma)+Momentum.H L (e+gamma))=
      covariancePrefactor .literal e*((e:ℂ)^2*
        (Momentum.H L (e-gamma)+Momentum.H L (e+gamma))) := by ring
  rw [hr,hpoly]
  simp only [covariancePrefactor,conventionSign]
  field_simp [heC]
  ring_nf
  simp only [Complex.I_sq,Complex.ofReal_one]
  all_goals ring

/-- Full completed source multiplier is genuinely L1 against arbitrary
L2 source density. Individual unsummed derivative pieces are NOT claimed L1. -/
theorem completed_density_integrable {gamma L : ℝ} (hg : 0 < gamma) (hL : 0 ≤ L)
    (u v : Kernel.H) : Integrable (fun xi =>
      Momentum.momentumSymbol gamma L xi*Uniform.density u v xi) volume := by
  have hd := Uniform.density_integrable u v
  have hb : ∀ xi,‖Momentum.momentumSymbol gamma L xi‖ ≤
      Momentum.offBound gamma L+‖Momentum.contact gamma L‖ := by
    intro xi
    have he : Momentum.momentumSymbol gamma L xi=
        Momentum.offSymbol gamma L xi+Momentum.contact gamma L := by
      unfold Momentum.offSymbol
      ring
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add (Momentum.norm_offSymbol_le hg hL xi) le_rfl)
  have hc : Continuous (Momentum.momentumSymbol gamma L) := by
    have he : Momentum.momentumSymbol gamma L=
        fun xi => Momentum.offSymbol gamma L xi+Momentum.contact gamma L := by
      funext xi
      unfold Momentum.offSymbol
      ring
    rw [he]
    exact (Momentum.continuous_offSymbol hg hL).add continuous_const
  exact hd.bdd_mul hc.aestronglyMeasurable (ae_of_all _ hb)

theorem completed_raw_integrable {G M R gamma L : ℝ} (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hg : 0 < gamma) (hL : 0 ≤ L)
    (c : CovarianceConvention) (r : EdgeOrientation) (i j : Fin 4) :
    Integrable (fun xi =>rawSpatialPair G M R centers i j xi*
      completedLocalSymbol c r gamma L xi) volume := by
  have hd := raw_density_integrable centers hG hM hR i j
  have hc : Integrable (fun xi => Momentum.momentumSymbol gamma L xi*
      rawDensity G M R centers i j xi) volume := by
    apply (completed_density_integrable hg hL
      (Source.vertex centers hG hM hR i) (Source.vertex centers hG hM hR j)).congr
    filter_upwards [raw_density_ae centers hG hM hR i j] with xi hxi
    rw [hxi]
  have hcstar : Integrable (fun xi => star (Momentum.momentumSymbol gamma L xi)*
      rawDensity G M R centers i j xi) volume := by
    have hh := integrable_conjugate (completed_density_integrable hg hL
      (Source.vertex centers hG hM hR j) (Source.vertex centers hG hM hR i))
    apply hh.congr
    filter_upwards [raw_density_ae centers hG hM hR j i] with xi hxi
    rw [← hxi]
    simp only [rawDensity,Complex.star_def,map_mul,starRingEnd_self_apply]
    ring
  cases r <;> cases c <;>
    simp_rw [raw_spatial_pair_fourier]
  · simpa only [literal_local_symbol_return hg,mul_comm] using hc
  · simpa only [hamiltonian_local_symbol_return hg,mul_comm] using hcstar
  · simpa only [outgoing_local_symbol_return hg,literal_local_symbol_return hg,mul_comm] using hc
  · simpa only [outgoing_local_symbol_return hg,hamiltonian_local_symbol_return hg,mul_comm] using hcstar

theorem marked_graph_integrable {m hbar speed G M R L : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hc : 0 < speed) (hL : 0 ≤ L)
    (centers : Fin 4 → Source.Space) (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (W : SixBirdsQGGR.Literature.StationaryWickOrbitReturn.SelectedGraph)
    (c : CovarianceConvention) (i j : Fin 4) (N : ℕ) :
    Integrable (rawMarkedSpectrum W c m hbar speed G M R L centers i j N)
      ((volume:Measure Kernel.E).prod volume) := by
  have hg : 0 < SixBirdsQGGR.Literature.StationaryWickOrbitReturn.physicalGamma m hbar speed :=
    div_pos (mul_pos hm hc) hh
  change Integrable (fun p =>rawMarkedSpectrum W c m hbar speed G M R L centers i j N p) _
  simp_rw [raw_marked_spectrum_factorization]
  exact ((completed_raw_integrable centers hG hM hR hg hL c .incomingFirst j i).mul_prod
    (completed_raw_integrable centers hG hM hR hg hL c .outgoingFirst i j)).const_mul _

/-- Common-cutoff removal AFTER canonical time integration and the full
local sum. The SAME chi multiplies mass, derivative, true contact, cusp,
and endpoints because it multiplies the independent local term before
its sum is reduced. No individual unsmeared q0² or q0⁴ bound is used. -/
theorem common_cutoff_return {G M R gamma L : ℝ} (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hg : 0 < gamma) (hL : 0 ≤ L)
    (c : CovarianceConvention) (r : EdgeOrientation) (i j : Fin 4)
    (chi : ℕ → Kernel.E → ℂ)
    (hchi : ∀ n,AEStronglyMeasurable (chi n) volume)
    (hbound : ∀ n,∀ᵐ xi ∂volume,‖chi n xi‖ ≤ 1)
    (hlim : ∀ᵐ xi ∂volume,Tendsto (fun n => chi n xi) atTop (𝓝 1)) :
    Tendsto (fun n =>∫ xi,chi n xi*(rawSpatialPair G M R centers i j xi*
      completedLocalSymbol c r gamma L xi)) atTop
      (𝓝 (rawCanonicalLine c r G M R gamma L centers i j)) := by
  let f : Kernel.E → ℂ := fun xi =>rawSpatialPair G M R centers i j xi*
    completedLocalSymbol c r gamma L xi
  have hf : Integrable f volume := completed_raw_integrable centers hG hM hR hg hL c r i j
  apply tendsto_integral_of_dominated_convergence (fun xi =>‖f xi‖)
  · intro n
    exact (hchi n).mul hf.aestronglyMeasurable
  · exact hf.norm
  · intro n
    filter_upwards [hbound n] with xi hxi
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hxi (norm_nonneg _)).trans_eq (one_mul _)
  · filter_upwards [hlim] with xi hxi
    simpa only [one_mul] using hxi.mul_const (f xi)

end SixBirdsQGGR.Literature.CanonicalMomentumOrbit
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open Set MeasureTheory Filter
open scoped BigOperators Topology InnerProductSpace
namespace SixBirdsQGGR.Literature.CanonicalMomentumOrbit
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.CompleteStationaryExchange
open SixBirdsQGGR.Literature.StationaryExternalLegReturn
open SixBirdsQGGR.Literature.StationaryWickOrbitReturn
open Vertex

theorem graph_canonical_external_fields (W : SelectedGraph) :
    (W.leg (roleMap W x)).field=.phi ∧ (W.leg (roleMap W z)).field=.dagger ∧
    (W.leg (roleMap W w)).field=.dagger ∧ (W.leg (roleMap W y)).field=.phi := by
  exact ⟨congrArg Leg.field (role_map_leg W x),congrArg Leg.field (role_map_leg W z),
    congrArg Leg.field (role_map_leg W w),congrArg Leg.field (role_map_leg W y)⟩

def unnormalizedWeight (W : SelectedGraph) (m hbar speed : ℝ) (N : ℕ) : ℂ :=
  commonVertex hbar speed^4*stationaryNormalization m hbar^4*
    ((speed:ℂ)*(hbar:ℂ))^2*graphDiagonal W N N/24

/-- INDEPENDENT four-local-vertex source point. There is no a-division,
sourceQ, selected edge integral, momentumSymbol, or I² here. External
field types are read from the actual graph; remaining differentiated
internal fields have opposite charge. The common Eq44 vertex multiplies
each of the FOUR actual local mass/pi coefficients. -/
def sourceMarkedPoint (W : SelectedGraph) (c : CovarianceConvention)
    (m hbar speed G M R : ℝ) (centers : Fin 4 → Source.Space)
    (i j : Fin 4) (N : ℕ) (k : Vertex → VertexKind) (o b : TimeOrder)
    (p : Kernel.E × Kernel.E) (u v : ℝ) : ℂ :=
  let gamma := physicalGamma m hbar speed
  let e := Kernel.massiveFrequency gamma p.1
  let f := Kernel.massiveFrequency gamma p.2
  let d := internalFirstDerivative c o e
  let a := internalFirstDerivative c b f
  unnormalizedWeight W m hbar speed N*covarianceConversion c^2*
    rawSpatialPair G M R centers j i p.1*rawSpatialPair G M R centers i j p.2*
    localVertex (k (roleMap W x)) gamma (W.leg (roleMap W x)).field d*
    localVertex (k (roleMap W z)) gamma (W.leg (roleMap W z)).field (-d)*
    localVertex (k (roleMap W w)) gamma (W.leg (roleMap W w)).field a*
    localVertex (k (roleMap W y)) gamma (W.leg (roleMap W y)).field (-a)*
    stationaryPhase gamma (W.leg (roleMap W x)).field (orderSign o*u)*
    greenBranch c o e (orderSign o*u)*
    stationaryPhase gamma (W.leg (roleMap W w)).field (orderSign b*v)*
    greenBranch c b f (orderSign b*v)

/-- Cancellation of the four mass normalizations is DERIVED from the
actual local factors. This prevents a factorized mass-edge definition
from silently substituting for the derivative source graph. -/
theorem source_point_normalization {m hbar speed : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hc : 0 < speed)
    (W : SelectedGraph) (c : CovarianceConvention) (G M R : ℝ)
    (centers : Fin 4 → Source.Space) (i j : Fin 4) (N : ℕ)
    (k : Vertex → VertexKind) (o b : TimeOrder) (p : Kernel.E × Kernel.E) (u v : ℝ) :
    sourceMarkedPoint W c m hbar speed G M R centers i j N k o b p u v=
      (rawCanonicalWeight W m hbar speed N*covarianceConversion c^2*
        rawSpatialPair G M R centers j i p.1*rawSpatialPair G M R centers i j p.2)*
      (orderedPoint c .incomingFirst o (k (roleMap W x)) (k (roleMap W z))
        (physicalGamma m hbar speed) (Kernel.massiveFrequency (physicalGamma m hbar speed) p.1) u)*
      (orderedPoint c .outgoingFirst b (k (roleMap W w)) (k (roleMap W y))
        (physicalGamma m hbar speed) (Kernel.massiveFrequency (physicalGamma m hbar speed) p.2) v) := by
  have hg : 0 < physicalGamma m hbar speed := div_pos (mul_pos hm hc) hh
  have ha : massCoefficient (physicalGamma m hbar speed) ≠ 0 := by
    unfold massCoefficient
    exact_mod_cast (div_ne_zero (pow_ne_zero 2 hg.ne') (by norm_num : (2:ℝ) ≠ 0))
  have hcancel (a C P Q S T : ℂ) (ha : a ≠ 0) :
      C*P*Q*S*T=(C*a^4)*(P/a^2*S)*(Q/a^2*T) := by
    field_simp [ha]
    all_goals ring
  have hwgt : rawCanonicalWeight W m hbar speed N=
      unnormalizedWeight W m hbar speed N*massCoefficient (physicalGamma m hbar speed)^4 := by
    unfold rawCanonicalWeight unnormalizedWeight
    ring
  rcases graph_canonical_external_fields W with ⟨hx,hz,hw,hy⟩
  let gamma := physicalGamma m hbar speed
  let e := Kernel.massiveFrequency gamma p.1
  let f := Kernel.massiveFrequency gamma p.2
  let d := internalFirstDerivative c o e
  let a := internalFirstDerivative c b f
  let C := unnormalizedWeight W m hbar speed N*covarianceConversion c^2*
    rawSpatialPair G M R centers j i p.1*rawSpatialPair G M R centers i j p.2
  let P := localVertex (k (roleMap W x)) gamma .phi d*
    localVertex (k (roleMap W z)) gamma .dagger (-d)
  let Q := localVertex (k (roleMap W w)) gamma .dagger a*
    localVertex (k (roleMap W y)) gamma .phi (-a)
  let S := stationaryPhase gamma .phi (orderSign o*u)*greenBranch c o e (orderSign o*u)
  let T := stationaryPhase gamma .dagger (orderSign b*v)*greenBranch c b f (orderSign b*v)
  calc
    _ = C*P*Q*S*T := by
      simp only [sourceMarkedPoint,C,P,Q,S,T,gamma,e,f,d,a,hx,hz,hw,hy]
      ring
    _ = (C*massCoefficient gamma^4)*(P/massCoefficient gamma^2*S)*
        (Q/massCoefficient gamma^2*T) := hcancel _ C P Q S T ha
    _ = _ := by
      rw [hwgt]
      simp only [orderedPoint,localPairCoefficient,externalField,opposite_phi_value,opposite_dagger_value,C,P,Q,S,T,
        gamma,e,f,d,a]
      ring

/-- Actual finite-time prescription: both orders on each edge, all four
independent coordinate times, then the16 choices, then the spatial
spectral integrations. No unproved q0/space Fubini is used. -/
def sourceMarkedTime (W : SelectedGraph) (c : CovarianceConvention)
    (m hbar speed G M R L : ℝ) (centers : Fin 4 → Source.Space)
    (i j : Fin 4) (N : ℕ) (k : Vertex → VertexKind) (p : Kernel.E × Kernel.E) : ℂ :=
  ∑ o : TimeOrder,∑ b : TimeOrder,
    ∫ t in (0:ℝ)..L,∫ s in (0:ℝ)..t,
      ∫ a in (0:ℝ)..L,∫ d in (0:ℝ)..a,
        sourceMarkedPoint W c m hbar speed G M R centers i j N k o b p (t-s) (a-d)

theorem source_time_normalization {m hbar speed : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hc : 0 < speed)
    (W : SelectedGraph) (c : CovarianceConvention) (G M R L : ℝ)
    (centers : Fin 4 → Source.Space) (i j : Fin 4) (N : ℕ)
    (k : Vertex → VertexKind) (p : Kernel.E × Kernel.E) :
    sourceMarkedTime W c m hbar speed G M R L centers i j N k p=
      (rawCanonicalWeight W m hbar speed N*covarianceConversion c^2*
        rawSpatialPair G M R centers j i p.1*rawSpatialPair G M R centers i j p.2)*
      markedTimeIntegral W c (physicalGamma m hbar speed) L k p := by
  unfold sourceMarkedTime
  simp_rw [source_point_normalization hm hh hc,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const]
  simp_rw [intervalIntegral.integral_const_mul]
  unfold markedTimeIntegral orderedTriangle
  rw [Finset.sum_mul_sum]
  simp_rw [Finset.mul_sum]
  ring

def sourceCanonicalSpectrum (W : SelectedGraph) (c : CovarianceConvention)
    (m hbar speed G M R L : ℝ) (centers : Fin 4 → Source.Space)
    (i j : Fin 4) (N : ℕ) (p : Kernel.E × Kernel.E) : ℂ :=
  ∑ k : Vertex → VertexKind,sourceMarkedTime W c m hbar speed G M R L centers i j N k p

theorem source_spectrum_return {m hbar speed : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hc : 0 < speed)
    (W : SelectedGraph) (c : CovarianceConvention) (G M R L : ℝ)
    (centers : Fin 4 → Source.Space) (i j : Fin 4) (N : ℕ) (p : Kernel.E × Kernel.E) :
    sourceCanonicalSpectrum W c m hbar speed G M R L centers i j N p=
      rawMarkedSpectrum W c m hbar speed G M R L centers i j N p := by
  unfold sourceCanonicalSpectrum rawMarkedSpectrum
  simp_rw [source_time_normalization hm hh hc]
  exact (Finset.mul_sum _ _ _).symm

def sourceCanonicalOrbit (c : CovarianceConvention) (m hbar speed G M R L : ℝ)
    (centers : Fin 4 → Source.Space) (i j : Fin 4) (N : ℕ) : ℂ :=
  ∑ W : SelectedGraph,∫ p,sourceCanonicalSpectrum W c m hbar speed G M R L centers i j N p
    ∂((volume:Measure Kernel.E).prod volume)

theorem source_canonical_orbit_return {m hbar speed G M R L : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hc : 0 < speed) (hL : 0 ≤ L)
    (centers : Fin 4 → Source.Space) (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (i j : Fin 4) (N : ℕ) :
    sourceCanonicalOrbit .literal m hbar speed G M R L centers i j N=
      sourceQ m hbar speed N*
        (Momentum.sourceMomentumLine centers hG hM hR (div_pos (mul_pos hm hc) hh) hL i j)^2 ∧
    sourceCanonicalOrbit .hamiltonian m hbar speed G M R L centers i j N=
      -sourceQ m hbar speed N*
        (star (Momentum.sourceMomentumLine centers hG hM hR
          (div_pos (mul_pos hm hc) hh) hL i j))^2 := by
  unfold sourceCanonicalOrbit
  simp_rw [source_spectrum_return hm hh hc]
  exact ⟨literal_canonical_orbit_return hm hh hc hL centers hG hM hR i j N,
    physical_canonical_orbit_return hm hh hc hL centers hG hM hR i j N⟩

/-- The final independent source integral is honest L1 after the stated
canonical/time/finite-sum stage. No target-integrability hypothesis. -/
theorem source_canonical_integrable {m hbar speed G M R L : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hc : 0 < speed) (hL : 0 ≤ L)
    (centers : Fin 4 → Source.Space) (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (W : SelectedGraph) (c : CovarianceConvention) (i j : Fin 4) (N : ℕ) :
    Integrable (sourceCanonicalSpectrum W c m hbar speed G M R L centers i j N)
      ((volume:Measure Kernel.E).prod volume) := by
  change Integrable (fun p =>sourceCanonicalSpectrum W c m hbar speed G M R L centers i j N p) _
  simp_rw [source_spectrum_return hm hh hc]
  exact marked_graph_integrable hm hh hc hL centers hG hM hR W c i j N

end SixBirdsQGGR.Literature.CanonicalMomentumOrbit
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open Set MeasureTheory
open scoped BigOperators Topology InnerProductSpace
namespace SixBirdsQGGR.Literature.CanonicalMomentumOrbit
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.CompleteStationaryExchange
open SixBirdsQGGR.Literature.StationaryExternalLegReturn
open SixBirdsQGGR.Literature.StationaryWickOrbitReturn
open Vertex

/-- The actual FOUR Eq28 external phases, under simultaneous role
relabeling, reduce to the two charged relative-time factors used below.
The w/y factor uses the corrected balanced source orientation. -/
theorem graph_external_phase_return (W : SelectedGraph) (gamma : ℝ) (t : Vertex → ℝ) :
    (∏ v,stationaryPhase gamma (W.leg v).field (t v))=
      stationaryPhase gamma .phi (t (roleMap W x)-t (roleMap W z))*
        stationaryPhase gamma .dagger (t (roleMap W w)-t (roleMap W y)) := by
  rw [← (Equiv.prod_comp (roleMap W) (fun v =>stationaryPhase gamma (W.leg v).field (t v))),
    vertex_prod]
  simp only [vertexOrder,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,role_map_leg]
  change
    stationaryPhase gamma .dagger (t (roleMap W w))*
      (stationaryPhase gamma .dagger (t (roleMap W z))*
        (stationaryPhase gamma .phi (t (roleMap W y))*
          (stationaryPhase gamma .phi (t (roleMap W x))*1)))=_
  calc
    _ = (stationaryPhase gamma .phi (t (roleMap W x))*
          stationaryPhase gamma .dagger (t (roleMap W z)))*
        (stationaryPhase gamma .dagger (t (roleMap W w))*
          stationaryPhase gamma .phi (t (roleMap W y))) := by ring
    _ = _ := by
      exact congrArg₂ (fun a b : ℂ =>a*b)
        (by simpa only [opposite_phi_value,opposite_dagger_value] using (stationary_pair_phase gamma Field.phi
          (t (roleMap W x)) (t (roleMap W z))))
        (by simpa only [opposite_phi_value,opposite_dagger_value] using (stationary_pair_phase gamma Field.dagger
          (t (roleMap W w)) (t (roleMap W y))))

def modeIndex (i j : Fin 4) : Mode → Fin 4 | .A => i | .B => j

def graphSpatialLocal (W : SelectedGraph) (G M R : ℝ) (centers : Fin 4 → Source.Space)
    (i j : Fin 4) (v : Vertex) (q : Source.Space) : ℂ :=
  (Source.potential G M R centers q:ℂ)*
    match (W.leg v).field with
    | .phi => Source.packetRaw R (centers (modeIndex i j (W.leg v).mode)) q
    | .dagger => star (Source.packetRaw R (centers (modeIndex i j (W.leg v).mode)) q)

/-- Four independent source spatial vertices, actual Phi and normalized
Eq14 packets, with the charged Eq11 plane wave on each internal edge.
No coordinate edge, prepaired source integral, or I² occurs here. -/
def graphSpatialWaves (W : SelectedGraph) (G M R : ℝ) (centers : Fin 4 → Source.Space)
    (i j : Fin 4) (p : Kernel.E × Kernel.E) (q : Vertex → Source.Space) : ℂ :=
  (∏ v,graphSpatialLocal W G M R centers i j v (q v))*
    spatialWave p.1 (q (roleMap W x))*star (spatialWave p.1 (q (roleMap W z)))*
    spatialWave p.2 (q (roleMap W y))*star (spatialWave p.2 (q (roleMap W w)))

def planeSpatialPair (G M R : ℝ) (centers : Fin 4 → Source.Space)
    (i j : Fin 4) (xi : Kernel.E) (q : Source.Space × Source.Space) : ℂ :=
  Source.vertexRaw G M R centers i q.1*spatialWave xi q.1*
    star (Source.vertexRaw G M R centers j q.2*spatialWave xi q.2)

theorem graph_spatial_waves_pullback (W : SelectedGraph) (G M R : ℝ)
    (centers : Fin 4 → Source.Space) (i j : Fin 4) (p : Kernel.E × Kernel.E)
    (q : Vertex → Source.Space) :
    graphSpatialWaves W G M R centers i j p q=
      planeSpatialPair G M R centers j i p.1
        (q (roleMap W x),q (roleMap W z))*
      planeSpatialPair G M R centers i j p.2
        (q (roleMap W y),q (roleMap W w)) := by
  have he : (∏ v,graphSpatialLocal W G M R centers i j v (q v))=
      ∏ r,graphSpatialLocal W G M R centers i j (roleMap W r) (q (roleMap W r)) :=
    (Equiv.prod_comp (roleMap W) _).symm
  unfold graphSpatialWaves
  rw [he,vertex_prod]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,vertexOrder,
    graphSpatialLocal,role_map_leg]
  have hx : canonicalLeg x=⟨.phi,.B⟩ := rfl
  have hz : canonicalLeg z=⟨.dagger,.A⟩ := rfl
  have hy : canonicalLeg y=⟨.phi,.A⟩ := rfl
  have hw : canonicalLeg w=⟨.dagger,.B⟩ := rfl
  simp only [hx,hz,hy,hw,modeIndex,source_packet_real,planeSpatialPair,Source.vertexRaw,
    Complex.star_def,map_mul,Complex.conj_ofReal]
  simp only [← Complex.star_def,source_packet_real]
  ring

theorem graph_spatial_waves_integral (W : SelectedGraph) (G M R : ℝ)
    (centers : Fin 4 → Source.Space) (i j : Fin 4) (p : Kernel.E × Kernel.E) :
    (∫ q,graphSpatialWaves W G M R centers i j p q ∂spatialCube)=
      rawSpatialPair G M R centers j i p.1*rawSpatialPair G M R centers i j p.2 := by
  simp_rw [graph_spatial_waves_pullback]
  let F : (Vertex → Source.Space) → ℂ := fun a =>
    planeSpatialPair G M R centers j i p.1 (a x,a z)*
      planeSpatialPair G M R centers i j p.2 (a y,a w)
  calc
    _ = ∫ q,F (relabel (roleMap W) q) ∂spatialCube := by
      apply integral_congr_ae
      exact ae_of_all _ fun q => by simp only [F,relabel_apply]
    _ = ∫ q,F q ∂spatialCube := relabel_integral (volume:Measure Source.Space) (roleMap W) F
    _ = _ := two_spatial_pairs_integral _ _

theorem graph_spatial_waves_integrable {G M R : ℝ}
    (centers : Fin 4 → Source.Space) (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (W : SelectedGraph) (i j : Fin 4) (p : Kernel.E × Kernel.E) :
    Integrable (graphSpatialWaves W G M R centers i j p) spatialCube := by
  have hi := two_spatial_pairs_integrable
    (planeSpatialPair G M R centers j i p.1) (planeSpatialPair G M R centers i j p.2)
    (raw_spatial_pair_integrable centers hG hM hR j i p.1)
    (raw_spatial_pair_integrable centers hG hM hR i j p.2)
  have hr := relabel_integrable (volume:Measure Source.Space) (roleMap W) _ hi
  apply hr.congr
  filter_upwards [] with q
  simpa only [relabel_apply] using
    (graph_spatial_waves_pullback W G M R centers i j p q).symm

/-- Actual unnormalized canonical time/field/word factor. Every local
field type is obtained from W. No mass normalization is inserted. -/
def graphCanonicalTimeFactor (W : SelectedGraph) (c : CovarianceConvention)
    (m hbar speed : ℝ) (N : ℕ) (k : Vertex → VertexKind) (o b : TimeOrder)
    (p : Kernel.E × Kernel.E) (u v : ℝ) : ℂ :=
  let gamma := physicalGamma m hbar speed
  let e := Kernel.massiveFrequency gamma p.1
  let f := Kernel.massiveFrequency gamma p.2
  let d := internalFirstDerivative c o e
  let a := internalFirstDerivative c b f
  unnormalizedWeight W m hbar speed N*covarianceConversion c^2*
    localVertex (k (roleMap W x)) gamma (W.leg (roleMap W x)).field d*
    localVertex (k (roleMap W z)) gamma (W.leg (roleMap W z)).field (-d)*
    localVertex (k (roleMap W w)) gamma (W.leg (roleMap W w)).field a*
    localVertex (k (roleMap W y)) gamma (W.leg (roleMap W y)).field (-a)*
    stationaryPhase gamma (W.leg (roleMap W x)).field (orderSign o*u)*
    greenBranch c o e (orderSign o*u)*
    stationaryPhase gamma (W.leg (roleMap W w)).field (orderSign b*v)*
    greenBranch c b f (orderSign b*v)

def fullLocalCanonicalPoint (W : SelectedGraph) (c : CovarianceConvention)
    (m hbar speed G M R : ℝ) (centers : Fin 4 → Source.Space)
    (i j : Fin 4) (N : ℕ) (k : Vertex → VertexKind) (o b : TimeOrder)
    (p : Kernel.E × Kernel.E) (u v : ℝ) (q : Vertex → Source.Space) : ℂ :=
  graphCanonicalTimeFactor W c m hbar speed N k o b p u v*
    graphSpatialWaves W G M R centers i j p q

theorem full_local_spatial_integrable {G M R : ℝ}
    (centers : Fin 4 → Source.Space) (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (W : SelectedGraph) (c : CovarianceConvention) (m hbar speed : ℝ)
    (i j : Fin 4) (N : ℕ) (k : Vertex → VertexKind) (o b : TimeOrder)
    (p : Kernel.E × Kernel.E) (u v : ℝ) :
    Integrable (fullLocalCanonicalPoint W c m hbar speed G M R centers i j N k o b p u v)
      spatialCube :=
  (graph_spatial_waves_integrable centers hG hM hR W i j p).const_mul _

theorem full_local_spatial_return (W : SelectedGraph) (c : CovarianceConvention)
    (m hbar speed G M R : ℝ) (centers : Fin 4 → Source.Space)
    (i j : Fin 4) (N : ℕ) (k : Vertex → VertexKind) (o b : TimeOrder)
    (p : Kernel.E × Kernel.E) (u v : ℝ) :
    (∫ q,fullLocalCanonicalPoint W c m hbar speed G M R centers i j N k o b p u v q
      ∂spatialCube)=sourceMarkedPoint W c m hbar speed G M R centers i j N k o b p u v := by
  change (∫ q,graphCanonicalTimeFactor W c m hbar speed N k o b p u v*
    graphSpatialWaves W G M R centers i j p q ∂spatialCube)=_
  rw [integral_const_mul,graph_spatial_waves_integral]
  unfold graphCanonicalTimeFactor sourceMarkedPoint
  ring

/-- Final independent local source integral. Order is fixed and paid:
four spatial source vertices at fixed spatial frequencies; canonical
ordered time triangles;16 local Eq44 choices; completed L1 spectral
pair;24 physical labeled graphs with their ORIGINAL Dyson1/24. -/
def fullLocalCanonicalOrbit (c : CovarianceConvention) (m hbar speed G M R L : ℝ)
    (centers : Fin 4 → Source.Space) (i j : Fin 4) (N : ℕ) : ℂ :=
  ∑ W : SelectedGraph,∫ p : Kernel.E × Kernel.E,
    (∑ k : Vertex → VertexKind,∑ o : TimeOrder,∑ b : TimeOrder,
      ∫ t in (0:ℝ)..L,∫ s in (0:ℝ)..t,∫ a in (0:ℝ)..L,∫ d in (0:ℝ)..a,
        ∫ q,fullLocalCanonicalPoint W c m hbar speed G M R centers i j N k o b p
          (t-s) (a-d) q ∂spatialCube)
    ∂((volume:Measure Kernel.E).prod volume)

theorem full_local_orbit_source_return (c : CovarianceConvention) (m hbar speed G M R L : ℝ)
    (centers : Fin 4 → Source.Space) (i j : Fin 4) (N : ℕ) :
    fullLocalCanonicalOrbit c m hbar speed G M R L centers i j N=
      sourceCanonicalOrbit c m hbar speed G M R L centers i j N := by
  unfold fullLocalCanonicalOrbit sourceCanonicalOrbit sourceCanonicalSpectrum sourceMarkedTime
  simp_rw [full_local_spatial_return]

/-- Exact requested original-source return, for all natural occupations
including0,1, on the supplied stationary selected-term prescription.
No desired coefficient or equivalent integral equality is a hypothesis. -/
theorem actual_local_canonical_momentum_return {m hbar speed G M R L : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hc : 0 < speed) (hL : 0 ≤ L)
    (centers : Fin 4 → Source.Space) (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (i j : Fin 4) (_hsep : 2*R < dist (centers i) (centers j)) (N : ℕ) :
    fullLocalCanonicalOrbit .literal m hbar speed G M R L centers i j N=
      sourceQ m hbar speed N*
        (Momentum.sourceMomentumLine centers hG hM hR (div_pos (mul_pos hm hc) hh) hL i j)^2 ∧
    fullLocalCanonicalOrbit .hamiltonian m hbar speed G M R L centers i j N=
      -sourceQ m hbar speed N*
        (star (Momentum.sourceMomentumLine centers hG hM hR
          (div_pos (mul_pos hm hc) hh) hL i j))^2 := by
  rw [full_local_orbit_source_return,full_local_orbit_source_return]
  exact source_canonical_orbit_return hm hh hc hL centers hG hM hR i j N

/-- Only the true contact vanishes on actual normalized disjoint packets.
The nonlocal D(0) cusp and finite-window endpoints remain in offOperator. -/
theorem actual_source_contact_return {G M R gamma L : ℝ}
    (centers : Fin 4 → Source.Space) (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (hg : 0 < gamma) (hL : 0 ≤ L) (i j : Fin 4)
    (hsep : 2*R < dist (centers i) (centers j)) :
    Momentum.sourceMomentumLine centers hG hM hR hg hL i j=
      ⟪Source.vertex centers hG hM hR j,
        Momentum.offOperator gamma L hg hL (Source.vertex centers hG hM hR i)⟫_ℂ := by
  rw [source_line_value,Momentum.momentumLine_contact_split hg hL,
    Momentum.actual_vertices_orthogonal centers hG hM hR i j hsep,mul_zero,add_zero]

/-- Derivative marking changes no external field charge. The printed
unbalanced external word consequently still has zero diagonal readout. -/
theorem printed_derivative_word_zero (n m : ℕ) (coeff : ℂ) :
    coeff*diagonal printedData n m=0 := by rw [printed_diagonal,mul_zero]

/-- Explicit reuse of the accepted genuine same-field source Fock
isometry. The graph word's occupation readout really is the symmetric
Fock matrix element on the normalized disjoint source modes. -/
theorem graph_source_fock_readout {R : ℝ} (A B : Source.Space)
    (hR : 0 < R) (hsep : 2*R < dist A B) (W : SelectedGraph) (N : ℕ) :
    graphDiagonal W N N=
      inner ℂ
        (SourceModeFockIsometry.finiteEmbedding
          (SourceModeFockIsometry.finiteSource R A B (ActualOccupationWickReturn.ket N N)))
        (SourceModeFockIsometry.finiteEmbedding
          (SourceModeFockIsometry.balancedFinite (Source.packet R A) (Source.packet R B)
            (SourceModeFockIsometry.finiteSource R A B (ActualOccupationWickReturn.ket N N)))) := by
  rw [(SourceModeFockIsometry.actual_source_occupation_dictionary A B hR hsep N).1,
    actual_graph_diagonal]
  ring

end SixBirdsQGGR.Literature.CanonicalMomentumOrbit
end
