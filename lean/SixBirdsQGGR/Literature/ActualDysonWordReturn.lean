import SixBirdsQGGR.Literature.ActualDysonCCR
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/- Assembled from archived-development-record -/
/-! Actual inverse particle block from the SAME source Nambu trajectory.
Original q<1 supplies the needed strict smallness; no symplecticity,
invertibility, K, positivity or target-equivalent premise is supplied.
SOURCE ONLY: ROOT alone compiles. No nonzero vacuum claim. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Topology
open Set MeasureTheory

namespace SixBirdsQGGR.Literature.ActualDysonWordReturn.InverseBlock
open ActualGaussianCore ActualQuadraticCore ActualDysonEvolution ActualDysonCCR

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

def particleTrajectory (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    (f : ι → ℂ) (t : ℝ) (i : NambuIndex ι) : ℂ :=
  ∑ j, probeFundamental ι c g hbar t i (.inl j) * f j

/-- The literal alpha block of the actual constructed probe matrix. -/
def particleBlock (c : ℝ → Alphabet ι → ℂ) (g hbar T : ℝ) :
    (ι → ℂ) →ₗ[ℂ] (ι → ℂ) where
  toFun f i := particleTrajectory ι c g hbar f T (.inl i)
  map_add' f h := by
    funext i
    simp (config := {congrConsts := false}) [particleTrajectory,mul_add,Finset.sum_add_distrib]
  map_smul' z f := by
    funext i
    simp (config := {congrConsts := false}) only [particleTrajectory,Pi.smul_apply,smul_eq_mul,
      RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

private theorem trajectory_initial (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ) (f : ι → ℂ) :
    particleTrajectory ι c g hbar f 0 = Sum.elim f (fun _ => 0) := by
  funext i
  cases i <;> simp (config := {congrConsts := false}) [particleTrajectory,probeFundamental_initial]

private theorem trajectory_initial_norm (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ) (f : ι → ℂ) :
    ‖particleTrajectory ι c g hbar f 0‖ = ‖f‖ := by
  rw [trajectory_initial]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr
    intro i
    cases i with
    | inl i => exact norm_le_pi_norm f i
    | inr i => simp (config := {congrConsts := false})
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (Sum.elim f (fun _ : ι => (0 : ℂ))))).mpr
    intro i
    exact norm_le_pi_norm (Sum.elim f (fun _ : ι => (0 : ℂ))) (.inl i)

private theorem trajectory_continuousOn (c : ℝ → Alphabet ι → ℂ)
    (hc : ∀ e, Continuous (fun t => c t e))
    {H T : ℝ} (hH : 0≤H) (hT : 0≤T)
    (hb : ∀ e t, t∈Icc 0 T → ‖c t e‖≤H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T<1) (f : ι → ℂ) :
    ContinuousOn (particleTrajectory ι c g hbar f) (Icc 0 T) := by
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_finset_sum
  intro j _
  have hj := nambuPairing_continuousOn ι c hc hH hT hb g hbar hq
    (probeLeft ι (.inl j)) (probeRight ι (.inl j))
  exact ((continuous_apply i).comp_continuousOn hj).mul continuousOn_const

private theorem trajectory_hasDerivAt (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ)
    (hc : ∀ e, Continuous (fun t => sourceCoefficient ι A B C nu t e))
    (hsym : ∀ t e, star (sourceCoefficient ι A B C nu t e)=
      sourceCoefficient ι A B C nu t (adjointLetter ι e))
    {H T t : ℝ} (hH : 0≤H)
    (hb : ∀ e u, u∈Icc 0 T → ‖sourceCoefficient ι A B C nu u e‖≤H)
    (ht : t∈Ioo 0 T) (g hbar : ℝ) (hq : radiusParameter ι g hbar H T<1)
    (f : ι → ℂ) :
    HasDerivAt (particleTrajectory ι (sourceCoefficient ι A B C nu) g hbar f)
      (rate g hbar • matrixAction (nambuMatrix ι (A t) (B t) (C t))
        (particleTrajectory ι (sourceCoefficient ι A B C nu) g hbar f t)) t := by
  let c := sourceCoefficient ι A B C nu
  apply hasDerivAt_pi.mpr
  intro i
  have hcols : ∀ j : ι,
      HasDerivAt (fun s => probeFundamental ι c g hbar s i (.inl j) * f j)
        ((rate g hbar * (∑ k, nambuMatrix ι (A t) (B t) (C t) i k *
          probeFundamental ι c g hbar t k (.inl j))) * f j) t := by
    intro j
    exact (hasDerivAt_pi.mp (probeFundamental_column_hasDerivAt ι A B C nu hc hsym
      hH hb ht g hbar hq (.inl j)) i).mul_const _
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hcols j)
  have he : (∑ j, (rate g hbar * (∑ k, nambuMatrix ι (A t) (B t) (C t) i k *
      probeFundamental ι c g hbar t k (.inl j))) * f j) =
      rate g hbar * (∑ k, nambuMatrix ι (A t) (B t) (C t) i k *
        particleTrajectory ι c g hbar f t k) := by
    simp (config := {congrConsts := false}) only [particleTrajectory,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he] at hs
  exact hs

/-- No stronger radius: original q already bounds TWICE the finite ODE
operator budget. This is stronger information than the parent's a<1 lemma. -/
private theorem twice_nambu_radius_small {g hbar H T : ℝ} (hH : 0≤H) (hT : 0≤T)
    (hq : radiusParameter ι g hbar H T<1) :
    2*((‖rate g hbar‖*(Fintype.card (NambuIndex ι) : ℝ)*H)*T)<1 := by
  have hcard : (Fintype.card (NambuIndex ι) : ℝ) ≤
      (Fintype.card (Alphabet ι) : ℝ) := by
    exact_mod_cast Fintype.card_le_of_injective (nambuAlphabetInjection ι)
      (nambuAlphabetInjection_injective ι)
  apply lt_of_le_of_lt _ hq
  calc
    _ ≤ 2*((‖rate g hbar‖*(Fintype.card (Alphabet ι) : ℝ)*H)*T) := by gcongr
    _ = _ := by unfold radiusParameter; ring

/-- Actual kernel exclusion for the particle block, proved from its own
constructed trajectory and FTC. No symplecticity or block positivity input. -/
theorem particleBlock_kernel_zero (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ)
    (hc : ∀ e, Continuous (fun t => sourceCoefficient ι A B C nu t e))
    (hsym : ∀ t e, star (sourceCoefficient ι A B C nu t e)=
      sourceCoefficient ι A B C nu t (adjointLetter ι e))
    {H T : ℝ} (hH : 0≤H) (hT : 0≤T)
    (hb : ∀ e t, t∈Icc 0 T → ‖sourceCoefficient ι A B C nu t e‖≤H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T<1) (f : ι → ℂ)
    (hker : particleBlock ι (sourceCoefficient ι A B C nu) g hbar T f=0) : f=0 := by
  let c := sourceCoefficient ι A B C nu
  let z := particleTrajectory ι c g hbar f
  let K : ℝ := ‖rate g hbar‖*(Fintype.card (NambuIndex ι) : ℝ)*H
  let z' := fun t => rate g hbar • matrixAction (nambuMatrix ι (A t) (B t) (C t)) (z t)
  have hK : 0≤K := by dsimp [K]; positivity
  have hsmall : 2*(K*T)<1 := twice_nambu_radius_small ι hH hT hq
  have hz : ContinuousOn z (Icc 0 T) := trajectory_continuousOn ι c hc hH hT hb g hbar hq f
  have hz' : ContinuousOn z' (Icc 0 T) :=
    (matrixAction_continuousOn (nambuMatrix_continuousOn ι A B C nu hc T) hz).const_smul _
  have hd : ∀ t∈Ioo 0 T, HasDerivAt z (z' t) t :=
    fun t ht => trajectory_hasDerivAt ι A B C nu hc hsym hH hb ht g hbar hq f
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) T).Nonempty from ⟨0,le_rfl,hT⟩) hz.norm
  have hint : ∀ t∈Icc 0 T, ‖z t-z 0‖≤(K*‖z u‖)*t := by
    intro t ht
    have hcont := hz.mono (show Icc 0 t⊆Icc 0 T from fun s hs => ⟨hs.1,hs.2.trans ht.2⟩)
    have hcont' := hz'.mono (show Icc 0 t⊆Icc 0 T from fun s hs => ⟨hs.1,hs.2.trans ht.2⟩)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont
      (fun s hs => hd s ⟨hs.1,lt_of_lt_of_le hs.2 ht.2⟩)
      (hcont'.intervalIntegrable_of_Icc ht.1)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := t) (C := K*‖z u‖) (f := z') (fun s hs => by
        have hsT : s∈Icc 0 T := by
          rw [uIoc_of_le ht.1] at hs
          exact ⟨le_of_lt hs.1,hs.2.trans ht.2⟩
        calc
          _ = ‖rate g hbar‖ * ‖matrixAction (nambuMatrix ι (A s) (B s) (C s)) (z s)‖ :=
            norm_smul _ _
          _ ≤ ‖rate g hbar‖ * ((Fintype.card (NambuIndex ι) : ℝ)*H*‖z s‖) :=
            mul_le_mul_of_nonneg_left
              (matrixAction_norm hH (nambuMatrix_bound ι A B C nu hb hsT) _) (norm_nonneg _)
          _ = K*‖z s‖ := by dsimp [K]; ring
          _ ≤ K*‖z u‖ := mul_le_mul_of_nonneg_left (hmax hsT) hK)
    rw [hFTC] at hnorm
    simpa (config := {congrConsts := false}) only [sub_zero,abs_of_nonneg ht.1] using hnorm
  have hseed : ‖z 0‖=‖f‖ := trajectory_initial_norm ι c g hbar f
  have hf : ‖f‖≤(K*‖z u‖)*T := by
    apply le_trans _ (hint T ⟨hT,le_rfl⟩)
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg (z T-z 0))).mpr
    intro i
    have he : z T (.inl i)=0 := congrFun hker i
    have hi : z 0 (.inl i)=f i := congrFun (trajectory_initial ι c g hbar f) (.inl i)
    calc
      _ = ‖(z T-z 0) (.inl i)‖ := by simp (config := {congrConsts := false}) only [Pi.sub_apply,he,hi,zero_sub,norm_neg]
      _ ≤ _ := norm_le_pi_norm (z T-z 0) (.inl i)
  have hM : ‖z u‖≤‖f‖+(K*‖z u‖)*T := by
    calc
      _ = ‖(z u-z 0)+z 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖z u-z 0‖+‖z 0‖ := norm_add_le _ _
      _ ≤ (K*‖z u‖)*u+‖f‖ := add_le_add (hint u hu) (le_of_eq hseed)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hu.2 (mul_nonneg hK (norm_nonneg (z u)))]
  have hM0 : ‖z u‖=0 := by
    by_contra hn
    have hp : 0<‖z u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
    have hle : ‖z u‖≤(2*(K*T))*‖z u‖ := by nlinarith [hf,hM]
    exact (not_lt_of_ge hle) (by simpa (config := {congrConsts := false}) only [one_mul] using mul_lt_mul_of_pos_right hsmall hp)
  apply norm_eq_zero.mp
  exact le_antisymm (by simpa (config := {congrConsts := false}) only [hM0,mul_zero,zero_mul] using hf) (norm_nonneg _)

theorem particleBlock_injective (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ)
    (hc : ∀ e, Continuous (fun t => sourceCoefficient ι A B C nu t e))
    (hsym : ∀ t e, star (sourceCoefficient ι A B C nu t e)=
      sourceCoefficient ι A B C nu t (adjointLetter ι e))
    {H T : ℝ} (hH : 0≤H) (hT : 0≤T)
    (hb : ∀ e t, t∈Icc 0 T → ‖sourceCoefficient ι A B C nu t e‖≤H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T<1) :
    Function.Injective (particleBlock ι (sourceCoefficient ι A B C nu) g hbar T) := by
  intro f h hfh
  apply sub_eq_zero.mp
  apply particleBlock_kernel_zero ι A B C nu hc hsym hH hT hb g hbar hq (f-h)
  rw [map_sub,hfh,sub_self]

/-- Literal finite conjugate-transpose pairing, not a symplectic assumption. -/
private theorem block_pairing (c : ℝ → Alphabet ι → ℂ) (g hbar T : ℝ) (f y : ι → ℂ) :
    (∑ i, star (f i) * particleBlock ι c g hbar T y i) =
      ∑ j, star (creationBlock ι true c g hbar T f j) * y j := by
  simp (config := {congrConsts := false}) only [particleBlock,particleTrajectory,creationBlock,
    LinearMap.coe_mk,AddHom.coe_mk,if_true,star_sum,star_mul,star_star,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem creationBlock_injective (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ)
    (hc : ∀ e, Continuous (fun t => sourceCoefficient ι A B C nu t e))
    (hsym : ∀ t e, star (sourceCoefficient ι A B C nu t e)=
      sourceCoefficient ι A B C nu t (adjointLetter ι e))
    {H T : ℝ} (hH : 0≤H) (hT : 0≤T)
    (hb : ∀ e t, t∈Icc 0 T → ‖sourceCoefficient ι A B C nu t e‖≤H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T<1) :
    Function.Injective (creationBlock ι true (sourceCoefficient ι A B C nu) g hbar T) := by
  let c := sourceCoefficient ι A B C nu
  have hsurj : Function.Surjective (particleBlock ι c g hbar T) :=
    LinearMap.injective_iff_surjective.mp
      (particleBlock_injective ι A B C nu hc hsym hH hT hb g hbar hq)
  have hzero : ∀ f, creationBlock ι true c g hbar T f=0 → f=0 := by
    intro f hf
    funext i
    obtain ⟨y,hy⟩ := hsurj (Pi.single i 1)
    have hpair := block_pairing ι c g hbar T f y
    rw [hy,hf] at hpair
    have hi : star (f i)=0 := by simpa (config := {congrConsts := false}) [Pi.single_apply] using hpair
    exact star_eq_zero.mp hi
  intro f h he
  apply sub_eq_zero.mp
  apply hzero (f-h)
  rw [map_sub,he,sub_self]

/-- Canonical K is an actual inverse of the earned injective finite block;
there is no invertibility/K premise in this constructor. -/
def actualK (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ)
    (hc : ∀ e, Continuous (fun t => sourceCoefficient ι A B C nu t e))
    (hsym : ∀ t e, star (sourceCoefficient ι A B C nu t e)=
      sourceCoefficient ι A B C nu t (adjointLetter ι e))
    {H T : ℝ} (hH : 0≤H) (hT : 0≤T)
    (hb : ∀ e t, t∈Icc 0 T → ‖sourceCoefficient ι A B C nu t e‖≤H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T<1) : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) :=
  (LinearEquiv.ofInjectiveEndo
    (creationBlock ι true (sourceCoefficient ι A B C nu) g hbar T)
    (creationBlock_injective ι A B C nu hc hsym hH hT hb g hbar hq)).symm.toLinearMap

theorem creationBlock_actualK (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ)
    (hc : ∀ e, Continuous (fun t => sourceCoefficient ι A B C nu t e))
    (hsym : ∀ t e, star (sourceCoefficient ι A B C nu t e)=
      sourceCoefficient ι A B C nu t (adjointLetter ι e))
    {H T : ℝ} (hH : 0≤H) (hT : 0≤T)
    (hb : ∀ e t, t∈Icc 0 T → ‖sourceCoefficient ι A B C nu t e‖≤H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T<1) (f : ι → ℂ) :
    creationBlock ι true (sourceCoefficient ι A B C nu) g hbar T
      (actualK ι A B C nu hc hsym hH hT hb g hbar hq f)=f :=
  (LinearEquiv.ofInjectiveEndo
    (creationBlock ι true (sourceCoefficient ι A B C nu) g hbar T)
    (creationBlock_injective ι A B C nu hc hsym hH hT hb g hbar hq)).apply_symm_apply f

theorem actual_source_condition_word (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ)
    (hc : ∀ e, Continuous (fun t => sourceCoefficient ι A B C nu t e))
    (hsym : ∀ t e, star (sourceCoefficient ι A B C nu t e)=
      sourceCoefficient ι A B C nu t (adjointLetter ι e))
    {H T : ℝ} (hH : 0≤H) (hT : 0≤T)
    (hb : ∀ e t, t∈Icc 0 T → ‖sourceCoefficient ι A B C nu t e‖≤H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T<1) (fs : List (ι → ℂ)) :
    condition ι (dysonUnitary ι (sourceCoefficient ι A B C nu) hc hsym hH hT hb g hbar hq)
      (wordCore ι fs) =
      vacuumFactor ι (dysonUnitary ι (sourceCoefficient ι A B C nu) hc hsym hH hT hb g hbar hq) •
        wordRaw ι (fs.map (actualK ι A B C nu hc hsym hH hT hb g hbar hq)) :=
  ActualGaussianCore.condition_word ι _ _ _ _
    (creationBlock_actualK ι A B C nu hc hsym hH hT hb g hbar hq)
    (actual_source_CreationCCR ι A B C nu hc hsym hH hT hb g hbar hq)
    (Charge.dysonUnitary_vacuumCharge ι (sourceCoefficient ι A B C nu) hc hsym hH hT hb g hbar hq) fs

theorem actual_source_condition_word_actual_coordinates
    (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ)
    (hc : ∀ e, Continuous (fun t => sourceCoefficient ι A B C nu t e))
    (hsym : ∀ t e, star (sourceCoefficient ι A B C nu t e)=
      sourceCoefficient ι A B C nu t (adjointLetter ι e))
    {H T : ℝ} (hH : 0≤H) (hT : 0≤T)
    (hb : ∀ e t, t∈Icc 0 T → ‖sourceCoefficient ι A B C nu t e‖≤H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T<1) (fs : List (ι → ℂ)) (p : Occ ι) :
    dysonUnitary ι (sourceCoefficient ι A B C nu) hc hsym hH hT hb g hbar hq
      (inclusion ι (pin ι (wordCore ι fs))) (p,0) =
      vacuumFactor ι (dysonUnitary ι (sourceCoefficient ι A B C nu) hc hsym hH hT hb g hbar hq) *
        wordCore ι (fs.map (actualK ι A B C nu hc hsym hH hT hb g hbar hq)) p :=
  ActualGaussianCore.condition_word_actual_coordinates ι _ _ _ _
    (creationBlock_actualK ι A B C nu hc hsym hH hT hb g hbar hq)
    (actual_source_CreationCCR ι A B C nu hc hsym hH hT hb g hbar hq)
    (Charge.dysonUnitary_vacuumCharge ι (sourceCoefficient ι A B C nu) hc hsym hH hT hb g hbar hq) fs p

section GlobalSource
variable (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ)
    (hAc : ∀ i j, Continuous (fun t => A t i j))
    (hBc : ∀ i j, Continuous (fun t => B t i j))
    (hCc : ∀ i j, Continuous (fun t => C t i j)) (hnuc : Continuous nu)
    (hA : ∀ t i j, star (A t i j)=A t j i)
    (hB : ∀ t i j, star (B t i j)=B t j i)
    {H T : ℝ} (hH : 0≤H) (hT : 0≤T)
    (hb : ∀ e t, t∈Icc 0 T → ‖sourceCoefficient ι A B C nu t e‖≤H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T<1)

def sourceK : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) :=
  actualK ι A B C nu (sourceCoefficient_continuous ι A B C nu hAc hBc hCc hnuc)
    (sourceCoefficient_adjoint ι A B C nu hA hB) hH hT hb g hbar hq

theorem sourceK_rightInverse (f : ι → ℂ) :
    creationBlock ι true (sourceCoefficient ι A B C nu) g hbar T
      (sourceK ι A B C nu hAc hBc hCc hnuc hA hB hH hT hb g hbar hq f)=f :=
  creationBlock_actualK ι A B C nu (sourceCoefficient_continuous ι A B C nu hAc hBc hCc hnuc)
    (sourceCoefficient_adjoint ι A B C nu hA hB) hH hT hb g hbar hq f

theorem sourceDysonUnitary_condition_word (fs : List (ι → ℂ)) :
    condition ι (sourceDysonUnitary ι A B C nu hAc hBc hCc hnuc hA hB hH hT hb g hbar hq)
      (wordCore ι fs) =
      vacuumFactor ι (sourceDysonUnitary ι A B C nu hAc hBc hCc hnuc hA hB hH hT hb g hbar hq) •
        wordRaw ι (fs.map (sourceK ι A B C nu hAc hBc hCc hnuc hA hB hH hT hb g hbar hq)) :=
  actual_source_condition_word ι A B C nu (sourceCoefficient_continuous ι A B C nu hAc hBc hCc hnuc)
    (sourceCoefficient_adjoint ι A B C nu hA hB) hH hT hb g hbar hq fs

theorem sourceDysonUnitary_condition_word_actual_coordinates
    (fs : List (ι → ℂ)) (p : Occ ι) :
    sourceDysonUnitary ι A B C nu hAc hBc hCc hnuc hA hB hH hT hb g hbar hq
      (inclusion ι (pin ι (wordCore ι fs))) (p,0) =
      vacuumFactor ι (sourceDysonUnitary ι A B C nu hAc hBc hCc hnuc hA hB hH hT hb g hbar hq) *
        wordCore ι (fs.map (sourceK ι A B C nu hAc hBc hCc hnuc hA hB hH hT hb g hbar hq)) p :=
  actual_source_condition_word_actual_coordinates ι A B C nu
    (sourceCoefficient_continuous ι A B C nu hAc hBc hCc hnuc)
    (sourceCoefficient_adjoint ι A B C nu hA hB) hH hT hb g hbar hq fs p
end GlobalSource

section IntervalSource
variable (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ) {H T : ℝ} (hH : 0≤H) (hT : 0≤T)
    (hAc : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 T))
    (hBc : ∀ i j, ContinuousOn (fun t => B t i j) (Icc 0 T))
    (hCc : ∀ i j, ContinuousOn (fun t => C t i j) (Icc 0 T))
    (hnuc : ContinuousOn nu (Icc 0 T))
    (hA : ∀ t, t∈Icc 0 T → ∀ i j, star (A t i j)=A t j i)
    (hB : ∀ t, t∈Icc 0 T → ∀ i j, star (B t i j)=B t j i)
    (hb : ∀ e t, t∈Icc 0 T → ‖sourceCoefficient ι A B C nu t e‖≤H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T<1)

private def clampMatrix (M : ℝ → ι → ι → ℂ) (T : ℝ) : ℝ → ι → ι → ℂ :=
  fun s => M (intervalTime T s)
private def clampNu (nu : ℝ → ℝ) (T : ℝ) : ℝ → ℝ := fun s => nu (intervalTime T s)

include hT hAc hBc hCc hnuc in
private theorem clamped_continuous :
    ∀ e, Continuous (fun s => sourceCoefficient ι (clampMatrix ι A T)
      (clampMatrix ι B T) (clampMatrix ι C T) (clampNu nu T) s e) :=
  intervalCoefficient_continuous ι (sourceCoefficient ι A B C nu) hT
    (sourceCoefficient_continuousOn ι A B C nu hAc hBc hCc hnuc)

include hT hA hB in
private theorem clamped_adjoint :
    ∀ s e, star (sourceCoefficient ι (clampMatrix ι A T) (clampMatrix ι B T)
      (clampMatrix ι C T) (clampNu nu T) s e) =
      sourceCoefficient ι (clampMatrix ι A T) (clampMatrix ι B T)
        (clampMatrix ι C T) (clampNu nu T) s (adjointLetter ι e) :=
  sourceCoefficient_adjoint ι (clampMatrix ι A T) (clampMatrix ι B T)
    (clampMatrix ι C T) (clampNu nu T)
    (fun s i j => hA (intervalTime T s) (intervalTime_mem hT s) i j)
    (fun s i j => hB (intervalTime T s) (intervalTime_mem hT s) i j)

include hT hb in
private theorem clamped_bound : ∀ e s, s∈Icc 0 T →
    ‖sourceCoefficient ι (clampMatrix ι A T) (clampMatrix ι B T)
      (clampMatrix ι C T) (clampNu nu T) s e‖≤H :=
  fun e s _ => hb e (intervalTime T s) (intervalTime_mem hT s)

def sourceIntervalK : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) :=
  actualK ι (clampMatrix ι A T) (clampMatrix ι B T) (clampMatrix ι C T) (clampNu nu T)
    (clamped_continuous ι A B C nu hT hAc hBc hCc hnuc)
    (clamped_adjoint ι A B C nu hT hA hB) hH hT
    (clamped_bound ι A B C nu hT hb) g hbar hq

theorem sourceIntervalK_rightInverse (f : ι → ℂ) :
    creationBlock ι true (intervalCoefficient ι (sourceCoefficient ι A B C nu) T) g hbar T
      (sourceIntervalK ι A B C nu hH hT hAc hBc hCc hnuc hA hB hb g hbar hq f)=f :=
  creationBlock_actualK ι (clampMatrix ι A T) (clampMatrix ι B T) (clampMatrix ι C T) (clampNu nu T)
    (clamped_continuous ι A B C nu hT hAc hBc hCc hnuc)
    (clamped_adjoint ι A B C nu hT hA hB) hH hT
    (clamped_bound ι A B C nu hT hb) g hbar hq f

theorem sourceDysonUnitaryOnInterval_condition_word (fs : List (ι → ℂ)) :
    condition ι (sourceDysonUnitaryOnInterval ι A B C nu hH hT
      hAc hBc hCc hnuc hA hB hb g hbar hq) (wordCore ι fs) =
      vacuumFactor ι (sourceDysonUnitaryOnInterval ι A B C nu hH hT
        hAc hBc hCc hnuc hA hB hb g hbar hq) •
        wordRaw ι (fs.map (sourceIntervalK ι A B C nu hH hT hAc hBc hCc hnuc hA hB hb g hbar hq)) :=
  actual_source_condition_word ι (clampMatrix ι A T) (clampMatrix ι B T) (clampMatrix ι C T) (clampNu nu T)
    (clamped_continuous ι A B C nu hT hAc hBc hCc hnuc)
    (clamped_adjoint ι A B C nu hT hA hB) hH hT
    (clamped_bound ι A B C nu hT hb) g hbar hq fs

theorem sourceDysonUnitaryOnInterval_condition_word_actual_coordinates
    (fs : List (ι → ℂ)) (p : Occ ι) :
    sourceDysonUnitaryOnInterval ι A B C nu hH hT hAc hBc hCc hnuc hA hB hb g hbar hq
      (inclusion ι (pin ι (wordCore ι fs))) (p,0) =
      vacuumFactor ι (sourceDysonUnitaryOnInterval ι A B C nu hH hT
        hAc hBc hCc hnuc hA hB hb g hbar hq) *
        wordCore ι (fs.map (sourceIntervalK ι A B C nu hH hT hAc hBc hCc hnuc hA hB hb g hbar hq)) p :=
  actual_source_condition_word_actual_coordinates ι
    (clampMatrix ι A T) (clampMatrix ι B T) (clampMatrix ι C T) (clampNu nu T)
    (clamped_continuous ι A B C nu hT hAc hBc hCc hnuc)
    (clamped_adjoint ι A B C nu hT hA hB) hH hT
    (clamped_bound ι A B C nu hT hb) g hbar hq fs p
end IntervalSource

end SixBirdsQGGR.Literature.ActualDysonWordReturn.InverseBlock
end

/- Assembled from archived-development-record -/
/-! P6369 ASSEMBLY BODY: append AFTER P6368 in ROOT's ONE future
SixBirdsQGGR.Literature.ActualDysonWordReturn owner. ROOT uniformly renames
P6368's NEW namespace to ActualDysonWordReturn.InverseBlock first.
No helper import, supplied U/CCR/charge/inverse/recurrence or vacuum premise.
SOURCE ONLY: ROOT alone compiles and qualifies.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Topology
open Set MeasureTheory

namespace SixBirdsQGGR.Literature.ActualDysonWordReturn.SqueezedVacuum
open ActualGaussianCore ActualQuadraticCore ActualDysonEvolution ActualDysonCCR
open SixBirdsQGGR.Literature.ActualDysonWordReturn.InverseBlock

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

def antiparticleTrajectory (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    (f : ι → ℂ) (t : ℝ) (i : NambuIndex ι) : ℂ :=
  ∑ j, probeFundamental ι c g hbar t i (.inr j)*f j

/-- Actual delta, with its ORIGINAL row/column orientation. -/
def antiparticleBlock (c : ℝ → Alphabet ι → ℂ) (g hbar T : ℝ) :
    (ι → ℂ) →ₗ[ℂ] (ι → ℂ) where
  toFun f i := antiparticleTrajectory ι c g hbar f T (.inr i)
  map_add' f h := by
    funext i
    simp (config := {congrConsts := false}) [antiparticleTrajectory,mul_add,Finset.sum_add_distrib]
  map_smul' z f := by
    funext i
    simp (config := {congrConsts := false}) only [antiparticleTrajectory,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

def pairBlock (c : ℝ → Alphabet ι → ℂ) (g hbar T : ℝ) :
    (ι → ℂ) →ₗ[ℂ] (ι → ℂ) where
  toFun f i := antiparticleTrajectory ι c g hbar f T (.inl i)
  map_add' f h := by
    funext i
    simp (config := {congrConsts := false}) [antiparticleTrajectory,mul_add,Finset.sum_add_distrib]
  map_smul' z f := by
    funext i
    simp (config := {congrConsts := false}) only [antiparticleTrajectory,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

private theorem antiparticle_initial (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ) (f : ι → ℂ) :
    antiparticleTrajectory ι c g hbar f 0=Sum.elim (fun _ => 0) f := by
  funext i
  cases i <;> simp (config := {congrConsts := false}) [antiparticleTrajectory,probeFundamental_initial]

private theorem antiparticle_initial_norm (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ) (f : ι → ℂ) :
    ‖antiparticleTrajectory ι c g hbar f 0‖=‖f‖ := by
  rw [antiparticle_initial]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr
    intro i
    cases i with
    | inl i => simp (config := {congrConsts := false})
    | inr i => exact norm_le_pi_norm f i
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (Sum.elim (fun _ : ι => (0 : ℂ)) f))).mpr
    intro i
    exact norm_le_pi_norm (Sum.elim (fun _ : ι => (0 : ℂ)) f) (.inr i)

private theorem antiparticle_continuousOn (c : ℝ → Alphabet ι → ℂ)
    (hc : ∀ e, Continuous (fun t => c t e))
    {H T : ℝ} (hH : 0≤H) (hT : 0≤T)
    (hb : ∀ e t, t∈Icc 0 T → ‖c t e‖≤H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T<1) (f : ι → ℂ) :
    ContinuousOn (antiparticleTrajectory ι c g hbar f) (Icc 0 T) := by
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_finset_sum
  intro j _
  have hj := nambuPairing_continuousOn ι c hc hH hT hb g hbar hq
    (probeLeft ι (.inr j)) (probeRight ι (.inr j))
  exact ((continuous_apply i).comp_continuousOn hj).mul continuousOn_const

private theorem antiparticle_hasDerivAt (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ)
    (hc : ∀ e, Continuous (fun t => sourceCoefficient ι A B C nu t e))
    (hsym : ∀ t e, star (sourceCoefficient ι A B C nu t e)=
      sourceCoefficient ι A B C nu t (adjointLetter ι e))
    {H T t : ℝ} (hH : 0≤H)
    (hb : ∀ e u, u∈Icc 0 T → ‖sourceCoefficient ι A B C nu u e‖≤H)
    (ht : t∈Ioo 0 T) (g hbar : ℝ) (hq : radiusParameter ι g hbar H T<1)
    (f : ι → ℂ) :
    HasDerivAt (antiparticleTrajectory ι (sourceCoefficient ι A B C nu) g hbar f)
      (rate g hbar • matrixAction (nambuMatrix ι (A t) (B t) (C t))
        (antiparticleTrajectory ι (sourceCoefficient ι A B C nu) g hbar f t)) t := by
  let c := sourceCoefficient ι A B C nu
  apply hasDerivAt_pi.mpr
  intro i
  have hcols : ∀ j : ι,
      HasDerivAt (fun s => probeFundamental ι c g hbar s i (.inr j)*f j)
        ((rate g hbar*(∑ k, nambuMatrix ι (A t) (B t) (C t) i k*
          probeFundamental ι c g hbar t k (.inr j)))*f j) t := by
    intro j
    exact (hasDerivAt_pi.mp (probeFundamental_column_hasDerivAt ι A B C nu hc hsym
      hH hb ht g hbar hq (.inr j)) i).mul_const _
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hcols j)
  have he : (∑ j, (rate g hbar*(∑ k, nambuMatrix ι (A t) (B t) (C t) i k*
      probeFundamental ι c g hbar t k (.inr j)))*f j) =
      rate g hbar*(∑ k, nambuMatrix ι (A t) (B t) (C t) i k*
        antiparticleTrajectory ι c g hbar f t k) := by
    simp (config := {congrConsts := false}) only [antiparticleTrajectory,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he] at hs
  exact hs

private theorem twice_original_radius {g hbar H T : ℝ} (hH : 0≤H) (hT : 0≤T)
    (hq : radiusParameter ι g hbar H T<1) :
    2*((‖rate g hbar‖*(Fintype.card (NambuIndex ι) : ℝ)*H)*T)<1 := by
  have hcard : (Fintype.card (NambuIndex ι) : ℝ)≤(Fintype.card (Alphabet ι) : ℝ) := by
    exact_mod_cast Fintype.card_le_of_injective (nambuAlphabetInjection ι)
      (nambuAlphabetInjection_injective ι)
  apply lt_of_le_of_lt _ hq
  calc
    _ ≤ 2*((‖rate g hbar‖*(Fintype.card (Alphabet ι) : ℝ)*H)*T) := by gcongr
    _ = _ := by unfold radiusParameter; ring

/-- Delta kernel exclusion on its OWN actual trajectory, at the original
q<1. This is the antiparticle analogue of P6368's earned alpha argument. -/
theorem antiparticleBlock_kernel_zero (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ)
    (hc : ∀ e, Continuous (fun t => sourceCoefficient ι A B C nu t e))
    (hsym : ∀ t e, star (sourceCoefficient ι A B C nu t e)=
      sourceCoefficient ι A B C nu t (adjointLetter ι e))
    {H T : ℝ} (hH : 0≤H) (hT : 0≤T)
    (hb : ∀ e t, t∈Icc 0 T → ‖sourceCoefficient ι A B C nu t e‖≤H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T<1) (f : ι → ℂ)
    (hker : antiparticleBlock ι (sourceCoefficient ι A B C nu) g hbar T f=0) : f=0 := by
  let c := sourceCoefficient ι A B C nu
  let z := antiparticleTrajectory ι c g hbar f
  let K : ℝ := ‖rate g hbar‖*(Fintype.card (NambuIndex ι) : ℝ)*H
  let z' := fun t => rate g hbar • matrixAction (nambuMatrix ι (A t) (B t) (C t)) (z t)
  have hK : 0≤K := by dsimp [K]; positivity
  have hsmall : 2*(K*T)<1 := twice_original_radius ι hH hT hq
  have hz : ContinuousOn z (Icc 0 T) := antiparticle_continuousOn ι c hc hH hT hb g hbar hq f
  have hz' : ContinuousOn z' (Icc 0 T) :=
    (matrixAction_continuousOn (nambuMatrix_continuousOn ι A B C nu hc T) hz).const_smul _
  have hd : ∀ t∈Ioo 0 T, HasDerivAt z (z' t) t :=
    fun t ht => antiparticle_hasDerivAt ι A B C nu hc hsym hH hb ht g hbar hq f
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) T).Nonempty from ⟨0,le_rfl,hT⟩) hz.norm
  have hint : ∀ t∈Icc 0 T, ‖z t-z 0‖≤(K*‖z u‖)*t := by
    intro t ht
    have hcont := hz.mono (show Icc 0 t⊆Icc 0 T from fun s hs => ⟨hs.1,hs.2.trans ht.2⟩)
    have hcont' := hz'.mono (show Icc 0 t⊆Icc 0 T from fun s hs => ⟨hs.1,hs.2.trans ht.2⟩)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont
      (fun s hs => hd s ⟨hs.1,lt_of_lt_of_le hs.2 ht.2⟩)
      (hcont'.intervalIntegrable_of_Icc ht.1)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := t) (C := K*‖z u‖) (f := z') (fun s hs => by
        have hsT : s∈Icc 0 T := by
          rw [uIoc_of_le ht.1] at hs
          exact ⟨le_of_lt hs.1,hs.2.trans ht.2⟩
        calc
          _ = ‖rate g hbar‖*‖matrixAction (nambuMatrix ι (A s) (B s) (C s)) (z s)‖ :=
            norm_smul _ _
          _ ≤ ‖rate g hbar‖*((Fintype.card (NambuIndex ι) : ℝ)*H*‖z s‖) :=
            mul_le_mul_of_nonneg_left
              (matrixAction_norm hH (nambuMatrix_bound ι A B C nu hb hsT) _) (norm_nonneg _)
          _ = K*‖z s‖ := by dsimp [K]; ring
          _ ≤ K*‖z u‖ := mul_le_mul_of_nonneg_left (hmax hsT) hK)
    rw [hFTC] at hnorm
    simpa (config := {congrConsts := false}) only [sub_zero,abs_of_nonneg ht.1] using hnorm
  have hseed : ‖z 0‖=‖f‖ := antiparticle_initial_norm ι c g hbar f
  have hf : ‖f‖≤(K*‖z u‖)*T := by
    apply le_trans _ (hint T ⟨hT,le_rfl⟩)
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg (z T-z 0))).mpr
    intro i
    have he : z T (.inr i)=0 := congrFun hker i
    have hi : z 0 (.inr i)=f i := congrFun (antiparticle_initial ι c g hbar f) (.inr i)
    calc
      _ = ‖(z T-z 0) (.inr i)‖ := by simp (config := {congrConsts := false}) only [Pi.sub_apply,he,hi,zero_sub,norm_neg]
      _ ≤ _ := norm_le_pi_norm (z T-z 0) (.inr i)
  have hM : ‖z u‖≤‖f‖+(K*‖z u‖)*T := by
    calc
      _ = ‖(z u-z 0)+z 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖z u-z 0‖+‖z 0‖ := norm_add_le _ _
      _ ≤ (K*‖z u‖)*u+‖f‖ := add_le_add (hint u hu) (le_of_eq hseed)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hu.2 (mul_nonneg hK (norm_nonneg (z u)))]
  have hM0 : ‖z u‖=0 := by
    by_contra hn
    have hp : 0<‖z u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
    have hle : ‖z u‖≤(2*(K*T))*‖z u‖ := by nlinarith [hf,hM]
    exact (not_lt_of_ge hle) (by simpa (config := {congrConsts := false}) only [one_mul] using mul_lt_mul_of_pos_right hsmall hp)
  apply norm_eq_zero.mp
  exact le_antisymm (by simpa (config := {congrConsts := false}) only [hM0,mul_zero,zero_mul] using hf) (norm_nonneg _)

theorem antiparticleBlock_injective (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ)
    (hc : ∀ e, Continuous (fun t => sourceCoefficient ι A B C nu t e))
    (hsym : ∀ t e, star (sourceCoefficient ι A B C nu t e)=
      sourceCoefficient ι A B C nu t (adjointLetter ι e))
    {H T : ℝ} (hH : 0≤H) (hT : 0≤T)
    (hb : ∀ e t, t∈Icc 0 T → ‖sourceCoefficient ι A B C nu t e‖≤H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T<1) :
    Function.Injective (antiparticleBlock ι (sourceCoefficient ι A B C nu) g hbar T) := by
  intro f h he
  apply sub_eq_zero.mp
  apply antiparticleBlock_kernel_zero ι A B C nu hc hsym hH hT hb g hbar hq (f-h)
  rw [map_sub,he,sub_self]

def deltaInverse (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ)
    (hc : ∀ e, Continuous (fun t => sourceCoefficient ι A B C nu t e))
    (hsym : ∀ t e, star (sourceCoefficient ι A B C nu t e)=
      sourceCoefficient ι A B C nu t (adjointLetter ι e))
    {H T : ℝ} (hH : 0≤H) (hT : 0≤T)
    (hb : ∀ e t, t∈Icc 0 T → ‖sourceCoefficient ι A B C nu t e‖≤H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T<1) : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) :=
  (LinearEquiv.ofInjectiveEndo
    (antiparticleBlock ι (sourceCoefficient ι A B C nu) g hbar T)
    (antiparticleBlock_injective ι A B C nu hc hsym hH hT hb g hbar hq)).symm.toLinearMap

theorem deltaInverse_leftInverse (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ)
    (hc : ∀ e, Continuous (fun t => sourceCoefficient ι A B C nu t e))
    (hsym : ∀ t e, star (sourceCoefficient ι A B C nu t e)=
      sourceCoefficient ι A B C nu t (adjointLetter ι e))
    {H T : ℝ} (hH : 0≤H) (hT : 0≤T)
    (hb : ∀ e t, t∈Icc 0 T → ‖sourceCoefficient ι A B C nu t e‖≤H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T<1) (f : ι → ℂ) :
    deltaInverse ι A B C nu hc hsym hH hT hb g hbar hq
      (antiparticleBlock ι (sourceCoefficient ι A B C nu) g hbar T f)=f :=
  (LinearEquiv.ofInjectiveEndo
    (antiparticleBlock ι (sourceCoefficient ι A B C nu) g hbar T)
    (antiparticleBlock_injective ι A B C nu hc hsym hH hT hb g hbar hq)).symm_apply_apply f

def actualRBlock (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ)
    (hc : ∀ e, Continuous (fun t => sourceCoefficient ι A B C nu t e))
    (hsym : ∀ t e, star (sourceCoefficient ι A B C nu t e)=
      sourceCoefficient ι A B C nu t (adjointLetter ι e))
    {H T : ℝ} (hH : 0≤H) (hT : 0≤T)
    (hb : ∀ e t, t∈Icc 0 T → ‖sourceCoefficient ι A B C nu t e‖≤H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T<1) : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) :=
  (pairBlock ι (sourceCoefficient ι A B C nu) g hbar T).comp
    (deltaInverse ι A B C nu hc hsym hH hT hb g hbar hq)

/-- R=beta delta^-1, earned from the FORWARD vacuum field equations. -/
def actualR (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ)
    (hc : ∀ e, Continuous (fun t => sourceCoefficient ι A B C nu t e))
    (hsym : ∀ t e, star (sourceCoefficient ι A B C nu t e)=
      sourceCoefficient ι A B C nu t (adjointLetter ι e))
    {H T : ℝ} (hH : 0≤H) (hT : 0≤T)
    (hb : ∀ e t, t∈Icc 0 T → ‖sourceCoefficient ι A B C nu t e‖≤H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T<1) (i j : ι) : ℂ :=
  actualRBlock ι A B C nu hc hsym hH hT hb g hbar hq (Pi.single j 1) i

private theorem finite_basis_expansion (f : ι → ℂ) :
    (∑ j, f j • (Pi.single j (1 : ℂ) : ι → ℂ))=f := by
  funext i
  simp (config := {congrConsts := false}) [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul]

private theorem linearMap_coordinates (L : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (f : ι → ℂ) (i : ι) : L f i=∑ j, L (Pi.single j 1) i*f j := by
  calc
    _ = L (∑ j, f j • (Pi.single j (1 : ℂ) : ι → ℂ)) i := by rw [finite_basis_expansion]
    _ = ∑ j, f j*L (Pi.single j 1) i := by
      simp (config := {congrConsts := false}) only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    _ = _ := by apply Finset.sum_congr rfl; intro j _; ring

private theorem antiparticleBlock_single (c : ℝ → Alphabet ι → ℂ) (g hbar T : ℝ) (i j : ι) :
    antiparticleBlock ι c g hbar T (Pi.single j 1) i=
      probeFundamental ι c g hbar T (.inr i) (.inr j) := by
  simp (config := {congrConsts := false}) [antiparticleBlock,antiparticleTrajectory,Pi.single_apply]

private theorem pairBlock_single (c : ℝ → Alphabet ι → ℂ) (g hbar T : ℝ) (i j : ι) :
    pairBlock ι c g hbar T (Pi.single j 1) i=
      probeFundamental ι c g hbar T (.inl i) (.inr j) := by
  simp (config := {congrConsts := false}) [pairBlock,antiparticleTrajectory,Pi.single_apply]

private theorem root_zero : root 0=0 := by
  change (Real.sqrt ((0 : ℕ) : ℝ) : ℂ)=0
  norm_num

private theorem root_one : root 1=1 := by
  change (Real.sqrt ((1 : ℕ) : ℝ) : ℂ)=1
  norm_num

private theorem loweringA_vacuum (i : ι) : lowering ι true i (vacuumCore ι)=0 := by
  simp (config := {congrConsts := false}) only [lowering,vacuumCore,Finsupp.linearCombination_single,one_smul]
  change root 0 • Finsupp.single _ 1=0
  rw [root_zero,zero_smul]

private theorem raisingB_vacuum (i : ι) : raising ι false i (vacuumCore ι)=oneBCore ι i := by
  simp (config := {congrConsts := false}) only [raising,vacuumCore,Finsupp.linearCombination_single,one_smul]
  simp (config := {congrConsts := false}) only [entry,up,Bool.false_eq_true,if_false,Pi.zero_apply,zero_add,root_one,one_smul]
  rfl

private theorem vacuum_pin_eq : pin ι (vacuum ι)=vacuumCore ι := by
  simp (config := {congrConsts := false}) only [pin,vacuum,Finsupp.linearCombination_single,one_smul]
  rfl

private theorem nambuPairing_eq_inner (c : ℝ → Alphabet ι → ℂ) (g hbar : ℝ)
    (x y : JointCore ι) (t : ℝ) (i : NambuIndex ι) :
    nambuPairing ι c g hbar x y t i=
      inner ℂ (dysonCurve ι c g hbar x t) (nambuSeries ι c g hbar y t i) := by
  cases i <;> rfl

section ActualSource
variable (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ)
    (hc : ∀ e, Continuous (fun t => sourceCoefficient ι A B C nu t e))
    (hsym : ∀ t e, star (sourceCoefficient ι A B C nu t e)=
      sourceCoefficient ι A B C nu t (adjointLetter ι e))
    {H T : ℝ} (hH : 0≤H) (hT : 0≤T)
    (hb : ∀ e t, t∈Icc 0 T → ‖sourceCoefficient ι A B C nu t e‖≤H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T<1)

local notation "c₀" => sourceCoefficient ι A B C nu
local notation "U₀" => dysonUnitary ι c₀ hc hsym hH hT hb g hbar hq
local notation "S₀" => probeFundamental ι c₀ g hbar T
local notation "R₀" => actualR ι A B C nu hc hsym hH hT hb g hbar hq

theorem actualR_delta (i j : ι) :
    (∑ k, R₀ i k*S₀ (.inr k) (.inr j))=S₀ (.inl i) (.inr j) := by
  calc
    _ = ∑ k, actualRBlock ι A B C nu hc hsym hH hT hb g hbar hq (Pi.single k 1) i *
        antiparticleBlock ι c₀ g hbar T (Pi.single j 1) k := by
      simp (config := {congrConsts := false}) only [actualR,antiparticleBlock_single]
    _ = actualRBlock ι A B C nu hc hsym hH hT hb g hbar hq
        (antiparticleBlock ι c₀ g hbar T (Pi.single j 1)) i :=
      (linearMap_coordinates ι _ _ i).symm
    _ = pairBlock ι c₀ g hbar T (Pi.single j 1) i := by
      change pairBlock ι c₀ g hbar T (deltaInverse ι A B C nu hc hsym hH hT hb g hbar hq
        (antiparticleBlock ι c₀ g hbar T (Pi.single j 1))) i= _
      rw [deltaInverse_leftInverse]
    _ = _ := pairBlock_single ι c₀ g hbar T i j

/-- Actual FORWARD Nambu vector identity at vacuum. The test bras cover
the dense U(core) range; no inverse graph is evaluated on a non-core input. -/
theorem vacuum_forward_vector (i : NambuIndex ι) :
    nambuSeries ι c₀ g hbar (vacuumCore ι) T i =
      ∑ j, S₀ i (.inr j) • U₀ (inclusion ι (oneBCore ι j)) := by
  have hbra : ∀ x : JointCore ι,
      inner ℂ (U₀ (inclusion ι x)) (nambuSeries ι c₀ g hbar (vacuumCore ι) T i) =
      inner ℂ (U₀ (inclusion ι x))
        (∑ j, S₀ i (.inr j) • U₀ (inclusion ι (oneBCore ι j))) := by
    intro x
    have h := actual_nambu_weak_intertwining ι A B C nu hc hsym hH hT hb
      ⟨hT,le_rfl⟩ g hbar hq x (vacuumCore ι) i
    rw [nambuPairing_eq_inner] at h
    have hweak : inner ℂ (dysonCurve ι c₀ g hbar x T)
        (nambuSeries ι c₀ g hbar (vacuumCore ι) T i) =
        ∑ j, S₀ i (.inr j)*inner ℂ (inclusion ι x) (inclusion ι (oneBCore ι j)) := by
      have hl : ∀ j : ι, initialPairing ι x (vacuumCore ι) (.inl j)=0 := by
        intro j
        change inner ℂ (inclusion ι x) (inclusion ι (lowering ι true j (vacuumCore ι)))=0
        rw [loweringA_vacuum,map_zero,inner_zero_right]
      have hr : ∀ j : ι, initialPairing ι x (vacuumCore ι) (.inr j)=
          inner ℂ (inclusion ι x) (inclusion ι (oneBCore ι j)) := by
        intro j
        change inner ℂ (inclusion ι x) (inclusion ι (raising ι false j (vacuumCore ι)))=_
        rw [raisingB_vacuum]
      simpa (config := {congrConsts := false}) only [Fintype.sum_sum_type,hl,hr,mul_zero,Finset.sum_const_zero,zero_add] using h
    calc
      _ = ∑ j, S₀ i (.inr j)*inner ℂ (inclusion ι x) (inclusion ι (oneBCore ι j)) := by
        rw [dysonUnitary_on_core]
        exact hweak
      _ = _ := by simp (config := {congrConsts := false}) only [inner_sum,inner_smul_right,(U₀).inner_map_map]
  apply ext_inner_left ℂ
  intro v
  have hall : ∀ w : Hilbert ι,
      inner ℂ (U₀ w) (nambuSeries ι c₀ g hbar (vacuumCore ι) T i) =
      inner ℂ (U₀ w) (∑ j, S₀ i (.inr j) • U₀ (inclusion ι (oneBCore ι j))) := by
    intro w
    refine (inclusion_dense ι).induction_on w
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro x
    exact hbra x
  simpa (config := {congrConsts := false}) only [(U₀).apply_symm_apply] using hall ((U₀).symm v)

/-- Eliminate ONLY the finite family U(oneB_j). This avoids inverse-domain
transport while earning the actual annihilator/creator vacuum equation. -/
theorem vacuum_annihilator_from_R (i : ι) :
    nambuSeries ι c₀ g hbar (vacuumCore ι) T (.inl i) =
      ∑ k, R₀ i k • nambuSeries ι c₀ g hbar (vacuumCore ι) T (.inr k) := by
  calc
    _ = ∑ j, S₀ (.inl i) (.inr j) • U₀ (inclusion ι (oneBCore ι j)) :=
      vacuum_forward_vector ι A B C nu hc hsym hH hT hb g hbar hq (.inl i)
    _ = ∑ j, (∑ k, R₀ i k*S₀ (.inr k) (.inr j)) • U₀ (inclusion ι (oneBCore ι j)) := by
      simp (config := {congrConsts := false}) only [actualR_delta]
    _ = ∑ k, R₀ i k • (∑ j, S₀ (.inr k) (.inr j) • U₀ (inclusion ι (oneBCore ι j))) := by
      simp (config := {congrConsts := false}) only [Finset.sum_smul,Finset.smul_sum,smul_smul]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [vacuum_forward_vector ι A B C nu hc hsym hH hT hb g hbar hq (.inr k)]

theorem vacuum_annihilator_coordinate (p r : Occ ι) (i : ι) :
    nambuSeries ι c₀ g hbar (vacuumCore ι) T (.inl i) (p,r) =
      root (p i+1)*U₀ (inclusion ι (vacuumCore ι)) (p+unit ι i,r) := by
  have h := ladderSeries_coordinate ι c₀ g hbar hH hb ⟨hT,le_rfl⟩ hq
    (vacuumCore ι) false true i (p,r)
  change _=root (p i+1)*dysonCurve ι c₀ g hbar (vacuumCore ι) T (p+unit ι i,r) at h
  rw [← dysonUnitary_on_core ι c₀ hc hsym hH hT hb g hbar hq] at h
  exact h

theorem vacuum_creator_coordinate (p r : Occ ι) (i : ι) :
    nambuSeries ι c₀ g hbar (vacuumCore ι) T (.inr i) (p,r) =
      root (r i)*U₀ (inclusion ι (vacuumCore ι)) (p,r-unit ι i) := by
  have h := ladderSeries_coordinate ι c₀ g hbar hH hb ⟨hT,le_rfl⟩ hq
    (vacuumCore ι) true false i (p,r)
  change _=root (r i)*dysonCurve ι c₀ g hbar (vacuumCore ι) T (p,r-unit ι i) at h
  rw [← dysonUnitary_on_core ι c₀ hc hsym hH hT hb g hbar hq] at h
  exact h

/-- EXACT accepted P6348 recurrence, instantiated by the ACTUAL U/R. -/
theorem actual_source_squeezedRecurrence :
    SqueezedVacuumRecurrence ι (U₀ (inclusion ι (pin ι (vacuum ι)))) R₀ := by
  intro p r i
  have h := congrArg (fun v : Hilbert ι => v (p,r))
    (vacuum_annihilator_from_R ι A B C nu hc hsym hH hT hb g hbar hq i)
  simp (config := {congrConsts := false}) only [lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul] at h
  rw [vacuum_annihilator_coordinate ι A B C nu hc hsym hH hT hb g hbar hq] at h
  simp (config := {congrConsts := false}) only [vacuum_creator_coordinate ι A B C nu hc hsym hH hT hb g hbar hq] at h
  simpa (config := {congrConsts := false}) only [vacuum_pin_eq,mul_assoc] using h

theorem actual_source_vacuumFactor_ne_zero : vacuumFactor ι U₀≠0 :=
  ActualGaussianCore.vacuum_factor_ne_zero ι U₀ R₀
    (Charge.dysonUnitary_vacuumCharge ι c₀ hc hsym hH hT hb g hbar hq)
    (actual_source_squeezedRecurrence ι A B C nu hc hsym hH hT hb g hbar hq)

theorem actual_source_vacuum_divided_condition_word (fs : List (ι → ℂ)) :
    (vacuumFactor ι U₀)⁻¹ • condition ι U₀ (wordCore ι fs) =
      wordRaw ι (fs.map (actualK ι A B C nu hc hsym hH hT hb g hbar hq)) :=
  ActualGaussianCore.vacuum_divided_condition_word ι U₀ _ _ _ R₀
    (creationBlock_actualK ι A B C nu hc hsym hH hT hb g hbar hq)
    (actual_source_CreationCCR ι A B C nu hc hsym hH hT hb g hbar hq)
    (Charge.dysonUnitary_vacuumCharge ι c₀ hc hsym hH hT hb g hbar hq)
    (actual_source_squeezedRecurrence ι A B C nu hc hsym hH hT hb g hbar hq) fs

theorem actual_source_vacuum_divided_word_actual_coordinates
    (fs : List (ι → ℂ)) (p : Occ ι) :
    U₀ (inclusion ι (pin ι (wordCore ι fs))) (p,0) / vacuumFactor ι U₀ =
      wordCore ι (fs.map (actualK ι A B C nu hc hsym hH hT hb g hbar hq)) p := by
  rw [actual_source_condition_word_actual_coordinates ι A B C nu hc hsym hH hT hb g hbar hq]
  have hc0 := actual_source_vacuumFactor_ne_zero ι A B C nu hc hsym hH hT hb g hbar hq
  exact mul_div_cancel_left₀ _ hc0

end ActualSource

section GlobalSource
variable (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ)
    (hAc : ∀ i j, Continuous (fun t => A t i j))
    (hBc : ∀ i j, Continuous (fun t => B t i j))
    (hCc : ∀ i j, Continuous (fun t => C t i j)) (hnuc : Continuous nu)
    (hA : ∀ t i j, star (A t i j)=A t j i)
    (hB : ∀ t i j, star (B t i j)=B t j i)
    {H T : ℝ} (hH : 0≤H) (hT : 0≤T)
    (hb : ∀ e t, t∈Icc 0 T → ‖sourceCoefficient ι A B C nu t e‖≤H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T<1)

def sourceR : ι → ι → ℂ :=
  actualR ι A B C nu (sourceCoefficient_continuous ι A B C nu hAc hBc hCc hnuc)
    (sourceCoefficient_adjoint ι A B C nu hA hB) hH hT hb g hbar hq

theorem sourceDysonUnitary_squeezedRecurrence :
    SqueezedVacuumRecurrence ι
      (sourceDysonUnitary ι A B C nu hAc hBc hCc hnuc hA hB hH hT hb g hbar hq
        (inclusion ι (pin ι (vacuum ι))))
      (sourceR ι A B C nu hAc hBc hCc hnuc hA hB hH hT hb g hbar hq) :=
  actual_source_squeezedRecurrence ι A B C nu
    (sourceCoefficient_continuous ι A B C nu hAc hBc hCc hnuc)
    (sourceCoefficient_adjoint ι A B C nu hA hB) hH hT hb g hbar hq

theorem sourceDysonUnitary_vacuumFactor_ne_zero :
    vacuumFactor ι
      (sourceDysonUnitary ι A B C nu hAc hBc hCc hnuc hA hB hH hT hb g hbar hq)≠0 :=
  actual_source_vacuumFactor_ne_zero ι A B C nu
    (sourceCoefficient_continuous ι A B C nu hAc hBc hCc hnuc)
    (sourceCoefficient_adjoint ι A B C nu hA hB) hH hT hb g hbar hq

theorem sourceDysonUnitary_vacuum_divided_condition_word (fs : List (ι → ℂ)) :
    (vacuumFactor ι
      (sourceDysonUnitary ι A B C nu hAc hBc hCc hnuc hA hB hH hT hb g hbar hq))⁻¹ •
      condition ι (sourceDysonUnitary ι A B C nu hAc hBc hCc hnuc hA hB hH hT hb g hbar hq)
        (wordCore ι fs) =
      wordRaw ι (fs.map (sourceK ι A B C nu hAc hBc hCc hnuc hA hB hH hT hb g hbar hq)) :=
  actual_source_vacuum_divided_condition_word ι A B C nu
    (sourceCoefficient_continuous ι A B C nu hAc hBc hCc hnuc)
    (sourceCoefficient_adjoint ι A B C nu hA hB) hH hT hb g hbar hq fs

theorem sourceDysonUnitary_vacuum_divided_word_actual_coordinates
    (fs : List (ι → ℂ)) (p : Occ ι) :
    sourceDysonUnitary ι A B C nu hAc hBc hCc hnuc hA hB hH hT hb g hbar hq
      (inclusion ι (pin ι (wordCore ι fs))) (p,0) /
      vacuumFactor ι (sourceDysonUnitary ι A B C nu hAc hBc hCc hnuc hA hB hH hT hb g hbar hq) =
      wordCore ι (fs.map (sourceK ι A B C nu hAc hBc hCc hnuc hA hB hH hT hb g hbar hq)) p :=
  actual_source_vacuum_divided_word_actual_coordinates ι A B C nu
    (sourceCoefficient_continuous ι A B C nu hAc hBc hCc hnuc)
    (sourceCoefficient_adjoint ι A B C nu hA hB) hH hT hb g hbar hq fs p
end GlobalSource

section IntervalSource
variable (A B C : ℝ → ι → ι → ℂ) (nu : ℝ → ℝ) {H T : ℝ} (hH : 0≤H) (hT : 0≤T)
    (hAc : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 T))
    (hBc : ∀ i j, ContinuousOn (fun t => B t i j) (Icc 0 T))
    (hCc : ∀ i j, ContinuousOn (fun t => C t i j) (Icc 0 T))
    (hnuc : ContinuousOn nu (Icc 0 T))
    (hA : ∀ t, t∈Icc 0 T → ∀ i j, star (A t i j)=A t j i)
    (hB : ∀ t, t∈Icc 0 T → ∀ i j, star (B t i j)=B t j i)
    (hb : ∀ e t, t∈Icc 0 T → ‖sourceCoefficient ι A B C nu t e‖≤H)
    (g hbar : ℝ) (hq : radiusParameter ι g hbar H T<1)

private def clampMatrix (M : ℝ → ι → ι → ℂ) (T : ℝ) : ℝ → ι → ι → ℂ :=
  fun s => M (intervalTime T s)
private def clampNu (nu : ℝ → ℝ) (T : ℝ) : ℝ → ℝ := fun s => nu (intervalTime T s)

include hT hAc hBc hCc hnuc in
private theorem clamped_continuous :
    ∀ e, Continuous (fun s => sourceCoefficient ι (clampMatrix ι A T)
      (clampMatrix ι B T) (clampMatrix ι C T) (clampNu nu T) s e) :=
  intervalCoefficient_continuous ι (sourceCoefficient ι A B C nu) hT
    (sourceCoefficient_continuousOn ι A B C nu hAc hBc hCc hnuc)

include hT hA hB in
private theorem clamped_adjoint :
    ∀ s e, star (sourceCoefficient ι (clampMatrix ι A T) (clampMatrix ι B T)
      (clampMatrix ι C T) (clampNu nu T) s e) =
      sourceCoefficient ι (clampMatrix ι A T) (clampMatrix ι B T)
        (clampMatrix ι C T) (clampNu nu T) s (adjointLetter ι e) :=
  sourceCoefficient_adjoint ι (clampMatrix ι A T) (clampMatrix ι B T)
    (clampMatrix ι C T) (clampNu nu T)
    (fun s i j => hA (intervalTime T s) (intervalTime_mem hT s) i j)
    (fun s i j => hB (intervalTime T s) (intervalTime_mem hT s) i j)

include hT hb in
private theorem clamped_bound : ∀ e s, s∈Icc 0 T →
    ‖sourceCoefficient ι (clampMatrix ι A T) (clampMatrix ι B T)
      (clampMatrix ι C T) (clampNu nu T) s e‖≤H :=
  fun e s _ => hb e (intervalTime T s) (intervalTime_mem hT s)

def sourceIntervalR : ι → ι → ℂ :=
  actualR ι (clampMatrix ι A T) (clampMatrix ι B T) (clampMatrix ι C T) (clampNu nu T)
    (clamped_continuous ι A B C nu hT hAc hBc hCc hnuc)
    (clamped_adjoint ι A B C nu hT hA hB) hH hT
    (clamped_bound ι A B C nu hT hb) g hbar hq

theorem sourceDysonUnitaryOnInterval_squeezedRecurrence :
    SqueezedVacuumRecurrence ι
      (sourceDysonUnitaryOnInterval ι A B C nu hH hT hAc hBc hCc hnuc hA hB hb g hbar hq
        (inclusion ι (pin ι (vacuum ι))))
      (sourceIntervalR ι A B C nu hH hT hAc hBc hCc hnuc hA hB hb g hbar hq) :=
  actual_source_squeezedRecurrence ι (clampMatrix ι A T) (clampMatrix ι B T)
    (clampMatrix ι C T) (clampNu nu T)
    (clamped_continuous ι A B C nu hT hAc hBc hCc hnuc)
    (clamped_adjoint ι A B C nu hT hA hB) hH hT
    (clamped_bound ι A B C nu hT hb) g hbar hq

theorem sourceDysonUnitaryOnInterval_vacuumFactor_ne_zero :
    vacuumFactor ι
      (sourceDysonUnitaryOnInterval ι A B C nu hH hT hAc hBc hCc hnuc hA hB hb g hbar hq)≠0 :=
  ActualGaussianCore.vacuum_factor_ne_zero ι _
    (sourceIntervalR ι A B C nu hH hT hAc hBc hCc hnuc hA hB hb g hbar hq)
    (Charge.sourceDysonUnitaryOnInterval_vacuumCharge ι A B C nu hH hT
      hAc hBc hCc hnuc hA hB hb g hbar hq)
    (sourceDysonUnitaryOnInterval_squeezedRecurrence ι A B C nu hH hT
      hAc hBc hCc hnuc hA hB hb g hbar hq)

theorem sourceDysonUnitaryOnInterval_vacuum_divided_condition_word
    (fs : List (ι → ℂ)) :
    (vacuumFactor ι
      (sourceDysonUnitaryOnInterval ι A B C nu hH hT hAc hBc hCc hnuc hA hB hb g hbar hq))⁻¹ •
      condition ι (sourceDysonUnitaryOnInterval ι A B C nu hH hT
        hAc hBc hCc hnuc hA hB hb g hbar hq) (wordCore ι fs) =
      wordRaw ι (fs.map (sourceIntervalK ι A B C nu hH hT hAc hBc hCc hnuc hA hB hb g hbar hq)) :=
  ActualGaussianCore.vacuum_divided_condition_word ι _ _ _ _
    (sourceIntervalR ι A B C nu hH hT hAc hBc hCc hnuc hA hB hb g hbar hq)
    (sourceIntervalK_rightInverse ι A B C nu hH hT hAc hBc hCc hnuc hA hB hb g hbar hq)
    (sourceDysonUnitaryOnInterval_CreationCCR ι A B C nu hH hT
      hAc hBc hCc hnuc hA hB hb g hbar hq)
    (Charge.sourceDysonUnitaryOnInterval_vacuumCharge ι A B C nu hH hT
      hAc hBc hCc hnuc hA hB hb g hbar hq)
    (sourceDysonUnitaryOnInterval_squeezedRecurrence ι A B C nu hH hT
      hAc hBc hCc hnuc hA hB hb g hbar hq) fs

theorem sourceDysonUnitaryOnInterval_vacuum_divided_word_actual_coordinates
    (fs : List (ι → ℂ)) (p : Occ ι) :
    sourceDysonUnitaryOnInterval ι A B C nu hH hT hAc hBc hCc hnuc hA hB hb g hbar hq
      (inclusion ι (pin ι (wordCore ι fs))) (p,0) /
      vacuumFactor ι (sourceDysonUnitaryOnInterval ι A B C nu hH hT
        hAc hBc hCc hnuc hA hB hb g hbar hq) =
      wordCore ι (fs.map (sourceIntervalK ι A B C nu hH hT hAc hBc hCc hnuc hA hB hb g hbar hq)) p := by
  rw [sourceDysonUnitaryOnInterval_condition_word_actual_coordinates ι A B C nu hH hT
    hAc hBc hCc hnuc hA hB hb g hbar hq]
  have hc0 := sourceDysonUnitaryOnInterval_vacuumFactor_ne_zero ι A B C nu hH hT
    hAc hBc hCc hnuc hA hB hb g hbar hq
  exact mul_div_cancel_left₀ _ hc0
end IntervalSource

end SixBirdsQGGR.Literature.ActualDysonWordReturn.SqueezedVacuum
end
