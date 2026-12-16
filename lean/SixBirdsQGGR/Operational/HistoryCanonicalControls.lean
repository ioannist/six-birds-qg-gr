import SixBirdsQGGR.Operational.HistoryCanonicalStates

/-! Controls on the same routed protocols: commuting-unitary blindness,
finite-table positivity without native positivity, and incoherent hidden labels. -/
noncomputable section
open scoped BigOperators ComplexOrder Matrix
namespace SixBirdsQGGR.Operational.History.Wiring
open Process

theorem unitary_preserves_normalization (K : CMatrix Qubit Qubit)
    (hK : K.conjTranspose*K=1) (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ) :
    Process.Normalized (K *ᵥ ψ) := by
  have he := congrArg (fun A : CMatrix Qubit Qubit => star ψ ⬝ᵥ (A *ᵥ ψ)) hK
  dsimp only at he
  rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_conjTranspose,
    star_star,Matrix.one_mulVec] at he
  exact he.trans hψ

theorem commuting_kernel (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ)
    (K L : CMatrix Qubit Qubit) (hK : K.conjTranspose*K=1) (hL : L.conjTranspose*L=1)
    (hcomm : K*L=L*K) (c d : Qubit) :
    kernel ψ (singleChoi K) (singleChoi L) 1 c d = 1 := by
  have he : K *ᵥ (L *ᵥ ψ) = L *ᵥ (K *ᵥ ψ) := by
    simp only [Matrix.mulVec_mulVec,hcomm]
  have hp (g t : Qubit) : pathAmplitude ψ K L g t = (L *ᵥ (K *ᵥ ψ)) t := by
    fin_cases g
    · exact path_zero ψ K L t
    · exact (path_one ψ K L t).trans (congrFun he t)
  rw [kernel_identity_target]
  simp_rw [hp]
  have hn := unitary_preserves_normalization L hL _ (unitary_preserves_normalization K hK ψ hψ)
  simpa only [Process.Normalized,mul_comm] using hn

theorem commuting_reading_return (s : Data) (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ)
    (K L : CMatrix Qubit Qubit) (hK : K.conjTranspose*K=1) (hL : L.conjTranspose*L=1)
    (hcomm : K*L=L*K) (z : Reading) (o : Qubit) :
    probability s ψ (singleChoi K) (singleChoi L) 1 z o =
      probability s WitnessModel.target (singleChoi 1) (singleChoi 1) 1 z o := by
  simp only [probability,response,commuting_kernel ψ hψ K L hK hL hcomm,identity_kernel]

theorem commuting_imaginary_agree (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ)
    (K L : CMatrix Qubit Qubit) (hK : K.conjTranspose*K=1) (hL : L.conjTranspose*L=1)
    (hcomm : K*L=L*K) (z : Reading) (o : Qubit) :
    probability (ray Complex.I) ψ (singleChoi K) (singleChoi L) 1 z o =
      probability (ray (-Complex.I)) ψ (singleChoi K) (singleChoi L) 1 z o := by
  rw [commuting_reading_return _ ψ hψ K L hK hL hcomm,
    commuting_reading_return _ ψ hψ K L hK hL hcomm]
  cases z <;> fin_cases o <;>
    norm_num [probability,response_sector,response_interference,identity_kernel,weight,
      ray,Complex.normSq_apply,Complex.div_re,Complex.div_im]

def finiteControl : Data := (fun i => if i=0 then 1 else 0, 1/4)

theorem finite_control_readouts : History.Normalized finiteControl ∧
    zReadout finiteControl = 1 ∧ xReadout finiteControl = 3/4 ∧
    contextReadout finiteControl = 5/8 := by
  norm_num [History.Normalized,finiteControl,z_readout,x_readout,context_readout,mass]

theorem finite_control_not_positive : ¬ Positive finiteControl := by
  intro hs
  have hd := ((positive_iff_matrix finiteControl).mp hs).det_nonneg
  norm_num [matrix,finiteControl,Matrix.det_fin_two,Complex.nonneg_iff] at hd
  have hr := (Complex.nonneg_iff.mp (neg_nonneg.mpr hd)).1
  norm_num at hr

theorem finite_control_not_word_positive : ¬ Protocols.WordPositive finiteControl := by
  rw [Protocols.word_positive_iff]
  exact finite_control_not_positive

theorem finite_control_not_preparable :
    ¬ (∃ p : CauchyPreparation, evaluateLimit p=finiteControl) := by
  rw [completed_preparation_exact_range]
  exact fun h => finite_control_not_positive h.1

theorem hidden_labels_not_coherent :
    singleChoi (∑ k : TrustedLab.Noise, TrustedLab.kraus (.tomography 0) 0 k) ≠
      TrustedLab.choi (.tomography 0) 0 := by
  intro h
  have he := congrArg (fun M : Choi => M (0,0) (0,0)) h
  norm_num [singleChoi,sourceChoi_entry,TrustedLab.tomography_choi,TrustedLab.kraus,
    LocalFrame.instrumentKraus,LocalFrame.rowKraus,LocalFrame.instrument,LocalFrame.branch,
    LocalFrame.projector,LocalFrame.weight,LocalFrame.vector,LocalFrame.coordinate,
    Matrix.vecMulVec,Matrix.sum_apply,Fintype.sum_prod_type,Fin.sum_univ_two,
    Matrix.smul_apply,smul_eq_mul,map_ofNat] at he

end SixBirdsQGGR.Operational.History.Wiring
