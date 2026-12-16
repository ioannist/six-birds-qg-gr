import SixBirdsQGGR.Entropy.MatrixCalculus

noncomputable section
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open Filter Topology
namespace SixBirdsQGGR.EntropyVariation
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Derivative of the actual moving encoded state, with both wedge terms. -/
def movingTangent (V W : CMatrix κ ι) (A H : CMatrix ι ι) : CMatrix κ κ :=
  (W*A*Vᴴ+V*A*Wᴴ)+V*H*Vᴴ

theorem moving_encoding_hasDerivAt (V : ℝ → CMatrix κ ι) (W : CMatrix κ ι)
    (A : ℝ → CMatrix ι ι) (H : CMatrix ι ι) (t : ℝ)
    (hV : HasDerivAt V W t) (hA : HasDerivAt A H t) :
    HasDerivAt (fun s => V s*A s*(V s)ᴴ) (movingTangent (V t) W (A t) H) t := by
  have h := MatrixCalculus.hasDerivAt_mul _ _ _ _ t
    (MatrixCalculus.hasDerivAt_mul V A W H t hV hA)
    (MatrixCalculus.hasDerivAt_adjoint V W t hV)
  simpa only [movingTangent,Matrix.add_mul,add_assoc,add_comm,add_left_comm] using h

/-- The tangent equation is derived from the actual interval isometry law. -/
theorem moving_isometry_tangent (V : ℝ → CMatrix κ ι) (W : CMatrix κ ι) (t : ℝ)
    (hV : HasDerivAt V W t) (hIso : ∀ᶠ s in 𝓝 t, IsEncoding (V s)) :
    Wᴴ*V t+(V t)ᴴ*W=0 := by
  have hd := MatrixCalculus.hasDerivAt_mul _ _ _ _ t
    (MatrixCalculus.hasDerivAt_adjoint V W t hV) hV
  have hc : HasDerivAt (fun s => (V s)ᴴ*V s) 0 t := by
    apply (hasDerivAt_const t (1 : CMatrix ι ι)).congr_of_eventuallyEq
    exact hIso
  exact hd.unique hc

/-- Algebraic cancellation of both moving-wedge terms, using the differentiated
isometry constraint and commutation of the source density/modular observable. -/
theorem rotation_trace_pair (V W : CMatrix κ ι) (hV : IsEncoding V)
    (hW : Wᴴ*V+Vᴴ*W=0) (A M : CMatrix ι ι) (hAM : A*M=M*A) :
    Matrix.trace ((W*A*Vᴴ+V*A*Wᴴ)*(V*M*Vᴴ))=0 := by
  have h1 : Matrix.trace ((W*A*Vᴴ)*(V*M*Vᴴ))=Matrix.trace ((Vᴴ*W)*(A*M)) := by
    have he : (W*A*Vᴴ)*(V*M*Vᴴ)=W*(A*M)*Vᴴ := by
      calc
        _ = W*A*(Vᴴ*V)*M*Vᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hV]; simp only [Matrix.mul_one,Matrix.mul_assoc]
    rw [he,Matrix.trace_mul_cycle]
  have h2 : Matrix.trace ((V*A*Wᴴ)*(V*M*Vᴴ))=Matrix.trace ((Wᴴ*V)*(A*M)) := by
    calc
      _ = Matrix.trace (V*(A*(Wᴴ*V)*M)*Vᴴ) := by congr 1; simp only [Matrix.mul_assoc]
      _ = Matrix.trace (A*(Wᴴ*V)*M) := encoding_trace V hV _
      _ = Matrix.trace (M*A*(Wᴴ*V)) := Matrix.trace_mul_cycle A (Wᴴ*V) M
      _ = Matrix.trace ((A*M)*(Wᴴ*V)) := by rw [← hAM]
      _ = _ := Matrix.trace_mul_comm _ _
  rw [Matrix.add_mul,Matrix.trace_add,h1,h2,← Matrix.trace_add,← Matrix.add_mul,
    add_comm (Vᴴ*W),hW,Matrix.zero_mul,Matrix.trace_zero]

theorem supportedLog_commute (A : CMatrix ι ι) (hA : A.IsHermitian) :
    A*(-supportedLog A)=(-supportedLog A)*A := by
  have h := cfc_commute_cfc (id : ℝ → ℝ) Real.log A
  rw [cfc_id ℝ A (show IsSelfAdjoint A from hA)] at h
  exact h.neg_right.eq

theorem moving_modular_pair (V W : CMatrix κ ι) (hV : IsEncoding V)
    (hW : Wᴴ*V+Vᴴ*W=0) (A H : CMatrix ι ι) (hA : A.IsHermitian) :
    Matrix.trace (movingTangent V W A H*(-supportedLog (V*A*Vᴴ)))=
      Matrix.trace (H*(-supportedLog A)) := by
  rw [movingTangent,Matrix.add_mul,Matrix.trace_add]
  have he : -supportedLog (V*A*Vᴴ)=V*(-supportedLog A)*Vᴴ := by
    rw [supportedLog_isometry V hV A hA]
    simp only [Matrix.mul_neg,Matrix.neg_mul]
  rw [he,rotation_trace_pair V W hV hW A _ (supportedLog_commute A hA),zero_add]
  exact encoded_trace_pair V hV H _

/-- Entropy differentiation along a genuinely moving rectangular support.
The reported covector pairs with the full actual ambient tangent. -/
theorem moving_entropy_hasDerivAt (V : ℝ → CMatrix κ ι) (W : CMatrix κ ι)
    (ρ : ℝ → SelfAdjointMatrix ι) (H : SelfAdjointMatrix ι) (t : ℝ)
    (hV : HasDerivAt V W t) (hIso : ∀ᶠ s in 𝓝 t, IsEncoding (V s))
    (hρ : HasDerivAt ρ H t) (hpos : (ρ t : CMatrix ι ι).PosDef)
    (hnorm : ∀ᶠ s in 𝓝 t, Matrix.trace (ρ s : CMatrix ι ι)=1) :
    HasDerivAt (fun s => vonNeumannEntropy (V s*(ρ s : CMatrix ι ι)*(V s)ᴴ))
      (Matrix.trace (movingTangent (V t) W (ρ t : CMatrix ι ι) (H : CMatrix ι ι)*
        (-supportedLog (V t*(ρ t : CMatrix ι ι)*(V t)ᴴ)))).re t := by
  have hVt : IsEncoding (V t) := hIso.self_of_nhds
  rw [moving_modular_pair (V t) W hVt (moving_isometry_tangent V W t hV hIso)
    _ _ (selfAdjoint_isHermitian (ρ t))]
  apply (normalized_entropy_hasDerivAt ρ H t hρ hpos hnorm).congr_of_eventuallyEq
  filter_upwards [hIso] with s hs
  exact vonNeumannEntropy_isometry (V s) hs _ (selfAdjoint_isHermitian (ρ s))

theorem moving_density_admissible (V : ℝ → CMatrix κ ι)
    (ρ : ℝ → SelfAdjointMatrix ι) (H : SelfAdjointMatrix ι) (t : ℝ)
    (hIso : ∀ᶠ s in 𝓝 t, IsEncoding (V s)) (hρ : HasDerivAt ρ H t)
    (hpos : (ρ t : CMatrix ι ι).PosDef)
    (hnorm : ∀ᶠ s in 𝓝 t, Matrix.trace (ρ s : CMatrix ι ι)=1) :
    ∀ᶠ s in 𝓝 t, ∃ σ : Density κ, σ.matrix=V s*(ρ s : CMatrix ι ι)*(V s)ᴴ := by
  have hp : ∀ᶠ s in 𝓝 t, ρ s ∈ positiveCone :=
    hρ.continuousAt.eventually (positiveCone_open.mem_nhds hpos)
  filter_upwards [hp,hnorm,hIso] with s hs hn hi
  exact ⟨(Density.mk _ hs.posSemidef hn).encode (V s) hi,rfl⟩

end SixBirdsQGGR.EntropyVariation
