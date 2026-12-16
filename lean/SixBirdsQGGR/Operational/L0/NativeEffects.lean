import SixBirdsQGGR.Operational.Cone

/-! Word-generated effect cone, before any matrix classification: finite
nonnegative conic combinations of actual native event functionals. This does
not declare every PSD geometry effect or arbitrary joint POVM primitive-available. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.History.NativeEffects
open Process

inductive Program where
  | zero
  | event (P : List TrustedFilter.Symbol) (w : TrustedFilter.Outcomes P) (o : Qubit)
  | add (p q : Program)
  | scale (r : {r : ℝ // 0 ≤ r}) (p : Program)

def evaluate : Program → (Data →ₗ[ℝ] ℝ)
  | .zero => 0
  | .event P w o => NativeCone.effect P w o
  | .add p q => evaluate p + evaluate q
  | .scale r p => r.val • evaluate p

def effectCone : PointedCone ℝ (Data →ₗ[ℝ] ℝ) where
  carrier := Set.range evaluate
  zero_mem' := ⟨.zero,rfl⟩
  add_mem' := by
    rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
    exact ⟨.add p q,rfl⟩
  smul_mem' := by
    rintro r _ ⟨p,rfl⟩
    exact ⟨.scale r p,rfl⟩

theorem event_mem_effect_cone (P : List TrustedFilter.Symbol) (w : TrustedFilter.Outcomes P) (o : Qubit) :
    NativeCone.effect P w o ∈ effectCone := ⟨.event P w o,rfl⟩

theorem effect_cone_minimal (C : PointedCone ℝ (Data →ₗ[ℝ] ℝ)) :
    effectCone ≤ C ↔ ∀ P w o,NativeCone.effect P w o ∈ C := by
  constructor
  · intro h P w o
    exact h (event_mem_effect_cone P w o)
  · intro h f hf
    obtain ⟨p,rfl⟩ := hf
    induction p with
    | zero => exact C.zero_mem
    | event P w o => exact h P w o
    | add p q hp hq => exact C.add_mem hp hq
    | scale r p hp => exact Submodule.smul_mem C r hp

theorem native_word_probability_normalization (s : Data) (P : List TrustedFilter.Symbol) :
    (∑ w : TrustedFilter.Outcomes P,∑ o : Qubit,NativeCone.effect P w o s)=mass s :=
  probability_total s P

theorem program_nonnegative (p : Program) (s : Data) (hs : Positive s) : 0 ≤ evaluate p s := by
  induction p with
  | zero => exact le_rfl
  | event P w o => exact hs P w o
  | add p q hp hq => exact add_nonneg hp hq
  | scale r p hp => exact mul_nonneg r.property hp

theorem cone_effect_nonnegative (f : Data →ₗ[ℝ] ℝ) (hf : f ∈ effectCone) (s : Data) (hs : Positive s) :
    0 ≤ f s := by
  obtain ⟨p,rfl⟩ := hf
  exact program_nonnegative p s hs

/-- Native admission is exactly positivity on the conic hull of its actual
word-event effects. No closed/maximal effect availability is silently added. -/
theorem dual_admission (s : Data) : Positive s ↔ ∀ f ∈ effectCone,0 ≤ f s := by
  constructor
  · intro hs f hf
    exact cone_effect_nonnegative f hf s hs
  · intro h P w o
    exact h (NativeCone.effect P w o) (event_mem_effect_cone P w o)

theorem canonical_word_dual_admission (s : Data) :
    Protocols.WordPositive s ↔ ∀ f ∈ effectCone,0 ≤ f s := by
  rw [Protocols.word_positive_iff,dual_admission]

theorem word_effects_separate (s t : Data)
    (h : ∀ P w o,NativeCone.effect P w o s = NativeCone.effect P w o t) : s=t :=
  behaviour_faithful s t h

/-- Matrix language enters only after the native cone and its dual admission
have been specified. This is the actual Gram form of a declared native event. -/
def generatorMatrix (a : Amplitudes) : CMatrix Qubit Qubit :=
  (1/2 : ℝ) • Matrix.vecMulVec (star a) (star (star a))

def matrix : Program → CMatrix Qubit Qubit
  | .zero => 0
  | .event P w o => generatorMatrix
      (if o=0 then TrustedFilter.wordAmplitude P w else signFlip (TrustedFilter.wordAmplitude P w))
  | .add p q => matrix p + matrix q
  | .scale r p => r.val • matrix p

theorem generator_pairing (s : Data) (a : Amplitudes) :
    (response s a : ℂ) = Matrix.trace (generatorMatrix a * History.matrix s) := by
  apply Complex.ext <;>
    simp [generatorMatrix,response,diagonalMass,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
      Matrix.vecMulVec,History.matrix,Fin.sum_univ_two,Complex.real_smul,Complex.normSq_apply,
      Complex.mul_re,Complex.mul_im,Complex.star_def] <;> ring

theorem program_pairing (p : Program) (s : Data) :
    (evaluate p s : ℂ) = Matrix.trace (matrix p * History.matrix s) := by
  induction p with
  | zero => simp [evaluate,matrix]
  | event P w o => exact generator_pairing _ _
  | add p q hp hq =>
    simp only [evaluate,matrix,LinearMap.add_apply,Complex.ofReal_add,Matrix.add_mul,Matrix.trace_add,hp,hq]
  | scale r p hp =>
    simp only [evaluate,matrix,LinearMap.smul_apply,smul_eq_mul,Complex.ofReal_mul,
      Matrix.smul_mul,Matrix.trace_smul,Complex.real_smul,hp]

theorem program_matrix_positive (p : Program) : (matrix p).PosSemidef := by
  induction p with
  | zero => exact Matrix.PosSemidef.zero
  | event P w o => exact (Matrix.posSemidef_vecMulVec_self_star _).smul (by norm_num)
  | add p q hp hq => exact hp.add hq
  | scale r p hp => exact hp.smul r.property

end SixBirdsQGGR.Operational.History.NativeEffects
