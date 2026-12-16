import SixBirdsQGGR.Operational.HistoryPreparationEndpoints
import SixBirdsQGGR.Operational.TrustedFilterRatioDensity

/-! Density and actual sequences of lawful finite source procedures. Closure
membership is not called exact finite reachability. No limit procedure is
accepted here; the completion rule and its returns are defined separately. -/
noncomputable section
open Filter
namespace SixBirdsQGGR.Operational.History
open TrustedFilter

def ray (z : ℂ) : Data :=
  (fun i => if i=0 then Complex.normSq z / (Complex.normSq z+1)
    else 1 / (Complex.normSq z+1), z / (Complex.normSq z+1 : ℂ))

theorem ray_denominator_positive (z : ℂ) : 0 < Complex.normSq z + 1 := by
  exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg z) zero_lt_one

theorem ray_condition (z : ℂ) :
    condition (pureData (fun i => if i=0 then z else 1)) = ray z := by
  have hz := (ray_denominator_positive z).ne'
  apply Prod.ext
  · funext i
    fin_cases i <;>
      simp [condition,mass,pureData,ray,hz,div_eq_mul_inv,mul_comm]
  · simp [condition,mass,pureData,ray,hz,Complex.real_smul,
      Complex.ofReal_inv,Complex.ofReal_add,div_eq_mul_inv,mul_comm]

theorem condition_pure_ratio (a : Amplitudes) (ha : a 1 ≠ 0) :
    condition (pureData a) = ray (a 0 / a 1) := by
  have he : a = fun i => a 1 * (if i=0 then a 0 / a 1 else 1) := by
    funext i
    fin_cases i
    · norm_num
      rw [← mul_div_assoc,mul_div_cancel_left₀ _ ha]
    · norm_num
  calc
    _ = condition (pureData (fun i => a 1 * (if i=0 then a 0 / a 1 else 1))) :=
      congrArg (fun b => condition (pureData b)) he
    _ = _ := by
      rw [pure_smul,condition_scale _ (Complex.normSq_pos.mpr ha)]
      exact ray_condition _

theorem selected_preparation_ray (P : List Symbol) :
    evaluate (selectedPreparation P) = ray (ratio P) := by
  rw [selected_preparation_return,condition_pure_ratio _ (selected_nonzero P 1)]
  rfl

theorem ray_continuous : Continuous ray := by
  have hR : ∀ z : ℂ, Complex.normSq z + 1 ≠ 0 := fun z => (ray_denominator_positive z).ne'
  have hC : ∀ z : ℂ, (Complex.normSq z+1 : ℂ) ≠ 0 := by
    intro z
    exact_mod_cast hR z
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    fin_cases i <;> dsimp [ray] <;> fun_prop (disch := aesop)
  · dsimp [ray]
    fun_prop (disch := aesop)

def FinitePrepared : Set Data := {s | ∃ p : Preparation, Lawful p ∧ evaluate p = s}

theorem selected_prepared (P : List Symbol) : ray (ratio P) ∈ FinitePrepared :=
  ⟨selectedPreparation P,selected_preparation_lawful P,selected_preparation_ray P⟩

theorem endpoints_prepared (c : Fin 2) : endpoint c ∈ FinitePrepared :=
  ⟨endpointPreparation c,endpoint_preparation_lawful c,endpoint_preparation_return c⟩

theorem ray_mem_preparation_closure (z : ℂ) : ray z ∈ closure FinitePrepared := by
  have hc : IsClosed {z : ℂ | ray z ∈ closure FinitePrepared} :=
    isClosed_closure.preimage ray_continuous
  have hs : Set.range (fun p : (ℤ × ℤ) × ℤ => ratio (integerWord p.1.1 p.1.2 p.2)) ⊆
      {z : ℂ | ray z ∈ closure FinitePrepared} := by
    rintro z ⟨p,rfl⟩
    exact subset_closure (selected_prepared _)
  exact closure_minimal hs hc (integer_ratios_dense z)

theorem ray_preparation_sequence (z : ℂ) :
    ∃ p : ℕ → Preparation, (∀ n, Lawful (p n)) ∧
      Tendsto (fun n => evaluate (p n)) atTop (nhds (ray z)) := by
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (ray_mem_preparation_closure z)
  choose p hp he using hu
  refine ⟨p,hp,?_⟩
  simpa only [he] using ht

end SixBirdsQGGR.Operational.History
