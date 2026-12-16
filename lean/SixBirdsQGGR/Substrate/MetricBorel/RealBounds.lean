import SixBirdsQGGR.Substrate.MetricBorel.NatBounds

/-! Transfer arithmetic certificates to the unchanged P112 proxy, symmetrized
macro probabilities and literal logarithmic edge costs. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Substrate.MetricBorel
open InputCode InputCode.Flow InputFamily Retained

theorem real_block_mono {K L : Kernel} (h : ∀ i j,K i j≤L i j) (x y : Fin 4) :
    realBlock K x y≤realBlock L x y := by
  apply Finset.sum_le_sum
  intro i _
  split_ifs
  · apply Finset.sum_le_sum
    intro j _
    split_ifs
    · exact h i j
    · exact le_rfl
  · exact le_rfl

theorem real_block_mul (c : ℝ) (K : Kernel) (x y : Fin 4) :
    realBlock (fun i j => c*K i j) x y=c*realBlock K x y := by
  unfold realBlock
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  · simp

theorem macro_block_return (K : Fin 2122 → Kernel) (a : Fin 2122) (x y : Fin 4) :
    macroKernel K a x y=realBlock (proxy (K a)) x y/8 := by
  rw [macroKernel,Matrix.mul_assoc,Matrix.mul_apply]
  simp only [prototype,micro,Matrix.mul_apply,GeoSBT.coarseMatrix,mul_ite,mul_one,mul_zero]
  unfold realBlock
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> ring

theorem certified_rows (d : ℕ) (F : Fin 32 → Row) (h : Certificate d F) (i : Fin 32) :
    (7/8 : ℝ)≤rows (rawKernel F) i ∧ rows (rawKernel F) i≤2 := by
  rw [real_rows_scaled d F h.1]
  have hL : (0 : ℝ)<2^d := by positivity
  have hlo : (7 : ℝ)*2^d≤8*(rowMass d F i : ℝ) := by
    exact_mod_cast (by simpa only [row_total_mass] using (h.2.1 i).1 : 7*2^d≤8*rowMass d F i)
  have hup : (rowMass d F i : ℝ)≤2*2^d := by
    exact_mod_cast (by simpa only [row_total_mass] using (h.2.1 i).2 : rowMass d F i≤2*2^d)
  constructor
  · apply (le_div_iff₀ hL).mpr
    linarith
  · exact (div_le_iff₀ hL).mpr hup

theorem certified_raw_cross (d : ℕ) (F : Fin 32 → Row) (h : Certificate d F)
    (x y : Fin 4) (hxy : x≠y) :
    realBlock (rawKernel F) x y+realBlock (rawKernel F) y x≤7 := by
  rw [real_block_scaled d F h.1,real_block_scaled d F h.1,← add_div]
  have hc : ((cross d F x y : ℕ) : ℝ)≤7*(2 : ℝ)^d := by
    exact_mod_cast certificate_cross d F h x y hxy
  simpa only [cross,Nat.cast_add] using (div_le_iff₀ (by positivity : (0 : ℝ)<2^d)).mpr hc

theorem certified_raw_star (d : ℕ) (F : Fin 32 → Row) (h : Certificate d F)
    (x : Fin 4) (hx : x≠1) :
    0<realBlock (rawKernel F) 1 x+realBlock (rawKernel F) x 1 := by
  rw [real_block_scaled d F h.1,real_block_scaled d F h.1,← add_div]
  have hc : (0 : ℝ)<(cross d F 1 x : ℕ) := by exact_mod_cast h.2.2.2 x hx
  exact div_pos (by simpa only [cross,Nat.cast_add] using hc) (by positivity)

theorem certified_proxy_sandwich (d : ℕ) (F : Fin 32 → Row) (h : Certificate d F)
    (i j : Fin 32) :
    (1/2 : ℝ)*rawKernel F i j≤proxy (rawKernel F) i j ∧
      proxy (rawKernel F) i j≤(8/7 : ℝ)*rawKernel F i j := by
  have hr := certified_rows d F h i
  have hp : 0<rows (rawKernel F) i := lt_of_lt_of_le (by norm_num) hr.1
  have hn : 0≤rawKernel F i j := coefficient_nonnegative _ _
  unfold proxy
  constructor
  · have hb := div_le_div_of_nonneg_left hn hp hr.2
    convert hb using 1 <;> ring
  · have hb := div_le_div_of_nonneg_left hn (by norm_num : (0 : ℝ)<7/8) hr.1
    convert hb using 1 <;> ring

theorem certified_macro_half (K : Fin 2122 → Kernel) (a : Fin 2122)
    (d : ℕ) (F : Fin 32 → Row) (h : Certificate d F) (hK : K a=rawKernel F)
    (x y : Fin 4) (hxy : x≠y) : symmetrized K a x y≤1/2 := by
  have hbxy := real_block_mono (fun i j => (certified_proxy_sandwich d F h i j).2) x y
  have hbyx := real_block_mono (fun i j => (certified_proxy_sandwich d F h i j).2) y x
  rw [real_block_mul] at hbxy hbyx
  have hc := certified_raw_cross d F h x y hxy
  unfold symmetrized
  rw [macro_block_return,macro_block_return,hK]
  linarith

theorem certified_macro_star (K : Fin 2122 → Kernel) (a : Fin 2122)
    (d : ℕ) (F : Fin 32 → Row) (h : Certificate d F) (hK : K a=rawKernel F)
    (x : Fin 4) (hx : x≠1) : 0<symmetrized K a 1 x := by
  have hbxy := real_block_mono (fun i j => (certified_proxy_sandwich d F h i j).1) 1 x
  have hbyx := real_block_mono (fun i j => (certified_proxy_sandwich d F h i j).1) x 1
  rw [real_block_mul] at hbxy hbyx
  have hc := certified_raw_star d F h x hx
  unfold symmetrized
  rw [macro_block_return,macro_block_return,hK]
  linarith

end SixBirdsQGGR.Substrate.MetricBorel
