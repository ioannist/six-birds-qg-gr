import SixBirdsQGGR.Substrate.Inputs.RetainedAction

/-! Exact zero acquisition error is the native dyadic decoding contract.
This file proves the distinct row-normalization proxy error, with no assertion
that proxy dynamics equal the original normalized original-K powers. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Substrate.Retained

theorem normalization_l1 {I : Type*} [Fintype I] (x : I → ℝ) (hx : ∀ i,0 ≤ x i)
    (ht : 0 < ∑ i,x i) : (∑ i,|x i/(∑ j,x j)-x i|)=|1-∑ i,x i| := by
  have he (i : I) : |x i/(∑ j,x j)-x i|=x i*|1/(∑ j,x j)-1| := by
    rw [show x i/(∑ j,x j)-x i=x i*(1/(∑ j,x j)-1) by ring,
      abs_mul,abs_of_nonneg (hx i)]
  simp_rw [he]
  rw [← Finset.sum_mul]
  calc
    _ = |(∑ i,x i)*(1/(∑ j,x j)-1)| := by rw [abs_mul,abs_of_pos ht]
    _ = _ := by congr 1;field_simp [ht.ne']

theorem proxy_row_l1 (K : Kernel) (hK : ∀ i j,0 ≤ K i j) (hrow : ∀ i,0 < rows K i) (i : Wire) :
    (∑ j,|proxy K i j-K i j|)=|1-rows K i| :=
  normalization_l1 (K i) (hK i) (hrow i)

theorem total_mass_fidelity (K : Kernel) (p : BornCalculus.Simplex32) (δ : ℝ)
    (hδ : ∀ i,|rows K i-1| ≤ δ) : |total K p.val-1| ≤ δ := by
  have he : total K p.val-1=∑ i,p.val i*(rows K i-1) := by
    rw [total_row_formula]
    simp only [mul_sub,Finset.sum_sub_distrib,mul_one,p.property.2]
  rw [he]
  calc
    _ ≤ ∑ i,|p.val i*(rows K i-1)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i,p.val i*|rows K i-1| := by simp only [abs_mul,abs_of_nonneg (p.property.1 _)]
    _ ≤ ∑ i,p.val i*δ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hδ i) (p.property.1 i))
    _ = δ := by rw [← Finset.sum_mul,p.property.2,one_mul]

theorem raw_proxy_fidelity (K : Kernel) (hK : ∀ i j,0 ≤ K i j) (hrow : ∀ i,0 < rows K i)
    (p : BornCalculus.Simplex32) (δ : ℝ) (hδ : ∀ i,|rows K i-1| ≤ δ) :
    (∑ j,|raw (proxy K) p.val j-raw K p.val j|) ≤ δ := by
  have he (j : Wire) : |raw (proxy K) p.val j-raw K p.val j| ≤
      ∑ i,p.val i*|proxy K i j-K i j| := by
    unfold raw
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i,|p.val i*proxy K i j-p.val i*K i j| := Finset.abs_sum_le_sum_abs _ _
      _ = _ := by simp only [← mul_sub,abs_mul,abs_of_nonneg (p.property.1 _)]
  calc
    _ ≤ ∑ j,∑ i,p.val i*|proxy K i j-K i j| := Finset.sum_le_sum (fun j _ => he j)
    _ = ∑ i,p.val i*(∑ j,|proxy K i j-K i j|) := by rw [Finset.sum_comm];simp only [Finset.mul_sum]
    _ = ∑ i,p.val i*|1-rows K i| := by simp_rw [proxy_row_l1 K hK hrow]
    _ ≤ ∑ i,p.val i*δ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
      (by simpa only [abs_sub_comm] using hδ i) (p.property.1 i))
    _ = δ := by rw [← Finset.sum_mul,p.property.2,one_mul]

theorem original_vs_proxy_fidelity (K : Kernel) (hK : ∀ i j,0 ≤ K i j) (hrow : ∀ i,0 < rows K i)
    (p : BornCalculus.Simplex32) (δ : ℝ) (hδ : ∀ i,|rows K i-1| ≤ δ) :
    (∑ j,|normalized K p.val j-raw (proxy K) p.val j|) ≤ 2*δ := by
  have hm : (∑ j,|normalized K p.val j-raw K p.val j|)=|1-total K p.val| :=
    normalization_l1 (raw K p.val) (raw_nonnegative K hK p.val p.property.1) (total_positive K hrow p)
  calc
    _ ≤ ∑ j,(|normalized K p.val j-raw K p.val j|+|raw K p.val j-raw (proxy K) p.val j|) :=
      Finset.sum_le_sum (fun j _ => abs_sub_le _ _ _)
    _ = (∑ j,|normalized K p.val j-raw K p.val j|)+(∑ j,|raw (proxy K) p.val j-raw K p.val j|) := by
      rw [Finset.sum_add_distrib];simp only [abs_sub_comm]
    _ ≤ δ+δ := add_le_add (by rw [hm];simpa only [abs_sub_comm] using total_mass_fidelity K p δ hδ)
      (raw_proxy_fidelity K hK hrow p δ hδ)
    _ = _ := by ring

def rowDefect (K : Kernel) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => |rows K i-1|)

theorem row_defect_bounds (K : Kernel) (i : Wire) : |rows K i-1| ≤ rowDefect K :=
  Finset.le_sup' (fun i => |rows K i-1|) (Finset.mem_univ i)

theorem actual_proxy_fidelity (K : Kernel) (hK : ∀ i j,0 ≤ K i j) (hrow : ∀ i,0 < rows K i)
    (p : BornCalculus.Simplex32) :
    (∑ j,|normalized K p.val j-raw (proxy K) p.val j|) ≤ 2*rowDefect K :=
  original_vs_proxy_fidelity K hK hrow p (rowDefect K) (row_defect_bounds K)

end SixBirdsQGGR.Substrate.Retained
