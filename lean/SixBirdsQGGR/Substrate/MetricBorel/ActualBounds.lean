import SixBirdsQGGR.Substrate.MetricBorel.CertShard0
import SixBirdsQGGR.Substrate.MetricBorel.CertShard1
import SixBirdsQGGR.Substrate.MetricBorel.CertShard2
import SixBirdsQGGR.Substrate.MetricBorel.CertShard3
import SixBirdsQGGR.Substrate.MetricBorel.CertShard4
import SixBirdsQGGR.Substrate.MetricBorel.CertShard5
import SixBirdsQGGR.Substrate.MetricBorel.CertShard6
import SixBirdsQGGR.Substrate.MetricBorel.CertShard7
import SixBirdsQGGR.Substrate.Inputs.KernelInputs
import SixBirdsQGGR.Substrate.MetricBorel.RealBounds

noncomputable section
namespace SixBirdsQGGR.Substrate.MetricBorel
open InputCode
def exponent (k : Fin 1304) : ℕ := match (finProdFinEquiv.symm k : Fin 8 × Fin 163).1.val with
 | 0 => CertShard0.exponent (finProdFinEquiv.symm k : Fin 8 × Fin 163).2
 | 1 => CertShard1.exponent (finProdFinEquiv.symm k : Fin 8 × Fin 163).2
 | 2 => CertShard2.exponent (finProdFinEquiv.symm k : Fin 8 × Fin 163).2
 | 3 => CertShard3.exponent (finProdFinEquiv.symm k : Fin 8 × Fin 163).2
 | 4 => CertShard4.exponent (finProdFinEquiv.symm k : Fin 8 × Fin 163).2
 | 5 => CertShard5.exponent (finProdFinEquiv.symm k : Fin 8 × Fin 163).2
 | 6 => CertShard6.exponent (finProdFinEquiv.symm k : Fin 8 × Fin 163).2
 | _ => CertShard7.exponent (finProdFinEquiv.symm k : Fin 8 × Fin 163).2
theorem all_certificates (k : Fin 1304) : Certificate (exponent k) (allCode k) := by
  obtain ⟨⟨s,r⟩,rfl⟩ := (finProdFinEquiv : Fin 8 × Fin 163 ≃ Fin 1304).surjective k
  fin_cases s
  · simpa only [exponent,allCode,Equiv.symm_apply_apply] using CertShard0.checked r
  · simpa only [exponent,allCode,Equiv.symm_apply_apply] using CertShard1.checked r
  · simpa only [exponent,allCode,Equiv.symm_apply_apply] using CertShard2.checked r
  · simpa only [exponent,allCode,Equiv.symm_apply_apply] using CertShard3.checked r
  · simpa only [exponent,allCode,Equiv.symm_apply_apply] using CertShard4.checked r
  · simpa only [exponent,allCode,Equiv.symm_apply_apply] using CertShard5.checked r
  · simpa only [exponent,allCode,Equiv.symm_apply_apply] using CertShard6.checked r
  · simpa only [exponent,allCode,Equiv.symm_apply_apply] using CertShard7.checked r
def caseIndex (c : Fin 2122) : Fin 1304 := caseIndices[c.val]' (by rw [case_indices_size];exact c.isLt)
theorem case_certificates (c : Fin 2122) : Certificate (exponent (caseIndex c)) (caseCode c) := all_certificates (caseIndex c)
theorem actual_half_bound (c : Fin 2122) (x y : Fin 4) (hxy : x≠y) : InputFamily.symmetrized retainedK c x y≤1/2 :=
  certified_macro_half retainedK c _ _ (case_certificates c) rfl x y hxy
theorem actual_positive_star (c : Fin 2122) (x : Fin 4) (hx : x≠1) : 0<InputFamily.symmetrized retainedK c 1 x :=
  certified_macro_star retainedK c _ _ (case_certificates c) rfl x hx
end SixBirdsQGGR.Substrate.MetricBorel
