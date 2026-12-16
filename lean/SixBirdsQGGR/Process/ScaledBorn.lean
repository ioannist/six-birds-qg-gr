import SixBirdsQGGR.Process.Born

/-! Homogeneous TP block contractions. Off-diagonal ancillary blocks have
scale zero, while diagonal blocks have scale one; no block positivity is assumed. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process

def ScaledTP (scaleA : ℂ) (M : Choi) : Prop :=
  ∀ a b, ∑ x : Qubit, M (a,x) (b,x) = scaleA * (if a = b then 1 else 0)

theorem bornLab_AB_scaled (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (scaleA scaleB : ℂ) (M N : Choi) (hM : ScaledTP scaleA M) (hN : ScaledTP scaleB N) :
    bornLab M N (labAB ψ) = scaleA * scaleB := by
  rw [bornLab_AB_formula]
  have hy (a b x z : Qubit) :
      (∑ y : Qubit, M (a,x) (b,z) * N (x,y) (z,y) * (ψ b * star (ψ a))) =
        scaleB * (if x = z then M (a,x) (b,z) * (ψ b * star (ψ a)) else 0) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hN x z]
    split_ifs <;> simp <;> ring
  simp_rw [hy]
  have hz (a b x : Qubit) :
      (∑ z : Qubit, scaleB * (if x = z then M (a,x) (b,z) * (ψ b * star (ψ a)) else 0)) =
        scaleB * (M (a,x) (b,x) * (ψ b * star (ψ a))) := by
    simp [mul_ite]
  simp_rw [hz]
  have hx (a b : Qubit) :
      (∑ x : Qubit, scaleB * (M (a,x) (b,x) * (ψ b * star (ψ a)))) =
        scaleB * scaleA * (if a = b then ψ b * star (ψ a) else 0) := by
    rw [← Finset.mul_sum, ← Finset.sum_mul, hM a b]
    split_ifs <;> simp <;> ring
  simp_rw [hx]
  have hn : (∑ a : Qubit, ∑ b : Qubit,
      if a = b then ψ b * star (ψ a) else 0) = 1 := by
    simpa [Normalized,Fin.sum_univ_two,mul_comm] using hψ
  simp_rw [← Finset.mul_sum]
  rw [hn,mul_one,mul_comm]

theorem bornLab_BA_scaled (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (scaleA scaleB : ℂ) (M N : Choi) (hM : ScaledTP scaleA M) (hN : ScaledTP scaleB N) :
    bornLab M N (labBA ψ) = scaleA * scaleB := by
  rw [bornLab_BA_swap,bornLab_AB_scaled ψ hψ scaleB scaleA N M hN hM,mul_comm]

theorem bornLab_switch_scaled (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit)
    (scaleA scaleB : ℂ) (M N : Choi) (hM : ScaledTP scaleA M) (hN : ScaledTP scaleB N) :
    bornLab M N (discardFinal (switch ψ ρ.matrix)) = scaleA * scaleB := by
  rw [discardFinal_switch,bornLab_linear,bornLab_AB_scaled ψ hψ scaleA scaleB M N hM hN,
    bornLab_BA_scaled ψ hψ scaleA scaleB M N hM hN,← add_mul,control_weights_sum_one,one_mul]

end SixBirdsQGGR.Process
