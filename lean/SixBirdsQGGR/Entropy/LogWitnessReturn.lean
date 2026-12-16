import SixBirdsQGGR.Entropy.RationalLogProgram

/-! Every independently valid normalization record is exactly the output of
the proved original two-loop algorithm. Validity contains only rational range,
identity and term-count facts, and supplies no algorithmic return assumption. -/
namespace SixBirdsQGGR.LogCertificate

theorem Witness.exponent_eq_index (w : Witness) (hw : w.Valid) :
    w.exponent=dyadicIndex w.argument := by
  have hp : 0<(2:ℚ)^w.exponent := zpow_pos (by norm_num) _
  apply Eq.symm
  apply dyadicIndex_of_bounds w.argument (w.argument_pos hw)
  · rw [hw.2.2.2]
    nlinarith [hw.1]
  · rw [hw.2.2.2,zpow_add₀ (by norm_num : (2:ℚ)≠0),zpow_one]
    nlinarith [hw.2.1]

theorem Witness.generated_return (w : Witness) (hw : w.Valid) :
    Normalization.witness w.argument (w.argument_pos hw) w.terms=w := by
  have hk := w.exponent_eq_index hw
  have hred : (Normalization.normalize w.argument (w.argument_pos hw)).current=w.reduced := by
    have hv := Normalization.normalize_value w.argument (w.argument_pos hw)
    change w.argument=(Normalization.normalize w.argument (w.argument_pos hw)).current*
      (2:ℚ)^(Normalization.normalize w.argument (w.argument_pos hw)).exponent at hv
    rw [Normalization.normalize_exponent,← hk] at hv
    exact (mul_left_inj' (zpow_ne_zero w.exponent (by norm_num : (2:ℚ)≠0))).mp
      (hv.symm.trans hw.2.2.2)
  have hexp : (Normalization.normalize w.argument (w.argument_pos hw)).exponent=w.exponent := by
    rw [Normalization.normalize_exponent,hk]
  cases w
  simp only [Normalization.witness,Witness.mk.injEq]
  exact ⟨trivial,hred,hexp,trivial⟩

theorem Witness.program_return (w : Witness) (hw : w.Valid) :
    logBoundsProgram w.argument w.terms=some (w.lower,w.upper) := by
  rw [logBoundsProgram_eq_witness w.argument (w.argument_pos hw) w.terms hw.2.2.1,
    w.generated_return hw]

theorem Witness.rounded_program_return (w : Witness) (hw : w.Valid) (scale : ℕ) (hs : 0<scale) :
    roundedLogBoundsProgram w.argument w.terms scale=
      some (outwardLower w.lower scale,outwardUpper w.upper scale) := by
  simp only [roundedLogBoundsProgram,if_pos hs,w.program_return hw,Option.map_some]

end SixBirdsQGGR.LogCertificate
