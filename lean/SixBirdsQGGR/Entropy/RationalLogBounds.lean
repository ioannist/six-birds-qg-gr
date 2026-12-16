import SixBirdsQGGR.Entropy.LogSeriesBounds
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Floor

/-! Soundness of exact rational logarithm witnesses. Normalization is checked
by a rational identity and range constraints. This does not assert that an
external normalization loop terminates or that a JSON parser returns the witness.
No analytic conclusion is a field of the witness. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.LogCertificate

def seriesPartialRat (z : ℚ) (n : ℕ) : ℚ :=
  2*∑ j∈Finset.range n,z^(2*j+1)/((2*j+1 : ℕ) : ℚ)

def seriesTailRat (z : ℚ) (n : ℕ) : ℚ :=
  2*z^(2*n+1)/(((2*n+1 : ℕ) : ℚ)*(1-z^2))

def rawLowerRat (y : ℚ) (n : ℕ) : ℚ := seriesPartialRat ((y-1)/(y+1)) n
def rawUpperRat (y : ℚ) (n : ℕ) : ℚ :=
  rawLowerRat y n+seriesTailRat ((y-1)/(y+1)) n

theorem seriesPartialRat_cast (z : ℚ) (n : ℕ) :
    (seriesPartialRat z n : ℝ)=seriesPartial (z : ℝ) n := by
  simp [seriesPartialRat,seriesPartial]

theorem seriesTailRat_cast (z : ℚ) (n : ℕ) :
    (seriesTailRat z n : ℝ)=seriesTail (z : ℝ) n := by
  simp [seriesTailRat,seriesTail]

theorem rawLowerRat_cast (y : ℚ) (n : ℕ) :
    (rawLowerRat y n : ℝ)=rawLower (y : ℝ) n := by
  simp [rawLowerRat,rawLower,seriesPartialRat_cast]

theorem rawUpperRat_cast (y : ℚ) (n : ℕ) :
    (rawUpperRat y n : ℝ)=rawUpper (y : ℝ) n := by
  simp [rawUpperRat,rawUpper,rawLowerRat_cast,seriesTailRat_cast]

theorem raw_rational_log_bounds (y : ℚ) (hy : 1 ≤ y) (n : ℕ) :
    (rawLowerRat y n : ℝ) ≤ Real.log (y : ℝ) ∧
      Real.log (y : ℝ) ≤ (rawUpperRat y n : ℝ) := by
  simpa only [rawLowerRat_cast,rawUpperRat_cast] using
    raw_log_bounds (y : ℝ) (by exact_mod_cast hy) n

structure Witness where
  argument : ℚ
  reduced : ℚ
  exponent : ℤ
  terms : ℕ
  deriving DecidableEq

def Witness.Valid (w : Witness) : Prop :=
  1 ≤ w.reduced ∧ w.reduced < 2 ∧ 0 < w.terms ∧
    w.argument=w.reduced*(2 : ℚ)^w.exponent

instance (w : Witness) : Decidable w.Valid := by unfold Witness.Valid; infer_instance

def Witness.lower (w : Witness) : ℚ :=
  rawLowerRat w.reduced w.terms + (w.exponent : ℚ)*
    (if 0 ≤ w.exponent then rawLowerRat 2 w.terms else rawUpperRat 2 w.terms)

def Witness.upper (w : Witness) : ℚ :=
  rawUpperRat w.reduced w.terms + (w.exponent : ℚ)*
    (if 0 ≤ w.exponent then rawUpperRat 2 w.terms else rawLowerRat 2 w.terms)

theorem Witness.argument_pos (w : Witness) (hw : w.Valid) : 0 < w.argument := by
  rw [hw.2.2.2]
  exact mul_pos (lt_of_lt_of_le (by norm_num) hw.1) (zpow_pos (by norm_num) _)

theorem Witness.log_identity (w : Witness) (hw : w.Valid) :
    Real.log (w.argument : ℝ)=Real.log (w.reduced : ℝ)+(w.exponent : ℝ)*Real.log 2 := by
  have hr : (0 : ℝ) < (w.reduced : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℚ)<1) hw.1)
  have he := congrArg (fun q : ℚ => (q : ℝ)) hw.2.2.2
  push_cast at he
  rw [he,Real.log_mul (ne_of_gt hr) (ne_of_gt (zpow_pos (by norm_num) _)),Real.log_zpow]

theorem Witness.log_bounds (w : Witness) (hw : w.Valid) :
    (w.lower : ℝ) ≤ Real.log (w.argument : ℝ) ∧
      Real.log (w.argument : ℝ) ≤ (w.upper : ℝ) := by
  have hy := raw_rational_log_bounds w.reduced hw.1 w.terms
  have h2 := raw_rational_log_bounds 2 (by norm_num) w.terms
  rw [w.log_identity hw]
  by_cases hk : 0 ≤ w.exponent
  · have hkR : (0 : ℝ) ≤ w.exponent := by exact_mod_cast hk
    simp only [Witness.lower,Witness.upper,if_pos hk,Rat.cast_add,Rat.cast_mul,Rat.cast_intCast]
    exact ⟨add_le_add hy.1 (mul_le_mul_of_nonneg_left h2.1 hkR),
      add_le_add hy.2 (mul_le_mul_of_nonneg_left h2.2 hkR)⟩
  · have hkR : (w.exponent : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (lt_of_not_ge hk))
    simp only [Witness.lower,Witness.upper,if_neg hk,Rat.cast_add,Rat.cast_mul,Rat.cast_intCast]
    exact ⟨add_le_add hy.1 (mul_le_mul_of_nonpos_left h2.2 hkR),
      add_le_add hy.2 (mul_le_mul_of_nonpos_left h2.1 hkR)⟩

def Witness.Accept (w : Witness) (lo hi : ℚ) : Prop :=
  w.Valid ∧ lo ≤ w.lower ∧ w.upper ≤ hi

instance (w : Witness) (lo hi : ℚ) : Decidable (w.Accept lo hi) := by
  unfold Witness.Accept; infer_instance

def Witness.check (w : Witness) (lo hi : ℚ) : Bool := decide (w.Accept lo hi)

theorem Witness.check_sound (w : Witness) (lo hi : ℚ) (h : w.check lo hi=true) :
    (lo : ℝ) ≤ Real.log (w.argument : ℝ) ∧ Real.log (w.argument : ℝ) ≤ (hi : ℝ) := by
  have ha : w.Accept lo hi := of_decide_eq_true h
  have hb := w.log_bounds ha.1
  have hl : (lo : ℝ) ≤ (w.lower : ℝ) := by exact_mod_cast ha.2.1
  have hu : (w.upper : ℝ) ≤ (hi : ℝ) := by exact_mod_cast ha.2.2
  exact ⟨hl.trans hb.1,hb.2.trans hu⟩

def signedLower {R : Type*} [Ring R] [LinearOrder R] (c l u : R) : R :=
  c*(if 0 ≤ c then l else u)

def signedUpper {R : Type*} [Ring R] [LinearOrder R] (c l u : R) : R :=
  c*(if 0 ≤ c then u else l)

theorem signed_bounds {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] (c l u x : R)
    (h : l ≤ x ∧ x ≤ u) : signedLower c l u ≤ c*x ∧ c*x ≤ signedUpper c l u := by
  by_cases hc : 0 ≤ c
  · simp only [signedLower,signedUpper,if_pos hc]
    exact ⟨mul_le_mul_of_nonneg_left h.1 hc,mul_le_mul_of_nonneg_left h.2 hc⟩
  · simp only [signedLower,signedUpper,if_neg hc]
    exact ⟨mul_le_mul_of_nonpos_left h.2 (le_of_lt (lt_of_not_ge hc)),
      mul_le_mul_of_nonpos_left h.1 (le_of_lt (lt_of_not_ge hc))⟩

theorem signed_sum_bounds {ι R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    (s : Finset ι) (c l u x : ι → R) (h : ∀ i∈s,l i ≤ x i ∧ x i ≤ u i) :
    (∑ i∈s,signedLower (c i) (l i) (u i)) ≤ ∑ i∈s,c i*x i ∧
      (∑ i∈s,c i*x i) ≤ ∑ i∈s,signedUpper (c i) (l i) (u i) := by
  exact ⟨Finset.sum_le_sum (fun i hi => (signed_bounds _ _ _ _ (h i hi)).1),
    Finset.sum_le_sum (fun i hi => (signed_bounds _ _ _ _ (h i hi)).2)⟩

theorem signedLower_cast (c l u : ℚ) :
    ((signedLower c l u : ℚ) : ℝ)=signedLower (c : ℝ) (l : ℝ) (u : ℝ) := by
  by_cases hc : 0 ≤ c
  · have hcR : (0 : ℝ) ≤ c := by exact_mod_cast hc
    simp [signedLower,hc,hcR]
  · have hcR : ¬(0 : ℝ) ≤ c := by exact_mod_cast hc
    simp [signedLower,hc,hcR]

theorem signedUpper_cast (c l u : ℚ) :
    ((signedUpper c l u : ℚ) : ℝ)=signedUpper (c : ℝ) (l : ℝ) (u : ℝ) := by
  by_cases hc : 0 ≤ c
  · have hcR : (0 : ℝ) ≤ c := by exact_mod_cast hc
    simp [signedUpper,hc,hcR]
  · have hcR : ¬(0 : ℝ) ≤ c := by exact_mod_cast hc
    simp [signedUpper,hc,hcR]

theorem witness_sum_bounds {ι : Type*} (s : Finset ι) (c : ι → ℚ) (w : ι → Witness)
    (hw : ∀ i∈s,(w i).Valid) :
    ((∑ i∈s,signedLower (c i) (w i).lower (w i).upper : ℚ) : ℝ) ≤
        ∑ i∈s,(c i : ℝ)*Real.log ((w i).argument : ℝ) ∧
      (∑ i∈s,(c i : ℝ)*Real.log ((w i).argument : ℝ)) ≤
        ((∑ i∈s,signedUpper (c i) (w i).lower (w i).upper : ℚ) : ℝ) := by
  simpa only [Rat.cast_sum,signedLower_cast,signedUpper_cast] using
    signed_sum_bounds s (fun i => (c i : ℝ)) (fun i => ((w i).lower : ℝ))
      (fun i => ((w i).upper : ℝ)) (fun i => Real.log ((w i).argument : ℝ))
      (fun i hi => (w i).log_bounds (hw i hi))

def outwardLower (q : ℚ) (scale : ℕ) : ℚ := (⌊q*scale⌋ : ℤ)/(scale : ℚ)
def outwardUpper (q : ℚ) (scale : ℕ) : ℚ := (⌈q*scale⌉ : ℤ)/(scale : ℚ)

theorem outwardLower_le (q : ℚ) (scale : ℕ) (hs : 0 < scale) :
    outwardLower q scale ≤ q := by
  exact (div_le_iff₀ (by exact_mod_cast hs : (0:ℚ)<scale)).mpr (Int.floor_le _)

theorem le_outwardUpper (q : ℚ) (scale : ℕ) (hs : 0 < scale) :
    q ≤ outwardUpper q scale := by
  exact (le_div_iff₀ (by exact_mod_cast hs : (0:ℚ)<scale)).mpr (Int.le_ceil _)

theorem outward_bounds (lo hi : ℚ) (x : ℝ) (h : (lo : ℝ) ≤ x ∧ x ≤ (hi : ℝ))
    (scale : ℕ) (hs : 0 < scale) :
    (outwardLower lo scale : ℝ) ≤ x ∧ x ≤ (outwardUpper hi scale : ℝ) := by
  have hl : (outwardLower lo scale : ℝ) ≤ (lo : ℝ) := by exact_mod_cast outwardLower_le lo scale hs
  have hu : (hi : ℝ) ≤ (outwardUpper hi scale : ℝ) := by exact_mod_cast le_outwardUpper hi scale hs
  exact ⟨hl.trans h.1,h.2.trans hu⟩

end SixBirdsQGGR.LogCertificate
