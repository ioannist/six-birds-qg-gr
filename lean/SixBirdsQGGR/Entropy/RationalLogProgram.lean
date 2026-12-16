import SixBirdsQGGR.Entropy.LogNormalizationCorrectness

/-! A total exact-rational model of rational_logs.log_bounds on rational
inputs and natural term counts. It performs the actual two guarded loops,
ordered range accumulation, geometric tail and signed endpoint selection.
Invalid arguments return none. Python object conversion and JSON parsing are
separate representation obligations. -/
open scoped BigOperators
namespace SixBirdsQGGR.LogCertificate

def rangeAccumulate (f : ℕ → ℚ) (n : ℕ) (acc : ℚ) : ℚ :=
  (List.range n).foldl (fun total j => total+f j) acc

theorem rangeAccumulate_eq (f : ℕ → ℚ) (n : ℕ) (acc : ℚ) :
    rangeAccumulate f n acc=acc+∑ j∈Finset.range n,f j := by
  induction n with
  | zero => simp [rangeAccumulate]
  | succ n ih =>
      simp only [rangeAccumulate,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      change rangeAccumulate f n acc+f n=_
      rw [ih,Finset.sum_range_succ]
      ring

def seriesProgram (y : ℚ) (n : ℕ) : ℚ × ℚ :=
  let z := (y-1)/(y+1)
  let partialSum := 2*rangeAccumulate (fun j => z^(2*j+1)/((2*j+1:ℕ):ℚ)) n 0
  let tail := 2*z^(2*n+1)/(((2*n+1:ℕ):ℚ)*(1-z*z))
  (partialSum,partialSum+tail)

theorem seriesProgram_eq (y : ℚ) (n : ℕ) :
    seriesProgram y n=(rawLowerRat y n,rawUpperRat y n) := by
  simp [seriesProgram,rangeAccumulate_eq,rawLowerRat,rawUpperRat,seriesPartialRat,
    seriesTailRat,pow_two]

def logBoundsProgram (x : ℚ) (n : ℕ := 24) : Option (ℚ × ℚ) :=
  if bad : x≤0 ∨ n<1 then none else
    let hx : 0<x := lt_of_not_ge (fun h => bad (Or.inl h))
    let state := Normalization.normalize x hx
    let bounds := seriesProgram state.current n
    let two := seriesProgram 2 n
    if 0≤state.exponent then
      some (bounds.1+(state.exponent:ℚ)*two.1,bounds.2+(state.exponent:ℚ)*two.2)
    else some (bounds.1+(state.exponent:ℚ)*two.2,bounds.2+(state.exponent:ℚ)*two.1)

theorem logBoundsProgram_eq_witness (x : ℚ) (hx : 0<x) (n : ℕ) (hn : 0<n) :
    logBoundsProgram x n=some ((Normalization.witness x hx n).lower,
      (Normalization.witness x hx n).upper) := by
  have hb : ¬(x≤0 ∨ n<1) := by
    rintro (h|h)
    · exact not_le_of_gt hx h
    · omega
  simp only [logBoundsProgram,dif_neg hb,seriesProgram_eq,Normalization.witness,
    Witness.lower,Witness.upper]
  split_ifs <;> rfl

theorem logBoundsProgram_none_iff (x : ℚ) (n : ℕ) :
    logBoundsProgram x n=none ↔ x≤0 ∨ n<1 := by
  unfold logBoundsProgram
  split_ifs with hb
  · simp_all
  · have hx : 0<x := lt_of_not_ge (fun h => hb (Or.inl h))
    have hn : n≠0 := by intro h; subst n; exact hb (Or.inr (by norm_num))
    dsimp only
    split_ifs <;> simp_all

theorem logBoundsProgram_complete (x : ℚ) (hx : 0<x) (n : ℕ) (hn : 0<n) :
    ∃ bounds,logBoundsProgram x n=some bounds :=
  ⟨_,logBoundsProgram_eq_witness x hx n hn⟩

theorem logBoundsProgram_sound {x : ℚ} {n : ℕ} {bounds : ℚ × ℚ}
    (h : logBoundsProgram x n=some bounds) :
    0<x ∧ 0<n ∧ (bounds.1:ℝ)≤Real.log (x:ℝ) ∧ Real.log (x:ℝ)≤(bounds.2:ℝ) := by
  have hb : ¬(x≤0 ∨ n<1) := by
    intro hb
    have hn := (logBoundsProgram_none_iff x n).mpr hb
    rw [hn] at h
    contradiction
  have hx : 0<x := lt_of_not_ge (fun h => hb (Or.inl h))
  have hn : 0<n := by omega
  rw [logBoundsProgram_eq_witness x hx n hn] at h
  have he := Option.some.inj h
  rw [← he]
  exact ⟨hx,hn,(Normalization.generated_log_bounds x hx n hn).1,
    (Normalization.generated_log_bounds x hx n hn).2⟩

def roundedLogBoundsProgram (x : ℚ) (n scale : ℕ) : Option (ℚ × ℚ) :=
  if 0<scale then
    (logBoundsProgram x n).map (fun p => (outwardLower p.1 scale,outwardUpper p.2 scale))
  else none

theorem roundedLogBoundsProgram_scale_positive {x : ℚ} {n scale : ℕ} {bounds : ℚ × ℚ}
    (h : roundedLogBoundsProgram x n scale=some bounds) : 0<scale := by
  by_contra hs
  simp [roundedLogBoundsProgram,hs] at h

theorem roundedLogBoundsProgram_zero_scale (x : ℚ) (n : ℕ) :
    roundedLogBoundsProgram x n 0=none := by simp [roundedLogBoundsProgram]

theorem roundedLogBoundsProgram_sound {x : ℚ} {n scale : ℕ} {bounds : ℚ × ℚ}
    (h : roundedLogBoundsProgram x n scale=some bounds) :
    (bounds.1:ℝ)≤Real.log (x:ℝ) ∧ Real.log (x:ℝ)≤(bounds.2:ℝ) := by
  have hs := roundedLogBoundsProgram_scale_positive h
  simp only [roundedLogBoundsProgram,if_pos hs] at h
  cases hb : logBoundsProgram x n with
  | none => simp [hb] at h
  | some p =>
      simp only [hb,Option.map_some,Option.some.injEq] at h
      rw [← h]
      exact outward_bounds p.1 p.2 (Real.log (x:ℝ)) (logBoundsProgram_sound hb).2.2 scale hs

end SixBirdsQGGR.LogCertificate
