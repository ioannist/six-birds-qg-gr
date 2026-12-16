import SixBirdsQGGR.Entropy.RationalLogProgram

/-! Ordered rational-log accumulation with the original signed endpoint
selection. Every value is checked, including a zero-coefficient row. -/
namespace SixBirdsQGGR.LogCertificate

noncomputable def logSumValue (items : List (ℚ × ℚ)) : ℝ :=
  (items.map (fun p => (p.1:ℝ)*Real.log (p.2:ℝ))).sum

def logSumLoop : List (ℚ × ℚ) → ℚ → ℚ → Option (ℚ × ℚ)
  | [],lo,hi => some (lo,hi)
  | (c,x)::rest,lo,hi =>
    match logBoundsProgram x 24 with
    | none => none
    | some bounds => logSumLoop rest
        (lo+signedLower c bounds.1 bounds.2) (hi+signedUpper c bounds.1 bounds.2)

theorem logSumLoop_sound {items : List (ℚ × ℚ)} {lo hi : ℚ} {bounds : ℚ × ℚ}
    (h : logSumLoop items lo hi=some bounds) :
    (bounds.1:ℝ)≤(lo:ℝ)+logSumValue items ∧
      (hi:ℝ)+logSumValue items≤(bounds.2:ℝ) := by
  induction items generalizing lo hi bounds with
  | nil =>
      simp only [logSumLoop,Option.some.injEq] at h
      rw [← h]
      simp [logSumValue]
  | cons p rest ih =>
      cases hp : logBoundsProgram p.2 24 with
      | none => simp [logSumLoop,hp] at h
      | some ab =>
          have hl := (logBoundsProgram_sound hp).2.2
          have hs := signed_bounds (p.1:ℝ) (ab.1:ℝ) (ab.2:ℝ) (Real.log (p.2:ℝ)) hl
          have ht := ih (show logSumLoop rest
            (lo+signedLower p.1 ab.1 ab.2) (hi+signedUpper p.1 ab.1 ab.2)=some bounds by
              simpa only [logSumLoop,hp] using h)
          simp only [Rat.cast_add,signedLower_cast,signedUpper_cast] at ht
          change (bounds.1:ℝ)≤(lo:ℝ)+((p.1:ℝ)*Real.log (p.2:ℝ)+logSumValue rest) ∧
            (hi:ℝ)+((p.1:ℝ)*Real.log (p.2:ℝ)+logSumValue rest)≤(bounds.2:ℝ)
          constructor <;> linarith [hs.1,hs.2,ht.1,ht.2]

theorem logSumLoop_complete (items : List (ℚ × ℚ))
    (h : ∀ p∈items,0<p.2) (lo hi : ℚ) : ∃ bounds,logSumLoop items lo hi=some bounds := by
  induction items generalizing lo hi with
  | nil => exact ⟨(lo,hi),rfl⟩
  | cons p rest ih =>
      obtain ⟨ab,hab⟩ := logBoundsProgram_complete p.2 (h p (by simp)) 24 (by norm_num)
      obtain ⟨bounds,hb⟩ := ih (fun q hq => h q (by simp [hq]))
        (lo+signedLower p.1 ab.1 ab.2) (hi+signedUpper p.1 ab.1 ab.2)
      exact ⟨bounds,by simpa only [logSumLoop,hab] using hb⟩

theorem logSumLoop_positive {items : List (ℚ × ℚ)} {lo hi : ℚ} {bounds : ℚ × ℚ}
    (h : logSumLoop items lo hi=some bounds) : ∀ p∈items,0<p.2 := by
  induction items generalizing lo hi bounds with
  | nil => simp
  | cons p rest ih =>
      cases hp : logBoundsProgram p.2 24 with
      | none => simp [logSumLoop,hp] at h
      | some ab =>
          have ht := ih (show logSumLoop rest
            (lo+signedLower p.1 ab.1 ab.2) (hi+signedUpper p.1 ab.1 ab.2)=some bounds by
              simpa only [logSumLoop,hp] using h)
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact (logBoundsProgram_sound hp).1
          · exact ht q hq

def logSumProgram (items : List (ℚ × ℚ)) : Option (ℚ × ℚ) := logSumLoop items 0 0

theorem logSumProgram_sound {items : List (ℚ × ℚ)} {bounds : ℚ × ℚ}
    (h : logSumProgram items=some bounds) :
    (bounds.1:ℝ)≤logSumValue items ∧ logSumValue items≤(bounds.2:ℝ) := by
  simpa only [Rat.cast_zero,zero_add] using logSumLoop_sound h

theorem logSumProgram_complete (items : List (ℚ × ℚ)) (h : ∀ p∈items,0<p.2) :
    ∃ bounds,logSumProgram items=some bounds := logSumLoop_complete items h 0 0

theorem logSumProgram_none_iff (items : List (ℚ × ℚ)) :
    logSumProgram items=none ↔ ¬∀ p∈items,0<p.2 := by
  constructor
  · intro hn hp
    obtain ⟨bounds,hb⟩ := logSumProgram_complete items hp
    rw [hn] at hb
    contradiction
  · intro hn
    cases h : logSumProgram items with
    | none => rfl
    | some bounds => exact False.elim (hn (logSumLoop_positive h))

def roundedLogSumProgram (items : List (ℚ × ℚ)) (scale : ℕ) : Option (ℚ × ℚ) :=
  if 0<scale then
    (logSumProgram items).map (fun p => (outwardLower p.1 scale,outwardUpper p.2 scale))
  else none

theorem roundedLogSumProgram_scale_positive {items : List (ℚ × ℚ)} {scale : ℕ} {bounds : ℚ × ℚ}
    (h : roundedLogSumProgram items scale=some bounds) : 0<scale := by
  by_contra hs
  simp [roundedLogSumProgram,hs] at h

theorem roundedLogSumProgram_zero_scale (items : List (ℚ × ℚ)) :
    roundedLogSumProgram items 0=none := by simp [roundedLogSumProgram]

theorem roundedLogSumProgram_sound {items : List (ℚ × ℚ)} {scale : ℕ} {bounds : ℚ × ℚ}
    (h : roundedLogSumProgram items scale=some bounds) :
    (bounds.1:ℝ)≤logSumValue items ∧ logSumValue items≤(bounds.2:ℝ) := by
  have hs := roundedLogSumProgram_scale_positive h
  simp only [roundedLogSumProgram,if_pos hs] at h
  cases hb : logSumProgram items with
  | none => simp [hb] at h
  | some ab =>
      simp only [hb,Option.map_some,Option.some.injEq] at h
      rw [← h]
      exact outward_bounds ab.1 ab.2 (logSumValue items) (logSumProgram_sound hb) scale hs

end SixBirdsQGGR.LogCertificate
