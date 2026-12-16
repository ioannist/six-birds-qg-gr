import SixBirdsQGGR.Entropy.LogNormalizationLoops

/-! Determinism, exact iteration counts and canonical output are proved
from the two guarded loop traces. The executable loops still perform every
original doubling/halving update. -/
namespace SixBirdsQGGR.LogCertificate.Normalization

theorem LowRuns.output_eq {s t : State} {n : ℕ} (h : LowRuns s t n) : t=lowLoop s := by
  induction h with
  | stop s hg => rw [lowLoop,dif_neg hg]
  | @step s t n hg ht ih => rw [lowLoop,dif_pos hg]; exact ih

theorem HighRuns.output_eq {s t : State} {n : ℕ} (h : HighRuns s t n) : t=highLoop s := by
  induction h with
  | stop s hg => rw [highLoop,dif_neg hg]
  | @step s t n hg ht ih => rw [highLoop,dif_pos hg]; exact ih

theorem LowRuns.unique {s t u : State} {n m : ℕ} (h : LowRuns s t n) (h' : LowRuns s u m) :
    t=u ∧ n=m := by
  have he : t=u := h.output_eq.trans h'.output_eq.symm
  have h₁ := h.index_eq
  have h₂ := h'.index_eq
  rw [← he] at h₂
  exact ⟨he,by omega⟩

theorem HighRuns.unique {s t u : State} {n m : ℕ} (h : HighRuns s t n) (h' : HighRuns s u m) :
    t=u ∧ n=m := by
  have he : t=u := h.output_eq.trans h'.output_eq.symm
  have h₁ := h.index_eq
  have h₂ := h'.index_eq
  rw [← he] at h₂
  exact ⟨he,by omega⟩

theorem LowRuns.steps {s t : State} {n : ℕ} (h : LowRuns s t n) :
    n=(-dyadicIndex s.current).toNat := by
  by_cases hs : s.current<1
  · have ht : dyadicIndex t.current=0 := (dyadicIndex_zero_iff t.current t.positive).mpr
      ⟨h.lower,h.below_two (by linarith)⟩
    have hi := h.index_eq
    omega
  · have hn := (h.unique (LowRuns.stop s hs)).2
    have hi : 0≤dyadicIndex s.current := le_of_not_gt
      (fun hh => hs ((dyadicIndex_neg_iff s.current s.positive).mp hh))
    omega

theorem HighRuns.steps {s t : State} {n : ℕ} (h : HighRuns s t n) (hs : 1≤s.current) :
    n=(dyadicIndex s.current).toNat := by
  have ht : dyadicIndex t.current=0 := (dyadicIndex_zero_iff t.current t.positive).mpr
    ⟨h.lower hs,h.upper⟩
  have hi := h.index_eq
  omega

theorem normalization_exact_steps {x : ℚ} {hx : 0<x} {middle final : State} {n m : ℕ}
    (hl : LowRuns (initial x hx) middle n) (hh : HighRuns middle final m) :
    n+m=(dyadicIndex x).natAbs := by
  have hn := hl.steps
  have hm := hh.steps hl.lower
  have hi := hl.index_eq
  change n=(-dyadicIndex x).toNat at hn
  change dyadicIndex middle.current=dyadicIndex x+(n:ℤ) at hi
  omega

theorem normalize_exponent (x : ℚ) (hx : 0<x) : (normalize x hx).exponent=dyadicIndex x := by
  obtain ⟨mid,n,m,hl,hh⟩ := normalize_trace x hx
  have he₁ := hl.exponent_eq
  have he₂ := hh.exponent_eq
  have hi₁ := hl.index_eq
  have hi₂ := hh.index_eq
  have hz : dyadicIndex (normalize x hx).current=0 :=
    (dyadicIndex_zero_iff _ (normalize x hx).positive).mpr (normalize_range x hx)
  change mid.exponent=0-(n:ℤ) at he₁
  change dyadicIndex mid.current=dyadicIndex x+(n:ℤ) at hi₁
  omega

theorem normalize_current (x : ℚ) (hx : 0<x) :
    (normalize x hx).current=x/(2:ℚ)^dyadicIndex x := by
  have hv := normalize_value x hx
  change x=(normalize x hx).current*(2:ℚ)^(normalize x hx).exponent at hv
  rw [normalize_exponent] at hv
  exact (eq_div_iff (zpow_ne_zero _ (by norm_num : (2:ℚ)≠0))).mpr hv.symm

theorem normalize_output_unique (x : ℚ) (hx : 0<x) {middle final : State} {n m : ℕ}
    (hl : LowRuns (initial x hx) middle n) (hh : HighRuns middle final m) :
    final=normalize x hx := by
  rw [hl.output_eq] at hh
  exact hh.output_eq

theorem witness_check (x : ℚ) (hx : 0<x) (n : ℕ) (hn : 0<n) :
    (witness x hx n).check (witness x hx n).lower (witness x hx n).upper=true := by
  apply decide_eq_true
  exact ⟨witness_valid x hx n hn,le_rfl,le_rfl⟩

end SixBirdsQGGR.LogCertificate.Normalization
