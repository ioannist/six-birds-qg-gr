import SixBirdsQGGR.Continuum.EinsteinGlobal

/-! Radiation source data and the reduced classical lapse action.

Use the classical flat radiation Hamiltonian of Lemos (gr-qc/9511082,
(2.4)–(2.6)) as the gravitational model input. The scale itself is
the increasing coordinate and the lapse per unit scale is a times ℓ.
Restore the kinetic coefficient explicitly. No field solution is an input. -/

noncomputable section
open Filter Set Topology
namespace SixBirdsQGGR.Continuum.Radiation

/-- Comoving data. The six beams each carry one sixth of the number. -/
structure Data where
  GN : ℝ
  hbar : ℝ
  n : ℝ
  E : ℝ
  hG : 0 < GN
  hh : 0 < hbar
  hn : 0 < n
  hE : 0 < E

def unitData : Data := ⟨1,1,1,1,by norm_num,by norm_num,by norm_num,by norm_num⟩

variable (q : Data)

def energy : ℝ := q.n * q.E
def kinetic : ℝ := 3 / (8 * Real.pi * q.GN)
def eta : ℝ := 1 / (4 * q.GN * q.hbar)

theorem energy_pos : 0 < energy q := mul_pos q.hn q.hE

theorem kinetic_pos : 0 < kinetic q := by
  have := q.hG
  unfold kinetic
  positivity

theorem eta_pos : 0 < eta q := by
  have hg := q.hG
  have hh := q.hh
  unfold eta
  positivity

def phase (l p : ℝ) : ℝ := p + l * p ^ 2 / (4 * kinetic q) - l * energy q

def minimumAt (l : ℝ) : ℝ := -(kinetic q / l) - l * energy q

/-- A best lower envelope of the phase density on positive lapse. -/
def Selected (l : ℝ) : Prop :=
  0 < l ∧
  ∃ p, (∀ u, phase q l p ≤ phase q l u) ∧
    ∀ k, 0 < k → ∃ u, phase q k u ≤ phase q l p

theorem phase_square (l p : ℝ) (hl : 0 < l) :
    phase q l p - minimumAt q l =
      l / (4 * kinetic q) * (p + 2 * kinetic q / l) ^ 2 := by
  unfold phase minimumAt
  field_simp [hl.ne', (kinetic_pos q).ne']
  ring

theorem phase_lower (l : ℝ) (hl : 0 < l) :
    phase q l (-(2 * kinetic q / l)) = minimumAt q l ∧
    ∀ p : ℝ, minimumAt q l ≤ phase q l p := by
  constructor
  · exact sub_eq_zero.mp (by simpa using phase_square q l (-(2 * kinetic q / l)) hl)
  · intro p
    have := kinetic_pos q
    apply sub_nonneg.mp
    rw [phase_square q l p hl]
    positivity

theorem selected_iff (l : ℝ) :
    Selected q l ↔ 0 < l ∧ ∀ k, 0 < k → minimumAt q k ≤ minimumAt q l := by
  constructor
  · rintro ⟨hl, p, hp, hb⟩
    refine ⟨hl, fun k hk => ?_⟩
    obtain ⟨u, hu⟩ := hb k hk
    exact ((phase_lower q k hk).2 u).trans
      (hu.trans ((hp _).trans_eq (phase_lower q l hl).1))
  · rintro ⟨hl, hb⟩
    refine ⟨hl, -(2 * kinetic q / l), ?_, fun k hk => ⟨-(2 * kinetic q / k), ?_⟩⟩
    · rw [(phase_lower q l hl).1]
      exact (phase_lower q l hl).2
    · rw [(phase_lower q k hk).1, (phase_lower q l hl).1]
      exact hb k hk

theorem lapse_square (x l : ℝ) (_hx : 0 < x)
    (hx2 : energy q * x ^ 2 = kinetic q) (hl : 0 < l) :
    minimumAt q x - minimumAt q l = energy q / l * (x - l) ^ 2 := by
  unfold minimumAt
  rw [← hx2]
  field_simp [_hx.ne', hl.ne']
  ring

theorem selected_unique : ∃! l, Selected q l := by
  let x := Real.sqrt (kinetic q / energy q)
  have he := energy_pos q
  have ha := kinetic_pos q
  have hx : 0 < x := by unfold x; positivity
  have hx2 : energy q * x ^ 2 = kinetic q := by
    rw [show x ^ 2 = _ from Real.sq_sqrt (div_pos ha he).le]
    field_simp
  refine ⟨x, (selected_iff q x).2 ⟨hx, fun l hl => ?_⟩, ?_⟩
  · apply sub_nonneg.mp
    rw [lapse_square q x l hx hx2 hl]
    positivity
  · intro l hl
    obtain ⟨hl, hb⟩ := (selected_iff q l).1 hl
    by_contra h
    have hpos := mul_pos (div_pos he hl) (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm h)))
    rw [← lapse_square q x l hx hx2 hl] at hpos
    exact (not_lt_of_ge (hb x hx)) (sub_pos.mp hpos)

/-- Defined by the min-max, with no curvature in the selector. -/
def lapse : ℝ := (selected_unique q).exists.choose

theorem lapse_selected : Selected q (lapse q) := (selected_unique q).exists.choose_spec

theorem lapse_pos : 0 < lapse q := (lapse_selected q).1

theorem lapse_eq : energy q * lapse q ^ 2 = kinetic q := by
  let x := Real.sqrt (kinetic q / energy q)
  have hx : 0 < x := Real.sqrt_pos.2 (div_pos (kinetic_pos q) (energy_pos q))
  have hs : energy q * x ^ 2 = kinetic q := by
    unfold x
    rw [Real.sq_sqrt (div_pos (kinetic_pos q) (energy_pos q)).le]
    field_simp [(energy_pos q).ne']
  have hsel : Selected q x := by
    refine (selected_iff q x).2 ⟨hx, fun l hl => sub_nonneg.mp ?_⟩
    rw [lapse_square q x l hx hs hl]
    exact mul_nonneg (div_pos (energy_pos q) hl).le (sq_nonneg _)
  rw [(selected_unique q).unique (lapse_selected q) hsel]
  exact hs

def speed : ℝ := (lapse q)⁻¹
theorem speed_pos : 0 < speed q := inv_pos.mpr (lapse_pos q)

theorem kinetic_speed : kinetic q * speed q ^ 2 = energy q := by
  rw [← lapse_eq q]
  unfold speed
  field_simp [(lapse_pos q).ne']

def properTime (a : ℝ) : ℝ := lapse q * a ^ 2 / 2

theorem clock_rate (a : ℝ) :
    HasDerivAt (properTime q) (a * lapse q) a := by
  have h := ((((hasDerivAt_id' a).pow 2).const_mul (lapse q)).div_const 2)
  convert h using 1
  norm_num
  ring

end SixBirdsQGGR.Continuum.Radiation
end
