import SixBirdsQGGR.Routes.SwitchBudgetSourceDynamics

/-! Original T4.SWITCH interface. The independent target recurrence applies
exactly one declared idempotent package per step, with no intervening dynamics.
State changes are compared in the original carrier. Switches mean extensional
inequality of the package maps, not inequality of metadata or proof fields. -/
noncomputable section
namespace SixBirdsQGGR.Routes.SwitchBudget
universe u v

structure Package (α : Type u) where
  step : α → α
  idempotent : ∀ x, step (step x) = step x

variable {α : Type u}

def orbit (p : ℕ → Package α) (x : α) : ℕ → α
 | 0 => x
 | n+1 => (p n).step (orbit p x n)

def switchAt (p : ℕ → Package α) (n : ℕ) : Prop :=
 (p n).step ≠ (p (n+1)).step

def stateChanges (s : ℕ → α) (n : ℕ) : ℕ := by
 classical
 exact ((Finset.range n).filter fun t => s (t+1) ≠ s t).card

def changes (p : ℕ → Package α) (x : α) (n : ℕ) : ℕ := stateChanges (orbit p x) n

def switches (p : ℕ → Package α) (n : ℕ) : ℕ := by
 classical
 exact ((Finset.range n).filter fun t => switchAt p t).card

/-- Forgetting the target object preserves its actual map and its proved law. -/
def toSource (p : Package α) : Imported.SwitchBudget.ClosurePackage α :=
 ⟨p.step,p.idempotent⟩

theorem switch_iff_actual_input (p : ℕ → Package α) (t : ℕ) :
 switchAt p t ↔ ∃ x, (p t).step x ≠ (p (t+1)).step x := by
 classical
 constructor
 · intro h
   by_contra hh
   apply h
   funext x
   by_contra hx
   exact hh ⟨x,hx⟩
 · rintro ⟨x,hx⟩ he
   exact hx (congrFun he x)

theorem source_step (p : Package α) (x : α) : (toSource p).op x = p.step x := rfl

theorem orbit_translation (p : ℕ → Package α) (x : α) (n : ℕ) :
 orbit p x n = Imported.SwitchBudget.packageOrbit (fun t => toSource (p t)) x n := by
 induction n with
 | zero => rfl
 | succ n ih => simpa only [orbit, Imported.SwitchBudget.packageOrbit, toSource, ih]

theorem switch_translation (p : ℕ → Package α) (n : ℕ) :
 switchAt p n ↔ Imported.SwitchBudget.PackageChanged (toSource (p n)) (toSource (p (n+1))) := Iff.rfl

theorem changes_translation (p : ℕ → Package α) (x : α) (n : ℕ) :
 changes p x n = Imported.SwitchBudget.orbitChangeCount (fun t=>toSource (p t)) x n := by
 classical
 simp only [changes,stateChanges,Imported.SwitchBudget.orbitChangeCount,orbit_translation]

theorem switches_translation (p : ℕ → Package α) (n : ℕ) :
 switches p n = Imported.SwitchBudget.packageSwitchCount (fun t=>toSource (p t)) n := rfl

/-- A later change supplies an actual input at which the adjacent maps differ. -/
theorem later_change_witness (p : ℕ → Package α) (x : α) (t : ℕ)
 (h : orbit p x (t+2) ≠ orbit p x (t+1)) :
 switchAt p t ∧ (p t).step (orbit p x (t+1)) ≠ (p (t+1)).step (orbit p x (t+1)) := by
 have hs := Imported.SwitchBudget.orbit_change_requires_switch
  (fun t=>toSource (p t)) x t (by simpa only [← orbit_translation] using h)
 refine ⟨hs.1,?_⟩
 rw [orbit_translation]
 exact hs.2

/-- n+1 package applications contain n adjacent package comparisons. -/
theorem package_only_budget (p : ℕ → Package α) (x : α) (n : ℕ) :
 changes p x (n+1) ≤ 1 + switches p n := by
 rw [changes_translation,switches_translation]
 exact Imported.SwitchBudget.package_switch_budget _ _ _

theorem zero_steps (p : ℕ → Package α) (x : α) : changes p x 0 = 0 := by
 simp [changes,stateChanges]

/-- n applications use the first n-1 adjacent comparisons, including n=0. -/
theorem budget_n_steps (p : ℕ → Package α) (x : α) (n : ℕ) :
 changes p x n ≤ 1 + switches p (n-1) := by
 cases n with
 | zero => rw [zero_steps]; omega
 | succ n => simpa using package_only_budget p x n

/-- Raw idempotent maps are legitimate inputs; no desired budget is a field. -/
def ofMaps (f : ℕ → α → α) (hf : ∀ t x, f t (f t x) = f t x) (t : ℕ) : Package α :=
 ⟨f t,hf t⟩

def mapOrbit (f : ℕ → α → α) (x : α) : ℕ → α
 | 0 => x
 | n+1 => f n (mapOrbit f x n)

theorem raw_orbit_translation (f : ℕ → α → α) (hf : ∀ t x, f t (f t x)=f t x)
 (x : α) (n : ℕ) : mapOrbit f x n = orbit (ofMaps f hf) x n := by
 induction n with
 | zero => rfl
 | succ n ih => simpa only [mapOrbit,orbit,ofMaps,ih]

def mapSwitchCount (f : ℕ → α → α) (n : ℕ) : ℕ := by
 classical
 exact ((Finset.range n).filter fun t => f t ≠ f (t+1)).card

/-- Forgetful soundness for richer package descriptors: only their actual maps
and supplied idempotence laws enter the switch count. -/
theorem descriptor_budget {P : Type v} (step : P → α → α)
 (hid : ∀ p x, step p (step p x)=step p x) (p : ℕ → P) (x : α) (n : ℕ) :
 stateChanges (mapOrbit (fun t=>step (p t)) x) (n+1) ≤
  1 + mapSwitchCount (fun t=>step (p t)) n := by
 classical
 have h := package_only_budget (ofMaps (fun t=>step (p t)) (fun t=>hid (p t))) x n
 have he : mapOrbit (fun t=>step (p t)) x =
   orbit (ofMaps (fun t=>step (p t)) (fun t=>hid (p t))) x :=
   funext (fun n=>raw_orbit_translation _ _ x n)
 have hc : switches (ofMaps (fun t=>step (p t)) (fun t=>hid (p t))) n =
   mapSwitchCount (fun t=>step (p t)) n := by
  unfold switches mapSwitchCount
  apply congrArg Finset.card
  ext t
  simp only [Finset.mem_filter,switchAt,ofMaps]
 rw [he,← hc]
 exact h

/-- The same target interface contains the source's actual odd/even closures. -/
def odd : Package ℕ := ⟨Imported.SwitchBudget.oddRound,Imported.SwitchBudget.odd_round_laws.2.2⟩
def even : Package ℕ := ⟨Imported.SwitchBudget.evenRound,Imported.SwitchBudget.even_round_laws.2.2⟩
def alternating (t : ℕ) : Package ℕ := if t%2=0 then odd else even

theorem alternating_toSource (t : ℕ) :
 toSource (alternating t) = Imported.SwitchBudget.alternatingPackages t := by
 unfold alternating Imported.SwitchBudget.alternatingPackages
 split_ifs <;> rfl

theorem alternating_orbit (n : ℕ) : orbit alternating 0 n = n := by
 rw [orbit_translation]
 simpa only [alternating_toSource] using Imported.SwitchBudget.alternating_orbit_exact n

theorem alternating_changes (n : ℕ) : changes alternating 0 n = n := by
 simp [changes,stateChanges,alternating_orbit]

theorem alternating_switches (n : ℕ) : switches alternating n = n := by
 rw [switches_translation]
 simp only [alternating_toSource]
 simp [Imported.SwitchBudget.packageSwitchCount,Imported.SwitchBudget.alternating_switches_every_step]

theorem sharp_budget (n : ℕ) : changes alternating 0 (n+1) = 1 + switches alternating n := by
 rw [changes_translation,switches_translation]
 simpa only [alternating_toSource] using Imported.SwitchBudget.alternating_budget_sharp n

theorem alternating_two_packages (t : ℕ) : alternating t = odd ∨ alternating t = even := by
 unfold alternating
 split_ifs <;> simp

theorem odd_even_distinct : odd.step ≠ even.step := by
 intro h
 have he := congrFun h 0
 change 1 = 0 at he
 omega

/-- Any independently supplied trajectory satisfying the pure recurrence returns
through the same bridge; recurrence is a premise, never the desired budget. -/
theorem trajectory_budget (p : ℕ → Package α) (s : ℕ → α)
 (hs : ∀ n, s (n+1) = (p n).step (s n)) (n : ℕ) :
 stateChanges s (n+1) ≤ 1 + switches p n := by
 have he : s = orbit p (s 0) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => rw [hs,ih]; rfl
 rw [he]
 exact package_only_budget p (s 0) n

/-- Padding supplies a total schedule without applying the padding within the
original finite word. No inhabitant of the state carrier is required. -/
def wordSchedule (word : List (Package α)) (t : ℕ) : Package α :=
 if h : t < word.length then word[t] else ⟨id,fun _=>rfl⟩

theorem wordSchedule_get (word : List (Package α)) (t : ℕ) (ht : t < word.length) :
 wordSchedule word t = word[t] := by simp [wordSchedule,ht]

theorem finite_word_budget (word : List (Package α)) (x : α) :
 changes (wordSchedule word) x word.length ≤
  1 + switches (wordSchedule word) (word.length-1) :=
 budget_n_steps _ _ _

theorem original_switch_package :
 (∀ (α : Type u) (p : ℕ → Package α) (x : α) (n : ℕ), changes p x (n+1) ≤ 1+switches p n) ∧
 (∀ n, changes alternating 0 (n+1) = 1+switches alternating n) :=
 ⟨fun _ p x n=>package_only_budget p x n,sharp_budget⟩

end SixBirdsQGGR.Routes.SwitchBudget
