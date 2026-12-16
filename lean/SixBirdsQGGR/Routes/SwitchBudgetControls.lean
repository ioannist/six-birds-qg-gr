import SixBirdsQGGR.Routes.SwitchBudget

noncomputable section
namespace SixBirdsQGGR.Routes.SwitchBudget
universe u
variable {α : Type u}

/-- This changed recurrence inserts actual exogenous dynamics after packages. -/
def interleavedOrbit (p : ℕ → Package α) (dynamics : ℕ → α → α) (x : α) : ℕ → α
 | 0 => x
 | n+1 => dynamics n ((p n).step (interleavedOrbit p dynamics x n))

def identityPackage (α : Type u) : Package α := ⟨id,fun _=>rfl⟩
def identityPackages (α : Type u) (_ : ℕ) : Package α := identityPackage α

theorem identity_switches (n : ℕ) : switches (identityPackages α) n = 0 := by
 simp [switches,switchAt,identityPackages]

theorem identity_package_orbit (x : α) (n : ℕ) : orbit (identityPackages α) x n = x := by
 induction n with
 | zero => rfl
 | succ n ih => simpa only [orbit,identityPackages,identityPackage,id_eq] using ih

theorem identity_package_changes (x : α) (n : ℕ) : changes (identityPackages α) x n = 0 := by
 simp [changes,stateChanges,identity_package_orbit]

def flipDynamics (_ : ℕ) (b : Bool) : Bool := !b

theorem flip_changes_every_step (t : ℕ) :
 interleavedOrbit (identityPackages Bool) flipDynamics false (t+1) ≠
 interleavedOrbit (identityPackages Bool) flipDynamics false t := by
 change Bool.not (interleavedOrbit (identityPackages Bool) flipDynamics false t) ≠
   interleavedOrbit (identityPackages Bool) flipDynamics false t
 cases interleavedOrbit (identityPackages Bool) flipDynamics false t <;> decide

theorem interleaved_flip_changes (n : ℕ) :
 stateChanges (interleavedOrbit (identityPackages Bool) flipDynamics false) n = n := by
 simp [stateChanges,flip_changes_every_step]

/-- All package maps are literally identity, yet every interleaved step changes. -/
theorem interleaved_rejects_budget (n : ℕ) (hn : 2 ≤ n) :
 ¬ (stateChanges (interleavedOrbit (identityPackages Bool) flipDynamics false) n ≤
   1 + switches (identityPackages Bool) (n-1)) := by
 rw [interleaved_flip_changes,identity_switches]
 omega

theorem two_step_interleaved_counterexample :
 stateChanges (interleavedOrbit (identityPackages Bool) flipDynamics false) 2 = 2 ∧
 switches (identityPackages Bool) 1 = 0 ∧
 ¬ (stateChanges (interleavedOrbit (identityPackages Bool) flipDynamics false) 2 ≤
   1 + switches (identityPackages Bool) 1) :=
 ⟨interleaved_flip_changes 2,identity_switches 1,interleaved_rejects_budget 2 (by decide)⟩

/-- The actual interleaved trajectory cannot satisfy the package-only recurrence. -/
theorem interleaved_not_package_only :
 ¬ (∀ t, interleavedOrbit (identityPackages Bool) flipDynamics false (t+1) =
   (identityPackages Bool t).step (interleavedOrbit (identityPackages Bool) flipDynamics false t)) := by
 intro h
 have h0 := h 0
 change true = false at h0
 cases h0

end SixBirdsQGGR.Routes.SwitchBudget
