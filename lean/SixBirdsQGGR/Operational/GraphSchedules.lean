import SixBirdsQGGR.Foundation.DisjointOperations
import Mathlib.Order.Extension.Linear
import Mathlib.Data.Finset.Sort

/-! Every finite acyclic directed dependency relation has a legal enumeration.
The edge closure, not a supplied rank or a supplied topological word, defines
its partial order. A linear extension is used only for existence; executable
finite examples use an independent exact enumerator. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Operational.Graph

structure DAG (V:Type) where
  edge : V → V → Prop
  acyclic : ∀ v,¬Relation.TransGen edge v v

variable {V:Type}

def DAG.order (G:DAG V) : PartialOrder V where
  le := Relation.ReflTransGen G.edge
  le_refl _ := .refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm a b hab hba := by
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hab with he|hab
    · exact he.symm
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hba with he|hba
    · exact he
    exact (G.acyclic a (hab.trans hba)).elim

abbrev Forward [PartialOrder V] (l:List V) := l.Pairwise (fun a b => ¬b<a)

structure Schedule (V:Type) [Fintype V] [PartialOrder V] where
  word : List V
  nodes : word.Perm Finset.univ.toList
  forward : Forward word

variable [Fintype V] [PartialOrder V]

theorem Schedule.mem (T:Schedule V) (v:V) : v∈T.word := by
  rw [T.nodes.mem_iff]
  simp

theorem Schedule.nodup (T:Schedule V) : T.word.Nodup := T.nodes.nodup_iff.mpr (Finset.nodup_toList _)

def canonical : Schedule V := by
  classical
  let r:V → V → Prop := fun a b => toLinearExtension a≤toLinearExtension b
  letI : IsTrans V r := ⟨fun _ _ _ => le_trans⟩
  letI : Std.Antisymm r := ⟨fun a b h₁ h₂ => by
    have he := le_antisymm h₁ h₂
    exact he⟩
  letI : Std.Total r := ⟨fun _ _ => le_total _ _⟩
  refine ⟨Finset.univ.sort r,Finset.sort_perm_toList _ _,?_⟩
  apply (Finset.pairwise_sort Finset.univ r).imp
  intro a b hab hba
  have hle := toLinearExtension.monotone hba.le
  have he := le_antisymm hab hle
  exact hba.ne he.symm

theorem exists_schedule : Nonempty (Schedule V) := ⟨canonical⟩

def DAG.schedule (G:DAG V) [Fintype V] : @Schedule V _ G.order :=
  @canonical V _ G.order

theorem DAG.edge_forward (G:DAG V) [Fintype V] {a b:V} (hab:G.edge a b) :
    @LT.lt V G.order.toLT a b := by
  change Relation.ReflTransGen G.edge a b ∧ ¬Relation.ReflTransGen G.edge b a
  refine ⟨Relation.ReflTransGen.single hab,?_⟩
  intro hba
  exact G.acyclic a (Relation.TransGen.head' hab hba)

end SixBirdsQGGR.Operational.Graph
