import SixBirdsQGGR.Foundation.CombStep
import SixBirdsQGGR.Process.OperationLocalityControls

/-! The three-step deterministic-comb normalization data on the actual process
wires. Only PSD and recursive marginal equations are primitive; no sequential
circuit, Kraus realization or order/cone/output theorem is stored. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.Comb.Abstract

abbrev Prefix := Qubit×Qubit×Qubit

def attach (z : Prefix) (y : Qubit) (f : Final) : Wire :=
  (z.1,z.2.1,z.2.2,y,f.1,f.2)

def pack : (Prefix×Qubit×Final) ≃ Wire :=
  ⟨fun p => attach p.1 p.2.1 p.2.2,
   fun i => ((i.1,i.2.1,i.2.2.1),i.2.2.2.1,finalIndex i),
   fun _ => rfl,fun _ => rfl⟩

structure Data where
  matrix : CMatrix Wire Wire
  positive : matrix.PosSemidef
  prefixMatrix : CMatrix Prefix Prefix
  prefix_positive : prefixMatrix.PosSemidef
  source : Density Qubit
  final_marginal : ∀ z w y v, (∑ f, matrix (attach z y f) (attach w v f))=
    if y=v then prefixMatrix z w else 0
  prefix_marginal : ∀ a b x y, (∑ q, prefixMatrix (a,x,q) (b,y,q))=
    if x=y then source.matrix a b else 0

namespace Data
variable (C : Data)

def packed : CMatrix (Prefix×Qubit×Final) (Prefix×Qubit×Final) :=
  C.matrix.submatrix pack pack

theorem packed_positive : C.packed.PosSemidef := C.positive.submatrix pack

theorem packed_marginal (z w : Prefix) (y v : Qubit) :
    (∑ f, C.packed (z,y,f) (w,v,f))=if y=v then C.prefixMatrix z w else 0 :=
  C.final_marginal z w y v

abbrev InitialMemory := PositiveGramFactor.Support C.source.matrix C.source.positive
abbrev MiddleMemory := PositiveGramFactor.Support C.prefixMatrix C.prefix_positive
abbrev LastLabels := PositiveGramFactor.Support C.packed C.packed_positive

def sourceAmplitude (a : Qubit) (e : C.InitialMemory) : ℂ :=
  star (PositiveGramFactor.factor C.source.matrix C.source.positive e a)

def prefixAmplitude (z : Prefix) (d : C.MiddleMemory) : ℂ :=
  star (PositiveGramFactor.factor C.prefixMatrix C.prefix_positive d z)

def finalAmplitude (i : Wire) (k : C.LastLabels) : ℂ :=
  star (PositiveGramFactor.factor C.packed C.packed_positive k (pack.symm i))

theorem source_gram (a b : Qubit) :
    (∑ e, C.sourceAmplitude a e*star (C.sourceAmplitude b e))=C.source.matrix a b := by
  have h := congrArg (fun M : CMatrix Qubit Qubit => M a b)
    (PositiveGramFactor.factor_gram C.source.matrix C.source.positive)
  simpa [sourceAmplitude,Matrix.mul_apply,Matrix.conjTranspose_apply] using h

theorem prefix_gram (z w : Prefix) :
    (∑ d, C.prefixAmplitude z d*star (C.prefixAmplitude w d))=C.prefixMatrix z w := by
  have h := congrArg (fun M : CMatrix Prefix Prefix => M z w)
    (PositiveGramFactor.factor_gram C.prefixMatrix C.prefix_positive)
  simpa [prefixAmplitude,Matrix.mul_apply,Matrix.conjTranspose_apply] using h

theorem final_gram (i j : Wire) :
    (∑ k, C.finalAmplitude i k*star (C.finalAmplitude j k))=C.matrix i j := by
  have h := congrArg (fun M : CMatrix (Prefix×Qubit×Final) (Prefix×Qubit×Final) =>
    M (pack.symm i) (pack.symm j)) (PositiveGramFactor.factor_gram C.packed C.packed_positive)
  simpa [finalAmplitude,Matrix.mul_apply,Matrix.conjTranspose_apply,packed] using h

def link : CMatrix (Qubit×C.MiddleMemory) (Qubit×C.InitialMemory) :=
  CombStep.operator C.source.matrix C.source.positive C.prefixMatrix C.prefix_positive

def last (k : C.LastLabels) : CMatrix Final (Qubit×C.MiddleMemory) :=
  CombStep.kraus C.prefixMatrix C.prefix_positive C.packed C.packed_positive k

theorem link_complete : C.link.conjTranspose*C.link=1 :=
  CombStep.operator_isometry C.source.matrix C.source.positive C.prefixMatrix C.prefix_positive C.prefix_marginal

theorem last_complete : (∑ k, (C.last k).conjTranspose*C.last k)=1 :=
  CombStep.kraus_complete C.prefixMatrix C.prefix_positive C.packed C.packed_positive C.packed_marginal

theorem prefix_return (a x b : Qubit) (d : C.MiddleMemory) :
    (∑ e, C.sourceAmplitude a e*C.link (b,d) (x,e))=C.prefixAmplitude (a,x,b) d :=
  CombStep.amplitude_return C.source.matrix C.source.positive C.prefixMatrix C.prefix_positive
    C.prefix_marginal a x b d

theorem final_return (z : Prefix) (y : Qubit) (f : Final) (k : C.LastLabels) :
    (∑ d, C.prefixAmplitude z d*C.last k f (y,d))=C.finalAmplitude (attach z y f) k :=
  CombStep.amplitude_return C.prefixMatrix C.prefix_positive C.packed C.packed_positive
    C.packed_marginal z y f k

end Data
end SixBirdsQGGR.Process.Comb.Abstract
