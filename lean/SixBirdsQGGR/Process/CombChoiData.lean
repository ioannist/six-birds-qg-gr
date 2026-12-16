import SixBirdsQGGR.Process.CombReindex
import SixBirdsQGGR.Process.CombSources

/-! Ordered quantum network data given by a mixed source and two CPTP Choi
maps, without choosing a Kraus decomposition. The process below is defined by
the actual density/Choi contraction before its circuit representation. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.Comb

structure ChannelChoi (I O : Type*) [Fintype I] [Fintype O] [DecidableEq I] where
  matrix : CMatrix (I×O) (I×O)
  positive : matrix.PosSemidef
  tp : ∀ i j, (∑ o, matrix (i,o) (j,o))=if i=j then 1 else 0

variable {I O : Type*} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
namespace ChannelChoi
variable (M : ChannelChoi I O)
abbrev Labels := ChoiRealization.Labels M.matrix M.positive
def operators := ChoiRealization.operators M.matrix M.positive
theorem choi_return : sourceChoi M.operators=M.matrix := ChoiRealization.choi_return _ _
theorem complete : (∑ r, (M.operators r).conjTranspose*M.operators r)=1 :=
  ChoiRealization.operators_complete _ _ M.tp
def ofOperators {S : Type*} [Fintype S] (K : S → CMatrix O I)
    (hK : ∑ s, (K s).conjTranspose*K s=1) : ChannelChoi I O where
  matrix := sourceChoi K
  positive := sourceChoi_positive K
  tp := sourceChoi_tp K hK
end ChannelChoi

variable {R E D U V : Type*} [Fintype R] [Fintype E] [Fintype D] [Fintype U] [Fintype V]
  [DecidableEq E] [DecidableEq D]

def Circuit.sourceDensity (C : Circuit R E D U V) : Density (Qubit×E) where
  matrix := ∑ r, Matrix.vecMulVec (C.source r) (star (C.source r))
  positive := Matrix.posSemidef_sum _ (fun r _ => Matrix.posSemidef_vecMulVec_self_star (C.source r))
  trace_one := by
    change Matrix.trace (∑ r, Matrix.vecMulVec (C.source r) (star (C.source r)))=1
    rw [Matrix.trace_sum]
    simpa only [Matrix.trace,Matrix.diag_apply,Matrix.vecMulVec,Matrix.of_apply,
      Pi.star_apply,Fintype.sum_prod_type] using C.source_normalized

theorem Circuit.source_density_return (C : Circuit R E D U V) (i j : Qubit×E) :
    C.sourceDensity.matrix i j=∑ r, C.source r i*star (C.source r j) := by
  simp only [Circuit.sourceDensity,Matrix.sum_apply,Matrix.vecMulVec,Matrix.of_apply,Pi.star_apply]

variable (E D : Type*) [Fintype E] [Fintype D] [DecidableEq E] [DecidableEq D]
structure ChoiNetwork where
  source : Density (Qubit×E)
  link : ChannelChoi (Qubit×E) (Qubit×D)
  last : ChannelChoi (Qubit×D) Final

variable {E D}
namespace ChoiNetwork
variable (N : ChoiNetwork E D)

def process : CMatrix Wire Wire := fun i j => ∑ e, ∑ f, ∑ d, ∑ h,
  N.source.matrix (i.1,e) (j.1,f) *
    N.link.matrix ((j.2.1,f),(j.2.2.1,h)) ((i.2.1,e),(i.2.2.1,d)) *
      N.last.matrix ((j.2.2.2.1,h),finalIndex j) ((i.2.2.2.1,d),finalIndex i)

def circuit : Circuit (SourceLabels N.source) E D N.link.Labels N.last.Labels where
  source := densitySource N.source
  source_normalized := density_source_normalized N.source
  link := N.link.operators
  link_complete := N.link.complete
  last := N.last.operators
  last_complete := N.last.complete

theorem source_return (i j : Qubit×E) :
    (∑ r, N.circuit.source r i*star (N.circuit.source r j))=N.source.matrix i j :=
  density_source_return N.source i j

theorem link_return : sourceChoi N.circuit.link=N.link.matrix := N.link.choi_return
theorem last_return : sourceChoi N.circuit.last=N.last.matrix := N.last.choi_return

end ChoiNetwork
end SixBirdsQGGR.Process.Comb
