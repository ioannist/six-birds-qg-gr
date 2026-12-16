import SixBirdsQGGR.Process.CombNormalizationControls

/-! Lossless transport of arbitrary finite circuit carriers to the Fin-coded
branch universe. All maps are bijections, with actual source/channel data
transported before process and full-output equalities are proved. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.Comb

def transportOperators {S I O S' I' O' : Type*} (K : S → CMatrix O I)
    (eS : S' ≃ S) (eI : I' ≃ I) (eO : O' ≃ O) : S' → CMatrix O' I' :=
  fun s o i => K (eS s) (eO o) (eI i)

theorem transport_complete {S I O S' I' O' : Type*}
    [Fintype S] [Fintype I] [Fintype O] [Fintype S'] [Fintype I'] [Fintype O']
    [DecidableEq I] [DecidableEq I']
    (K : S → CMatrix O I) (hK : ∑ s, (K s).conjTranspose*K s=1)
    (eS : S' ≃ S) (eI : I' ≃ I) (eO : O' ≃ O) :
    (∑ s, (transportOperators K eS eI eO s).conjTranspose *
      transportOperators K eS eI eO s)=(1:CMatrix I' I') := by
  ext i j
  have h := congrArg (fun X : CMatrix I I => X (eI i) (eI j)) hK
  simp only [transportOperators,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply] at h ⊢
  have ho (s : S') : (∑ o, star (K (eS s) (eO o) (eI i))*K (eS s) (eO o) (eI j)) =
      ∑ o, star (K (eS s) o (eI i))*K (eS s) o (eI j) :=
    eO.sum_comp (fun o => star (K (eS s) o (eI i))*K (eS s) o (eI j))
  simp_rw [ho]
  rw [eS.sum_comp (fun s => ∑ o, star (K s o (eI i))*K s o (eI j))]
  simpa only [EmbeddingLike.apply_eq_iff_eq] using h

variable {R E D U V R' E' D' U' V' : Type*}
  [Fintype R] [Fintype E] [Fintype D] [Fintype U] [Fintype V]
  [Fintype R'] [Fintype E'] [Fintype D'] [Fintype U'] [Fintype V']
  [DecidableEq E] [DecidableEq D] [DecidableEq E'] [DecidableEq D']
variable (C : Circuit R E D U V)
  (er : R' ≃ R) (ee : E' ≃ E) (ed : D' ≃ D) (eu : U' ≃ U) (ev : V' ≃ V)

def reindex : Circuit R' E' D' U' V' where
  source r p := C.source (er r) (p.1,ee p.2)
  source_normalized := by
    have he (r : R') (a : Qubit) :
        (∑ e, C.source (er r) (a,ee e)*star (C.source (er r) (a,ee e))) =
          ∑ e, C.source (er r) (a,e)*star (C.source (er r) (a,e)) :=
      ee.sum_comp (fun e => C.source (er r) (a,e)*star (C.source (er r) (a,e)))
    simp_rw [he]
    rw [er.sum_comp (fun r => ∑ a, ∑ e, C.source r (a,e)*star (C.source r (a,e)))]
    exact C.source_normalized
  link u o i := C.link (eu u) (o.1,ed o.2) (i.1,ee i.2)
  link_complete := transport_complete C.link C.link_complete eu
    (Equiv.prodCongr (Equiv.refl Qubit) ee) (Equiv.prodCongr (Equiv.refl Qubit) ed)
  last v o i := C.last (ev v) o (i.1,ed i.2)
  last_complete := transport_complete C.last C.last_complete ev
    (Equiv.prodCongr (Equiv.refl Qubit) ed) (Equiv.refl Final)

theorem reindex_prefix (r : R') (u : U') (x : Qubit×Qubit×Qubit) (d : D') :
    prefixAmplitude (reindex C er ee ed eu ev) r u x d =
      prefixAmplitude C (er r) (eu u) x (ed d) := by
  change (∑ e, C.source (er r) (x.1,ee e)*C.link (eu u) (x.2.2,ed d) (x.2.1,ee e)) = _
  exact ee.sum_comp (fun e => C.source (er r) (x.1,e)*C.link (eu u) (x.2.2,ed d) (x.2.1,e))

theorem reindex_amplitude (r : R') (u : U') (v : V') (i : Wire) :
    amplitude (reindex C er ee ed eu ev) r u v i =
      amplitude C (er r) (eu u) (ev v) i := by
  simp only [amplitude,reindex_prefix]
  change (∑ d, prefixAmplitude C (er r) (eu u) (i.1,i.2.1,i.2.2.1) (ed d)*
    C.last (ev v) (finalIndex i) (i.2.2.2.1,ed d)) = _
  exact ed.sum_comp (fun d => prefixAmplitude C (er r) (eu u) (i.1,i.2.1,i.2.2.1) d*
    C.last (ev v) (finalIndex i) (i.2.2.2.1,d))

theorem reindex_process : process (reindex C er ee ed eu ev) = process C := by
  ext i j
  simp only [process_entry,reindex_amplitude]
  have hv (r : R') (u : U') :
      (∑ v, amplitude C (er r) (eu u) (ev v) i*star (amplitude C (er r) (eu u) (ev v) j)) =
      ∑ v, amplitude C (er r) (eu u) v i*star (amplitude C (er r) (eu u) v j) :=
    ev.sum_comp (fun v => amplitude C (er r) (eu u) v i*star (amplitude C (er r) (eu u) v j))
  simp_rw [hv]
  have hu (r : R') :
      (∑ u, ∑ v, amplitude C (er r) (eu u) v i*star (amplitude C (er r) (eu u) v j)) =
      ∑ u, ∑ v, amplitude C (er r) u v i*star (amplitude C (er r) u v j) :=
    eu.sum_comp (fun u => ∑ v, amplitude C (er r) u v i*star (amplitude C (er r) u v j))
  simp_rw [hu]
  exact er.sum_comp (fun r => ∑ u, ∑ v, amplitude C r u v i*star (amplitude C r u v j))

theorem reindex_processBA : processBA (reindex C er ee ed eu ev) = processBA C := by
  simp only [processBA,reindex_process]

def finCode : Circuit (Fin (Fintype.card R)) (Fin (Fintype.card E))
    (Fin (Fintype.card D)) (Fin (Fintype.card U)) (Fin (Fintype.card V)) :=
  reindex C (Fintype.equivFin R).symm (Fintype.equivFin E).symm
    (Fintype.equivFin D).symm (Fintype.equivFin U).symm (Fintype.equivFin V).symm

theorem finCode_process : process (finCode C)=process C := reindex_process C _ _ _ _ _
theorem finCode_processBA : processBA (finCode C)=processBA C := reindex_processBA C _ _ _ _ _

def branchAB : Branch := .ab _ _ _ _ _ (finCode C)
def branchBA : Branch := .ba _ _ _ _ _ (finCode C)
theorem branchAB_return : (branchAB C).matrix=process C := finCode_process C
theorem branchBA_return : (branchBA C).matrix=processBA C := finCode_processBA C

variable {α β γ A B : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq γ] [Fintype A] [Fintype B]
  (K : A → CMatrix Qubit (α×Qubit)) (L : B → CMatrix Qubit (β×Qubit))
  (σ : CMatrix ((α×β)×γ) ((α×β)×γ))

theorem finCode_native_output : nativeOutput (finCode C) K L σ=nativeOutput C K L σ := by
  rw [native_output_return,native_output_return,finCode_process]

theorem branchAB_output_return : branchOutput (branchAB C) K L σ=nativeOutput C K L σ := by
  rw [branch_output_return,branchAB_return,native_output_return]

theorem branchBA_output_return : branchOutput (branchBA C) K L σ=nativeOutputBA C K L σ := by
  rw [branch_output_return,branchBA_return,native_output_BA_return]

end SixBirdsQGGR.Process.Comb
