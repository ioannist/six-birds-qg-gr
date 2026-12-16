import SixBirdsQGGR.Process.Branches

/-! Full-space normalized trace-and-replace maps, with tensor order
A_I,A_O,B_I,B_O,F_t,F_c and one-dimensional final output. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process

abbrev labIndex (i : Wire) : Lab := (i.1,i.2.1,i.2.2.1,i.2.2.2.1)
abbrev finalIndex (i : Wire) : Qubit × Qubit := i.2.2.2.2
abbrev attach (i : Lab) (f : Qubit × Qubit) : Wire :=
  (i.1,i.2.1,i.2.2.1,i.2.2.2,f.1,f.2)

/-- Tensor with I_F/4 in the canonical six-axis order. -/
def inflateFinal (M : CMatrix Lab Lab) : CMatrix Wire Wire := fun i j =>
  if finalIndex i = finalIndex j then M (labIndex i) (labIndex j) / 4 else 0

/-- Actual normalized replacement of both final input qubits. -/
def wireF (W : CMatrix Wire Wire) : CMatrix Wire Wire := fun i j =>
  if finalIndex i = finalIndex j then
    (∑ t : Qubit, ∑ c : Qubit, W (attach (labIndex i) (t,c)) (attach (labIndex j) (t,c))) / 4
  else 0

/-- Actual normalized replacement of the A output. -/
def wireAO (W : CMatrix Wire Wire) : CMatrix Wire Wire := fun i j =>
  if i.2.1 = j.2.1 then
    (∑ x : Qubit, W (i.1,x,i.2.2.1,i.2.2.2.1,i.2.2.2.2.1,i.2.2.2.2.2)
      (j.1,x,j.2.2.1,j.2.2.2.1,j.2.2.2.2.1,j.2.2.2.2.2)) / 2
  else 0

/-- Actual normalized replacement of the B output. -/
def wireBO (W : CMatrix Wire Wire) : CMatrix Wire Wire := fun i j =>
  if i.2.2.2.1 = j.2.2.2.1 then
    (∑ x : Qubit, W (i.1,i.2.1,i.2.2.1,x,i.2.2.2.2.1,i.2.2.2.2.2)
      (j.1,j.2.1,j.2.2.1,x,j.2.2.2.2.1,j.2.2.2.2.2)) / 2
  else 0

/-- Actual normalized replacement of A input and output. -/
def wireA (W : CMatrix Wire Wire) : CMatrix Wire Wire := fun i j =>
  if (i.1,i.2.1) = (j.1,j.2.1) then
    (∑ x : Qubit, ∑ y : Qubit,
      W (x,y,i.2.2.1,i.2.2.2.1,i.2.2.2.2.1,i.2.2.2.2.2)
        (x,y,j.2.2.1,j.2.2.2.1,j.2.2.2.2.1,j.2.2.2.2.2)) / 4
  else 0

/-- Actual normalized replacement of B input and output. -/
def wireB (W : CMatrix Wire Wire) : CMatrix Wire Wire := fun i j =>
  if (i.2.2.1,i.2.2.2.1) = (j.2.2.1,j.2.2.2.1) then
    (∑ x : Qubit, ∑ y : Qubit,
      W (i.1,i.2.1,x,y,i.2.2.2.2.1,i.2.2.2.2.2)
        (j.1,j.2.1,x,y,j.2.2.2.2.1,j.2.2.2.2.2)) / 4
  else 0

/-- Normalized replacement of a one-dimensional output is identity. -/
def wireFO (W : CMatrix Wire Wire) : CMatrix Wire Wire := W

theorem wireF_formula (W : CMatrix Wire Wire) : wireF W = inflateFinal (discardFinal W) := rfl

theorem discard_inflate (M : CMatrix Lab Lab) : discardFinal (inflateFinal M) = M := by
  ext i j
  simp [discardFinal, inflateFinal, Fin.sum_univ_two]
  ring

theorem inflate_injective : Function.Injective inflateFinal := by
  intro M N h
  have he := congrArg discardFinal h
  simpa only [discard_inflate] using he

theorem inflate_add (M N : CMatrix Lab Lab) :
    inflateFinal (M+N) = inflateFinal M + inflateFinal N := by
  ext i j
  by_cases h : finalIndex i = finalIndex j <;> simp [inflateFinal,h,add_div]

theorem inflate_sub (M N : CMatrix Lab Lab) :
    inflateFinal (M-N) = inflateFinal M - inflateFinal N := by
  ext i j
  by_cases h : finalIndex i = finalIndex j <;> simp [inflateFinal,h,sub_div]

theorem inflate_zero : inflateFinal (0 : CMatrix Lab Lab) = 0 := by
  ext i j
  simp [inflateFinal]

theorem wireAO_inflate (M : CMatrix Lab Lab) :
    wireAO (inflateFinal M) = inflateFinal (replaceAO M) := by
  ext i j
  by_cases hf : finalIndex i = finalIndex j <;> by_cases ha : i.2.1 = j.2.1 <;>
    simp [wireAO, inflateFinal, replaceAO, hf, ha, finalIndex, labIndex, Fin.sum_univ_two] <;> ring

theorem wireBO_inflate (M : CMatrix Lab Lab) :
    wireBO (inflateFinal M) = inflateFinal (replaceBO M) := by
  ext i j
  by_cases hf : finalIndex i = finalIndex j <;> by_cases hb : i.2.2.2.1 = j.2.2.2.1 <;>
    simp [wireBO, inflateFinal, replaceBO, hf, hb, finalIndex, labIndex, Fin.sum_univ_two] <;> ring

theorem wireA_inflate (M : CMatrix Lab Lab) :
    wireA (inflateFinal M) = inflateFinal (replaceA M) := by
  ext i j
  by_cases hf : finalIndex i = finalIndex j <;> by_cases ha : (i.1,i.2.1) = (j.1,j.2.1) <;>
    simp [wireA, inflateFinal, replaceA, hf, ha, finalIndex, labIndex, Fin.sum_univ_two] <;> ring

theorem wireB_inflate (M : CMatrix Lab Lab) :
    wireB (inflateFinal M) = inflateFinal (replaceB M) := by
  ext i j
  by_cases hf : finalIndex i = finalIndex j <;>
    by_cases hb : (i.2.2.1,i.2.2.2.1) = (j.2.2.1,j.2.2.2.1) <;>
    simp [wireB, inflateFinal, replaceB, hf, hb, finalIndex, labIndex, Fin.sum_univ_two] <;> ring

end SixBirdsQGGR.Process
