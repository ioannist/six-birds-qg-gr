import SixBirdsQGGR.Certificates.OriginalMatrixInputs
import SixBirdsQGGR.Certificates.ExactFaithfulness
import SixBirdsQGGR.Certificates.Code8Data
import SixBirdsQGGR.Certificates.Code16Data
import SixBirdsQGGR.Tensors.Q5MaskTangents

/-! Original decoded data returns to the actual code encodings and original
Q5 full source ket/tangent. JSON bytes and complete recovery-record traversal
remain separate from these AST and mathematical-return theorems. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsQGGR.Certificates
open Certificate
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def originalMatrixJson : Fin 100 → Lean.Json := ![originalMatrixJson0,originalMatrixJson1,originalMatrixJson2,originalMatrixJson3,originalMatrixJson4,originalMatrixJson5,originalMatrixJson6,originalMatrixJson7,originalMatrixJson8,originalMatrixJson9,originalMatrixJson10,originalMatrixJson11,originalMatrixJson12,originalMatrixJson13,originalMatrixJson14,originalMatrixJson15,originalMatrixJson16,originalMatrixJson17,originalMatrixJson18,originalMatrixJson19,originalMatrixJson20,originalMatrixJson21,originalMatrixJson22,originalMatrixJson23,originalMatrixJson24,originalMatrixJson25,originalMatrixJson26,originalMatrixJson27,originalMatrixJson28,originalMatrixJson29,originalMatrixJson30,originalMatrixJson31,originalMatrixJson32,originalMatrixJson33,originalMatrixJson34,originalMatrixJson35,originalMatrixJson36,originalMatrixJson37,originalMatrixJson38,originalMatrixJson39,originalMatrixJson40,originalMatrixJson41,originalMatrixJson42,originalMatrixJson43,originalMatrixJson44,originalMatrixJson45,originalMatrixJson46,originalMatrixJson47,originalMatrixJson48,originalMatrixJson49,originalMatrixJson50,originalMatrixJson51,originalMatrixJson52,originalMatrixJson53,originalMatrixJson54,originalMatrixJson55,originalMatrixJson56,originalMatrixJson57,originalMatrixJson58,originalMatrixJson59,originalMatrixJson60,originalMatrixJson61,originalMatrixJson62,originalMatrixJson63,originalMatrixJson64,originalMatrixJson65,originalMatrixJson66,originalMatrixJson67,originalMatrixJson68,originalMatrixJson69,originalMatrixJson70,originalMatrixJson71,originalMatrixJson72,originalMatrixJson73,originalMatrixJson74,originalMatrixJson75,originalMatrixJson76,originalMatrixJson77,originalMatrixJson78,originalMatrixJson79,originalMatrixJson80,originalMatrixJson81,originalMatrixJson82,originalMatrixJson83,originalMatrixJson84,originalMatrixJson85,originalMatrixJson86,originalMatrixJson87,originalMatrixJson88,originalMatrixJson89,originalMatrixJson90,originalMatrixJson91,originalMatrixJson92,originalMatrixJson93,originalMatrixJson94,originalMatrixJson95,originalMatrixJson96,originalMatrixJson97,originalMatrixJson98,originalMatrixJson99]
def originalMatrixData : Fin 100 → SparseData := ![originalMatrixData0,originalMatrixData1,originalMatrixData2,originalMatrixData3,originalMatrixData4,originalMatrixData5,originalMatrixData6,originalMatrixData7,originalMatrixData8,originalMatrixData9,originalMatrixData10,originalMatrixData11,originalMatrixData12,originalMatrixData13,originalMatrixData14,originalMatrixData15,originalMatrixData16,originalMatrixData17,originalMatrixData18,originalMatrixData19,originalMatrixData20,originalMatrixData21,originalMatrixData22,originalMatrixData23,originalMatrixData24,originalMatrixData25,originalMatrixData26,originalMatrixData27,originalMatrixData28,originalMatrixData29,originalMatrixData30,originalMatrixData31,originalMatrixData32,originalMatrixData33,originalMatrixData34,originalMatrixData35,originalMatrixData36,originalMatrixData37,originalMatrixData38,originalMatrixData39,originalMatrixData40,originalMatrixData41,originalMatrixData42,originalMatrixData43,originalMatrixData44,originalMatrixData45,originalMatrixData46,originalMatrixData47,originalMatrixData48,originalMatrixData49,originalMatrixData50,originalMatrixData51,originalMatrixData52,originalMatrixData53,originalMatrixData54,originalMatrixData55,originalMatrixData56,originalMatrixData57,originalMatrixData58,originalMatrixData59,originalMatrixData60,originalMatrixData61,originalMatrixData62,originalMatrixData63,originalMatrixData64,originalMatrixData65,originalMatrixData66,originalMatrixData67,originalMatrixData68,originalMatrixData69,originalMatrixData70,originalMatrixData71,originalMatrixData72,originalMatrixData73,originalMatrixData74,originalMatrixData75,originalMatrixData76,originalMatrixData77,originalMatrixData78,originalMatrixData79,originalMatrixData80,originalMatrixData81,originalMatrixData82,originalMatrixData83,originalMatrixData84,originalMatrixData85,originalMatrixData86,originalMatrixData87,originalMatrixData88,originalMatrixData89,originalMatrixData90,originalMatrixData91,originalMatrixData92,originalMatrixData93,originalMatrixData94,originalMatrixData95,originalMatrixData96,originalMatrixData97,originalMatrixData98,originalMatrixData99]

theorem originalMatrixDecode_all (i : Fin 100) :
    matrix? (originalMatrixJson i)=some (originalMatrixData i) := by
  fin_cases i
  · exact originalMatrixDecode0
  · exact originalMatrixDecode1
  · exact originalMatrixDecode2
  · exact originalMatrixDecode3
  · exact originalMatrixDecode4
  · exact originalMatrixDecode5
  · exact originalMatrixDecode6
  · exact originalMatrixDecode7
  · exact originalMatrixDecode8
  · exact originalMatrixDecode9
  · exact originalMatrixDecode10
  · exact originalMatrixDecode11
  · exact originalMatrixDecode12
  · exact originalMatrixDecode13
  · exact originalMatrixDecode14
  · exact originalMatrixDecode15
  · exact originalMatrixDecode16
  · exact originalMatrixDecode17
  · exact originalMatrixDecode18
  · exact originalMatrixDecode19
  · exact originalMatrixDecode20
  · exact originalMatrixDecode21
  · exact originalMatrixDecode22
  · exact originalMatrixDecode23
  · exact originalMatrixDecode24
  · exact originalMatrixDecode25
  · exact originalMatrixDecode26
  · exact originalMatrixDecode27
  · exact originalMatrixDecode28
  · exact originalMatrixDecode29
  · exact originalMatrixDecode30
  · exact originalMatrixDecode31
  · exact originalMatrixDecode32
  · exact originalMatrixDecode33
  · exact originalMatrixDecode34
  · exact originalMatrixDecode35
  · exact originalMatrixDecode36
  · exact originalMatrixDecode37
  · exact originalMatrixDecode38
  · exact originalMatrixDecode39
  · exact originalMatrixDecode40
  · exact originalMatrixDecode41
  · exact originalMatrixDecode42
  · exact originalMatrixDecode43
  · exact originalMatrixDecode44
  · exact originalMatrixDecode45
  · exact originalMatrixDecode46
  · exact originalMatrixDecode47
  · exact originalMatrixDecode48
  · exact originalMatrixDecode49
  · exact originalMatrixDecode50
  · exact originalMatrixDecode51
  · exact originalMatrixDecode52
  · exact originalMatrixDecode53
  · exact originalMatrixDecode54
  · exact originalMatrixDecode55
  · exact originalMatrixDecode56
  · exact originalMatrixDecode57
  · exact originalMatrixDecode58
  · exact originalMatrixDecode59
  · exact originalMatrixDecode60
  · exact originalMatrixDecode61
  · exact originalMatrixDecode62
  · exact originalMatrixDecode63
  · exact originalMatrixDecode64
  · exact originalMatrixDecode65
  · exact originalMatrixDecode66
  · exact originalMatrixDecode67
  · exact originalMatrixDecode68
  · exact originalMatrixDecode69
  · exact originalMatrixDecode70
  · exact originalMatrixDecode71
  · exact originalMatrixDecode72
  · exact originalMatrixDecode73
  · exact originalMatrixDecode74
  · exact originalMatrixDecode75
  · exact originalMatrixDecode76
  · exact originalMatrixDecode77
  · exact originalMatrixDecode78
  · exact originalMatrixDecode79
  · exact originalMatrixDecode80
  · exact originalMatrixDecode81
  · exact originalMatrixDecode82
  · exact originalMatrixDecode83
  · exact originalMatrixDecode84
  · exact originalMatrixDecode85
  · exact originalMatrixDecode86
  · exact originalMatrixDecode87
  · exact originalMatrixDecode88
  · exact originalMatrixDecode89
  · exact originalMatrixDecode90
  · exact originalMatrixDecode91
  · exact originalMatrixDecode92
  · exact originalMatrixDecode93
  · exact originalMatrixDecode94
  · exact originalMatrixDecode95
  · exact originalMatrixDecode96
  · exact originalMatrixDecode97
  · exact originalMatrixDecode98
  · exact originalMatrixDecode99

theorem originalMatrix_valid (i : Fin 100) : (originalMatrixData i).Valid :=
  matrix_accepted_valid (originalMatrixDecode_all i)

theorem originalMatrix_semantics (i : Fin 100) :
    MatrixDenotes (originalMatrixJson i) (originalMatrixData i) :=
  matrix_sound (originalMatrixDecode_all i)

theorem originalCode8_matrix : originalMatrixData0.matrix=code8EncodingData := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [originalMatrixData0,SparseData.matrix,entryLookup,ExactScalar.value,ExactScalar.zero,code8EncodingData] <;> ring

theorem originalCode16_matrix : originalMatrixData33.matrix=code16EncodingData := by
  have h : ∀ (i : Fin 64) (j : Fin 16),
      entryLookup originalMatrixData33.entries i.val j.val=
        if i=code16Rows j then ExactScalar.one else ExactScalar.zero := by decide +kernel
  ext i j
  change (entryLookup originalMatrixData33.entries i.val j.val).value=_
  rw [h]
  by_cases he : i=code16Rows j <;>
    simp [he,code16EncodingData,basisEncoding]

theorem originalCode8_isometry : IsEncoding originalMatrixData0.matrix := by
  rw [originalCode8_matrix]
  exact code8EncodingData_isometry

theorem originalCode16_isometry : IsEncoding originalMatrixData33.matrix := by
  rw [originalCode16_matrix]
  exact code16EncodingData_isometry

theorem originalCode8_isometry_check : isometryOn? 36 8 originalMatrixJson0=true := by
  apply isometryOn_complete (A := originalMatrixData0.exact)
  · exact ⟨originalMatrixData0.entries,matrix_sound originalMatrixDecode0,rfl⟩
  · exact originalCode8_isometry

theorem originalCode16_isometry_check : isometryOn? 64 16 originalMatrixJson33=true := by
  apply isometryOn_complete (A := originalMatrixData33.exact)
  · exact ⟨originalMatrixData33.entries,matrix_sound originalMatrixDecode33,rfl⟩
  · exact originalCode16_isometry

theorem originalQ5_amplitude (u : Q5.Bridge) :
    originalMatrixData98.matrix (Q5.bridgeFlat u) ⟨0,by decide⟩=(Q5.productAmplitude 0 u:ℂ) := by
  obtain ⟨⟨a,b,c⟩,rfl⟩ := Q5.tripleEquiv.symm.surjective u
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [SparseData.matrix,Q5.bridgeFlat_val,Q5.productAmplitude,Fin.prod_univ_succ,
      Q5.Curve.amplitude_zero,originalMatrixData98,entryLookup,ExactScalar.value,
      ExactScalar.zero,Q5.Curve.initial,Q5.tripleEquiv,Matrix.cons_val_two]

theorem originalProductAmplitudeDot_zero (u : Q5.Bridge) :
    Q5.productAmplitudeDot 0 u=
      (Q5.Curve.amplitudeDot 0 (u 0)*Q5.Curve.initial 1 (u 1)+
        Q5.Curve.initial 0 (u 0)*Q5.Curve.amplitudeDot 1 (u 1))*Q5.Curve.initial 2 (u 2)+
        Q5.Curve.initial 0 (u 0)*Q5.Curve.initial 1 (u 1)*Q5.Curve.amplitudeDot 2 (u 2) := by
  have hd := ((Q5.Curve.amplitude_hasDerivAt_zero 0 (u 0)).mul
    (Q5.Curve.amplitude_hasDerivAt_zero 1 (u 1))).mul
    (Q5.Curve.amplitude_hasDerivAt_zero 2 (u 2))
  have hd' : HasDerivAt (fun t => Q5.productAmplitude t u)
      ((Q5.Curve.amplitudeDot 0 (u 0)*Q5.Curve.initial 1 (u 1)+
        Q5.Curve.initial 0 (u 0)*Q5.Curve.amplitudeDot 1 (u 1))*Q5.Curve.initial 2 (u 2)+
        Q5.Curve.initial 0 (u 0)*Q5.Curve.initial 1 (u 1)*Q5.Curve.amplitudeDot 2 (u 2)) 0 := by
    simpa [Q5.productAmplitude,Fin.prod_univ_succ,mul_assoc,Q5.Curve.amplitude_zero] using hd
  exact (Q5.productAmplitude_hasDerivAt 0 u).unique hd'

theorem originalQ5_tangent (u : Q5.Bridge) :
    originalMatrixData99.matrix (Q5.bridgeFlat u) ⟨0,by decide⟩=(Q5.productAmplitudeDot 0 u:ℂ) := by
  rw [originalProductAmplitudeDot_zero]
  obtain ⟨⟨a,b,c⟩,rfl⟩ := Q5.tripleEquiv.symm.surjective u
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [SparseData.matrix,Q5.bridgeFlat_val,originalMatrixData99,entryLookup,ExactScalar.value,
      ExactScalar.zero,Q5.Curve.initial,
      Q5.Curve.amplitudeDot,Q5.Curve.rate,Q5.tripleEquiv,Matrix.cons_val_two]

end SixBirdsQGGR.Certificates

