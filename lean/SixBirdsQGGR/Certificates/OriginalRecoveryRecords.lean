import SixBirdsQGGR.Certificates.RecoveryRecords

/-! Literal original recovery-record ASTs and decoded values. Matrices are
reused verbatim by reference to accepted P36 declarations. The byte-to-AST
binding is external provenance; no JSON text-parser/runtime claim is made. -/
namespace SixBirdsQGGR.Certificate.Recovery
open Lean
open SixBirdsQGGR.Certificates

-- code8_recovery.json:recoveries/0
def originalCode8Record0Json : Json := Json.mkObj [
  ("side",.str "a"),("sector",.num ⟨.ofNat 0,0⟩),
  ("row",.num ⟨.ofNat 0,0⟩),("column",.num ⟨.ofNat 0,0⟩),
  ("logical",originalMatrixJson1),("physical",originalMatrixJson2)]
def originalCode8Record0Data : Record := ⟨⟨.a,0,0,0⟩,originalMatrixData1,originalMatrixData2⟩
theorem originalCode8Record0Decode : record? originalCode8Record0Json=some originalCode8Record0Data := by
  change (do
    let k ← some (⟨.a,0,0,0⟩ : Key)
    let l ← matrix? originalMatrixJson1
    let u ← matrix? originalMatrixJson2
    some (Record.mk k l u))=some originalCode8Record0Data
  rw [originalMatrixDecode1,originalMatrixDecode2] <;> rfl

-- code8_recovery.json:recoveries/1
def originalCode8Record1Json : Json := Json.mkObj [
  ("side",.str "a"),("sector",.num ⟨.ofNat 0,0⟩),
  ("row",.num ⟨.ofNat 0,0⟩),("column",.num ⟨.ofNat 1,0⟩),
  ("logical",originalMatrixJson3),("physical",originalMatrixJson4)]
def originalCode8Record1Data : Record := ⟨⟨.a,0,0,1⟩,originalMatrixData3,originalMatrixData4⟩
theorem originalCode8Record1Decode : record? originalCode8Record1Json=some originalCode8Record1Data := by
  change (do
    let k ← some (⟨.a,0,0,1⟩ : Key)
    let l ← matrix? originalMatrixJson3
    let u ← matrix? originalMatrixJson4
    some (Record.mk k l u))=some originalCode8Record1Data
  rw [originalMatrixDecode3,originalMatrixDecode4] <;> rfl

-- code8_recovery.json:recoveries/2
def originalCode8Record2Json : Json := Json.mkObj [
  ("side",.str "a"),("sector",.num ⟨.ofNat 0,0⟩),
  ("row",.num ⟨.ofNat 1,0⟩),("column",.num ⟨.ofNat 0,0⟩),
  ("logical",originalMatrixJson5),("physical",originalMatrixJson6)]
def originalCode8Record2Data : Record := ⟨⟨.a,0,1,0⟩,originalMatrixData5,originalMatrixData6⟩
theorem originalCode8Record2Decode : record? originalCode8Record2Json=some originalCode8Record2Data := by
  change (do
    let k ← some (⟨.a,0,1,0⟩ : Key)
    let l ← matrix? originalMatrixJson5
    let u ← matrix? originalMatrixJson6
    some (Record.mk k l u))=some originalCode8Record2Data
  rw [originalMatrixDecode5,originalMatrixDecode6] <;> rfl

-- code8_recovery.json:recoveries/3
def originalCode8Record3Json : Json := Json.mkObj [
  ("side",.str "a"),("sector",.num ⟨.ofNat 0,0⟩),
  ("row",.num ⟨.ofNat 1,0⟩),("column",.num ⟨.ofNat 1,0⟩),
  ("logical",originalMatrixJson7),("physical",originalMatrixJson8)]
def originalCode8Record3Data : Record := ⟨⟨.a,0,1,1⟩,originalMatrixData7,originalMatrixData8⟩
theorem originalCode8Record3Decode : record? originalCode8Record3Json=some originalCode8Record3Data := by
  change (do
    let k ← some (⟨.a,0,1,1⟩ : Key)
    let l ← matrix? originalMatrixJson7
    let u ← matrix? originalMatrixJson8
    some (Record.mk k l u))=some originalCode8Record3Data
  rw [originalMatrixDecode7,originalMatrixDecode8] <;> rfl

-- code8_recovery.json:recoveries/4
def originalCode8Record4Json : Json := Json.mkObj [
  ("side",.str "a"),("sector",.num ⟨.ofNat 1,0⟩),
  ("row",.num ⟨.ofNat 0,0⟩),("column",.num ⟨.ofNat 0,0⟩),
  ("logical",originalMatrixJson9),("physical",originalMatrixJson10)]
def originalCode8Record4Data : Record := ⟨⟨.a,1,0,0⟩,originalMatrixData9,originalMatrixData10⟩
theorem originalCode8Record4Decode : record? originalCode8Record4Json=some originalCode8Record4Data := by
  change (do
    let k ← some (⟨.a,1,0,0⟩ : Key)
    let l ← matrix? originalMatrixJson9
    let u ← matrix? originalMatrixJson10
    some (Record.mk k l u))=some originalCode8Record4Data
  rw [originalMatrixDecode9,originalMatrixDecode10] <;> rfl

-- code8_recovery.json:recoveries/5
def originalCode8Record5Json : Json := Json.mkObj [
  ("side",.str "a"),("sector",.num ⟨.ofNat 1,0⟩),
  ("row",.num ⟨.ofNat 0,0⟩),("column",.num ⟨.ofNat 1,0⟩),
  ("logical",originalMatrixJson11),("physical",originalMatrixJson12)]
def originalCode8Record5Data : Record := ⟨⟨.a,1,0,1⟩,originalMatrixData11,originalMatrixData12⟩
theorem originalCode8Record5Decode : record? originalCode8Record5Json=some originalCode8Record5Data := by
  change (do
    let k ← some (⟨.a,1,0,1⟩ : Key)
    let l ← matrix? originalMatrixJson11
    let u ← matrix? originalMatrixJson12
    some (Record.mk k l u))=some originalCode8Record5Data
  rw [originalMatrixDecode11,originalMatrixDecode12] <;> rfl

-- code8_recovery.json:recoveries/6
def originalCode8Record6Json : Json := Json.mkObj [
  ("side",.str "a"),("sector",.num ⟨.ofNat 1,0⟩),
  ("row",.num ⟨.ofNat 1,0⟩),("column",.num ⟨.ofNat 0,0⟩),
  ("logical",originalMatrixJson13),("physical",originalMatrixJson14)]
def originalCode8Record6Data : Record := ⟨⟨.a,1,1,0⟩,originalMatrixData13,originalMatrixData14⟩
theorem originalCode8Record6Decode : record? originalCode8Record6Json=some originalCode8Record6Data := by
  change (do
    let k ← some (⟨.a,1,1,0⟩ : Key)
    let l ← matrix? originalMatrixJson13
    let u ← matrix? originalMatrixJson14
    some (Record.mk k l u))=some originalCode8Record6Data
  rw [originalMatrixDecode13,originalMatrixDecode14] <;> rfl

-- code8_recovery.json:recoveries/7
def originalCode8Record7Json : Json := Json.mkObj [
  ("side",.str "a"),("sector",.num ⟨.ofNat 1,0⟩),
  ("row",.num ⟨.ofNat 1,0⟩),("column",.num ⟨.ofNat 1,0⟩),
  ("logical",originalMatrixJson15),("physical",originalMatrixJson16)]
def originalCode8Record7Data : Record := ⟨⟨.a,1,1,1⟩,originalMatrixData15,originalMatrixData16⟩
theorem originalCode8Record7Decode : record? originalCode8Record7Json=some originalCode8Record7Data := by
  change (do
    let k ← some (⟨.a,1,1,1⟩ : Key)
    let l ← matrix? originalMatrixJson15
    let u ← matrix? originalMatrixJson16
    some (Record.mk k l u))=some originalCode8Record7Data
  rw [originalMatrixDecode15,originalMatrixDecode16] <;> rfl

-- code8_recovery.json:recoveries/8
def originalCode8Record8Json : Json := Json.mkObj [
  ("side",.str "b"),("sector",.num ⟨.ofNat 0,0⟩),
  ("row",.num ⟨.ofNat 0,0⟩),("column",.num ⟨.ofNat 0,0⟩),
  ("logical",originalMatrixJson17),("physical",originalMatrixJson18)]
def originalCode8Record8Data : Record := ⟨⟨.b,0,0,0⟩,originalMatrixData17,originalMatrixData18⟩
theorem originalCode8Record8Decode : record? originalCode8Record8Json=some originalCode8Record8Data := by
  change (do
    let k ← some (⟨.b,0,0,0⟩ : Key)
    let l ← matrix? originalMatrixJson17
    let u ← matrix? originalMatrixJson18
    some (Record.mk k l u))=some originalCode8Record8Data
  rw [originalMatrixDecode17,originalMatrixDecode18] <;> rfl

-- code8_recovery.json:recoveries/9
def originalCode8Record9Json : Json := Json.mkObj [
  ("side",.str "b"),("sector",.num ⟨.ofNat 0,0⟩),
  ("row",.num ⟨.ofNat 0,0⟩),("column",.num ⟨.ofNat 1,0⟩),
  ("logical",originalMatrixJson19),("physical",originalMatrixJson20)]
def originalCode8Record9Data : Record := ⟨⟨.b,0,0,1⟩,originalMatrixData19,originalMatrixData20⟩
theorem originalCode8Record9Decode : record? originalCode8Record9Json=some originalCode8Record9Data := by
  change (do
    let k ← some (⟨.b,0,0,1⟩ : Key)
    let l ← matrix? originalMatrixJson19
    let u ← matrix? originalMatrixJson20
    some (Record.mk k l u))=some originalCode8Record9Data
  rw [originalMatrixDecode19,originalMatrixDecode20] <;> rfl

-- code8_recovery.json:recoveries/10
def originalCode8Record10Json : Json := Json.mkObj [
  ("side",.str "b"),("sector",.num ⟨.ofNat 0,0⟩),
  ("row",.num ⟨.ofNat 1,0⟩),("column",.num ⟨.ofNat 0,0⟩),
  ("logical",originalMatrixJson21),("physical",originalMatrixJson22)]
def originalCode8Record10Data : Record := ⟨⟨.b,0,1,0⟩,originalMatrixData21,originalMatrixData22⟩
theorem originalCode8Record10Decode : record? originalCode8Record10Json=some originalCode8Record10Data := by
  change (do
    let k ← some (⟨.b,0,1,0⟩ : Key)
    let l ← matrix? originalMatrixJson21
    let u ← matrix? originalMatrixJson22
    some (Record.mk k l u))=some originalCode8Record10Data
  rw [originalMatrixDecode21,originalMatrixDecode22] <;> rfl

-- code8_recovery.json:recoveries/11
def originalCode8Record11Json : Json := Json.mkObj [
  ("side",.str "b"),("sector",.num ⟨.ofNat 0,0⟩),
  ("row",.num ⟨.ofNat 1,0⟩),("column",.num ⟨.ofNat 1,0⟩),
  ("logical",originalMatrixJson23),("physical",originalMatrixJson24)]
def originalCode8Record11Data : Record := ⟨⟨.b,0,1,1⟩,originalMatrixData23,originalMatrixData24⟩
theorem originalCode8Record11Decode : record? originalCode8Record11Json=some originalCode8Record11Data := by
  change (do
    let k ← some (⟨.b,0,1,1⟩ : Key)
    let l ← matrix? originalMatrixJson23
    let u ← matrix? originalMatrixJson24
    some (Record.mk k l u))=some originalCode8Record11Data
  rw [originalMatrixDecode23,originalMatrixDecode24] <;> rfl

-- code8_recovery.json:recoveries/12
def originalCode8Record12Json : Json := Json.mkObj [
  ("side",.str "b"),("sector",.num ⟨.ofNat 1,0⟩),
  ("row",.num ⟨.ofNat 0,0⟩),("column",.num ⟨.ofNat 0,0⟩),
  ("logical",originalMatrixJson25),("physical",originalMatrixJson26)]
def originalCode8Record12Data : Record := ⟨⟨.b,1,0,0⟩,originalMatrixData25,originalMatrixData26⟩
theorem originalCode8Record12Decode : record? originalCode8Record12Json=some originalCode8Record12Data := by
  change (do
    let k ← some (⟨.b,1,0,0⟩ : Key)
    let l ← matrix? originalMatrixJson25
    let u ← matrix? originalMatrixJson26
    some (Record.mk k l u))=some originalCode8Record12Data
  rw [originalMatrixDecode25,originalMatrixDecode26] <;> rfl

-- code8_recovery.json:recoveries/13
def originalCode8Record13Json : Json := Json.mkObj [
  ("side",.str "b"),("sector",.num ⟨.ofNat 1,0⟩),
  ("row",.num ⟨.ofNat 0,0⟩),("column",.num ⟨.ofNat 1,0⟩),
  ("logical",originalMatrixJson27),("physical",originalMatrixJson28)]
def originalCode8Record13Data : Record := ⟨⟨.b,1,0,1⟩,originalMatrixData27,originalMatrixData28⟩
theorem originalCode8Record13Decode : record? originalCode8Record13Json=some originalCode8Record13Data := by
  change (do
    let k ← some (⟨.b,1,0,1⟩ : Key)
    let l ← matrix? originalMatrixJson27
    let u ← matrix? originalMatrixJson28
    some (Record.mk k l u))=some originalCode8Record13Data
  rw [originalMatrixDecode27,originalMatrixDecode28] <;> rfl

-- code8_recovery.json:recoveries/14
def originalCode8Record14Json : Json := Json.mkObj [
  ("side",.str "b"),("sector",.num ⟨.ofNat 1,0⟩),
  ("row",.num ⟨.ofNat 1,0⟩),("column",.num ⟨.ofNat 0,0⟩),
  ("logical",originalMatrixJson29),("physical",originalMatrixJson30)]
def originalCode8Record14Data : Record := ⟨⟨.b,1,1,0⟩,originalMatrixData29,originalMatrixData30⟩
theorem originalCode8Record14Decode : record? originalCode8Record14Json=some originalCode8Record14Data := by
  change (do
    let k ← some (⟨.b,1,1,0⟩ : Key)
    let l ← matrix? originalMatrixJson29
    let u ← matrix? originalMatrixJson30
    some (Record.mk k l u))=some originalCode8Record14Data
  rw [originalMatrixDecode29,originalMatrixDecode30] <;> rfl

-- code8_recovery.json:recoveries/15
def originalCode8Record15Json : Json := Json.mkObj [
  ("side",.str "b"),("sector",.num ⟨.ofNat 1,0⟩),
  ("row",.num ⟨.ofNat 1,0⟩),("column",.num ⟨.ofNat 1,0⟩),
  ("logical",originalMatrixJson31),("physical",originalMatrixJson32)]
def originalCode8Record15Data : Record := ⟨⟨.b,1,1,1⟩,originalMatrixData31,originalMatrixData32⟩
theorem originalCode8Record15Decode : record? originalCode8Record15Json=some originalCode8Record15Data := by
  change (do
    let k ← some (⟨.b,1,1,1⟩ : Key)
    let l ← matrix? originalMatrixJson31
    let u ← matrix? originalMatrixJson32
    some (Record.mk k l u))=some originalCode8Record15Data
  rw [originalMatrixDecode31,originalMatrixDecode32] <;> rfl

def originalCode8Json : Json := Json.mkObj [
  ("schema_version",.num ⟨.ofNat 1,0⟩),
  ("physical_dimensions",.arr #[(.num ⟨.ofNat 6,0⟩),(.num ⟨.ofNat 6,0⟩)]),
  ("sector_dimensions",Json.arr #[(.arr #[(.num ⟨.ofNat 2,0⟩),(.num ⟨.ofNat 2,0⟩)]),(.arr #[(.num ⟨.ofNat 2,0⟩),(.num ⟨.ofNat 2,0⟩)])]),
  ("encoding",originalMatrixJson0),
  ("recoveries",.arr ([originalCode8Record0Json,originalCode8Record1Json,originalCode8Record2Json,originalCode8Record3Json,originalCode8Record4Json,originalCode8Record5Json,originalCode8Record6Json,originalCode8Record7Json,originalCode8Record8Json,originalCode8Record9Json,originalCode8Record10Json,originalCode8Record11Json,originalCode8Record12Json,originalCode8Record13Json,originalCode8Record14Json,originalCode8Record15Json]).toArray)]
def originalCode8Data : Data := ⟨1,(6,6),[(2,2),(2,2)],originalMatrixData0,[originalCode8Record0Data,originalCode8Record1Data,originalCode8Record2Data,originalCode8Record3Data,originalCode8Record4Data,originalCode8Record5Data,originalCode8Record6Data,originalCode8Record7Data,originalCode8Record8Data,originalCode8Record9Data,originalCode8Record10Data,originalCode8Record11Data,originalCode8Record12Data,originalCode8Record13Data,originalCode8Record14Data,originalCode8Record15Data]⟩

theorem originalCode8Decode : decode? originalCode8Json=some originalCode8Data := by
  change (do
    let v ← some (1 : ℕ)
    let dims ← some (6,6)
    let sectors ← some ([(2,2),(2,2)] : List (ℕ × ℕ))
    let encoding ← matrix? originalMatrixJson0
    let records ← decodeList record? [originalCode8Record0Json,originalCode8Record1Json,originalCode8Record2Json,originalCode8Record3Json,originalCode8Record4Json,originalCode8Record5Json,originalCode8Record6Json,originalCode8Record7Json,originalCode8Record8Json,originalCode8Record9Json,originalCode8Record10Json,originalCode8Record11Json,originalCode8Record12Json,originalCode8Record13Json,originalCode8Record14Json,originalCode8Record15Json]
    some (Data.mk v dims sectors encoding records))=some originalCode8Data
  simp only [originalMatrixDecode0,decodeList,originalCode8Record0Decode,
    originalCode8Record1Decode,
    originalCode8Record2Decode,
    originalCode8Record3Decode,
    originalCode8Record4Decode,
    originalCode8Record5Decode,
    originalCode8Record6Decode,
    originalCode8Record7Decode,
    originalCode8Record8Decode,
    originalCode8Record9Decode,
    originalCode8Record10Decode,
    originalCode8Record11Decode,
    originalCode8Record12Decode,
    originalCode8Record13Decode,
    originalCode8Record14Decode,
    originalCode8Record15Decode] <;> rfl

theorem originalCode8Denotes : Denotes originalCode8Json originalCode8Data :=
  decode_sound originalCode8Decode

theorem originalCode8Header : headerChecks originalCode8Data := by decide +kernel

theorem originalCode8EncodingIsometry :
    IsEncoding (view originalCode8Data.physicalDimension originalCode8Data.logicalDimension
      originalCode8Data.encoding).value :=
  originalCode8_isometry

-- code16_recovery.json:recoveries/0
def originalCode16Record0Json : Json := Json.mkObj [
  ("side",.str "a"),("sector",.num ⟨.ofNat 0,0⟩),
  ("row",.num ⟨.ofNat 0,0⟩),("column",.num ⟨.ofNat 0,0⟩),
  ("logical",originalMatrixJson34),("physical",originalMatrixJson35)]
def originalCode16Record0Data : Record := ⟨⟨.a,0,0,0⟩,originalMatrixData34,originalMatrixData35⟩
theorem originalCode16Record0Decode : record? originalCode16Record0Json=some originalCode16Record0Data := by
  change (do
    let k ← some (⟨.a,0,0,0⟩ : Key)
    let l ← matrix? originalMatrixJson34
    let u ← matrix? originalMatrixJson35
    some (Record.mk k l u))=some originalCode16Record0Data
  rw [originalMatrixDecode34,originalMatrixDecode35] <;> rfl

-- code16_recovery.json:recoveries/1
def originalCode16Record1Json : Json := Json.mkObj [
  ("side",.str "a"),("sector",.num ⟨.ofNat 0,0⟩),
  ("row",.num ⟨.ofNat 0,0⟩),("column",.num ⟨.ofNat 1,0⟩),
  ("logical",originalMatrixJson36),("physical",originalMatrixJson37)]
def originalCode16Record1Data : Record := ⟨⟨.a,0,0,1⟩,originalMatrixData36,originalMatrixData37⟩
theorem originalCode16Record1Decode : record? originalCode16Record1Json=some originalCode16Record1Data := by
  change (do
    let k ← some (⟨.a,0,0,1⟩ : Key)
    let l ← matrix? originalMatrixJson36
    let u ← matrix? originalMatrixJson37
    some (Record.mk k l u))=some originalCode16Record1Data
  rw [originalMatrixDecode36,originalMatrixDecode37] <;> rfl

-- code16_recovery.json:recoveries/2
def originalCode16Record2Json : Json := Json.mkObj [
  ("side",.str "a"),("sector",.num ⟨.ofNat 0,0⟩),
  ("row",.num ⟨.ofNat 1,0⟩),("column",.num ⟨.ofNat 0,0⟩),
  ("logical",originalMatrixJson38),("physical",originalMatrixJson39)]
def originalCode16Record2Data : Record := ⟨⟨.a,0,1,0⟩,originalMatrixData38,originalMatrixData39⟩
theorem originalCode16Record2Decode : record? originalCode16Record2Json=some originalCode16Record2Data := by
  change (do
    let k ← some (⟨.a,0,1,0⟩ : Key)
    let l ← matrix? originalMatrixJson38
    let u ← matrix? originalMatrixJson39
    some (Record.mk k l u))=some originalCode16Record2Data
  rw [originalMatrixDecode38,originalMatrixDecode39] <;> rfl

-- code16_recovery.json:recoveries/3
def originalCode16Record3Json : Json := Json.mkObj [
  ("side",.str "a"),("sector",.num ⟨.ofNat 0,0⟩),
  ("row",.num ⟨.ofNat 1,0⟩),("column",.num ⟨.ofNat 1,0⟩),
  ("logical",originalMatrixJson40),("physical",originalMatrixJson41)]
def originalCode16Record3Data : Record := ⟨⟨.a,0,1,1⟩,originalMatrixData40,originalMatrixData41⟩
theorem originalCode16Record3Decode : record? originalCode16Record3Json=some originalCode16Record3Data := by
  change (do
    let k ← some (⟨.a,0,1,1⟩ : Key)
    let l ← matrix? originalMatrixJson40
    let u ← matrix? originalMatrixJson41
    some (Record.mk k l u))=some originalCode16Record3Data
  rw [originalMatrixDecode40,originalMatrixDecode41] <;> rfl

-- code16_recovery.json:recoveries/4
def originalCode16Record4Json : Json := Json.mkObj [
  ("side",.str "a"),("sector",.num ⟨.ofNat 1,0⟩),
  ("row",.num ⟨.ofNat 0,0⟩),("column",.num ⟨.ofNat 0,0⟩),
  ("logical",originalMatrixJson42),("physical",originalMatrixJson43)]
def originalCode16Record4Data : Record := ⟨⟨.a,1,0,0⟩,originalMatrixData42,originalMatrixData43⟩
theorem originalCode16Record4Decode : record? originalCode16Record4Json=some originalCode16Record4Data := by
  change (do
    let k ← some (⟨.a,1,0,0⟩ : Key)
    let l ← matrix? originalMatrixJson42
    let u ← matrix? originalMatrixJson43
    some (Record.mk k l u))=some originalCode16Record4Data
  rw [originalMatrixDecode42,originalMatrixDecode43] <;> rfl

-- code16_recovery.json:recoveries/5
def originalCode16Record5Json : Json := Json.mkObj [
  ("side",.str "a"),("sector",.num ⟨.ofNat 1,0⟩),
  ("row",.num ⟨.ofNat 0,0⟩),("column",.num ⟨.ofNat 1,0⟩),
  ("logical",originalMatrixJson44),("physical",originalMatrixJson45)]
def originalCode16Record5Data : Record := ⟨⟨.a,1,0,1⟩,originalMatrixData44,originalMatrixData45⟩
theorem originalCode16Record5Decode : record? originalCode16Record5Json=some originalCode16Record5Data := by
  change (do
    let k ← some (⟨.a,1,0,1⟩ : Key)
    let l ← matrix? originalMatrixJson44
    let u ← matrix? originalMatrixJson45
    some (Record.mk k l u))=some originalCode16Record5Data
  rw [originalMatrixDecode44,originalMatrixDecode45] <;> rfl

-- code16_recovery.json:recoveries/6
def originalCode16Record6Json : Json := Json.mkObj [
  ("side",.str "a"),("sector",.num ⟨.ofNat 1,0⟩),
  ("row",.num ⟨.ofNat 1,0⟩),("column",.num ⟨.ofNat 0,0⟩),
  ("logical",originalMatrixJson46),("physical",originalMatrixJson47)]
def originalCode16Record6Data : Record := ⟨⟨.a,1,1,0⟩,originalMatrixData46,originalMatrixData47⟩
theorem originalCode16Record6Decode : record? originalCode16Record6Json=some originalCode16Record6Data := by
  change (do
    let k ← some (⟨.a,1,1,0⟩ : Key)
    let l ← matrix? originalMatrixJson46
    let u ← matrix? originalMatrixJson47
    some (Record.mk k l u))=some originalCode16Record6Data
  rw [originalMatrixDecode46,originalMatrixDecode47] <;> rfl

-- code16_recovery.json:recoveries/7
def originalCode16Record7Json : Json := Json.mkObj [
  ("side",.str "a"),("sector",.num ⟨.ofNat 1,0⟩),
  ("row",.num ⟨.ofNat 1,0⟩),("column",.num ⟨.ofNat 1,0⟩),
  ("logical",originalMatrixJson48),("physical",originalMatrixJson49)]
def originalCode16Record7Data : Record := ⟨⟨.a,1,1,1⟩,originalMatrixData48,originalMatrixData49⟩
theorem originalCode16Record7Decode : record? originalCode16Record7Json=some originalCode16Record7Data := by
  change (do
    let k ← some (⟨.a,1,1,1⟩ : Key)
    let l ← matrix? originalMatrixJson48
    let u ← matrix? originalMatrixJson49
    some (Record.mk k l u))=some originalCode16Record7Data
  rw [originalMatrixDecode48,originalMatrixDecode49] <;> rfl

-- code16_recovery.json:recoveries/8
def originalCode16Record8Json : Json := Json.mkObj [
  ("side",.str "a"),("sector",.num ⟨.ofNat 2,0⟩),
  ("row",.num ⟨.ofNat 0,0⟩),("column",.num ⟨.ofNat 0,0⟩),
  ("logical",originalMatrixJson50),("physical",originalMatrixJson51)]
def originalCode16Record8Data : Record := ⟨⟨.a,2,0,0⟩,originalMatrixData50,originalMatrixData51⟩
theorem originalCode16Record8Decode : record? originalCode16Record8Json=some originalCode16Record8Data := by
  change (do
    let k ← some (⟨.a,2,0,0⟩ : Key)
    let l ← matrix? originalMatrixJson50
    let u ← matrix? originalMatrixJson51
    some (Record.mk k l u))=some originalCode16Record8Data
  rw [originalMatrixDecode50,originalMatrixDecode51] <;> rfl

-- code16_recovery.json:recoveries/9
def originalCode16Record9Json : Json := Json.mkObj [
  ("side",.str "a"),("sector",.num ⟨.ofNat 2,0⟩),
  ("row",.num ⟨.ofNat 0,0⟩),("column",.num ⟨.ofNat 1,0⟩),
  ("logical",originalMatrixJson52),("physical",originalMatrixJson53)]
def originalCode16Record9Data : Record := ⟨⟨.a,2,0,1⟩,originalMatrixData52,originalMatrixData53⟩
theorem originalCode16Record9Decode : record? originalCode16Record9Json=some originalCode16Record9Data := by
  change (do
    let k ← some (⟨.a,2,0,1⟩ : Key)
    let l ← matrix? originalMatrixJson52
    let u ← matrix? originalMatrixJson53
    some (Record.mk k l u))=some originalCode16Record9Data
  rw [originalMatrixDecode52,originalMatrixDecode53] <;> rfl

-- code16_recovery.json:recoveries/10
def originalCode16Record10Json : Json := Json.mkObj [
  ("side",.str "a"),("sector",.num ⟨.ofNat 2,0⟩),
  ("row",.num ⟨.ofNat 1,0⟩),("column",.num ⟨.ofNat 0,0⟩),
  ("logical",originalMatrixJson54),("physical",originalMatrixJson55)]
def originalCode16Record10Data : Record := ⟨⟨.a,2,1,0⟩,originalMatrixData54,originalMatrixData55⟩
theorem originalCode16Record10Decode : record? originalCode16Record10Json=some originalCode16Record10Data := by
  change (do
    let k ← some (⟨.a,2,1,0⟩ : Key)
    let l ← matrix? originalMatrixJson54
    let u ← matrix? originalMatrixJson55
    some (Record.mk k l u))=some originalCode16Record10Data
  rw [originalMatrixDecode54,originalMatrixDecode55] <;> rfl

-- code16_recovery.json:recoveries/11
def originalCode16Record11Json : Json := Json.mkObj [
  ("side",.str "a"),("sector",.num ⟨.ofNat 2,0⟩),
  ("row",.num ⟨.ofNat 1,0⟩),("column",.num ⟨.ofNat 1,0⟩),
  ("logical",originalMatrixJson56),("physical",originalMatrixJson57)]
def originalCode16Record11Data : Record := ⟨⟨.a,2,1,1⟩,originalMatrixData56,originalMatrixData57⟩
theorem originalCode16Record11Decode : record? originalCode16Record11Json=some originalCode16Record11Data := by
  change (do
    let k ← some (⟨.a,2,1,1⟩ : Key)
    let l ← matrix? originalMatrixJson56
    let u ← matrix? originalMatrixJson57
    some (Record.mk k l u))=some originalCode16Record11Data
  rw [originalMatrixDecode56,originalMatrixDecode57] <;> rfl

-- code16_recovery.json:recoveries/12
def originalCode16Record12Json : Json := Json.mkObj [
  ("side",.str "a"),("sector",.num ⟨.ofNat 3,0⟩),
  ("row",.num ⟨.ofNat 0,0⟩),("column",.num ⟨.ofNat 0,0⟩),
  ("logical",originalMatrixJson58),("physical",originalMatrixJson59)]
def originalCode16Record12Data : Record := ⟨⟨.a,3,0,0⟩,originalMatrixData58,originalMatrixData59⟩
theorem originalCode16Record12Decode : record? originalCode16Record12Json=some originalCode16Record12Data := by
  change (do
    let k ← some (⟨.a,3,0,0⟩ : Key)
    let l ← matrix? originalMatrixJson58
    let u ← matrix? originalMatrixJson59
    some (Record.mk k l u))=some originalCode16Record12Data
  rw [originalMatrixDecode58,originalMatrixDecode59] <;> rfl

-- code16_recovery.json:recoveries/13
def originalCode16Record13Json : Json := Json.mkObj [
  ("side",.str "a"),("sector",.num ⟨.ofNat 3,0⟩),
  ("row",.num ⟨.ofNat 0,0⟩),("column",.num ⟨.ofNat 1,0⟩),
  ("logical",originalMatrixJson60),("physical",originalMatrixJson61)]
def originalCode16Record13Data : Record := ⟨⟨.a,3,0,1⟩,originalMatrixData60,originalMatrixData61⟩
theorem originalCode16Record13Decode : record? originalCode16Record13Json=some originalCode16Record13Data := by
  change (do
    let k ← some (⟨.a,3,0,1⟩ : Key)
    let l ← matrix? originalMatrixJson60
    let u ← matrix? originalMatrixJson61
    some (Record.mk k l u))=some originalCode16Record13Data
  rw [originalMatrixDecode60,originalMatrixDecode61] <;> rfl

-- code16_recovery.json:recoveries/14
def originalCode16Record14Json : Json := Json.mkObj [
  ("side",.str "a"),("sector",.num ⟨.ofNat 3,0⟩),
  ("row",.num ⟨.ofNat 1,0⟩),("column",.num ⟨.ofNat 0,0⟩),
  ("logical",originalMatrixJson62),("physical",originalMatrixJson63)]
def originalCode16Record14Data : Record := ⟨⟨.a,3,1,0⟩,originalMatrixData62,originalMatrixData63⟩
theorem originalCode16Record14Decode : record? originalCode16Record14Json=some originalCode16Record14Data := by
  change (do
    let k ← some (⟨.a,3,1,0⟩ : Key)
    let l ← matrix? originalMatrixJson62
    let u ← matrix? originalMatrixJson63
    some (Record.mk k l u))=some originalCode16Record14Data
  rw [originalMatrixDecode62,originalMatrixDecode63] <;> rfl

-- code16_recovery.json:recoveries/15
def originalCode16Record15Json : Json := Json.mkObj [
  ("side",.str "a"),("sector",.num ⟨.ofNat 3,0⟩),
  ("row",.num ⟨.ofNat 1,0⟩),("column",.num ⟨.ofNat 1,0⟩),
  ("logical",originalMatrixJson64),("physical",originalMatrixJson65)]
def originalCode16Record15Data : Record := ⟨⟨.a,3,1,1⟩,originalMatrixData64,originalMatrixData65⟩
theorem originalCode16Record15Decode : record? originalCode16Record15Json=some originalCode16Record15Data := by
  change (do
    let k ← some (⟨.a,3,1,1⟩ : Key)
    let l ← matrix? originalMatrixJson64
    let u ← matrix? originalMatrixJson65
    some (Record.mk k l u))=some originalCode16Record15Data
  rw [originalMatrixDecode64,originalMatrixDecode65] <;> rfl

-- code16_recovery.json:recoveries/16
def originalCode16Record16Json : Json := Json.mkObj [
  ("side",.str "b"),("sector",.num ⟨.ofNat 0,0⟩),
  ("row",.num ⟨.ofNat 0,0⟩),("column",.num ⟨.ofNat 0,0⟩),
  ("logical",originalMatrixJson66),("physical",originalMatrixJson67)]
def originalCode16Record16Data : Record := ⟨⟨.b,0,0,0⟩,originalMatrixData66,originalMatrixData67⟩
theorem originalCode16Record16Decode : record? originalCode16Record16Json=some originalCode16Record16Data := by
  change (do
    let k ← some (⟨.b,0,0,0⟩ : Key)
    let l ← matrix? originalMatrixJson66
    let u ← matrix? originalMatrixJson67
    some (Record.mk k l u))=some originalCode16Record16Data
  rw [originalMatrixDecode66,originalMatrixDecode67] <;> rfl

-- code16_recovery.json:recoveries/17
def originalCode16Record17Json : Json := Json.mkObj [
  ("side",.str "b"),("sector",.num ⟨.ofNat 0,0⟩),
  ("row",.num ⟨.ofNat 0,0⟩),("column",.num ⟨.ofNat 1,0⟩),
  ("logical",originalMatrixJson68),("physical",originalMatrixJson69)]
def originalCode16Record17Data : Record := ⟨⟨.b,0,0,1⟩,originalMatrixData68,originalMatrixData69⟩
theorem originalCode16Record17Decode : record? originalCode16Record17Json=some originalCode16Record17Data := by
  change (do
    let k ← some (⟨.b,0,0,1⟩ : Key)
    let l ← matrix? originalMatrixJson68
    let u ← matrix? originalMatrixJson69
    some (Record.mk k l u))=some originalCode16Record17Data
  rw [originalMatrixDecode68,originalMatrixDecode69] <;> rfl

-- code16_recovery.json:recoveries/18
def originalCode16Record18Json : Json := Json.mkObj [
  ("side",.str "b"),("sector",.num ⟨.ofNat 0,0⟩),
  ("row",.num ⟨.ofNat 1,0⟩),("column",.num ⟨.ofNat 0,0⟩),
  ("logical",originalMatrixJson70),("physical",originalMatrixJson71)]
def originalCode16Record18Data : Record := ⟨⟨.b,0,1,0⟩,originalMatrixData70,originalMatrixData71⟩
theorem originalCode16Record18Decode : record? originalCode16Record18Json=some originalCode16Record18Data := by
  change (do
    let k ← some (⟨.b,0,1,0⟩ : Key)
    let l ← matrix? originalMatrixJson70
    let u ← matrix? originalMatrixJson71
    some (Record.mk k l u))=some originalCode16Record18Data
  rw [originalMatrixDecode70,originalMatrixDecode71] <;> rfl

-- code16_recovery.json:recoveries/19
def originalCode16Record19Json : Json := Json.mkObj [
  ("side",.str "b"),("sector",.num ⟨.ofNat 0,0⟩),
  ("row",.num ⟨.ofNat 1,0⟩),("column",.num ⟨.ofNat 1,0⟩),
  ("logical",originalMatrixJson72),("physical",originalMatrixJson73)]
def originalCode16Record19Data : Record := ⟨⟨.b,0,1,1⟩,originalMatrixData72,originalMatrixData73⟩
theorem originalCode16Record19Decode : record? originalCode16Record19Json=some originalCode16Record19Data := by
  change (do
    let k ← some (⟨.b,0,1,1⟩ : Key)
    let l ← matrix? originalMatrixJson72
    let u ← matrix? originalMatrixJson73
    some (Record.mk k l u))=some originalCode16Record19Data
  rw [originalMatrixDecode72,originalMatrixDecode73] <;> rfl

-- code16_recovery.json:recoveries/20
def originalCode16Record20Json : Json := Json.mkObj [
  ("side",.str "b"),("sector",.num ⟨.ofNat 1,0⟩),
  ("row",.num ⟨.ofNat 0,0⟩),("column",.num ⟨.ofNat 0,0⟩),
  ("logical",originalMatrixJson74),("physical",originalMatrixJson75)]
def originalCode16Record20Data : Record := ⟨⟨.b,1,0,0⟩,originalMatrixData74,originalMatrixData75⟩
theorem originalCode16Record20Decode : record? originalCode16Record20Json=some originalCode16Record20Data := by
  change (do
    let k ← some (⟨.b,1,0,0⟩ : Key)
    let l ← matrix? originalMatrixJson74
    let u ← matrix? originalMatrixJson75
    some (Record.mk k l u))=some originalCode16Record20Data
  rw [originalMatrixDecode74,originalMatrixDecode75] <;> rfl

-- code16_recovery.json:recoveries/21
def originalCode16Record21Json : Json := Json.mkObj [
  ("side",.str "b"),("sector",.num ⟨.ofNat 1,0⟩),
  ("row",.num ⟨.ofNat 0,0⟩),("column",.num ⟨.ofNat 1,0⟩),
  ("logical",originalMatrixJson76),("physical",originalMatrixJson77)]
def originalCode16Record21Data : Record := ⟨⟨.b,1,0,1⟩,originalMatrixData76,originalMatrixData77⟩
theorem originalCode16Record21Decode : record? originalCode16Record21Json=some originalCode16Record21Data := by
  change (do
    let k ← some (⟨.b,1,0,1⟩ : Key)
    let l ← matrix? originalMatrixJson76
    let u ← matrix? originalMatrixJson77
    some (Record.mk k l u))=some originalCode16Record21Data
  rw [originalMatrixDecode76,originalMatrixDecode77] <;> rfl

-- code16_recovery.json:recoveries/22
def originalCode16Record22Json : Json := Json.mkObj [
  ("side",.str "b"),("sector",.num ⟨.ofNat 1,0⟩),
  ("row",.num ⟨.ofNat 1,0⟩),("column",.num ⟨.ofNat 0,0⟩),
  ("logical",originalMatrixJson78),("physical",originalMatrixJson79)]
def originalCode16Record22Data : Record := ⟨⟨.b,1,1,0⟩,originalMatrixData78,originalMatrixData79⟩
theorem originalCode16Record22Decode : record? originalCode16Record22Json=some originalCode16Record22Data := by
  change (do
    let k ← some (⟨.b,1,1,0⟩ : Key)
    let l ← matrix? originalMatrixJson78
    let u ← matrix? originalMatrixJson79
    some (Record.mk k l u))=some originalCode16Record22Data
  rw [originalMatrixDecode78,originalMatrixDecode79] <;> rfl

-- code16_recovery.json:recoveries/23
def originalCode16Record23Json : Json := Json.mkObj [
  ("side",.str "b"),("sector",.num ⟨.ofNat 1,0⟩),
  ("row",.num ⟨.ofNat 1,0⟩),("column",.num ⟨.ofNat 1,0⟩),
  ("logical",originalMatrixJson80),("physical",originalMatrixJson81)]
def originalCode16Record23Data : Record := ⟨⟨.b,1,1,1⟩,originalMatrixData80,originalMatrixData81⟩
theorem originalCode16Record23Decode : record? originalCode16Record23Json=some originalCode16Record23Data := by
  change (do
    let k ← some (⟨.b,1,1,1⟩ : Key)
    let l ← matrix? originalMatrixJson80
    let u ← matrix? originalMatrixJson81
    some (Record.mk k l u))=some originalCode16Record23Data
  rw [originalMatrixDecode80,originalMatrixDecode81] <;> rfl

-- code16_recovery.json:recoveries/24
def originalCode16Record24Json : Json := Json.mkObj [
  ("side",.str "b"),("sector",.num ⟨.ofNat 2,0⟩),
  ("row",.num ⟨.ofNat 0,0⟩),("column",.num ⟨.ofNat 0,0⟩),
  ("logical",originalMatrixJson82),("physical",originalMatrixJson83)]
def originalCode16Record24Data : Record := ⟨⟨.b,2,0,0⟩,originalMatrixData82,originalMatrixData83⟩
theorem originalCode16Record24Decode : record? originalCode16Record24Json=some originalCode16Record24Data := by
  change (do
    let k ← some (⟨.b,2,0,0⟩ : Key)
    let l ← matrix? originalMatrixJson82
    let u ← matrix? originalMatrixJson83
    some (Record.mk k l u))=some originalCode16Record24Data
  rw [originalMatrixDecode82,originalMatrixDecode83] <;> rfl

-- code16_recovery.json:recoveries/25
def originalCode16Record25Json : Json := Json.mkObj [
  ("side",.str "b"),("sector",.num ⟨.ofNat 2,0⟩),
  ("row",.num ⟨.ofNat 0,0⟩),("column",.num ⟨.ofNat 1,0⟩),
  ("logical",originalMatrixJson84),("physical",originalMatrixJson85)]
def originalCode16Record25Data : Record := ⟨⟨.b,2,0,1⟩,originalMatrixData84,originalMatrixData85⟩
theorem originalCode16Record25Decode : record? originalCode16Record25Json=some originalCode16Record25Data := by
  change (do
    let k ← some (⟨.b,2,0,1⟩ : Key)
    let l ← matrix? originalMatrixJson84
    let u ← matrix? originalMatrixJson85
    some (Record.mk k l u))=some originalCode16Record25Data
  rw [originalMatrixDecode84,originalMatrixDecode85] <;> rfl

-- code16_recovery.json:recoveries/26
def originalCode16Record26Json : Json := Json.mkObj [
  ("side",.str "b"),("sector",.num ⟨.ofNat 2,0⟩),
  ("row",.num ⟨.ofNat 1,0⟩),("column",.num ⟨.ofNat 0,0⟩),
  ("logical",originalMatrixJson86),("physical",originalMatrixJson87)]
def originalCode16Record26Data : Record := ⟨⟨.b,2,1,0⟩,originalMatrixData86,originalMatrixData87⟩
theorem originalCode16Record26Decode : record? originalCode16Record26Json=some originalCode16Record26Data := by
  change (do
    let k ← some (⟨.b,2,1,0⟩ : Key)
    let l ← matrix? originalMatrixJson86
    let u ← matrix? originalMatrixJson87
    some (Record.mk k l u))=some originalCode16Record26Data
  rw [originalMatrixDecode86,originalMatrixDecode87] <;> rfl

-- code16_recovery.json:recoveries/27
def originalCode16Record27Json : Json := Json.mkObj [
  ("side",.str "b"),("sector",.num ⟨.ofNat 2,0⟩),
  ("row",.num ⟨.ofNat 1,0⟩),("column",.num ⟨.ofNat 1,0⟩),
  ("logical",originalMatrixJson88),("physical",originalMatrixJson89)]
def originalCode16Record27Data : Record := ⟨⟨.b,2,1,1⟩,originalMatrixData88,originalMatrixData89⟩
theorem originalCode16Record27Decode : record? originalCode16Record27Json=some originalCode16Record27Data := by
  change (do
    let k ← some (⟨.b,2,1,1⟩ : Key)
    let l ← matrix? originalMatrixJson88
    let u ← matrix? originalMatrixJson89
    some (Record.mk k l u))=some originalCode16Record27Data
  rw [originalMatrixDecode88,originalMatrixDecode89] <;> rfl

-- code16_recovery.json:recoveries/28
def originalCode16Record28Json : Json := Json.mkObj [
  ("side",.str "b"),("sector",.num ⟨.ofNat 3,0⟩),
  ("row",.num ⟨.ofNat 0,0⟩),("column",.num ⟨.ofNat 0,0⟩),
  ("logical",originalMatrixJson90),("physical",originalMatrixJson91)]
def originalCode16Record28Data : Record := ⟨⟨.b,3,0,0⟩,originalMatrixData90,originalMatrixData91⟩
theorem originalCode16Record28Decode : record? originalCode16Record28Json=some originalCode16Record28Data := by
  change (do
    let k ← some (⟨.b,3,0,0⟩ : Key)
    let l ← matrix? originalMatrixJson90
    let u ← matrix? originalMatrixJson91
    some (Record.mk k l u))=some originalCode16Record28Data
  rw [originalMatrixDecode90,originalMatrixDecode91] <;> rfl

-- code16_recovery.json:recoveries/29
def originalCode16Record29Json : Json := Json.mkObj [
  ("side",.str "b"),("sector",.num ⟨.ofNat 3,0⟩),
  ("row",.num ⟨.ofNat 0,0⟩),("column",.num ⟨.ofNat 1,0⟩),
  ("logical",originalMatrixJson92),("physical",originalMatrixJson93)]
def originalCode16Record29Data : Record := ⟨⟨.b,3,0,1⟩,originalMatrixData92,originalMatrixData93⟩
theorem originalCode16Record29Decode : record? originalCode16Record29Json=some originalCode16Record29Data := by
  change (do
    let k ← some (⟨.b,3,0,1⟩ : Key)
    let l ← matrix? originalMatrixJson92
    let u ← matrix? originalMatrixJson93
    some (Record.mk k l u))=some originalCode16Record29Data
  rw [originalMatrixDecode92,originalMatrixDecode93] <;> rfl

-- code16_recovery.json:recoveries/30
def originalCode16Record30Json : Json := Json.mkObj [
  ("side",.str "b"),("sector",.num ⟨.ofNat 3,0⟩),
  ("row",.num ⟨.ofNat 1,0⟩),("column",.num ⟨.ofNat 0,0⟩),
  ("logical",originalMatrixJson94),("physical",originalMatrixJson95)]
def originalCode16Record30Data : Record := ⟨⟨.b,3,1,0⟩,originalMatrixData94,originalMatrixData95⟩
theorem originalCode16Record30Decode : record? originalCode16Record30Json=some originalCode16Record30Data := by
  change (do
    let k ← some (⟨.b,3,1,0⟩ : Key)
    let l ← matrix? originalMatrixJson94
    let u ← matrix? originalMatrixJson95
    some (Record.mk k l u))=some originalCode16Record30Data
  rw [originalMatrixDecode94,originalMatrixDecode95] <;> rfl

-- code16_recovery.json:recoveries/31
def originalCode16Record31Json : Json := Json.mkObj [
  ("side",.str "b"),("sector",.num ⟨.ofNat 3,0⟩),
  ("row",.num ⟨.ofNat 1,0⟩),("column",.num ⟨.ofNat 1,0⟩),
  ("logical",originalMatrixJson96),("physical",originalMatrixJson97)]
def originalCode16Record31Data : Record := ⟨⟨.b,3,1,1⟩,originalMatrixData96,originalMatrixData97⟩
theorem originalCode16Record31Decode : record? originalCode16Record31Json=some originalCode16Record31Data := by
  change (do
    let k ← some (⟨.b,3,1,1⟩ : Key)
    let l ← matrix? originalMatrixJson96
    let u ← matrix? originalMatrixJson97
    some (Record.mk k l u))=some originalCode16Record31Data
  rw [originalMatrixDecode96,originalMatrixDecode97] <;> rfl

def originalCode16Json : Json := Json.mkObj [
  ("schema_version",.num ⟨.ofNat 1,0⟩),
  ("physical_dimensions",.arr #[(.num ⟨.ofNat 8,0⟩),(.num ⟨.ofNat 8,0⟩)]),
  ("sector_dimensions",Json.arr #[(.arr #[(.num ⟨.ofNat 2,0⟩),(.num ⟨.ofNat 2,0⟩)]),(.arr #[(.num ⟨.ofNat 2,0⟩),(.num ⟨.ofNat 2,0⟩)]),(.arr #[(.num ⟨.ofNat 2,0⟩),(.num ⟨.ofNat 2,0⟩)]),(.arr #[(.num ⟨.ofNat 2,0⟩),(.num ⟨.ofNat 2,0⟩)])]),
  ("encoding",originalMatrixJson33),
  ("recoveries",.arr ([originalCode16Record0Json,originalCode16Record1Json,originalCode16Record2Json,originalCode16Record3Json,originalCode16Record4Json,originalCode16Record5Json,originalCode16Record6Json,originalCode16Record7Json,originalCode16Record8Json,originalCode16Record9Json,originalCode16Record10Json,originalCode16Record11Json,originalCode16Record12Json,originalCode16Record13Json,originalCode16Record14Json,originalCode16Record15Json,originalCode16Record16Json,originalCode16Record17Json,originalCode16Record18Json,originalCode16Record19Json,originalCode16Record20Json,originalCode16Record21Json,originalCode16Record22Json,originalCode16Record23Json,originalCode16Record24Json,originalCode16Record25Json,originalCode16Record26Json,originalCode16Record27Json,originalCode16Record28Json,originalCode16Record29Json,originalCode16Record30Json,originalCode16Record31Json]).toArray)]
def originalCode16Data : Data := ⟨1,(8,8),[(2,2),(2,2),(2,2),(2,2)],originalMatrixData33,[originalCode16Record0Data,originalCode16Record1Data,originalCode16Record2Data,originalCode16Record3Data,originalCode16Record4Data,originalCode16Record5Data,originalCode16Record6Data,originalCode16Record7Data,originalCode16Record8Data,originalCode16Record9Data,originalCode16Record10Data,originalCode16Record11Data,originalCode16Record12Data,originalCode16Record13Data,originalCode16Record14Data,originalCode16Record15Data,originalCode16Record16Data,originalCode16Record17Data,originalCode16Record18Data,originalCode16Record19Data,originalCode16Record20Data,originalCode16Record21Data,originalCode16Record22Data,originalCode16Record23Data,originalCode16Record24Data,originalCode16Record25Data,originalCode16Record26Data,originalCode16Record27Data,originalCode16Record28Data,originalCode16Record29Data,originalCode16Record30Data,originalCode16Record31Data]⟩

theorem originalCode16Decode : decode? originalCode16Json=some originalCode16Data := by
  change (do
    let v ← some (1 : ℕ)
    let dims ← some (8,8)
    let sectors ← some ([(2,2),(2,2),(2,2),(2,2)] : List (ℕ × ℕ))
    let encoding ← matrix? originalMatrixJson33
    let records ← decodeList record? [originalCode16Record0Json,originalCode16Record1Json,originalCode16Record2Json,originalCode16Record3Json,originalCode16Record4Json,originalCode16Record5Json,originalCode16Record6Json,originalCode16Record7Json,originalCode16Record8Json,originalCode16Record9Json,originalCode16Record10Json,originalCode16Record11Json,originalCode16Record12Json,originalCode16Record13Json,originalCode16Record14Json,originalCode16Record15Json,originalCode16Record16Json,originalCode16Record17Json,originalCode16Record18Json,originalCode16Record19Json,originalCode16Record20Json,originalCode16Record21Json,originalCode16Record22Json,originalCode16Record23Json,originalCode16Record24Json,originalCode16Record25Json,originalCode16Record26Json,originalCode16Record27Json,originalCode16Record28Json,originalCode16Record29Json,originalCode16Record30Json,originalCode16Record31Json]
    some (Data.mk v dims sectors encoding records))=some originalCode16Data
  simp only [originalMatrixDecode33,decodeList,originalCode16Record0Decode,
    originalCode16Record1Decode,
    originalCode16Record2Decode,
    originalCode16Record3Decode,
    originalCode16Record4Decode,
    originalCode16Record5Decode,
    originalCode16Record6Decode,
    originalCode16Record7Decode,
    originalCode16Record8Decode,
    originalCode16Record9Decode,
    originalCode16Record10Decode,
    originalCode16Record11Decode,
    originalCode16Record12Decode,
    originalCode16Record13Decode,
    originalCode16Record14Decode,
    originalCode16Record15Decode,
    originalCode16Record16Decode,
    originalCode16Record17Decode,
    originalCode16Record18Decode,
    originalCode16Record19Decode,
    originalCode16Record20Decode,
    originalCode16Record21Decode,
    originalCode16Record22Decode,
    originalCode16Record23Decode,
    originalCode16Record24Decode,
    originalCode16Record25Decode,
    originalCode16Record26Decode,
    originalCode16Record27Decode,
    originalCode16Record28Decode,
    originalCode16Record29Decode,
    originalCode16Record30Decode,
    originalCode16Record31Decode] <;> rfl

theorem originalCode16Denotes : Denotes originalCode16Json originalCode16Data :=
  decode_sound originalCode16Decode

theorem originalCode16Header : headerChecks originalCode16Data := by decide +kernel

theorem originalCode16EncodingIsometry :
    IsEncoding (view originalCode16Data.physicalDimension originalCode16Data.logicalDimension
      originalCode16Data.encoding).value :=
  originalCode16_isometry

end SixBirdsQGGR.Certificate.Recovery


/-! Semantic construction for the original 48 recovery records.
Small pointwise storage bindings are checked; the large matrix products are
returned by accepted Code8/Code16Flat intertwining, never evaluated afresh.
No decoded structure has acquired an assumed target equation. -/
namespace SixBirdsQGGR.Certificate.Recovery
open SixBirdsQGGR.Certificates
open scoped Matrix

/-- Completeness transports a proved actual-complex recovery back to the
unchanged exact Boolean checker. No matrix product is evaluated by this proof. -/
theorem recordCheck_complete {d : Data} {r : Record} (h : RecordCorrect d r) :
    recordCheck d r=true := by
  simp only [recordCheck,Bool.and_eq_true]
  refine ⟨⟨decide_eq_true h.1,?_⟩,?_⟩
  · apply ExactMatrix.equal_complete
    exact h.2.1.trans (intended_value _ _ _).symm
  · apply ExactMatrix.intertwines_complete
    rw [lift_value,h.2.1]
    exact h.2.2

/-- Single sector matrix unit, in the actual two-dimensional matter basis. -/
def unitFamilyExact (sectors g row column : ℕ) : Fin sectors → ExactMatrix 2 2 :=
  fun h i j => if h.val=g ∧ i.val=row ∧ j.val=column
    then ExactScalar.one else ExactScalar.zero

def code8PhysicalExact (O : Fin 2 → ExactMatrix 2 2) : ExactMatrix 6 6 :=
  fun i j =>
    if i.val<2 ∧ j.val<2 then O 0 (Code8.bit i.val) (Code8.bit j.val)
    else if 2 ≤ i.val ∧ 2 ≤ j.val ∧ i.val%2=j.val%2 then
      O 1 (Code8.bit ((i.val-2)/2)) (Code8.bit ((j.val-2)/2)) else ExactScalar.zero

def code8LogicalExact (s : Side) (O : Fin 2 → ExactMatrix 2 2) : ExactMatrix 8 8 :=
  match s with
  | .a => fun i j =>
      if Code8.bit (i.val/4)=Code8.bit (j.val/4) ∧ Code8.bit i.val=Code8.bit j.val
      then O (Code8.bit (i.val/4)) (Code8.bit (i.val/2)) (Code8.bit (j.val/2))
      else ExactScalar.zero
  | .b => fun i j =>
      if Code8.bit (i.val/4)=Code8.bit (j.val/4) ∧
          Code8.bit (i.val/2)=Code8.bit (j.val/2)
      then O (Code8.bit (i.val/4)) (Code8.bit i.val) (Code8.bit j.val)
      else ExactScalar.zero

theorem code8PhysicalExact_value (O : Fin 2 → ExactMatrix 2 2) :
    (code8PhysicalExact O).value=Code8.physicalBlock (fun g => (O g).value) := by
  ext i j
  simp only [code8PhysicalExact,ExactMatrix.value,Code8.physicalBlock]
  split_ifs <;> simp

theorem code8LogicalExact_value_left (O : Fin 2 → ExactMatrix 2 2) :
    (code8LogicalExact .a O).value=Code8.logicalLeft (fun g => (O g).value) := by
  ext i j
  simp only [code8LogicalExact,ExactMatrix.value,Code8.logicalLeft]
  split_ifs <;> simp

theorem code8LogicalExact_value_right (O : Fin 2 → ExactMatrix 2 2) :
    (code8LogicalExact .b O).value=Code8.logicalRight (fun g => (O g).value) := by
  ext i j
  simp only [code8LogicalExact,ExactMatrix.value,Code8.logicalRight]
  split_ifs <;> simp

/-- The actual row-major Kronecker lift is the owned Code8 spectator lift. -/
theorem code8Tensor_left (R : CMatrix (Fin 6) (Fin 6)) :
    tensorLift 6 6 .a R=Code8.liftLeft R := by
  ext i j
  change R (Code8.leftIndex i) (Code8.leftIndex j) *
      (if Code8.rightIndex i=Code8.rightIndex j then 1 else 0) =
    (if Code8.rightIndex i=Code8.rightIndex j then
      R (Code8.leftIndex i) (Code8.leftIndex j) else 0)
  split_ifs <;> simp

theorem code8Tensor_right (R : CMatrix (Fin 6) (Fin 6)) :
    tensorLift 6 6 .b R=Code8.liftRight R := by
  ext i j
  change (if Code8.leftIndex i=Code8.leftIndex j then 1 else 0) *
      R (Code8.rightIndex i) (Code8.rightIndex j) =
    (if Code8.leftIndex i=Code8.leftIndex j then
      R (Code8.rightIndex i) (Code8.rightIndex j) else 0)
  split_ifs <;> simp

def code8PhysicalFor (s : Side) (O : Fin 2 → ExactMatrix 2 2) :
    ExactMatrix (s.dimension 6 6) (s.dimension 6 6) :=
  match s with
  | .a => code8PhysicalExact O
  | .b => code8PhysicalExact O

theorem code8_semantic_intertwines (s : Side) (O : Fin 2 → ExactMatrix 2 2) :
    tensorLift 6 6 s (code8PhysicalFor s O).value * Code8.encoding Code8.edgeCoefficient =
    Code8.encoding Code8.edgeCoefficient * (code8LogicalExact s O).value := by
  cases s <;> dsimp only [code8PhysicalFor]
  · rw [code8PhysicalExact_value,code8Tensor_left,code8LogicalExact_value_left]
    exact Code8.intertwine_left _ _
  · rw [code8PhysicalExact_value,code8Tensor_right,code8LogicalExact_value_right]
    exact Code8.intertwine_right _ _

def code16PhysicalExact (O : Fin 4 → ExactMatrix 2 2) : ExactMatrix 8 8 :=
  fun i j =>
    let x : Fin 4 × Fin 2 := finProdFinEquiv.symm i
    let y : Fin 4 × Fin 2 := finProdFinEquiv.symm j
    if x.1=y.1 then O x.1 x.2 y.2 else ExactScalar.zero

noncomputable def code16PhysicalComplex (O : Fin 4 → CMatrix (Fin 2) (Fin 2)) :
    CMatrix (Fin 8) (Fin 8) :=
  (CopyCode.blockLift O).submatrix
    (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8).symm
    (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8).symm

def code16LogicalExact (s : Side) (O : Fin 4 → ExactMatrix 2 2) : ExactMatrix 16 16 :=
  match s with
  | .a => fun i j =>
      let x := Code16Flat.logicalEquiv.symm i
      let y := Code16Flat.logicalEquiv.symm j
      if x.1=y.1 ∧ x.2.2=y.2.2 then O x.1 x.2.1 y.2.1 else ExactScalar.zero
  | .b => fun i j =>
      let x := Code16Flat.logicalEquiv.symm i
      let y := Code16Flat.logicalEquiv.symm j
      if x.1=y.1 ∧ x.2.1=y.2.1 then O x.1 x.2.2 y.2.2 else ExactScalar.zero

theorem code16PhysicalExact_value (O : Fin 4 → ExactMatrix 2 2) :
    (code16PhysicalExact O).value=code16PhysicalComplex (fun g => (O g).value) := by
  ext i j
  simp only [code16PhysicalExact,code16PhysicalComplex,ExactMatrix.value,
    Matrix.submatrix_apply,CopyCode.blockLift]
  split_ifs <;> simp

theorem code16LogicalExact_value_left (O : Fin 4 → ExactMatrix 2 2) :
    (code16LogicalExact .a O).value=Code16Flat.leftWedge (fun g => (O g).value) := by
  ext i j
  simp only [code16LogicalExact,ExactMatrix.value,Code16Flat.leftWedge,
    Matrix.submatrix_apply,CopyCode.logicalLeft]
  split_ifs <;> simp

theorem code16LogicalExact_value_right (O : Fin 4 → ExactMatrix 2 2) :
    (code16LogicalExact .b O).value=Code16Flat.rightWedge (fun g => (O g).value) := by
  ext i j
  simp only [code16LogicalExact,ExactMatrix.value,Code16Flat.rightWedge,
    Matrix.submatrix_apply,CopyCode.logicalRight]
  split_ifs <;> simp

/-- Both product equivalences are retained; the 8D spectator is not replaced
by a coincidentally equal-size carrier. The cancellation is by equivalence. -/
theorem code16Tensor_left (O : Fin 4 → CMatrix (Fin 2) (Fin 2)) :
    tensorLift 8 8 .a (code16PhysicalComplex O)=Code16Flat.leftPhysical O := by
  ext p q
  obtain ⟨x,rfl⟩ := Code16Flat.physicalEquiv.surjective p
  obtain ⟨y,rfl⟩ := Code16Flat.physicalEquiv.surjective q
  simp [tensorLift,code16PhysicalComplex,Code16Flat.leftPhysical,
    Code16Flat.physicalEquiv,Matrix.kronecker_apply,Matrix.one_apply,
    Equiv.apply_eq_iff_eq]

theorem code16Tensor_right (O : Fin 4 → CMatrix (Fin 2) (Fin 2)) :
    tensorLift 8 8 .b (code16PhysicalComplex O)=Code16Flat.rightPhysical O := by
  ext p q
  obtain ⟨x,rfl⟩ := Code16Flat.physicalEquiv.surjective p
  obtain ⟨y,rfl⟩ := Code16Flat.physicalEquiv.surjective q
  simp [tensorLift,code16PhysicalComplex,Code16Flat.rightPhysical,
    Code16Flat.physicalEquiv,Matrix.kronecker_apply,Matrix.one_apply,
    Equiv.apply_eq_iff_eq]

def code16PhysicalFor (s : Side) (O : Fin 4 → ExactMatrix 2 2) :
    ExactMatrix (s.dimension 8 8) (s.dimension 8 8) :=
  match s with
  | .a => code16PhysicalExact O
  | .b => code16PhysicalExact O

theorem code16_semantic_intertwines (s : Side) (O : Fin 4 → ExactMatrix 2 2) :
    tensorLift 8 8 s (code16PhysicalFor s O).value * Code16Flat.encoding =
    Code16Flat.encoding * (code16LogicalExact s O).value := by
  cases s <;> dsimp only [code16PhysicalFor]
  · rw [code16PhysicalExact_value,code16Tensor_left,code16LogicalExact_value_left]
    exact Code16Flat.intertwine_left _
  · rw [code16PhysicalExact_value,code16Tensor_right,code16LogicalExact_value_right]
    exact Code16Flat.intertwine_right _

theorem originalCode8Encoding_value :
    (view 36 8 originalMatrixData0).value=Code8.encoding Code8.edgeCoefficient := by
  change originalMatrixData0.matrix=_
  rw [originalCode8_matrix,code8EncodingData_eq]

theorem originalCode16Encoding_value :
    (view 64 16 originalMatrixData33).value=Code16Flat.encoding := by
  change originalMatrixData33.matrix=_
  rw [originalCode16_matrix,code16EncodingData_eq]

-- Original Code8, source record 0: a, sector 0, unit (0,0).
theorem originalCode8Record0LogicalBinding :
    view 8 8 originalMatrixData1=code8LogicalExact .a (unitFamilyExact 2 0 0 0) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData1 i j=(code8LogicalExact .a (unitFamilyExact 2 0 0 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record0PhysicalBinding :
    view 6 6 originalMatrixData2=code8PhysicalExact (unitFamilyExact 2 0 0 0) := by
  have h : ∀ (i j : Fin 6),
      view 6 6 originalMatrixData2 i j=(code8PhysicalExact (unitFamilyExact 2 0 0 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record0BasisBinding :
    intended [(2,2),(2,2)] ⟨.a,0,0,0⟩ 8=code8LogicalExact .a (unitFamilyExact 2 0 0 0) := by
  have h : ∀ (i j : Fin 8),
      intended [(2,2),(2,2)] ⟨.a,0,0,0⟩ 8 i j=(code8LogicalExact .a (unitFamilyExact 2 0 0 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record0SemanticCorrect : RecordCorrect originalCode8Data originalCode8Record0Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 8 8 originalMatrixData1).value=logicalUnit [(2,2),(2,2)] ⟨.a,0,0,0⟩ 8
    rw [← intended_value,originalCode8Record0LogicalBinding,originalCode8Record0BasisBinding]
  · change tensorLift 6 6 .a (view 6 6 originalMatrixData2).value *
        (view 36 8 originalMatrixData0).value =
      (view 36 8 originalMatrixData0).value * logicalUnit [(2,2),(2,2)] ⟨.a,0,0,0⟩ 8
    rw [originalCode8Record0PhysicalBinding,originalCode8Encoding_value,
      ← intended_value,originalCode8Record0BasisBinding]
    exact code8_semantic_intertwines .a (unitFamilyExact 2 0 0 0)

theorem originalCode8Record0SemanticChecked : recordCheck originalCode8Data originalCode8Record0Data=true :=
  recordCheck_complete originalCode8Record0SemanticCorrect

-- Original Code8, source record 1: a, sector 0, unit (0,1).
theorem originalCode8Record1LogicalBinding :
    view 8 8 originalMatrixData3=code8LogicalExact .a (unitFamilyExact 2 0 0 1) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData3 i j=(code8LogicalExact .a (unitFamilyExact 2 0 0 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record1PhysicalBinding :
    view 6 6 originalMatrixData4=code8PhysicalExact (unitFamilyExact 2 0 0 1) := by
  have h : ∀ (i j : Fin 6),
      view 6 6 originalMatrixData4 i j=(code8PhysicalExact (unitFamilyExact 2 0 0 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record1BasisBinding :
    intended [(2,2),(2,2)] ⟨.a,0,0,1⟩ 8=code8LogicalExact .a (unitFamilyExact 2 0 0 1) := by
  have h : ∀ (i j : Fin 8),
      intended [(2,2),(2,2)] ⟨.a,0,0,1⟩ 8 i j=(code8LogicalExact .a (unitFamilyExact 2 0 0 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record1SemanticCorrect : RecordCorrect originalCode8Data originalCode8Record1Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 8 8 originalMatrixData3).value=logicalUnit [(2,2),(2,2)] ⟨.a,0,0,1⟩ 8
    rw [← intended_value,originalCode8Record1LogicalBinding,originalCode8Record1BasisBinding]
  · change tensorLift 6 6 .a (view 6 6 originalMatrixData4).value *
        (view 36 8 originalMatrixData0).value =
      (view 36 8 originalMatrixData0).value * logicalUnit [(2,2),(2,2)] ⟨.a,0,0,1⟩ 8
    rw [originalCode8Record1PhysicalBinding,originalCode8Encoding_value,
      ← intended_value,originalCode8Record1BasisBinding]
    exact code8_semantic_intertwines .a (unitFamilyExact 2 0 0 1)

theorem originalCode8Record1SemanticChecked : recordCheck originalCode8Data originalCode8Record1Data=true :=
  recordCheck_complete originalCode8Record1SemanticCorrect

-- Original Code8, source record 2: a, sector 0, unit (1,0).
theorem originalCode8Record2LogicalBinding :
    view 8 8 originalMatrixData5=code8LogicalExact .a (unitFamilyExact 2 0 1 0) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData5 i j=(code8LogicalExact .a (unitFamilyExact 2 0 1 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record2PhysicalBinding :
    view 6 6 originalMatrixData6=code8PhysicalExact (unitFamilyExact 2 0 1 0) := by
  have h : ∀ (i j : Fin 6),
      view 6 6 originalMatrixData6 i j=(code8PhysicalExact (unitFamilyExact 2 0 1 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record2BasisBinding :
    intended [(2,2),(2,2)] ⟨.a,0,1,0⟩ 8=code8LogicalExact .a (unitFamilyExact 2 0 1 0) := by
  have h : ∀ (i j : Fin 8),
      intended [(2,2),(2,2)] ⟨.a,0,1,0⟩ 8 i j=(code8LogicalExact .a (unitFamilyExact 2 0 1 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record2SemanticCorrect : RecordCorrect originalCode8Data originalCode8Record2Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 8 8 originalMatrixData5).value=logicalUnit [(2,2),(2,2)] ⟨.a,0,1,0⟩ 8
    rw [← intended_value,originalCode8Record2LogicalBinding,originalCode8Record2BasisBinding]
  · change tensorLift 6 6 .a (view 6 6 originalMatrixData6).value *
        (view 36 8 originalMatrixData0).value =
      (view 36 8 originalMatrixData0).value * logicalUnit [(2,2),(2,2)] ⟨.a,0,1,0⟩ 8
    rw [originalCode8Record2PhysicalBinding,originalCode8Encoding_value,
      ← intended_value,originalCode8Record2BasisBinding]
    exact code8_semantic_intertwines .a (unitFamilyExact 2 0 1 0)

theorem originalCode8Record2SemanticChecked : recordCheck originalCode8Data originalCode8Record2Data=true :=
  recordCheck_complete originalCode8Record2SemanticCorrect

-- Original Code8, source record 3: a, sector 0, unit (1,1).
theorem originalCode8Record3LogicalBinding :
    view 8 8 originalMatrixData7=code8LogicalExact .a (unitFamilyExact 2 0 1 1) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData7 i j=(code8LogicalExact .a (unitFamilyExact 2 0 1 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record3PhysicalBinding :
    view 6 6 originalMatrixData8=code8PhysicalExact (unitFamilyExact 2 0 1 1) := by
  have h : ∀ (i j : Fin 6),
      view 6 6 originalMatrixData8 i j=(code8PhysicalExact (unitFamilyExact 2 0 1 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record3BasisBinding :
    intended [(2,2),(2,2)] ⟨.a,0,1,1⟩ 8=code8LogicalExact .a (unitFamilyExact 2 0 1 1) := by
  have h : ∀ (i j : Fin 8),
      intended [(2,2),(2,2)] ⟨.a,0,1,1⟩ 8 i j=(code8LogicalExact .a (unitFamilyExact 2 0 1 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record3SemanticCorrect : RecordCorrect originalCode8Data originalCode8Record3Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 8 8 originalMatrixData7).value=logicalUnit [(2,2),(2,2)] ⟨.a,0,1,1⟩ 8
    rw [← intended_value,originalCode8Record3LogicalBinding,originalCode8Record3BasisBinding]
  · change tensorLift 6 6 .a (view 6 6 originalMatrixData8).value *
        (view 36 8 originalMatrixData0).value =
      (view 36 8 originalMatrixData0).value * logicalUnit [(2,2),(2,2)] ⟨.a,0,1,1⟩ 8
    rw [originalCode8Record3PhysicalBinding,originalCode8Encoding_value,
      ← intended_value,originalCode8Record3BasisBinding]
    exact code8_semantic_intertwines .a (unitFamilyExact 2 0 1 1)

theorem originalCode8Record3SemanticChecked : recordCheck originalCode8Data originalCode8Record3Data=true :=
  recordCheck_complete originalCode8Record3SemanticCorrect

-- Original Code8, source record 4: a, sector 1, unit (0,0).
theorem originalCode8Record4LogicalBinding :
    view 8 8 originalMatrixData9=code8LogicalExact .a (unitFamilyExact 2 1 0 0) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData9 i j=(code8LogicalExact .a (unitFamilyExact 2 1 0 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record4PhysicalBinding :
    view 6 6 originalMatrixData10=code8PhysicalExact (unitFamilyExact 2 1 0 0) := by
  have h : ∀ (i j : Fin 6),
      view 6 6 originalMatrixData10 i j=(code8PhysicalExact (unitFamilyExact 2 1 0 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record4BasisBinding :
    intended [(2,2),(2,2)] ⟨.a,1,0,0⟩ 8=code8LogicalExact .a (unitFamilyExact 2 1 0 0) := by
  have h : ∀ (i j : Fin 8),
      intended [(2,2),(2,2)] ⟨.a,1,0,0⟩ 8 i j=(code8LogicalExact .a (unitFamilyExact 2 1 0 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record4SemanticCorrect : RecordCorrect originalCode8Data originalCode8Record4Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 8 8 originalMatrixData9).value=logicalUnit [(2,2),(2,2)] ⟨.a,1,0,0⟩ 8
    rw [← intended_value,originalCode8Record4LogicalBinding,originalCode8Record4BasisBinding]
  · change tensorLift 6 6 .a (view 6 6 originalMatrixData10).value *
        (view 36 8 originalMatrixData0).value =
      (view 36 8 originalMatrixData0).value * logicalUnit [(2,2),(2,2)] ⟨.a,1,0,0⟩ 8
    rw [originalCode8Record4PhysicalBinding,originalCode8Encoding_value,
      ← intended_value,originalCode8Record4BasisBinding]
    exact code8_semantic_intertwines .a (unitFamilyExact 2 1 0 0)

theorem originalCode8Record4SemanticChecked : recordCheck originalCode8Data originalCode8Record4Data=true :=
  recordCheck_complete originalCode8Record4SemanticCorrect

-- Original Code8, source record 5: a, sector 1, unit (0,1).
theorem originalCode8Record5LogicalBinding :
    view 8 8 originalMatrixData11=code8LogicalExact .a (unitFamilyExact 2 1 0 1) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData11 i j=(code8LogicalExact .a (unitFamilyExact 2 1 0 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record5PhysicalBinding :
    view 6 6 originalMatrixData12=code8PhysicalExact (unitFamilyExact 2 1 0 1) := by
  have h : ∀ (i j : Fin 6),
      view 6 6 originalMatrixData12 i j=(code8PhysicalExact (unitFamilyExact 2 1 0 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record5BasisBinding :
    intended [(2,2),(2,2)] ⟨.a,1,0,1⟩ 8=code8LogicalExact .a (unitFamilyExact 2 1 0 1) := by
  have h : ∀ (i j : Fin 8),
      intended [(2,2),(2,2)] ⟨.a,1,0,1⟩ 8 i j=(code8LogicalExact .a (unitFamilyExact 2 1 0 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record5SemanticCorrect : RecordCorrect originalCode8Data originalCode8Record5Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 8 8 originalMatrixData11).value=logicalUnit [(2,2),(2,2)] ⟨.a,1,0,1⟩ 8
    rw [← intended_value,originalCode8Record5LogicalBinding,originalCode8Record5BasisBinding]
  · change tensorLift 6 6 .a (view 6 6 originalMatrixData12).value *
        (view 36 8 originalMatrixData0).value =
      (view 36 8 originalMatrixData0).value * logicalUnit [(2,2),(2,2)] ⟨.a,1,0,1⟩ 8
    rw [originalCode8Record5PhysicalBinding,originalCode8Encoding_value,
      ← intended_value,originalCode8Record5BasisBinding]
    exact code8_semantic_intertwines .a (unitFamilyExact 2 1 0 1)

theorem originalCode8Record5SemanticChecked : recordCheck originalCode8Data originalCode8Record5Data=true :=
  recordCheck_complete originalCode8Record5SemanticCorrect

-- Original Code8, source record 6: a, sector 1, unit (1,0).
theorem originalCode8Record6LogicalBinding :
    view 8 8 originalMatrixData13=code8LogicalExact .a (unitFamilyExact 2 1 1 0) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData13 i j=(code8LogicalExact .a (unitFamilyExact 2 1 1 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record6PhysicalBinding :
    view 6 6 originalMatrixData14=code8PhysicalExact (unitFamilyExact 2 1 1 0) := by
  have h : ∀ (i j : Fin 6),
      view 6 6 originalMatrixData14 i j=(code8PhysicalExact (unitFamilyExact 2 1 1 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record6BasisBinding :
    intended [(2,2),(2,2)] ⟨.a,1,1,0⟩ 8=code8LogicalExact .a (unitFamilyExact 2 1 1 0) := by
  have h : ∀ (i j : Fin 8),
      intended [(2,2),(2,2)] ⟨.a,1,1,0⟩ 8 i j=(code8LogicalExact .a (unitFamilyExact 2 1 1 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record6SemanticCorrect : RecordCorrect originalCode8Data originalCode8Record6Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 8 8 originalMatrixData13).value=logicalUnit [(2,2),(2,2)] ⟨.a,1,1,0⟩ 8
    rw [← intended_value,originalCode8Record6LogicalBinding,originalCode8Record6BasisBinding]
  · change tensorLift 6 6 .a (view 6 6 originalMatrixData14).value *
        (view 36 8 originalMatrixData0).value =
      (view 36 8 originalMatrixData0).value * logicalUnit [(2,2),(2,2)] ⟨.a,1,1,0⟩ 8
    rw [originalCode8Record6PhysicalBinding,originalCode8Encoding_value,
      ← intended_value,originalCode8Record6BasisBinding]
    exact code8_semantic_intertwines .a (unitFamilyExact 2 1 1 0)

theorem originalCode8Record6SemanticChecked : recordCheck originalCode8Data originalCode8Record6Data=true :=
  recordCheck_complete originalCode8Record6SemanticCorrect

-- Original Code8, source record 7: a, sector 1, unit (1,1).
theorem originalCode8Record7LogicalBinding :
    view 8 8 originalMatrixData15=code8LogicalExact .a (unitFamilyExact 2 1 1 1) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData15 i j=(code8LogicalExact .a (unitFamilyExact 2 1 1 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record7PhysicalBinding :
    view 6 6 originalMatrixData16=code8PhysicalExact (unitFamilyExact 2 1 1 1) := by
  have h : ∀ (i j : Fin 6),
      view 6 6 originalMatrixData16 i j=(code8PhysicalExact (unitFamilyExact 2 1 1 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record7BasisBinding :
    intended [(2,2),(2,2)] ⟨.a,1,1,1⟩ 8=code8LogicalExact .a (unitFamilyExact 2 1 1 1) := by
  have h : ∀ (i j : Fin 8),
      intended [(2,2),(2,2)] ⟨.a,1,1,1⟩ 8 i j=(code8LogicalExact .a (unitFamilyExact 2 1 1 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record7SemanticCorrect : RecordCorrect originalCode8Data originalCode8Record7Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 8 8 originalMatrixData15).value=logicalUnit [(2,2),(2,2)] ⟨.a,1,1,1⟩ 8
    rw [← intended_value,originalCode8Record7LogicalBinding,originalCode8Record7BasisBinding]
  · change tensorLift 6 6 .a (view 6 6 originalMatrixData16).value *
        (view 36 8 originalMatrixData0).value =
      (view 36 8 originalMatrixData0).value * logicalUnit [(2,2),(2,2)] ⟨.a,1,1,1⟩ 8
    rw [originalCode8Record7PhysicalBinding,originalCode8Encoding_value,
      ← intended_value,originalCode8Record7BasisBinding]
    exact code8_semantic_intertwines .a (unitFamilyExact 2 1 1 1)

theorem originalCode8Record7SemanticChecked : recordCheck originalCode8Data originalCode8Record7Data=true :=
  recordCheck_complete originalCode8Record7SemanticCorrect

-- Original Code8, source record 8: b, sector 0, unit (0,0).
theorem originalCode8Record8LogicalBinding :
    view 8 8 originalMatrixData17=code8LogicalExact .b (unitFamilyExact 2 0 0 0) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData17 i j=(code8LogicalExact .b (unitFamilyExact 2 0 0 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record8PhysicalBinding :
    view 6 6 originalMatrixData18=code8PhysicalExact (unitFamilyExact 2 0 0 0) := by
  have h : ∀ (i j : Fin 6),
      view 6 6 originalMatrixData18 i j=(code8PhysicalExact (unitFamilyExact 2 0 0 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record8BasisBinding :
    intended [(2,2),(2,2)] ⟨.b,0,0,0⟩ 8=code8LogicalExact .b (unitFamilyExact 2 0 0 0) := by
  have h : ∀ (i j : Fin 8),
      intended [(2,2),(2,2)] ⟨.b,0,0,0⟩ 8 i j=(code8LogicalExact .b (unitFamilyExact 2 0 0 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record8SemanticCorrect : RecordCorrect originalCode8Data originalCode8Record8Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 8 8 originalMatrixData17).value=logicalUnit [(2,2),(2,2)] ⟨.b,0,0,0⟩ 8
    rw [← intended_value,originalCode8Record8LogicalBinding,originalCode8Record8BasisBinding]
  · change tensorLift 6 6 .b (view 6 6 originalMatrixData18).value *
        (view 36 8 originalMatrixData0).value =
      (view 36 8 originalMatrixData0).value * logicalUnit [(2,2),(2,2)] ⟨.b,0,0,0⟩ 8
    rw [originalCode8Record8PhysicalBinding,originalCode8Encoding_value,
      ← intended_value,originalCode8Record8BasisBinding]
    exact code8_semantic_intertwines .b (unitFamilyExact 2 0 0 0)

theorem originalCode8Record8SemanticChecked : recordCheck originalCode8Data originalCode8Record8Data=true :=
  recordCheck_complete originalCode8Record8SemanticCorrect

-- Original Code8, source record 9: b, sector 0, unit (0,1).
theorem originalCode8Record9LogicalBinding :
    view 8 8 originalMatrixData19=code8LogicalExact .b (unitFamilyExact 2 0 0 1) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData19 i j=(code8LogicalExact .b (unitFamilyExact 2 0 0 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record9PhysicalBinding :
    view 6 6 originalMatrixData20=code8PhysicalExact (unitFamilyExact 2 0 0 1) := by
  have h : ∀ (i j : Fin 6),
      view 6 6 originalMatrixData20 i j=(code8PhysicalExact (unitFamilyExact 2 0 0 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record9BasisBinding :
    intended [(2,2),(2,2)] ⟨.b,0,0,1⟩ 8=code8LogicalExact .b (unitFamilyExact 2 0 0 1) := by
  have h : ∀ (i j : Fin 8),
      intended [(2,2),(2,2)] ⟨.b,0,0,1⟩ 8 i j=(code8LogicalExact .b (unitFamilyExact 2 0 0 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record9SemanticCorrect : RecordCorrect originalCode8Data originalCode8Record9Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 8 8 originalMatrixData19).value=logicalUnit [(2,2),(2,2)] ⟨.b,0,0,1⟩ 8
    rw [← intended_value,originalCode8Record9LogicalBinding,originalCode8Record9BasisBinding]
  · change tensorLift 6 6 .b (view 6 6 originalMatrixData20).value *
        (view 36 8 originalMatrixData0).value =
      (view 36 8 originalMatrixData0).value * logicalUnit [(2,2),(2,2)] ⟨.b,0,0,1⟩ 8
    rw [originalCode8Record9PhysicalBinding,originalCode8Encoding_value,
      ← intended_value,originalCode8Record9BasisBinding]
    exact code8_semantic_intertwines .b (unitFamilyExact 2 0 0 1)

theorem originalCode8Record9SemanticChecked : recordCheck originalCode8Data originalCode8Record9Data=true :=
  recordCheck_complete originalCode8Record9SemanticCorrect

-- Original Code8, source record 10: b, sector 0, unit (1,0).
theorem originalCode8Record10LogicalBinding :
    view 8 8 originalMatrixData21=code8LogicalExact .b (unitFamilyExact 2 0 1 0) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData21 i j=(code8LogicalExact .b (unitFamilyExact 2 0 1 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record10PhysicalBinding :
    view 6 6 originalMatrixData22=code8PhysicalExact (unitFamilyExact 2 0 1 0) := by
  have h : ∀ (i j : Fin 6),
      view 6 6 originalMatrixData22 i j=(code8PhysicalExact (unitFamilyExact 2 0 1 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record10BasisBinding :
    intended [(2,2),(2,2)] ⟨.b,0,1,0⟩ 8=code8LogicalExact .b (unitFamilyExact 2 0 1 0) := by
  have h : ∀ (i j : Fin 8),
      intended [(2,2),(2,2)] ⟨.b,0,1,0⟩ 8 i j=(code8LogicalExact .b (unitFamilyExact 2 0 1 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record10SemanticCorrect : RecordCorrect originalCode8Data originalCode8Record10Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 8 8 originalMatrixData21).value=logicalUnit [(2,2),(2,2)] ⟨.b,0,1,0⟩ 8
    rw [← intended_value,originalCode8Record10LogicalBinding,originalCode8Record10BasisBinding]
  · change tensorLift 6 6 .b (view 6 6 originalMatrixData22).value *
        (view 36 8 originalMatrixData0).value =
      (view 36 8 originalMatrixData0).value * logicalUnit [(2,2),(2,2)] ⟨.b,0,1,0⟩ 8
    rw [originalCode8Record10PhysicalBinding,originalCode8Encoding_value,
      ← intended_value,originalCode8Record10BasisBinding]
    exact code8_semantic_intertwines .b (unitFamilyExact 2 0 1 0)

theorem originalCode8Record10SemanticChecked : recordCheck originalCode8Data originalCode8Record10Data=true :=
  recordCheck_complete originalCode8Record10SemanticCorrect

-- Original Code8, source record 11: b, sector 0, unit (1,1).
theorem originalCode8Record11LogicalBinding :
    view 8 8 originalMatrixData23=code8LogicalExact .b (unitFamilyExact 2 0 1 1) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData23 i j=(code8LogicalExact .b (unitFamilyExact 2 0 1 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record11PhysicalBinding :
    view 6 6 originalMatrixData24=code8PhysicalExact (unitFamilyExact 2 0 1 1) := by
  have h : ∀ (i j : Fin 6),
      view 6 6 originalMatrixData24 i j=(code8PhysicalExact (unitFamilyExact 2 0 1 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record11BasisBinding :
    intended [(2,2),(2,2)] ⟨.b,0,1,1⟩ 8=code8LogicalExact .b (unitFamilyExact 2 0 1 1) := by
  have h : ∀ (i j : Fin 8),
      intended [(2,2),(2,2)] ⟨.b,0,1,1⟩ 8 i j=(code8LogicalExact .b (unitFamilyExact 2 0 1 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record11SemanticCorrect : RecordCorrect originalCode8Data originalCode8Record11Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 8 8 originalMatrixData23).value=logicalUnit [(2,2),(2,2)] ⟨.b,0,1,1⟩ 8
    rw [← intended_value,originalCode8Record11LogicalBinding,originalCode8Record11BasisBinding]
  · change tensorLift 6 6 .b (view 6 6 originalMatrixData24).value *
        (view 36 8 originalMatrixData0).value =
      (view 36 8 originalMatrixData0).value * logicalUnit [(2,2),(2,2)] ⟨.b,0,1,1⟩ 8
    rw [originalCode8Record11PhysicalBinding,originalCode8Encoding_value,
      ← intended_value,originalCode8Record11BasisBinding]
    exact code8_semantic_intertwines .b (unitFamilyExact 2 0 1 1)

theorem originalCode8Record11SemanticChecked : recordCheck originalCode8Data originalCode8Record11Data=true :=
  recordCheck_complete originalCode8Record11SemanticCorrect

-- Original Code8, source record 12: b, sector 1, unit (0,0).
theorem originalCode8Record12LogicalBinding :
    view 8 8 originalMatrixData25=code8LogicalExact .b (unitFamilyExact 2 1 0 0) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData25 i j=(code8LogicalExact .b (unitFamilyExact 2 1 0 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record12PhysicalBinding :
    view 6 6 originalMatrixData26=code8PhysicalExact (unitFamilyExact 2 1 0 0) := by
  have h : ∀ (i j : Fin 6),
      view 6 6 originalMatrixData26 i j=(code8PhysicalExact (unitFamilyExact 2 1 0 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record12BasisBinding :
    intended [(2,2),(2,2)] ⟨.b,1,0,0⟩ 8=code8LogicalExact .b (unitFamilyExact 2 1 0 0) := by
  have h : ∀ (i j : Fin 8),
      intended [(2,2),(2,2)] ⟨.b,1,0,0⟩ 8 i j=(code8LogicalExact .b (unitFamilyExact 2 1 0 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record12SemanticCorrect : RecordCorrect originalCode8Data originalCode8Record12Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 8 8 originalMatrixData25).value=logicalUnit [(2,2),(2,2)] ⟨.b,1,0,0⟩ 8
    rw [← intended_value,originalCode8Record12LogicalBinding,originalCode8Record12BasisBinding]
  · change tensorLift 6 6 .b (view 6 6 originalMatrixData26).value *
        (view 36 8 originalMatrixData0).value =
      (view 36 8 originalMatrixData0).value * logicalUnit [(2,2),(2,2)] ⟨.b,1,0,0⟩ 8
    rw [originalCode8Record12PhysicalBinding,originalCode8Encoding_value,
      ← intended_value,originalCode8Record12BasisBinding]
    exact code8_semantic_intertwines .b (unitFamilyExact 2 1 0 0)

theorem originalCode8Record12SemanticChecked : recordCheck originalCode8Data originalCode8Record12Data=true :=
  recordCheck_complete originalCode8Record12SemanticCorrect

-- Original Code8, source record 13: b, sector 1, unit (0,1).
theorem originalCode8Record13LogicalBinding :
    view 8 8 originalMatrixData27=code8LogicalExact .b (unitFamilyExact 2 1 0 1) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData27 i j=(code8LogicalExact .b (unitFamilyExact 2 1 0 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record13PhysicalBinding :
    view 6 6 originalMatrixData28=code8PhysicalExact (unitFamilyExact 2 1 0 1) := by
  have h : ∀ (i j : Fin 6),
      view 6 6 originalMatrixData28 i j=(code8PhysicalExact (unitFamilyExact 2 1 0 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record13BasisBinding :
    intended [(2,2),(2,2)] ⟨.b,1,0,1⟩ 8=code8LogicalExact .b (unitFamilyExact 2 1 0 1) := by
  have h : ∀ (i j : Fin 8),
      intended [(2,2),(2,2)] ⟨.b,1,0,1⟩ 8 i j=(code8LogicalExact .b (unitFamilyExact 2 1 0 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record13SemanticCorrect : RecordCorrect originalCode8Data originalCode8Record13Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 8 8 originalMatrixData27).value=logicalUnit [(2,2),(2,2)] ⟨.b,1,0,1⟩ 8
    rw [← intended_value,originalCode8Record13LogicalBinding,originalCode8Record13BasisBinding]
  · change tensorLift 6 6 .b (view 6 6 originalMatrixData28).value *
        (view 36 8 originalMatrixData0).value =
      (view 36 8 originalMatrixData0).value * logicalUnit [(2,2),(2,2)] ⟨.b,1,0,1⟩ 8
    rw [originalCode8Record13PhysicalBinding,originalCode8Encoding_value,
      ← intended_value,originalCode8Record13BasisBinding]
    exact code8_semantic_intertwines .b (unitFamilyExact 2 1 0 1)

theorem originalCode8Record13SemanticChecked : recordCheck originalCode8Data originalCode8Record13Data=true :=
  recordCheck_complete originalCode8Record13SemanticCorrect

-- Original Code8, source record 14: b, sector 1, unit (1,0).
theorem originalCode8Record14LogicalBinding :
    view 8 8 originalMatrixData29=code8LogicalExact .b (unitFamilyExact 2 1 1 0) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData29 i j=(code8LogicalExact .b (unitFamilyExact 2 1 1 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record14PhysicalBinding :
    view 6 6 originalMatrixData30=code8PhysicalExact (unitFamilyExact 2 1 1 0) := by
  have h : ∀ (i j : Fin 6),
      view 6 6 originalMatrixData30 i j=(code8PhysicalExact (unitFamilyExact 2 1 1 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record14BasisBinding :
    intended [(2,2),(2,2)] ⟨.b,1,1,0⟩ 8=code8LogicalExact .b (unitFamilyExact 2 1 1 0) := by
  have h : ∀ (i j : Fin 8),
      intended [(2,2),(2,2)] ⟨.b,1,1,0⟩ 8 i j=(code8LogicalExact .b (unitFamilyExact 2 1 1 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record14SemanticCorrect : RecordCorrect originalCode8Data originalCode8Record14Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 8 8 originalMatrixData29).value=logicalUnit [(2,2),(2,2)] ⟨.b,1,1,0⟩ 8
    rw [← intended_value,originalCode8Record14LogicalBinding,originalCode8Record14BasisBinding]
  · change tensorLift 6 6 .b (view 6 6 originalMatrixData30).value *
        (view 36 8 originalMatrixData0).value =
      (view 36 8 originalMatrixData0).value * logicalUnit [(2,2),(2,2)] ⟨.b,1,1,0⟩ 8
    rw [originalCode8Record14PhysicalBinding,originalCode8Encoding_value,
      ← intended_value,originalCode8Record14BasisBinding]
    exact code8_semantic_intertwines .b (unitFamilyExact 2 1 1 0)

theorem originalCode8Record14SemanticChecked : recordCheck originalCode8Data originalCode8Record14Data=true :=
  recordCheck_complete originalCode8Record14SemanticCorrect

-- Original Code8, source record 15: b, sector 1, unit (1,1).
theorem originalCode8Record15LogicalBinding :
    view 8 8 originalMatrixData31=code8LogicalExact .b (unitFamilyExact 2 1 1 1) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData31 i j=(code8LogicalExact .b (unitFamilyExact 2 1 1 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record15PhysicalBinding :
    view 6 6 originalMatrixData32=code8PhysicalExact (unitFamilyExact 2 1 1 1) := by
  have h : ∀ (i j : Fin 6),
      view 6 6 originalMatrixData32 i j=(code8PhysicalExact (unitFamilyExact 2 1 1 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record15BasisBinding :
    intended [(2,2),(2,2)] ⟨.b,1,1,1⟩ 8=code8LogicalExact .b (unitFamilyExact 2 1 1 1) := by
  have h : ∀ (i j : Fin 8),
      intended [(2,2),(2,2)] ⟨.b,1,1,1⟩ 8 i j=(code8LogicalExact .b (unitFamilyExact 2 1 1 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode8Record15SemanticCorrect : RecordCorrect originalCode8Data originalCode8Record15Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 8 8 originalMatrixData31).value=logicalUnit [(2,2),(2,2)] ⟨.b,1,1,1⟩ 8
    rw [← intended_value,originalCode8Record15LogicalBinding,originalCode8Record15BasisBinding]
  · change tensorLift 6 6 .b (view 6 6 originalMatrixData32).value *
        (view 36 8 originalMatrixData0).value =
      (view 36 8 originalMatrixData0).value * logicalUnit [(2,2),(2,2)] ⟨.b,1,1,1⟩ 8
    rw [originalCode8Record15PhysicalBinding,originalCode8Encoding_value,
      ← intended_value,originalCode8Record15BasisBinding]
    exact code8_semantic_intertwines .b (unitFamilyExact 2 1 1 1)

theorem originalCode8Record15SemanticChecked : recordCheck originalCode8Data originalCode8Record15Data=true :=
  recordCheck_complete originalCode8Record15SemanticCorrect

theorem originalCode8SemanticChecked : check originalCode8Data=true := by
  simp only [check,Bool.and_eq_true]
  refine ⟨⟨decide_eq_true originalCode8Header,
    ExactMatrix.isometry_complete originalCode8EncodingIsometry⟩,?_⟩
  change [originalCode8Record0Data,originalCode8Record1Data,originalCode8Record2Data,originalCode8Record3Data,originalCode8Record4Data,originalCode8Record5Data,originalCode8Record6Data,originalCode8Record7Data,originalCode8Record8Data,originalCode8Record9Data,originalCode8Record10Data,originalCode8Record11Data,originalCode8Record12Data,originalCode8Record13Data,originalCode8Record14Data,originalCode8Record15Data].all (recordCheck originalCode8Data)=true
  simp only [List.all_cons,List.all_nil,originalCode8Record0SemanticChecked,
    originalCode8Record1SemanticChecked,
    originalCode8Record2SemanticChecked,
    originalCode8Record3SemanticChecked,
    originalCode8Record4SemanticChecked,
    originalCode8Record5SemanticChecked,
    originalCode8Record6SemanticChecked,
    originalCode8Record7SemanticChecked,
    originalCode8Record8SemanticChecked,
    originalCode8Record9SemanticChecked,
    originalCode8Record10SemanticChecked,
    originalCode8Record11SemanticChecked,
    originalCode8Record12SemanticChecked,
    originalCode8Record13SemanticChecked,
    originalCode8Record14SemanticChecked,
    originalCode8Record15SemanticChecked] <;> rfl

theorem originalCode8SemanticAccepted : accepts originalCode8Json=true := by
  simp only [accepts,originalCode8Decode]
  exact originalCode8SemanticChecked

theorem originalCode8SemanticCorrect : Correct originalCode8Data :=
  check_sound originalCode8SemanticChecked

theorem originalCode8SemanticSource : Denotes originalCode8Json originalCode8Data ∧
    Correct originalCode8Data := ⟨originalCode8Denotes,originalCode8SemanticCorrect⟩

theorem originalCode8SemanticCovers (k : Key)
    (hk : k∈expectedKeys originalCode8Data.sectors) :
    ∃ r∈originalCode8Data.records,r.key=k ∧ RecordCorrect originalCode8Data r :=
  originalCode8SemanticCorrect.covers hk

-- Original Code16, source record 0: a, sector 0, unit (0,0).
theorem originalCode16Record0LogicalBinding :
    view 16 16 originalMatrixData34=code16LogicalExact .a (unitFamilyExact 4 0 0 0) := by
  have h : ∀ (i j : Fin 16),
      view 16 16 originalMatrixData34 i j=(code16LogicalExact .a (unitFamilyExact 4 0 0 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record0PhysicalBinding :
    view 8 8 originalMatrixData35=code16PhysicalExact (unitFamilyExact 4 0 0 0) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData35 i j=(code16PhysicalExact (unitFamilyExact 4 0 0 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record0BasisBinding :
    intended [(2,2),(2,2),(2,2),(2,2)] ⟨.a,0,0,0⟩ 16=code16LogicalExact .a (unitFamilyExact 4 0 0 0) := by
  have h : ∀ (i j : Fin 16),
      intended [(2,2),(2,2),(2,2),(2,2)] ⟨.a,0,0,0⟩ 16 i j=(code16LogicalExact .a (unitFamilyExact 4 0 0 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record0SemanticCorrect : RecordCorrect originalCode16Data originalCode16Record0Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 16 16 originalMatrixData34).value=logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.a,0,0,0⟩ 16
    rw [← intended_value,originalCode16Record0LogicalBinding,originalCode16Record0BasisBinding]
  · change tensorLift 8 8 .a (view 8 8 originalMatrixData35).value *
        (view 64 16 originalMatrixData33).value =
      (view 64 16 originalMatrixData33).value * logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.a,0,0,0⟩ 16
    rw [originalCode16Record0PhysicalBinding,originalCode16Encoding_value,
      ← intended_value,originalCode16Record0BasisBinding]
    exact code16_semantic_intertwines .a (unitFamilyExact 4 0 0 0)

theorem originalCode16Record0SemanticChecked : recordCheck originalCode16Data originalCode16Record0Data=true :=
  recordCheck_complete originalCode16Record0SemanticCorrect

-- Original Code16, source record 1: a, sector 0, unit (0,1).
theorem originalCode16Record1LogicalBinding :
    view 16 16 originalMatrixData36=code16LogicalExact .a (unitFamilyExact 4 0 0 1) := by
  have h : ∀ (i j : Fin 16),
      view 16 16 originalMatrixData36 i j=(code16LogicalExact .a (unitFamilyExact 4 0 0 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record1PhysicalBinding :
    view 8 8 originalMatrixData37=code16PhysicalExact (unitFamilyExact 4 0 0 1) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData37 i j=(code16PhysicalExact (unitFamilyExact 4 0 0 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record1BasisBinding :
    intended [(2,2),(2,2),(2,2),(2,2)] ⟨.a,0,0,1⟩ 16=code16LogicalExact .a (unitFamilyExact 4 0 0 1) := by
  have h : ∀ (i j : Fin 16),
      intended [(2,2),(2,2),(2,2),(2,2)] ⟨.a,0,0,1⟩ 16 i j=(code16LogicalExact .a (unitFamilyExact 4 0 0 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record1SemanticCorrect : RecordCorrect originalCode16Data originalCode16Record1Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 16 16 originalMatrixData36).value=logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.a,0,0,1⟩ 16
    rw [← intended_value,originalCode16Record1LogicalBinding,originalCode16Record1BasisBinding]
  · change tensorLift 8 8 .a (view 8 8 originalMatrixData37).value *
        (view 64 16 originalMatrixData33).value =
      (view 64 16 originalMatrixData33).value * logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.a,0,0,1⟩ 16
    rw [originalCode16Record1PhysicalBinding,originalCode16Encoding_value,
      ← intended_value,originalCode16Record1BasisBinding]
    exact code16_semantic_intertwines .a (unitFamilyExact 4 0 0 1)

theorem originalCode16Record1SemanticChecked : recordCheck originalCode16Data originalCode16Record1Data=true :=
  recordCheck_complete originalCode16Record1SemanticCorrect

-- Original Code16, source record 2: a, sector 0, unit (1,0).
theorem originalCode16Record2LogicalBinding :
    view 16 16 originalMatrixData38=code16LogicalExact .a (unitFamilyExact 4 0 1 0) := by
  have h : ∀ (i j : Fin 16),
      view 16 16 originalMatrixData38 i j=(code16LogicalExact .a (unitFamilyExact 4 0 1 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record2PhysicalBinding :
    view 8 8 originalMatrixData39=code16PhysicalExact (unitFamilyExact 4 0 1 0) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData39 i j=(code16PhysicalExact (unitFamilyExact 4 0 1 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record2BasisBinding :
    intended [(2,2),(2,2),(2,2),(2,2)] ⟨.a,0,1,0⟩ 16=code16LogicalExact .a (unitFamilyExact 4 0 1 0) := by
  have h : ∀ (i j : Fin 16),
      intended [(2,2),(2,2),(2,2),(2,2)] ⟨.a,0,1,0⟩ 16 i j=(code16LogicalExact .a (unitFamilyExact 4 0 1 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record2SemanticCorrect : RecordCorrect originalCode16Data originalCode16Record2Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 16 16 originalMatrixData38).value=logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.a,0,1,0⟩ 16
    rw [← intended_value,originalCode16Record2LogicalBinding,originalCode16Record2BasisBinding]
  · change tensorLift 8 8 .a (view 8 8 originalMatrixData39).value *
        (view 64 16 originalMatrixData33).value =
      (view 64 16 originalMatrixData33).value * logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.a,0,1,0⟩ 16
    rw [originalCode16Record2PhysicalBinding,originalCode16Encoding_value,
      ← intended_value,originalCode16Record2BasisBinding]
    exact code16_semantic_intertwines .a (unitFamilyExact 4 0 1 0)

theorem originalCode16Record2SemanticChecked : recordCheck originalCode16Data originalCode16Record2Data=true :=
  recordCheck_complete originalCode16Record2SemanticCorrect

-- Original Code16, source record 3: a, sector 0, unit (1,1).
theorem originalCode16Record3LogicalBinding :
    view 16 16 originalMatrixData40=code16LogicalExact .a (unitFamilyExact 4 0 1 1) := by
  have h : ∀ (i j : Fin 16),
      view 16 16 originalMatrixData40 i j=(code16LogicalExact .a (unitFamilyExact 4 0 1 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record3PhysicalBinding :
    view 8 8 originalMatrixData41=code16PhysicalExact (unitFamilyExact 4 0 1 1) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData41 i j=(code16PhysicalExact (unitFamilyExact 4 0 1 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record3BasisBinding :
    intended [(2,2),(2,2),(2,2),(2,2)] ⟨.a,0,1,1⟩ 16=code16LogicalExact .a (unitFamilyExact 4 0 1 1) := by
  have h : ∀ (i j : Fin 16),
      intended [(2,2),(2,2),(2,2),(2,2)] ⟨.a,0,1,1⟩ 16 i j=(code16LogicalExact .a (unitFamilyExact 4 0 1 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record3SemanticCorrect : RecordCorrect originalCode16Data originalCode16Record3Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 16 16 originalMatrixData40).value=logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.a,0,1,1⟩ 16
    rw [← intended_value,originalCode16Record3LogicalBinding,originalCode16Record3BasisBinding]
  · change tensorLift 8 8 .a (view 8 8 originalMatrixData41).value *
        (view 64 16 originalMatrixData33).value =
      (view 64 16 originalMatrixData33).value * logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.a,0,1,1⟩ 16
    rw [originalCode16Record3PhysicalBinding,originalCode16Encoding_value,
      ← intended_value,originalCode16Record3BasisBinding]
    exact code16_semantic_intertwines .a (unitFamilyExact 4 0 1 1)

theorem originalCode16Record3SemanticChecked : recordCheck originalCode16Data originalCode16Record3Data=true :=
  recordCheck_complete originalCode16Record3SemanticCorrect

-- Original Code16, source record 4: a, sector 1, unit (0,0).
theorem originalCode16Record4LogicalBinding :
    view 16 16 originalMatrixData42=code16LogicalExact .a (unitFamilyExact 4 1 0 0) := by
  have h : ∀ (i j : Fin 16),
      view 16 16 originalMatrixData42 i j=(code16LogicalExact .a (unitFamilyExact 4 1 0 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record4PhysicalBinding :
    view 8 8 originalMatrixData43=code16PhysicalExact (unitFamilyExact 4 1 0 0) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData43 i j=(code16PhysicalExact (unitFamilyExact 4 1 0 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record4BasisBinding :
    intended [(2,2),(2,2),(2,2),(2,2)] ⟨.a,1,0,0⟩ 16=code16LogicalExact .a (unitFamilyExact 4 1 0 0) := by
  have h : ∀ (i j : Fin 16),
      intended [(2,2),(2,2),(2,2),(2,2)] ⟨.a,1,0,0⟩ 16 i j=(code16LogicalExact .a (unitFamilyExact 4 1 0 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record4SemanticCorrect : RecordCorrect originalCode16Data originalCode16Record4Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 16 16 originalMatrixData42).value=logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.a,1,0,0⟩ 16
    rw [← intended_value,originalCode16Record4LogicalBinding,originalCode16Record4BasisBinding]
  · change tensorLift 8 8 .a (view 8 8 originalMatrixData43).value *
        (view 64 16 originalMatrixData33).value =
      (view 64 16 originalMatrixData33).value * logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.a,1,0,0⟩ 16
    rw [originalCode16Record4PhysicalBinding,originalCode16Encoding_value,
      ← intended_value,originalCode16Record4BasisBinding]
    exact code16_semantic_intertwines .a (unitFamilyExact 4 1 0 0)

theorem originalCode16Record4SemanticChecked : recordCheck originalCode16Data originalCode16Record4Data=true :=
  recordCheck_complete originalCode16Record4SemanticCorrect

-- Original Code16, source record 5: a, sector 1, unit (0,1).
theorem originalCode16Record5LogicalBinding :
    view 16 16 originalMatrixData44=code16LogicalExact .a (unitFamilyExact 4 1 0 1) := by
  have h : ∀ (i j : Fin 16),
      view 16 16 originalMatrixData44 i j=(code16LogicalExact .a (unitFamilyExact 4 1 0 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record5PhysicalBinding :
    view 8 8 originalMatrixData45=code16PhysicalExact (unitFamilyExact 4 1 0 1) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData45 i j=(code16PhysicalExact (unitFamilyExact 4 1 0 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record5BasisBinding :
    intended [(2,2),(2,2),(2,2),(2,2)] ⟨.a,1,0,1⟩ 16=code16LogicalExact .a (unitFamilyExact 4 1 0 1) := by
  have h : ∀ (i j : Fin 16),
      intended [(2,2),(2,2),(2,2),(2,2)] ⟨.a,1,0,1⟩ 16 i j=(code16LogicalExact .a (unitFamilyExact 4 1 0 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record5SemanticCorrect : RecordCorrect originalCode16Data originalCode16Record5Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 16 16 originalMatrixData44).value=logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.a,1,0,1⟩ 16
    rw [← intended_value,originalCode16Record5LogicalBinding,originalCode16Record5BasisBinding]
  · change tensorLift 8 8 .a (view 8 8 originalMatrixData45).value *
        (view 64 16 originalMatrixData33).value =
      (view 64 16 originalMatrixData33).value * logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.a,1,0,1⟩ 16
    rw [originalCode16Record5PhysicalBinding,originalCode16Encoding_value,
      ← intended_value,originalCode16Record5BasisBinding]
    exact code16_semantic_intertwines .a (unitFamilyExact 4 1 0 1)

theorem originalCode16Record5SemanticChecked : recordCheck originalCode16Data originalCode16Record5Data=true :=
  recordCheck_complete originalCode16Record5SemanticCorrect

-- Original Code16, source record 6: a, sector 1, unit (1,0).
theorem originalCode16Record6LogicalBinding :
    view 16 16 originalMatrixData46=code16LogicalExact .a (unitFamilyExact 4 1 1 0) := by
  have h : ∀ (i j : Fin 16),
      view 16 16 originalMatrixData46 i j=(code16LogicalExact .a (unitFamilyExact 4 1 1 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record6PhysicalBinding :
    view 8 8 originalMatrixData47=code16PhysicalExact (unitFamilyExact 4 1 1 0) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData47 i j=(code16PhysicalExact (unitFamilyExact 4 1 1 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record6BasisBinding :
    intended [(2,2),(2,2),(2,2),(2,2)] ⟨.a,1,1,0⟩ 16=code16LogicalExact .a (unitFamilyExact 4 1 1 0) := by
  have h : ∀ (i j : Fin 16),
      intended [(2,2),(2,2),(2,2),(2,2)] ⟨.a,1,1,0⟩ 16 i j=(code16LogicalExact .a (unitFamilyExact 4 1 1 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record6SemanticCorrect : RecordCorrect originalCode16Data originalCode16Record6Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 16 16 originalMatrixData46).value=logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.a,1,1,0⟩ 16
    rw [← intended_value,originalCode16Record6LogicalBinding,originalCode16Record6BasisBinding]
  · change tensorLift 8 8 .a (view 8 8 originalMatrixData47).value *
        (view 64 16 originalMatrixData33).value =
      (view 64 16 originalMatrixData33).value * logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.a,1,1,0⟩ 16
    rw [originalCode16Record6PhysicalBinding,originalCode16Encoding_value,
      ← intended_value,originalCode16Record6BasisBinding]
    exact code16_semantic_intertwines .a (unitFamilyExact 4 1 1 0)

theorem originalCode16Record6SemanticChecked : recordCheck originalCode16Data originalCode16Record6Data=true :=
  recordCheck_complete originalCode16Record6SemanticCorrect

-- Original Code16, source record 7: a, sector 1, unit (1,1).
theorem originalCode16Record7LogicalBinding :
    view 16 16 originalMatrixData48=code16LogicalExact .a (unitFamilyExact 4 1 1 1) := by
  have h : ∀ (i j : Fin 16),
      view 16 16 originalMatrixData48 i j=(code16LogicalExact .a (unitFamilyExact 4 1 1 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record7PhysicalBinding :
    view 8 8 originalMatrixData49=code16PhysicalExact (unitFamilyExact 4 1 1 1) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData49 i j=(code16PhysicalExact (unitFamilyExact 4 1 1 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record7BasisBinding :
    intended [(2,2),(2,2),(2,2),(2,2)] ⟨.a,1,1,1⟩ 16=code16LogicalExact .a (unitFamilyExact 4 1 1 1) := by
  have h : ∀ (i j : Fin 16),
      intended [(2,2),(2,2),(2,2),(2,2)] ⟨.a,1,1,1⟩ 16 i j=(code16LogicalExact .a (unitFamilyExact 4 1 1 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record7SemanticCorrect : RecordCorrect originalCode16Data originalCode16Record7Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 16 16 originalMatrixData48).value=logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.a,1,1,1⟩ 16
    rw [← intended_value,originalCode16Record7LogicalBinding,originalCode16Record7BasisBinding]
  · change tensorLift 8 8 .a (view 8 8 originalMatrixData49).value *
        (view 64 16 originalMatrixData33).value =
      (view 64 16 originalMatrixData33).value * logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.a,1,1,1⟩ 16
    rw [originalCode16Record7PhysicalBinding,originalCode16Encoding_value,
      ← intended_value,originalCode16Record7BasisBinding]
    exact code16_semantic_intertwines .a (unitFamilyExact 4 1 1 1)

theorem originalCode16Record7SemanticChecked : recordCheck originalCode16Data originalCode16Record7Data=true :=
  recordCheck_complete originalCode16Record7SemanticCorrect

-- Original Code16, source record 8: a, sector 2, unit (0,0).
theorem originalCode16Record8LogicalBinding :
    view 16 16 originalMatrixData50=code16LogicalExact .a (unitFamilyExact 4 2 0 0) := by
  have h : ∀ (i j : Fin 16),
      view 16 16 originalMatrixData50 i j=(code16LogicalExact .a (unitFamilyExact 4 2 0 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record8PhysicalBinding :
    view 8 8 originalMatrixData51=code16PhysicalExact (unitFamilyExact 4 2 0 0) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData51 i j=(code16PhysicalExact (unitFamilyExact 4 2 0 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record8BasisBinding :
    intended [(2,2),(2,2),(2,2),(2,2)] ⟨.a,2,0,0⟩ 16=code16LogicalExact .a (unitFamilyExact 4 2 0 0) := by
  have h : ∀ (i j : Fin 16),
      intended [(2,2),(2,2),(2,2),(2,2)] ⟨.a,2,0,0⟩ 16 i j=(code16LogicalExact .a (unitFamilyExact 4 2 0 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record8SemanticCorrect : RecordCorrect originalCode16Data originalCode16Record8Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 16 16 originalMatrixData50).value=logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.a,2,0,0⟩ 16
    rw [← intended_value,originalCode16Record8LogicalBinding,originalCode16Record8BasisBinding]
  · change tensorLift 8 8 .a (view 8 8 originalMatrixData51).value *
        (view 64 16 originalMatrixData33).value =
      (view 64 16 originalMatrixData33).value * logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.a,2,0,0⟩ 16
    rw [originalCode16Record8PhysicalBinding,originalCode16Encoding_value,
      ← intended_value,originalCode16Record8BasisBinding]
    exact code16_semantic_intertwines .a (unitFamilyExact 4 2 0 0)

theorem originalCode16Record8SemanticChecked : recordCheck originalCode16Data originalCode16Record8Data=true :=
  recordCheck_complete originalCode16Record8SemanticCorrect

-- Original Code16, source record 9: a, sector 2, unit (0,1).
theorem originalCode16Record9LogicalBinding :
    view 16 16 originalMatrixData52=code16LogicalExact .a (unitFamilyExact 4 2 0 1) := by
  have h : ∀ (i j : Fin 16),
      view 16 16 originalMatrixData52 i j=(code16LogicalExact .a (unitFamilyExact 4 2 0 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record9PhysicalBinding :
    view 8 8 originalMatrixData53=code16PhysicalExact (unitFamilyExact 4 2 0 1) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData53 i j=(code16PhysicalExact (unitFamilyExact 4 2 0 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record9BasisBinding :
    intended [(2,2),(2,2),(2,2),(2,2)] ⟨.a,2,0,1⟩ 16=code16LogicalExact .a (unitFamilyExact 4 2 0 1) := by
  have h : ∀ (i j : Fin 16),
      intended [(2,2),(2,2),(2,2),(2,2)] ⟨.a,2,0,1⟩ 16 i j=(code16LogicalExact .a (unitFamilyExact 4 2 0 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record9SemanticCorrect : RecordCorrect originalCode16Data originalCode16Record9Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 16 16 originalMatrixData52).value=logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.a,2,0,1⟩ 16
    rw [← intended_value,originalCode16Record9LogicalBinding,originalCode16Record9BasisBinding]
  · change tensorLift 8 8 .a (view 8 8 originalMatrixData53).value *
        (view 64 16 originalMatrixData33).value =
      (view 64 16 originalMatrixData33).value * logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.a,2,0,1⟩ 16
    rw [originalCode16Record9PhysicalBinding,originalCode16Encoding_value,
      ← intended_value,originalCode16Record9BasisBinding]
    exact code16_semantic_intertwines .a (unitFamilyExact 4 2 0 1)

theorem originalCode16Record9SemanticChecked : recordCheck originalCode16Data originalCode16Record9Data=true :=
  recordCheck_complete originalCode16Record9SemanticCorrect

-- Original Code16, source record 10: a, sector 2, unit (1,0).
theorem originalCode16Record10LogicalBinding :
    view 16 16 originalMatrixData54=code16LogicalExact .a (unitFamilyExact 4 2 1 0) := by
  have h : ∀ (i j : Fin 16),
      view 16 16 originalMatrixData54 i j=(code16LogicalExact .a (unitFamilyExact 4 2 1 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record10PhysicalBinding :
    view 8 8 originalMatrixData55=code16PhysicalExact (unitFamilyExact 4 2 1 0) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData55 i j=(code16PhysicalExact (unitFamilyExact 4 2 1 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record10BasisBinding :
    intended [(2,2),(2,2),(2,2),(2,2)] ⟨.a,2,1,0⟩ 16=code16LogicalExact .a (unitFamilyExact 4 2 1 0) := by
  have h : ∀ (i j : Fin 16),
      intended [(2,2),(2,2),(2,2),(2,2)] ⟨.a,2,1,0⟩ 16 i j=(code16LogicalExact .a (unitFamilyExact 4 2 1 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record10SemanticCorrect : RecordCorrect originalCode16Data originalCode16Record10Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 16 16 originalMatrixData54).value=logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.a,2,1,0⟩ 16
    rw [← intended_value,originalCode16Record10LogicalBinding,originalCode16Record10BasisBinding]
  · change tensorLift 8 8 .a (view 8 8 originalMatrixData55).value *
        (view 64 16 originalMatrixData33).value =
      (view 64 16 originalMatrixData33).value * logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.a,2,1,0⟩ 16
    rw [originalCode16Record10PhysicalBinding,originalCode16Encoding_value,
      ← intended_value,originalCode16Record10BasisBinding]
    exact code16_semantic_intertwines .a (unitFamilyExact 4 2 1 0)

theorem originalCode16Record10SemanticChecked : recordCheck originalCode16Data originalCode16Record10Data=true :=
  recordCheck_complete originalCode16Record10SemanticCorrect

-- Original Code16, source record 11: a, sector 2, unit (1,1).
theorem originalCode16Record11LogicalBinding :
    view 16 16 originalMatrixData56=code16LogicalExact .a (unitFamilyExact 4 2 1 1) := by
  have h : ∀ (i j : Fin 16),
      view 16 16 originalMatrixData56 i j=(code16LogicalExact .a (unitFamilyExact 4 2 1 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record11PhysicalBinding :
    view 8 8 originalMatrixData57=code16PhysicalExact (unitFamilyExact 4 2 1 1) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData57 i j=(code16PhysicalExact (unitFamilyExact 4 2 1 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record11BasisBinding :
    intended [(2,2),(2,2),(2,2),(2,2)] ⟨.a,2,1,1⟩ 16=code16LogicalExact .a (unitFamilyExact 4 2 1 1) := by
  have h : ∀ (i j : Fin 16),
      intended [(2,2),(2,2),(2,2),(2,2)] ⟨.a,2,1,1⟩ 16 i j=(code16LogicalExact .a (unitFamilyExact 4 2 1 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record11SemanticCorrect : RecordCorrect originalCode16Data originalCode16Record11Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 16 16 originalMatrixData56).value=logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.a,2,1,1⟩ 16
    rw [← intended_value,originalCode16Record11LogicalBinding,originalCode16Record11BasisBinding]
  · change tensorLift 8 8 .a (view 8 8 originalMatrixData57).value *
        (view 64 16 originalMatrixData33).value =
      (view 64 16 originalMatrixData33).value * logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.a,2,1,1⟩ 16
    rw [originalCode16Record11PhysicalBinding,originalCode16Encoding_value,
      ← intended_value,originalCode16Record11BasisBinding]
    exact code16_semantic_intertwines .a (unitFamilyExact 4 2 1 1)

theorem originalCode16Record11SemanticChecked : recordCheck originalCode16Data originalCode16Record11Data=true :=
  recordCheck_complete originalCode16Record11SemanticCorrect

-- Original Code16, source record 12: a, sector 3, unit (0,0).
theorem originalCode16Record12LogicalBinding :
    view 16 16 originalMatrixData58=code16LogicalExact .a (unitFamilyExact 4 3 0 0) := by
  have h : ∀ (i j : Fin 16),
      view 16 16 originalMatrixData58 i j=(code16LogicalExact .a (unitFamilyExact 4 3 0 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record12PhysicalBinding :
    view 8 8 originalMatrixData59=code16PhysicalExact (unitFamilyExact 4 3 0 0) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData59 i j=(code16PhysicalExact (unitFamilyExact 4 3 0 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record12BasisBinding :
    intended [(2,2),(2,2),(2,2),(2,2)] ⟨.a,3,0,0⟩ 16=code16LogicalExact .a (unitFamilyExact 4 3 0 0) := by
  have h : ∀ (i j : Fin 16),
      intended [(2,2),(2,2),(2,2),(2,2)] ⟨.a,3,0,0⟩ 16 i j=(code16LogicalExact .a (unitFamilyExact 4 3 0 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record12SemanticCorrect : RecordCorrect originalCode16Data originalCode16Record12Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 16 16 originalMatrixData58).value=logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.a,3,0,0⟩ 16
    rw [← intended_value,originalCode16Record12LogicalBinding,originalCode16Record12BasisBinding]
  · change tensorLift 8 8 .a (view 8 8 originalMatrixData59).value *
        (view 64 16 originalMatrixData33).value =
      (view 64 16 originalMatrixData33).value * logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.a,3,0,0⟩ 16
    rw [originalCode16Record12PhysicalBinding,originalCode16Encoding_value,
      ← intended_value,originalCode16Record12BasisBinding]
    exact code16_semantic_intertwines .a (unitFamilyExact 4 3 0 0)

theorem originalCode16Record12SemanticChecked : recordCheck originalCode16Data originalCode16Record12Data=true :=
  recordCheck_complete originalCode16Record12SemanticCorrect

-- Original Code16, source record 13: a, sector 3, unit (0,1).
theorem originalCode16Record13LogicalBinding :
    view 16 16 originalMatrixData60=code16LogicalExact .a (unitFamilyExact 4 3 0 1) := by
  have h : ∀ (i j : Fin 16),
      view 16 16 originalMatrixData60 i j=(code16LogicalExact .a (unitFamilyExact 4 3 0 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record13PhysicalBinding :
    view 8 8 originalMatrixData61=code16PhysicalExact (unitFamilyExact 4 3 0 1) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData61 i j=(code16PhysicalExact (unitFamilyExact 4 3 0 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record13BasisBinding :
    intended [(2,2),(2,2),(2,2),(2,2)] ⟨.a,3,0,1⟩ 16=code16LogicalExact .a (unitFamilyExact 4 3 0 1) := by
  have h : ∀ (i j : Fin 16),
      intended [(2,2),(2,2),(2,2),(2,2)] ⟨.a,3,0,1⟩ 16 i j=(code16LogicalExact .a (unitFamilyExact 4 3 0 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record13SemanticCorrect : RecordCorrect originalCode16Data originalCode16Record13Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 16 16 originalMatrixData60).value=logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.a,3,0,1⟩ 16
    rw [← intended_value,originalCode16Record13LogicalBinding,originalCode16Record13BasisBinding]
  · change tensorLift 8 8 .a (view 8 8 originalMatrixData61).value *
        (view 64 16 originalMatrixData33).value =
      (view 64 16 originalMatrixData33).value * logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.a,3,0,1⟩ 16
    rw [originalCode16Record13PhysicalBinding,originalCode16Encoding_value,
      ← intended_value,originalCode16Record13BasisBinding]
    exact code16_semantic_intertwines .a (unitFamilyExact 4 3 0 1)

theorem originalCode16Record13SemanticChecked : recordCheck originalCode16Data originalCode16Record13Data=true :=
  recordCheck_complete originalCode16Record13SemanticCorrect

-- Original Code16, source record 14: a, sector 3, unit (1,0).
theorem originalCode16Record14LogicalBinding :
    view 16 16 originalMatrixData62=code16LogicalExact .a (unitFamilyExact 4 3 1 0) := by
  have h : ∀ (i j : Fin 16),
      view 16 16 originalMatrixData62 i j=(code16LogicalExact .a (unitFamilyExact 4 3 1 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record14PhysicalBinding :
    view 8 8 originalMatrixData63=code16PhysicalExact (unitFamilyExact 4 3 1 0) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData63 i j=(code16PhysicalExact (unitFamilyExact 4 3 1 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record14BasisBinding :
    intended [(2,2),(2,2),(2,2),(2,2)] ⟨.a,3,1,0⟩ 16=code16LogicalExact .a (unitFamilyExact 4 3 1 0) := by
  have h : ∀ (i j : Fin 16),
      intended [(2,2),(2,2),(2,2),(2,2)] ⟨.a,3,1,0⟩ 16 i j=(code16LogicalExact .a (unitFamilyExact 4 3 1 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record14SemanticCorrect : RecordCorrect originalCode16Data originalCode16Record14Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 16 16 originalMatrixData62).value=logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.a,3,1,0⟩ 16
    rw [← intended_value,originalCode16Record14LogicalBinding,originalCode16Record14BasisBinding]
  · change tensorLift 8 8 .a (view 8 8 originalMatrixData63).value *
        (view 64 16 originalMatrixData33).value =
      (view 64 16 originalMatrixData33).value * logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.a,3,1,0⟩ 16
    rw [originalCode16Record14PhysicalBinding,originalCode16Encoding_value,
      ← intended_value,originalCode16Record14BasisBinding]
    exact code16_semantic_intertwines .a (unitFamilyExact 4 3 1 0)

theorem originalCode16Record14SemanticChecked : recordCheck originalCode16Data originalCode16Record14Data=true :=
  recordCheck_complete originalCode16Record14SemanticCorrect

-- Original Code16, source record 15: a, sector 3, unit (1,1).
theorem originalCode16Record15LogicalBinding :
    view 16 16 originalMatrixData64=code16LogicalExact .a (unitFamilyExact 4 3 1 1) := by
  have h : ∀ (i j : Fin 16),
      view 16 16 originalMatrixData64 i j=(code16LogicalExact .a (unitFamilyExact 4 3 1 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record15PhysicalBinding :
    view 8 8 originalMatrixData65=code16PhysicalExact (unitFamilyExact 4 3 1 1) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData65 i j=(code16PhysicalExact (unitFamilyExact 4 3 1 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record15BasisBinding :
    intended [(2,2),(2,2),(2,2),(2,2)] ⟨.a,3,1,1⟩ 16=code16LogicalExact .a (unitFamilyExact 4 3 1 1) := by
  have h : ∀ (i j : Fin 16),
      intended [(2,2),(2,2),(2,2),(2,2)] ⟨.a,3,1,1⟩ 16 i j=(code16LogicalExact .a (unitFamilyExact 4 3 1 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record15SemanticCorrect : RecordCorrect originalCode16Data originalCode16Record15Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 16 16 originalMatrixData64).value=logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.a,3,1,1⟩ 16
    rw [← intended_value,originalCode16Record15LogicalBinding,originalCode16Record15BasisBinding]
  · change tensorLift 8 8 .a (view 8 8 originalMatrixData65).value *
        (view 64 16 originalMatrixData33).value =
      (view 64 16 originalMatrixData33).value * logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.a,3,1,1⟩ 16
    rw [originalCode16Record15PhysicalBinding,originalCode16Encoding_value,
      ← intended_value,originalCode16Record15BasisBinding]
    exact code16_semantic_intertwines .a (unitFamilyExact 4 3 1 1)

theorem originalCode16Record15SemanticChecked : recordCheck originalCode16Data originalCode16Record15Data=true :=
  recordCheck_complete originalCode16Record15SemanticCorrect

-- Original Code16, source record 16: b, sector 0, unit (0,0).
theorem originalCode16Record16LogicalBinding :
    view 16 16 originalMatrixData66=code16LogicalExact .b (unitFamilyExact 4 0 0 0) := by
  have h : ∀ (i j : Fin 16),
      view 16 16 originalMatrixData66 i j=(code16LogicalExact .b (unitFamilyExact 4 0 0 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record16PhysicalBinding :
    view 8 8 originalMatrixData67=code16PhysicalExact (unitFamilyExact 4 0 0 0) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData67 i j=(code16PhysicalExact (unitFamilyExact 4 0 0 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record16BasisBinding :
    intended [(2,2),(2,2),(2,2),(2,2)] ⟨.b,0,0,0⟩ 16=code16LogicalExact .b (unitFamilyExact 4 0 0 0) := by
  have h : ∀ (i j : Fin 16),
      intended [(2,2),(2,2),(2,2),(2,2)] ⟨.b,0,0,0⟩ 16 i j=(code16LogicalExact .b (unitFamilyExact 4 0 0 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record16SemanticCorrect : RecordCorrect originalCode16Data originalCode16Record16Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 16 16 originalMatrixData66).value=logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.b,0,0,0⟩ 16
    rw [← intended_value,originalCode16Record16LogicalBinding,originalCode16Record16BasisBinding]
  · change tensorLift 8 8 .b (view 8 8 originalMatrixData67).value *
        (view 64 16 originalMatrixData33).value =
      (view 64 16 originalMatrixData33).value * logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.b,0,0,0⟩ 16
    rw [originalCode16Record16PhysicalBinding,originalCode16Encoding_value,
      ← intended_value,originalCode16Record16BasisBinding]
    exact code16_semantic_intertwines .b (unitFamilyExact 4 0 0 0)

theorem originalCode16Record16SemanticChecked : recordCheck originalCode16Data originalCode16Record16Data=true :=
  recordCheck_complete originalCode16Record16SemanticCorrect

-- Original Code16, source record 17: b, sector 0, unit (0,1).
theorem originalCode16Record17LogicalBinding :
    view 16 16 originalMatrixData68=code16LogicalExact .b (unitFamilyExact 4 0 0 1) := by
  have h : ∀ (i j : Fin 16),
      view 16 16 originalMatrixData68 i j=(code16LogicalExact .b (unitFamilyExact 4 0 0 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record17PhysicalBinding :
    view 8 8 originalMatrixData69=code16PhysicalExact (unitFamilyExact 4 0 0 1) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData69 i j=(code16PhysicalExact (unitFamilyExact 4 0 0 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record17BasisBinding :
    intended [(2,2),(2,2),(2,2),(2,2)] ⟨.b,0,0,1⟩ 16=code16LogicalExact .b (unitFamilyExact 4 0 0 1) := by
  have h : ∀ (i j : Fin 16),
      intended [(2,2),(2,2),(2,2),(2,2)] ⟨.b,0,0,1⟩ 16 i j=(code16LogicalExact .b (unitFamilyExact 4 0 0 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record17SemanticCorrect : RecordCorrect originalCode16Data originalCode16Record17Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 16 16 originalMatrixData68).value=logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.b,0,0,1⟩ 16
    rw [← intended_value,originalCode16Record17LogicalBinding,originalCode16Record17BasisBinding]
  · change tensorLift 8 8 .b (view 8 8 originalMatrixData69).value *
        (view 64 16 originalMatrixData33).value =
      (view 64 16 originalMatrixData33).value * logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.b,0,0,1⟩ 16
    rw [originalCode16Record17PhysicalBinding,originalCode16Encoding_value,
      ← intended_value,originalCode16Record17BasisBinding]
    exact code16_semantic_intertwines .b (unitFamilyExact 4 0 0 1)

theorem originalCode16Record17SemanticChecked : recordCheck originalCode16Data originalCode16Record17Data=true :=
  recordCheck_complete originalCode16Record17SemanticCorrect

-- Original Code16, source record 18: b, sector 0, unit (1,0).
theorem originalCode16Record18LogicalBinding :
    view 16 16 originalMatrixData70=code16LogicalExact .b (unitFamilyExact 4 0 1 0) := by
  have h : ∀ (i j : Fin 16),
      view 16 16 originalMatrixData70 i j=(code16LogicalExact .b (unitFamilyExact 4 0 1 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record18PhysicalBinding :
    view 8 8 originalMatrixData71=code16PhysicalExact (unitFamilyExact 4 0 1 0) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData71 i j=(code16PhysicalExact (unitFamilyExact 4 0 1 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record18BasisBinding :
    intended [(2,2),(2,2),(2,2),(2,2)] ⟨.b,0,1,0⟩ 16=code16LogicalExact .b (unitFamilyExact 4 0 1 0) := by
  have h : ∀ (i j : Fin 16),
      intended [(2,2),(2,2),(2,2),(2,2)] ⟨.b,0,1,0⟩ 16 i j=(code16LogicalExact .b (unitFamilyExact 4 0 1 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record18SemanticCorrect : RecordCorrect originalCode16Data originalCode16Record18Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 16 16 originalMatrixData70).value=logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.b,0,1,0⟩ 16
    rw [← intended_value,originalCode16Record18LogicalBinding,originalCode16Record18BasisBinding]
  · change tensorLift 8 8 .b (view 8 8 originalMatrixData71).value *
        (view 64 16 originalMatrixData33).value =
      (view 64 16 originalMatrixData33).value * logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.b,0,1,0⟩ 16
    rw [originalCode16Record18PhysicalBinding,originalCode16Encoding_value,
      ← intended_value,originalCode16Record18BasisBinding]
    exact code16_semantic_intertwines .b (unitFamilyExact 4 0 1 0)

theorem originalCode16Record18SemanticChecked : recordCheck originalCode16Data originalCode16Record18Data=true :=
  recordCheck_complete originalCode16Record18SemanticCorrect

-- Original Code16, source record 19: b, sector 0, unit (1,1).
theorem originalCode16Record19LogicalBinding :
    view 16 16 originalMatrixData72=code16LogicalExact .b (unitFamilyExact 4 0 1 1) := by
  have h : ∀ (i j : Fin 16),
      view 16 16 originalMatrixData72 i j=(code16LogicalExact .b (unitFamilyExact 4 0 1 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record19PhysicalBinding :
    view 8 8 originalMatrixData73=code16PhysicalExact (unitFamilyExact 4 0 1 1) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData73 i j=(code16PhysicalExact (unitFamilyExact 4 0 1 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record19BasisBinding :
    intended [(2,2),(2,2),(2,2),(2,2)] ⟨.b,0,1,1⟩ 16=code16LogicalExact .b (unitFamilyExact 4 0 1 1) := by
  have h : ∀ (i j : Fin 16),
      intended [(2,2),(2,2),(2,2),(2,2)] ⟨.b,0,1,1⟩ 16 i j=(code16LogicalExact .b (unitFamilyExact 4 0 1 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record19SemanticCorrect : RecordCorrect originalCode16Data originalCode16Record19Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 16 16 originalMatrixData72).value=logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.b,0,1,1⟩ 16
    rw [← intended_value,originalCode16Record19LogicalBinding,originalCode16Record19BasisBinding]
  · change tensorLift 8 8 .b (view 8 8 originalMatrixData73).value *
        (view 64 16 originalMatrixData33).value =
      (view 64 16 originalMatrixData33).value * logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.b,0,1,1⟩ 16
    rw [originalCode16Record19PhysicalBinding,originalCode16Encoding_value,
      ← intended_value,originalCode16Record19BasisBinding]
    exact code16_semantic_intertwines .b (unitFamilyExact 4 0 1 1)

theorem originalCode16Record19SemanticChecked : recordCheck originalCode16Data originalCode16Record19Data=true :=
  recordCheck_complete originalCode16Record19SemanticCorrect

-- Original Code16, source record 20: b, sector 1, unit (0,0).
theorem originalCode16Record20LogicalBinding :
    view 16 16 originalMatrixData74=code16LogicalExact .b (unitFamilyExact 4 1 0 0) := by
  have h : ∀ (i j : Fin 16),
      view 16 16 originalMatrixData74 i j=(code16LogicalExact .b (unitFamilyExact 4 1 0 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record20PhysicalBinding :
    view 8 8 originalMatrixData75=code16PhysicalExact (unitFamilyExact 4 1 0 0) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData75 i j=(code16PhysicalExact (unitFamilyExact 4 1 0 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record20BasisBinding :
    intended [(2,2),(2,2),(2,2),(2,2)] ⟨.b,1,0,0⟩ 16=code16LogicalExact .b (unitFamilyExact 4 1 0 0) := by
  have h : ∀ (i j : Fin 16),
      intended [(2,2),(2,2),(2,2),(2,2)] ⟨.b,1,0,0⟩ 16 i j=(code16LogicalExact .b (unitFamilyExact 4 1 0 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record20SemanticCorrect : RecordCorrect originalCode16Data originalCode16Record20Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 16 16 originalMatrixData74).value=logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.b,1,0,0⟩ 16
    rw [← intended_value,originalCode16Record20LogicalBinding,originalCode16Record20BasisBinding]
  · change tensorLift 8 8 .b (view 8 8 originalMatrixData75).value *
        (view 64 16 originalMatrixData33).value =
      (view 64 16 originalMatrixData33).value * logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.b,1,0,0⟩ 16
    rw [originalCode16Record20PhysicalBinding,originalCode16Encoding_value,
      ← intended_value,originalCode16Record20BasisBinding]
    exact code16_semantic_intertwines .b (unitFamilyExact 4 1 0 0)

theorem originalCode16Record20SemanticChecked : recordCheck originalCode16Data originalCode16Record20Data=true :=
  recordCheck_complete originalCode16Record20SemanticCorrect

-- Original Code16, source record 21: b, sector 1, unit (0,1).
theorem originalCode16Record21LogicalBinding :
    view 16 16 originalMatrixData76=code16LogicalExact .b (unitFamilyExact 4 1 0 1) := by
  have h : ∀ (i j : Fin 16),
      view 16 16 originalMatrixData76 i j=(code16LogicalExact .b (unitFamilyExact 4 1 0 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record21PhysicalBinding :
    view 8 8 originalMatrixData77=code16PhysicalExact (unitFamilyExact 4 1 0 1) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData77 i j=(code16PhysicalExact (unitFamilyExact 4 1 0 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record21BasisBinding :
    intended [(2,2),(2,2),(2,2),(2,2)] ⟨.b,1,0,1⟩ 16=code16LogicalExact .b (unitFamilyExact 4 1 0 1) := by
  have h : ∀ (i j : Fin 16),
      intended [(2,2),(2,2),(2,2),(2,2)] ⟨.b,1,0,1⟩ 16 i j=(code16LogicalExact .b (unitFamilyExact 4 1 0 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record21SemanticCorrect : RecordCorrect originalCode16Data originalCode16Record21Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 16 16 originalMatrixData76).value=logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.b,1,0,1⟩ 16
    rw [← intended_value,originalCode16Record21LogicalBinding,originalCode16Record21BasisBinding]
  · change tensorLift 8 8 .b (view 8 8 originalMatrixData77).value *
        (view 64 16 originalMatrixData33).value =
      (view 64 16 originalMatrixData33).value * logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.b,1,0,1⟩ 16
    rw [originalCode16Record21PhysicalBinding,originalCode16Encoding_value,
      ← intended_value,originalCode16Record21BasisBinding]
    exact code16_semantic_intertwines .b (unitFamilyExact 4 1 0 1)

theorem originalCode16Record21SemanticChecked : recordCheck originalCode16Data originalCode16Record21Data=true :=
  recordCheck_complete originalCode16Record21SemanticCorrect

-- Original Code16, source record 22: b, sector 1, unit (1,0).
theorem originalCode16Record22LogicalBinding :
    view 16 16 originalMatrixData78=code16LogicalExact .b (unitFamilyExact 4 1 1 0) := by
  have h : ∀ (i j : Fin 16),
      view 16 16 originalMatrixData78 i j=(code16LogicalExact .b (unitFamilyExact 4 1 1 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record22PhysicalBinding :
    view 8 8 originalMatrixData79=code16PhysicalExact (unitFamilyExact 4 1 1 0) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData79 i j=(code16PhysicalExact (unitFamilyExact 4 1 1 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record22BasisBinding :
    intended [(2,2),(2,2),(2,2),(2,2)] ⟨.b,1,1,0⟩ 16=code16LogicalExact .b (unitFamilyExact 4 1 1 0) := by
  have h : ∀ (i j : Fin 16),
      intended [(2,2),(2,2),(2,2),(2,2)] ⟨.b,1,1,0⟩ 16 i j=(code16LogicalExact .b (unitFamilyExact 4 1 1 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record22SemanticCorrect : RecordCorrect originalCode16Data originalCode16Record22Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 16 16 originalMatrixData78).value=logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.b,1,1,0⟩ 16
    rw [← intended_value,originalCode16Record22LogicalBinding,originalCode16Record22BasisBinding]
  · change tensorLift 8 8 .b (view 8 8 originalMatrixData79).value *
        (view 64 16 originalMatrixData33).value =
      (view 64 16 originalMatrixData33).value * logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.b,1,1,0⟩ 16
    rw [originalCode16Record22PhysicalBinding,originalCode16Encoding_value,
      ← intended_value,originalCode16Record22BasisBinding]
    exact code16_semantic_intertwines .b (unitFamilyExact 4 1 1 0)

theorem originalCode16Record22SemanticChecked : recordCheck originalCode16Data originalCode16Record22Data=true :=
  recordCheck_complete originalCode16Record22SemanticCorrect

-- Original Code16, source record 23: b, sector 1, unit (1,1).
theorem originalCode16Record23LogicalBinding :
    view 16 16 originalMatrixData80=code16LogicalExact .b (unitFamilyExact 4 1 1 1) := by
  have h : ∀ (i j : Fin 16),
      view 16 16 originalMatrixData80 i j=(code16LogicalExact .b (unitFamilyExact 4 1 1 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record23PhysicalBinding :
    view 8 8 originalMatrixData81=code16PhysicalExact (unitFamilyExact 4 1 1 1) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData81 i j=(code16PhysicalExact (unitFamilyExact 4 1 1 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record23BasisBinding :
    intended [(2,2),(2,2),(2,2),(2,2)] ⟨.b,1,1,1⟩ 16=code16LogicalExact .b (unitFamilyExact 4 1 1 1) := by
  have h : ∀ (i j : Fin 16),
      intended [(2,2),(2,2),(2,2),(2,2)] ⟨.b,1,1,1⟩ 16 i j=(code16LogicalExact .b (unitFamilyExact 4 1 1 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record23SemanticCorrect : RecordCorrect originalCode16Data originalCode16Record23Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 16 16 originalMatrixData80).value=logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.b,1,1,1⟩ 16
    rw [← intended_value,originalCode16Record23LogicalBinding,originalCode16Record23BasisBinding]
  · change tensorLift 8 8 .b (view 8 8 originalMatrixData81).value *
        (view 64 16 originalMatrixData33).value =
      (view 64 16 originalMatrixData33).value * logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.b,1,1,1⟩ 16
    rw [originalCode16Record23PhysicalBinding,originalCode16Encoding_value,
      ← intended_value,originalCode16Record23BasisBinding]
    exact code16_semantic_intertwines .b (unitFamilyExact 4 1 1 1)

theorem originalCode16Record23SemanticChecked : recordCheck originalCode16Data originalCode16Record23Data=true :=
  recordCheck_complete originalCode16Record23SemanticCorrect

-- Original Code16, source record 24: b, sector 2, unit (0,0).
theorem originalCode16Record24LogicalBinding :
    view 16 16 originalMatrixData82=code16LogicalExact .b (unitFamilyExact 4 2 0 0) := by
  have h : ∀ (i j : Fin 16),
      view 16 16 originalMatrixData82 i j=(code16LogicalExact .b (unitFamilyExact 4 2 0 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record24PhysicalBinding :
    view 8 8 originalMatrixData83=code16PhysicalExact (unitFamilyExact 4 2 0 0) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData83 i j=(code16PhysicalExact (unitFamilyExact 4 2 0 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record24BasisBinding :
    intended [(2,2),(2,2),(2,2),(2,2)] ⟨.b,2,0,0⟩ 16=code16LogicalExact .b (unitFamilyExact 4 2 0 0) := by
  have h : ∀ (i j : Fin 16),
      intended [(2,2),(2,2),(2,2),(2,2)] ⟨.b,2,0,0⟩ 16 i j=(code16LogicalExact .b (unitFamilyExact 4 2 0 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record24SemanticCorrect : RecordCorrect originalCode16Data originalCode16Record24Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 16 16 originalMatrixData82).value=logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.b,2,0,0⟩ 16
    rw [← intended_value,originalCode16Record24LogicalBinding,originalCode16Record24BasisBinding]
  · change tensorLift 8 8 .b (view 8 8 originalMatrixData83).value *
        (view 64 16 originalMatrixData33).value =
      (view 64 16 originalMatrixData33).value * logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.b,2,0,0⟩ 16
    rw [originalCode16Record24PhysicalBinding,originalCode16Encoding_value,
      ← intended_value,originalCode16Record24BasisBinding]
    exact code16_semantic_intertwines .b (unitFamilyExact 4 2 0 0)

theorem originalCode16Record24SemanticChecked : recordCheck originalCode16Data originalCode16Record24Data=true :=
  recordCheck_complete originalCode16Record24SemanticCorrect

-- Original Code16, source record 25: b, sector 2, unit (0,1).
theorem originalCode16Record25LogicalBinding :
    view 16 16 originalMatrixData84=code16LogicalExact .b (unitFamilyExact 4 2 0 1) := by
  have h : ∀ (i j : Fin 16),
      view 16 16 originalMatrixData84 i j=(code16LogicalExact .b (unitFamilyExact 4 2 0 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record25PhysicalBinding :
    view 8 8 originalMatrixData85=code16PhysicalExact (unitFamilyExact 4 2 0 1) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData85 i j=(code16PhysicalExact (unitFamilyExact 4 2 0 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record25BasisBinding :
    intended [(2,2),(2,2),(2,2),(2,2)] ⟨.b,2,0,1⟩ 16=code16LogicalExact .b (unitFamilyExact 4 2 0 1) := by
  have h : ∀ (i j : Fin 16),
      intended [(2,2),(2,2),(2,2),(2,2)] ⟨.b,2,0,1⟩ 16 i j=(code16LogicalExact .b (unitFamilyExact 4 2 0 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record25SemanticCorrect : RecordCorrect originalCode16Data originalCode16Record25Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 16 16 originalMatrixData84).value=logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.b,2,0,1⟩ 16
    rw [← intended_value,originalCode16Record25LogicalBinding,originalCode16Record25BasisBinding]
  · change tensorLift 8 8 .b (view 8 8 originalMatrixData85).value *
        (view 64 16 originalMatrixData33).value =
      (view 64 16 originalMatrixData33).value * logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.b,2,0,1⟩ 16
    rw [originalCode16Record25PhysicalBinding,originalCode16Encoding_value,
      ← intended_value,originalCode16Record25BasisBinding]
    exact code16_semantic_intertwines .b (unitFamilyExact 4 2 0 1)

theorem originalCode16Record25SemanticChecked : recordCheck originalCode16Data originalCode16Record25Data=true :=
  recordCheck_complete originalCode16Record25SemanticCorrect

-- Original Code16, source record 26: b, sector 2, unit (1,0).
theorem originalCode16Record26LogicalBinding :
    view 16 16 originalMatrixData86=code16LogicalExact .b (unitFamilyExact 4 2 1 0) := by
  have h : ∀ (i j : Fin 16),
      view 16 16 originalMatrixData86 i j=(code16LogicalExact .b (unitFamilyExact 4 2 1 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record26PhysicalBinding :
    view 8 8 originalMatrixData87=code16PhysicalExact (unitFamilyExact 4 2 1 0) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData87 i j=(code16PhysicalExact (unitFamilyExact 4 2 1 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record26BasisBinding :
    intended [(2,2),(2,2),(2,2),(2,2)] ⟨.b,2,1,0⟩ 16=code16LogicalExact .b (unitFamilyExact 4 2 1 0) := by
  have h : ∀ (i j : Fin 16),
      intended [(2,2),(2,2),(2,2),(2,2)] ⟨.b,2,1,0⟩ 16 i j=(code16LogicalExact .b (unitFamilyExact 4 2 1 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record26SemanticCorrect : RecordCorrect originalCode16Data originalCode16Record26Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 16 16 originalMatrixData86).value=logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.b,2,1,0⟩ 16
    rw [← intended_value,originalCode16Record26LogicalBinding,originalCode16Record26BasisBinding]
  · change tensorLift 8 8 .b (view 8 8 originalMatrixData87).value *
        (view 64 16 originalMatrixData33).value =
      (view 64 16 originalMatrixData33).value * logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.b,2,1,0⟩ 16
    rw [originalCode16Record26PhysicalBinding,originalCode16Encoding_value,
      ← intended_value,originalCode16Record26BasisBinding]
    exact code16_semantic_intertwines .b (unitFamilyExact 4 2 1 0)

theorem originalCode16Record26SemanticChecked : recordCheck originalCode16Data originalCode16Record26Data=true :=
  recordCheck_complete originalCode16Record26SemanticCorrect

-- Original Code16, source record 27: b, sector 2, unit (1,1).
theorem originalCode16Record27LogicalBinding :
    view 16 16 originalMatrixData88=code16LogicalExact .b (unitFamilyExact 4 2 1 1) := by
  have h : ∀ (i j : Fin 16),
      view 16 16 originalMatrixData88 i j=(code16LogicalExact .b (unitFamilyExact 4 2 1 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record27PhysicalBinding :
    view 8 8 originalMatrixData89=code16PhysicalExact (unitFamilyExact 4 2 1 1) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData89 i j=(code16PhysicalExact (unitFamilyExact 4 2 1 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record27BasisBinding :
    intended [(2,2),(2,2),(2,2),(2,2)] ⟨.b,2,1,1⟩ 16=code16LogicalExact .b (unitFamilyExact 4 2 1 1) := by
  have h : ∀ (i j : Fin 16),
      intended [(2,2),(2,2),(2,2),(2,2)] ⟨.b,2,1,1⟩ 16 i j=(code16LogicalExact .b (unitFamilyExact 4 2 1 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record27SemanticCorrect : RecordCorrect originalCode16Data originalCode16Record27Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 16 16 originalMatrixData88).value=logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.b,2,1,1⟩ 16
    rw [← intended_value,originalCode16Record27LogicalBinding,originalCode16Record27BasisBinding]
  · change tensorLift 8 8 .b (view 8 8 originalMatrixData89).value *
        (view 64 16 originalMatrixData33).value =
      (view 64 16 originalMatrixData33).value * logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.b,2,1,1⟩ 16
    rw [originalCode16Record27PhysicalBinding,originalCode16Encoding_value,
      ← intended_value,originalCode16Record27BasisBinding]
    exact code16_semantic_intertwines .b (unitFamilyExact 4 2 1 1)

theorem originalCode16Record27SemanticChecked : recordCheck originalCode16Data originalCode16Record27Data=true :=
  recordCheck_complete originalCode16Record27SemanticCorrect

-- Original Code16, source record 28: b, sector 3, unit (0,0).
theorem originalCode16Record28LogicalBinding :
    view 16 16 originalMatrixData90=code16LogicalExact .b (unitFamilyExact 4 3 0 0) := by
  have h : ∀ (i j : Fin 16),
      view 16 16 originalMatrixData90 i j=(code16LogicalExact .b (unitFamilyExact 4 3 0 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record28PhysicalBinding :
    view 8 8 originalMatrixData91=code16PhysicalExact (unitFamilyExact 4 3 0 0) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData91 i j=(code16PhysicalExact (unitFamilyExact 4 3 0 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record28BasisBinding :
    intended [(2,2),(2,2),(2,2),(2,2)] ⟨.b,3,0,0⟩ 16=code16LogicalExact .b (unitFamilyExact 4 3 0 0) := by
  have h : ∀ (i j : Fin 16),
      intended [(2,2),(2,2),(2,2),(2,2)] ⟨.b,3,0,0⟩ 16 i j=(code16LogicalExact .b (unitFamilyExact 4 3 0 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record28SemanticCorrect : RecordCorrect originalCode16Data originalCode16Record28Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 16 16 originalMatrixData90).value=logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.b,3,0,0⟩ 16
    rw [← intended_value,originalCode16Record28LogicalBinding,originalCode16Record28BasisBinding]
  · change tensorLift 8 8 .b (view 8 8 originalMatrixData91).value *
        (view 64 16 originalMatrixData33).value =
      (view 64 16 originalMatrixData33).value * logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.b,3,0,0⟩ 16
    rw [originalCode16Record28PhysicalBinding,originalCode16Encoding_value,
      ← intended_value,originalCode16Record28BasisBinding]
    exact code16_semantic_intertwines .b (unitFamilyExact 4 3 0 0)

theorem originalCode16Record28SemanticChecked : recordCheck originalCode16Data originalCode16Record28Data=true :=
  recordCheck_complete originalCode16Record28SemanticCorrect

-- Original Code16, source record 29: b, sector 3, unit (0,1).
theorem originalCode16Record29LogicalBinding :
    view 16 16 originalMatrixData92=code16LogicalExact .b (unitFamilyExact 4 3 0 1) := by
  have h : ∀ (i j : Fin 16),
      view 16 16 originalMatrixData92 i j=(code16LogicalExact .b (unitFamilyExact 4 3 0 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record29PhysicalBinding :
    view 8 8 originalMatrixData93=code16PhysicalExact (unitFamilyExact 4 3 0 1) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData93 i j=(code16PhysicalExact (unitFamilyExact 4 3 0 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record29BasisBinding :
    intended [(2,2),(2,2),(2,2),(2,2)] ⟨.b,3,0,1⟩ 16=code16LogicalExact .b (unitFamilyExact 4 3 0 1) := by
  have h : ∀ (i j : Fin 16),
      intended [(2,2),(2,2),(2,2),(2,2)] ⟨.b,3,0,1⟩ 16 i j=(code16LogicalExact .b (unitFamilyExact 4 3 0 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record29SemanticCorrect : RecordCorrect originalCode16Data originalCode16Record29Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 16 16 originalMatrixData92).value=logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.b,3,0,1⟩ 16
    rw [← intended_value,originalCode16Record29LogicalBinding,originalCode16Record29BasisBinding]
  · change tensorLift 8 8 .b (view 8 8 originalMatrixData93).value *
        (view 64 16 originalMatrixData33).value =
      (view 64 16 originalMatrixData33).value * logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.b,3,0,1⟩ 16
    rw [originalCode16Record29PhysicalBinding,originalCode16Encoding_value,
      ← intended_value,originalCode16Record29BasisBinding]
    exact code16_semantic_intertwines .b (unitFamilyExact 4 3 0 1)

theorem originalCode16Record29SemanticChecked : recordCheck originalCode16Data originalCode16Record29Data=true :=
  recordCheck_complete originalCode16Record29SemanticCorrect

-- Original Code16, source record 30: b, sector 3, unit (1,0).
theorem originalCode16Record30LogicalBinding :
    view 16 16 originalMatrixData94=code16LogicalExact .b (unitFamilyExact 4 3 1 0) := by
  have h : ∀ (i j : Fin 16),
      view 16 16 originalMatrixData94 i j=(code16LogicalExact .b (unitFamilyExact 4 3 1 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record30PhysicalBinding :
    view 8 8 originalMatrixData95=code16PhysicalExact (unitFamilyExact 4 3 1 0) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData95 i j=(code16PhysicalExact (unitFamilyExact 4 3 1 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record30BasisBinding :
    intended [(2,2),(2,2),(2,2),(2,2)] ⟨.b,3,1,0⟩ 16=code16LogicalExact .b (unitFamilyExact 4 3 1 0) := by
  have h : ∀ (i j : Fin 16),
      intended [(2,2),(2,2),(2,2),(2,2)] ⟨.b,3,1,0⟩ 16 i j=(code16LogicalExact .b (unitFamilyExact 4 3 1 0)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record30SemanticCorrect : RecordCorrect originalCode16Data originalCode16Record30Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 16 16 originalMatrixData94).value=logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.b,3,1,0⟩ 16
    rw [← intended_value,originalCode16Record30LogicalBinding,originalCode16Record30BasisBinding]
  · change tensorLift 8 8 .b (view 8 8 originalMatrixData95).value *
        (view 64 16 originalMatrixData33).value =
      (view 64 16 originalMatrixData33).value * logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.b,3,1,0⟩ 16
    rw [originalCode16Record30PhysicalBinding,originalCode16Encoding_value,
      ← intended_value,originalCode16Record30BasisBinding]
    exact code16_semantic_intertwines .b (unitFamilyExact 4 3 1 0)

theorem originalCode16Record30SemanticChecked : recordCheck originalCode16Data originalCode16Record30Data=true :=
  recordCheck_complete originalCode16Record30SemanticCorrect

-- Original Code16, source record 31: b, sector 3, unit (1,1).
theorem originalCode16Record31LogicalBinding :
    view 16 16 originalMatrixData96=code16LogicalExact .b (unitFamilyExact 4 3 1 1) := by
  have h : ∀ (i j : Fin 16),
      view 16 16 originalMatrixData96 i j=(code16LogicalExact .b (unitFamilyExact 4 3 1 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record31PhysicalBinding :
    view 8 8 originalMatrixData97=code16PhysicalExact (unitFamilyExact 4 3 1 1) := by
  have h : ∀ (i j : Fin 8),
      view 8 8 originalMatrixData97 i j=(code16PhysicalExact (unitFamilyExact 4 3 1 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record31BasisBinding :
    intended [(2,2),(2,2),(2,2),(2,2)] ⟨.b,3,1,1⟩ 16=code16LogicalExact .b (unitFamilyExact 4 3 1 1) := by
  have h : ∀ (i j : Fin 16),
      intended [(2,2),(2,2),(2,2),(2,2)] ⟨.b,3,1,1⟩ 16 i j=(code16LogicalExact .b (unitFamilyExact 4 3 1 1)) i j := by
    decide +kernel
  funext i j
  exact h i j

theorem originalCode16Record31SemanticCorrect : RecordCorrect originalCode16Data originalCode16Record31Data := by
  refine ⟨by decide +kernel,?_,?_⟩
  · change (view 16 16 originalMatrixData96).value=logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.b,3,1,1⟩ 16
    rw [← intended_value,originalCode16Record31LogicalBinding,originalCode16Record31BasisBinding]
  · change tensorLift 8 8 .b (view 8 8 originalMatrixData97).value *
        (view 64 16 originalMatrixData33).value =
      (view 64 16 originalMatrixData33).value * logicalUnit [(2,2),(2,2),(2,2),(2,2)] ⟨.b,3,1,1⟩ 16
    rw [originalCode16Record31PhysicalBinding,originalCode16Encoding_value,
      ← intended_value,originalCode16Record31BasisBinding]
    exact code16_semantic_intertwines .b (unitFamilyExact 4 3 1 1)

theorem originalCode16Record31SemanticChecked : recordCheck originalCode16Data originalCode16Record31Data=true :=
  recordCheck_complete originalCode16Record31SemanticCorrect

theorem originalCode16SemanticChecked : check originalCode16Data=true := by
  simp only [check,Bool.and_eq_true]
  refine ⟨⟨decide_eq_true originalCode16Header,
    ExactMatrix.isometry_complete originalCode16EncodingIsometry⟩,?_⟩
  change [originalCode16Record0Data,originalCode16Record1Data,originalCode16Record2Data,originalCode16Record3Data,originalCode16Record4Data,originalCode16Record5Data,originalCode16Record6Data,originalCode16Record7Data,originalCode16Record8Data,originalCode16Record9Data,originalCode16Record10Data,originalCode16Record11Data,originalCode16Record12Data,originalCode16Record13Data,originalCode16Record14Data,originalCode16Record15Data,originalCode16Record16Data,originalCode16Record17Data,originalCode16Record18Data,originalCode16Record19Data,originalCode16Record20Data,originalCode16Record21Data,originalCode16Record22Data,originalCode16Record23Data,originalCode16Record24Data,originalCode16Record25Data,originalCode16Record26Data,originalCode16Record27Data,originalCode16Record28Data,originalCode16Record29Data,originalCode16Record30Data,originalCode16Record31Data].all (recordCheck originalCode16Data)=true
  simp only [List.all_cons,List.all_nil,originalCode16Record0SemanticChecked,
    originalCode16Record1SemanticChecked,
    originalCode16Record2SemanticChecked,
    originalCode16Record3SemanticChecked,
    originalCode16Record4SemanticChecked,
    originalCode16Record5SemanticChecked,
    originalCode16Record6SemanticChecked,
    originalCode16Record7SemanticChecked,
    originalCode16Record8SemanticChecked,
    originalCode16Record9SemanticChecked,
    originalCode16Record10SemanticChecked,
    originalCode16Record11SemanticChecked,
    originalCode16Record12SemanticChecked,
    originalCode16Record13SemanticChecked,
    originalCode16Record14SemanticChecked,
    originalCode16Record15SemanticChecked,
    originalCode16Record16SemanticChecked,
    originalCode16Record17SemanticChecked,
    originalCode16Record18SemanticChecked,
    originalCode16Record19SemanticChecked,
    originalCode16Record20SemanticChecked,
    originalCode16Record21SemanticChecked,
    originalCode16Record22SemanticChecked,
    originalCode16Record23SemanticChecked,
    originalCode16Record24SemanticChecked,
    originalCode16Record25SemanticChecked,
    originalCode16Record26SemanticChecked,
    originalCode16Record27SemanticChecked,
    originalCode16Record28SemanticChecked,
    originalCode16Record29SemanticChecked,
    originalCode16Record30SemanticChecked,
    originalCode16Record31SemanticChecked] <;> rfl

theorem originalCode16SemanticAccepted : accepts originalCode16Json=true := by
  simp only [accepts,originalCode16Decode]
  exact originalCode16SemanticChecked

theorem originalCode16SemanticCorrect : Correct originalCode16Data :=
  check_sound originalCode16SemanticChecked

theorem originalCode16SemanticSource : Denotes originalCode16Json originalCode16Data ∧
    Correct originalCode16Data := ⟨originalCode16Denotes,originalCode16SemanticCorrect⟩

theorem originalCode16SemanticCovers (k : Key)
    (hk : k∈expectedKeys originalCode16Data.sectors) :
    ∃ r∈originalCode16Data.records,r.key=k ∧ RecordCorrect originalCode16Data r :=
  originalCode16SemanticCorrect.covers hk

end SixBirdsQGGR.Certificate.Recovery
