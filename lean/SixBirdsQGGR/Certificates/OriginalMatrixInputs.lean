import SixBirdsQGGR.Certificates.MatrixChecker

-- Generated original JSON ASTs and exact coordinate expectations.
-- Byte→AST conversion is external provenance, not a JSON text parser theorem.
-- physics_atlas/wp1_center_join/runs/p1_exact_v1/code8_recovery.json SHA256 0b7ab6a6f7532582319555a4b147f463ff9ad4138e067dfa96c049af7c1217e8
-- physics_atlas/wp1_center_join/runs/p1_exact_v1/code16_recovery.json SHA256 f7205e0cd0d9b276de6eade7d3db2b207d16b0a3a3eb3f2ae6b7a95458e5262d
-- physics_atlas/wp3_modular_cut/runs/p22_q5_v1/certificate.json SHA256 6b7234737e7ec2a22188ff5370a6ccc9b5954f56552018a879d740cb7e02d6cd
open Lean
namespace SixBirdsQGGR.Certificates
open Certificate
set_option maxRecDepth 30000
set_option maxHeartbeats 0

-- code8_recovery.json:encoding
def originalMatrixJson0 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(36:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(0:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(1:ℤ),0⟩),(Json.num ⟨(1:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(6:ℤ),0⟩),(Json.num ⟨(2:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(7:ℤ),0⟩),(Json.num ⟨(3:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(14:ℤ),0⟩),(Json.num ⟨(4:ℤ),0⟩),(Json.arr #[(Json.str "0"),(Json.str "1/2"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(16:ℤ),0⟩),(Json.num ⟨(5:ℤ),0⟩),(Json.arr #[(Json.str "0"),(Json.str "1/2"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(21:ℤ),0⟩),(Json.num ⟨(4:ℤ),0⟩),(Json.arr #[(Json.str "0"),(Json.str "1/2"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(23:ℤ),0⟩),(Json.num ⟨(5:ℤ),0⟩),(Json.arr #[(Json.str "0"),(Json.str "1/2"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(26:ℤ),0⟩),(Json.num ⟨(6:ℤ),0⟩),(Json.arr #[(Json.str "0"),(Json.str "1/2"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(28:ℤ),0⟩),(Json.num ⟨(7:ℤ),0⟩),(Json.arr #[(Json.str "0"),(Json.str "1/2"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(33:ℤ),0⟩),(Json.num ⟨(6:ℤ),0⟩),(Json.arr #[(Json.str "0"),(Json.str "1/2"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(35:ℤ),0⟩),(Json.num ⟨(7:ℤ),0⟩),(Json.arr #[(Json.str "0"),(Json.str "1/2"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData0 : SparseData := ⟨36,8,[⟨0,0,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨1,1,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨6,2,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨7,3,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨14,4,⟨(0/1:ℚ),(1/2:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨16,5,⟨(0/1:ℚ),(1/2:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨21,4,⟨(0/1:ℚ),(1/2:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨23,5,⟨(0/1:ℚ),(1/2:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨26,6,⟨(0/1:ℚ),(1/2:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨28,7,⟨(0/1:ℚ),(1/2:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨33,6,⟨(0/1:ℚ),(1/2:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨35,7,⟨(0/1:ℚ),(1/2:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode0 : matrix? originalMatrixJson0=some originalMatrixData0 := by decide +kernel

-- code8_recovery.json:recoveries/0/logical
def originalMatrixJson1 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(0:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(1:ℤ),0⟩),(Json.num ⟨(1:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData1 : SparseData := ⟨8,8,[⟨0,0,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨1,1,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode1 : matrix? originalMatrixJson1=some originalMatrixData1 := by decide +kernel

-- code8_recovery.json:recoveries/0/physical
def originalMatrixJson2 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(6:ℤ),0⟩),(Json.num ⟨(6:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(0:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData2 : SparseData := ⟨6,6,[⟨0,0,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode2 : matrix? originalMatrixJson2=some originalMatrixData2 := by decide +kernel

-- code8_recovery.json:recoveries/1/logical
def originalMatrixJson3 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(0:ℤ),0⟩),(Json.num ⟨(2:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(1:ℤ),0⟩),(Json.num ⟨(3:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData3 : SparseData := ⟨8,8,[⟨0,2,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨1,3,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode3 : matrix? originalMatrixJson3=some originalMatrixData3 := by decide +kernel

-- code8_recovery.json:recoveries/1/physical
def originalMatrixJson4 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(6:ℤ),0⟩),(Json.num ⟨(6:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(0:ℤ),0⟩),(Json.num ⟨(1:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData4 : SparseData := ⟨6,6,[⟨0,1,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode4 : matrix? originalMatrixJson4=some originalMatrixData4 := by decide +kernel

-- code8_recovery.json:recoveries/2/logical
def originalMatrixJson5 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(2:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(3:ℤ),0⟩),(Json.num ⟨(1:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData5 : SparseData := ⟨8,8,[⟨2,0,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨3,1,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode5 : matrix? originalMatrixJson5=some originalMatrixData5 := by decide +kernel

-- code8_recovery.json:recoveries/2/physical
def originalMatrixJson6 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(6:ℤ),0⟩),(Json.num ⟨(6:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(1:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData6 : SparseData := ⟨6,6,[⟨1,0,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode6 : matrix? originalMatrixJson6=some originalMatrixData6 := by decide +kernel

-- code8_recovery.json:recoveries/3/logical
def originalMatrixJson7 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(2:ℤ),0⟩),(Json.num ⟨(2:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(3:ℤ),0⟩),(Json.num ⟨(3:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData7 : SparseData := ⟨8,8,[⟨2,2,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨3,3,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode7 : matrix? originalMatrixJson7=some originalMatrixData7 := by decide +kernel

-- code8_recovery.json:recoveries/3/physical
def originalMatrixJson8 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(6:ℤ),0⟩),(Json.num ⟨(6:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(1:ℤ),0⟩),(Json.num ⟨(1:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData8 : SparseData := ⟨6,6,[⟨1,1,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode8 : matrix? originalMatrixJson8=some originalMatrixData8 := by decide +kernel

-- code8_recovery.json:recoveries/4/logical
def originalMatrixJson9 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(4:ℤ),0⟩),(Json.num ⟨(4:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(5:ℤ),0⟩),(Json.num ⟨(5:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData9 : SparseData := ⟨8,8,[⟨4,4,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨5,5,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode9 : matrix? originalMatrixJson9=some originalMatrixData9 := by decide +kernel

-- code8_recovery.json:recoveries/4/physical
def originalMatrixJson10 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(6:ℤ),0⟩),(Json.num ⟨(6:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(2:ℤ),0⟩),(Json.num ⟨(2:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(3:ℤ),0⟩),(Json.num ⟨(3:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData10 : SparseData := ⟨6,6,[⟨2,2,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨3,3,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode10 : matrix? originalMatrixJson10=some originalMatrixData10 := by decide +kernel

-- code8_recovery.json:recoveries/5/logical
def originalMatrixJson11 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(4:ℤ),0⟩),(Json.num ⟨(6:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(5:ℤ),0⟩),(Json.num ⟨(7:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData11 : SparseData := ⟨8,8,[⟨4,6,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨5,7,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode11 : matrix? originalMatrixJson11=some originalMatrixData11 := by decide +kernel

-- code8_recovery.json:recoveries/5/physical
def originalMatrixJson12 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(6:ℤ),0⟩),(Json.num ⟨(6:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(2:ℤ),0⟩),(Json.num ⟨(4:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(3:ℤ),0⟩),(Json.num ⟨(5:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData12 : SparseData := ⟨6,6,[⟨2,4,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨3,5,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode12 : matrix? originalMatrixJson12=some originalMatrixData12 := by decide +kernel

-- code8_recovery.json:recoveries/6/logical
def originalMatrixJson13 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(6:ℤ),0⟩),(Json.num ⟨(4:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(7:ℤ),0⟩),(Json.num ⟨(5:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData13 : SparseData := ⟨8,8,[⟨6,4,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨7,5,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode13 : matrix? originalMatrixJson13=some originalMatrixData13 := by decide +kernel

-- code8_recovery.json:recoveries/6/physical
def originalMatrixJson14 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(6:ℤ),0⟩),(Json.num ⟨(6:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(4:ℤ),0⟩),(Json.num ⟨(2:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(5:ℤ),0⟩),(Json.num ⟨(3:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData14 : SparseData := ⟨6,6,[⟨4,2,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨5,3,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode14 : matrix? originalMatrixJson14=some originalMatrixData14 := by decide +kernel

-- code8_recovery.json:recoveries/7/logical
def originalMatrixJson15 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(6:ℤ),0⟩),(Json.num ⟨(6:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(7:ℤ),0⟩),(Json.num ⟨(7:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData15 : SparseData := ⟨8,8,[⟨6,6,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨7,7,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode15 : matrix? originalMatrixJson15=some originalMatrixData15 := by decide +kernel

-- code8_recovery.json:recoveries/7/physical
def originalMatrixJson16 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(6:ℤ),0⟩),(Json.num ⟨(6:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(4:ℤ),0⟩),(Json.num ⟨(4:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(5:ℤ),0⟩),(Json.num ⟨(5:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData16 : SparseData := ⟨6,6,[⟨4,4,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨5,5,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode16 : matrix? originalMatrixJson16=some originalMatrixData16 := by decide +kernel

-- code8_recovery.json:recoveries/8/logical
def originalMatrixJson17 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(0:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(2:ℤ),0⟩),(Json.num ⟨(2:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData17 : SparseData := ⟨8,8,[⟨0,0,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨2,2,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode17 : matrix? originalMatrixJson17=some originalMatrixData17 := by decide +kernel

-- code8_recovery.json:recoveries/8/physical
def originalMatrixJson18 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(6:ℤ),0⟩),(Json.num ⟨(6:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(0:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData18 : SparseData := ⟨6,6,[⟨0,0,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode18 : matrix? originalMatrixJson18=some originalMatrixData18 := by decide +kernel

-- code8_recovery.json:recoveries/9/logical
def originalMatrixJson19 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(0:ℤ),0⟩),(Json.num ⟨(1:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(2:ℤ),0⟩),(Json.num ⟨(3:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData19 : SparseData := ⟨8,8,[⟨0,1,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨2,3,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode19 : matrix? originalMatrixJson19=some originalMatrixData19 := by decide +kernel

-- code8_recovery.json:recoveries/9/physical
def originalMatrixJson20 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(6:ℤ),0⟩),(Json.num ⟨(6:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(0:ℤ),0⟩),(Json.num ⟨(1:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData20 : SparseData := ⟨6,6,[⟨0,1,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode20 : matrix? originalMatrixJson20=some originalMatrixData20 := by decide +kernel

-- code8_recovery.json:recoveries/10/logical
def originalMatrixJson21 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(1:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(3:ℤ),0⟩),(Json.num ⟨(2:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData21 : SparseData := ⟨8,8,[⟨1,0,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨3,2,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode21 : matrix? originalMatrixJson21=some originalMatrixData21 := by decide +kernel

-- code8_recovery.json:recoveries/10/physical
def originalMatrixJson22 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(6:ℤ),0⟩),(Json.num ⟨(6:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(1:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData22 : SparseData := ⟨6,6,[⟨1,0,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode22 : matrix? originalMatrixJson22=some originalMatrixData22 := by decide +kernel

-- code8_recovery.json:recoveries/11/logical
def originalMatrixJson23 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(1:ℤ),0⟩),(Json.num ⟨(1:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(3:ℤ),0⟩),(Json.num ⟨(3:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData23 : SparseData := ⟨8,8,[⟨1,1,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨3,3,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode23 : matrix? originalMatrixJson23=some originalMatrixData23 := by decide +kernel

-- code8_recovery.json:recoveries/11/physical
def originalMatrixJson24 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(6:ℤ),0⟩),(Json.num ⟨(6:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(1:ℤ),0⟩),(Json.num ⟨(1:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData24 : SparseData := ⟨6,6,[⟨1,1,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode24 : matrix? originalMatrixJson24=some originalMatrixData24 := by decide +kernel

-- code8_recovery.json:recoveries/12/logical
def originalMatrixJson25 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(4:ℤ),0⟩),(Json.num ⟨(4:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(6:ℤ),0⟩),(Json.num ⟨(6:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData25 : SparseData := ⟨8,8,[⟨4,4,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨6,6,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode25 : matrix? originalMatrixJson25=some originalMatrixData25 := by decide +kernel

-- code8_recovery.json:recoveries/12/physical
def originalMatrixJson26 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(6:ℤ),0⟩),(Json.num ⟨(6:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(2:ℤ),0⟩),(Json.num ⟨(2:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(3:ℤ),0⟩),(Json.num ⟨(3:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData26 : SparseData := ⟨6,6,[⟨2,2,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨3,3,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode26 : matrix? originalMatrixJson26=some originalMatrixData26 := by decide +kernel

-- code8_recovery.json:recoveries/13/logical
def originalMatrixJson27 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(4:ℤ),0⟩),(Json.num ⟨(5:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(6:ℤ),0⟩),(Json.num ⟨(7:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData27 : SparseData := ⟨8,8,[⟨4,5,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨6,7,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode27 : matrix? originalMatrixJson27=some originalMatrixData27 := by decide +kernel

-- code8_recovery.json:recoveries/13/physical
def originalMatrixJson28 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(6:ℤ),0⟩),(Json.num ⟨(6:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(2:ℤ),0⟩),(Json.num ⟨(4:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(3:ℤ),0⟩),(Json.num ⟨(5:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData28 : SparseData := ⟨6,6,[⟨2,4,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨3,5,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode28 : matrix? originalMatrixJson28=some originalMatrixData28 := by decide +kernel

-- code8_recovery.json:recoveries/14/logical
def originalMatrixJson29 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(5:ℤ),0⟩),(Json.num ⟨(4:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(7:ℤ),0⟩),(Json.num ⟨(6:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData29 : SparseData := ⟨8,8,[⟨5,4,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨7,6,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode29 : matrix? originalMatrixJson29=some originalMatrixData29 := by decide +kernel

-- code8_recovery.json:recoveries/14/physical
def originalMatrixJson30 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(6:ℤ),0⟩),(Json.num ⟨(6:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(4:ℤ),0⟩),(Json.num ⟨(2:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(5:ℤ),0⟩),(Json.num ⟨(3:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData30 : SparseData := ⟨6,6,[⟨4,2,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨5,3,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode30 : matrix? originalMatrixJson30=some originalMatrixData30 := by decide +kernel

-- code8_recovery.json:recoveries/15/logical
def originalMatrixJson31 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(5:ℤ),0⟩),(Json.num ⟨(5:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(7:ℤ),0⟩),(Json.num ⟨(7:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData31 : SparseData := ⟨8,8,[⟨5,5,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨7,7,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode31 : matrix? originalMatrixJson31=some originalMatrixData31 := by decide +kernel

-- code8_recovery.json:recoveries/15/physical
def originalMatrixJson32 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(6:ℤ),0⟩),(Json.num ⟨(6:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(4:ℤ),0⟩),(Json.num ⟨(4:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(5:ℤ),0⟩),(Json.num ⟨(5:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData32 : SparseData := ⟨6,6,[⟨4,4,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨5,5,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode32 : matrix? originalMatrixJson32=some originalMatrixData32 := by decide +kernel

-- code16_recovery.json:encoding
def originalMatrixJson33 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(64:ℤ),0⟩),(Json.num ⟨(16:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(0:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(1:ℤ),0⟩),(Json.num ⟨(1:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(2:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(9:ℤ),0⟩),(Json.num ⟨(3:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(18:ℤ),0⟩),(Json.num ⟨(4:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(19:ℤ),0⟩),(Json.num ⟨(5:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(26:ℤ),0⟩),(Json.num ⟨(6:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(27:ℤ),0⟩),(Json.num ⟨(7:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(36:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(37:ℤ),0⟩),(Json.num ⟨(9:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(44:ℤ),0⟩),(Json.num ⟨(10:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(45:ℤ),0⟩),(Json.num ⟨(11:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(54:ℤ),0⟩),(Json.num ⟨(12:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(55:ℤ),0⟩),(Json.num ⟨(13:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(62:ℤ),0⟩),(Json.num ⟨(14:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(63:ℤ),0⟩),(Json.num ⟨(15:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData33 : SparseData := ⟨64,16,[⟨0,0,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨1,1,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨8,2,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨9,3,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨18,4,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨19,5,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨26,6,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨27,7,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨36,8,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨37,9,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨44,10,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨45,11,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨54,12,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨55,13,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨62,14,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨63,15,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode33 : matrix? originalMatrixJson33=some originalMatrixData33 := by decide +kernel

-- code16_recovery.json:recoveries/0/logical
def originalMatrixJson34 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(16:ℤ),0⟩),(Json.num ⟨(16:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(0:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(1:ℤ),0⟩),(Json.num ⟨(1:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData34 : SparseData := ⟨16,16,[⟨0,0,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨1,1,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode34 : matrix? originalMatrixJson34=some originalMatrixData34 := by decide +kernel

-- code16_recovery.json:recoveries/0/physical
def originalMatrixJson35 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(0:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData35 : SparseData := ⟨8,8,[⟨0,0,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode35 : matrix? originalMatrixJson35=some originalMatrixData35 := by decide +kernel

-- code16_recovery.json:recoveries/1/logical
def originalMatrixJson36 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(16:ℤ),0⟩),(Json.num ⟨(16:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(0:ℤ),0⟩),(Json.num ⟨(2:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(1:ℤ),0⟩),(Json.num ⟨(3:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData36 : SparseData := ⟨16,16,[⟨0,2,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨1,3,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode36 : matrix? originalMatrixJson36=some originalMatrixData36 := by decide +kernel

-- code16_recovery.json:recoveries/1/physical
def originalMatrixJson37 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(0:ℤ),0⟩),(Json.num ⟨(1:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData37 : SparseData := ⟨8,8,[⟨0,1,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode37 : matrix? originalMatrixJson37=some originalMatrixData37 := by decide +kernel

-- code16_recovery.json:recoveries/2/logical
def originalMatrixJson38 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(16:ℤ),0⟩),(Json.num ⟨(16:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(2:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(3:ℤ),0⟩),(Json.num ⟨(1:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData38 : SparseData := ⟨16,16,[⟨2,0,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨3,1,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode38 : matrix? originalMatrixJson38=some originalMatrixData38 := by decide +kernel

-- code16_recovery.json:recoveries/2/physical
def originalMatrixJson39 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(1:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData39 : SparseData := ⟨8,8,[⟨1,0,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode39 : matrix? originalMatrixJson39=some originalMatrixData39 := by decide +kernel

-- code16_recovery.json:recoveries/3/logical
def originalMatrixJson40 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(16:ℤ),0⟩),(Json.num ⟨(16:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(2:ℤ),0⟩),(Json.num ⟨(2:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(3:ℤ),0⟩),(Json.num ⟨(3:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData40 : SparseData := ⟨16,16,[⟨2,2,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨3,3,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode40 : matrix? originalMatrixJson40=some originalMatrixData40 := by decide +kernel

-- code16_recovery.json:recoveries/3/physical
def originalMatrixJson41 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(1:ℤ),0⟩),(Json.num ⟨(1:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData41 : SparseData := ⟨8,8,[⟨1,1,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode41 : matrix? originalMatrixJson41=some originalMatrixData41 := by decide +kernel

-- code16_recovery.json:recoveries/4/logical
def originalMatrixJson42 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(16:ℤ),0⟩),(Json.num ⟨(16:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(4:ℤ),0⟩),(Json.num ⟨(4:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(5:ℤ),0⟩),(Json.num ⟨(5:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData42 : SparseData := ⟨16,16,[⟨4,4,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨5,5,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode42 : matrix? originalMatrixJson42=some originalMatrixData42 := by decide +kernel

-- code16_recovery.json:recoveries/4/physical
def originalMatrixJson43 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(2:ℤ),0⟩),(Json.num ⟨(2:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData43 : SparseData := ⟨8,8,[⟨2,2,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode43 : matrix? originalMatrixJson43=some originalMatrixData43 := by decide +kernel

-- code16_recovery.json:recoveries/5/logical
def originalMatrixJson44 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(16:ℤ),0⟩),(Json.num ⟨(16:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(4:ℤ),0⟩),(Json.num ⟨(6:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(5:ℤ),0⟩),(Json.num ⟨(7:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData44 : SparseData := ⟨16,16,[⟨4,6,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨5,7,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode44 : matrix? originalMatrixJson44=some originalMatrixData44 := by decide +kernel

-- code16_recovery.json:recoveries/5/physical
def originalMatrixJson45 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(2:ℤ),0⟩),(Json.num ⟨(3:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData45 : SparseData := ⟨8,8,[⟨2,3,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode45 : matrix? originalMatrixJson45=some originalMatrixData45 := by decide +kernel

-- code16_recovery.json:recoveries/6/logical
def originalMatrixJson46 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(16:ℤ),0⟩),(Json.num ⟨(16:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(6:ℤ),0⟩),(Json.num ⟨(4:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(7:ℤ),0⟩),(Json.num ⟨(5:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData46 : SparseData := ⟨16,16,[⟨6,4,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨7,5,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode46 : matrix? originalMatrixJson46=some originalMatrixData46 := by decide +kernel

-- code16_recovery.json:recoveries/6/physical
def originalMatrixJson47 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(3:ℤ),0⟩),(Json.num ⟨(2:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData47 : SparseData := ⟨8,8,[⟨3,2,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode47 : matrix? originalMatrixJson47=some originalMatrixData47 := by decide +kernel

-- code16_recovery.json:recoveries/7/logical
def originalMatrixJson48 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(16:ℤ),0⟩),(Json.num ⟨(16:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(6:ℤ),0⟩),(Json.num ⟨(6:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(7:ℤ),0⟩),(Json.num ⟨(7:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData48 : SparseData := ⟨16,16,[⟨6,6,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨7,7,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode48 : matrix? originalMatrixJson48=some originalMatrixData48 := by decide +kernel

-- code16_recovery.json:recoveries/7/physical
def originalMatrixJson49 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(3:ℤ),0⟩),(Json.num ⟨(3:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData49 : SparseData := ⟨8,8,[⟨3,3,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode49 : matrix? originalMatrixJson49=some originalMatrixData49 := by decide +kernel

-- code16_recovery.json:recoveries/8/logical
def originalMatrixJson50 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(16:ℤ),0⟩),(Json.num ⟨(16:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(9:ℤ),0⟩),(Json.num ⟨(9:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData50 : SparseData := ⟨16,16,[⟨8,8,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨9,9,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode50 : matrix? originalMatrixJson50=some originalMatrixData50 := by decide +kernel

-- code16_recovery.json:recoveries/8/physical
def originalMatrixJson51 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(4:ℤ),0⟩),(Json.num ⟨(4:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData51 : SparseData := ⟨8,8,[⟨4,4,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode51 : matrix? originalMatrixJson51=some originalMatrixData51 := by decide +kernel

-- code16_recovery.json:recoveries/9/logical
def originalMatrixJson52 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(16:ℤ),0⟩),(Json.num ⟨(16:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(10:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(9:ℤ),0⟩),(Json.num ⟨(11:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData52 : SparseData := ⟨16,16,[⟨8,10,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨9,11,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode52 : matrix? originalMatrixJson52=some originalMatrixData52 := by decide +kernel

-- code16_recovery.json:recoveries/9/physical
def originalMatrixJson53 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(4:ℤ),0⟩),(Json.num ⟨(5:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData53 : SparseData := ⟨8,8,[⟨4,5,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode53 : matrix? originalMatrixJson53=some originalMatrixData53 := by decide +kernel

-- code16_recovery.json:recoveries/10/logical
def originalMatrixJson54 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(16:ℤ),0⟩),(Json.num ⟨(16:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(10:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(11:ℤ),0⟩),(Json.num ⟨(9:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData54 : SparseData := ⟨16,16,[⟨10,8,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨11,9,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode54 : matrix? originalMatrixJson54=some originalMatrixData54 := by decide +kernel

-- code16_recovery.json:recoveries/10/physical
def originalMatrixJson55 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(5:ℤ),0⟩),(Json.num ⟨(4:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData55 : SparseData := ⟨8,8,[⟨5,4,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode55 : matrix? originalMatrixJson55=some originalMatrixData55 := by decide +kernel

-- code16_recovery.json:recoveries/11/logical
def originalMatrixJson56 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(16:ℤ),0⟩),(Json.num ⟨(16:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(10:ℤ),0⟩),(Json.num ⟨(10:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(11:ℤ),0⟩),(Json.num ⟨(11:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData56 : SparseData := ⟨16,16,[⟨10,10,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨11,11,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode56 : matrix? originalMatrixJson56=some originalMatrixData56 := by decide +kernel

-- code16_recovery.json:recoveries/11/physical
def originalMatrixJson57 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(5:ℤ),0⟩),(Json.num ⟨(5:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData57 : SparseData := ⟨8,8,[⟨5,5,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode57 : matrix? originalMatrixJson57=some originalMatrixData57 := by decide +kernel

-- code16_recovery.json:recoveries/12/logical
def originalMatrixJson58 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(16:ℤ),0⟩),(Json.num ⟨(16:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(12:ℤ),0⟩),(Json.num ⟨(12:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(13:ℤ),0⟩),(Json.num ⟨(13:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData58 : SparseData := ⟨16,16,[⟨12,12,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨13,13,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode58 : matrix? originalMatrixJson58=some originalMatrixData58 := by decide +kernel

-- code16_recovery.json:recoveries/12/physical
def originalMatrixJson59 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(6:ℤ),0⟩),(Json.num ⟨(6:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData59 : SparseData := ⟨8,8,[⟨6,6,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode59 : matrix? originalMatrixJson59=some originalMatrixData59 := by decide +kernel

-- code16_recovery.json:recoveries/13/logical
def originalMatrixJson60 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(16:ℤ),0⟩),(Json.num ⟨(16:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(12:ℤ),0⟩),(Json.num ⟨(14:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(13:ℤ),0⟩),(Json.num ⟨(15:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData60 : SparseData := ⟨16,16,[⟨12,14,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨13,15,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode60 : matrix? originalMatrixJson60=some originalMatrixData60 := by decide +kernel

-- code16_recovery.json:recoveries/13/physical
def originalMatrixJson61 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(6:ℤ),0⟩),(Json.num ⟨(7:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData61 : SparseData := ⟨8,8,[⟨6,7,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode61 : matrix? originalMatrixJson61=some originalMatrixData61 := by decide +kernel

-- code16_recovery.json:recoveries/14/logical
def originalMatrixJson62 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(16:ℤ),0⟩),(Json.num ⟨(16:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(14:ℤ),0⟩),(Json.num ⟨(12:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(15:ℤ),0⟩),(Json.num ⟨(13:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData62 : SparseData := ⟨16,16,[⟨14,12,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨15,13,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode62 : matrix? originalMatrixJson62=some originalMatrixData62 := by decide +kernel

-- code16_recovery.json:recoveries/14/physical
def originalMatrixJson63 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(7:ℤ),0⟩),(Json.num ⟨(6:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData63 : SparseData := ⟨8,8,[⟨7,6,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode63 : matrix? originalMatrixJson63=some originalMatrixData63 := by decide +kernel

-- code16_recovery.json:recoveries/15/logical
def originalMatrixJson64 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(16:ℤ),0⟩),(Json.num ⟨(16:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(14:ℤ),0⟩),(Json.num ⟨(14:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(15:ℤ),0⟩),(Json.num ⟨(15:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData64 : SparseData := ⟨16,16,[⟨14,14,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨15,15,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode64 : matrix? originalMatrixJson64=some originalMatrixData64 := by decide +kernel

-- code16_recovery.json:recoveries/15/physical
def originalMatrixJson65 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(7:ℤ),0⟩),(Json.num ⟨(7:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData65 : SparseData := ⟨8,8,[⟨7,7,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode65 : matrix? originalMatrixJson65=some originalMatrixData65 := by decide +kernel

-- code16_recovery.json:recoveries/16/logical
def originalMatrixJson66 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(16:ℤ),0⟩),(Json.num ⟨(16:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(0:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(2:ℤ),0⟩),(Json.num ⟨(2:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData66 : SparseData := ⟨16,16,[⟨0,0,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨2,2,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode66 : matrix? originalMatrixJson66=some originalMatrixData66 := by decide +kernel

-- code16_recovery.json:recoveries/16/physical
def originalMatrixJson67 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(0:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData67 : SparseData := ⟨8,8,[⟨0,0,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode67 : matrix? originalMatrixJson67=some originalMatrixData67 := by decide +kernel

-- code16_recovery.json:recoveries/17/logical
def originalMatrixJson68 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(16:ℤ),0⟩),(Json.num ⟨(16:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(0:ℤ),0⟩),(Json.num ⟨(1:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(2:ℤ),0⟩),(Json.num ⟨(3:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData68 : SparseData := ⟨16,16,[⟨0,1,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨2,3,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode68 : matrix? originalMatrixJson68=some originalMatrixData68 := by decide +kernel

-- code16_recovery.json:recoveries/17/physical
def originalMatrixJson69 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(0:ℤ),0⟩),(Json.num ⟨(1:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData69 : SparseData := ⟨8,8,[⟨0,1,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode69 : matrix? originalMatrixJson69=some originalMatrixData69 := by decide +kernel

-- code16_recovery.json:recoveries/18/logical
def originalMatrixJson70 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(16:ℤ),0⟩),(Json.num ⟨(16:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(1:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(3:ℤ),0⟩),(Json.num ⟨(2:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData70 : SparseData := ⟨16,16,[⟨1,0,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨3,2,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode70 : matrix? originalMatrixJson70=some originalMatrixData70 := by decide +kernel

-- code16_recovery.json:recoveries/18/physical
def originalMatrixJson71 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(1:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData71 : SparseData := ⟨8,8,[⟨1,0,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode71 : matrix? originalMatrixJson71=some originalMatrixData71 := by decide +kernel

-- code16_recovery.json:recoveries/19/logical
def originalMatrixJson72 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(16:ℤ),0⟩),(Json.num ⟨(16:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(1:ℤ),0⟩),(Json.num ⟨(1:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(3:ℤ),0⟩),(Json.num ⟨(3:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData72 : SparseData := ⟨16,16,[⟨1,1,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨3,3,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode72 : matrix? originalMatrixJson72=some originalMatrixData72 := by decide +kernel

-- code16_recovery.json:recoveries/19/physical
def originalMatrixJson73 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(1:ℤ),0⟩),(Json.num ⟨(1:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData73 : SparseData := ⟨8,8,[⟨1,1,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode73 : matrix? originalMatrixJson73=some originalMatrixData73 := by decide +kernel

-- code16_recovery.json:recoveries/20/logical
def originalMatrixJson74 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(16:ℤ),0⟩),(Json.num ⟨(16:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(4:ℤ),0⟩),(Json.num ⟨(4:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(6:ℤ),0⟩),(Json.num ⟨(6:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData74 : SparseData := ⟨16,16,[⟨4,4,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨6,6,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode74 : matrix? originalMatrixJson74=some originalMatrixData74 := by decide +kernel

-- code16_recovery.json:recoveries/20/physical
def originalMatrixJson75 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(2:ℤ),0⟩),(Json.num ⟨(2:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData75 : SparseData := ⟨8,8,[⟨2,2,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode75 : matrix? originalMatrixJson75=some originalMatrixData75 := by decide +kernel

-- code16_recovery.json:recoveries/21/logical
def originalMatrixJson76 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(16:ℤ),0⟩),(Json.num ⟨(16:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(4:ℤ),0⟩),(Json.num ⟨(5:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(6:ℤ),0⟩),(Json.num ⟨(7:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData76 : SparseData := ⟨16,16,[⟨4,5,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨6,7,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode76 : matrix? originalMatrixJson76=some originalMatrixData76 := by decide +kernel

-- code16_recovery.json:recoveries/21/physical
def originalMatrixJson77 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(2:ℤ),0⟩),(Json.num ⟨(3:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData77 : SparseData := ⟨8,8,[⟨2,3,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode77 : matrix? originalMatrixJson77=some originalMatrixData77 := by decide +kernel

-- code16_recovery.json:recoveries/22/logical
def originalMatrixJson78 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(16:ℤ),0⟩),(Json.num ⟨(16:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(5:ℤ),0⟩),(Json.num ⟨(4:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(7:ℤ),0⟩),(Json.num ⟨(6:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData78 : SparseData := ⟨16,16,[⟨5,4,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨7,6,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode78 : matrix? originalMatrixJson78=some originalMatrixData78 := by decide +kernel

-- code16_recovery.json:recoveries/22/physical
def originalMatrixJson79 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(3:ℤ),0⟩),(Json.num ⟨(2:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData79 : SparseData := ⟨8,8,[⟨3,2,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode79 : matrix? originalMatrixJson79=some originalMatrixData79 := by decide +kernel

-- code16_recovery.json:recoveries/23/logical
def originalMatrixJson80 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(16:ℤ),0⟩),(Json.num ⟨(16:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(5:ℤ),0⟩),(Json.num ⟨(5:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(7:ℤ),0⟩),(Json.num ⟨(7:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData80 : SparseData := ⟨16,16,[⟨5,5,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨7,7,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode80 : matrix? originalMatrixJson80=some originalMatrixData80 := by decide +kernel

-- code16_recovery.json:recoveries/23/physical
def originalMatrixJson81 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(3:ℤ),0⟩),(Json.num ⟨(3:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData81 : SparseData := ⟨8,8,[⟨3,3,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode81 : matrix? originalMatrixJson81=some originalMatrixData81 := by decide +kernel

-- code16_recovery.json:recoveries/24/logical
def originalMatrixJson82 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(16:ℤ),0⟩),(Json.num ⟨(16:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(10:ℤ),0⟩),(Json.num ⟨(10:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData82 : SparseData := ⟨16,16,[⟨8,8,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨10,10,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode82 : matrix? originalMatrixJson82=some originalMatrixData82 := by decide +kernel

-- code16_recovery.json:recoveries/24/physical
def originalMatrixJson83 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(4:ℤ),0⟩),(Json.num ⟨(4:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData83 : SparseData := ⟨8,8,[⟨4,4,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode83 : matrix? originalMatrixJson83=some originalMatrixData83 := by decide +kernel

-- code16_recovery.json:recoveries/25/logical
def originalMatrixJson84 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(16:ℤ),0⟩),(Json.num ⟨(16:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(9:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(10:ℤ),0⟩),(Json.num ⟨(11:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData84 : SparseData := ⟨16,16,[⟨8,9,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨10,11,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode84 : matrix? originalMatrixJson84=some originalMatrixData84 := by decide +kernel

-- code16_recovery.json:recoveries/25/physical
def originalMatrixJson85 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(4:ℤ),0⟩),(Json.num ⟨(5:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData85 : SparseData := ⟨8,8,[⟨4,5,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode85 : matrix? originalMatrixJson85=some originalMatrixData85 := by decide +kernel

-- code16_recovery.json:recoveries/26/logical
def originalMatrixJson86 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(16:ℤ),0⟩),(Json.num ⟨(16:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(9:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(11:ℤ),0⟩),(Json.num ⟨(10:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData86 : SparseData := ⟨16,16,[⟨9,8,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨11,10,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode86 : matrix? originalMatrixJson86=some originalMatrixData86 := by decide +kernel

-- code16_recovery.json:recoveries/26/physical
def originalMatrixJson87 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(5:ℤ),0⟩),(Json.num ⟨(4:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData87 : SparseData := ⟨8,8,[⟨5,4,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode87 : matrix? originalMatrixJson87=some originalMatrixData87 := by decide +kernel

-- code16_recovery.json:recoveries/27/logical
def originalMatrixJson88 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(16:ℤ),0⟩),(Json.num ⟨(16:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(9:ℤ),0⟩),(Json.num ⟨(9:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(11:ℤ),0⟩),(Json.num ⟨(11:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData88 : SparseData := ⟨16,16,[⟨9,9,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨11,11,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode88 : matrix? originalMatrixJson88=some originalMatrixData88 := by decide +kernel

-- code16_recovery.json:recoveries/27/physical
def originalMatrixJson89 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(5:ℤ),0⟩),(Json.num ⟨(5:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData89 : SparseData := ⟨8,8,[⟨5,5,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode89 : matrix? originalMatrixJson89=some originalMatrixData89 := by decide +kernel

-- code16_recovery.json:recoveries/28/logical
def originalMatrixJson90 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(16:ℤ),0⟩),(Json.num ⟨(16:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(12:ℤ),0⟩),(Json.num ⟨(12:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(14:ℤ),0⟩),(Json.num ⟨(14:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData90 : SparseData := ⟨16,16,[⟨12,12,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨14,14,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode90 : matrix? originalMatrixJson90=some originalMatrixData90 := by decide +kernel

-- code16_recovery.json:recoveries/28/physical
def originalMatrixJson91 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(6:ℤ),0⟩),(Json.num ⟨(6:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData91 : SparseData := ⟨8,8,[⟨6,6,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode91 : matrix? originalMatrixJson91=some originalMatrixData91 := by decide +kernel

-- code16_recovery.json:recoveries/29/logical
def originalMatrixJson92 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(16:ℤ),0⟩),(Json.num ⟨(16:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(12:ℤ),0⟩),(Json.num ⟨(13:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(14:ℤ),0⟩),(Json.num ⟨(15:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData92 : SparseData := ⟨16,16,[⟨12,13,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨14,15,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode92 : matrix? originalMatrixJson92=some originalMatrixData92 := by decide +kernel

-- code16_recovery.json:recoveries/29/physical
def originalMatrixJson93 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(6:ℤ),0⟩),(Json.num ⟨(7:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData93 : SparseData := ⟨8,8,[⟨6,7,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode93 : matrix? originalMatrixJson93=some originalMatrixData93 := by decide +kernel

-- code16_recovery.json:recoveries/30/logical
def originalMatrixJson94 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(16:ℤ),0⟩),(Json.num ⟨(16:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(13:ℤ),0⟩),(Json.num ⟨(12:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(15:ℤ),0⟩),(Json.num ⟨(14:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData94 : SparseData := ⟨16,16,[⟨13,12,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨15,14,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode94 : matrix? originalMatrixJson94=some originalMatrixData94 := by decide +kernel

-- code16_recovery.json:recoveries/30/physical
def originalMatrixJson95 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(7:ℤ),0⟩),(Json.num ⟨(6:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData95 : SparseData := ⟨8,8,[⟨7,6,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode95 : matrix? originalMatrixJson95=some originalMatrixData95 := by decide +kernel

-- code16_recovery.json:recoveries/31/logical
def originalMatrixJson96 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(16:ℤ),0⟩),(Json.num ⟨(16:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(13:ℤ),0⟩),(Json.num ⟨(13:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(15:ℤ),0⟩),(Json.num ⟨(15:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData96 : SparseData := ⟨16,16,[⟨13,13,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨15,15,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode96 : matrix? originalMatrixJson96=some originalMatrixData96 := by decide +kernel

-- code16_recovery.json:recoveries/31/physical
def originalMatrixJson97 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(8:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(7:ℤ),0⟩),(Json.num ⟨(7:ℤ),0⟩),(Json.arr #[(Json.str "1"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData97 : SparseData := ⟨8,8,[⟨7,7,⟨(1/1:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode97 : matrix? originalMatrixJson97=some originalMatrixData97 := by decide +kernel

-- q5:state_amplitudes
def originalMatrixJson98 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(27:ℤ),0⟩),(Json.num ⟨(1:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(0:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "155520/427427"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(1:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "129600/427427"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(2:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "141696/427427"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(3:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "116640/427427"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(4:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "97200/427427"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(5:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "106272/427427"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(6:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "3240/38857"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(7:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "2700/38857"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "2952/38857"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(9:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "103680/427427"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(10:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "86400/427427"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(11:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "94464/427427"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(12:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "77760/427427"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(13:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "64800/427427"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(14:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "70848/427427"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(15:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "2160/38857"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(16:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "1800/38857"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(17:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "1968/38857"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(18:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "99360/427427"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(19:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "82800/427427"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(20:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "90528/427427"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(21:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "74520/427427"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(22:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "62100/427427"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(23:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "67896/427427"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(24:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "2070/38857"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(25:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "1725/38857"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(26:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "1886/38857"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData98 : SparseData := ⟨27,1,[⟨0,0,⟨(155520/427427:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨1,0,⟨(129600/427427:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨2,0,⟨(141696/427427:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨3,0,⟨(116640/427427:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨4,0,⟨(97200/427427:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨5,0,⟨(106272/427427:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨6,0,⟨(3240/38857:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨7,0,⟨(2700/38857:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨8,0,⟨(2952/38857:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨9,0,⟨(103680/427427:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨10,0,⟨(86400/427427:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨11,0,⟨(94464/427427:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨12,0,⟨(77760/427427:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨13,0,⟨(64800/427427:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨14,0,⟨(70848/427427:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨15,0,⟨(2160/38857:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨16,0,⟨(1800/38857:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨17,0,⟨(1968/38857:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨18,0,⟨(99360/427427:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨19,0,⟨(82800/427427:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨20,0,⟨(90528/427427:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨21,0,⟨(74520/427427:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨22,0,⟨(62100/427427:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨23,0,⟨(67896/427427:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨24,0,⟨(2070/38857:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨25,0,⟨(1725/38857:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨26,0,⟨(1886/38857:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode98 : matrix? originalMatrixJson98=some originalMatrixData98 := by decide +kernel

-- q5:state_tangent
def originalMatrixJson99 : Json := Json.mkObj [("shape",Json.arr #[(Json.num ⟨(27:ℤ),0⟩),(Json.num ⟨(1:ℤ),0⟩)]),("entries",Json.arr #[(Json.arr #[(Json.num ⟨(0:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "-20088/2137135"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(1:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "3240/427427"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(2:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "-17712/10685675"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(3:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "-39366/2137135"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(4:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "-1620/427427"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(5:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "-17712/1526525"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(6:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "-27/7930"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(7:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "27/38857"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(8:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "-1476/971425"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(9:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "20304/2137135"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(10:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "7776/427427"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(11:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "141696/10685675"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(12:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "-972/2137135"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(13:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "3132/427427"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(14:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "2952/971425"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(15:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "261/194285"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(16:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "135/38857"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(17:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "2214/971425"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(18:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "-414/305305"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(19:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "3726/427427"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(20:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "33948/10685675"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(21:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "-35397/4274270"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(22:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "207/427427"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(23:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "-45264/10685675"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(24:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "-345/310856"),(Json.str "0"),(Json.str "0"),(Json.str "0")])]),(Json.arr #[(Json.num ⟨(25:ℤ),0⟩),(Json.num ⟨(0:ℤ),0⟩),(Json.arr #[(Json.str "207/155428"),(Json.str "0"),(Json.str "0"),(Json.str "0")])])])]
def originalMatrixData99 : SparseData := ⟨27,1,[⟨0,0,⟨(-20088/2137135:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨1,0,⟨(3240/427427:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨2,0,⟨(-17712/10685675:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨3,0,⟨(-39366/2137135:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨4,0,⟨(-1620/427427:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨5,0,⟨(-17712/1526525:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨6,0,⟨(-27/7930:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨7,0,⟨(27/38857:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨8,0,⟨(-1476/971425:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨9,0,⟨(20304/2137135:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨10,0,⟨(7776/427427:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨11,0,⟨(141696/10685675:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨12,0,⟨(-972/2137135:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨13,0,⟨(3132/427427:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨14,0,⟨(2952/971425:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨15,0,⟨(261/194285:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨16,0,⟨(135/38857:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨17,0,⟨(2214/971425:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨18,0,⟨(-414/305305:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨19,0,⟨(3726/427427:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨20,0,⟨(33948/10685675:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨21,0,⟨(-35397/4274270:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨22,0,⟨(207/427427:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨23,0,⟨(-45264/10685675:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨24,0,⟨(-345/310856:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩,⟨25,0,⟨(207/155428:ℚ),(0/1:ℚ),(0/1:ℚ),(0/1:ℚ)⟩⟩]⟩
theorem originalMatrixDecode99 : matrix? originalMatrixJson99=some originalMatrixData99 := by decide +kernel

end SixBirdsQGGR.Certificates
