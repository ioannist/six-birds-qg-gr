import CutExportBase

/-! SOURCE ONLY: exact original labels/edges/capacities; explicit vertex relabel. -/
open scoped BigOperators
namespace SixBirdsQGGR.CutPartition.Exported.Fiber010
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def originalLabels : Vector String 10 := #v["<<Y:<I0+I3>+I1+I2>+I2>", "<I0+I3>", "B0", "B1", "B2", "B3", "B4", "B5", "B6", "I1"]
def prefixLabels : Vector String 10 := #v["B0", "B1", "B2", "B3", "B4", "B5", "B6", "<<Y:<I0+I3>+I1+I2>+I2>", "<I0+I3>", "I1"]
def terminalLabels : Vector String 7 := #v["B0", "B1", "B2", "B3", "B4", "B5", "B6"]
def edgeLabels : Vector (String × String) 10 := #v[("<<Y:<I0+I3>+I1+I2>+I2>", "<I0+I3>"), ("<<Y:<I0+I3>+I1+I2>+I2>", "B1"), ("<<Y:<I0+I3>+I1+I2>+I2>", "B6"), ("<<Y:<I0+I3>+I1+I2>+I2>", "I1"), ("<I0+I3>", "B2"), ("<I0+I3>", "B3"), ("<I0+I3>", "B4"), ("B0", "I1"), ("B3", "I1"), ("B5", "I1")]
def originalSources : Vector (Fin 10) 10 := #v[0, 0, 0, 0, 1, 1, 1, 2, 5, 7]
def originalTargets : Vector (Fin 10) 10 := #v[1, 3, 8, 9, 4, 5, 6, 9, 9, 9]
def terminalVertices : Vector (Fin 10) 7 := #v[2, 3, 4, 5, 6, 7, 8]
def forward : Vector (Fin 10) 10 := #v[7, 8, 0, 1, 2, 3, 4, 5, 6, 9]
def inverse : Vector (Fin 10) 10 := #v[2, 3, 4, 5, 6, 7, 8, 0, 1, 9]

def originalGraph : CutGraph.Graph (Fin 10) (Fin 10) where
  source := originalSources.get
  target := originalTargets.get
def originalTerminals : Finset (Fin 10) := {2, 3, 4, 5, 6, 7, 8}

def vertexEquiv : Fin 10 ≃ Fin 10 where
  toFun := forward.get
  invFun := inverse.get
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

def graphCode : Codes.GraphCode 7 3 10 where
  sources := #v[7, 7, 7, 7, 8, 8, 8, 0, 3, 5]
  targets := #v[8, 1, 6, 9, 2, 3, 4, 9, 9, 9]

def capacityLeft : Fin 10 → ℚ := ![((2065879297351 : ℚ) / 858993459200), ((1958505087001 : ℚ) / 1717986918400), ((47244640281 : ℚ) / 53687091200), ((2203318256423 : ℚ) / 858993459200), ((850403524633 : ℚ) / 858993459200), ((373662143577 : ℚ) / 858993459200), ((227633266713 : ℚ) / 214748364800), ((3573412790297 : ℚ) / 3435973836800), ((614180334553 : ℚ) / 858993459200), ((22548578309 : ℚ) / 21474836480)]
def capacityRight : Fin 10 → ℚ := ![((37142877801783 : ℚ) / 13743895347200), ((1958505087001 : ℚ) / 1717986918400), ((47244640281 : ℚ) / 53687091200), ((31164283058601 : ℚ) / 13743895347200), ((850403524633 : ℚ) / 858993459200), ((10067403341399 : ℚ) / 13743895347200), ((227633266713 : ℚ) / 214748364800), ((3573412790297 : ℚ) / 3435973836800), ((5738076308681 : ℚ) / 13743895347200), ((22548578309 : ℚ) / 21474836480)]
def direction : Vector ℤ 10 := #v[1, 0, 0, -1, 0, 1, 0, 0, -1, 0]
def step : ℚ := ((4088809044167 : ℚ) / 13743895347200)
def denominator : ℕ := 13743895347200
def left : Vector ℕ 10 := #v[33054068757616, 15668040696008, 12094627911936, 35253092102768, 13606456394128, 5978594297232, 14568529069632, 14293651161188, 9826885352848, 14431090117760]
def right : Vector ℕ 10 := #v[37142877801783, 15668040696008, 12094627911936, 31164283058601, 13606456394128, 10067403341399, 14568529069632, 14293651161188, 5738076308681, 14431090117760]
def maskBits (b : Fin (2 ^ 7)) (j : Fin 7) : Bool :=
  decide (b.val / 2 ^ j.val % 2 = 1)
def originalRegion (b : Fin (2 ^ 7)) : Finset (Fin 10) :=
  originalTerminals.filter (fun v => ∃ j : Fin 7, terminalVertices.get j = v ∧ maskBits b j = true)
def allMasks : Vector (Fin (2 ^ 7)) 128 := #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]
def properMasks : Vector (Fin (2 ^ 7)) 126 := #v[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126]
def rawCertificates : Vector Codes.CoefficientCertificate 126 := #v[⟨51333449485042, 0, 1⟩, ⟨81295141342238, 0, 1⟩, ⟨67001490181050, 0, 1⟩, ⟨53601192124480, 1, 0⟩, ⟨64939905879170, 0, 1⟩, ⟨69269232820488, 1, 0⟩, ⟨80607946575178, 0, 1⟩, ⟨92840013438986, 0, 1⟩, ⟨81226421780552, 1, 0⟩, ⟨77171972742978, 0, 1⟩, ⟨65558381084544, 1, 0⟩, ⟨79233557044858, 0, 1⟩, ⟨93527208206046, 0, 1⟩, ⟨63565516348850, 0, 1⟩, ⟨77859167510038, 0, 1⟩, ⟨52639119448976, 1, 0⟩, ⟨65901978554674, 0, 1⟩, ⟨68307160144984, 1, 0⟩, ⟨81570019250682, 0, 1⟩, ⟨39032663054848, 1, 0⟩, ⟨53326314216036, 1, 0⟩, ⟨54700703750856, 1, 0⟩, ⟨68994354912044, 1, 0⟩, ⟨78271484369354, 0, 1⟩, ⟨92565135530542, 0, 1⟩, ⟨62603443673346, 0, 1⟩, ⟨76897094834534, 0, 1⟩, ⟨64665027975226, 0, 1⟩, ⟨78958679136414, 0, 1⟩, ⟨48996987279218, 0, 1⟩, ⟨63290638440406, 0, 1⟩, ⟨51196010528470, 0, 1⟩, ⟨36902359367282, 0, 1⟩, ⟨66864051224478, 0, 1⟩, ⟨52570400063290, 0, 1⟩, ⟨64802466922598, 0, 1⟩, ⟨50508815761410, 0, 1⟩, ⟨80470507618606, 0, 1⟩, ⟨66176856457418, 0, 1⟩, ⟨81088982823980, 1, 0⟩, ⟨66795331662792, 1, 0⟩, ⟨65420942127972, 1, 0⟩, ⟨51127290966784, 1, 0⟩, ⟨93664647162618, 0, 1⟩, ⟨80401788056920, 1, 0⟩, ⟨77996606466610, 0, 1⟩, ⟨64733747360912, 1, 0⟩, ⟨65764539598102, 0, 1⟩, ⟨51470888436914, 0, 1⟩, ⟨81432580294110, 0, 1⟩, ⟨67138929132922, 0, 1⟩, ⟨53463753172608, 1, 0⟩, ⟨65077344831042, 0, 1⟩, ⟨69131793868616, 1, 0⟩, ⟨80745385527050, 0, 1⟩, ⟨92702574487114, 0, 1⟩, ⟨81363860732424, 1, 0⟩, ⟨77034533791106, 0, 1⟩, ⟨65695820036416, 1, 0⟩, ⟨79096118092986, 0, 1⟩, ⟨93389769254174, 0, 1⟩, ⟨63428077396978, 0, 1⟩, ⟨77721728558166, 0, 1⟩, ⟨77721728558166, 0, 1⟩, ⟨63428077396978, 0, 1⟩, ⟨93389769254174, 0, 1⟩, ⟨79096118092986, 0, 1⟩, ⟨65695820036416, 1, 0⟩, ⟨77034533791106, 0, 1⟩, ⟨81363860732424, 1, 0⟩, ⟨92702574487114, 0, 1⟩, ⟨80745385527050, 0, 1⟩, ⟨69131793868616, 1, 0⟩, ⟨65077344831042, 0, 1⟩, ⟨53463753172608, 1, 0⟩, ⟨67138929132922, 0, 1⟩, ⟨81432580294110, 0, 1⟩, ⟨51470888436914, 0, 1⟩, ⟨65764539598102, 0, 1⟩, ⟨64733747360912, 1, 0⟩, ⟨77996606466610, 0, 1⟩, ⟨80401788056920, 1, 0⟩, ⟨93664647162618, 0, 1⟩, ⟨51127290966784, 1, 0⟩, ⟨65420942127972, 1, 0⟩, ⟨66795331662792, 1, 0⟩, ⟨81088982823980, 1, 0⟩, ⟨66176856457418, 0, 1⟩, ⟨80470507618606, 0, 1⟩, ⟨50508815761410, 0, 1⟩, ⟨64802466922598, 0, 1⟩, ⟨52570400063290, 0, 1⟩, ⟨66864051224478, 0, 1⟩, ⟨36902359367282, 0, 1⟩, ⟨51196010528470, 0, 1⟩, ⟨63290638440406, 0, 1⟩, ⟨48996987279218, 0, 1⟩, ⟨78958679136414, 0, 1⟩, ⟨64665027975226, 0, 1⟩, ⟨76897094834534, 0, 1⟩, ⟨62603443673346, 0, 1⟩, ⟨92565135530542, 0, 1⟩, ⟨78271484369354, 0, 1⟩, ⟨68994354912044, 1, 0⟩, ⟨54700703750856, 1, 0⟩, ⟨53326314216036, 1, 0⟩, ⟨39032663054848, 1, 0⟩, ⟨81570019250682, 0, 1⟩, ⟨68307160144984, 1, 0⟩, ⟨65901978554674, 0, 1⟩, ⟨52639119448976, 1, 0⟩, ⟨77859167510038, 0, 1⟩, ⟨63565516348850, 0, 1⟩, ⟨93527208206046, 0, 1⟩, ⟨79233557044858, 0, 1⟩, ⟨65558381084544, 1, 0⟩, ⟨77171972742978, 0, 1⟩, ⟨81226421780552, 1, 0⟩, ⟨92840013438986, 0, 1⟩, ⟨80607946575178, 0, 1⟩, ⟨69269232820488, 1, 0⟩, ⟨64939905879170, 0, 1⟩, ⟨53601192124480, 1, 0⟩, ⟨67001490181050, 0, 1⟩, ⟨81295141342238, 0, 1⟩, ⟨51333449485042, 0, 1⟩]
def normalizedCertificates : Vector Codes.CoefficientCertificate 126 := #v[⟨51333449485042, 0, 1⟩, ⟨146028889418550, 1, 0⟩, ⟨67001490181050, 0, 1⟩, ⟨53601192124480, 1, 0⟩, ⟨64939905879170, 0, 1⟩, ⟨69269232820488, 1, 0⟩, ⟨80607946575178, 0, 1⟩, ⟨81432580296310, 1, 0⟩, ⟨81226421780552, 1, 0⟩, ⟨77171972742978, 0, 1⟩, ⟨65558381084544, 1, 0⟩, ⟨79233557044858, 0, 1⟩, ⟨93527208206046, 0, 1⟩, ⟨63565516348850, 0, 1⟩, ⟨77859167510038, 0, 1⟩, ⟨52639119448976, 1, 0⟩, ⟨65901978554674, 0, 1⟩, ⟨68307160144984, 1, 0⟩, ⟨81570019250682, 0, 1⟩, ⟨39032663054848, 1, 0⟩, ⟨53326314216036, 1, 0⟩, ⟨54700703750856, 1, 0⟩, ⟨68994354912044, 1, 0⟩, ⟨78271484369354, 0, 1⟩, ⟨92565135530542, 0, 1⟩, ⟨62603443673346, 0, 1⟩, ⟨76897094834534, 0, 1⟩, ⟨64665027975226, 0, 1⟩, ⟨78958679136414, 0, 1⟩, ⟨48996987279218, 0, 1⟩, ⟨63290638440406, 0, 1⟩, ⟨51196010528470, 0, 1⟩, ⟨36902359367282, 0, 1⟩, ⟨66864051224478, 0, 1⟩, ⟨52570400063290, 0, 1⟩, ⟨64802466922598, 0, 1⟩, ⟨50508815761410, 0, 1⟩, ⟨80470507618606, 0, 1⟩, ⟨66176856457418, 0, 1⟩, ⟨81088982823980, 1, 0⟩, ⟨66795331662792, 1, 0⟩, ⟨65420942127972, 1, 0⟩, ⟨51127290966784, 1, 0⟩, ⟨93664647162618, 0, 1⟩, ⟨80401788056920, 1, 0⟩, ⟨77996606466610, 0, 1⟩, ⟨64733747360912, 1, 0⟩, ⟨65764539598102, 0, 1⟩, ⟨51470888436914, 0, 1⟩, ⟨81432580294110, 0, 1⟩, ⟨67138929132922, 0, 1⟩, ⟨53463753172608, 1, 0⟩, ⟨65077344831042, 0, 1⟩, ⟨69131793868616, 1, 0⟩, ⟨80745385527050, 0, 1⟩, ⟨92702574487114, 0, 1⟩, ⟨81363860732424, 1, 0⟩, ⟨77034533791106, 0, 1⟩, ⟨65695820036416, 1, 0⟩, ⟨79096118092986, 0, 1⟩, ⟨133934261506614, 1, 0⟩, ⟨63428077396978, 0, 1⟩, ⟨149602302202622, 1, 0⟩, ⟨149602302202622, 1, 0⟩, ⟨63428077396978, 0, 1⟩, ⟨133934261506614, 1, 0⟩, ⟨79096118092986, 0, 1⟩, ⟨65695820036416, 1, 0⟩, ⟨77034533791106, 0, 1⟩, ⟨81363860732424, 1, 0⟩, ⟨92702574487114, 0, 1⟩, ⟨80745385527050, 0, 1⟩, ⟨69131793868616, 1, 0⟩, ⟨65077344831042, 0, 1⟩, ⟨53463753172608, 1, 0⟩, ⟨67138929132922, 0, 1⟩, ⟨81432580294110, 0, 1⟩, ⟨51470888436914, 0, 1⟩, ⟨65764539598102, 0, 1⟩, ⟨64733747360912, 1, 0⟩, ⟨77996606466610, 0, 1⟩, ⟨80401788056920, 1, 0⟩, ⟨93664647162618, 0, 1⟩, ⟨51127290966784, 1, 0⟩, ⟨65420942127972, 1, 0⟩, ⟨66795331662792, 1, 0⟩, ⟨81088982823980, 1, 0⟩, ⟨66176856457418, 0, 1⟩, ⟨80470507618606, 0, 1⟩, ⟨50508815761410, 0, 1⟩, ⟨64802466922598, 0, 1⟩, ⟨52570400063290, 0, 1⟩, ⟨66864051224478, 0, 1⟩, ⟨36902359367282, 0, 1⟩, ⟨51196010528470, 0, 1⟩, ⟨63290638440406, 0, 1⟩, ⟨48996987279218, 0, 1⟩, ⟨78958679136414, 0, 1⟩, ⟨64665027975226, 0, 1⟩, ⟨76897094834534, 0, 1⟩, ⟨62603443673346, 0, 1⟩, ⟨92565135530542, 0, 1⟩, ⟨78271484369354, 0, 1⟩, ⟨68994354912044, 1, 0⟩, ⟨54700703750856, 1, 0⟩, ⟨53326314216036, 1, 0⟩, ⟨39032663054848, 1, 0⟩, ⟨81570019250682, 0, 1⟩, ⟨68307160144984, 1, 0⟩, ⟨65901978554674, 0, 1⟩, ⟨52639119448976, 1, 0⟩, ⟨77859167510038, 0, 1⟩, ⟨63565516348850, 0, 1⟩, ⟨93527208206046, 0, 1⟩, ⟨79233557044858, 0, 1⟩, ⟨65558381084544, 1, 0⟩, ⟨77171972742978, 0, 1⟩, ⟨81226421780552, 1, 0⟩, ⟨81432580296310, 1, 0⟩, ⟨80607946575178, 0, 1⟩, ⟨69269232820488, 1, 0⟩, ⟨64939905879170, 0, 1⟩, ⟨53601192124480, 1, 0⟩, ⟨67001490181050, 0, 1⟩, ⟨146028889418550, 1, 0⟩, ⟨51333449485042, 0, 1⟩]
def leadingRecords : Vector LeadingRecord 128 := #v[⟨0, 1, 1⟩, ⟨14293651161188, 1, 1⟩, ⟨15668040696008, 1, 1⟩, ⟨29961691857196, 1, 1⟩, ⟨13606456394128, 1, 1⟩, ⟨27900107555316, 1, 1⟩, ⟨29274497090136, 1, 1⟩, ⟨43568148251324, 1, 1⟩, ⟨15805479650080, 1, 1⟩, ⟨30099130811268, 1, 1⟩, ⟨31473520346088, 1, 1⟩, ⟨45767171507276, 1, 1⟩, ⟨29411936044208, 1, 1⟩, ⟨43705587205396, 1, 1⟩, ⟨45079976740216, 1, 1⟩, ⟨41094247099328, 1, 1⟩, ⟨14568529069632, 1, 1⟩, ⟨28862180230820, 1, 1⟩, ⟨30236569765640, 1, 1⟩, ⟨44530220926828, 1, 1⟩, ⟨28174985463760, 1, 1⟩, ⟨42468636624948, 1, 1⟩, ⟨43843026159768, 1, 1⟩, ⟨42331197679776, 1, 1⟩, ⟨30374008719712, 1, 1⟩, ⟨44667659880900, 1, 1⟩, ⟨46042049415720, 1, 1⟩, ⟨40132174423824, 1, 1⟩, ⟨42880954110464, 1, 1⟩, ⟨42193758725704, 1, 1⟩, ⟨40819369190884, 1, 1⟩, ⟨26525718029696, 1, 1⟩, ⟨14431090117760, 1, 1⟩, ⟨28724741278948, 1, 1⟩, ⟨30099130813768, 1, 1⟩, ⟨44392781974956, 1, 1⟩, ⟨28037546511888, 1, 1⟩, ⟨42331197673076, 1, 1⟩, ⟨43705587207896, 1, 1⟩, ⟨42468636631648, 1, 1⟩, ⟨30236569767840, 1, 1⟩, ⟨41231686400000, 1, 1⟩, ⟨45904610463848, 1, 1⟩, ⟨40269613375696, 1, 1⟩, ⟨43843026161968, 1, 1⟩, ⟨42331197677576, 1, 1⟩, ⟨40956808142756, 1, 1⟩, ⟨26663156981568, 1, 1⟩, ⟨28999619187392, 1, 1⟩, ⟨43293270348580, 1, 1⟩, ⟨44667659883400, 1, 1⟩, ⟨41506563956144, 1, 1⟩, ⟨42606075581520, 1, 1⟩, ⟨43568148258024, 1, 1⟩, ⟨42193758723204, 1, 1⟩, ⟨27900107562016, 1, 1⟩, ⟨44805098837472, 1, 1⟩, ⟨41369125002072, 1, 1⟩, ⟨39994735467252, 1, 1⟩, ⟨25701084306064, 1, 1⟩, ⟨42056319769132, 1, 1⟩, ⟨27762668607944, 1, 1⟩, ⟨26388279073124, 1, 1⟩, ⟨12094627911936, 1, 1⟩, ⟨12094627911936, 1, 1⟩, ⟨26388279073124, 1, 1⟩, ⟨27762668607944, 1, 1⟩, ⟨42056319769132, 1, 1⟩, ⟨25701084306064, 1, 1⟩, ⟨39994735467252, 1, 1⟩, ⟨41369125002072, 1, 1⟩, ⟨44805098837472, 1, 1⟩, ⟨27900107562016, 1, 1⟩, ⟨42193758723204, 1, 1⟩, ⟨43568148258024, 1, 1⟩, ⟨42606075581520, 1, 1⟩, ⟨41506563956144, 1, 1⟩, ⟨44667659883400, 1, 1⟩, ⟨43293270348580, 1, 1⟩, ⟨28999619187392, 1, 1⟩, ⟨26663156981568, 1, 1⟩, ⟨40956808142756, 1, 1⟩, ⟨42331197677576, 1, 1⟩, ⟨43843026161968, 1, 1⟩, ⟨40269613375696, 1, 1⟩, ⟨45904610463848, 1, 1⟩, ⟨41231686400000, 1, 1⟩, ⟨30236569767840, 1, 1⟩, ⟨42468636631648, 1, 1⟩, ⟨43705587207896, 1, 1⟩, ⟨42331197673076, 1, 1⟩, ⟨28037546511888, 1, 1⟩, ⟨44392781974956, 1, 1⟩, ⟨30099130813768, 1, 1⟩, ⟨28724741278948, 1, 1⟩, ⟨14431090117760, 1, 1⟩, ⟨26525718029696, 1, 1⟩, ⟨40819369190884, 1, 1⟩, ⟨42193758725704, 1, 1⟩, ⟨42880954110464, 1, 1⟩, ⟨40132174423824, 1, 1⟩, ⟨46042049415720, 1, 1⟩, ⟨44667659880900, 1, 1⟩, ⟨30374008719712, 1, 1⟩, ⟨42331197679776, 1, 1⟩, ⟨43843026159768, 1, 1⟩, ⟨42468636624948, 1, 1⟩, ⟨28174985463760, 1, 1⟩, ⟨44530220926828, 1, 1⟩, ⟨30236569765640, 1, 1⟩, ⟨28862180230820, 1, 1⟩, ⟨14568529069632, 1, 1⟩, ⟨41094247099328, 1, 1⟩, ⟨45079976740216, 1, 1⟩, ⟨43705587205396, 1, 1⟩, ⟨29411936044208, 1, 1⟩, ⟨45767171507276, 1, 1⟩, ⟨31473520346088, 1, 1⟩, ⟨30099130811268, 1, 1⟩, ⟨15805479650080, 1, 1⟩, ⟨43568148251324, 1, 1⟩, ⟨29274497090136, 1, 1⟩, ⟨27900107555316, 1, 1⟩, ⟨13606456394128, 1, 1⟩, ⟨29961691857196, 1, 1⟩, ⟨15668040696008, 1, 1⟩, ⟨14293651161188, 1, 1⟩, ⟨0, 1, 1⟩]

/-- Literal edge-label occurrences retain the original edge index. -/
theorem source_labels : ∀ a, (originalLabels.get (originalSources.get a),
    originalLabels.get (originalTargets.get a)) = edgeLabels.get a := by decide +kernel

theorem vertex_labels : ∀ v, prefixLabels.get (vertexEquiv v) = originalLabels.get v := by
  decide +kernel

theorem labels_injective : ∀ u v, originalLabels.get u = originalLabels.get v → u = v := by
  decide +kernel

theorem endpoints_source (a : Fin 10) :
    vertexEquiv (originalGraph.source a) = graphCode.graph.source a := by
  fin_cases a <;> rfl

theorem endpoints_target (a : Fin 10) :
    vertexEquiv (originalGraph.target a) = graphCode.graph.target a := by
  fin_cases a <;> rfl

theorem graph_transport : Relabel.graph vertexEquiv originalGraph = graphCode.graph := by
  change CutGraph.Graph.mk _ _ = CutGraph.Graph.mk _ _
  congr 1
  · funext a; exact endpoints_source a
  · funext a; exact endpoints_target a

theorem terminal_labels : ∀ j, originalLabels.get (terminalVertices.get j) = terminalLabels.get j := by
  decide +kernel

theorem terminals_transport :
    originalTerminals.map vertexEquiv.toEmbedding = Codes.terminals 7 3 := by
  decide +kernel

theorem mask_bit_order : ∀ b j, Codes.assignmentEquiv 7 b j = maskBits b j := by
  decide +kernel

theorem region_transport : ∀ b,
    (originalRegion b).map vertexEquiv.toEmbedding =
      Codes.region (i := 3) (Codes.assignmentEquiv 7 b) := by
  decide +kernel

theorem all_masks_return : ∀ b, allMasks.get b = b := by decide +kernel

theorem proper_masks_complete : ∀ b : Fin (2 ^ 7),
    0 < b.val → b.val < 2 ^ 7 - 1 → ∃ r, properMasks.get r = b := by
  decide +kernel

theorem original_region_subset (b : Fin (2 ^ 7)) : originalRegion b ⊆ originalTerminals := by
  intro v hv
  exact (Finset.mem_filter.mp hv).1

theorem all_original_regions (A : Finset (Fin 10)) (hA : A ⊆ originalTerminals) :
    ∃ b, originalRegion b = A := by
  have ht : A.map vertexEquiv.toEmbedding ⊆ Codes.terminals 7 3 := by
    rw [← terminals_transport]
    exact Finset.map_subset_map.mpr hA
  obtain ⟨b,hb⟩ := Codes.region_complete (t := 7) (i := 3) (A.map vertexEquiv.toEmbedding) ht
  refine ⟨b, ?_⟩
  apply Finset.map_injective vertexEquiv.toEmbedding
  rw [region_transport, hb]

theorem denominator_positive : 0 < denominator := by decide +kernel

theorem perturbation_exact : ∀ a,
    capacityRight a = capacityLeft a + step * (direction.get a : ℚ) := by
  decide +kernel

theorem capacityLeft_positive : ∀ a, 0 < capacityLeft a := by decide +kernel
theorem capacityRight_positive : ∀ a, 0 < capacityRight a := by decide +kernel

theorem scalingLeftQ : ∀ a, capacityLeft a = (left.get a : ℚ) / denominator := by
  decide +kernel

theorem scalingRightQ : ∀ a, capacityRight a = (right.get a : ℚ) / denominator := by
  decide +kernel

theorem scalingLeft (a : Fin 10) : (capacityLeft a : ℝ) = (left.get a : ℝ) / denominator := by
  have h := congrArg (fun x : ℚ => (x : ℝ)) (scalingLeftQ a)
  simpa only [Rat.cast_div, Rat.cast_natCast] using h

theorem scalingRight (a : Fin 10) : (capacityRight a : ℝ) = (right.get a : ℝ) / denominator := by
  have h := congrArg (fun x : ℚ => (x : ℝ)) (scalingRightQ a)
  simpa only [Rat.cast_div, Rat.cast_natCast] using h

/-- Actual full Cut equivalence, before the proved terminal/region rewrites. -/
def cutEquiv (b : Fin (2 ^ 7)) := Relabel.cuts vertexEquiv originalTerminals (originalRegion b)

theorem exponent_return (b : Fin (2 ^ 7)) (n : Fin 10 → ℕ)
    (s : CutGraph.Cut originalTerminals (originalRegion b)) :
    exponent (Relabel.graph vertexEquiv originalGraph)
      (originalTerminals.map vertexEquiv.toEmbedding)
      ((originalRegion b).map vertexEquiv.toEmbedding) n (cutEquiv b s) =
      exponent originalGraph originalTerminals (originalRegion b) n s :=
  Relabel.exponent_return vertexEquiv originalGraph originalTerminals (originalRegion b) n s

theorem polynomial_return (b : Fin (2 ^ 7)) (n : Fin 10 → ℕ) :
    polynomial graphCode.graph (Codes.terminals 7 3)
      (Codes.region (i := 3) (Codes.assignmentEquiv 7 b)) n =
      polynomial originalGraph originalTerminals (originalRegion b) n := by
  have h := Relabel.polynomial_return vertexEquiv originalGraph originalTerminals (originalRegion b) n
  simpa only [graph_transport, terminals_transport, region_transport] using h

theorem normalized_return (b : Fin (2 ^ 7)) (n : Fin 10 → ℕ) :
    Ratio.normalized graphCode.graph (Codes.terminals 7 3)
      (Codes.region (i := 3) (Codes.assignmentEquiv 7 b)) n =
      Ratio.normalized originalGraph originalTerminals (originalRegion b) n := by
  have h := Relabel.normalized_return vertexEquiv originalGraph originalTerminals (originalRegion b) n
  simpa only [graph_transport, terminals_transport, region_transport] using h

/-- Real costs return using the SAME shared denominator and original capacities. -/
theorem cost_left_return (b : Fin (2 ^ 7))
    (s : CutGraph.Cut originalTerminals (originalRegion b)) :
    Replica.GraphSoftMin.cost (Relabel.graph vertexEquiv originalGraph)
      (originalTerminals.map vertexEquiv.toEmbedding)
      ((originalRegion b).map vertexEquiv.toEmbedding) (fun a => (capacityLeft a : ℝ))
      (cutEquiv b s) =
    Replica.GraphSoftMin.cost originalGraph originalTerminals (originalRegion b)
      (fun a => (capacityLeft a : ℝ)) s := by
  rw [cost_scaled (Relabel.graph vertexEquiv originalGraph)
      (originalTerminals.map vertexEquiv.toEmbedding)
      ((originalRegion b).map vertexEquiv.toEmbedding) (fun a => (capacityLeft a : ℝ))
      denominator left.get scalingLeft,
    cost_scaled originalGraph originalTerminals (originalRegion b)
      (fun a => (capacityLeft a : ℝ)) denominator left.get scalingLeft, exponent_return]

theorem cost_right_return (b : Fin (2 ^ 7))
    (s : CutGraph.Cut originalTerminals (originalRegion b)) :
    Replica.GraphSoftMin.cost (Relabel.graph vertexEquiv originalGraph)
      (originalTerminals.map vertexEquiv.toEmbedding)
      ((originalRegion b).map vertexEquiv.toEmbedding) (fun a => (capacityRight a : ℝ))
      (cutEquiv b s) =
    Replica.GraphSoftMin.cost originalGraph originalTerminals (originalRegion b)
      (fun a => (capacityRight a : ℝ)) s := by
  rw [cost_scaled (Relabel.graph vertexEquiv originalGraph)
      (originalTerminals.map vertexEquiv.toEmbedding)
      ((originalRegion b).map vertexEquiv.toEmbedding) (fun a => (capacityRight a : ℝ))
      denominator right.get scalingRight,
    cost_scaled originalGraph originalTerminals (originalRegion b)
      (fun a => (capacityRight a : ℝ)) denominator right.get scalingRight, exponent_return]

theorem raw_certificate_return (b : Fin (2 ^ 7)) (c : Codes.CoefficientCertificate)
    (hc : Codes.checkRaw graphCode left right (Codes.assignmentEquiv 7 b) c = true) :
    polynomial originalGraph originalTerminals (originalRegion b) left.get ≠
      polynomial originalGraph originalTerminals (originalRegion b) right.get := by
  have h := Codes.checkRaw_sound graphCode left right (Codes.assignmentEquiv 7 b) c hc
  simpa only [polynomial_return] using h

theorem normalized_certificate_return (b : Fin (2 ^ 7)) (c : Codes.CoefficientCertificate)
    (hc : Codes.checkNormalized graphCode left right (Codes.assignmentEquiv 7 b) c = true) :
    Ratio.normalized originalGraph originalTerminals (originalRegion b) left.get ≠
      Ratio.normalized originalGraph originalTerminals (originalRegion b) right.get := by
  have h := Codes.checkNormalized_sound graphCode left right (Codes.assignmentEquiv 7 b) c hc
  simpa only [normalized_return] using h


theorem leading_left_degree (b : Fin (2 ^ 7)) (k : ℕ)
    (hc : Codes.checkLeading graphCode left (Codes.assignmentEquiv 7 b) k = true) :
    (polynomial originalGraph originalTerminals (originalRegion b) left.get).natTrailingDegree = k := by
  have h := Codes.checkLeading_degree graphCode left (Codes.assignmentEquiv 7 b) k hc
  simpa only [polynomial_return] using h

theorem leading_left_coefficient (b : Fin (2 ^ 7)) (k : ℕ)
    (hc : Codes.checkLeading graphCode left (Codes.assignmentEquiv 7 b) k = true) :
    (polynomial originalGraph originalTerminals (originalRegion b) left.get).coeff k = 1 := by
  have h := Codes.checkLeading_coefficient graphCode left (Codes.assignmentEquiv 7 b) k hc
  simpa only [polynomial_return] using h

theorem leading_left_unique_card (b : Fin (2 ^ 7)) (k : ℕ)
    (hc : Codes.checkLeading graphCode left (Codes.assignmentEquiv 7 b) k = true) :
    (Finset.univ.filter (fun s : CutGraph.Cut originalTerminals (originalRegion b) =>
      exponent originalGraph originalTerminals (originalRegion b) left.get s = k)).card = 1 := by
  rw [← coefficient_count]
  exact leading_left_coefficient b k hc

theorem leading_left_minCut (b : Fin (2 ^ 7)) (k : ℕ)
    (hc : Codes.checkLeading graphCode left (Codes.assignmentEquiv 7 b) k = true) :
    CutGraph.minCut originalGraph originalTerminals (originalRegion b)
      (fun a => (capacityLeft a : ℝ)) = (k : ℝ) / denominator := by
  rw [leading_cut_value originalGraph originalTerminals (originalRegion b)
    (fun a => (capacityLeft a : ℝ)) denominator left.get denominator_positive scalingLeft,
    leading_left_degree b k hc]


theorem leading_right_degree (b : Fin (2 ^ 7)) (k : ℕ)
    (hc : Codes.checkLeading graphCode right (Codes.assignmentEquiv 7 b) k = true) :
    (polynomial originalGraph originalTerminals (originalRegion b) right.get).natTrailingDegree = k := by
  have h := Codes.checkLeading_degree graphCode right (Codes.assignmentEquiv 7 b) k hc
  simpa only [polynomial_return] using h

theorem leading_right_coefficient (b : Fin (2 ^ 7)) (k : ℕ)
    (hc : Codes.checkLeading graphCode right (Codes.assignmentEquiv 7 b) k = true) :
    (polynomial originalGraph originalTerminals (originalRegion b) right.get).coeff k = 1 := by
  have h := Codes.checkLeading_coefficient graphCode right (Codes.assignmentEquiv 7 b) k hc
  simpa only [polynomial_return] using h

theorem leading_right_unique_card (b : Fin (2 ^ 7)) (k : ℕ)
    (hc : Codes.checkLeading graphCode right (Codes.assignmentEquiv 7 b) k = true) :
    (Finset.univ.filter (fun s : CutGraph.Cut originalTerminals (originalRegion b) =>
      exponent originalGraph originalTerminals (originalRegion b) right.get s = k)).card = 1 := by
  rw [← coefficient_count]
  exact leading_right_coefficient b k hc

theorem leading_right_minCut (b : Fin (2 ^ 7)) (k : ℕ)
    (hc : Codes.checkLeading graphCode right (Codes.assignmentEquiv 7 b) k = true) :
    CutGraph.minCut originalGraph originalTerminals (originalRegion b)
      (fun a => (capacityRight a : ℝ)) = (k : ℝ) / denominator := by
  rw [leading_cut_value originalGraph originalTerminals (originalRegion b)
    (fun a => (capacityRight a : ℝ)) denominator right.get denominator_positive scalingRight,
    leading_right_degree b k hc]

end SixBirdsQGGR.CutPartition.Exported.Fiber010
