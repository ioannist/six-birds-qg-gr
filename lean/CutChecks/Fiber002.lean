
import CutInputs.Fiber002
/-! SOURCE ONLY: all finite arithmetic checks requested, NOT executed. -/
namespace SixBirdsQGGR.CutPartition.Exported.Fiber002
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem all_raw_checks : ∀ r,
    Codes.checkRaw graphCode left right (Codes.assignmentEquiv 8 (properMasks.get r))
      (rawCertificates.get r) = true := by
  decide +kernel

theorem all_normalized_checks : ∀ r,
    Codes.checkNormalized graphCode left right (Codes.assignmentEquiv 8 (properMasks.get r))
      (normalizedCertificates.get r) = true := by
  decide +kernel

theorem all_leading_checks : ∀ b,
    Codes.checkLeading graphCode left (Codes.assignmentEquiv 8 b) (leadingRecords.get b).exponent = true ∧
    Codes.checkLeading graphCode right (Codes.assignmentEquiv 8 b) (leadingRecords.get b).exponent = true ∧
    (leadingRecords.get b).leftCoefficient = 1 ∧ (leadingRecords.get b).rightCoefficient = 1 := by
  decide +kernel

theorem all_raw_splits (r : Fin 254) :
    polynomial originalGraph originalTerminals (originalRegion (properMasks.get r)) left.get ≠
      polynomial originalGraph originalTerminals (originalRegion (properMasks.get r)) right.get :=
  raw_certificate_return _ _ (all_raw_checks r)

theorem all_normalized_splits (r : Fin 254) :
    Ratio.normalized originalGraph originalTerminals (originalRegion (properMasks.get r)) left.get ≠
      Ratio.normalized originalGraph originalTerminals (originalRegion (properMasks.get r)) right.get :=
  normalized_certificate_return _ _ (all_normalized_checks r)

theorem all_shared_leading_minCut (b : Fin (2 ^ 8)) :
    CutGraph.minCut originalGraph originalTerminals (originalRegion b) (fun a => (capacityLeft a : ℝ)) =
        ((leadingRecords.get b).exponent : ℝ) / denominator ∧
    CutGraph.minCut originalGraph originalTerminals (originalRegion b) (fun a => (capacityRight a : ℝ)) =
        ((leadingRecords.get b).exponent : ℝ) / denominator :=
  ⟨leading_left_minCut b _ (all_leading_checks b).1,
    leading_right_minCut b _ (all_leading_checks b).2.1⟩

theorem all_leading_left_unique_card (b : Fin (2 ^ 8)) :
    (Finset.univ.filter (fun s : CutGraph.Cut originalTerminals (originalRegion b) =>
      exponent originalGraph originalTerminals (originalRegion b) left.get s =
        (leadingRecords.get b).exponent)).card = 1 :=
  leading_left_unique_card b _ (all_leading_checks b).1

theorem all_leading_right_unique_card (b : Fin (2 ^ 8)) :
    (Finset.univ.filter (fun s : CutGraph.Cut originalTerminals (originalRegion b) =>
      exponent originalGraph originalTerminals (originalRegion b) right.get s =
        (leadingRecords.get b).exponent)).card = 1 :=
  leading_right_unique_card b _ (all_leading_checks b).2.1
end SixBirdsQGGR.CutPartition.Exported.Fiber002
