import SixBirdsQGGR.Certificates.CensusChecker
import CutCensusUnion

/-! SOURCE ONLY owning return from the literal 19 accepted finite inputs.
No finite check is rerun in this wrapper. Regions are the complete original
terminal-compatible cut carriers, with indexed edges, common Q-to-real scaling,
formal raw/normalized splits and strict leading multiplicity certificates. -/
noncomputable section
namespace SixBirdsQGGR.CutPartition.CanonicalCensus
open Exported.Union19

theorem case_card : Fintype.card Case = 19 := by
  apply Exported.Union19.case_card
  all_goals assumption

theorem proper_witness_card : Fintype.card ProperWitness = 4314 := by
  apply Exported.Union19.proper_witness_card
  all_goals assumption

theorem all_mask_witness_card : Fintype.card AllMaskWitness = 4352 := by
  apply Exported.Union19.all_mask_witness_card
  all_goals assumption

theorem proper_mask_ordinal (c : Case) (r : Fin (properCount c)) :
    ((input c).properMasks.get r).val = r.val + 1 := by
  apply Exported.Union19.proper_mask_ordinal
  all_goals assumption

theorem proper_masks_complete (c : Case) (b : Fin (2 ^ terminalCount c))
    (h0 : 0 < b.val) (h1 : b.val < 2 ^ terminalCount c - 1) :
    ∃ r, (input c).properMasks.get r = b := by
  apply Exported.Union19.proper_masks_complete
  all_goals assumption

theorem all_original_regions (c : Case) (A : Finset (Fin (vertexCount c)))
    (hA : A ⊆ (input c).originalTerminals) : ∃ b, (input c).originalRegion b = A := by
  apply Exported.Union19.all_original_regions
  all_goals assumption

theorem all_raw_splits (c : Case) (r : Fin (properCount c)) :
    polynomial (input c).originalGraph (input c).originalTerminals ((input c).originalRegion ((input c).properMasks.get r)) (input c).left.get ≠
    polynomial (input c).originalGraph (input c).originalTerminals ((input c).originalRegion ((input c).properMasks.get r)) (input c).right.get := by
  apply Exported.Union19.all_raw_splits
  all_goals assumption

theorem all_normalized_splits (c : Case) (r : Fin (properCount c)) :
    Ratio.normalized (input c).originalGraph (input c).originalTerminals ((input c).originalRegion ((input c).properMasks.get r)) (input c).left.get ≠
    Ratio.normalized (input c).originalGraph (input c).originalTerminals ((input c).originalRegion ((input c).properMasks.get r)) (input c).right.get := by
  apply Exported.Union19.all_normalized_splits
  all_goals assumption

theorem all_shared_leading_minCut (c : Case) (b : Fin (2 ^ terminalCount c)) :
    CutGraph.minCut (input c).originalGraph (input c).originalTerminals ((input c).originalRegion b)
      (fun a => ((input c).capacityLeft a : ℝ)) =
      (((input c).leadingRecords.get b).exponent : ℝ) / (input c).denominator ∧
    CutGraph.minCut (input c).originalGraph (input c).originalTerminals ((input c).originalRegion b)
      (fun a => ((input c).capacityRight a : ℝ)) =
      (((input c).leadingRecords.get b).exponent : ℝ) / (input c).denominator := by
  apply Exported.Union19.all_shared_leading_minCut
  all_goals assumption

theorem all_leading_left_unique_card (c : Case) (b : Fin (2 ^ terminalCount c)) :
    (Finset.univ.filter (fun s : CutGraph.Cut (input c).originalTerminals ((input c).originalRegion b) =>
      exponent (input c).originalGraph (input c).originalTerminals ((input c).originalRegion b) (input c).left.get s =
        ((input c).leadingRecords.get b).exponent)).card = 1 := by
  apply Exported.Union19.all_leading_left_unique_card
  all_goals assumption

theorem all_leading_right_unique_card (c : Case) (b : Fin (2 ^ terminalCount c)) :
    (Finset.univ.filter (fun s : CutGraph.Cut (input c).originalTerminals ((input c).originalRegion b) =>
      exponent (input c).originalGraph (input c).originalTerminals ((input c).originalRegion b) (input c).right.get s =
        ((input c).leadingRecords.get b).exponent)).card = 1 := by
  apply Exported.Union19.all_leading_right_unique_card
  all_goals assumption

end SixBirdsQGGR.CutPartition.CanonicalCensus
