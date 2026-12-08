-- trureturing-ref: b89bb4cfce96ac716857dc8d6ff588befbf65ffd
import Target
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeSixCycleCounts

open D5.S3.Combinatorics.EdgeLabeling
open DDMOGThreeNodeOrnaments DDMOGFiveNodeCycleCounts

private theorem feasible_iff_upstream {p : ℕ} :
    p ∈ DDMOGFiveAttachmentSixCycles.feasibleCounts ↔ p ∈ fiveNodeCycleCounts 6 := by
  constructor
  · rintro ⟨n, offset, hoffset⟩
    let G : Digraph (Fin n) := ⊥
    let g (i : Fin n) : ℤ := i.val + 1
    have hG : Std.Asymm G.Adj := asymm_def.mpr (by simp [G])
    have hg : AceskaLortRippergerSparsest14.IsDDMLabeling G g := edgeless_ddm n
    have hlabel : WeightedSum.CycleLabelAt 5 n offset := hoffset
    have hlabel' : WeightedSum.CycleLabelAt 5 (Fintype.card (Fin n)) offset := by
      simpa only [Fintype.card_fin] using hlabel
    obtain ⟨h, hh⟩ :=
      (WeightedSum.exists_cycleLabelAt_iff_attachment (by decide : 3 ≤ 6) hG hg).mp
        ⟨offset, hlabel'⟩
    exact ⟨by decide, Fin n, inferInstance, G, g, h, hG, hg, hh⟩
  · rintro ⟨_, V, _, G, g, h, hG, hg, hh⟩
    obtain ⟨offset, hoffset⟩ :=
      (WeightedSum.exists_cycleLabelAt_iff_attachment (by decide : 3 ≤ 6) hG hg).mpr ⟨h, hh⟩
    exact ⟨Fintype.card V, offset, hoffset⟩

theorem wishpool_solution : wishpool_target_prop := by
  have minimum := DDMOGFiveNodeSixCycleCounts.fiveNode_sixCycle_minimum_count
  exact ⟨feasible_iff_upstream.mpr minimum.1, fun _ hp => minimum.2 (feasible_iff_upstream.mp hp)⟩
