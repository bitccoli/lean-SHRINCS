import Proofs.FutureDrawFiber

namespace Shrincs.Security.ROM.FirstHidden
set_option maxRecDepth 8192

/-- The chunk counter accepts arbitrary public inputs. A 630-byte query has
    34 aligned chunks but costs only ten cold SHA-256 compressions, so a
    universal 16/5 chunk-per-compression bound is false. -/
theorem untyped_chunk_ratio_exceeds_three_point_two :
    16 * Cost.blocks (List.replicate 630 (0 : UInt8)).length <
      5 * (inputChunks (List.replicate 630 (0 : UInt8))).length := by
  decide

end Shrincs.Security.ROM.FirstHidden
