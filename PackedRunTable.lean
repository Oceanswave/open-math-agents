import PackedRunPart0
import PackedRunPart1
import PackedRunPart2
import PackedRunPart3
import PackedRunPart4
import PackedRunPart5
import PackedRunPart6
import PackedRunPart7
import PackedRunPart8
import PackedRunPart9
import PackedRunPart10
import PackedRunPart11
import PackedRunPart12
import PackedRunPart13
import PackedRunPart14
import PackedRunPart15
namespace MinkowskiLocalSlopes.Mesh.Blocks.RunFrequency.Packed
open MinkowskiLocalSlopes.Mesh.Blocks.SlidingFour
theorem finite_dual {j:ℕ} (small:j<16384):weight (pairClass (j/1024))+potential (j/2)≤
    Nat.log2 ((gain 14 j)^64)+potential (j%8192):=by
  let q:=j/1024
  let t:=j/128%8
  let k:=j%128
  have hq:q<16:=by dsimp [q];omega
  have ht:t∈List.range 8:=List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hk:k∈List.range 128:=List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have id:128*(8*q+t)+k=j:=by dsimp [q,t,k];omega
  have all_batches (v:ℕ) (hv:v<16):(List.range 8).all (fun t=>squareOK (8*v+t))=true:=by
    interval_cases v
    · exact batch0
    · exact batch1
    · exact batch2
    · exact batch3
    · exact batch4
    · exact batch5
    · exact batch6
    · exact batch7
    · exact batch8
    · exact batch9
    · exact batch10
    · exact batch11
    · exact batch12
    · exact batch13
    · exact batch14
    · exact batch15
  have mid:=List.all_eq_true.mp (all_batches q hq) t ht
  have leaf:=List.all_eq_true.mp mid k hk
  change localOK (128*(8*q+t)+k)=true at leaf
  rw [id] at leaf
  exact of_decide_eq_true leaf

#print axioms max_potential
#print axioms finite_dual
end MinkowskiLocalSlopes.Mesh.Blocks.RunFrequency.Packed
