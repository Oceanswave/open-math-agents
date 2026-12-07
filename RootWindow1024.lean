import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots1024 : List RootData := [⟨1033,239771465⟩, ⟨1049,503631655⟩, ⟨1097,32470589⟩, ⟨1129,1082183320⟩, ⟨1153,478878826⟩, ⟨1193,112848780⟩, ⟨1201,1515860508⟩, ⟨1217,336311035⟩, ⟨1249,1002032394⟩, ⟨1289,1369761798⟩, ⟨1297,1228855626⟩, ⟨1321,1805661319⟩, ⟨1361,455951446⟩, ⟨1409,1502178651⟩, ⟨1433,1962672283⟩, ⟨1481,1536068849⟩, ⟨1489,1056900737⟩]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, (8*(128+i.val)+1).Prime → 8*(128+i.val)+1∈roots1024.map RootData.p := by decide +kernel
theorem lookup1024 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 1024≤z) (hi : z<1536) : ∃ A∈roots1024,A.p=z := by
  let i : Fin 64:=⟨z/8-128,by omega⟩
  have eq : 8*(128+i.val)+1=z:=by dsimp [i];omega
  exact List.mem_map.mp (eq ▸ lut i (eq.symm ▸ pr))
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
