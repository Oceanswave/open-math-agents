import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots1536 : List RootData := [⟨1553,3099759374⟩, ⟨1601,3032254383⟩, ⟨1609,356257714⟩, ⟨1657,424957773⟩, ⟨1697,4611300817⟩, ⟨1721,4296762418⟩, ⟨1753,4672292126⟩, ⟨1777,4614323569⟩, ⟨1801,3457165905⟩, ⟨1873,5589426984⟩, ⟨1889,6111234156⟩, ⟨1913,2948972681⟩, ⟨1993,4117993364⟩, ⟨2017,6112578572⟩]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, (8*(192+i.val)+1).Prime → 8*(192+i.val)+1∈roots1536.map RootData.p := by decide +kernel
theorem lookup1536 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 1536≤z) (hi : z<2048) : ∃ A∈roots1536,A.p=z := by
  let i : Fin 64:=⟨z/8-192,by omega⟩
  have eq : 8*(192+i.val)+1=z:=by dsimp [i];omega
  exact List.mem_map.mp (eq ▸ lut i (eq.symm ▸ pr))
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
