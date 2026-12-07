import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots512 : List RootData := [⟨521,7970573⟩, ⟨569,117638182⟩, ⟨577,41787885⟩, ⟨593,165369709⟩, ⟨601,35876153⟩, ⟨617,192585305⟩, ⟨641,148549504⟩, ⟨673,143276925⟩, ⟨761,111519358⟩, ⟨769,178618110⟩, ⟨809,208395403⟩, ⟨857,311671858⟩, ⟨881,19800256⟩, ⟨929,447880861⟩, ⟨937,54386358⟩, ⟨953,408870199⟩, ⟨977,561203894⟩, ⟨1009,774624188⟩]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, (8*(64+i.val)+1).Prime → 8*(64+i.val)+1∈roots512.map RootData.p := by decide +kernel
theorem lookup512 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 512≤z) (hi : z<1024) : ∃ A∈roots512,A.p=z := by
  let i : Fin 64:=⟨z/8-64,by omega⟩
  have eq : 8*(64+i.val)+1=z:=by dsimp [i];omega
  exact List.mem_map.mp (eq ▸ lut i (eq.symm ▸ pr))
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
