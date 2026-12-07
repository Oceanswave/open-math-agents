import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots0 : List RootData := [⟨17,4514⟩, ⟨41,22629⟩, ⟨73,91625⟩, ⟨89,270241⟩, ⟨97,391944⟩, ⟨113,823562⟩, ⟨137,1992655⟩, ⟨193,1048998⟩, ⟨233,1620736⟩, ⟨241,470221⟩, ⟨257,2786458⟩, ⟨281,1340430⟩, ⟨313,17624592⟩, ⟨337,35979553⟩, ⟨353,12280447⟩, ⟨401,37850836⟩, ⟨409,61375292⟩, ⟨433,37219735⟩, ⟨449,64726166⟩, ⟨457,30275086⟩]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, (8*(0+i.val)+1).Prime → 8*(0+i.val)+1∈roots0.map RootData.p := by decide +kernel
theorem lookup0 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 0≤z) (hi : z<512) : ∃ A∈roots0,A.p=z := by
  let i : Fin 64:=⟨z/8-0,by omega⟩
  have eq : 8*(0+i.val)+1=z:=by dsimp [i];omega
  exact List.mem_map.mp (eq ▸ lut i (eq.symm ▸ pr))
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
