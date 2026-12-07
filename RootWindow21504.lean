import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots21504 : List RootData := [⟨21521,8389607380678⟩, ⟨21529,908668083634⟩, ⟨21569,3567356081742⟩, ⟨21577,1282947481923⟩, ⟨21601,4642073083058⟩, ⟨21617,4161288404939⟩, ⟨21649,1978913005609⟩, ⟨21673,6528319642104⟩, ⟨21713,8492521996771⟩, ⟨21737,261415682580⟩, ⟨21817,7536789161374⟩, ⟨21841,3331735907194⟩, ⟨21881,607393907375⟩, ⟨21929,6679112470654⟩, ⟨21937,761446178669⟩, ⟨21961,10246278442402⟩, ⟨21977,8107606506101⟩]
private def witness : Array ℕ := #[5,3,0,0,3,5,7,3,0,0,3,11,0,3,0,5,3,17,0,3,5,0,3,23,13,3,0,7,3,0,5,3,47,11,3,5,19,3,113,0,3,7,0,3,11,5,3,0,7,3,5,17,3,0,0,3,29,0,3,0,5,3,7,13]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(2688+i.val)+1; let w:=witness[i.val]!; z∈roots21504.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup21504 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 21504≤z) (hi : z<22016) : ∃ A∈roots21504,A.p=z := by
  let i : Fin 64:=⟨z/8-2688,by omega⟩
  have eq : 8*(2688+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
