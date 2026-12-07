import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots4608 : List RootData := [⟨4649,2122228783⟩, ⟨4657,16478757056⟩, ⟨4673,86218222387⟩, ⟨4721,89111351754⟩, ⟨4729,100413825589⟩, ⟨4793,20156226798⟩, ⟨4801,10526599101⟩, ⟨4817,33348605278⟩, ⟨4889,64675914480⟩, ⟨4937,85232491520⟩, ⟨4969,111139029861⟩, ⟨4993,6901691548⟩, ⟨5009,121341237805⟩, ⟨5081,1439352045⟩, ⟨5113,77472330299⟩]
private def witness : Array ℕ := #[11,3,5,41,3,0,0,3,0,31,3,7,5,3,0,0,3,5,7,3,19,17,3,0,0,3,0,5,3,47,13,3,5,11,3,0,59,3,17,7,3,0,5,3,11,0,3,5,0,3,0,29,3,7,71,3,13,5,3,0,7,3,5,0]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(576+i.val)+1; let w:=witness[i.val]!; z∈roots4608.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup4608 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 4608≤z) (hi : z<5120) : ∃ A∈roots4608,A.p=z := by
  let i : Fin 64:=⟨z/8-576,by omega⟩
  have eq : 8*(576+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
