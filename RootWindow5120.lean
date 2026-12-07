import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots5120 : List RootData := [⟨5153,5490723765⟩, ⟨5209,104485485372⟩, ⟨5233,120938186628⟩, ⟨5273,58689256124⟩, ⟨5281,137155328729⟩, ⟨5297,49964544367⟩, ⟨5393,10547931212⟩, ⟨5417,113867540281⟩, ⟨5441,112682169879⟩, ⟨5449,104182177374⟩, ⟨5521,19269607270⟩, ⟨5569,14799657493⟩]
private def witness : Array ℕ := #[3,23,11,3,0,13,3,31,5,3,7,0,3,5,0,3,29,7,3,0,0,3,0,5,3,17,73,3,5,53,3,7,19,3,0,11,3,0,5,3,0,0,3,5,13,3,11,23,3,37,0,3,7,5,3,67,0,3,5,7,3,71,41,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(640+i.val)+1; let w:=witness[i.val]!; z∈roots5120.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup5120 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 5120≤z) (hi : z<5632) : ∃ A∈roots5120,A.p=z := by
  let i : Fin 64:=⟨z/8-640,by omega⟩
  have eq : 8*(640+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
