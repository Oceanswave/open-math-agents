import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots4096 : List RootData := [⟨4129,8173847628⟩, ⟨4153,15663043054⟩, ⟨4177,15423941471⟩, ⟨4201,16415098275⟩, ⟨4217,30488626871⟩, ⟨4241,27054002981⟩, ⟨4273,27007271188⟩, ⟨4289,34098860883⟩, ⟨4297,7042792602⟩, ⟨4337,4754155122⟩, ⟨4409,9258061597⟩, ⟨4441,46014962981⟩, ⟨4457,29648458307⟩, ⟨4481,36093871191⟩, ⟨4513,71149794138⟩, ⟨4561,68000381689⟩]
private def witness : Array ℕ := #[17,5,3,13,0,3,5,0,3,11,0,3,7,0,3,0,5,3,0,7,3,5,0,3,0,0,3,19,29,3,0,5,3,7,17,3,5,23,3,0,7,3,11,0,3,0,5,3,0,67,3,5,0,3,7,13,3,29,0,3,23,5,3,43]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(512+i.val)+1; let w:=witness[i.val]!; z∈roots4096.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup4096 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 4096≤z) (hi : z<4608) : ∃ A∈roots4096,A.p=z := by
  let i : Fin 64:=⟨z/8-512,by omega⟩
  have eq : 8*(512+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
