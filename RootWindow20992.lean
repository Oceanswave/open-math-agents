import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots20992 : List RootData := [⟨21001,3444912748431⟩, ⟨21017,6835117141930⟩, ⟨21089,641718947741⟩, ⟨21121,5612571910573⟩, ⟨21169,7572034106815⟩, ⟨21193,8953312690510⟩, ⟨21313,1614233014540⟩, ⟨21377,4620157470850⟩, ⟨21401,5870471408908⟩, ⟨21433,2245705425576⟩, ⟨21481,9010661110554⟩]
private def witness : Array ℕ := #[7,0,3,0,5,3,53,7,3,5,13,3,0,17,3,43,0,3,23,5,3,7,0,3,5,0,3,127,7,3,17,11,3,29,5,3,13,61,3,5,0,3,7,19,3,131,41,3,0,5,3,0,79,3,5,0,3,89,43,3,109,0,3,7]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(2624+i.val)+1; let w:=witness[i.val]!; z∈roots20992.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup20992 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 20992≤z) (hi : z<21504) : ∃ A∈roots20992,A.p=z := by
  let i : Fin 64:=⟨z/8-2624,by omega⟩
  have eq : 8*(2624+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
