import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots12800 : List RootData := [⟨12809,1561590672238⟩, ⟨12841,1546094237298⟩, ⟨12889,934413555595⟩, ⟨12953,5899650414⟩, ⟨13001,2119780604356⟩, ⟨13009,1439760735490⟩, ⟨13033,54975038256⟩, ⟨13049,479995981017⟩, ⟨13121,1185003181165⟩, ⟨13177,1792979750853⟩, ⟨13217,533114012074⟩, ⟨13241,1170745844066⟩, ⟨13249,65031686062⟩, ⟨13297,534681438876⟩]
private def witness : Array ℕ := #[3,0,7,3,41,0,3,13,5,3,11,0,3,5,37,3,7,17,3,0,13,3,19,5,3,0,0,3,5,0,3,0,11,3,17,103,3,7,5,3,0,19,3,5,7,3,13,0,3,79,43,3,0,5,3,0,0,3,5,13,3,97,0,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(1600+i.val)+1; let w:=witness[i.val]!; z∈roots12800.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup12800 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 12800≤z) (hi : z<13312) : ∃ A∈roots12800,A.p=z := by
  let i : Fin 64:=⟨z/8-1600,by omega⟩
  have eq : 8*(1600+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
