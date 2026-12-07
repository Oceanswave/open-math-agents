import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots9728 : List RootData := [⟨9769,520059222827⟩, ⟨9817,771354467126⟩, ⟨9833,304336402154⟩, ⟨9857,453333951630⟩, ⟨9929,793028258231⟩, ⟨10009,583122274519⟩, ⟨10169,166244371977⟩, ⟨10177,341577356866⟩, ⟨10193,562255953618⟩]
private def witness : Array ℕ := #[3,7,5,3,43,0,3,5,7,3,17,0,3,0,13,3,0,5,3,41,11,3,5,23,3,0,19,3,37,7,3,11,5,3,73,0,3,5,79,3,13,89,3,7,17,3,23,5,3,29,7,3,5,11,3,0,0,3,0,101,3,17,5,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(1216+i.val)+1; let w:=witness[i.val]!; z∈roots9728.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup9728 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 9728≤z) (hi : z<10240) : ∃ A∈roots9728,A.p=z := by
  let i : Fin 64:=⟨z/8-1216,by omega⟩
  have eq : 8*(1216+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
