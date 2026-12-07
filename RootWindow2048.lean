import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots2048 : List RootData := [⟨2081,4400142450⟩, ⟨2089,4895259667⟩, ⟨2113,5373482832⟩, ⟨2129,8775063953⟩, ⟨2137,5948775183⟩, ⟨2153,6059999827⟩, ⟨2161,381074727⟩, ⟨2273,7627505635⟩, ⟨2281,8431783856⟩, ⟨2297,6947844832⟩, ⟨2377,8977041799⟩, ⟨2393,10226552446⟩, ⟨2417,11400857277⟩, ⟨2441,6912542287⟩, ⟨2473,6855367183⟩, ⟨2521,12545141535⟩]
private def witness : Array ℕ := #[3,11,5,3,0,0,3,5,0,3,0,0,3,0,0,3,7,5,3,31,47,3,5,7,3,13,37,3,0,0,3,0,5,3,11,17,3,5,13,3,23,0,3,0,7,3,0,5,3,0,31,3,5,0,3,19,11,3,7,0,3,43,5,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(256+i.val)+1; let w:=witness[i.val]!; z∈roots2048.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup2048 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 2048≤z) (hi : z<2560) : ∃ A∈roots2048,A.p=z := by
  let i : Fin 64:=⟨z/8-256,by omega⟩
  have eq : 8*(256+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
