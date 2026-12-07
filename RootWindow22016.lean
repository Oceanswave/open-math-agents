import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots22016 : List RootData := [⟨22073,3055055599411⟩, ⟨22129,6828031797098⟩, ⟨22153,5228821734619⟩, ⟨22193,6029002991735⟩, ⟨22273,9176995945903⟩, ⟨22369,3715870978963⟩, ⟨22409,2999056240487⟩, ⟨22433,10488186098745⟩, ⟨22441,2565394187090⟩, ⟨22481,7192701844140⟩]
private def witness : Array ℕ := #[3,5,11,3,17,7,3,0,71,3,19,5,3,11,0,3,5,0,3,7,67,3,0,149,3,13,5,3,23,19,3,5,0,3,31,11,3,53,13,3,7,5,3,59,0,3,5,7,3,0,29,3,0,0,3,17,5,3,0,43,3,5,47,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(2752+i.val)+1; let w:=witness[i.val]!; z∈roots22016.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup22016 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 22016≤z) (hi : z<22528) : ∃ A∈roots22016,A.p=z := by
  let i : Fin 64:=⟨z/8-2752,by omega⟩
  have eq : 8*(2752+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
