import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots3072 : List RootData := [⟨3089,13434291849⟩, ⟨3121,7010065331⟩, ⟨3137,16640208188⟩, ⟨3169,1669006484⟩, ⟨3209,8955122065⟩, ⟨3217,11698901012⟩, ⟨3257,16684867651⟩, ⟨3313,8560786309⟩, ⟨3329,1208188061⟩, ⟨3361,6958106859⟩, ⟨3433,28485576789⟩, ⟨3449,34400426974⟩, ⟨3457,14240200568⟩, ⟨3529,28552589788⟩]
private def witness : Array ℕ := #[7,3,0,19,3,11,0,3,0,5,3,29,0,3,5,31,3,0,0,3,53,7,3,0,5,3,17,11,3,5,0,3,0,47,3,7,0,3,11,5,3,19,7,3,5,0,3,0,0,3,23,59,3,13,5,3,7,0,3,5,11,3,43,7]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(384+i.val)+1; let w:=witness[i.val]!; z∈roots3072.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup3072 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 3072≤z) (hi : z<3584) : ∃ A∈roots3072,A.p=z := by
  let i : Fin 64:=⟨z/8-384,by omega⟩
  have eq : 8*(384+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
