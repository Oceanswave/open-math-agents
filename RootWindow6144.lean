import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots6144 : List RootData := [⟨6217,85153056985⟩, ⟨6257,5841592575⟩, ⟨6329,213153407087⟩, ⟨6337,175162325628⟩, ⟨6353,205175796032⟩, ⟨6361,133510478872⟩, ⟨6449,248705147526⟩, ⟨6473,5771003241⟩, ⟨6481,271695153368⟩, ⟨6521,271804416108⟩, ⟨6529,157299219744⟩, ⟨6553,63456883695⟩, ⟨6569,93208152653⟩, ⟨6577,116742003219⟩]
private def witness : Array ℕ := #[5,3,61,31,3,5,11,3,7,0,3,23,79,3,0,5,3,11,19,3,5,59,3,0,0,3,0,0,3,7,5,3,37,13,3,5,7,3,0,11,3,0,0,3,73,5,3,0,0,3,5,0,3,0,0,3,19,7,3,13,5,3,29,61]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(768+i.val)+1; let w:=witness[i.val]!; z∈roots6144.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup6144 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 6144≤z) (hi : z<6656) : ∃ A∈roots6144,A.p=z := by
  let i : Fin 64:=⟨z/8-768,by omega⟩
  have eq : 8*(768+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
