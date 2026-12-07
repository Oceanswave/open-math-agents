import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots3584 : List RootData := [⟨3593,36682792427⟩, ⟨3617,11090473660⟩, ⟨3673,30150017832⟩, ⟨3697,20608500730⟩, ⟨3761,24386488325⟩, ⟨3769,15672493656⟩, ⟨3793,26582562469⟩, ⟨3833,29303591659⟩, ⟨3881,8277840815⟩, ⟨3889,40397698595⟩, ⟨3929,13017077890⟩, ⟨4001,59951993338⟩, ⟨4049,58112628044⟩, ⟨4057,58377519609⟩, ⟨4073,42937746361⟩]
private def witness : Array ℕ := #[3,0,13,3,0,5,3,11,41,3,5,0,3,7,0,3,47,61,3,37,5,3,0,0,3,5,0,3,13,11,3,0,23,3,7,5,3,0,0,3,5,7,3,0,31,3,59,17,3,41,5,3,0,19,3,5,37,3,0,0,3,0,7,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(448+i.val)+1; let w:=witness[i.val]!; z∈roots3584.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup3584 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 3584≤z) (hi : z<4096) : ∃ A∈roots3584,A.p=z := by
  let i : Fin 64:=⟨z/8-448,by omega⟩
  have eq : 8*(448+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
