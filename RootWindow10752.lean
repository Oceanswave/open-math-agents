import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots10752 : List RootData := [⟨10753,414474363427⟩, ⟨10889,490662256208⟩, ⟨10937,576440790564⟩, ⟨10993,443088658824⟩, ⟨11057,860343461513⟩, ⟨11113,1329731155459⟩, ⟨11161,277132672545⟩, ⟨11177,836742740734⟩, ⟨11257,1255650641972⟩]
private def witness : Array ℕ := #[0,3,11,13,3,43,7,3,29,5,3,37,19,3,5,83,3,0,17,3,7,67,3,0,5,3,97,7,3,5,0,3,101,23,3,11,61,3,0,5,3,7,13,3,5,0,3,31,7,3,19,0,3,0,5,3,23,11,3,5,47,3,7,0]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(1344+i.val)+1; let w:=witness[i.val]!; z∈roots10752.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup10752 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 10752≤z) (hi : z<11264) : ∃ A∈roots10752,A.p=z := by
  let i : Fin 64:=⟨z/8-1344,by omega⟩
  have eq : 8*(1344+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
