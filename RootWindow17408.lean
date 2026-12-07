import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots17408 : List RootData := [⟨17417,3380414371203⟩, ⟨17449,2835523422027⟩, ⟨17489,453406541773⟩, ⟨17497,1098598343585⟩, ⟨17569,3965648147344⟩, ⟨17609,4592183586325⟩, ⟨17657,138415239720⟩, ⟨17681,4438368765417⟩, ⟨17713,5054344366375⟩, ⟨17729,1952086371607⟩, ⟨17737,4194334510779⟩, ⟨17761,16348320788⟩, ⟨17881,2552754303451⟩]
private def witness : Array ℕ := #[3,0,5,3,107,0,3,5,101,3,0,0,3,83,7,3,13,5,3,17,0,3,5,73,3,0,79,3,7,13,3,0,5,3,0,7,3,5,0,3,0,0,3,41,0,3,29,5,3,7,11,3,5,17,3,13,7,3,61,0,3,11,5,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(2176+i.val)+1; let w:=witness[i.val]!; z∈roots17408.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup17408 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 17408≤z) (hi : z<17920) : ∃ A∈roots17408,A.p=z := by
  let i : Fin 64:=⟨z/8-2176,by omega⟩
  have eq : 8*(2176+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
