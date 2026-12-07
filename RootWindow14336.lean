import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots14336 : List RootData := [⟨14369,1492837664257⟩, ⟨14401,1557943064733⟩, ⟨14449,673310353075⟩, ⟨14489,2441766588366⟩, ⟨14537,2738487916965⟩, ⟨14561,2259001006306⟩, ⟨14593,4533706545⟩, ⟨14633,993182404832⟩, ⟨14657,441059623883⟩, ⟨14713,1814617520812⟩, ⟨14737,1005947862551⟩, ⟨14753,1345595821737⟩]
private def witness : Array ℕ := #[3,5,31,3,0,11,3,37,0,3,13,5,3,7,0,3,5,41,3,0,7,3,23,13,3,0,5,3,0,17,3,5,0,3,7,47,3,0,11,3,0,5,3,53,37,3,5,0,3,11,0,3,0,29,3,7,5,3,19,59,3,5,7,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(1792+i.val)+1; let w:=witness[i.val]!; z∈roots14336.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup14336 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 14336≤z) (hi : z<14848) : ∃ A∈roots14336,A.p=z := by
  let i : Fin 64:=⟨z/8-1792,by omega⟩
  have eq : 8*(1792+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
