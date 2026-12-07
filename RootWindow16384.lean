import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots16384 : List RootData := [⟨16417,218200412286⟩, ⟨16433,360408136151⟩, ⟨16481,1357220244262⟩, ⟨16529,1887011447741⟩, ⟨16553,2115964991323⟩, ⟨16561,3365534864271⟩, ⟨16633,588502426016⟩, ⟨16649,3888180961592⟩, ⟨16657,3793883541524⟩, ⟨16673,2447648840523⟩, ⟨16729,331956694424⟩, ⟨16889,1194852921572⟩]
private def witness : Array ℕ := #[5,13,3,61,0,3,0,41,3,7,5,3,0,11,3,5,7,3,0,23,3,0,0,3,11,5,3,13,17,3,5,0,3,0,0,3,0,7,3,59,5,3,23,0,3,5,11,3,41,19,3,7,53,3,67,5,3,11,7,3,5,47,3,0]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(2048+i.val)+1; let w:=witness[i.val]!; z∈roots16384.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup16384 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 16384≤z) (hi : z<16896) : ∃ A∈roots16384,A.p=z := by
  let i : Fin 64:=⟨z/8-2048,by omega⟩
  have eq : 8*(2048+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
