import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket149504w1024:List RootData:=[⟨149521,498408877660612⟩,⟨149561,3183100339789176⟩,⟨149689,1446035157839813⟩,⟨149713,2018360248360774⟩,⟨149729,2399784165442100⟩,⟨149873,1761772755337262⟩,⟨149921,2917541935968589⟩,⟨149953,2473043583100666⟩,⟨149969,3317619261062963⟩,⟨149993,2388835120425602⟩,⟨150001,47575206263265⟩,⟨150041,2370579551436575⟩,⟨150089,2147299218461122⟩,⟨150097,1667753013071965⟩,⟨150169,1006629914781591⟩,⟨150193,3313737736672582⟩,⟨150209,3305697735837808⟩,⟨150217,2612529094375335⟩,⟨150329,2461949011482487⟩,⟨150377,2076235576956339⟩,⟨150401,55552269746750⟩,⟨150473,328750149822976⟩,⟨150497,2253269151834970⟩]
private def fs:Array ℕ:=#[3,7,0,3,229,5,3,0,7,3,5,227,3,41,13,3,11,151,3,109,5,3,7,0,3,5,0,3,0,7,3,17,31,3,19,5,3,59,11,3,5,269,3,7,277,3,0,71,3,11,5,3,0,13,3,5,0,3,0,47,3,0,0,3,7,5,3,0,181,3,5,7,3,0,0,3,43,23,3,13,5,3,11,0,3,5,0,3,0,0,3,19,7,3,31,5,3,67,137,3,5,83,3,0,11,3,7,53,3,0,5,3,0,7,3,5,17,3,13,43,3,0,29,3,0,5,3,7]
private theorem table : ∀ i:Fin 128,let z:=8*(18688+i.val)+1;let w:=fs[i.val]!;z∈bucket149504w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose149504w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:149504≤z) (hi:z<150528) : ∃ A∈bucket149504w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-18688,by omega⟩
  have eq : 8*(18688+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
