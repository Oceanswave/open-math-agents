import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket172032w1024:List RootData:=[⟨172049,2789982614956217⟩,⟨172097,1342938337332558⟩,⟨172153,4655470057237095⟩,⟨172169,1682150951408320⟩,⟨172217,2752846284162792⟩,⟨172297,703002531321188⟩,⟨172313,678161665642341⟩,⟨172321,3500216298196741⟩,⟨172433,3991700580992429⟩,⟨172441,591135924267610⟩,⟨172489,1082346676432886⟩,⟨172553,3528925422862374⟩,⟨172561,3031100367497432⟩,⟨172633,2402114634085905⟩,⟨172649,1486731890101844⟩,⟨172657,3136505065755992⟩,⟨172673,466444611747347⟩,⟨172681,3179708074973238⟩,⟨172721,4610374586263386⟩,⟨172801,4547481406876173⟩,⟨172849,5038981301125753⟩,⟨172969,1652214118020845⟩,⟨172993,1357130521281063⟩]
private def fs:Array ℕ:=#[71,3,0,17,3,11,7,3,0,5,3,19,43,3,5,0,3,0,167,3,7,23,3,0,5,3,41,7,3,5,19,3,13,0,3,0,0,3,11,5,3,7,97,3,5,13,3,53,7,3,0,0,3,37,5,3,173,0,3,5,11,3,7,47,3,0,0,3,19,5,3,11,101,3,5,0,3,0,0,3,0,0,3,7,5,3,0,19,3,5,7,3,197,11,3,67,0,3,43,5,3,307,0,3,5,17,3,83,41,3,13,7,3,23,5,3,257,0,3,5,0,3,17,13,3,7,11,3]
private theorem table : ∀ i:Fin 128,let z:=8*(21504+i.val)+1;let w:=fs[i.val]!;z∈bucket172032w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose172032w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:172032≤z) (hi:z<173056) : ∃ A∈bucket172032w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-21504,by omega⟩
  have eq : 8*(21504+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
