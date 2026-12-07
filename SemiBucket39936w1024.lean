import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket39936w1024:List RootData:=[⟨39937,53073462673695⟩,⟨39953,52866806594308⟩,⟨40009,52068916849938⟩,⟨40129,20890632463396⟩,⟨40153,45331219000289⟩,⟨40169,56595754126563⟩,⟨40177,14609783750171⟩,⟨40193,33051758798697⟩,⟨40241,32362019186891⟩,⟨40289,35150608635413⟩,⟨40361,63358657015286⟩,⟨40433,48575751397956⟩,⟨40529,37495704792590⟩,⟨40577,5376897287406⟩,⟨40609,62762979717928⟩,⟨40697,30148123080193⟩,⟨40801,66902364209308⟩,⟨40841,27903842611055⟩,⟨40849,47038089652265⟩,⟨40897,46885997026960⟩]
private def fs:Array ℕ:=#[0,3,0,89,3,7,5,3,13,0,3,5,7,3,29,41,3,11,149,3,101,5,3,53,0,3,5,0,3,0,0,3,0,7,3,131,5,3,0,11,3,5,17,3,0,59,3,7,61,3,11,5,3,0,7,3,5,31,3,17,13,3,0,37,3,23,5,3,7,19,3,5,11,3,0,7,3,107,47,3,0,5,3,11,0,3,5,179,3,7,109,3,89,17,3,0,5,3,43,13,3,5,83,3,59,11,3,19,0,3,7,5,3,0,0,3,5,7,3,31,0,3,163,151,3,13,5,3]
private theorem table : ∀ i:Fin 128,let z:=8*(4992+i.val)+1;let w:=fs[i.val]!;z∈bucket39936w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose39936w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:39936≤z) (hi:z<40960) : ∃ A∈bucket39936w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-4992,by omega⟩
  have eq : 8*(4992+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
