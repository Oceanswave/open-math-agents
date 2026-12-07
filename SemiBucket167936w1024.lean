import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket167936w1024:List RootData:=[⟨167953,1483894862426223⟩,⟨168089,3232761657163790⟩,⟨168193,4244485389364083⟩,⟨168281,718363020869967⟩,⟨168353,4712980670053684⟩,⟨168409,2307462533213061⟩,⟨168433,1626797838258398⟩,⟨168449,214878125257406⟩,⟨168457,1742518687049⟩,⟨168481,1656166105923927⟩,⟨168601,1087707903764348⟩,⟨168617,146971142564416⟩,⟨168673,3016325269551702⟩,⟨168697,2927528537458831⟩,⟨168713,1992517996055200⟩,⟨168737,1438249648471872⟩,⟨168761,3397953981229960⟩,⟨168769,1301087770373307⟩,⟨168913,3374715798449271⟩,⟨168937,743678947097555⟩]
private def fs:Array ℕ:=#[3,5,0,3,23,17,3,7,43,3,19,5,3,197,7,3,5,131,3,0,107,3,11,89,3,383,5,3,7,19,3,5,0,3,59,7,3,13,83,3,113,5,3,0,11,3,5,37,3,7,13,3,0,31,3,11,5,3,47,0,3,5,0,3,0,0,3,19,0,3,7,5,3,17,127,3,5,7,3,101,29,3,53,0,3,0,5,3,11,13,3,5,0,3,43,0,3,0,7,3,0,5,3,0,0,3,5,17,3,29,11,3,7,109,3,13,5,3,281,7,3,5,0,3,17,0,3,107]
private theorem table : ∀ i:Fin 128,let z:=8*(20992+i.val)+1;let w:=fs[i.val]!;z∈bucket167936w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose167936w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:167936≤z) (hi:z<168960) : ∃ A∈bucket167936w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-20992,by omega⟩
  have eq : 8*(20992+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
