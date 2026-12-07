import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket63488w1024:List RootData:=[⟨63521,244793871197516⟩,⟨63577,29612988113928⟩,⟨63601,37373742166306⟩,⟨63617,38191371666284⟩,⟨63649,44664977182003⟩,⟨63689,173818001147154⟩,⟨63697,109669351421033⟩,⟨63737,112093798648135⟩,⟨63761,207072303086028⟩,⟨63793,23305872773079⟩,⟨63809,127541542065490⟩,⟨63841,180188484393105⟩,⟨63857,83841153009810⟩,⟨63913,93744217626252⟩,⟨63929,103391581691261⟩,⟨63977,180052991089903⟩,⟨64033,96912273084372⟩,⟨64081,109592370522917⟩,⟨64153,19826803176544⟩,⟨64217,93814284118621⟩,⟨64433,45918820749022⟩,⟨64489,254128547751079⟩]
private def fs:Array ℕ:=#[3,7,5,3,0,17,3,5,7,3,11,0,3,19,0,3,0,5,3,23,0,3,5,41,3,0,0,3,13,7,3,0,5,3,0,43,3,5,0,3,0,13,3,7,0,3,0,5,3,127,7,3,5,0,3,0,17,3,31,167,3,0,5,3,7,11,3,5,0,3,19,7,3,17,0,3,11,5,3,37,13,3,5,0,3,7,29,3,23,19,3,0,5,3,227,47,3,5,11,3,53,113,3,73,131,3,7,5,3,11,59,3,5,7,3,29,37,3,0,13,3,43,5,3,17,0,3,5]
private theorem table : ∀ i:Fin 128,let z:=8*(7936+i.val)+1;let w:=fs[i.val]!;z∈bucket63488w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose63488w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:63488≤z) (hi:z<64512) : ∃ A∈bucket63488w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-7936,by omega⟩
  have eq : 8*(7936+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
