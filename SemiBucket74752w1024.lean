import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket74752w1024:List RootData:=[⟨74761,6423757354647⟩,⟨74857,281526026123545⟩,⟨74873,208126623162354⟩,⟨74897,124646468934194⟩,⟨74929,387724550885456⟩,⟨75017,225599004359607⟩,⟨75041,416806012703429⟩,⟨75161,207979153590161⟩,⟨75169,291575318511396⟩,⟨75193,296713481272282⟩,⟨75209,233007879131820⟩,⟨75217,381359290593834⟩,⟨75289,407862991135767⟩,⟨75329,230629618712445⟩,⟨75337,317775800142126⟩,⟨75353,407353835223644⟩,⟨75377,355437375317589⟩,⟨75401,84462994624583⟩,⟨75521,255865339408784⟩,⟨75553,289421646393610⟩,⟨75577,225975319906118⟩,⟨75617,133501185646958⟩,⟨75641,118881248234795⟩,⟨75689,118355371502803⟩,⟨75721,115020321617383⟩]
private def fs:Array ℕ:=#[7,0,3,37,5,3,131,7,3,5,11,3,29,0,3,0,103,3,0,5,3,7,0,3,5,17,3,61,7,3,19,179,3,0,5,3,0,13,3,5,37,3,7,11,3,31,43,3,227,5,3,0,0,3,5,0,3,0,0,3,23,67,3,7,5,3,83,0,3,5,7,3,0,0,3,0,11,3,0,5,3,0,73,3,5,241,3,11,61,3,71,7,3,17,5,3,0,47,3,5,0,3,13,0,3,7,19,3,0,5,3,0,7,3,5,13,3,0,59,3,11,0,3,53,5,3,7,17]
private theorem table : ∀ i:Fin 128,let z:=8*(9344+i.val)+1;let w:=fs[i.val]!;z∈bucket74752w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose74752w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:74752≤z) (hi:z<75776) : ∃ A∈bucket74752w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-9344,by omega⟩
  have eq : 8*(9344+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
