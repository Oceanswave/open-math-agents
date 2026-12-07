import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket43008w1024:List RootData:=[⟨43049,44653960728917⟩,⟨43177,22489786314109⟩,⟨43201,17161197363736⟩,⟨43313,67529958247373⟩,⟨43321,23865977320632⟩,⟨43441,34717461705520⟩,⟨43457,65495160750063⟩,⟨43481,75776464696432⟩,⟨43577,68486820798275⟩,⟨43609,40196940819022⟩,⟨43633,35098596258618⟩,⟨43649,49761731350451⟩,⟨43721,23367681436151⟩,⟨43753,29681808802751⟩,⟨43777,9367106126869⟩,⟨43793,79347792826037⟩,⟨43801,52463884919841⟩,⟨43889,43456747912763⟩,⟨43913,75607028422121⟩,⟨43961,4249518508126⟩,⟨43969,34869913804780⟩,⟨44017,76770178240554⟩]
private def fs:Array ℕ:=#[41,3,5,23,3,0,7,3,19,67,3,71,5,3,13,17,3,5,11,3,7,0,3,47,0,3,23,5,3,11,61,3,5,109,3,73,29,3,0,0,3,7,5,3,131,31,3,5,7,3,83,11,3,13,0,3,0,5,3,0,157,3,5,53,3,19,13,3,97,7,3,0,5,3,59,0,3,5,0,3,0,149,3,7,11,3,37,5,3,0,7,3,5,0,3,11,0,3,0,0,3,43,5,3,7,13,3,5,73,3,0,7,3,0,167,3,53,5,3,0,0,3,5,29,3,7,0,3]
private theorem table : ∀ i:Fin 128,let z:=8*(5376+i.val)+1;let w:=fs[i.val]!;z∈bucket43008w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose43008w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:43008≤z) (hi:z<44032) : ∃ A∈bucket43008w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-5376,by omega⟩
  have eq : 8*(5376+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
