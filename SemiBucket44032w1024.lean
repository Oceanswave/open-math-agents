import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket44032w1024:List RootData:=[⟨44041,63130909880574⟩,⟨44089,17879500967465⟩,⟨44129,53008248592841⟩,⟨44201,13004584745390⟩,⟨44249,25506626312641⟩,⟨44257,69775663094243⟩,⟨44273,44962048422509⟩,⟨44281,80475748492378⟩,⟨44417,509387991555⟩,⟨44449,85083783403995⟩,⟨44497,4498295070340⟩,⟨44537,66148678552948⟩,⟨44617,77306276578262⟩,⟨44633,30461667203122⟩,⟨44641,76058278197279⟩,⟨44657,47697382245106⟩,⟨44729,44296201036123⟩,⟨44753,88046602195144⟩,⟨44777,18116232188165⟩,⟨44809,68455159207122⟩,⟨44953,21637624470530⟩]
private def fs:Array ℕ:=#[11,0,3,13,5,3,17,0,3,5,31,3,0,19,3,67,13,3,7,5,3,0,11,3,5,7,3,0,0,3,0,0,3,11,5,3,23,97,3,5,17,3,13,199,3,103,7,3,0,5,3,19,0,3,5,11,3,17,0,3,7,211,3,0,5,3,11,7,3,5,19,3,31,0,3,0,0,3,0,5,3,7,23,3,5,61,3,0,7,3,0,17,3,0,5,3,71,0,3,5,107,3,7,31,3,23,37,3,17,5,3,29,179,3,5,0,3,193,41,3,13,11,3,7,5,3,73,19]
private theorem table : ∀ i:Fin 128,let z:=8*(5504+i.val)+1;let w:=fs[i.val]!;z∈bucket44032w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose44032w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:44032≤z) (hi:z<45056) : ∃ A∈bucket44032w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-5504,by omega⟩
  have eq : 8*(5504+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
