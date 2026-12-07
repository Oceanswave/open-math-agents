import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket35840w1024:List RootData:=[⟨35897,28108889198732⟩,⟨35969,11704657681826⟩,⟨35977,40514229813713⟩,⟨35993,2730611454660⟩,⟨36017,23391335050211⟩,⟨36073,23608616824606⟩,⟨36097,13750684611542⟩,⟨36137,11196102789530⟩,⟨36161,6665130480567⟩,⟨36209,31681189514004⟩,⟨36217,2669234482235⟩,⟨36241,32917653829893⟩,⟨36313,6048800251019⟩,⟨36353,15994006934274⟩,⟨36433,45971814553048⟩,⟨36457,18283742044779⟩,⟨36473,46057611638821⟩,⟨36497,36353713711090⟩,⟨36529,30346236013467⟩,⟨36697,33465301856214⟩,⟨36713,9648441996540⟩,⟨36721,37092853191842⟩,⟨36761,32259909404574⟩,⟨36793,21667485412040⟩,⟨36809,31970395484835⟩,⟨36833,44480746248019⟩,⟨36857,39522498600102⟩]
private def fs:Array ℕ:=#[3,11,23,3,29,53,3,0,5,3,17,19,3,5,157,3,0,0,3,0,7,3,0,5,3,23,13,3,5,0,3,151,0,3,7,41,3,0,5,3,0,7,3,5,17,3,0,0,3,19,0,3,13,5,3,7,11,3,5,0,3,17,7,3,0,13,3,11,5,3,89,23,3,5,0,3,7,0,3,0,191,3,0,5,3,59,0,3,5,11,3,13,79,3,23,17,3,7,5,3,11,67,3,5,7,3,19,0,3,0,0,3,17,5,3,0,83,3,5,0,3,0,11,3,0,7,3,0]
private theorem table : ∀ i:Fin 128,let z:=8*(4480+i.val)+1;let w:=fs[i.val]!;z∈bucket35840w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose35840w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:35840≤z) (hi:z<36864) : ∃ A∈bucket35840w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-4480,by omega⟩
  have eq : 8*(4480+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
