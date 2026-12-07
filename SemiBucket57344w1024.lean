import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket57344w1024:List RootData:=[⟨57457,96581796536899⟩,⟨57529,65068356635472⟩,⟨57593,114273123549090⟩,⟨57601,1146697337688⟩,⟨57641,106487228666337⟩,⟨57649,7044246420029⟩,⟨57689,130994869793109⟩,⟨57697,1612402265072⟩,⟨57713,85026482570702⟩,⟨57737,115494253099812⟩,⟨57793,180622813704569⟩,⟨57809,4998686823067⟩,⟨57881,81123933732992⟩,⟨57977,178863311790346⟩,⟨58049,121882490305579⟩,⟨58057,131092523045756⟩,⟨58073,57013137865820⟩,⟨58129,177704132232979⟩,⟨58153,170908789346667⟩,⟨58169,74199544648641⟩,⟨58193,178731888328215⟩,⟨58217,12284922676214⟩,⟨58313,20387105792033⟩,⟨58321,86123489236977⟩,⟨58337,137711356392001⟩]
private def fs:Array ℕ:=#[3,83,19,3,181,5,3,61,11,3,5,79,3,7,0,3,13,47,3,11,5,3,97,0,3,5,67,3,23,13,3,0,0,3,7,5,3,0,0,3,5,7,3,0,0,3,0,197,3,0,5,3,11,41,3,5,0,3,0,17,3,151,7,3,47,5,3,0,13,3,5,29,3,53,11,3,7,149,3,0,5,3,31,7,3,5,131,3,0,0,3,0,241,3,13,5,3,7,0,3,5,0,3,0,7,3,0,11,3,0,5,3,139,31,3,5,19,3,7,97,3,0,0,3,0,5,3,17]
private theorem table : ∀ i:Fin 128,let z:=8*(7168+i.val)+1;let w:=fs[i.val]!;z∈bucket57344w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose57344w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:57344≤z) (hi:z<58368) : ∃ A∈bucket57344w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-7168,by omega⟩
  have eq : 8*(7168+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
