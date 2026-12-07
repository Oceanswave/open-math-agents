import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket53248w1024:List RootData:=[⟨53281,55004727809680⟩,⟨53353,117498441092584⟩,⟨53377,67584981972290⟩,⟨53401,53773040292287⟩,⟨53441,84349994707909⟩,⟨53569,42739042054787⟩,⟨53593,122835045629206⟩,⟨53609,56352421368738⟩,⟨53617,84831181863397⟩,⟨53633,64646186566380⟩,⟨53657,154270619598735⟩,⟨53681,46185617829301⟩,⟨53777,18479330397847⟩,⟨53849,49305880361593⟩,⟨53857,120602063706379⟩,⟨53881,69767265515894⟩,⟨53897,102631943406545⟩,⟨53993,28718424982579⟩,⟨54001,71052323405776⟩,⟨54049,99663047320998⟩,⟨54121,45960263633306⟩,⟨54193,82568240908640⟩,⟨54217,50737683545818⟩]
private def fs:Array ℕ:=#[7,19,3,11,0,3,223,5,3,71,17,3,5,0,3,83,0,3,107,0,3,7,5,3,0,11,3,5,7,3,89,61,3,59,13,3,11,5,3,19,0,3,5,0,3,0,0,3,0,7,3,0,5,3,0,53,3,5,11,3,13,17,3,7,37,3,0,5,3,11,7,3,5,13,3,0,0,3,17,0,3,0,5,3,7,199,3,5,163,3,29,7,3,0,0,3,19,5,3,13,0,3,5,23,3,7,47,3,53,0,3,43,5,3,41,19,3,5,0,3,151,0,3,193,11,3,7,5]
private theorem table : ∀ i:Fin 128,let z:=8*(6656+i.val)+1;let w:=fs[i.val]!;z∈bucket53248w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose53248w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:53248≤z) (hi:z<54272) : ∃ A∈bucket53248w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-6656,by omega⟩
  have eq : 8*(6656+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
