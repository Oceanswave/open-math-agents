import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket76800w1024:List RootData:=[⟨76801,376396600664510⟩,⟨76873,450521205812675⟩,⟨76913,162556140981501⟩,⟨76961,324349881944766⟩,⟨77017,313826285182805⟩,⟨77041,182744322035435⟩,⟨77081,393193795935110⟩,⟨77137,294039364306108⟩,⟨77153,24358332709640⟩,⟨77201,160795055141915⟩,⟨77249,53101346492792⟩,⟨77369,292312035281648⟩,⟨77377,50826811966138⟩,⟨77417,291989541330325⟩,⟨77489,72460750457480⟩,⟨77513,16701552099674⟩,⟨77521,148957308213233⟩,⟨77569,380699087834647⟩,⟨77617,210116095587909⟩,⟨77641,113368563669284⟩,⟨77681,186671392380308⟩,⟨77689,191646627240026⟩,⟨77713,261543229779414⟩,⟨77761,296547189833810⟩,⟨77801,176870632386818⟩]
private def fs:Array ℕ:=#[0,3,13,5,3,43,31,3,5,0,3,23,131,3,0,13,3,7,5,3,0,19,3,5,7,3,53,0,3,11,0,3,251,5,3,0,127,3,5,59,3,13,0,3,0,7,3,71,5,3,0,11,3,5,13,3,0,23,3,7,109,3,11,5,3,167,7,3,5,103,3,0,0,3,193,17,3,0,5,3,7,41,3,5,11,3,0,7,3,0,0,3,17,5,3,11,0,3,5,31,3,7,0,3,29,0,3,79,5,3,0,0,3,5,0,3,19,11,3,13,0,3,7,5,3,0,17,3]
private theorem table : ∀ i:Fin 128,let z:=8*(9600+i.val)+1;let w:=fs[i.val]!;z∈bucket76800w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose76800w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:76800≤z) (hi:z<77824) : ∃ A∈bucket76800w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-9600,by omega⟩
  have eq : 8*(9600+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
