import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket114688w1024:List RootData:=[⟨114689,596620787024423⟩,⟨114713,1243839716448747⟩,⟨114761,1204010585666487⟩,⟨114769,440851967722160⟩,⟨114809,691462363585355⟩,⟨114833,1057252855467992⟩,⟨114889,1356154326495818⟩,⟨114913,1305772100753055⟩,⟨115001,1457547574650459⟩,⟨115057,843623466854319⟩,⟨115153,1109480099356536⟩,⟨115201,80782280605478⟩,⟨115249,1155847944595214⟩,⟨115321,1033313058338150⟩,⟨115337,589723867742057⟩,⟨115361,783429560418867⟩,⟨115513,343768305129200⟩,⟨115553,1366598227194497⟩,⟨115561,131167255528183⟩,⟨115601,1030362656549281⟩,⟨115657,1075827387697103⟩]
private def fs:Array ℕ:=#[0,11,3,0,89,3,7,5,3,0,0,3,5,7,3,0,19,3,0,41,3,331,5,3,13,0,3,5,0,3,281,17,3,139,7,3,23,5,3,0,47,3,5,37,3,11,0,3,7,157,3,179,5,3,19,7,3,5,0,3,41,149,3,13,0,3,29,5,3,7,0,3,5,19,3,31,7,3,11,0,3,0,5,3,0,43,3,5,257,3,7,211,3,89,67,3,263,5,3,17,11,3,5,0,3,23,31,3,0,0,3,7,5,3,0,13,3,5,7,3,109,0,3,131,29,3,127,5]
private theorem table : ∀ i:Fin 128,let z:=8*(14336+i.val)+1;let w:=fs[i.val]!;z∈bucket114688w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose114688w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:114688≤z) (hi:z<115712) : ∃ A∈bucket114688w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-14336,by omega⟩
  have eq : 8*(14336+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
