import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket75776w1024:List RootData:=[⟨75793,299469818683448⟩,⟨75833,288657451722157⟩,⟨75913,422143228521824⟩,⟨75937,211407326159787⟩,⟨76001,353726365567026⟩,⟨76081,366460586122453⟩,⟨76129,164014113573874⟩,⟨76249,385133404782300⟩,⟨76289,164253540500323⟩,⟨76369,358250533439391⟩,⟨76441,62117085807408⟩,⟨76481,89154290179323⟩,⟨76537,296905982267397⟩,⟨76561,261686590414173⟩,⟨76649,462282353467⟩,⟨76673,255068110110999⟩,⟨76697,93689618428042⟩,⟨76753,216302397412550⟩,⟨76777,191749886266114⟩]
private def fs:Array ℕ:=#[3,5,0,3,41,7,3,0,149,3,31,5,3,13,11,3,5,0,3,7,0,3,151,37,3,11,5,3,0,29,3,5,139,3,113,19,3,127,0,3,7,5,3,163,0,3,5,7,3,59,17,3,13,181,3,199,5,3,11,0,3,5,89,3,0,13,3,17,7,3,23,5,3,19,0,3,5,79,3,109,11,3,7,0,3,101,5,3,0,7,3,5,19,3,103,0,3,37,0,3,73,5,3,7,13,3,5,197,3,0,7,3,0,11,3,0,5,3,17,277,3,5,0,3,7,0,3,41]
private theorem table : ∀ i:Fin 128,let z:=8*(9472+i.val)+1;let w:=fs[i.val]!;z∈bucket75776w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose75776w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:75776≤z) (hi:z<76800) : ∃ A∈bucket75776w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-9472,by omega⟩
  have eq : 8*(9472+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
