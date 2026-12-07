import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket55296w1024:List RootData:=[⟨55313,137193102660043⟩,⟨55337,103253009372685⟩,⟨55441,133059560820981⟩,⟨55457,151748702340571⟩,⟨55529,74143212905207⟩,⟨55609,152083723907481⟩,⟨55633,31120099857298⟩,⟨55673,125565744117697⟩,⟨55681,58195436948798⟩,⟨55697,126083381563753⟩,⟨55721,65297720119711⟩,⟨55793,97531570176455⟩,⟨55817,170902694339362⟩,⟨55849,66461459837242⟩,⟨55889,153134228883536⟩,⟨55897,72276459949170⟩,⟨55921,64763957874837⟩,⟨56009,54769334169449⟩,⟨56041,174233908529394⟩,⟨56081,167806319245254⟩,⟨56113,54163667486140⟩,⟨56209,93722857345493⟩,⟨56249,18860144588402⟩]
private def fs:Array ℕ:=#[11,3,0,7,3,0,5,3,23,17,3,5,13,3,67,151,3,7,0,3,0,5,3,109,7,3,5,43,3,0,19,3,73,11,3,149,5,3,7,0,3,5,0,3,11,7,3,0,0,3,0,5,3,0,23,3,5,127,3,7,17,3,0,41,3,0,5,3,19,0,3,5,59,3,0,0,3,11,0,3,7,5,3,107,97,3,5,7,3,0,13,3,137,0,3,29,5,3,0,11,3,5,0,3,37,73,3,233,7,3,11,5,3,43,0,3,5,53,3,0,101,3,7,23,3,19,5,3]
private theorem table : ∀ i:Fin 128,let z:=8*(6912+i.val)+1;let w:=fs[i.val]!;z∈bucket55296w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose55296w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:55296≤z) (hi:z<56320) : ∃ A∈bucket55296w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-6912,by omega⟩
  have eq : 8*(6912+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
