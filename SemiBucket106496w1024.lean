import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket106496w1024:List RootData:=[⟨106537,168990053658948⟩,⟨106649,252022121792508⟩,⟨106657,1196974481556327⟩,⟨106681,327799650280982⟩,⟨106721,814541557288122⟩,⟨106753,808735298033214⟩,⟨106801,1070744336266256⟩,⟨106921,240421087681463⟩,⟨106937,1091117076291271⟩,⟨106961,1218008685553949⟩,⟨106993,430118131491154⟩,⟨107033,1031851962854966⟩,⟨107057,819958421423375⟩,⟨107089,92570181655013⟩,⟨107137,1138645088904511⟩,⟨107201,1060143324622108⟩,⟨107209,121208471686900⟩,⟨107273,196011423949204⟩,⟨107377,835538711010102⟩,⟨107441,1000484207217196⟩,⟨107449,359147384196427⟩,⟨107473,596227898902875⟩]
private def fs:Array ℕ:=#[3,5,11,3,307,0,3,127,7,3,197,5,3,11,19,3,5,29,3,0,0,3,7,0,3,23,5,3,0,7,3,5,0,3,13,11,3,269,0,3,223,5,3,7,59,3,5,13,3,89,7,3,17,0,3,0,5,3,0,41,3,5,0,3,7,103,3,0,11,3,0,5,3,13,0,3,5,43,3,11,0,3,83,101,3,7,5,3,0,0,3,5,7,3,23,283,3,0,71,3,41,5,3,17,29,3,5,31,3,19,0,3,11,7,3,163,5,3,0,0,3,5,0,3,47,13,3,7]
private theorem table : ∀ i:Fin 128,let z:=8*(13312+i.val)+1;let w:=fs[i.val]!;z∈bucket106496w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose106496w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:106496≤z) (hi:z<107520) : ∃ A∈bucket106496w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-13312,by omega⟩
  have eq : 8*(13312+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
