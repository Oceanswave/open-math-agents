import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket140288w1024:List RootData:=[⟨140297,947160931203735⟩,⟨140321,1700175274744782⟩,⟨140401,1564418725154408⟩,⟨140417,268621492238734⟩,⟨140449,1900461107680589⟩,⟨140473,1196773905918632⟩,⟨140521,1070224752730098⟩,⟨140593,2275806930178460⟩,⟨140617,2585685714721693⟩,⟨140681,1944713926444261⟩,⟨140689,1614518107823640⟩,⟨140729,527480317604197⟩,⟨140761,2381571376155281⟩,⟨140897,2220647333884926⟩,⟨140929,2297122495649159⟩,⟨140977,606173039828607⟩,⟨141041,1224824920265120⟩,⟨141073,937189371071866⟩,⟨141121,2621050802585552⟩,⟨141161,2521994291068932⟩,⟨141209,1307895832510967⟩,⟨141233,14244255022372⟩,⟨141241,1543585192665977⟩,⟨141257,2400389094873720⟩]
private def fs:Array ℕ:=#[3,0,5,3,0,7,3,5,19,3,17,229,3,11,0,3,0,5,3,7,0,3,5,0,3,37,7,3,227,0,3,313,5,3,367,11,3,5,0,3,7,0,3,67,17,3,11,5,3,0,0,3,5,223,3,0,23,3,41,0,3,7,5,3,103,19,3,5,7,3,61,79,3,179,13,3,0,5,3,11,0,3,5,47,3,29,0,3,277,7,3,83,5,3,0,17,3,5,0,3,13,11,3,7,0,3,113,5,3,0,7,3,5,13,3,0,283,3,0,0,3,0,5,3,7,23,3,5]
private theorem table : ∀ i:Fin 128,let z:=8*(17536+i.val)+1;let w:=fs[i.val]!;z∈bucket140288w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose140288w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:140288≤z) (hi:z<141312) : ∃ A∈bucket140288w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-17536,by omega⟩
  have eq : 8*(17536+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
