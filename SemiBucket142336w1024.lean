import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket142336w1024:List RootData:=[⟨142369,1428914055941305⟩,⟨142433,890944349119159⟩,⟨142529,2580696234363700⟩,⟨142537,2585106381350250⟩,⟨142553,172365123547233⟩,⟨142601,385683846273445⟩,⟨142609,845947863714322⟩,⟨142657,2667650766670321⟩,⟨142673,2466813194581148⟩,⟨142697,2640339564937688⟩,⟨142841,1621305315811432⟩,⟨142873,2281682383534019⟩,⟨142897,91085068920395⟩,⟨142969,2113718709840859⟩,⟨142993,1586485684721255⟩,⟨143113,1567445459391172⟩,⟨143137,2926770549282857⟩,⟨143177,1514826662718945⟩,⟨143249,1869547879869050⟩,⟨143257,1960383356498690⟩,⟨143281,2857790414164330⟩,⟨143329,2059749864013994⟩]
private def fs:Array ℕ:=#[13,5,3,29,0,3,5,23,3,17,11,3,0,13,3,7,5,3,19,89,3,5,7,3,0,0,3,0,37,3,23,5,3,0,0,3,5,19,3,13,0,3,0,7,3,0,5,3,41,53,3,5,13,3,11,67,3,7,61,3,17,5,3,0,7,3,5,0,3,43,0,3,241,131,3,19,5,3,7,0,3,5,0,3,83,7,3,11,313,3,29,5,3,199,17,3,5,0,3,7,0,3,37,239,3,0,5,3,89,11,3,5,43,3,0,0,3,13,0,3,7,5,3,251,0,3,5,7]
private theorem table : ∀ i:Fin 128,let z:=8*(17792+i.val)+1;let w:=fs[i.val]!;z∈bucket142336w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose142336w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:142336≤z) (hi:z<143360) : ∃ A∈bucket142336w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-17792,by omega⟩
  have eq : 8*(17792+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
