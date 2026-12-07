import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket27648w1024:List RootData:=[⟨27673,12707694717446⟩,⟨27689,17674876773625⟩,⟨27697,9158955395252⟩,⟨27737,13783229828429⟩,⟨27793,20839429944589⟩,⟨27809,4328926660967⟩,⟨27817,9567511577572⟩,⟨27953,5029877837567⟩,⟨27961,15360813084736⟩,⟨28001,15380130069204⟩,⟨28057,5545093296853⟩,⟨28081,18525613133928⟩,⟨28097,142193740774⟩,⟨28201,13488881191663⟩,⟨28289,6795848017044⟩,⟨28297,18864997379642⟩,⟨28393,5333616316439⟩,⟨28409,6198063099338⟩,⟨28433,17525258703911⟩,⟨28513,19397478597588⟩,⟨28537,16466383247083⟩,⟨28649,3438989089282⟩,⟨28657,1619816794932⟩]
private def fs:Array ℕ:=#[43,3,5,0,3,0,0,3,7,19,3,0,5,3,17,7,3,5,0,3,0,0,3,13,11,3,89,5,3,7,167,3,5,103,3,11,7,3,0,0,3,101,5,3,0,37,3,5,17,3,7,0,3,67,0,3,0,5,3,61,23,3,5,47,3,17,19,3,11,0,3,7,5,3,31,13,3,5,7,3,0,0,3,23,127,3,43,5,3,79,11,3,5,0,3,0,157,3,0,7,3,11,5,3,19,31,3,5,0,3,47,0,3,7,13,3,17,5,3,37,7,3,5,11,3,0,0,3]
private theorem table : ∀ i:Fin 128,let z:=8*(3456+i.val)+1;let w:=fs[i.val]!;z∈bucket27648w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose27648w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:27648≤z) (hi:z<28672) : ∃ A∈bucket27648w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-3456,by omega⟩
  have eq : 8*(3456+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
