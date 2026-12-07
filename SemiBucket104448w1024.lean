import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket104448w1024:List RootData:=[⟨104473,510963021140441⟩,⟨104513,320428206234073⟩,⟨104537,465169433652432⟩,⟨104561,695910446723990⟩,⟨104593,1125590285906362⟩,⟨104681,527493888638063⟩,⟨104729,415130873346762⟩,⟨104761,724836277879819⟩,⟨104801,990123322866889⟩,⟨104849,693020731858166⟩,⟨104953,86716112262425⟩,⟨105097,1159310697593801⟩,⟨105137,180927910659888⟩,⟨105337,221044482473737⟩,⟨105361,808004085648496⟩,⟨105401,543139802231792⟩,⟨105449,945185606800682⟩]
private def fs:Array ℕ:=#[149,3,5,0,3,7,83,3,0,127,3,0,5,3,0,53,3,5,0,3,73,233,3,19,269,3,7,5,3,0,13,3,5,7,3,0,17,3,11,0,3,29,5,3,0,163,3,5,79,3,0,23,3,17,7,3,13,5,3,239,11,3,5,0,3,37,113,3,7,13,3,11,5,3,23,7,3,5,179,3,19,0,3,257,31,3,0,5,3,7,251,3,5,11,3,13,7,3,47,19,3,67,5,3,11,211,3,5,13,3,7,0,3,137,0,3,167,5,3,0,23,3,5,59,3,0,11,3]
private theorem table : ∀ i:Fin 128,let z:=8*(13056+i.val)+1;let w:=fs[i.val]!;z∈bucket104448w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose104448w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:104448≤z) (hi:z<105472) : ∃ A∈bucket104448w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-13056,by omega⟩
  have eq : 8*(13056+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
