import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket60416w1024:List RootData:=[⟨60449,127688344808184⟩,⟨60457,24649854043183⟩,⟨60497,216897349273334⟩,⟨60521,200296671947663⟩,⟨60601,136510212404047⟩,⟨60617,125102936189911⟩,⟨60649,111002110115133⟩,⟨60689,141625635356149⟩,⟨60737,223340095436931⟩,⟨60761,9088251402904⟩,⟨60793,149907391781790⟩,⟨60889,9010514286432⟩,⟨60913,27374193084929⟩,⟨60937,147595427846212⟩,⟨60953,12712242612542⟩,⟨60961,6651690038684⟩,⟨61001,22588526387456⟩,⟨61057,105425836825925⟩,⟨61121,212196944739546⟩,⟨61129,106187587456255⟩,⟨61153,100851153208069⟩,⟨61169,97605050506229⟩,⟨61297,30398179700312⟩,⟨61409,217796433663027⟩,⟨61417,73322271809611⟩]
private def fs:Array ℕ:=#[3,5,223,3,0,0,3,7,31,3,0,5,3,0,7,3,5,19,3,37,11,3,13,0,3,0,5,3,7,0,3,5,17,3,0,7,3,109,41,3,0,5,3,0,67,3,5,0,3,7,61,3,127,11,3,19,5,3,23,0,3,5,0,3,11,0,3,0,0,3,7,5,3,0,13,3,5,7,3,41,0,3,157,17,3,107,5,3,0,0,3,5,0,3,0,131,3,11,7,3,13,5,3,47,23,3,5,71,3,167,0,3,7,13,3,83,5,3,43,7,3,5,29,3,0,0,3,23]
private theorem table : ∀ i:Fin 128,let z:=8*(7552+i.val)+1;let w:=fs[i.val]!;z∈bucket60416w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose60416w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:60416≤z) (hi:z<61440) : ∃ A∈bucket60416w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-7552,by omega⟩
  have eq : 8*(7552+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
