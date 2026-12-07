import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket132096w1024:List RootData:=[⟨132113,1734514883938889⟩,⟨132137,571726943028416⟩,⟨132169,1440343036392290⟩,⟨132233,1413544421363463⟩,⟨132241,27980708216747⟩,⟨132257,1400895157219721⟩,⟨132313,527710282514051⟩,⟨132329,1290693954758713⟩,⟨132361,811884735328821⟩,⟨132409,1704394569340359⟩,⟨132529,1656825321503910⟩,⟨132689,1293797493079793⟩,⟨132697,1464056512178960⟩,⟨132721,304920736688990⟩,⟨132761,569412309701556⟩,⟨132817,669854114972234⟩,⟨132833,421537551238288⟩,⟨132857,2158527205408496⟩,⟨132929,2032135244168841⟩,⟨132953,2205881002496454⟩,⟨132961,1078312424371125⟩,⟨133033,1832846554611368⟩,⟨133073,1693837344508950⟩,⟨133097,112616041957240⟩]
private def fs:Array ℕ:=#[7,3,0,11,3,0,5,3,283,0,3,5,163,3,7,109,3,0,0,3,0,5,3,179,263,3,5,0,3,0,59,3,13,0,3,7,5,3,31,0,3,5,7,3,19,13,3,11,17,3,37,5,3,89,0,3,5,41,3,43,233,3,67,7,3,17,5,3,23,11,3,5,181,3,0,0,3,7,0,3,11,5,3,0,7,3,5,37,3,59,0,3,0,71,3,0,5,3,7,17,3,5,11,3,0,7,3,0,0,3,13,5,3,11,23,3,5,0,3,7,19,3,0,13,3,0,5,3]
private theorem table : ∀ i:Fin 128,let z:=8*(16512+i.val)+1;let w:=fs[i.val]!;z∈bucket132096w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose132096w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:132096≤z) (hi:z<133120) : ∃ A∈bucket132096w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-16512,by omega⟩
  have eq : 8*(16512+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
