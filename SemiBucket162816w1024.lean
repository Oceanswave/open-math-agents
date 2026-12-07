import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket162816w1024:List RootData:=[⟨162881,2673719585106⟩,⟨162889,708011796287990⟩,⟨162937,1993206074512368⟩,⟨163129,2511631307279593⟩,⟨163169,3280520279412766⟩,⟨163193,3612981246943214⟩,⟨163249,3401364264736226⟩,⟨163321,3721763103740684⟩,⟨163337,3890777924766792⟩,⟨163393,446109521270996⟩,⟨163409,530798506983892⟩,⟨163417,484367858325536⟩,⟨163433,1116222376174990⟩,⟨163481,2638060369473083⟩,⟨163561,1721231166947657⟩,⟨163601,1667187289157321⟩,⟨163633,2427389597605210⟩,⟨163673,3368668208545397⟩,⟨163697,3898773880830294⟩,⟨163729,3081488836930212⟩,⟨163753,3764022262639793⟩]
private def fs:Array ℕ:=#[23,3,11,7,3,149,5,3,0,0,3,5,101,3,13,0,3,7,107,3,79,5,3,19,7,3,5,13,3,103,41,3,313,17,3,11,5,3,7,0,3,5,19,3,0,7,3,0,293,3,17,5,3,13,0,3,5,11,3,7,61,3,197,0,3,0,5,3,11,23,3,5,0,3,0,0,3,0,137,3,7,5,3,0,17,3,5,7,3,43,11,3,13,0,3,37,5,3,0,19,3,5,0,3,31,13,3,0,7,3,0,5,3,101,0,3,5,0,3,389,199,3,7,11,3,107,5,3]
private theorem table : ∀ i:Fin 128,let z:=8*(20352+i.val)+1;let w:=fs[i.val]!;z∈bucket162816w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose162816w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:162816≤z) (hi:z<163840) : ∃ A∈bucket162816w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-20352,by omega⟩
  have eq : 8*(20352+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
