import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket134144w1024:List RootData:=[⟨134153,1915492623490372⟩,⟨134161,1752604937708041⟩,⟨134177,390666329595927⟩,⟨134257,1639008041274117⟩,⟨134353,37916573515287⟩,⟨134369,708334446852618⟩,⟨134401,144024003849134⟩,⟨134417,1726295460081447⟩,⟨134489,132001537599740⟩,⟨134513,1059161499047722⟩,⟨134593,1636366437709721⟩,⟨134609,1467340805281524⟩,⟨134681,2300869838232399⟩,⟨134753,2321897331237881⟩,⟨134777,500699095248401⟩,⟨134857,1625788076675615⟩,⟨134873,985312154308256⟩,⟨134921,2282030564580282⟩,⟨135017,2121352560838⟩,⟨135049,2317447660949899⟩,⟨135089,1692778495426419⟩]
private def fs:Array ℕ:=#[3,0,0,3,0,5,3,67,103,3,5,11,3,17,0,3,19,7,3,23,5,3,11,13,3,5,0,3,0,83,3,7,0,3,0,5,3,233,7,3,5,29,3,0,11,3,0,17,3,13,5,3,7,37,3,5,0,3,0,7,3,31,13,3,17,5,3,0,367,3,5,107,3,7,67,3,0,11,3,0,5,3,163,113,3,5,109,3,11,0,3,0,19,3,7,5,3,0,17,3,5,7,3,139,43,3,61,127,3,0,5,3,83,0,3,5,293,3,0,53,3,11,7,3,337,5,3,13]
private theorem table : ∀ i:Fin 128,let z:=8*(16768+i.val)+1;let w:=fs[i.val]!;z∈bucket134144w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose134144w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:134144≤z) (hi:z<135168) : ∃ A∈bucket134144w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-16768,by omega⟩
  have eq : 8*(16768+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
