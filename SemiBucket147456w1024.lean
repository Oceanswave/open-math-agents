import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket147456w1024:List RootData:=[⟨147457,1764768446609861⟩,⟨147481,1235572841302420⟩,⟨147617,2619311911206546⟩,⟨147673,2703794888311484⟩,⟨147689,571839180142045⟩,⟨147761,584314223123521⟩,⟨147769,736534150141951⟩,⟨147793,3184006328467259⟩,⟨147881,1541230401146455⟩,⟨147937,117049945916787⟩,⟨147977,1626480961346952⟩,⟨148073,1118601343183520⟩,⟨148153,2105175903802143⟩,⟨148193,1582480330382999⟩,⟨148201,2382095450256185⟩,⟨148249,2283141365275948⟩,⟨148361,844810283697767⟩,⟨148457,1106634856335147⟩]
private def fs:Array ℕ:=#[0,3,89,0,3,7,5,3,11,31,3,5,7,3,173,17,3,37,67,3,0,5,3,13,19,3,5,0,3,0,11,3,17,7,3,157,5,3,0,0,3,5,0,3,79,53,3,7,163,3,199,5,3,0,7,3,5,23,3,29,0,3,13,11,3,0,5,3,7,283,3,5,179,3,11,7,3,0,373,3,23,5,3,17,167,3,5,0,3,7,71,3,0,0,3,103,5,3,53,0,3,5,31,3,257,41,3,11,83,3,7,5,3,0,13,3,5,7,3,19,193,3,151,79,3,0,5,3]
private theorem table : ∀ i:Fin 128,let z:=8*(18432+i.val)+1;let w:=fs[i.val]!;z∈bucket147456w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose147456w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:147456≤z) (hi:z<148480) : ∃ A∈bucket147456w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-18432,by omega⟩
  have eq : 8*(18432+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
