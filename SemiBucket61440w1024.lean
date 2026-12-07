import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket61440w1024:List RootData:=[⟨61441,227314640398234⟩,⟨61553,223258196336616⟩,⟨61561,140743091697817⟩,⟨61609,224950866745546⟩,⟨61657,232068564417971⟩,⟨61673,72527886210481⟩,⟨61681,57517984774005⟩,⟨61729,229153865353569⟩,⟨61961,139791587819815⟩,⟨62017,177303550395439⟩,⟨62057,207086869938561⟩,⟨62081,181506524243424⟩,⟨62129,196130147295574⟩,⟨62137,236698589685436⟩,⟨62201,226329940399999⟩,⟨62233,74897170303286⟩,⟨62273,158985914519865⟩,⟨62297,127912771297994⟩,⟨62401,107055295946724⟩,⟨62417,40508208376935⟩]
private def fs:Array ℕ:=#[0,3,11,5,3,7,17,3,5,137,3,13,7,3,0,0,3,139,5,3,229,0,3,5,11,3,7,0,3,0,0,3,103,5,3,11,0,3,5,37,3,19,163,3,61,23,3,7,5,3,13,127,3,5,7,3,199,11,3,101,19,3,241,5,3,0,31,3,5,47,3,59,0,3,17,7,3,0,5,3,0,29,3,5,179,3,0,0,3,7,11,3,97,5,3,0,7,3,5,0,3,11,13,3,0,61,3,0,5,3,7,157,3,5,23,3,47,7,3,43,0,3,0,5,3,17,197,3]
private theorem table : ∀ i:Fin 128,let z:=8*(7680+i.val)+1;let w:=fs[i.val]!;z∈bucket61440w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose61440w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:61440≤z) (hi:z<62464) : ∃ A∈bucket61440w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-7680,by omega⟩
  have eq : 8*(7680+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
