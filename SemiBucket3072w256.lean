import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket3072w256:List RootData:=[⟨3089,13434291849⟩,⟨3121,7010065331⟩,⟨3137,16640208188⟩,⟨3169,1669006484⟩,⟨3209,8955122065⟩,⟨3217,11698901012⟩,⟨3257,16684867651⟩,⟨3313,8560786309⟩]
private def fs:Array ℕ:=#[7,3,0,19,3,11,0,3,0,5,3,29,0,3,5,31,3,0,0,3,53,7,3,0,5,3,17,11,3,5,0,3]
private theorem table : ∀ i:Fin 32,let z:=8*(384+i.val)+1;let w:=fs[i.val]!;z∈bucket3072w256.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose3072w256 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:3072≤z) (hi:z<3328) : ∃ A∈bucket3072w256,A.p=z:=by
  let i:Fin 32:=⟨z/8-384,by omega⟩
  have eq : 8*(384+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
