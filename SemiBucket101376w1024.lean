import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket101376w1024:List RootData:=[⟨101377,802295945139974⟩,⟨101449,610551198938048⟩,⟨101489,884269510663106⟩,⟨101513,404107362841830⟩,⟨101537,48952306628914⟩,⟨101561,790053157546813⟩,⟨101641,852809776920591⟩,⟨101681,899839318776386⟩,⟨101737,820779189963174⟩,⟨101833,649495008261507⟩,⟨101873,335152931242271⟩,⟨101921,372905720014687⟩,⟨101929,1001819963078244⟩,⟨101977,939923006010486⟩,⟨102001,5792955730018⟩,⟨102121,312186488302803⟩,⟨102161,195179623603⟩,⟨102217,127396802975159⟩,⟨102233,292442727676851⟩,⟨102241,739276508318243⟩,⟨102329,348853702371551⟩,⟨102337,964065304210647⟩]
private def fs:Array ℕ:=#[0,3,41,31,3,37,5,3,19,0,3,5,17,3,0,11,3,0,7,3,0,5,3,0,13,3,5,19,3,17,307,3,7,0,3,59,5,3,0,7,3,5,37,3,23,0,3,97,11,3,13,5,3,7,61,3,5,0,3,11,7,3,0,13,3,19,5,3,0,0,3,5,43,3,7,0,3,29,0,3,17,5,3,67,19,3,5,103,3,13,23,3,11,0,3,7,5,3,0,71,3,5,7,3,179,0,3,0,0,3,293,5,3,23,11,3,5,101,3,0,0,3,19,7,3,11,5,3]
private theorem table : ∀ i:Fin 128,let z:=8*(12672+i.val)+1;let w:=fs[i.val]!;z∈bucket101376w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose101376w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:101376≤z) (hi:z<102400) : ∃ A∈bucket101376w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-12672,by omega⟩
  have eq : 8*(12672+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
