import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket171008w1024:List RootData:=[⟨171049,303429700346371⟩,⟨171161,4480007416504638⟩,⟨171169,580172215499685⟩,⟨171233,1703405752038617⟩,⟨171329,2477358195414691⟩,⟨171401,2778214272804079⟩,⟨171449,3465571429690954⟩,⟨171473,1287805033467007⟩,⟨171481,2138445541155022⟩,⟨171529,774427276828962⟩,⟨171553,1184739982339986⟩,⟨171617,4021366807681083⟩,⟨171641,3381832438456178⟩,⟨171673,1912436483101979⟩,⟨171697,2960577020055913⟩,⟨171713,3623768374742082⟩,⟨171761,3815697255434019⟩,⟨171793,4359998038410873⟩,⟨171881,4363975064801691⟩,⟨171889,1973653566383814⟩,⟨171929,3687170079063893⟩,⟨171937,3824653366402082⟩,⟨172001,3689455543719725⟩,⟨172009,277933394819651⟩]
private def fs:Array ℕ:=#[3,7,5,3,13,0,3,5,7,3,31,23,3,137,211,3,53,5,3,0,0,3,5,11,3,19,131,3,0,7,3,41,5,3,11,103,3,5,163,3,0,31,3,7,19,3,17,5,3,0,7,3,5,251,3,0,11,3,0,0,3,317,5,3,7,0,3,5,0,3,37,7,3,29,157,3,0,5,3,0,17,3,5,0,3,7,0,3,0,11,3,199,5,3,0,13,3,5,0,3,11,19,3,23,239,3,7,5,3,0,0,3,5,7,3,0,0,3,373,359,3,13,5,3,0,0,3,5]
private theorem table : ∀ i:Fin 128,let z:=8*(21376+i.val)+1;let w:=fs[i.val]!;z∈bucket171008w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose171008w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:171008≤z) (hi:z<172032) : ∃ A∈bucket171008w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-21376,by omega⟩
  have eq : 8*(21376+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
