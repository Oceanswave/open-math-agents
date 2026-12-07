import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket36864w1024:List RootData:=[⟨36913,35377127234045⟩,⟨36929,23036200189529⟩,⟨37049,19994012223962⟩,⟨37057,2410832808584⟩,⟨37097,22909259006520⟩,⟨37201,42514001455200⟩,⟨37217,40629581425857⟩,⟨37273,34616221457550⟩,⟨37313,38502455323949⟩,⟨37321,15158214352169⟩,⟨37337,19724763941943⟩,⟨37361,14659010088537⟩,⟨37369,15980177917729⟩,⟨37409,17680316683747⟩,⟨37441,27627580992135⟩,⟨37489,34706492001166⟩,⟨37529,32045795386065⟩,⟨37537,2773211189367⟩,⟨37561,22856133043050⟩,⟨37633,27165781803254⟩,⟨37649,21715847528288⟩,⟨37657,32317066338446⟩]
private def fs:Array ℕ:=#[5,3,13,37,3,5,0,3,0,43,3,7,23,3,103,5,3,163,7,3,5,29,3,0,0,3,131,11,3,0,5,3,7,107,3,5,53,3,11,7,3,13,0,3,0,5,3,167,193,3,5,0,3,7,13,3,0,0,3,0,5,3,0,0,3,5,61,3,0,17,3,11,0,3,7,5,3,37,0,3,5,7,3,0,0,3,17,0,3,53,5,3,19,11,3,5,0,3,0,0,3,101,7,3,11,5,3,67,29,3,5,19,3,179,37,3,7,103,3,13,5,3,79,7,3,5,11,3]
private theorem table : ∀ i:Fin 128,let z:=8*(4608+i.val)+1;let w:=fs[i.val]!;z∈bucket36864w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose36864w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:36864≤z) (hi:z<37888) : ∃ A∈bucket36864w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-4608,by omega⟩
  have eq : 8*(4608+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
