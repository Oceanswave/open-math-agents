import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket139264w1024:List RootData:=[⟨139273,1455693465069184⟩,⟨139297,621766428028919⟩,⟨139313,2338781589649203⟩,⟨139361,1019210191554738⟩,⟨139369,1679589867467944⟩,⟨139393,1687699130732417⟩,⟨139409,1540394511499737⟩,⟨139457,2568879444936262⟩,⟨139537,1063389371306537⟩,⟨139609,2112669969460316⟩,⟨139681,495591690683702⟩,⟨139697,2467998781875149⟩,⟨139721,2625074045473611⟩,⟨139729,2052817226356776⟩,⟨139753,1976460481596652⟩,⟨139801,1534601498638730⟩,⟨139921,967708103703646⟩,⟨139969,2250890855289885⟩,⟨140009,346892633337414⟩,⟨140057,383611263564352⟩,⟨140177,2722916125018963⟩,⟨140249,336275410552612⟩,⟨140281,557373313274798⟩]
private def fs:Array ℕ:=#[5,0,3,19,0,3,0,7,3,11,5,3,0,0,3,5,0,3,0,17,3,7,19,3,0,5,3,101,7,3,5,11,3,13,0,3,17,67,3,29,5,3,7,0,3,5,13,3,73,7,3,197,0,3,0,5,3,0,0,3,5,0,3,7,11,3,43,0,3,23,5,3,13,107,3,5,61,3,59,19,3,181,0,3,7,5,3,17,0,3,5,7,3,0,163,3,233,11,3,0,5,3,127,31,3,5,167,3,11,43,3,13,7,3,0,5,3,19,149,3,5,17,3,0,13,3,7,0]
private theorem table : ∀ i:Fin 128,let z:=8*(17408+i.val)+1;let w:=fs[i.val]!;z∈bucket139264w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose139264w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:139264≤z) (hi:z<140288) : ∃ A∈bucket139264w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-17408,by omega⟩
  have eq : 8*(17408+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
