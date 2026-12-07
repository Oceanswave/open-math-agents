import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket141312w1024:List RootData:=[⟨141353,324109731983740⟩,⟨141481,422739376645108⟩,⟨141497,1722921994874220⟩,⟨141529,585950447220670⟩,⟨141601,2833411064837073⟩,⟨141649,1355938229062988⟩,⟨141689,2798389040070164⟩,⟨141697,1368877611002386⟩,⟨141761,1167918942575197⟩,⟨141769,62317419329177⟩,⟨141793,1044099973454057⟩,⟨141833,2039506744113131⟩,⟨141937,588816390903706⟩,⟨141961,657485692345654⟩,⟨142049,1822994843134852⟩,⟨142057,213676932387254⟩,⟨142097,2543462541703319⟩,⟨142169,389093365888052⟩,⟨142193,2187881482473672⟩,⟨142217,533015306923645⟩,⟨142297,110784345026435⟩]
private def fs:Array ℕ:=#[251,3,31,7,3,0,11,3,37,5,3,13,41,3,5,29,3,7,17,3,23,0,3,0,5,3,137,0,3,5,353,3,19,31,3,17,0,3,7,5,3,139,0,3,5,7,3,0,0,3,11,19,3,41,5,3,0,0,3,5,0,3,109,13,3,0,7,3,43,5,3,53,11,3,5,191,3,71,0,3,7,0,3,11,5,3,17,7,3,5,173,3,0,0,3,31,47,3,0,5,3,7,13,3,5,11,3,0,7,3,0,43,3,0,5,3,11,59,3,5,17,3,7,0,3,61,31,3]
private theorem table : ∀ i:Fin 128,let z:=8*(17664+i.val)+1;let w:=fs[i.val]!;z∈bucket141312w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose141312w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:141312≤z) (hi:z<142336) : ∃ A∈bucket141312w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-17664,by omega⟩
  have eq : 8*(17664+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
