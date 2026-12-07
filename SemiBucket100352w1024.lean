import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket100352w1024:List RootData:=[⟨100361,620649609581279⟩,⟨100393,651080664034463⟩,⟨100417,251499106289942⟩,⟨100537,482234910696271⟩,⟨100609,979417636305392⟩,⟨100649,364113569863235⟩,⟨100673,735233508179759⟩,⟨100769,1021913850215121⟩,⟨100801,628567136466552⟩,⟨100913,37857818843086⟩,⟨100937,175349359900090⟩,⟨101009,814393178180950⟩,⟨101081,16379655020939⟩,⟨101089,435195485251782⟩,⟨101113,60366444619162⟩,⟨101161,641519601960978⟩,⟨101209,968601991042542⟩,⟨101273,313081087687505⟩,⟨101281,165813867179045⟩]
private def fs:Array ℕ:=#[3,0,29,3,5,0,3,31,0,3,67,11,3,7,5,3,89,317,3,5,7,3,11,0,3,193,227,3,43,5,3,29,0,3,5,13,3,0,17,3,0,7,3,101,5,3,47,263,3,5,53,3,0,179,3,7,0,3,181,5,3,13,7,3,5,149,3,233,163,3,0,43,3,0,5,3,7,11,3,5,23,3,0,7,3,71,79,3,11,5,3,0,0,3,5,0,3,7,19,3,13,0,3,23,5,3,17,0,3,5,11,3,103,13,3,0,0,3,7,5,3,11,107,3,5,7,3,167]
private theorem table : ∀ i:Fin 128,let z:=8*(12544+i.val)+1;let w:=fs[i.val]!;z∈bucket100352w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose100352w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:100352≤z) (hi:z<101376) : ∃ A∈bucket100352w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-12544,by omega⟩
  have eq : 8*(12544+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
