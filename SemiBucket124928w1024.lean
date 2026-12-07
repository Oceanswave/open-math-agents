import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket124928w1024:List RootData:=[⟨125017,87870179533559⟩,⟨125113,1381608216104215⟩,⟨125201,1573656419300680⟩,⟨125329,1132102915664567⟩,⟨125353,250586027833946⟩,⟨125441,1446747934999899⟩,⟨125497,493654073352999⟩,⟨125617,1093061232367548⟩,⟨125641,1582159917365995⟩,⟨125737,704528583944312⟩,⟨125753,409436885141776⟩,⟨125777,1672244060548085⟩,⟨125897,1530057532714821⟩,⟨125921,1384040523365203⟩,⟨125929,623024883647960⟩]
private def fs:Array ℕ:=#[3,101,5,3,29,13,3,5,11,3,41,0,3,97,7,3,79,5,3,11,67,3,5,0,3,157,17,3,7,47,3,13,5,3,0,7,3,5,61,3,251,11,3,17,13,3,107,5,3,7,0,3,5,0,3,283,7,3,37,89,3,167,5,3,0,331,3,5,271,3,7,0,3,313,11,3,47,5,3,241,199,3,5,13,3,11,0,3,73,0,3,7,5,3,17,37,3,5,7,3,59,0,3,0,19,3,0,5,3,13,97,3,5,23,3,317,127,3,11,7,3,0,5,3,0,0,3,5]
private theorem table : ∀ i:Fin 128,let z:=8*(15616+i.val)+1;let w:=fs[i.val]!;z∈bucket124928w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose124928w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:124928≤z) (hi:z<125952) : ∃ A∈bucket124928w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-15616,by omega⟩
  have eq : 8*(15616+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
