import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket146432w1024:List RootData:=[⟨146449,851902719642188⟩,⟨146513,2635969780480354⟩,⟨146521,2469253983335267⟩,⟨146609,1217378401648675⟩,⟨146617,330809550692533⟩,⟨146681,467657775816210⟩,⟨146777,1248823815709801⟩,⟨146801,923251846088671⟩,⟨146833,237569837523104⟩,⟨146849,839514443642062⟩,⟨146857,44185254542139⟩,⟨146921,1407246864899401⟩,⟨146953,1388135850956635⟩,⟨146977,2773859172252992⟩,⟨147073,978946602169025⟩,⟨147089,2238885891754068⟩,⟨147097,2077159235096675⟩,⟨147137,1604957184105404⟩,⟨147209,2910645455179887⟩,⟨147289,2261650651849515⟩,⟨147353,2282174473092854⟩,⟨147377,3141407908646331⟩,⟨147401,522897979448429⟩,⟨147409,2665591131790289⟩,⟨147449,1779792705703471⟩]
private def fs:Array ℕ:=#[3,23,0,3,5,71,3,7,13,3,0,0,3,29,5,3,113,103,3,5,47,3,0,0,3,331,11,3,7,5,3,0,383,3,5,7,3,11,19,3,101,17,3,0,5,3,0,13,3,5,0,3,0,0,3,193,7,3,17,5,3,0,349,3,5,0,3,47,0,3,7,29,3,13,5,3,19,7,3,5,0,3,0,0,3,131,13,3,0,5,3,7,11,3,5,19,3,0,7,3,29,73,3,11,5,3,31,0,3,5,41,3,7,251,3,0,23,3,0,5,3,0,0,3,5,11,3,0]
private theorem table : ∀ i:Fin 128,let z:=8*(18304+i.val)+1;let w:=fs[i.val]!;z∈bucket146432w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose146432w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:146432≤z) (hi:z<147456) : ∃ A∈bucket146432w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-18304,by omega⟩
  have eq : 8*(18304+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
