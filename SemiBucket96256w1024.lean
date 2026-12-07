import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket96256w1024:List RootData:=[⟨96281,656182183435867⟩,⟨96289,243959400592907⟩,⟨96329,488393271094343⟩,⟨96337,144688235100988⟩,⟨96353,786829299728089⟩,⟨96377,279118337173862⟩,⟨96401,297658095999122⟩,⟨96457,846113267178581⟩,⟨96497,732297208565450⟩,⟨96553,547522488088748⟩,⟨96601,20386070976688⟩,⟨96697,585752434212941⟩,⟨96737,617187460610692⟩,⟨96769,615502500602819⟩,⟨96857,136262204284856⟩,⟨96953,255085306340386⟩,⟨97001,316890722024415⟩,⟨97073,114186351834566⟩,⟨97081,738192738827215⟩,⟨97169,324762789554365⟩,⟨97177,237377738514263⟩,⟨97241,344933842017810⟩]
private def fs:Array ℕ:=#[7,5,3,0,0,3,5,7,3,0,0,3,0,173,3,0,5,3,0,229,3,5,73,3,43,0,3,13,7,3,0,5,3,263,83,3,5,0,3,11,13,3,7,0,3,79,5,3,241,7,3,5,277,3,31,0,3,17,311,3,0,5,3,7,0,3,5,43,3,131,7,3,11,113,3,0,5,3,19,13,3,5,199,3,7,31,3,0,47,3,37,5,3,0,11,3,5,19,3,107,71,3,0,0,3,7,5,3,17,23,3,5,7,3,0,0,3,83,13,3,67,5,3,0,79,3,5,11]
private theorem table : ∀ i:Fin 128,let z:=8*(12032+i.val)+1;let w:=fs[i.val]!;z∈bucket96256w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose96256w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:96256≤z) (hi:z<97280) : ∃ A∈bucket96256w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-12032,by omega⟩
  have eq : 8*(12032+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
