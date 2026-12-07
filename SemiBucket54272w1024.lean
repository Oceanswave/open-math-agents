import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket54272w1024:List RootData:=[⟨54361,39461265956549⟩,⟨54377,57380943308884⟩,⟨54401,46184743390015⟩,⟨54409,32675759706732⟩,⟨54449,1258169825548⟩,⟨54497,5508345936399⟩,⟨54521,105426869395858⟩,⟨54577,66452672041654⟩,⟨54601,110756865359662⟩,⟨54617,53988196884495⟩,⟨54673,14862056814968⟩,⟨54713,147211822031712⟩,⟨54721,36410814259524⟩,⟨54833,19337215678046⟩,⟨54881,38258323448263⟩,⟨55001,126349026916996⟩,⟨55009,109177176641912⟩,⟨55049,20866214324230⟩,⟨55057,148356635292913⟩,⟨55073,104796913399762⟩,⟨55201,156550476318064⟩,⟨55217,56998131663306⟩,⟨55249,111154128221898⟩]
private def fs:Array ℕ:=#[3,17,233,3,5,7,3,11,67,3,13,0,3,0,5,3,0,0,3,5,29,3,0,13,3,19,7,3,0,5,3,0,31,3,5,17,3,197,0,3,7,0,3,0,5,3,101,7,3,5,0,3,17,83,3,0,0,3,127,5,3,7,11,3,5,157,3,23,7,3,0,173,3,11,5,3,0,131,3,5,89,3,7,137,3,179,17,3,13,5,3,0,0,3,5,11,3,0,0,3,0,13,3,7,5,3,11,29,3,5,7,3,43,23,3,97,0,3,0,5,3,37,0,3,5,31,3,13]
private theorem table : ∀ i:Fin 128,let z:=8*(6784+i.val)+1;let w:=fs[i.val]!;z∈bucket54272w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose54272w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:54272≤z) (hi:z<55296) : ∃ A∈bucket54272w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-6784,by omega⟩
  have eq : 8*(6784+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
