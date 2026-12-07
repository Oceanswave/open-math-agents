import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket38912w1024:List RootData:=[⟨38921,4077736569532⟩,⟨38953,42295106735206⟩,⟨38977,52910893376359⟩,⟨38993,50219794041857⟩,⟨39041,22033164077795⟩,⟨39089,43348902942254⟩,⟨39097,14965974826720⟩,⟨39113,37804164388714⟩,⟨39161,45736677658576⟩,⟨39209,16379689845049⟩,⟨39217,48041199344742⟩,⟨39233,59825142990589⟩,⟨39241,6773863426982⟩,⟨39313,28952129100986⟩,⟨39409,54034634040990⟩,⟨39521,30927408865060⟩,⟨39569,20913063688451⟩,⟨39761,36388121551609⟩,⟨39769,403086346381⟩,⟨39841,37059771114138⟩,⟨39857,1092677171032⟩,⟨39929,24318676653239⟩]
private def fs:Array ℕ:=#[3,0,11,3,5,0,3,7,0,3,0,43,3,11,5,3,0,17,3,5,41,3,0,0,3,0,19,3,7,5,3,0,13,3,5,7,3,0,0,3,0,0,3,37,5,3,11,101,3,5,0,3,67,139,3,23,7,3,13,5,3,31,0,3,5,47,3,103,11,3,7,13,3,127,5,3,0,7,3,5,37,3,0,19,3,17,199,3,173,5,3,7,31,3,5,97,3,13,7,3,151,11,3,79,5,3,0,0,3,5,13,3,7,29,3,61,0,3,0,5,3,19,113,3,5,167,3,0]
private theorem table : ∀ i:Fin 128,let z:=8*(4864+i.val)+1;let w:=fs[i.val]!;z∈bucket38912w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose38912w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:38912≤z) (hi:z<39936) : ∃ A∈bucket38912w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-4864,by omega⟩
  have eq : 8*(4864+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
