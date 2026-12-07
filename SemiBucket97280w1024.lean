import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket97280w1024:List RootData:=[⟨97369,2165455787079⟩,⟨97441,408067591031383⟩,⟨97553,425136897963480⟩,⟨97561,735700200515055⟩,⟨97577,444524382767961⟩,⟨97609,772374680444329⟩,⟨97649,48927010413751⟩,⟨97673,422185686897117⟩,⟨97729,595011134125107⟩,⟨97777,730668736165850⟩,⟨97841,217995658382326⟩,⟨97849,324288757607322⟩,⟨97961,193295437782207⟩,⟨98009,431135935200555⟩,⟨98017,367797018671256⟩,⟨98041,599253991197372⟩,⟨98057,244973792425691⟩,⟨98081,144284510813382⟩,⟨98129,466793205901699⟩,⟨98257,655862939418199⟩,⟨98297,706353287499749⟩]
private def fs:Array ℕ:=#[3,271,149,3,23,7,3,19,5,3,11,0,3,5,17,3,13,61,3,7,0,3,41,5,3,43,7,3,5,13,3,17,11,3,0,0,3,0,5,3,7,0,3,5,89,3,0,7,3,0,23,3,151,5,3,13,0,3,5,67,3,7,0,3,19,11,3,29,5,3,0,0,3,5,97,3,11,223,3,179,181,3,7,5,3,0,313,3,5,7,3,0,0,3,13,0,3,0,5,3,0,47,3,5,41,3,0,13,3,11,7,3,31,5,3,283,17,3,5,23,3,19,0,3,7,29,3,0]
private theorem table : ∀ i:Fin 128,let z:=8*(12160+i.val)+1;let w:=fs[i.val]!;z∈bucket97280w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose97280w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:97280≤z) (hi:z<98304) : ∃ A∈bucket97280w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-12160,by omega⟩
  have eq : 8*(12160+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
