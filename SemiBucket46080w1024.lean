import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket46080w1024:List RootData:=[⟨46153,28617517792188⟩,⟨46273,31675176492733⟩,⟨46337,49098074332969⟩,⟨46441,40577600472405⟩,⟨46457,30402668617452⟩,⟨46489,12672489209515⟩,⟨46601,14985989792402⟩,⟨46633,570528285831⟩,⟨46649,11981820651149⟩,⟨46681,9451722579504⟩,⟨46769,77647406171971⟩,⟨46817,100780389672850⟩,⟨46889,3997144035728⟩,⟨46993,11731253049792⟩,⟨47017,96560300046079⟩,⟨47041,11877716525719⟩,⟨47057,48691042204034⟩]
private def fs:Array ℕ:=#[7,3,31,5,3,17,163,3,5,0,3,137,61,3,7,47,3,113,5,3,13,7,3,5,0,3,41,67,3,29,11,3,0,5,3,7,89,3,5,17,3,11,7,3,59,0,3,0,5,3,53,0,3,5,193,3,7,173,3,13,101,3,47,5,3,0,127,3,5,0,3,0,13,3,11,0,3,7,5,3,19,83,3,5,7,3,0,29,3,73,17,3,0,5,3,31,11,3,5,19,3,0,23,3,43,7,3,11,5,3,151,13,3,5,0,3,29,0,3,7,0,3,0,5,3,23,7,3]
private theorem table : ∀ i:Fin 128,let z:=8*(5760+i.val)+1;let w:=fs[i.val]!;z∈bucket46080w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose46080w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:46080≤z) (hi:z<47104) : ∃ A∈bucket46080w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-5760,by omega⟩
  have eq : 8*(5760+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
