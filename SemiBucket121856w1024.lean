import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket121856w1024:List RootData:=[⟨121889,1393266546803349⟩,⟨121921,239316063484978⟩,⟨121937,827923688031⟩,⟨121993,1029993344922072⟩,⟨122033,1119822715926645⟩,⟨122041,320147753463168⟩,⟨122081,1288576417507406⟩,⟨122201,1290161774651166⟩,⟨122209,353179217533962⟩,⟨122273,669964063679648⟩,⟨122321,143059013717658⟩,⟨122393,1067633326917498⟩,⟨122401,1147216683614289⟩,⟨122449,1828478277224158⟩,⟨122489,228216375497997⟩,⟨122497,1716307753355105⟩,⟨122561,420342695116329⟩,⟨122609,876928985887677⟩,⟨122753,1166477648765478⟩,⟨122761,1413510426967092⟩,⟨122777,752036341001238⟩,⟨122833,1546289932348917⟩,⟨122849,578016993615210⟩]
private def fs:Array ℕ:=#[3,5,17,3,0,79,3,11,0,3,0,5,3,7,23,3,5,0,3,17,7,3,0,0,3,13,5,3,0,11,3,5,19,3,7,37,3,23,13,3,11,5,3,0,0,3,5,31,3,43,179,3,0,17,3,7,5,3,0,149,3,5,7,3,13,53,3,0,0,3,17,5,3,11,0,3,5,13,3,0,0,3,101,7,3,181,5,3,0,19,3,5,43,3,0,11,3,7,29,3,173,5,3,13,7,3,5,41,3,31,139,3,0,0,3,0,5,3,7,127,3,5,0,3,0,7,3,19]
private theorem table : ∀ i:Fin 128,let z:=8*(15232+i.val)+1;let w:=fs[i.val]!;z∈bucket121856w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose121856w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:121856≤z) (hi:z<122880) : ∃ A∈bucket121856w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-15232,by omega⟩
  have eq : 8*(15232+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
