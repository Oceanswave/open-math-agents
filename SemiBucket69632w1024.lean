import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket69632w1024:List RootData:=[⟨69697,48460304981677⟩,⟨69737,104881708950908⟩,⟨69761,1415609152095⟩,⟨69809,71857935755946⟩,⟨69833,97502277321981⟩,⟨69857,150180458511727⟩,⟨69929,106921192066513⟩,⟨70001,27572333666975⟩,⟨70009,184807784978182⟩,⟨70121,263074679362423⟩,⟨70177,297619461106990⟩,⟨70201,153860501438929⟩,⟨70241,264161675206576⟩,⟨70249,129638305309647⟩,⟨70289,75305824980954⟩,⟨70297,273675547976434⟩,⟨70313,197804281018277⟩,⟨70321,3030109729162⟩,⟨70393,114756318447492⟩,⟨70457,177284266739518⟩,⟨70481,225302530437603⟩,⟨70489,304889455382091⟩,⟨70529,110761644816095⟩,⟨70537,217582789093432⟩]
private def fs:Array ℕ:=#[3,11,17,3,5,19,3,227,0,3,7,113,3,0,5,3,0,7,3,5,71,3,0,11,3,0,211,3,0,5,3,7,47,3,5,151,3,0,7,3,13,43,3,19,5,3,0,0,3,5,59,3,7,13,3,79,11,3,191,5,3,0,19,3,5,31,3,11,0,3,17,0,3,7,5,3,0,0,3,5,7,3,0,0,3,0,0,3,37,5,3,71,13,3,5,0,3,181,67,3,11,7,3,0,5,3,0,0,3,5,107,3,0,0,3,7,41,3,13,5,3,17,7,3,5,23,3,31]
private theorem table : ∀ i:Fin 128,let z:=8*(8704+i.val)+1;let w:=fs[i.val]!;z∈bucket69632w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose69632w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:69632≤z) (hi:z<70656) : ∃ A∈bucket69632w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-8704,by omega⟩
  have eq : 8*(8704+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
