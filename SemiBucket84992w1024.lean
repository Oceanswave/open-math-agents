import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket84992w1024:List RootData:=[⟨85009,149091210747095⟩,⟨85049,447238438477052⟩,⟨85081,111084655595849⟩,⟨85121,71102442135013⟩,⟨85193,351863975692274⟩,⟨85201,587195876984760⟩,⟨85297,580646092187299⟩,⟨85313,424240678404753⟩,⟨85361,362044694540112⟩,⟨85369,42710923473466⟩,⟨85513,303877028274089⟩,⟨85577,136538395877479⟩,⟨85601,455556883419416⟩,⟨85793,413364272479145⟩,⟨85817,193261442257289⟩,⟨85889,610117796582882⟩]
private def fs:Array ℕ:=#[3,7,0,3,5,13,3,0,7,3,241,0,3,43,5,3,0,11,3,5,17,3,7,19,3,0,0,3,11,5,3,13,163,3,5,269,3,17,0,3,0,41,3,7,5,3,0,0,3,5,7,3,223,229,3,37,43,3,97,5,3,11,53,3,5,0,3,31,23,3,13,7,3,0,5,3,0,59,3,5,19,3,41,11,3,7,47,3,17,5,3,23,7,3,5,29,3,199,31,3,0,239,3,0,5,3,7,293,3,5,79,3,0,7,3,53,11,3,19,5,3,67,13,3,5,113,3,7]
private theorem table : ∀ i:Fin 128,let z:=8*(10624+i.val)+1;let w:=fs[i.val]!;z∈bucket84992w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose84992w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:84992≤z) (hi:z<86016) : ∃ A∈bucket84992w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-10624,by omega⟩
  have eq : 8*(10624+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
