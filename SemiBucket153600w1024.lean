import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket153600w1024:List RootData:=[⟨153641,425521530387560⟩,⟨153649,3389554159158466⟩,⟨153689,754163558042049⟩,⟨153817,2332826734871638⟩,⟨153841,2932936781515766⟩,⟨153889,2809022164186486⟩,⟨153913,1755877944110936⟩,⟨153929,1936753892989041⟩,⟨153953,2928678687175375⟩,⟨154001,114014966505049⟩,⟨154057,2031770933341655⟩,⟨154073,3488812149273377⟩,⟨154081,1172231395190967⟩,⟨154097,2404144066483318⟩,⟨154153,2937937820220271⟩,⟨154313,1249652449661693⟩,⟨154321,2074013491627631⟩,⟨154369,227171191190883⟩,⟨154409,1273805433352142⟩,⟨154417,3640768346397012⟩]
private def fs:Array ℕ:=#[7,3,23,5,3,0,0,3,5,13,3,0,17,3,7,347,3,47,5,3,179,7,3,5,113,3,37,0,3,17,0,3,11,5,3,7,0,3,5,0,3,0,7,3,0,29,3,31,5,3,0,337,3,5,11,3,7,0,3,0,0,3,0,5,3,11,79,3,5,0,3,23,53,3,13,41,3,7,5,3,17,73,3,5,7,3,277,11,3,0,0,3,19,5,3,163,0,3,5,181,3,0,0,3,389,7,3,257,5,3,241,19,3,5,17,3,41,23,3,7,11,3,331,5,3,53,7,3]
private theorem table : ∀ i:Fin 128,let z:=8*(19200+i.val)+1;let w:=fs[i.val]!;z∈bucket153600w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose153600w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:153600≤z) (hi:z<154624) : ∃ A∈bucket153600w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-19200,by omega⟩
  have eq : 8*(19200+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
