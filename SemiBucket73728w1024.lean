import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket73728w1024:List RootData:=[⟨73849,320929100992336⟩,⟨73897,400516417290704⟩,⟨73961,14361252970594⟩,⟨74017,252858267751319⟩,⟨74161,294922076287446⟩,⟨74177,278169178404224⟩,⟨74201,391695981508239⟩,⟨74209,40254377510622⟩,⟨74257,77957695898916⟩,⟨74297,276477725361495⟩,⟨74353,88858299027732⟩,⟨74377,113467829621434⟩,⟨74441,269698339943711⟩,⟨74449,269919164088407⟩,⟨74489,204463890452288⟩,⟨74521,240036866975651⟩,⟨74561,247629584484094⟩,⟨74609,323991084345610⟩,⟨74713,281674615577993⟩,⟨74729,311087513917203⟩]
private def fs:Array ℕ:=#[17,3,5,131,3,71,11,3,109,7,3,97,5,3,41,0,3,5,31,3,37,0,3,7,29,3,107,5,3,0,7,3,5,61,3,13,0,3,101,11,3,103,5,3,7,43,3,5,13,3,11,7,3,29,0,3,0,5,3,0,0,3,5,19,3,7,0,3,17,59,3,0,5,3,13,239,3,5,0,3,31,0,3,11,47,3,7,5,3,0,0,3,5,7,3,0,23,3,269,0,3,19,5,3,0,11,3,5,97,3,0,29,3,13,7,3,11,5,3,17,19,3,5,0,3,0,13,3]
private theorem table : ∀ i:Fin 128,let z:=8*(9216+i.val)+1;let w:=fs[i.val]!;z∈bucket73728w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose73728w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:73728≤z) (hi:z<74752) : ∃ A∈bucket73728w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-9216,by omega⟩
  have eq : 8*(9216+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
