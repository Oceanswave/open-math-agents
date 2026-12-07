import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket77824w1024:List RootData:=[⟨77849,152336692696058⟩,⟨77929,21943634653155⟩,⟨77969,429113003903652⟩,⟨77977,144757803908322⟩,⟨78017,106196723786109⟩,⟨78041,101882397766131⟩,⟨78049,159975049052196⟩,⟨78121,131226272353223⟩,⟨78137,340556732869998⟩,⟨78193,427506720251239⟩,⟨78233,210442166723358⟩,⟨78241,348510755583537⟩,⟨78401,6433169715034⟩,⟨78497,141057010374319⟩,⟨78553,450602531635961⟩,⟨78569,197710523370370⟩,⟨78577,19129483715074⟩,⟨78593,358300218774917⟩,⟨78649,75600325353710⟩,⟨78697,153731088186756⟩,⟨78713,343225790004845⟩,⟨78721,37402675550267⟩,⟨78737,485516558915014⟩,⟨78809,2282304379899⟩]
private def fs:Array ℕ:=#[5,7,3,0,13,3,43,19,3,61,5,3,67,0,3,5,137,3,0,0,3,23,7,3,0,5,3,0,0,3,5,101,3,11,29,3,7,0,3,0,5,3,47,7,3,5,0,3,197,17,3,0,0,3,139,5,3,7,79,3,5,71,3,29,7,3,11,23,3,13,5,3,0,89,3,5,41,3,7,67,3,97,13,3,0,5,3,233,11,3,5,0,3,0,0,3,0,83,3,7,5,3,19,0,3,5,7,3,13,0,3,0,0,3,0,5,3,17,227,3,5,11,3,0,269,3,31,7]
private theorem table : ∀ i:Fin 128,let z:=8*(9728+i.val)+1;let w:=fs[i.val]!;z∈bucket77824w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose77824w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:77824≤z) (hi:z<78848) : ∃ A∈bucket77824w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-9728,by omega⟩
  have eq : 8*(9728+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
