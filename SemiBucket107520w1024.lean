import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket107520w1024:List RootData:=[⟨107609,2992841474571⟩,⟨107641,160209950501379⟩,⟨107713,812370077860340⟩,⟨107761,931207189123111⟩,⟨107777,731102134430308⟩,⟨107857,606057328629533⟩,⟨107873,220967073843225⟩,⟨107881,557476239490615⟩,⟨107897,262059125424166⟩,⟨108041,837138304772233⟩,⟨108089,33569789863996⟩,⟨108161,60648291106350⟩,⟨108193,198509036145302⟩,⟨108217,1142430611951727⟩,⟨108233,892141200725507⟩,⟨108289,301991737388686⟩,⟨108377,519920806713851⟩,⟨108401,247697020954840⟩,⟨108457,1045654537944608⟩,⟨108497,170534861467248⟩,⟨108529,1079561950188802⟩]
private def fs:Array ℕ:=#[19,3,53,5,3,29,7,3,5,17,3,0,23,3,37,0,3,11,5,3,7,113,3,5,0,3,17,7,3,277,0,3,0,5,3,23,13,3,5,11,3,7,0,3,0,0,3,0,5,3,11,37,3,5,41,3,101,19,3,79,17,3,7,5,3,0,167,3,5,7,3,0,11,3,73,13,3,17,5,3,0,23,3,5,0,3,241,0,3,0,7,3,29,5,3,19,0,3,5,89,3,13,131,3,7,11,3,0,5,3,0,7,3,5,13,3,11,0,3,67,83,3,0,5,3,7,0,3]
private theorem table : ∀ i:Fin 128,let z:=8*(13440+i.val)+1;let w:=fs[i.val]!;z∈bucket107520w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose107520w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:107520≤z) (hi:z<108544) : ∃ A∈bucket107520w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-13440,by omega⟩
  have eq : 8*(13440+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
