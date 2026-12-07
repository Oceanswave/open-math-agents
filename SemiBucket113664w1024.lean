import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket113664w1024:List RootData:=[⟨113761,107864466524264⟩,⟨113777,787264466140892⟩,⟨113809,1138394273120913⟩,⟨113921,1141346140461381⟩,⟨113969,1203300655599168⟩,⟨114001,990425798453501⟩,⟨114041,461435272021200⟩,⟨114073,466677738379193⟩,⟨114089,870157163339135⟩,⟨114113,278594389750676⟩,⟨114161,1381711035078008⟩,⟨114193,560821131818905⟩,⟨114217,432042058216821⟩,⟨114281,417119741867349⟩,⟨114329,1150473689201585⟩,⟨114377,1091388187100404⟩,⟨114473,880249987433620⟩,⟨114553,1480015219174877⟩,⟨114577,1031607662943359⟩,⟨114593,592636206294001⟩,⟨114601,1094125381855132⟩,⟨114617,1488251800463981⟩,⟨114641,1031831231399734⟩,⟨114649,157945407871795⟩]
private def fs:Array ℕ:=#[5,3,79,23,3,5,17,3,7,13,3,19,0,3,0,5,3,31,0,3,5,67,3,17,41,3,23,47,3,7,5,3,0,59,3,5,7,3,0,293,3,11,0,3,113,5,3,0,13,3,5,0,3,0,71,3,0,7,3,311,5,3,0,11,3,5,0,3,19,0,3,7,23,3,11,5,3,0,7,3,5,79,3,0,43,3,173,13,3,0,5,3,7,191,3,5,11,3,193,7,3,0,239,3,61,5,3,11,17,3,5,0,3,7,0,3,0,0,3,0,5,3,0,0,3,5,13,3]
private theorem table : ∀ i:Fin 128,let z:=8*(14208+i.val)+1;let w:=fs[i.val]!;z∈bucket113664w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose113664w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:113664≤z) (hi:z<114688) : ∃ A∈bucket113664w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-14208,by omega⟩
  have eq : 8*(14208+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
