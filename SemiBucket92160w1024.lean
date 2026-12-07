import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket92160w1024:List RootData:=[⟨92177,537409009157764⟩,⟨92233,574618492286749⟩,⟨92297,45629811736630⟩,⟨92353,161157354417998⟩,⟨92369,340618337053572⟩,⟨92377,599993872613963⟩,⟨92401,484647219099505⟩,⟨92489,714975478569755⟩,⟨92569,521529600814221⟩,⟨92593,669441372760269⟩,⟨92641,314225390341872⟩,⟨92657,538614313301361⟩,⟨92681,646983497301959⟩,⟨92737,426277163037120⟩,⟨92753,144686366745866⟩,⟨92761,244826082505095⟩,⟨92801,364058087974040⟩,⟨92809,703028855331863⟩,⟨92849,444753213121573⟩,⟨92857,666174197127948⟩,⟨92921,278016239062712⟩,⟨92993,45137741210808⟩,⟨93001,449226610696909⟩,⟨93089,582926527181311⟩,⟨93097,759473918589927⟩,⟨93113,102205370448705⟩,⟨93169,362861004886795⟩]
private def fs:Array ℕ:=#[23,3,0,5,3,137,13,3,5,0,3,29,11,3,53,7,3,0,5,3,19,127,3,5,0,3,0,0,3,7,0,3,13,5,3,97,7,3,5,19,3,0,17,3,71,11,3,37,5,3,7,0,3,5,0,3,11,7,3,17,0,3,0,5,3,0,59,3,5,23,3,7,0,3,0,0,3,19,5,3,0,0,3,5,13,3,0,0,3,11,293,3,7,5,3,0,19,3,5,7,3,31,109,3,0,0,3,191,5,3,13,11,3,5,163,3,0,0,3,0,7,3,11,5,3,59,0,3]
private theorem table : ∀ i:Fin 128,let z:=8*(11520+i.val)+1;let w:=fs[i.val]!;z∈bucket92160w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose92160w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:92160≤z) (hi:z<93184) : ∃ A∈bucket92160w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-11520,by omega⟩
  have eq : 8*(11520+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
