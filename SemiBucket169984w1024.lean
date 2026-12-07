import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket169984w1024:List RootData:=[⟨170057,2479852980766812⟩,⟨170081,2018408296173272⟩,⟨170249,2917110141784322⟩,⟨170353,2511212788244399⟩,⟨170369,1020774738430756⟩,⟨170393,1502387177616443⟩,⟨170441,735888314294054⟩,⟨170473,2442708342992778⟩,⟨170497,4302701624981388⟩,⟨170537,2918066642753031⟩,⟨170609,1290952961783233⟩,⟨170633,953639155118575⟩,⟨170641,4080613912477746⟩,⟨170689,322717062076016⟩,⟨170761,4531699819189238⟩,⟨170777,2185047844140599⟩,⟨170801,239202407873009⟩,⟨170809,4060403361016915⟩,⟨170857,3478197308013995⟩,⟨170873,3857736763704953⟩,⟨170881,2903466299223026⟩,⟨170921,2548123375811246⟩,⟨170953,1832340816579186⟩]
private def fs:Array ℕ:=#[5,19,3,7,17,3,193,97,3,0,5,3,0,37,3,5,67,3,61,11,3,17,263,3,7,5,3,29,13,3,5,7,3,0,89,3,41,47,3,19,5,3,181,71,3,5,0,3,0,347,3,0,7,3,13,5,3,0,19,3,5,0,3,11,0,3,7,13,3,0,5,3,17,7,3,5,31,3,0,61,3,0,0,3,47,5,3,7,0,3,5,53,3,13,7,3,11,0,3,0,5,3,0,0,3,5,13,3,7,0,3,0,0,3,29,5,3,0,11,3,5,0,3,17,37,3,101,271]
private theorem table : ∀ i:Fin 128,let z:=8*(21248+i.val)+1;let w:=fs[i.val]!;z∈bucket169984w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose169984w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:169984≤z) (hi:z<171008) : ∃ A∈bucket169984w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-21248,by omega⟩
  have eq : 8*(21248+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
