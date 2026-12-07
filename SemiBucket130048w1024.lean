import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket130048w1024:List RootData:=[⟨130057,1781994576388078⟩,⟨130073,436323280156263⟩,⟨130121,177805859641467⟩,⟨130201,1839438474831077⟩,⟨130241,781921903390485⟩,⟨130337,1418562417015392⟩,⟨130369,533789609945891⟩,⟨130409,535547449500275⟩,⟨130457,506105213455235⟩,⟨130489,1126675918125605⟩,⟨130513,1787160675916368⟩,⟨130553,1294316059218034⟩,⟨130633,1093511953740209⟩,⟨130649,961778507903942⟩,⟨130657,1568390936390190⟩,⟨130681,2200559496514195⟩,⟨130729,79368037585284⟩,⟨130769,1215208141082135⟩,⟨130817,1555973843178481⟩,⟨130841,1594231201185677⟩,⟨130873,96618130594864⟩,⟨130969,497296052749199⟩,⟨131009,81543161205992⟩,⟨131041,400855413125356⟩]
private def fs:Array ℕ:=#[47,0,3,0,7,3,11,5,3,0,37,3,5,157,3,13,349,3,7,0,3,197,5,3,0,7,3,5,11,3,113,29,3,151,19,3,0,5,3,7,0,3,5,83,3,0,7,3,23,17,3,0,5,3,13,0,3,5,0,3,7,11,3,0,137,3,17,5,3,61,211,3,5,0,3,0,0,3,149,0,3,7,5,3,37,0,3,5,7,3,0,19,3,13,11,3,0,5,3,0,17,3,5,0,3,11,13,3,31,7,3,127,5,3,173,0,3,5,29,3,0,37,3,7,0,3,83,5]
private theorem table : ∀ i:Fin 128,let z:=8*(16256+i.val)+1;let w:=fs[i.val]!;z∈bucket130048w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose130048w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:130048≤z) (hi:z<131072) : ∃ A∈bucket130048w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-16256,by omega⟩
  have eq : 8*(16256+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
