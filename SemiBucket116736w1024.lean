import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket116736w1024:List RootData:=[⟨116833,1521873277473216⟩,⟨116849,1548314232047845⟩,⟨116881,275988217718470⟩,⟨116929,819327304743572⟩,⟨116953,1139753147333947⟩,⟨116969,408314840633339⟩,⟨116993,882332606630803⟩,⟨117017,100829792523829⟩,⟨117041,24608972212017⟩,⟨117193,975461124645860⟩,⟨117209,1505867358881093⟩,⟨117241,251787366376029⟩,⟨117281,437283945742718⟩,⟨117329,1178003787932087⟩,⟨117353,1439294425739630⟩,⟨117361,304709048575153⟩,⟨117497,1238255134542247⟩,⟨117529,1320163722193211⟩,⟨117577,1002184816355189⟩,⟨117617,289807600011987⟩,⟨117673,852907333378161⟩,⟨117721,145899615968732⟩]
private def fs:Array ℕ:=#[107,3,7,59,3,31,5,3,271,7,3,5,0,3,0,13,3,73,0,3,11,5,3,7,0,3,5,0,3,0,7,3,0,23,3,0,5,3,0,67,3,5,11,3,7,19,3,17,173,3,41,5,3,11,13,3,5,0,3,0,251,3,59,0,3,7,5,3,0,53,3,5,7,3,0,11,3,0,0,3,13,5,3,19,137,3,5,43,3,257,73,3,79,7,3,0,5,3,17,0,3,5,19,3,89,0,3,7,11,3,0,5,3,47,7,3,5,0,3,11,37,3,53,0,3,23,5,3]
private theorem table : ∀ i:Fin 128,let z:=8*(14592+i.val)+1;let w:=fs[i.val]!;z∈bucket116736w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose116736w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:116736≤z) (hi:z<117760) : ∃ A∈bucket116736w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-14592,by omega⟩
  have eq : 8*(14592+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
