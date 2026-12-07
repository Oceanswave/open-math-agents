import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket151552w1024:List RootData:=[⟨151553,147785599106122⟩,⟨151561,339449219043620⟩,⟨151609,1680447039552848⟩,⟨151673,2091398436424571⟩,⟨151681,3415801866109075⟩,⟨151729,2258805221934880⟩,⟨151769,1425184624772864⟩,⟨151817,2199087095020228⟩,⟨151841,2616113822645519⟩,⟨151849,2192142528231572⟩,⟨151897,3320916278851716⟩,⟨151937,539912298301401⟩,⟨151969,1108344759679947⟩,⟨152017,3422951828592509⟩,⟨152041,1943258525331789⟩,⟨152081,2997088024279104⟩,⟨152249,2661413021075191⟩,⟨152297,1894902331832091⟩,⟨152377,2287212428062934⟩,⟨152393,3420086821435081⟩,⟨152417,25746110013773⟩,⟨152441,765486261071357⟩]
private def fs:Array ℕ:=#[0,0,3,41,5,3,19,0,3,5,53,3,139,11,3,0,0,3,7,5,3,173,0,3,5,7,3,0,23,3,17,13,3,0,5,3,0,0,3,5,29,3,67,0,3,73,7,3,0,5,3,23,0,3,5,31,3,11,0,3,7,0,3,19,5,3,0,7,3,5,13,3,149,167,3,71,59,3,43,5,3,7,19,3,5,41,3,0,7,3,11,197,3,0,5,3,13,23,3,5,131,3,7,0,3,0,257,3,0,5,3,0,11,3,5,17,3,31,73,3,19,43,3,7,5,3,41,29]
private theorem table : ∀ i:Fin 128,let z:=8*(18944+i.val)+1;let w:=fs[i.val]!;z∈bucket151552w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose151552w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:151552≤z) (hi:z<152576) : ∃ A∈bucket151552w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-18944,by omega⟩
  have eq : 8*(18944+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
