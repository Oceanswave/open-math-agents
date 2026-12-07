import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket83968w1024:List RootData:=[⟨83969,190118025688406⟩,⟨84017,320902249093784⟩,⟨84089,41987389791591⟩,⟨84121,61794647515270⟩,⟨84137,68315924209727⟩,⟨84313,43439397886989⟩,⟨84377,135693449782268⟩,⟨84401,305053672665693⟩,⟨84449,433904103487616⟩,⟨84457,256443642670345⟩,⟨84481,439761069215554⟩,⟨84521,15851399434224⟩,⟨84649,157674038312551⟩,⟨84673,179033200229890⟩,⟨84697,554717892085550⟩,⟨84713,185950595872174⟩,⟨84737,480578679196284⟩,⟨84761,411192118388731⟩,⟨84793,119678723148192⟩,⟨84809,524217858462105⟩,⟨84857,201881431008499⟩,⟨84913,196310342010283⟩,⟨84961,499902439420428⟩,⟨84977,31388879312136⟩]
private def fs:Array ℕ:=#[0,79,3,7,167,3,0,5,3,31,7,3,5,11,3,0,13,3,19,0,3,0,5,3,7,73,3,5,59,3,107,7,3,131,61,3,109,5,3,271,31,3,5,0,3,7,11,3,67,29,3,0,5,3,0,13,3,5,23,3,0,0,3,17,0,3,7,5,3,0,137,3,5,7,3,19,83,3,29,11,3,13,5,3,53,0,3,5,0,3,11,0,3,0,7,3,0,5,3,0,103,3,5,0,3,0,89,3,7,37,3,0,5,3,17,7,3,5,0,3,13,157,3,11,0,3,0,5]
private theorem table : ∀ i:Fin 128,let z:=8*(10496+i.val)+1;let w:=fs[i.val]!;z∈bucket83968w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose83968w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:83968≤z) (hi:z<84992) : ∃ A∈bucket83968w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-10496,by omega⟩
  have eq : 8*(10496+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
