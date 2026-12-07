import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket98304w1024:List RootData:=[⟨98321,357899781474782⟩,⟨98369,173514355057763⟩,⟨98377,401706785708806⟩,⟨98473,239813229027366⟩,⟨98561,90685143280163⟩,⟨98641,104695661115450⟩,⟨98689,37453072233969⟩,⟨98713,928978444155393⟩,⟨98729,368353005847477⟩,⟨98737,661366689008426⟩,⟨98801,377541110972865⟩,⟨98809,469639498263917⟩,⟨98849,220668652519439⟩,⟨98873,12628577060215⟩,⟨98897,125220077131764⟩,⟨98929,22922727852702⟩,⟨98953,866821621136395⟩,⟨98993,18260548131558⟩,⟨99017,391064816425555⟩,⟨99041,70517938012820⟩,⟨99089,141979568737820⟩,⟨99137,258588783538360⟩,⟨99233,580495719404846⟩,⟨99241,623491532072934⟩,⟨99257,976701740456735⟩,⟨99289,915090474660490⟩]
private def fs:Array ℕ:=#[5,3,0,7,3,5,59,3,0,0,3,61,19,3,11,5,3,7,13,3,5,0,3,149,7,3,29,83,3,211,5,3,0,241,3,5,11,3,7,17,3,53,0,3,13,5,3,11,0,3,5,0,3,0,0,3,17,13,3,7,5,3,0,0,3,5,7,3,0,11,3,0,61,3,0,5,3,31,0,3,5,0,3,13,29,3,0,7,3,0,5,3,0,37,3,5,13,3,0,41,3,7,11,3,0,5,3,17,7,3,5,281,3,11,47,3,0,0,3,0,5,3,7,0,3,5,19,3]
private theorem table : ∀ i:Fin 128,let z:=8*(12288+i.val)+1;let w:=fs[i.val]!;z∈bucket98304w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose98304w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:98304≤z) (hi:z<99328) : ∃ A∈bucket98304w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-12288,by omega⟩
  have eq : 8*(12288+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
