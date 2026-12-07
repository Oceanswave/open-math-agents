import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket90112w1024:List RootData:=[⟨90121,89772032192201⟩,⟨90217,155032029562199⟩,⟨90281,69581159043110⟩,⟨90289,322072990779163⟩,⟨90313,355284134716239⟩,⟨90353,162759617891514⟩,⟨90401,75336641016362⟩,⟨90473,137764189433084⟩,⟨90481,565198377575325⟩,⟨90529,30643066418239⟩,⟨90617,56691927970576⟩,⟨90641,471388437526436⟩,⟨90697,71603117480930⟩,⟨90793,315729153752014⟩,⟨90833,309997762084393⟩,⟨90841,713140448106970⟩,⟨90977,219947355226845⟩,⟨91009,623056265048913⟩,⟨91033,498099049695493⟩,⟨91081,596477496763043⟩,⟨91097,483956013163146⟩,⟨91121,665210088510256⟩,⟨91129,135698469118102⟩]
private def fs:Array ℕ:=#[97,0,3,23,5,3,29,37,3,5,19,3,7,0,3,11,31,3,43,5,3,0,0,3,5,0,3,59,13,3,0,109,3,7,5,3,0,11,3,5,7,3,151,17,3,0,0,3,11,5,3,131,0,3,5,83,3,41,53,3,17,7,3,0,5,3,0,13,3,5,11,3,23,0,3,7,257,3,31,5,3,11,7,3,5,0,3,71,197,3,0,0,3,13,5,3,7,97,3,5,229,3,79,7,3,19,13,3,0,5,3,17,0,3,5,0,3,7,23,3,61,0,3,0,5,3,0,0]
private theorem table : ∀ i:Fin 128,let z:=8*(11264+i.val)+1;let w:=fs[i.val]!;z∈bucket90112w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose90112w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:90112≤z) (hi:z<91136) : ∃ A∈bucket90112w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-11264,by omega⟩
  have eq : 8*(11264+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
