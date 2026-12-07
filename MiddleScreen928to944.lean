import PairUse
import PossiblePair7433
import PossiblePair7457
import PossiblePair7481
import PossiblePair7489
import PossiblePair7529
import PossiblePair7537
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle928to944 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:928≤p/8) (r:p/8<944) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[3,0,7,3,0,5,3,0,0,3,5,11,3,0,0,3]
  have table : ∀ i:Fin 16,let z:=8*(928+i.val)+1;let a:=fs[i.val]!;z∈([7433,7457,7481,7489,7529,7537] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-928,by omega⟩
  have e : 8*(928+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([7433,7457,7481,7489,7529,7537] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact possible7433 sel dp dm
  · exact possible7457 sel dp dm
  · exact possible7481 sel dp dm
  · exact possible7489 sel dp dm
  · exact possible7529 sel dp dm
  · exact possible7537 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
