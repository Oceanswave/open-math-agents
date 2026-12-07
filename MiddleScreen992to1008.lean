import PairUse
import PossiblePair7937
import PossiblePair7993
import PossiblePair8009
import PossiblePair8017
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle992to1008 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:992≤p/8) (r:p/8<1008) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[0,5,3,19,13,3,5,0,3,0,0,3,29,11,3,7]
  have table : ∀ i:Fin 16,let z:=8*(992+i.val)+1;let a:=fs[i.val]!;z∈([7937,7993,8009,8017] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-992,by omega⟩
  have e : 8*(992+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([7937,7993,8009,8017] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact possible7937 sel dp dm
  · exact possible7993 sel dp dm
  · exact possible8009 sel dp dm
  · exact possible8017 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
