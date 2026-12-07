import PairUse
import PossiblePair4129
import PossiblePair4153
import PossiblePair4177
import PossiblePair4201
import PossiblePair4217
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle512to528 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:512≤p/8) (r:p/8<528) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[17,5,3,13,0,3,5,0,3,11,0,3,7,0,3,0]
  have table : ∀ i:Fin 16,let z:=8*(512+i.val)+1;let a:=fs[i.val]!;z∈([4129,4153,4177,4201,4217] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-512,by omega⟩
  have e : 8*(512+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([4129,4153,4177,4201,4217] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact possible4129 sel dp dm
  · exact possible4153 sel dp dm
  · exact possible4177 sel dp dm
  · exact possible4201 sel dp dm
  · exact possible4217 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
