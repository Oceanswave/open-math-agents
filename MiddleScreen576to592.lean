import PairUse
import PossiblePair4649
import PossiblePair4657
import PossiblePair4673
import PossiblePair4721
import PossiblePair4729
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle576to592 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:576≤p/8) (r:p/8<592) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[11,3,5,41,3,0,0,3,0,31,3,7,5,3,0,0]
  have table : ∀ i:Fin 16,let z:=8*(576+i.val)+1;let a:=fs[i.val]!;z∈([4649,4657,4673,4721,4729] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-576,by omega⟩
  have e : 8*(576+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([4649,4657,4673,4721,4729] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact possible4649 sel dp dm
  · exact possible4657 sel dp dm
  · exact possible4673 sel dp dm
  · exact possible4721 sel dp dm
  · exact possible4729 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
