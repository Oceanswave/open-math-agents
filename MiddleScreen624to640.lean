import PairUse
import PossiblePair4993
import PossiblePair5009
import PossiblePair5081
import PossiblePair5113
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle624to640 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:624≤p/8) (r:p/8<640) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[0,3,0,29,3,7,71,3,13,5,3,0,7,3,5,0]
  have table : ∀ i:Fin 16,let z:=8*(624+i.val)+1;let a:=fs[i.val]!;z∈([4993,5009,5081,5113] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-624,by omega⟩
  have e : 8*(624+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([4993,5009,5081,5113] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact possible4993 sel dp dm
  · exact possible5009 sel dp dm
  · exact possible5081 sel dp dm
  · exact possible5113 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
