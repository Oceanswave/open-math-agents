import PairUse
import PossiblePair1697
import PossiblePair1721
import PossiblePair1753
import PossiblePair1777
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle208to224 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:208≤p/8) (r:p/8<224) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[3,7,41,3,0,5,3,0,7,3,5,0,3,29,0,3]
  have table : ∀ i:Fin 16,let z:=8*(208+i.val)+1;let a:=fs[i.val]!;z∈([1697,1721,1753,1777] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-208,by omega⟩
  have e : 8*(208+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([1697,1721,1753,1777] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact possible1697 sel dp dm
  · exact possible1721 sel dp dm
  · exact possible1753 sel dp dm
  · exact possible1777 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
