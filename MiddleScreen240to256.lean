import PairUse
import PossiblePair1993
import PossiblePair2017
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle240to256 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:240≤p/8) (r:p/8<256) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[17,3,13,5,3,37,11,3,5,0,3,7,0,3,19,13]
  have table : ∀ i:Fin 16,let z:=8*(240+i.val)+1;let a:=fs[i.val]!;z∈([1993,2017] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-240,by omega⟩
  have e : 8*(240+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([1993,2017] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact possible1993 sel dp dm
  · exact possible2017 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
