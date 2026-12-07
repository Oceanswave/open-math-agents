import PairUse
import PossiblePair1801
import PossiblePair1873
import PossiblePair1889
import PossiblePair1913
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle224to240 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:224≤p/8) (r:p/8<240) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[11,0,3,23,5,3,7,43,3,5,0,3,0,7,3,0]
  have table : ∀ i:Fin 16,let z:=8*(224+i.val)+1;let a:=fs[i.val]!;z∈([1801,1873,1889,1913] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-224,by omega⟩
  have e : 8*(224+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([1801,1873,1889,1913] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact possible1801 sel dp dm
  · exact possible1873 sel dp dm
  · exact possible1889 sel dp dm
  · exact possible1913 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
