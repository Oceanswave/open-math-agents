import PairUse
import PossiblePair6793
import PossiblePair6833
import PossiblePair6841
import PossiblePair6857
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle848to864 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:848≤p/8) (r:p/8<864) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[5,0,3,11,17,3,0,0,3,0,5,3,7,83,3,5]
  have table : ∀ i:Fin 16,let z:=8*(848+i.val)+1;let a:=fs[i.val]!;z∈([6793,6833,6841,6857] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-848,by omega⟩
  have e : 8*(848+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([6793,6833,6841,6857] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact possible6793 sel dp dm
  · exact possible6833 sel dp dm
  · exact possible6841 sel dp dm
  · exact possible6857 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
