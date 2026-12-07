import PairUse
import PossiblePair6217
import PossiblePair6257
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle768to784 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:768≤p/8) (r:p/8<784) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[5,3,61,31,3,5,11,3,7,0,3,23,79,3,0,5]
  have table : ∀ i:Fin 16,let z:=8*(768+i.val)+1;let a:=fs[i.val]!;z∈([6217,6257] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-768,by omega⟩
  have e : 8*(768+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([6217,6257] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact possible6217 sel dp dm
  · exact possible6257 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
