import PairUse
import PossiblePair4409
import PossiblePair4441
import PossiblePair4457
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle544to560 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:544≤p/8) (r:p/8<560) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[3,7,17,3,5,23,3,0,7,3,11,0,3,0,5,3]
  have table : ∀ i:Fin 16,let z:=8*(544+i.val)+1;let a:=fs[i.val]!;z∈([4409,4441,4457] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-544,by omega⟩
  have e : 8*(544+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([4409,4441,4457] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact possible4409 sel dp dm
  · exact possible4441 sel dp dm
  · exact possible4457 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
