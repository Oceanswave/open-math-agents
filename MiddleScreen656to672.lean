import PairUse
import PossiblePair5273
import PossiblePair5281
import PossiblePair5297
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle656to672 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:656≤p/8) (r:p/8<672) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[29,7,3,0,0,3,0,5,3,17,73,3,5,53,3,7]
  have table : ∀ i:Fin 16,let z:=8*(656+i.val)+1;let a:=fs[i.val]!;z∈([5273,5281,5297] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-656,by omega⟩
  have e : 8*(656+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([5273,5281,5297] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact possible5273 sel dp dm
  · exact possible5281 sel dp dm
  · exact possible5297 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
