import PairUse
import PossiblePair1153
import PossiblePair1193
import PossiblePair1201
import PossiblePair1217
import PossiblePair1249
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle144to160 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:144≤p/8) (r:p/8<160) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[0,3,7,11,3,0,0,3,0,5,3,17,0,3,5,19]
  have table : ∀ i:Fin 16,let z:=8*(144+i.val)+1;let a:=fs[i.val]!;z∈([1153,1193,1201,1217,1249] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-144,by omega⟩
  have e : 8*(144+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([1153,1193,1201,1217,1249] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact possible1153 sel dp dm
  · exact possible1193 sel dp dm
  · exact possible1201 sel dp dm
  · exact possible1217 sel dp dm
  · exact possible1249 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
