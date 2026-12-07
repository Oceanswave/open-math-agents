import PairUse
import PossiblePair1409
import PossiblePair1433
import PossiblePair1481
import PossiblePair1489
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle176to192 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:176≤p/8) (r:p/8<192) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[0,13,3,0,11,3,31,5,3,0,0,3,5,17,3,11]
  have table : ∀ i:Fin 16,let z:=8*(176+i.val)+1;let a:=fs[i.val]!;z∈([1409,1433,1481,1489] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-176,by omega⟩
  have e : 8*(176+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([1409,1433,1481,1489] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact possible1409 sel dp dm
  · exact possible1433 sel dp dm
  · exact possible1481 sel dp dm
  · exact possible1489 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
