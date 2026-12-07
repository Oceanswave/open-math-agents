import PairUse
import PossiblePair8513
import PossiblePair8521
import PossiblePair8537
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle1056to1072 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:1056≤p/8) (r:p/8<1072) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[7,3,5,37,3,13,29,3,0,0,3,0,5,3,7,11]
  have table : ∀ i:Fin 16,let z:=8*(1056+i.val)+1;let a:=fs[i.val]!;z∈([8513,8521,8537] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-1056,by omega⟩
  have e : 8*(1056+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([8513,8521,8537] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact possible8513 sel dp dm
  · exact possible8521 sel dp dm
  · exact possible8537 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
