import PairUse
import PossiblePair9601
import PossiblePair9649
import PossiblePair9689
import PossiblePair9697
import PossiblePair9721
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle1200to1216 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:1200≤p/8) (r:p/8<1216) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[0,3,59,5,3,31,0,3,5,17,3,0,0,3,11,0]
  have table : ∀ i:Fin 16,let z:=8*(1200+i.val)+1;let a:=fs[i.val]!;z∈([9601,9649,9689,9697,9721] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-1200,by omega⟩
  have e : 8*(1200+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([9601,9649,9689,9697,9721] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact possible9601 sel dp dm
  · exact possible9649 sel dp dm
  · exact possible9689 sel dp dm
  · exact possible9697 sel dp dm
  · exact possible9721 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
