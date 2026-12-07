import PairUse
import PossiblePair1033
import PossiblePair1049
import PossiblePair1097
import PossiblePair1129
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle128to144 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:128≤p/8) (r:p/8<144) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[5,0,3,0,7,3,29,23,3,0,5,3,19,0,3,5]
  have table : ∀ i:Fin 16,let z:=8*(128+i.val)+1;let a:=fs[i.val]!;z∈([1033,1049,1097,1129] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-128,by omega⟩
  have e : 8*(128+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([1033,1049,1097,1129] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact possible1033 sel dp dm
  · exact possible1049 sel dp dm
  · exact possible1097 sel dp dm
  · exact possible1129 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
