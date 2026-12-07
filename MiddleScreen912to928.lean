import PairUse
import PossiblePair7297
import PossiblePair7321
import PossiblePair7369
import PossiblePair7393
import PossiblePair7417
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle912to928 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:912≤p/8) (r:p/8<928) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[0,3,71,0,3,11,5,3,17,0,3,5,0,3,31,0]
  have table : ∀ i:Fin 16,let z:=8*(912+i.val)+1;let a:=fs[i.val]!;z∈([7297,7321,7369,7393,7417] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-912,by omega⟩
  have e : 8*(912+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([7297,7321,7369,7393,7417] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact possible7297 sel dp dm
  · exact possible7321 sel dp dm
  · exact possible7369 sel dp dm
  · exact possible7393 sel dp dm
  · exact possible7417 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
