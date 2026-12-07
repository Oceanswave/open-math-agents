import PairUse
import PossiblePair7177
import PossiblePair7193
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle896to912 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:896≤p/8) (r:p/8<912) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[67,0,3,0,19,3,7,5,3,13,11,3,5,7,3,37]
  have table : ∀ i:Fin 16,let z:=8*(896+i.val)+1;let a:=fs[i.val]!;z∈([7177,7193] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-896,by omega⟩
  have e : 8*(896+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([7177,7193] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact possible7177 sel dp dm
  · exact possible7193 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
