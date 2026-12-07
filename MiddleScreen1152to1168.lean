import PairUse
import PossiblePair9241
import PossiblePair9257
import PossiblePair9281
import PossiblePair9337
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle1152to1168 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:1152≤p/8) (r:p/8<1168) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[13,3,7,0,3,0,5,3,0,7,3,5,67,3,19,0]
  have table : ∀ i:Fin 16,let z:=8*(1152+i.val)+1;let a:=fs[i.val]!;z∈([9241,9257,9281,9337] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-1152,by omega⟩
  have e : 8*(1152+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([9241,9257,9281,9337] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact possible9241 sel dp dm
  · exact possible9257 sel dp dm
  · exact possible9281 sel dp dm
  · exact possible9337 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
