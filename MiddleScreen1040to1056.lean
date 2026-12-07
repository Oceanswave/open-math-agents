import PairUse
import PossiblePair8329
import PossiblePair8353
import PossiblePair8369
import PossiblePair8377
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle1040to1056 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:1040≤p/8) (r:p/8<1056) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[53,0,3,5,0,3,0,0,3,7,31,3,19,5,3,23]
  have table : ∀ i:Fin 16,let z:=8*(1040+i.val)+1;let a:=fs[i.val]!;z∈([8329,8353,8369,8377] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-1040,by omega⟩
  have e : 8*(1040+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([8329,8353,8369,8377] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact possible8329 sel dp dm
  · exact possible8353 sel dp dm
  · exact possible8369 sel dp dm
  · exact possible8377 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
