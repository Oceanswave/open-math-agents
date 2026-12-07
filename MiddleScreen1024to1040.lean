import PairUse
import PossiblePair8209
import PossiblePair8233
import PossiblePair8273
import PossiblePair8297
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle1024to1040 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:1024≤p/8) (r:p/8<1040) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[3,59,0,3,5,0,3,73,23,3,0,7,3,0,5,3]
  have table : ∀ i:Fin 16,let z:=8*(1024+i.val)+1;let a:=fs[i.val]!;z∈([8209,8233,8273,8297] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-1024,by omega⟩
  have e : 8*(1024+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([8209,8233,8273,8297] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact possible8209 sel dp dm
  · exact possible8233 sel dp dm
  · exact possible8273 sel dp dm
  · exact possible8297 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
