import PairUse
import PossiblePair4481
import PossiblePair4513
import PossiblePair4561
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle560to576 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:560≤p/8) (r:p/8<576) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[0,67,3,5,0,3,7,13,3,29,0,3,23,5,3,43]
  have table : ∀ i:Fin 16,let z:=8*(560+i.val)+1;let a:=fs[i.val]!;z∈([4481,4513,4561] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-560,by omega⟩
  have e : 8*(560+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([4481,4513,4561] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact possible4481 sel dp dm
  · exact possible4513 sel dp dm
  · exact possible4561 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
