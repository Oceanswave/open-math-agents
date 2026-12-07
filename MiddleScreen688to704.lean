import PairUse
import PossiblePair5521
import PossiblePair5569
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle688to704 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:688≤p/8) (r:p/8<704) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[3,37,0,3,7,5,3,67,0,3,5,7,3,71,41,3]
  have table : ∀ i:Fin 16,let z:=8*(688+i.val)+1;let a:=fs[i.val]!;z∈([5521,5569] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-688,by omega⟩
  have e : 8*(688+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([5521,5569] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact possible5521 sel dp dm
  · exact possible5569 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
