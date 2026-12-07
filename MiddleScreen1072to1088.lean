import PairUse
import PossiblePair8609
import PossiblePair8641
import PossiblePair8681
import PossiblePair8689
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle1072to1088 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:1072≤p/8) (r:p/8<1088) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[3,5,13,3,0,7,3,89,0,3,11,5,3,0,0,3]
  have table : ∀ i:Fin 16,let z:=8*(1072+i.val)+1;let a:=fs[i.val]!;z∈([8609,8641,8681,8689] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-1072,by omega⟩
  have e : 8*(1072+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([8609,8641,8681,8689] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact possible8609 sel dp dm
  · exact possible8641 sel dp dm
  · exact possible8681 sel dp dm
  · exact possible8689 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
