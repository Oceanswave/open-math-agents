import PairUse
import PossiblePair8713
import PossiblePair8737
import PossiblePair8753
import PossiblePair8761
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle1088to1104 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:1088≤p/8) (r:p/8<1104) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[5,0,3,7,0,3,0,0,3,67,5,3,13,23,3,5]
  have table : ∀ i:Fin 16,let z:=8*(1088+i.val)+1;let a:=fs[i.val]!;z∈([8713,8737,8753,8761] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-1088,by omega⟩
  have e : 8*(1088+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([8713,8737,8753,8761] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact possible8713 sel dp dm
  · exact possible8737 sel dp dm
  · exact possible8753 sel dp dm
  · exact possible8761 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
