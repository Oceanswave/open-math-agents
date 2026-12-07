import PairUse
import PossiblePair6073
import PossiblePair6089
import PossiblePair6113
import PossiblePair6121
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle752to768 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:752≤p/8) (r:p/8<768) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[11,5,3,7,23,3,5,0,3,0,7,3,0,0,3,17]
  have table : ∀ i:Fin 16,let z:=8*(752+i.val)+1;let a:=fs[i.val]!;z∈([6073,6089,6113,6121] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-752,by omega⟩
  have e : 8*(752+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([6073,6089,6113,6121] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact possible6073 sel dp dm
  · exact possible6089 sel dp dm
  · exact possible6113 sel dp dm
  · exact possible6121 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
