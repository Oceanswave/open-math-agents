import PairUse
import PossiblePair8081
import PossiblePair8089
import PossiblePair8161
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle1008to1024 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:1008≤p/8) (r:p/8<1024) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[5,3,0,0,3,5,7,3,11,79,3,31,0,3,13,5]
  have table : ∀ i:Fin 16,let z:=8*(1008+i.val)+1;let a:=fs[i.val]!;z∈([8081,8089,8161] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-1008,by omega⟩
  have e : 8*(1008+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([8081,8089,8161] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact possible8081 sel dp dm
  · exact possible8089 sel dp dm
  · exact possible8161 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
