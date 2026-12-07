import PairUse
import PossiblePair5153
import PossiblePair5209
import PossiblePair5233
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle640to656 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:640≤p/8) (r:p/8<656) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[3,23,11,3,0,13,3,31,5,3,7,0,3,5,0,3]
  have table : ∀ i:Fin 16,let z:=8*(640+i.val)+1;let a:=fs[i.val]!;z∈([5153,5209,5233] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-640,by omega⟩
  have e : 8*(640+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([5153,5209,5233] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact possible5153 sel dp dm
  · exact possible5209 sel dp dm
  · exact possible5233 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
