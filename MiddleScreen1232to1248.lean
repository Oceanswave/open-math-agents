import PairUse
import PossiblePair9857
import PossiblePair9929
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle1232to1248 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:1232≤p/8) (r:p/8<1248) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[0,5,3,41,11,3,5,23,3,0,19,3,37,7,3,11]
  have table : ∀ i:Fin 16,let z:=8*(1232+i.val)+1;let a:=fs[i.val]!;z∈([9857,9929] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-1232,by omega⟩
  have e : 8*(1232+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([9857,9929] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact possible9857 sel dp dm
  · exact possible9929 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
