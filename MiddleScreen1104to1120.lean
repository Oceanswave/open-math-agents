import PairUse
import PossiblePair8849
import PossiblePair8929
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle1104to1120 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:1104≤p/8) (r:p/8<1120) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[11,3,0,17,3,19,83,3,7,5,3,11,0,3,5,7]
  have table : ∀ i:Fin 16,let z:=8*(1104+i.val)+1;let a:=fs[i.val]!;z∈([8849,8929] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-1104,by omega⟩
  have e : 8*(1104+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([8849,8929] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact possible8849 sel dp dm
  · exact possible8929 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
