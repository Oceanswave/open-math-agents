import PairUse
import PossiblePair6961
import PossiblePair6977
import PossiblePair7001
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle864to880 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:864≤p/8) (r:p/8<880) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[31,3,13,7,3,17,0,3,0,5,3,0,43,3,5,13]
  have table : ∀ i:Fin 16,let z:=8*(864+i.val)+1;let a:=fs[i.val]!;z∈([6961,6977,7001] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-864,by omega⟩
  have e : 8*(864+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([6961,6977,7001] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact possible6961 sel dp dm
  · exact possible6977 sel dp dm
  · exact possible7001 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
