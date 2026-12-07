import PairUse
import PossiblePair9377
import PossiblePair9433
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle1168to1184 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:1168≤p/8) (r:p/8<1184) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[3,47,11,3,0,5,3,7,97,3,5,0,3,11,7,3]
  have table : ∀ i:Fin 16,let z:=8*(1168+i.val)+1;let a:=fs[i.val]!;z∈([9377,9433] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-1168,by omega⟩
  have e : 8*(1168+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([9377,9433] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact possible9377 sel dp dm
  · exact possible9433 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
