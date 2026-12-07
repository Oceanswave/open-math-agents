import PairUse
import PossiblePair10009
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle1248to1259 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:1248≤p/8) (r:p/8<1259) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[5,3,73,0,3,5,79,3,13,89,3]
  have table : ∀ i:Fin 11,let z:=8*(1248+i.val)+1;let a:=fs[i.val]!;z∈([10009] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 11:=⟨p/8-1248,by omega⟩
  have e : 8*(1248+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([10009] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact possible10009 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
