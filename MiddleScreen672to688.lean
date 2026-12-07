import PairUse
import PossiblePair5393
import PossiblePair5417
import PossiblePair5441
import PossiblePair5449
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle672to688 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:672≤p/8) (r:p/8<688) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[19,3,0,11,3,0,5,3,0,0,3,5,13,3,11,23]
  have table : ∀ i:Fin 16,let z:=8*(672+i.val)+1;let a:=fs[i.val]!;z∈([5393,5417,5441,5449] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-672,by omega⟩
  have e : 8*(672+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([5393,5417,5441,5449] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact possible5393 sel dp dm
  · exact possible5417 sel dp dm
  · exact possible5441 sel dp dm
  · exact possible5449 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
