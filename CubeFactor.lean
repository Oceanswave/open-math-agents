import CubeReady
import LargeReduction
namespace PowerfulEuclid.Cube
open Finset
theorem fourth {b a c d : ℕ} (sq : Squarefree b) (many : b.primeFactors.card=4) (pos : 0 < b)
    (ha : a.Prime) (hc : c.Prime) (hd : d.Prime) (ac : a < c) (cd : c < d) (div : a*c*d ∣ b) :
    ∃ e ∈ b.primeFactors,b=a*c*d*e := by
  let S : Finset ℕ := {a,c,d}
  have sub : S ⊆ b.primeFactors := by
    intro z hz
    simp only [S,mem_insert,mem_singleton] at hz
    rcases hz with hz|hz|hz <;> subst z
    · exact ha.mem_primeFactors (((dvd_mul_right a c).trans (dvd_mul_right _ d)).trans div) pos.ne'
    · exact hc.mem_primeFactors (((dvd_mul_left c a).trans (dvd_mul_right _ d)).trans div) pos.ne'
    · exact hd.mem_primeFactors ((dvd_mul_left d (a*c)).trans div) pos.ne'
  have neq : a≠c := ne_of_lt ac
  have neq' : a≠d := ne_of_lt (ac.trans cd)
  have neq'' : c≠d := ne_of_lt cd
  have size : S.card=3 := by simp [S,neq,neq',neq'']
  obtain ⟨e,one⟩ := Finset.card_eq_one.mp (show (b.primeFactors \ S).card=1 by rw [Finset.card_sdiff_of_subset sub,many,size])
  have eMem : e ∈ b.primeFactors \ S := by rw [one];exact mem_singleton_self e
  have factor := Finset.prod_sdiff (f:=fun p : ℕ => p) sub
  rw [Nat.prod_primeFactors_of_squarefree sq,one] at factor
  refine ⟨e,(Finset.mem_sdiff.mp eMem).1,?_⟩
  simpa [S,neq,neq',neq'',Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using factor.symm
end PowerfulEuclid.Cube

