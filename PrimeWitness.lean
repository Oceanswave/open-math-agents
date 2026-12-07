import SieveFour
import Mathlib.NumberTheory.LucasPrimality

namespace PowerfulEuclid
private theorem binary (a : ZMod 362403613095889) (n : ℕ) : npowBinRec n a=a^n := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [npowBinRec_succ,ih,pow_succ]

private theorem factor_list {q : ℕ} (qp : q.Prime) (xs : List ℕ) (allp : ∀ p∈xs,p.Prime)
    (dv : q∣xs.prod) : q∈xs := by
  induction xs with
  | nil => exact False.elim (qp.not_dvd_one (by simpa using dv))
  | cons p xs ih =>
    rw [List.prod_cons] at dv
    rcases qp.dvd_mul.mp dv with first|rest
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq qp (allp p (by simp))).mp first))
    · exact List.mem_cons.mpr (Or.inr (ih (fun r h => allp r (by simp [h])) rest))

theorem largeWitness : Nat.Prime 362403613095889 := by
  let fs : List ℕ := [2,2,2,2,3,7,13,23,9923,363529]
  have primes : ∀ p∈fs,p.Prime := by
    intro p hp
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with h|h|h|h|h|h|h|h|h|h <;> subst p <;> norm_num
  apply lucas_primality _ (17:ZMod 362403613095889)
  · rw [←binary]
    decide +kernel
  · intro q qp div
    have member := factor_list qp fs primes (show q∣fs.prod from div)
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at member
    rw [←binary]
    rcases member with h|h|h|h|h|h|h|h|h|h <;> subst q <;> decide +kernel
end PowerfulEuclid
