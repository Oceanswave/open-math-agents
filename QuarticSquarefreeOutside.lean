import UnconditionalSquarefreeQuartics
import MinimumPrimitiveProfile
namespace PowerfulEuclid.EqualityCase
open Filter Finset
open scoped Topology
noncomputable section

def offPrimes (m B:ℕ):Finset ℕ:=B.primesLE \ m.primeFactors
def localAvoidance (m:ℕ):ℝ:=∏p∈m.primeFactors,squareLocalFactor p
def offPartial (m B:ℕ):ℝ:=∏p∈offPrimes m B,squareLocalFactor p
def offSquareCondition (m:ℕ) (P:ℕ→ℕ→Prop) (x y:ℕ):Prop:=
  P x y ∧ ∀p:ℕ,p.Prime → ¬p∣m → squareAvoid p x y
def offTruncated (m B:ℕ) (P:ℕ→ℕ→Prop) (x y:ℕ):Prop:=
  P x y ∧ avoidSquares (offPrimes m B).toList x y

theorem avoidance_positive (m:ℕ):0<localAvoidance m:=by
  apply prod_pos
  intro p mem
  have hp:=Nat.prime_of_mem_primeFactors mem
  have l:(2:ℝ)≤p:=by exact_mod_cast hp.two_le
  by_cases s:p%8=1
  · rw [squareLocalFactor,if_pos s,sub_pos,div_lt_one (by positivity)]
    nlinarith only [sq_nonneg ((p:ℝ)-2),l]
  · simp [squareLocalFactor,s]

theorem off_partial_limit (m:ℕ):Tendsto (offPartial m) atTop (𝓝 (quarticSquarefreeDensity/localAvoidance m)):=by
  apply (square_partial_limit.div_const (localAvoidance m)).congr'
  filter_upwards [eventually_ge_atTop m] with B bm
  have sub:m.primeFactors⊆B.primesLE:=fun p h=>Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors h).trans bm,Nat.prime_of_mem_primeFactors h⟩
  apply (div_eq_iff (avoidance_positive m).ne').mpr
  exact (prod_sdiff sub).symm

theorem off_sieve_coprime (m B:ℕ) (mp:0 < m):m.Coprime (sieveMod (offPrimes m B).toList):=by
  have aux (s:List ℕ) (h:∀p∈s,p.Prime ∧ ¬p∣m):m.Coprime (sieveMod s):=by
    induction s with
    | nil=>simp [sieveMod]
    | cons p s ih=>
      obtain ⟨hp,no⟩:=h _ List.mem_cons_self
      exact Nat.Coprime.mul_right ((hp.coprime_iff_not_dvd.mpr no).symm.pow_right _)
        (ih (fun q j=>h q (List.mem_cons_of_mem _ j)))
  apply aux
  intro p mem
  obtain ⟨hit,out⟩:=Finset.mem_sdiff.mp (Finset.mem_toList.mp mem)
  have hp:=(Nat.mem_primesLE.mp hit).2
  exact ⟨hp,fun d=>out (Nat.mem_primeFactors.mpr ⟨hp,d,mp.ne'⟩)⟩

theorem off_truncated_limit {m:ℕ} (mp:0 < m) {P:ℕ→ℕ→Prop} (per:Stable m P) (B:ℕ):
    Tendsto (conditionalFraction (offTruncated m B P)) atTop (𝓝 (primitiveResidueRate m P*offPartial m B)):=by
  let S:=offPrimes m B
  have pr:∀p∈S.toList,p.Prime:=fun p h=>(Nat.mem_primesLE.mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp h)).1).2
  have h:=conditional_pattern_product mp (prime_product_positive S.toList pr) (off_sieve_coprime m B mp) per (avoid_squares_stable S.toList)
  rw [finite_squarefree_product _ S.nodup_toList pr,Finset.prod_map_toList] at h
  exact h

#print axioms off_partial_limit
#print axioms off_truncated_limit
end
end PowerfulEuclid.EqualityCase

