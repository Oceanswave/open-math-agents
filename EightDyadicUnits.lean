import GlobalMinimumStep
namespace MinkowskiSeparation.Stern
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set CenterGrowth

def basicExponent (n : ℕ) : ℕ := if n=2 then 3 else if n=3 then 4 else if n=4 then 6 else 9

theorem listed_pure {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ} (js : j<2^n)
    (known : foldedRank n j∈basicRanks) :
    |f ((j:ℝ)/2^n)-(j:ℝ)/2^n|=1/(2:ℝ)^(basicExponent n) := by
  let u:=min j (2^n-j)
  have eq:|f ((u:ℝ)/2^n)-(u:ℝ)/2^n|=|f ((j:ℝ)/2^n)-(j:ℝ)/2^n|:=by
    dsimp[u];rcases le_total j (2^n-j) with lo|hi
    · rw [min_eq_left lo]
    · rw [min_eq_right hi];exact mirrored_displacement hf js.le
  rw [←eq]
  change (n,u)∈basicRanks at known
  have go (n' u' P N:ℕ) (id:(n,u)=(n',u')) (cap:u'≤2^n') (q:Orbit.question u' (2^n')=(P,N))
      (value:|(P:ℝ)/2^N-(u':ℝ)/2^n'|=1/2^(basicExponent n')) :
      |f ((u:ℝ)/2^n)-(u:ℝ)/2^n|=1/(2:ℝ)^(basicExponent n) := by
    have h1:=congrArg Prod.fst id
    have h2:=congrArg Prod.snd id
    change n=n' at h1;change u=u' at h2
    rw [h1,h2,dyadic_image_code hf n' u' N P cap q];exact value
  simp only [basicRanks,List.mem_cons,List.not_mem_nil,or_false] at known
  rcases known with h|h|h|h
  · exact go 2 1 1 3 h (by decide) (by decide +kernel) (by norm_num [basicExponent])
  · exact go 3 3 5 4 h (by decide) (by decide +kernel) (by norm_num [basicExponent])
  · exact go 4 7 29 6 h (by decide) (by decide +kernel) (by norm_num [basicExponent])
  · exact go 6 27 217 9 h (by decide) (by decide +kernel) (by norm_num [basicExponent])

theorem early_eight_units {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (depth : 2≤n) (odd : j%2=1) (js : j<2^n) (cap : n≤11432464) :
    (|sternResidual n j|=1 ↔ foldedRank n j∈basicRanks) ∧
      (displacementNumerator n j≤2^(2*n/5) ↔ foldedRank n j∈basicRanks) := by
  have jp:0<j:=by omega
  have od:=all_numerator_parity hf odd depth jp js
  have val:=all_exact_displacement hf odd depth jp js
  constructor
  · constructor
    · intro unit
      by_contra other
      have late:=(ninth_unit_determinant hf depth odd js other unit).1
      omega
    · intro known
      exact (global_unit_iff hf depth odd js).mp ⟨_,listed_pure hf js known⟩
  · constructor
    · intro small
      by_contra other
      have late:=(global_small_significand hf depth odd js other od small val).1
      omega
    · intro known
      have pure_:=listed_pure hf js known
      have p: |f ((j:ℝ)/2^n)-(j:ℝ)/2^n|=((1:ℕ):ℝ)/2^(basicExponent n):=by simpa using pure_
      rw [equal_odd_significands od (show 1%2=1 by decide) (val.symm.trans p)]
      exact Nat.two_pow_pos _

#print axioms listed_pure
#print axioms early_eight_units
end MinkowskiSeparation.Stern

