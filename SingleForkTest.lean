import SiblingProductThreshold
namespace MinkowskiSeparation.Bisection

private theorem parity (n:ℕ): (registers n).1%2=1 ∨ (registers n).2.1%2=1:=by
  induction n with
  | zero=>decide
  | succ n ih=>
    change (next (registers n)).1%2=1 ∨ (next (registers n)).2.1%2=1
    unfold next;split <;> dsimp [left,right] <;> omega

private theorem smaller (n:ℕ): (registers n).1 < (2:ℤ)^(16+n) ∧ (registers n).2.1 < (2:ℤ)^(16+n):=by
  induction n with
  | zero=>decide
  | succ n ih=>
    change (next (registers n)).1 < (2:ℤ)^(16+(n+1)) ∧ (next (registers n)).2.1 < (2:ℤ)^(16+(n+1))
    rw [←Nat.add_assoc,pow_succ]
    have pp:0 < (2:ℤ)^(16+n):=by positivity
    unfold next;split <;> dsimp only [left,right] <;> omega

theorem strict_midpoint (n:ℕ):midpoint (registers n)≠0:=by
  let s:=registers n
  intro equal
  have eq:weightU s=weightV s:=by
    change midpoint s=0 at equal
    dsimp only [weightU,weightV,midpoint] at equal ⊢
    omega
  have prod:(s.1+s.2.1)*weightU s=(2:ℤ)^(17+n):=by
    have all:=weights_exact n
    change s.1*weightU s+s.2.1*weightV s=_ at all
    rw [←eq] at all
    nlinarith only [all]
  obtain ⟨bp,dp⟩:=den_positive n
  have wpos:0 < s.1+s.2.1:=add_pos bp dp
  have pp:0 < (2:ℤ)^(17+n):=by positivity
  have up:0 < weightU s:=pos_of_mul_pos_right (prod.trans_gt pp) wpos.le
  have natprod:(s.1+s.2.1).toNat*(weightU s).toNat=2^(17+n):=by
    exact_mod_cast (show (((s.1+s.2.1).toNat:ℕ):ℤ)*(((weightU s).toNat:ℕ):ℤ)=(2:ℤ)^(17+n) by simpa [Int.toNat_of_nonneg wpos.le,Int.toNat_of_nonneg up.le] using prod)
  have par:(weightU s).toNat%2=1:=by
    have one:=parity n
    change s.1%2=1 ∨ s.2.1%2=1 at one
    dsimp only [weightU,weightV] at eq ⊢
    dsimp only [weightU] at up
    omega
  have div:(weightU s).toNat∣2^(17+n):=natprod ▸ dvd_mul_left .. 
  obtain ⟨k,_,power⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp div
  have one:weightU s=1:=by
    cases k with
    | zero=>simp only [pow_zero] at power;omega
    | succ k=>rw [pow_succ] at power;omega
  rw [one,mul_one,show 17+n=(16+n)+1 by omega,pow_succ] at prod
  obtain ⟨x,y⟩:=smaller n
  change s.1 < (2:ℤ)^(16+n) at x
  change s.2.1 < (2:ℤ)^(16+n) at y
  omega

def lifeTest (s:Registers):ℕ:=(margin s/|midpoint s|).toNat+1

theorem persistent_test (n:ℕ) (keep:persistent (other (registers n))) :
    0 < margin (registers n) ∧ min (registers n).1 (registers n).2.1 ≤
      (2:ℤ)^(lifeTest (registers n))*margin (registers n):=by
  let s:=registers n
  obtain ⟨bp,dp⟩:=den_positive n
  have delta:0 < |midpoint s|:=abs_pos.mpr (strict_midpoint n)
  have can:possible (other s):=by
    have z:=keep 0
    simpa using z
  obtain ⟨ll,rr⟩:=(fork_iff s (add_nonneg bp.le dp.le)).mp can
  have m:0 ≤ margin s:=le_min (sub_nonneg.mpr ll) (sub_nonneg.mpr rr)
  have L:(margin s/|midpoint s|).toNat=(margin s/|midpoint s|:ℤ):=Int.toNat_of_nonneg (Int.ediv_nonneg m delta.le)
  have bound:margin s < (lifeTest s:ℤ)*|midpoint s|:=by
    have z:=Int.emod_add_mul_ediv (margin s) |midpoint s|
    have r:=Int.emod_lt_of_pos (margin s) delta
    dsimp [lifeTest]
    rw [L,add_mul,one_mul,mul_comm (margin s/|midpoint s|)]
    omega
  have ret:min s.1 s.2.1 ≤ (2:ℤ)^lifeTest s*margin s:=by
    by_contra! bad
    exact (not_lt_of_ge (sibling_gap s (lifeTest s) bp.le dp.le keep bad)) bound
  change 0 < margin s ∧ _
  refine ⟨?_,ret⟩
  by_contra! no
  have z:margin s=0:=by omega
  rw [z,mul_zero] at ret
  exact (not_lt_of_ge ret) (lt_min bp dp)
#print axioms strict_midpoint
#print axioms persistent_test
end MinkowskiSeparation.Bisection

