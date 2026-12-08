import SingularQuarticDescent
namespace PowerfulEuclid.EqualityCase

theorem residue_box_count {q k:ℕ} (qp:0<q):
    Nat.card (ResidueBox (k*q) q)=Nat.card (SmallPair q)*k^2:=by
  rw [Nat.card_congr (residueBoxLift (k:=k) qp),Nat.card_prod,Nat.card_prod,Nat.card_fin,pow_two]

theorem singular_low {p e:ℕ} (prime:p.Prime) (small:e+1≤4):
    Nat.card (SingularPart (p^(e+1)))=(p^e)^2:=by
  have div:p^(e+1)∣p^4:=pow_dvd_pow p small
  have E:=singularDescent (e:=e) (q:=1) prime (fun t=>iff_of_true (dvd_mul_of_dvd_left div t) (one_dvd t))
  rw [Nat.card_congr E]
  let F:ResidueBox (p^e) 1 ≃ Fin (p^e) × Fin (p^e):=
    {toFun:=Subtype.val,invFun:=fun v=>⟨v,one_dvd _⟩,left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
  rw [Nat.card_congr F,Nat.card_prod,Nat.card_fin,pow_two]

theorem singular_four_step {p:ℕ} (prime:p.Prime) (e:ℕ):
    Nat.card (SingularPart (p^(e+4)))=p^6*Nat.card (AllPair (p^e)):=by
  have cancel (t:ℕ):p^(e+3+1)∣p^4*t ↔ p^e∣t:=by
    rw [show e+3+1=4+e by omega,pow_add]
    exact Nat.mul_dvd_mul_iff_left (pow_pos prime.pos _)
  have E:=singularDescent prime cancel
  change Nat.card (SingularPart (p^(e+3+1)))=_
  rw [Nat.card_congr E,show p^(e+3)=p^3*p^e by rw [Nat.add_comm,pow_add],
    residue_box_count (pow_pos prime.pos e)]
  letI:NeZero (p^e):=⟨pow_ne_zero _ prime.ne_zero⟩
  rw [Nat.card_congr (residuePairs (p^e))]
  ring

theorem pair_count_small_power {p e:ℕ} (prime:p.Prime) (small:e+1≤4):
    Nat.card (AllPair (p^(e+1)))=Nat.card (Root (p^(e+1)))*(p^(e+1)).totient+(p^e)^2:=by
  letI:NeZero (p^(e+1)):=⟨pow_ne_zero _ prime.ne_zero⟩
  rw [all_pair_partition,unit_pair_count,singular_low prime small]

theorem pair_count_four_step {p:ℕ} (prime:p.Prime) (e:ℕ):
    Nat.card (AllPair (p^(e+4)))=Nat.card (Root (p^(e+4)))*(p^(e+4)).totient+
      p^6*Nat.card (AllPair (p^e)):=by
  letI:NeZero (p^(e+4)):=⟨pow_ne_zero _ prime.ne_zero⟩
  rw [all_pair_partition,unit_pair_count,singular_four_step prime]

#print axioms singular_low
#print axioms singular_four_step
#print axioms pair_count_small_power
#print axioms pair_count_four_step
end PowerfulEuclid.EqualityCase

