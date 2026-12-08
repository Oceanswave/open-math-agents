import MinimumQuarticPairTotals
namespace PowerfulEuclid.EqualityCase

abbrev ExactQuartic (p e:ℕ):={z:ResidueBox (p^(e+1)) (p^e) // ¬p^(e+1)∣z.val.1.val^4+z.val.2.val^4}

def deeperQuartic {p e:ℕ}: {z:ResidueBox (p^(e+1)) (p^e) // p^(e+1)∣z.val.1.val^4+z.val.2.val^4} ≃ SmallPair (p^(e+1)) where
  toFun z:=⟨z.val.val,z.2⟩
  invFun z:=⟨⟨z.val,(pow_dvd_pow p (show e≤e+1 by omega)).trans z.2⟩,z.2⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem valuation_partition (p e:ℕ) (hp:p.Prime):
    Nat.card (ExactQuartic p e)+allNumber p (e+1)=p^2*allNumber p e:=by
  classical
  letI:NeZero (p^e):=⟨pow_ne_zero _ hp.ne_zero⟩
  letI:NeZero (p^(e+1)):=⟨pow_ne_zero _ hp.ne_zero⟩
  let P:=fun z:ResidueBox (p^(e+1)) (p^e)=>p^(e+1)∣z.val.1.val^4+z.val.2.val^4
  have parts:=Nat.card_congr (Equiv.sumCompl P)
  rw [Nat.card_sum,Nat.card_congr deeperQuartic,Nat.card_congr (residuePairs (p^(e+1))),
    local_pair_number hp] at parts
  have size:Nat.card (ResidueBox (p^(e+1)) (p^e))=p^2*allNumber p e:=by
    rw [show p^(e+1)=p*p^e by rw [pow_succ,mul_comm],residue_box_count (pow_pos hp.pos e),
      Nat.card_congr (residuePairs (p^e)),local_pair_number hp,mul_comm]
  rw [size] at parts
  change allNumber p (e+1)+Nat.card (ExactQuartic p e)=_ at parts
  omega

theorem exact_quartic_count {p:ℕ} (hp:p.Prime) (e:ℕ):
    Nat.card (ExactQuartic p e)=p^2*allNumber p e-allNumber p (e+1):=by
  have h:=valuation_partition p e hp
  omega

#print axioms valuation_partition
#print axioms exact_quartic_count
end PowerfulEuclid.EqualityCase

