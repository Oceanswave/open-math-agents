import FareyInterpolation
namespace MinkowskiSeparation.Stern

theorem fib_product (n k : ℕ) :
    Nat.fib (n+2)*Nat.fib (k+2) ≤ Nat.fib (n+k+3) := by
  have e:=Nat.fib_add (n+1) (k+1)
  rw [show n+1+(k+1)+1=n+k+3 by omega] at e
  change Nat.fib (n+k+3)=_+Nat.fib (n+2)*Nat.fib (k+2) at e
  omega

theorem fib_seven (m : ℕ) (hm : 3 ≤ m) : Nat.fib (m+7) ≤ 30*Nat.fib m := by
  induction m using Nat.strong_induction_on with
  | h m ih=>
    by_cases small:m≤4
    · interval_cases m <;> decide
    · obtain ⟨r,e⟩ : ∃ r,m=r+2:=⟨m-2,by omega⟩
      subst m
      have a:=ih r (by omega) (by omega)
      have b:=ih (r+1) (by omega) (by omega)
      rw [show r+2+7=(r+7)+2 by omega,Nat.fib_add_two (n:=r+7),Nat.fib_add_two (n:=r),
        show r+7+1=r+1+7 by omega]
      omega

theorem two_fifths_budget (n : ℕ) (late : 371 ≤ n) :
    (2*n+4)*Nat.fib (n+2*n/5+3)<2^n := by
  induction n using Nat.strong_induction_on with
  | h n ih=>
    by_cases small:n≤375
    · interval_cases n <;> decide +kernel
    · let m:=n-5
      have eq:n=m+5:=by dsimp[m];omega
      have cap:=ih m (by omega) (by omega)
      have idx:(m+5)+2*(m+5)/5+3=(m+2*m/5+3)+7:=by omega
      have grow:=fib_seven (m+2*m/5+3) (by omega)
      have units:(2*(m+5)+4)*30 ≤ 32*(2*m+4):=by omega
      rw [eq,idx,pow_add]
      calc (2*(m+5)+4)*Nat.fib (m+2*m/5+3+7)
           ≤ (2*(m+5)+4)*(30*Nat.fib (m+2*m/5+3)):=Nat.mul_le_mul_left _ grow
           _ ≤ 32*((2*m+4)*Nat.fib (m+2*m/5+3)):=by
             simpa only [←Nat.mul_assoc] using Nat.mul_le_mul_right (Nat.fib (m+2*m/5+3)) units
           _ < 2^m*2^5:=by simpa only [show (2:ℕ)^5=32 by decide,Nat.mul_comm 32] using Nat.mul_lt_mul_of_pos_left cap (by decide : 0<32)

theorem two_fifths_grid (n : ℕ) (late : 6 ≤ n) : Nat.fib (n+2*n/5+2)<2^n := by
  induction n using Nat.strong_induction_on with
  | h n ih=>
    by_cases small:n≤10
    · interval_cases n <;> decide +kernel
    · let m:=n-5
      have eq:n=m+5:=by dsimp[m];omega
      have cap:=ih m (by omega) (by omega)
      have idx:(m+5)+2*(m+5)/5+2=(m+2*m/5+2)+7:=by omega
      have grow:=fib_seven (m+2*m/5+2) (by omega)
      rw [eq,idx,pow_add]
      have le:30*Nat.fib (m+2*m/5+2) ≤ 32*Nat.fib (m+2*m/5+2):=by omega
      exact (grow.trans le).trans_lt (by simpa only [show (2:ℕ)^5=32 by decide,Nat.mul_comm 32] using Nat.mul_lt_mul_of_pos_left cap (by decide : 0<32))

#print axioms fib_product
#print axioms two_fifths_budget
end MinkowskiSeparation.Stern

