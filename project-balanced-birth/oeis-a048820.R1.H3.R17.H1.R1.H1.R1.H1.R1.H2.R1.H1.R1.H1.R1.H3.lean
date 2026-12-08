import OMAReductions.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
namespace BalanceRowVerification
def V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
theorem evenV (n t:ℕ):V (n+1) (2*t)=V n t:=by
  simp [V]
theorem oddV (n t:ℕ):V (n+1) (2*t+1)=((V n t).1+(V n (t+1)).1,(V n t).2+(V n (t+1)).2):=by
  have a:(2*t+1)%2=1:=by omega
  have b:(2*t+1)/2=t:=by omega
  simp [V,a,b]
theorem oriented (n j : ℕ) (lt : j<2^n) :
    (V n j).2*(V n (j+1)).1=(V n j).1*(V n (j+1)).2+1 := by
  induction n generalizing j with
  | zero=>have z : j=0 := by simpa using lt
          subst j;decide
  | succ n ih=>
    have bound : j/2<2^n := by rw [pow_succ] at lt;omega
    have det:=ih (j/2) bound
    rcases Nat.mod_two_eq_zero_or_one j with even|odd
    · have j0 : j=2*(j/2) := by omega
      have j1 : j+1=2*(j/2)+1 := by omega
      rw [(congrArg (V (n+1)) j1).trans (oddV n _),(congrArg (V (n+1)) j0).trans (evenV n _)]
      dsimp only;nlinarith only [det]
    · have j0 : j=2*(j/2)+1 := by omega
      have j1 : j+1=2*(j/2+1) := by omega
      rw [(congrArg (V (n+1)) j1).trans (evenV n _),(congrArg (V (n+1)) j0).trans (oddV n _)]
      dsimp only;nlinarith only [det]

end BalanceRowVerification
open BalanceRowVerification
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  change ∀ n t:ℕ,t<2^n → (V n t).2*(V n (t+1)).1=(V n t).1*(V n (t+1)).2+1 ∧ V (n+1) (2*t)=V n t ∧ V (n+1) (2*t+1)=((V n t).1+(V n (t+1)).1,(V n t).2+(V n (t+1)).2) ∧ V (n+1) (2*t+2)=V n (t+1)
  intro n t cap
  exact ⟨oriented n t cap,evenV n t,oddV n t,(by rw [show 2*t+2=2*(t+1) by omega,evenV])⟩
