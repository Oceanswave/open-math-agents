import OrbitDenominators
namespace MinkowskiLocalSlopes.Mesh.Orbit

theorem fib_code (p q : ℕ) (fit : p≤q) (cop : p.Coprime (q-p)) :
    let t:=(question p q).2
    p≤Nat.fib (t+1) ∧ q-p≤Nat.fib (t+1) ∧ q≤Nat.fib (t+2) := by
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih=>
    rw [question.eq_def p q]
    split
    · rename_i z
      subst p
      have eq : q=1 := by simpa using cop
      subst q
      decide
    split
    · rename_i ge
      have eq : p=q := by omega
      subst p
      have eq : q=1 := by simpa using cop
      subst q
      decide
    split
    · rename_i low
      have c := (Nat.coprime_sub_self_right (show p≤q-p by omega)).mpr cop
      obtain ⟨a,b,ab⟩:=ih (q-p) (by omega) p (by omega) c
      let t:=(question p (q-p)).2
      change p≤Nat.fib (t+2) ∧ q-p≤Nat.fib (t+2) ∧ q≤Nat.fib (t+3)
      have up : Nat.fib (t+1)≤Nat.fib (t+2) := Nat.fib_le_fib_succ (n:=t+1)
      have recur : Nat.fib (t+3)=Nat.fib (t+1)+Nat.fib (t+2) := Nat.fib_add_two (n:=t+1)
      change p≤Nat.fib (t+1) at a
      change q-p≤Nat.fib (t+2) at ab
      omega
    · rename_i high
      have c := (Nat.coprime_sub_self_left (show q-p≤p by omega)).mpr cop
      have h1 : 2*p-q=p-(q-p) := by omega
      have h2 : p-(2*p-q)=q-p := by omega
      have c' : (2*p-q).Coprime (p-(2*p-q)) := by rwa [h2,h1]
      obtain ⟨a,b,ab⟩:=ih p (by omega) (2*p-q) (by omega) c'
      let t:=(question (2*p-q) p).2
      change p≤Nat.fib (t+2) ∧ q-p≤Nat.fib (t+2) ∧ q≤Nat.fib (t+3)
      have up : Nat.fib (t+1)≤Nat.fib (t+2) := Nat.fib_le_fib_succ (n:=t+1)
      have recur : Nat.fib (t+3)=Nat.fib (t+1)+Nat.fib (t+2) := Nat.fib_add_two (n:=t+1)
      change p-(2*p-q)≤Nat.fib (t+1) at b
      change p≤Nat.fib (t+2) at ab
      omega

private theorem fib_shift (n : ℕ) : Nat.fib (n+13)≤128*Nat.fib (n+3) ∧ Nat.fib (n+14)≤128*Nat.fib (n+4) := by
  induction n with
  | zero=>decide
  | succ n ih=>
    obtain ⟨a,b⟩:=ih
    exact ⟨b,by change Nat.fib (n+13+2)≤128*Nat.fib (n+3+2);rw [Nat.fib_add_two (n:=n+13),Nat.fib_add_two (n:=n+3)];change Nat.fib (n+13)+Nat.fib (n+14)≤128*(Nat.fib (n+3)+Nat.fib (n+4));omega⟩

private theorem fib_rate (t : ℕ) : Nat.fib (t+2)^10≤2^(7*t+3) := by
  induction t using Nat.strong_induction_on with
  | h t ih=>
    by_cases small : t≤10
    · interval_cases t <;> decide
    let d:=t-10
    have hd : 1≤d := by dsimp [d];omega
    have hdt : t=d+10 := by dsimp [d];omega
    have prev:=ih d (by omega)
    have step:= (fib_shift (d-1)).1
    rw [show d-1+13=t+2 by omega,show d-1+3=d+2 by omega] at step
    calc
      Nat.fib (t+2)^10 ≤ (128*Nat.fib (d+2))^10 := Nat.pow_le_pow_left step _
      _ = 2^70*Nat.fib (d+2)^10 := by rw [mul_pow];rfl
      _ ≤ 2^70*2^(7*d+3) := Nat.mul_le_mul_left _ prev
      _ = 2^(7*t+3) := by rw [←pow_add];congr 1;omega

theorem dyadic_rate {k m : ℕ} (odd : k%2=1) (fit : k≤2^m) :
    10*m≤7*(nextDyad (k,m)).2+3 := by
  have cop : k.Coprime (2^m) := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr odd)).symm.pow_right m
  have ci := (Nat.coprime_sub_self_right fit).mpr cop
  have b := (fib_code k (2^m) fit ci).2.2
  have g:= (Nat.pow_le_pow_left b 10).trans (fib_rate _)
  rw [←pow_mul] at g
  have res:=(Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp g
  change 10*m≤7*(question k (2^m)).2+3
  omega

theorem orbit_rate {k m : ℕ} (odd : k%2=1) (kp : 0<k) (fit : k<2^m) (two : 2 ≤ m) (i : ℕ) :
    let v:=(nextDyad^[i]) (k,m)
    v.1%2=1 ∧ 0<v.1 ∧ v.1<2^v.2 ∧ 2≤v.2 ∧ 10^i*(m-1)≤7^i*(v.2-1) := by
  induction i with
  | zero=>exact ⟨odd,kp,fit,two,by simp⟩
  | succ i ih=>
    let v:=(nextDyad^[i]) (k,m)
    obtain ⟨od,pos,small,high,bd⟩:=ih
    change v.1%2=1 at od
    change 0<v.1 at pos
    change v.1<2^v.2 at small
    change 2≤v.2 at high
    change 10^i*(m-1)≤7^i*(v.2-1) at bd
    have rate:=dyadic_rate (k:=v.1) (m:=v.2) od small.le
    obtain ⟨od',_,fit'⟩:=proper_code pos small
    rw [Function.iterate_succ_apply']
    change (nextDyad v).1%2=1 ∧ 0<(nextDyad v).1 ∧ (nextDyad v).1<2^(nextDyad v).2 ∧ 2≤(nextDyad v).2 ∧ _
    change (nextDyad v).1%2=1 at od'
    change 10*v.2≤7*(nextDyad v).2+3 at rate
    refine ⟨od',by omega,fit',by omega,?_⟩
    have g := Nat.mul_le_mul_left (7^i) (show 10*(v.2-1)≤7*((nextDyad v).2-1) by omega)
    have h := Nat.mul_le_mul_right 10 bd
    change 10^(i+1)*(m-1)≤7^(i+1)*((nextDyad v).2-1)
    rw [pow_succ,pow_succ]
    calc
      _ = 10^i*(m-1)*10 := by ring
      _ ≤ _ := h
      _ = 7^i*(10*(v.2-1)) := by ring
      _ ≤ _ := g
      _ = _ := by ring
end MinkowskiLocalSlopes.Mesh.Orbit

