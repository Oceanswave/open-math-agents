import OMAReductions.R_oeis_a048820_R1_H3_R14
/-! For the specified signed path, each six-bit block has integer score given by its unimodular matrix. The first child asks whether the running sum always stays at least 48m minus 4,400. The finite anchor and the matrix bound have independent proofs. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R14_H1_R1
def H1 : Prop := ∀ S:ℕ→(ℤ×ℤ×ℤ×ℤ),∀ A:ℕ→ℕ→(ℕ×ℕ×ℕ×ℕ),∀ w:ℕ→ℕ,S 0=(1237,697,607,302) →
    (∀ n:ℕ,let v:=S n
      S (n+1)=if (2*v.2.2.1-2*v.2.2.2+v.2.1-v.1) ≤ 0 then (v.1,v.1+v.2.1,2*v.2.2.1,-(2*v.2.2.1-2*v.2.2.2+v.2.1-v.1))
      else (v.1+v.2.1,v.2.1,(2*v.2.2.1-2*v.2.2.2+v.2.1-v.1),2*v.2.2.2)) →
    (∀ n:ℕ,A n 0=(1,0,0,1)) →
    (∀ n t:ℕ,let B:=A n t
      let v:=S (n+t)
      A n (t+1)=if (2*v.2.2.1-2*v.2.2.2+v.2.1-v.1) ≤ 0 then (B.1,B.2.1,B.1+B.2.2.1,B.2.1+B.2.2.2)
        else (B.1+B.2.2.1,B.2.1+B.2.2.2,B.2.2.1,B.2.2.2)) →
    w 0=0 → (∀ m:ℕ,let B:=A (4096+6*m) 6
      w (m+1)=w m+Nat.log 2 ((4*B.2.1*B.2.2.1+1)^8)) →
    ∀ m:ℕ,48*m ≤ 4400+w m
def H2 : Prop := ∀ S:ℕ→(ℤ×ℤ×ℤ×ℤ),S 0=(1237,697,607,302) → (∀ n:ℕ,let v:=S n
      S (n+1)=if (2*v.2.2.1-2*v.2.2.2+v.2.1-v.1) ≤ 0 then (v.1,v.1+v.2.1,2*v.2.2.1,-(2*v.2.2.1-2*v.2.2.2+v.2.1-v.1))
      else (v.1+v.2.1,v.2.1,(2*v.2.2.1-2*v.2.2.2+v.2.1-v.1),2*v.2.2.2)) → 6*2^(4112+555) < ((S (4096)).1*(S (4096)).2.1).toNat
def H3 : Prop := ∀ S:ℕ→(ℤ×ℤ×ℤ×ℤ),∀ A:ℕ→ℕ→(ℕ×ℕ×ℕ×ℕ),∀ w:ℕ→ℕ,S 0=(1237,697,607,302) →
    (∀ n:ℕ,let v:=S n
      S (n+1)=if (2*v.2.2.1-2*v.2.2.2+v.2.1-v.1) ≤ 0 then (v.1,v.1+v.2.1,2*v.2.2.1,-(2*v.2.2.1-2*v.2.2.2+v.2.1-v.1))
      else (v.1+v.2.1,v.2.1,(2*v.2.2.1-2*v.2.2.2+v.2.1-v.1),2*v.2.2.2)) →
    (∀ n:ℕ,A n 0=(1,0,0,1)) →
    (∀ n t:ℕ,let B:=A n t
      let v:=S (n+t)
      A n (t+1)=if (2*v.2.2.1-2*v.2.2.2+v.2.1-v.1) ≤ 0 then (B.1,B.2.1,B.1+B.2.2.1,B.2.1+B.2.2.2)
        else (B.1+B.2.2.1,B.2.1+B.2.2.2,B.2.2.1,B.2.2.2)) →
    w 0=0 → (∀ m:ℕ,let B:=A (4096+6*m) 6
      w (m+1)=w m+Nat.log 2 ((4*B.2.1*B.2.2.1+1)^8)) →
    ∀ m r:ℕ,r < 6 → 2^(w m)*((S (4096)).1*(S (4096)).2.1).toNat^8 ≤ ((S (4096+6*m+r)).1*(S (4096+6*m+r)).2.1).toNat^8
private theorem score_margin {N B C S P Q:ℕ} (exp_bound:N*8 ≤ (B+C)*8+S)
    (base:6*2^(B+C) < P) (grow:2^S*P^8 ≤ Q^8):6*2^N < Q:=by
  have val:(6*2^N)^8 < Q^8:=calc
    (6*2^N)^8=6^8*2^(N*8):=by rw [mul_pow,pow_mul]
    _ ≤ 6^8*2^((B+C)*8+S):=Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) exp_bound)
    _ = 2^S*(6*2^(B+C))^8:=by rw [pow_add,mul_pow,pow_mul];ring
    _ < 2^S*P^8:=Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left base (by decide)) (by positivity)
    _ ≤ _:=grow
  by_contra! bad
  exact (not_lt_of_ge (Nat.pow_le_pow_left bad 8)) val

private theorem combine (P:ℕ→ℤ) (score:ℕ→ℕ) (good:∀ m,48*m ≤ 4400+score m)
    (base:6*2^(4112+555) < (P 4096).toNat)
    (grow:∀ m r:ℕ,r < 6 → 2^(score m)*(P 4096).toNat^8 ≤ (P (4096+6*m+r)).toNat^8)
    (n:ℕ) (large:4096 ≤ n):6*(2:ℤ)^(16+n) < P n:=by
  let m:=(n-4096)/6
  let r:=(n-4096)%6
  have parts:n=4096+6*m+r:=by dsimp [m,r];omega
  have rem:r < 6:=by dsimp [r];omega
  have exp:(16+n)*8 ≤ (4112+555)*8+score m:=by have:=good m;omega
  have step:=grow m r rem
  rw [←parts] at step
  have b:=score_margin exp base step
  have pass:((6*2^(16+n):ℕ):ℤ) < P n:=by omega
  exact_mod_cast pass
set_option maxRecDepth 100000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a048820_R1_H3_R14.H1:=by
  let G:ℤ×ℤ×ℤ×ℤ→ℤ:=fun v=>2*v.2.2.1-2*v.2.2.2+v.2.1-v.1
  let L:ℤ×ℤ×ℤ×ℤ→ℤ×ℤ×ℤ×ℤ:=fun v=> (v.1,v.1+v.2.1,2*v.2.2.1,-G v)
  let R:ℤ×ℤ×ℤ×ℤ→ℤ×ℤ×ℤ×ℤ:=fun v=> (v.1+v.2.1,v.2.1,G v,2*v.2.2.2)
  let next:=fun v=>if G v ≤ 0 then L v else R v
  let state:ℕ→ℤ×ℤ×ℤ×ℤ:=Nat.rec (1237,697,607,302) (fun _ v=>next v)
  let block:ℕ→ℕ→ℕ×ℕ×ℕ×ℕ:=fun n=>Nat.rec (1,0,0,1) (fun t A=>
    if G (state (n+t)) ≤ 0 then (A.1,A.2.1,A.1+A.2.2.1,A.2.1+A.2.2.2)
    else (A.1+A.2.2.1,A.2.1+A.2.2.2,A.2.2.1,A.2.2.2))
  let score:ℕ→ℕ:=Nat.rec 0 (fun m s=>let A:=block (4096+6*m) 6
    s+Nat.log 2 ((4*A.2.1*A.2.2.1+1)^8))
  let P:ℕ→ℤ:=fun n=>(state n).1*(state n).2.1
  intro good base grow
  change ∀ n:ℕ,4096 ≤ n → 6*(2:ℤ)^(16+n) < P n
  have seed_:state 0=(1237,697,607,302):=rfl
  have rec_ (n:ℕ):state (n+1)=next (state n):=rfl
  have id_ (n:ℕ):block n 0=(1,0,0,1):=rfl
  have move_ (n t:ℕ):let B:=block n t
      block n (t+1)=if G (state (n+t)) ≤ 0 then (B.1,B.2.1,B.1+B.2.2.1,B.2.1+B.2.2.2)
      else (B.1+B.2.2.1,B.2.1+B.2.2.2,B.2.2.1,B.2.2.2):=rfl
  have count_ (m:ℕ):let B:=block (4096+6*m) 6
      score (m+1)=score m+Nat.log 2 ((4*B.2.1*B.2.2.1+1)^8):=rfl
  exact combine P score (good state block score seed_ rec_ id_ move_ rfl count_)
    (base state seed_ rec_) (grow state block score seed_ rec_ id_ move_ rfl count_)
end OMA.R_oeis_a048820_R1_H3_R14_H1_R1
