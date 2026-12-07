import OMAReductions.R_oeis_a048820_R1_H3_R14_H1_R1
/-! Exact signed-state calculations and unimodular matrix bounds. Credit: @Oceanswave. -/
namespace CanonicalScoreAlgebra

abbrev State:=ℤ×ℤ×ℤ×ℤ
def test (v:State):ℤ:=2*v.2.2.1-2*v.2.2.2+v.2.1-v.1
def step (v:State):State:=if test v ≤ 0 then (v.1,v.1+v.2.1,2*v.2.2.1,-test v)
  else (v.1+v.2.1,v.2.1,test v,2*v.2.2.2)
def state:ℕ→State:=Nat.rec (1237,697,607,302) (fun _ v=>step v)
abbrev Mat:=ℕ×ℕ×ℕ×ℕ
def block (n:ℕ):ℕ→Mat
  | 0=>(1,0,0,1)
  | t+1=>let A:=block n t
         if test (state (n+t)) ≤ 0 then (A.1,A.2.1,A.1+A.2.2.1,A.2.1+A.2.2.2)
         else (A.1+A.2.2.1,A.2.1+A.2.2.2,A.2.2.1,A.2.2.2)
def score:ℕ→ℕ:=Nat.rec 0 (fun m s=>let A:=block (4096+6*m) 6
  s+Nat.log 2 ((4*A.2.1*A.2.2.1+1)^8))
def P (n:ℕ):ℕ:=((state n).1*(state n).2.1).toNat

private theorem positive (n:ℕ):0 < (state n).1 ∧ 0 < (state n).2.1:=by
  induction n with
  | zero=>decide
  | succ n ih=>change 0 < (step (state n)).1 ∧ 0 < (step (state n)).2.1
               unfold step;split <;> dsimp only <;> omega

private theorem product_form (n:ℕ):P n=(state n).1.toNat*(state n).2.1.toNat:=by
  obtain ⟨b,d⟩:=positive n
  unfold P
  exact Int.toNat_mul b.le d.le

private theorem monotone_area:Monotone P:=by
  apply monotone_nat_of_le_succ
  intro n
  obtain ⟨b,d⟩:=positive n
  apply Int.toNat_le_toNat
  change (state n).1*(state n).2.1 ≤ (step (state n)).1*(step (state n)).2.1
  unfold step;split <;> dsimp only <;> nlinarith only [sq_nonneg (state n).1,sq_nonneg (state n).2.1]

private theorem endpoint_pair (n t:ℕ):
    let A:=block n t
    let b:=(state n).1.toNat
    let d:=(state n).2.1.toNat
    (state (n+t)).1.toNat=A.1*b+A.2.1*d ∧
    (state (n+t)).2.1.toNat=A.2.2.1*b+A.2.2.2*d:=by
  induction t with
  | zero=>simp [block]
  | succ t ih=>
    obtain ⟨x,y⟩:=ih
    have b:0 ≤ (state (n+t)).1:=(positive _).1.le
    have d:0 ≤ (state (n+t)).2.1:=(positive _).2.le
    rw [show n+(t+1)=n+t+1 by omega]
    change (step (state (n+t))).1.toNat=_ ∧ (step (state (n+t))).2.1.toNat=_
    by_cases left:test (state (n+t)) ≤ 0
    · simp only [block,step,if_pos left,Int.toNat_add b d,x,y]
      constructor <;> first | trivial | ring
    · simp only [block,step,if_neg left,Int.toNat_add b d,x,y]
      constructor <;> first | trivial | ring

private theorem determinant (n t:ℕ):let A:=block n t
    A.1*A.2.2.2=A.2.1*A.2.2.1+1:=by
  induction t with
  | zero=>simp [block]
  | succ t ih=>dsimp only [block];split <;> dsimp only <;> nlinarith only [ih]

private theorem matrix_bound {a b c d x y:ℕ} (det:a*d=b*c+1):
    (4*b*c+1)*(x*y) ≤ (a*x+b*y)*(c*x+d*y):=by
  have aux:(b*c*x*y)^2 ≤ (a*c*x^2)*(b*d*y^2):=by
    calc
      _ = (b*c)*(b*c*x^2*y^2):=by ring
      _ ≤ (a*d)*(b*c*x^2*y^2):=Nat.mul_le_mul_right _ (by omega)
      _ = _:=by ring
  have z:=two_mul_le_add_of_sq_le_mul (Nat.zero_le (a*c*x^2)) (Nat.zero_le (b*d*y^2)) aux
  nlinarith only [z,congrArg (fun v=>v*(x*y)) det]

private theorem block_bound (n:ℕ):
    (4*(block n 6).2.1*(block n 6).2.2.1+1)*P n ≤ P (n+6):=by
  obtain ⟨x,y⟩:=endpoint_pair n 6
  rw [product_form,product_form,x,y]
  exact matrix_bound (determinant n 6)

set_option maxRecDepth 100000 in
theorem all_blocks (m r:ℕ):
    2^(score m)*(P 4096)^8 ≤ (P (4096+6*m+r))^8:=by
  have go (j:ℕ):2^(score j)*(P 4096)^8 ≤ (P (4096+6*j))^8:=by
    induction j with
    | zero=>simp [score]
    | succ j ih=>
      let g:=4*(block (4096+6*j) 6).2.1*(block (4096+6*j) 6).2.2.1+1
      have gp:0 < g:=by dsimp [g];omega
      have gg:2^(Nat.log 2 (g^8)) ≤ g^8:=Nat.pow_log_le_self _ (by positivity)
      have st:=Nat.pow_le_pow_left (block_bound (4096+6*j)) 8
      change 2^(score j+Nat.log 2 (g^8))*(P 4096)^8 ≤ _
      rw [pow_add,show 4096+6*(j+1)=4096+6*j+6 by omega]
      calc
        _ = 2^(Nat.log 2 (g^8))*(2^(score j)*(P 4096)^8):=by ring
        _ ≤ g^8*(P (4096+6*j))^8:=Nat.mul_le_mul gg ih
        _ = (g*P (4096+6*j))^8:=(Nat.mul_pow ..).symm
        _ ≤ _:=st
  exact (go m).trans (Nat.pow_le_pow_left (monotone_area (by omega)) 8)
private theorem state_eq {S:ℕ→State} (zero:S 0=(1237,697,607,302))
    (go:∀ n,S (n+1)=step (S n)):S=state:=by
  funext n;induction n with
  | zero=>exact zero
  | succ n ih=>rw [go,ih];rfl
private theorem block_eq {A:ℕ→ℕ→Mat} (id_:∀ n,A n 0=(1,0,0,1))
    (move_:∀ n t,let B:=A n t
      A n (t+1)=if test (state (n+t)) ≤ 0 then (B.1,B.2.1,B.1+B.2.2.1,B.2.1+B.2.2.2)
      else (B.1+B.2.2.1,B.2.1+B.2.2.2,B.2.2.1,B.2.2.2)):A=block:=by
  funext n t;induction t with
  | zero=>exact id_ n
  | succ t ih=>rw [move_,ih];rfl

private theorem score_eq {w:ℕ→ℕ} (id_:w 0=0)
    (go:∀ m,let B:=block (4096+6*m) 6
      w (m+1)=w m+Nat.log 2 ((4*B.2.1*B.2.2.1+1)^8)):w=score:=by
  funext m;induction m with
  | zero=>exact id_
  | succ m ih=>rw [go,ih];rfl

set_option maxRecDepth 100000 in
theorem blocks_check : OMA.R_oeis_a048820_R1_H3_R14_H1_R1.H3:=by
  intro S A w start update id_ move_ zero tick m r _
  have hs:S=state:=state_eq start update
  have ha:A=block:=block_eq id_ (by rw [←hs];exact move_)
  have hw:w=score:=score_eq zero (by rw [←ha];exact tick)
  have calc_:=all_blocks m r
  simp only [P] at calc_
  simpa only [hs,hw] using calc_
end CanonicalScoreAlgebra
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R14_H1_R1.H3:=CanonicalScoreAlgebra.blocks_check
