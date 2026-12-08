import OMAReductions.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1
/-! Integer proof for the adjacent Farey reversal criterion. Credit: @Oceanswave. -/
namespace ReversedFareyArithmetic
abbrev Frac := ℕ×ℕ
def add (v w : Frac) : Frac := (v.1+w.1,v.2+w.2)
def vertex : ℕ→ℕ→Frac
  | 0,j=>if j=0 then (0,1) else (1,1)
  | n+1,j=>if j%2=0 then vertex n (j/2) else add (vertex n (j/2)) (vertex n (j/2+1))
theorem even_vertex (n j : ℕ) : vertex (n+1) (2*j)=vertex n j := by simp [vertex]
theorem odd_vertex (n j : ℕ) : vertex (n+1) (2*j+1)=add (vertex n j) (vertex n (j+1)) := by
  have div : (2*j+1)/2=j := by omega
  simp [vertex,div,Nat.add_mod]
theorem oriented (n j : ℕ) (lt : j<2^n) :
    (vertex n j).2*(vertex n (j+1)).1=(vertex n j).1*(vertex n (j+1)).2+1 := by
  induction n generalizing j with
  | zero=>have z : j=0 := by simpa using lt
          subst j;decide
  | succ n ih=>
    have bound : j/2<2^n := by rw [pow_succ] at lt;omega
    have det:=ih (j/2) bound
    rcases Nat.mod_two_eq_zero_or_one j with even|odd
    · have j0 : j=2*(j/2) := by omega
      have j1 : j+1=2*(j/2)+1 := by omega
      rw [(congrArg (vertex (n+1)) j1).trans (odd_vertex n _),(congrArg (vertex (n+1)) j0).trans (even_vertex n _)]
      simp only [add];nlinarith only [det]
    · have j0 : j=2*(j/2)+1 := by omega
      have j1 : j+1=2*(j/2+1) := by omega
      rw [(congrArg (vertex (n+1)) j1).trans (even_vertex n _),(congrArg (vertex (n+1)) j0).trans (odd_vertex n _)]
      simp only [add];nlinarith only [det]
def reversedEdge (n i:ℕ):Prop:=i < 2^n ∧
  5*(vertex n i).2 < 12*(vertex n i).1 ∧ 7*(vertex n (i+1)).1 < 3*(vertex n (i+1)).2 ∧
  2^n*(vertex n i).1 < i*(vertex n i).2 ∧ (i+1)*(vertex n (i+1)).2 < 2^n*(vertex n (i+1)).1
def BirthFloor : Prop := ∀ m j:ℕ,let n:=m+1;let i:=2*j+1;j < 2^m →
    5*2^n < 12*i → 7*i < 3*2^n → (2:ℤ)^n≤(2*(n:ℤ)+4)*(vertex n i).2*|(i:ℤ)*(vertex n i).2-(2:ℤ)^n*(vertex n i).1|

theorem vertex_floor (h:BirthFloor) (n i:ℕ) (fit:i≤2^n)
    (lo:5*2^n < 12*i) (hi:7*i < 3*2^n) :
    (2:ℤ)^n≤(2*(n:ℤ)+4)*(vertex n i).2*|(i:ℤ)*(vertex n i).2-(2:ℤ)^n*(vertex n i).1| := by
  induction n generalizing i with
  | zero => norm_num at lo hi fit;omega
  | succ n ih =>
    rcases Nat.mod_two_eq_zero_or_one i with a|a
    · obtain ⟨j,rfl⟩:∃ j,i=2*j:=⟨i/2,by omega⟩
      rw [pow_succ] at lo hi fit ⊢
      have old:=ih j (by omega) (by omega) (by omega)
      rw [even_vertex]
      push_cast
      rw [show 2*(j:ℤ)*(vertex n j).2-2^n*2*(vertex n j).1 =
        2*((j:ℤ)*(vertex n j).2-2^n*(vertex n j).1) by ring,abs_mul]
      have z:0≤((vertex n j).2:ℤ)*|(j:ℤ)*(vertex n j).2-2^n*(vertex n j).1|:=by positivity
      norm_num
      linarith only [old,z]
    · obtain ⟨j,rfl⟩:∃ j,i=2*j+1:=⟨i/2,by omega⟩
      exact h n j (by rw [pow_succ] at fit;omega) lo hi

theorem budget_from_births (floor_:BirthFloor) (n i:ℕ) (hit:reversedEdge n i) :
    let b:=(vertex n i).2;let d:=(vertex n (i+1)).2
    2^n*(b^2+d^2)+(2*n+4)*(b*d)^2≤(2*n+4)*b*d*2^n := by
  obtain ⟨fit,lo,hi,up,dn⟩:=hit
  let a:ℕ:=(vertex n i).1
  let b:ℕ:=(vertex n i).2
  let c:ℕ:=(vertex n (i+1)).1
  let d:ℕ:=(vertex n (i+1)).2
  let M:ℕ:=2^n
  change 5*b < 12*a at lo
  change 7*c < 3*d at hi
  change M*a < i*b at up
  change (i+1)*d < M*c at dn
  have mp:0 < M:=by dsimp [M];positivity
  have low:5*M < 12*i:=by
    by_contra! bad
    have z:=Nat.mul_le_mul_right b bad
    nlinarith only [z,Nat.mul_lt_mul_of_pos_left lo mp,Nat.mul_lt_mul_of_pos_left up (by decide : 0 < 12)]
  have high:7*(i+1) < 3*M:=by
    by_contra! bad
    have z:=Nat.mul_le_mul_right d bad
    nlinarith only [z,Nat.mul_lt_mul_of_pos_left hi mp,Nat.mul_lt_mul_of_pos_left dn (by decide : 0 < 7)]
  have l:=vertex_floor floor_ n i fit.le low (by omega : 7*i < 3*M)
  have r:=vertex_floor floor_ n (i+1) (by omega) (by omega : 5*M < 12*(i+1)) high
  let H:ℤ:=2*(n:ℤ)+4
  change (2:ℤ)^n≤H*(b:ℤ)*|(i:ℤ)*b-2^n*a| at l
  change (2:ℤ)^n≤H*(d:ℤ)*|((i+1:ℕ):ℤ)*d-2^n*c| at r
  have lu:(M:ℤ)*a < (i:ℤ)*b:=by exact_mod_cast up
  have rd:((i+1:ℕ):ℤ)*d < (M:ℤ)*c:=by exact_mod_cast dn
  have me:(M:ℤ)=(2:ℤ)^n:=by norm_num [M]
  rw [←me,abs_of_pos (sub_pos.mpr lu)] at l
  rw [←me,abs_of_neg (sub_neg.mpr rd)] at r
  have lt_:=mul_le_mul_of_nonneg_right l (sq_nonneg (d:ℤ))
  have rt_:=mul_le_mul_of_nonneg_right r (sq_nonneg (b:ℤ))
  have det:(b:ℤ)*c=(a:ℤ)*d+1:=by exact_mod_cast oriented n i fit
  have e:=congrArg (fun t:ℤ=>H*(b:ℤ)*(d:ℤ)*(M:ℤ)*t) det
  push_cast at rt_
  have total:(M:ℤ)*((b:ℤ)^2+(d:ℤ)^2)+H*((b:ℤ)*d)^2≤H*b*d*M:=by
    linarith only [lt_,rt_,e]
  dsimp only [H] at total
  change M*(b^2+d^2)+(2*n+4)*(b*d)^2≤(2*n+4)*b*d*M
  exact_mod_cast total


end ReversedFareyArithmetic
open ReversedFareyArithmetic
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1.H3 := by
  let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  have eq (n i:ℕ): V n i=ReversedFareyArithmetic.vertex n i:=by
    induction n generalizing i with
    | zero=>rfl
    | succ n ih=>
      change (if i%2=0 then V n (i/2) else ((V n (i/2)).1+(V n (i/2+1)).1,(V n (i/2)).2+(V n (i/2+1)).2))=_
      rw [ReversedFareyArithmetic.vertex.eq_2];simp only [ih,ReversedFareyArithmetic.add]
  change (∀ m j:ℕ,let n:=m+1;let i:=2*j+1;j<2^m → 5*2^n<12*i → 7*i<3*2^n → (2:ℤ)^n≤(2*(n:ℤ)+4)*(V n i).2*|(i:ℤ)*(V n i).2-(2:ℤ)^n*(V n i).1|) → ∀ n i:ℕ,(i < 2^n ∧ 5*(V n i).2 < 12*(V n i).1 ∧ 7*(V n (i+1)).1 < 3*(V n (i+1)).2 ∧ 2^n*(V n i).1 < i*(V n i).2 ∧ (i+1)*(V n (i+1)).2 < 2^n*(V n (i+1)).1) → (let b:=(V n i).2;let d:=(V n (i+1)).2;2^n*(b^2+d^2)+(2*n+4)*(b*d)^2≤(2*n+4)*b*d*2^n)
  simp only [eq]
  exact budget_from_births
