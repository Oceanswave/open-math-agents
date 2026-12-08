import OMAReductions.R_oeis_a048820_R1_H3_R16_H1_R2
/-! Every prefix of either extremal fixed point satisfies an oriented denominator-product inequality. Its full dyadic cell must also escape the open exclusion interval about each tested rational. The remaining uniqueness test uses only integer arithmetic. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R1
open OMA.S_oeis_a048820 Set
def H1 : Prop := let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  let clean:=fun (n i:ℕ)=> i<2^n ∧ 5*2^n≤12*(i+1) ∧ 7*i≤3*2^n ∧
    (V n i).1*2^n≤(i+1)*(V n i).2 ∧ i*(V n (i+1)).2≤(V n (i+1)).1*2^n ∧
    ∀ a:Fin (n+1),3*a.val+4≤n → let v:=i/2^(n-(3*a.val+4));let u:=i/2^(n-a.val); 2^(2*a.val+4)*u<v ∧ v+1<2^(2*a.val+4)*(u+1)
  let depth:=fun q:ℕ=>Nat.find (show ∃d:ℕ,q≤Nat.fib (d+2) from ⟨q+5,(show q≤q+5+2 by omega).trans (Nat.le_fib_self (by omega))⟩)
  let age:=fun q:ℕ=>let m:=2*(Nat.log 2 q+1)-depth q;m+2*(Nat.log 2 (m+4)+1)+4
  let pass:=fun (v:Bool) (n i:ℕ)=>clean n i ∧
    (∀u:Fin (n+1),16≤u.val → let j:=i/2^(n-u.val);let a:=(V u.val j).2;let b:=(V u.val (j+1)).2
      2^u.val≤2*(if v then b else a)*(a+b)) ∧
    ∀q:Fin (n+1),∀p:Fin q.val,0<p.val → p.val.Coprime q.val → 5*q.val<12*p.val → 7*p.val<3*q.val →
      let M:=2^n; let k:=(age q.val+4)*q.val
      M+k*(i*q.val)≤k*(M*p.val) ∨ M+k*(M*p.val)≤k*((i+1)*q.val)
  ∀h:ℕ,∃n:ℕ,h≤n ∧ ∀i j:ℕ,i≤j → pass false n i → pass true n j → i/2^(n-h)=j/2^(n-h)

def H2 : Prop := let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  let clean:=fun (n i:ℕ)=> i<2^n ∧ 5*2^n≤12*(i+1) ∧ 7*i≤3*2^n ∧
    (V n i).1*2^n≤(i+1)*(V n i).2 ∧ i*(V n (i+1)).2≤(V n (i+1)).1*2^n ∧
    ∀ a:Fin (n+1),3*a.val+4≤n → let v:=i/2^(n-(3*a.val+4));let u:=i/2^(n-a.val); 2^(2*a.val+4)*u<v ∧ v+1<2^(2*a.val+4)*(u+1)
  let depth:=fun q:ℕ=>Nat.find (show ∃d:ℕ,q≤Nat.fib (d+2) from ⟨q+5,(show q≤q+5+2 by omega).trans (Nat.le_fib_self (by omega))⟩)
  let age:=fun q:ℕ=>let m:=2*(Nat.log 2 q+1)-depth q;m+2*(Nat.log 2 (m+4)+1)+4
  let pass:=fun (v:Bool) (n i:ℕ)=>clean n i ∧
    (∀u:Fin (n+1),16≤u.val → let j:=i/2^(n-u.val);let a:=(V u.val j).2;let b:=(V u.val (j+1)).2
      2^u.val≤2*(if v then b else a)*(a+b)) ∧
    ∀q:Fin (n+1),∀p:Fin q.val,0<p.val → p.val.Coprime q.val → 5*q.val<12*p.val → 7*p.val<3*q.val →
      let M:=2^n; let k:=(age q.val+4)*q.val
      M+k*(i*q.val)≤k*(M*p.val) ∨ M+k*(M*p.val)≤k*((i+1)*q.val)
  ∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∃ l u:ℝ,0≤l ∧ 0≤u ∧
    (∀x∈Icc (5/12:ℝ) (3/7),f x=x → l≤x ∧ x≤u) ∧
    ∀ n:ℕ,∃ i j:ℕ,i≤j ∧ pass false n i ∧ pass true n j ∧
      ∀h≤n,i/2^(n-h)=⌊(2:ℝ)^h*l⌋₊ ∧ j/2^(n-h)=⌊(2:ℝ)^h*u⌋₊

section Arithmetic
private theorem same_point {x y:ℝ} (xp:0≤x) (yp:0≤y) (same:∀ h,⌊(2:ℝ)^h*x⌋₊=⌊(2:ℝ)^h*y⌋₊):x=y:=by
  by_contra neq
  have dp:0 < |x-y|:=abs_pos.mpr (sub_ne_zero.mpr neq)
  obtain ⟨n,hn⟩:=exists_nat_gt (1/|x-y|)
  have growth:n<2^n:=Nat.lt_two_pow_self
  have far:1 < (2:ℝ)^n*|x-y|:=by
    have gr:(n:ℝ)<2^n:=by exact_mod_cast growth
    exact (div_lt_iff₀ dp).mp (hn.trans gr)
  have L:=Nat.floor_le (mul_nonneg (by positivity : 0≤(2:ℝ)^n) xp)
  have U:=Nat.lt_floor_add_one ((2:ℝ)^n*x)
  have A:=Nat.floor_le (mul_nonneg (by positivity : 0≤(2:ℝ)^n) yp)
  have B:=Nat.lt_floor_add_one ((2:ℝ)^n*y)
  rw [same n] at L U
  have bound:|(2:ℝ)^n*x-2^n*y|≤1:=abs_le.mpr ⟨by linarith only [L,B],by linarith only [U,A]⟩
  rw [←mul_sub,abs_mul,abs_of_pos (by positivity : 0<(2:ℝ)^n)] at bound
  exact (not_lt_of_ge bound) far

end Arithmetic
theorem main:H1 → H2 → OMA.R_oeis_a048820_R1_H3_R16_H1_R2.H1:=by
  intro agree cover f hf x hx y hy fx fy _ _
  obtain ⟨l,u,lp,up,bound,hit⟩:=cover f hf
  have eq:l=u:=by
    apply same_point lp up
    intro h
    obtain ⟨n,hn,test⟩:=agree h
    obtain ⟨i,j,ij,a,b,addr⟩:=hit n
    exact (addr h hn).1.symm.trans ((test i j ij a b).trans (addr h hn).2)
  obtain ⟨lx,xu⟩:=bound x ⟨hx.1.le,hx.2.le⟩ fx
  obtain ⟨ly,yu⟩:=bound y ⟨hy.1.le,hy.2.le⟩ fy
  linarith only [eq,lx,xu,ly,yu]
end OMA.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R1
