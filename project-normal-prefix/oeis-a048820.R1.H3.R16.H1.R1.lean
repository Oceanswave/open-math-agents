import OMAReductions.R_oeis_a048820_R1_H3_R16
/-! At each finite level, keep overlapping Stern–Brocot and dyadic cells and discard prefixes that place an exponent-two fixed point too close to a dyadic rational. Every remaining test is on integers. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R16_H1_R1
open OMA.S_oeis_a048820 Set
def H1 : Prop := let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  let clean:=fun (n i:ℕ)=> i<2^n ∧ 5*2^n≤12*(i+1) ∧ 7*i≤3*2^n ∧
    (V n i).1*2^n≤(i+1)*(V n i).2 ∧ i*(V n (i+1)).2≤(V n (i+1)).1*2^n ∧
    ∀ a:Fin (n+1),3*a.val+4≤n → let v:=i/2^(n-(3*a.val+4));let u:=i/2^(n-a.val); 2^(2*a.val+4)*u<v ∧ v+1<2^(2*a.val+4)*(u+1)
  ∀ h:ℕ,∃ n:ℕ,h≤n ∧ ∀ i j:ℕ,clean n i → clean n j → i/2^(n-h)=j/2^(n-h)

def H2 : Prop := let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  let clean:=fun (n i:ℕ)=> i<2^n ∧ 5*2^n≤12*(i+1) ∧ 7*i≤3*2^n ∧
    (V n i).1*2^n≤(i+1)*(V n i).2 ∧ i*(V n (i+1)).2≤(V n (i+1)).1*2^n ∧
    ∀ a:Fin (n+1),3*a.val+4≤n → let v:=i/2^(n-(3*a.val+4));let u:=i/2^(n-a.val); 2^(2*a.val+4)*u<v ∧ v+1<2^(2*a.val+4)*(u+1)
  let two:ℝ→Prop:=fun x=>∀ ε:ℝ,0<ε → ∃ Q:ℕ,∀ r:ℚ,Q≤r.den → 1/(r.den:ℝ)^(2+ε)≤|x-(r:ℝ)|
  ∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∀ x∈Ioo (5/12:ℝ) (3/7), f x=x → two x → ∀ n:ℕ,∃ i:ℕ,
    clean n i ∧ ∀ h≤n,i/2^(n-h)=⌊(2:ℝ)^h*x⌋₊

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

theorem main : H1 → H2 → OMA.R_oeis_a048820_R1_H3_R16.H1:=by
  intro test locate f hf l hl u hu fl fu tl tu
  apply same_point (by linarith [hl.1]) (by linarith [hu.1])
  intro h
  obtain ⟨n,hn,agree⟩:=test h
  obtain ⟨i,pi,ai⟩:=locate f hf l hl fl tl n
  obtain ⟨j,pj,aj⟩:=locate f hf u hu fu tu n
  exact (ai h hn).symm.trans ((agree i j pi pj).trans (aj h hn))
end OMA.R_oeis_a048820_R1_H3_R16_H1_R1
