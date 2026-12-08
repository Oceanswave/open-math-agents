import QuarticBoxDensity
namespace PowerfulEuclid.EqualityCase
open Finset

def primitivePositive (a b:ℕ):Prop:=(a+1).Coprime (b+1)
abbrev badBox (H:ℕ):=Census H (fun a b=>¬primitivePositive a b)
abbrev divisorBox (H:ℕ):=Σ d:Fin H,Fin (H/(d.val+2)) × Fin (H/(d.val+2))

private def multIndex {x d H:ℕ} (xp:0<x) (xh:x≤H) (dp:0<d) (dv:d∣x):Fin (H/d):=
  ⟨x/d-1,by
    have size:x/d≤H/d:=Nat.div_le_div_right xh
    have pos:0<x/d:=(Nat.div_pos (Nat.le_of_dvd xp dv) dp)
    omega⟩

private def divisorData {H:ℕ} (u:badBox H):divisorBox H:=by
  let x:=u.val.1.val+1
  let y:=u.val.2.val+1
  let d:=x.gcd y
  have xp:0<x:=Nat.succ_pos _
  have yp:0<y:=Nat.succ_pos _
  have xh:x≤H:=u.val.1.isLt
  have yh:y≤H:=u.val.2.isLt
  have dp:0<d:=Nat.gcd_pos_of_pos_left _ xp
  have ne:d≠1:=u.property
  have two:2≤d:=by omega
  have high:d≤H:=(Nat.le_of_dvd xp (Nat.gcd_dvd_left x y)).trans xh
  let i:Fin H:=⟨d-2,by omega⟩
  have eq:i.val+2=d:=by dsimp [i];omega
  refine ⟨i,multIndex xp xh (eq ▸ dp) (eq ▸ Nat.gcd_dvd_left x y),multIndex yp yh (eq ▸ dp) (eq ▸ Nat.gcd_dvd_right x y)⟩

private def decodeDiv {H:ℕ} (u:divisorBox H):ℕ×ℕ:=
  ((u.2.1.val+1)*(u.1.val+2),(u.2.2.val+1)*(u.1.val+2))

private theorem decode_divisor {H:ℕ} (u:badBox H):decodeDiv (divisorData u)=(u.val.1.val+1,u.val.2.val+1):=by
  let x:=u.val.1.val+1
  let y:=u.val.2.val+1
  let g:=x.gcd y
  have xp:0<x:=Nat.succ_pos _
  have yp:0<y:=Nat.succ_pos _
  have gp:0<g:=Nat.gcd_pos_of_pos_left _ xp
  have ne:g≠1:=u.property
  have ge:g-2+2=g:=by omega
  change ((x/(g-2+2)-1+1)*(g-2+2),(y/(g-2+2)-1+1)*(g-2+2))=(x,y)
  rw [ge]
  have dx:g∣x:=Nat.gcd_dvd_left _ _
  have dy:g∣y:=Nat.gcd_dvd_right _ _
  have px:=Nat.div_pos (Nat.le_of_dvd xp dx) gp
  have py:=Nat.div_pos (Nat.le_of_dvd yp dy) gp
  rw [show x/g-1+1=x/g by omega,show y/g-1+1=y/g by omega,Nat.div_mul_cancel dx,Nat.div_mul_cancel dy] 

theorem bad_box_count (H:ℕ):Nat.card (badBox H)≤∑ i∈Finset.range H,(H/(i+2))^2:=by
  have inj:Function.Injective (@divisorData H):=by
    intro u v eq
    have e:=congrArg (@decodeDiv H) eq
    rw [decode_divisor,decode_divisor] at e
    apply Subtype.ext;apply Prod.ext <;> apply Fin.ext
    · exact Nat.succ.inj (congrArg Prod.fst e)
    · exact Nat.succ.inj (congrArg Prod.snd e)
  have h:=Nat.card_le_card_of_injective (@divisorData H) inj
  rw [Nat.card_sigma] at h
  rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>(H/(i+2))^2) H]
  simpa only [Nat.card_prod,Nat.card_fin,←sq] using h

theorem reciprocal_square_bound (n:ℕ):∑i∈Finset.range (n+1),(1:ℝ)/(i+2)^2 ≤ 3/4-1/((n:ℝ)+2):=by
  induction n with
  | zero=>norm_num
  | succ n ih=>
    rw [sum_range_succ]
    push_cast
    have p:0<(n:ℝ)+2:=by positivity
    have q:0<(n:ℝ)+1+2:=by positivity
    have step:1/((n:ℝ)+1+2)^2≤1/((n:ℝ)+2)-1/((n:ℝ)+1+2):=by
      field_simp <;> nlinarith only [p,q]
    linarith only [ih,step]

theorem primitive_box_lower (H:ℕ):(H:ℝ)^2≤4*(Nat.card (Census H primitivePositive):ℝ):=by
  classical
  let P:=fun z:Fin H × Fin H=>primitivePositive z.1.val z.2.val
  have split:=Nat.card_congr (Equiv.sumCompl P)
  rw [Nat.card_sum,Nat.card_prod,Nat.card_fin] at split
  change Nat.card (Census H primitivePositive)+Nat.card (badBox H)=H*H at split
  have realSplit:(Nat.card (Census H primitivePositive):ℝ)+(Nat.card (badBox H):ℝ)=(H:ℝ)^2:=by exact_mod_cast (by simpa only [sq] using split)
  have whole:∑ i∈Finset.range H,(1:ℝ)/(i+2)^2≤3/4:=by
    cases H with
    | zero=>norm_num
    | succ n=>
      exact (reciprocal_square_bound n).trans (sub_le_self _ (by positivity))
  have bound: (Nat.card (badBox H):ℝ)≤∑ i∈Finset.range H,((H/(i+2):ℕ):ℝ)^2:=by exact_mod_cast bad_box_count H
  have upper: (∑ i∈Finset.range H,((H/(i+2):ℕ):ℝ)^2)≤(H:ℝ)^2*(∑ i∈Finset.range H,(1:ℝ)/(i+2)^2):=by
    rw [Finset.mul_sum];apply sum_le_sum
    intro i _
    have eq:((H/(i+2):ℕ):ℝ)*((i:ℝ)+2)≤H:=by exact_mod_cast Nat.div_mul_le_self H (i+2)
    have d:((H/(i+2):ℕ):ℝ)≤(H:ℝ)/(i+2):=(le_div_iff₀ (by positivity)).mpr eq
    exact (pow_le_pow_left₀ (by positivity) d 2).trans_eq (by rw [div_pow];ring)
  nlinarith only [bound,upper,mul_le_mul_of_nonneg_left whole (sq_nonneg (H:ℝ)),realSplit]

#print axioms bad_box_count
#print axioms primitive_box_lower
end PowerfulEuclid.EqualityCase

