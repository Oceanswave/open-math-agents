import QuarticPrimitivePatterns
import PositiveCoprimeBoxes
namespace PowerfulEuclid.EqualityCase
open Finset

abbrev tailBox (B H:ℕ):=Census H (fun a b=>B < (a+1).gcd (b+1))
abbrev tailDivBox (B H:ℕ):=Σ d:Fin H,Fin (H/(d.val+(B+1))) × Fin (H/(d.val+(B+1)))

private def tailIndex {x d H:ℕ} (xp:0<x) (xh:x≤H) (dp:0<d) (dv:d∣x):Fin (H/d):=
  ⟨x/d-1,by
    have size:x/d≤H/d:=Nat.div_le_div_right xh
    have pos:0<x/d:=(Nat.div_pos (Nat.le_of_dvd xp dv) dp)
    omega⟩

private def tailDivData {B H:ℕ} (u:tailBox B H):tailDivBox B H:=by
  let x:=u.val.1.val+1
  let y:=u.val.2.val+1
  let d:=x.gcd y
  have xp:0<x:=Nat.succ_pos _
  have yp:0<y:=Nat.succ_pos _
  have xh:x≤H:=u.val.1.isLt
  have yh:y≤H:=u.val.2.isLt
  have dp:0<d:=Nat.gcd_pos_of_pos_left _ xp
  have two:B < d:=u.property
  have high:d≤H:=(Nat.le_of_dvd xp (Nat.gcd_dvd_left x y)).trans xh
  let i:Fin H:=⟨d-(B+1),by omega⟩
  have eq:i.val+(B+1)=d:=by dsimp [i];omega
  refine ⟨i,tailIndex xp xh (eq ▸ dp) (eq ▸ Nat.gcd_dvd_left x y),tailIndex yp yh (eq ▸ dp) (eq ▸ Nat.gcd_dvd_right x y)⟩

private def decodeTail {B H:ℕ} (u:tailDivBox B H):ℕ×ℕ:=
  ((u.2.1.val+1)*(u.1.val+(B+1)),(u.2.2.val+1)*(u.1.val+(B+1)))

private theorem decode_tail {B H:ℕ} (u:tailBox B H):decodeTail (tailDivData u)=(u.val.1.val+1,u.val.2.val+1):=by
  let x:=u.val.1.val+1
  let y:=u.val.2.val+1
  let g:=x.gcd y
  have xp:0<x:=Nat.succ_pos _
  have yp:0<y:=Nat.succ_pos _
  have gp:0<g:=Nat.gcd_pos_of_pos_left _ xp
  have low:B < g:=u.property
  have ge:g-(B+1)+(B+1)=g:=by omega
  change ((x/(g-(B+1)+(B+1))-1+1)*(g-(B+1)+(B+1)),(y/(g-(B+1)+(B+1))-1+1)*(g-(B+1)+(B+1)))=(x,y)
  rw [ge]
  have dx:g∣x:=Nat.gcd_dvd_left _ _
  have dy:g∣y:=Nat.gcd_dvd_right _ _
  have px:=Nat.div_pos (Nat.le_of_dvd xp dx) gp
  have py:=Nat.div_pos (Nat.le_of_dvd yp dy) gp
  rw [show x/g-1+1=x/g by omega,show y/g-1+1=y/g by omega,Nat.div_mul_cancel dx,Nat.div_mul_cancel dy] 

theorem tail_box_count (B H:ℕ):Nat.card (tailBox B H)≤∑ i∈Finset.range H,(H/(i+(B+1)))^2:=by
  have inj:Function.Injective (@tailDivData B H):=by
    intro u v eq
    have e:=congrArg (@decodeTail B H) eq
    rw [decode_tail,decode_tail] at e
    apply Subtype.ext;apply Prod.ext <;> apply Fin.ext
    · exact Nat.succ.inj (congrArg Prod.fst e)
    · exact Nat.succ.inj (congrArg Prod.snd e)
  have h:=Nat.card_le_card_of_injective (@tailDivData B H) inj
  rw [Nat.card_sigma] at h
  rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>(H/(i+(B+1)))^2) H]
  simpa only [Nat.card_prod,Nat.card_fin,←sq] using h

theorem shifted_square_bound (B H:ℕ) (pos:0<B):
    ∑i∈Finset.range H,(1:ℝ)/((i:ℝ)+(B+1))^2 ≤ 1/(B:ℝ)-1/((H:ℝ)+B):=by
  induction H with
  | zero=>simp
  | succ H ih=>
    rw [sum_range_succ]
    push_cast
    have bp:0<(B:ℝ):=by exact_mod_cast pos
    have d:0<(H:ℝ)+B:=by positivity
    have e:0<(H:ℝ)+B+1:=by positivity
    have step:1/((H:ℝ)+(B+1))^2≤1/((H:ℝ)+B)-1/((H:ℝ)+1+B):=by
      rw [←add_assoc,show (H:ℝ)+1+B=H+B+1 by ring]
      field_simp <;> nlinarith
    linarith only [ih,step]

theorem gcd_tail_uniform (B H:ℕ) (pos:0<B):
    (Nat.card (tailBox B H):ℝ)≤(H:ℝ)^2/(B:ℝ):=by
  have whole:∑i∈Finset.range H,(1:ℝ)/((i:ℝ)+(B+1))^2 ≤ 1/(B:ℝ):=
    (shifted_square_bound B H pos).trans (sub_le_self _ (by positivity))
  have bound:(Nat.card (tailBox B H):ℝ) ≤ ∑ i∈Finset.range H,((H/(i+(B+1)):ℕ):ℝ)^2:=by exact_mod_cast tail_box_count B H
  have up:(∑ i∈Finset.range H,((H/(i+(B+1)):ℕ):ℝ)^2)≤(H:ℝ)^2*(∑i∈Finset.range H,(1:ℝ)/((i:ℝ)+(B+1))^2):=by
    rw [Finset.mul_sum];apply sum_le_sum
    intro i _
    have eq:((H/(i+(B+1)):ℕ):ℝ)*((i:ℝ)+(B+1))≤H:=by exact_mod_cast Nat.div_mul_le_self H (i+(B+1))
    have d:((H/(i+(B+1)):ℕ):ℝ)≤(H:ℝ)/((i:ℝ)+(B+1)):=(le_div_iff₀ (by positivity)).mpr eq
    exact (pow_le_pow_left₀ (by positivity) d 2).trans_eq (by rw [div_pow];ring)
  exact (bound.trans (up.trans (mul_le_mul_of_nonneg_left whole (sq_nonneg _)))).trans_eq (by ring)

theorem large_gcd_of_sieved {x y B:ℕ} (positive:0<x) (bad:¬x.Coprime y) (clean:∀p:ℕ,p.Prime → p≤B → primitiveAt p x y):
    B < x.gcd y:=by
  by_contra! small
  obtain ⟨p,hp,dv⟩:=Nat.exists_prime_and_dvd (show x.gcd y≠1 from bad)
  exact clean p hp ((Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ positive) dv).trans small)
    ⟨dv.trans (Nat.gcd_dvd_left _ _),dv.trans (Nat.gcd_dvd_right _ _)⟩

#print axioms gcd_tail_uniform
#print axioms large_gcd_of_sieved
end PowerfulEuclid.EqualityCase
