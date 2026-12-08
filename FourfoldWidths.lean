import CanonicalAreaCriterion
namespace MinkowskiSeparation.Bisection.Fourfold
open Set MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820

def compatible (n i:ℕ):Prop:=balanced n i ∧ den n i ≤ den n (i+2)+den n (i+1) ∧
  den n (i+2) ≤ den n i+den n (i+1)

theorem den_even (n i:ℕ):den (n+1) (2*i)=den n i:=by unfold den;rw [even_vertex]
theorem den_mid (n i:ℕ):den (n+1) (2*i+1)=den n i+den n (i+1):=by unfold den;rw [odd_vertex];rfl

theorem next_den (n i:ℕ):
    den (n+1) (2*i+1)=den n i+den n (i+1) ∧
    den (n+1) (2*i+1+1)=den n (i+1) ∧
    den (n+1) (2*i+1+2)=den n (i+1)+den n (i+2):=by
  refine ⟨den_mid n i,?_,?_⟩
  · rw [show 2*i+1+1=2*(i+1) by omega,den_even]
  · rw [show 2*i+1+2=2*(i+1)+1 by omega,den_mid]

theorem compatible_next {n i:ℕ} (c:compatible n i):compatible (n+1) (2*i+1):=by
  obtain ⟨l,m,r⟩:=next_den n i
  obtain ⟨ok,bl,br⟩:=c
  exact ⟨balanced_next ok,by rw [l,m,r];omega,by rw [l,m,r];omega⟩

theorem compatible_fresh (n i:ℕ):compatible (n+2) (2*(2*i)+1):=by
  obtain ⟨l,m,r⟩:=next_den (n+1) (2*i)
  have a:=den_even n i
  have b:=den_mid n i
  have d:den (n+1) (2*i+2)=den n (i+1):=by rw [show 2*i+2=2*(i+1) by omega,den_even]
  refine ⟨balanced_fresh n i,?_,?_⟩ <;> rw [l,m,r,a,b,d] <;> omega

private theorem product_width {B W D:ℝ} (bp:0<B) (wp:0<W) (dp:0<D) (bd:B ≤ D+W) (db:D ≤ B+W):
    1/((B+W)*W)+1/(W*(D+W)) ≤ 2*(1/(B*W)) ∧
    1/((B+W)*W)+1/(W*(D+W)) ≤ 2*(1/(W*D)):=by
  have h1:1/((B+W)*W) ≤ 1/(B*W):=one_div_le_one_div_of_le (mul_pos bp wp) (by nlinarith only [sq_nonneg W])
  have h2:1/(W*(D+W)) ≤ 1/(B*W):=one_div_le_one_div_of_le (mul_pos bp wp) (by nlinarith only [mul_le_mul_of_nonneg_right bd wp.le])
  have h3:1/((B+W)*W) ≤ 1/(W*D):=one_div_le_one_div_of_le (mul_pos wp dp) (by nlinarith only [mul_le_mul_of_nonneg_right db wp.le])
  have h4:1/(W*(D+W)) ≤ 1/(W*D):=one_div_le_one_div_of_le (mul_pos wp dp) (by nlinarith only [sq_nonneg W])
  constructor <;> linarith only [h1,h2,h3,h4]

theorem middle_width {n i:ℕ} (sz:i+1 < 2^n) (c:compatible n i):
    point (n+1) (2*i+3)-point (n+1) (2*i+1) ≤ 2*(point n (i+1)-point n i) ∧
    point (n+1) (2*i+3)-point (n+1) (2*i+1) ≤ 2*(point n (i+2)-point n (i+1)):=by
  have l:=width (n+1) (2*i+1) (by rw [pow_succ];omega)
  have r:=width (n+1) (2*i+2) (by rw [pow_succ];omega)
  have u:=width n i (by omega)
  have v:=width n (i+1) sz
  change point (n+1) (2*i+2)-point (n+1) (2*i+1)=1/((den (n+1) (2*i+1):ℝ)*den (n+1) (2*i+2)) at l
  change point (n+1) (2*i+3)-point (n+1) (2*i+2)=1/((den (n+1) (2*i+2):ℝ)*den (n+1) (2*i+3)) at r
  change point n (i+1)-point n i=1/((den n i:ℝ)*den n (i+1)) at u
  change point n (i+2)-point n (i+1)=1/((den n (i+1):ℝ)*den n (i+2)) at v
  obtain ⟨d1,d2,d3⟩:=next_den n i
  rw [d1,d2,Nat.cast_add] at l
  rw [d2,d3,Nat.cast_add] at r
  have ab:(den n i:ℝ) ≤ den n (i+2)+den n (i+1):=by exact_mod_cast c.2.1
  have ba:(den n (i+2):ℝ) ≤ den n i+den n (i+1):=by exact_mod_cast c.2.2
  have a:=product_width (by exact_mod_cast positive n i) (by exact_mod_cast positive n (i+1)) (by exact_mod_cast positive n (i+2)) ab ba
  rw [add_comm (den n (i+1):ℝ) (den n (i+2):ℝ)] at r
  rw [u,v];constructor <;> linarith only [a.1,a.2,l,r]

#print axioms middle_width
end MinkowskiSeparation.Bisection.Fourfold
