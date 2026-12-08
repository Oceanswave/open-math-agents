import MixedReturnSign
import SwapContextBlocks
namespace MinkowskiSeparation.ReturnGap

theorem square_skips_eight {t L:ℕ} (big:4≤L) (above:2^L+8≤t^2):2^L+9≤t^2:=by
  have pow:16∣(2:ℕ)^L:=pow_dvd_pow 2 big
  have squares:∀i:Fin 16,i.val^2%16≠8:=by decide
  have ne:t^2%16≠8:=by
    intro eq
    have mod:(t%16)^2%16=8:=by rwa [←Nat.pow_mod]
    exact squares ⟨t%16,Nat.mod_lt _ (by decide)⟩ mod
  have small:2^L%16=0:=Nat.mod_eq_zero_of_dvd pow
  omega

theorem buffered_direction {A B g:ℝ} {t L:ℕ} (a:3 ≤ A) (b:3 ≤ B) (large:max A B ≤ (t:ℝ))
    (big:6 ≤ L) (parity:t%2=1-L%2)
    (fricke:(A+1/A)^2+(B+1/B)^2+(t:ℝ)^2-(A+1/A)*(B+1/B)*t=5)
    (interval:g∈Set.Icc (A*B) (A*B+max (A/(A-1/A)) (B/(B-1/B))*((t:ℝ)-A*B-1/(A*B)))):
    (t^2<2^L ∧ g^2+1<(2:ℝ)^L) ∨ (2^L+9≤t^2 ∧ (2:ℝ)^L+1<g^2):=by
  let h:ℝ:=t-A*B-1/(A*B)
  obtain ⟨hp,eq⟩:=fricke_twist a b large fricke
  obtain ⟨_,hi,lo⟩:=four_rates a b hp eq
  have rearr:A*B+1/(A*B)+h=t:=by dsimp[h];ring
  change A*B+max _ _*h < A*B+1/(A*B)+h at hi
  change (A*B+1/(A*B)+h)^2<(A*B)^2+8 at lo
  rw [rearr] at hi lo
  have kp:0<A*B:=mul_pos (by linarith) (by linarith)
  have gp:=kp.trans_le interval.1
  rcases trace_gap t L big parity with below|above
  · have hq:(t:ℝ)^2+1≤(2:ℝ)^L:=by exact_mod_cast (show t^2+1≤2^L by omega)
    have sq:g^2<(t:ℝ)^2:=sq_lt_sq' (by have:=Nat.cast_nonneg (α:=ℝ) t;linarith) (interval.2.trans_lt hi)
    exact Or.inl ⟨below,by linarith⟩
  · have extra:=square_skips_eight (by omega) above
    have hq:(2:ℝ)^L+9≤(t:ℝ)^2:=by exact_mod_cast extra
    exact Or.inr ⟨extra,by linarith only [hq,lo,pow_le_pow_left₀ kp.le interval.1 2]⟩

theorem distortion_allowance (L j:ℕ) (size:L+2≤j):
    (2:ℝ)^L*(1+1/(4:ℝ)^j)^2<(2:ℝ)^L+1:=by
  let E:ℝ:=2^L
  let D:ℝ:=4^j
  have e:0<E:=by dsimp[E];positivity
  have d:0<D:=by dsimp[D];positivity
  have d1:1≤D:=one_le_pow₀ (by norm_num) 
  have bound:16*E≤D:=by
    calc
      16*E ≤ 16*(4:ℝ)^L:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)
      _ = (4:ℝ)^(L+2):=by rw [pow_add];ring
      _ ≤ D:=pow_le_pow_right₀ (by norm_num) size
  have h:0≤1/D:=by positivity
  have h1:1/D≤1:=(div_le_one d).mpr d1
  have tiny:3*E*(1/D)<1:=by
    rw [←mul_div_assoc, mul_one]
    apply (div_lt_one d).mpr
    linarith
  change E*(1+1/D)^2<E+1
  have sq:(1/D)^2≤1/D:=by nlinarith only [mul_nonneg h (sub_nonneg.mpr h1)]
  nlinarith only [mul_le_mul_of_nonneg_left sq e.le,tiny]

theorem distorted_gain_sign {g actual:ℝ} (gp:0≤g) (ap:0≤actual) (L j:ℕ) (size:L+2≤j)
    (upper:actual≤(1+1/(4:ℝ)^j)*g) (lower:g≤(1+1/(4:ℝ)^j)*actual):
    (g^2+1<(2:ℝ)^L → actual^2<(2:ℝ)^L) ∧ ((2:ℝ)^L+1<g^2 → (2:ℝ)^L<actual^2):=by
  let H:ℝ:=1+1/(4:ℝ)^j
  let E:ℝ:=2^L
  have bound:E*H^2<E+1:=distortion_allowance L j size
  have h1:1≤H:=by
    dsimp [H]
    have nn:0≤1/(4:ℝ)^j:=by positivity
    linarith only [nn]
  have h2:1≤H^2:=by nlinarith only [sq_nonneg (H-1),h1]
  have low:=pow_le_pow_left₀ gp lower 2
  have high:=pow_le_pow_left₀ ap upper 2
  change g^2≤(H*actual)^2 at low
  change actual^2≤(H*g)^2 at high
  rw [mul_pow] at low high
  change (g^2+1<E → actual^2<E) ∧ (E+1<g^2 → E<actual^2)
  constructor
  · intro lim
    have small:=mul_lt_mul_of_pos_left lim (show 0<H^2 by linarith)
    nlinarith only [small,bound,h2,high]
  · intro lim
    by_contra! opp
    nlinarith only [low,mul_le_mul_of_nonneg_left opp (sq_nonneg H),bound,lim]

#print axioms buffered_direction
#print axioms distortion_allowance
#print axioms distorted_gain_sign
end MinkowskiSeparation.ReturnGap

