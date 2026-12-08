import FareyInterpolation
namespace MinkowskiSeparation.Stern
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem keep_vertex (n i h : ℕ) : vertex (n+h) (2^h*i)=vertex n i := by
  induction h with
  | zero=>simp
  | succ h ih=>
    rw [show n+(h+1)=n+h+1 by omega,show 2^(h+1)*i=2*(2^h*i) by rw [pow_succ];ring,even_vertex,ih]

theorem det_antisymm (v w : Frac) : det v w= -det w v:=by unfold det;ring

theorem near_rank_determinant (n j h k P : ℕ) (jp : 0 < j) (js : j < 2^n)
    (lo : 2^k*(2^h*j) ≤ P+2^k) (hi : P ≤ 2^k*(2^h*j)+2^k) :
    |det (vertex n j) (vertex (n+h+k) P)| ≤ Nat.fib (k+2) := by
  let L:=2^h*j
  have lp:0 < L:=Nat.mul_pos (Nat.two_pow_pos _) jp
  have ls:L < 2^(n+h):=by rw [pow_add,mul_comm (2^n)];exact Nat.mul_lt_mul_of_pos_left js (Nat.two_pow_pos _)
  have keep:vertex (n+h) L=vertex n j:=keep_vertex n j h
  change 2^k*L ≤ P+2^k at lo
  change P ≤ 2^k*L+2^k at hi
  by_cases right:2^k*L≤P
  · let d:=P-2^k*L
    have e:2^k*L+d=P:=by dsimp[d];omega
    have ds:d≤2^k:=by dsimp[d];omega
    have val:=(basis_dets (n+h) L k d ls ds).1
    rw [keep,e] at val
    rw [val,abs_of_nonneg (by positivity)]
    exact_mod_cast (coefficient_bound k d ds).2
  · let l:=L-1
    have leq:l+1=L:=by dsimp[l];omega
    have base:2^k*L=2^k*l+2^k:=by rw [←leq,Nat.mul_add,Nat.mul_one]
    let d:=P-2^k*l
    have e:2^k*l+d=P:=by dsimp[d];omega
    have ds:d≤2^k:=by dsimp[d];omega
    have val:=(basis_dets (n+h) l k d (by omega) ds).2
    rw [leq,keep,e] at val
    rw [det_antisymm,abs_neg,val,abs_of_nonneg (by positivity)]
    exact_mod_cast (coefficient_bound k d ds).1

theorem coprime_vertex (n i : ℕ) (fit : i < 2^n) : (vertex n i).2.Coprime (vertex n i).1 := by
  let a:=(vertex n i).1
  let b:=(vertex n i).2
  let c:=(vertex n (i+1)).1
  let d:=(vertex n (i+1)).2
  let g:=b.gcd a
  have eq:b*c=a*d+1:=oriented n i fit
  have one:g ∣ 1:=(Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right b a) d)).mp
    (eq ▸ (dvd_mul_of_dvd_left (Nat.gcd_dvd_left b a) c))
  exact Nat.eq_one_of_dvd_one one

theorem exact_preimage_vertex {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {p q N J : ℕ} (qp : 0 < q) (fit : p ≤ q) (cop : q.Coprime p) (sz : J < 2^N)
    (val : f ((p:ℝ)/q)=(J:ℝ)/2^N) : vertex N J=(p,q) := by
  have qr : (0:ℝ) < q:=by exact_mod_cast qp
  have br : 0 < ((vertex N J).2:ℝ):=by exact_mod_cast positive N J
  have unit : (p:ℝ)/q∈Icc (0:ℝ) 1:=⟨by positivity,(div_le_one qr).mpr (by exact_mod_cast fit)⟩
  have e:=(div_eq_div_iff qr.ne' br.ne').mp (Orbit.dyadic_fiber hf unit N J val)
  have cross:p*(vertex N J).2=(vertex N J).1*q:=by exact_mod_cast e
  have bq : (vertex N J).2 ∣ q:=(coprime_vertex N J sz).dvd_of_dvd_mul_left
    (cross ▸ (dvd_mul_left _ _))
  have qb : q ∣ (vertex N J).2:=cop.dvd_of_dvd_mul_left (cross ▸ dvd_mul_left _ _)
  have same : (vertex N J).2=q:=Nat.dvd_antisymm bq qb
  rw [same] at cross
  exact Prod.ext ((Nat.mul_right_cancel qp cross).symm) same

#print axioms near_rank_determinant
#print axioms exact_preimage_vertex
end MinkowskiSeparation.Stern

