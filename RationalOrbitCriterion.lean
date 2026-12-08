import LiouvilleOrbitLimit
open private MinkowskiSeparation.Bisection.seed_open from FixedPointTangencies
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Filter Bisection
open scoped Topology

private theorem good_fraction {x:ℝ} (li:Liouville x) (win:x∈Ioo (5/12:ℝ) (3/7)):
    ∃ p q:ℕ,0 < p ∧ p < q ∧ p.Coprime q ∧ (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7) ∧ |x-(p:ℝ)/q|<1/(32*(q:ℝ)^3):=by
  let d:=min (x-5/12) (3/7-x)
  have dp:0 < d:=lt_min (sub_pos.mpr win.1) (sub_pos.mpr win.2)
  obtain ⟨N,rem⟩:=exists_nat_gt (1/d)
  obtain ⟨b,big,a,_,err⟩:=((eventually_gt_atTop (N+32)).and_frequently (li.frequently_exists_num 4)).exists
  have bp:0 < b:=by omega
  have br:0 < (b:ℝ):=by exact_mod_cast bp
  have b32:(32:ℝ) < b:=by exact_mod_cast (show 32 < b by omega)
  have inv:1/(b:ℝ) < d:=by
    apply (div_lt_iff₀ br).mpr
    have m:(N:ℝ)≤b:=by exact_mod_cast (show N≤b by omega)
    linarith only [(div_lt_iff₀ dp).mp rem,mul_le_mul_of_nonneg_right m dp.le,mul_comm d (b:ℝ)]
  have small:1/(b:ℝ)^4 < d:=(one_div_le_one_div_of_le br (by exact_mod_cast (Nat.le_self_pow (by decide : 4≠0) b))).trans_lt inv
  let r:=Rat.divInt a b
  have val:(r:ℝ)=(a:ℝ)/b:=by dsimp only [r];rw [Rat.cast_divInt];norm_cast
  rw [←val] at err
  have close:=abs_lt.mp (err.trans small)
  have inner:(r:ℝ)∈Ioo (5/12:ℝ) (3/7):=⟨by linarith only [close.2,min_le_left (x-5/12) (3/7-x)],by linarith only [close.1,min_le_right (x-5/12) (3/7-x)]⟩
  have rp:0 < r.num:=Rat.num_pos.mpr (by exact_mod_cast (show 0 < (r:ℝ) by linarith [inner.1]))
  have absCast (v:ℤ) (pos:0≤v):(v.natAbs:ℝ)=(v:ℝ):=by cases v <;> simp_all
  have rep:(r:ℝ)=(r.num.natAbs:ℝ)/r.den:=by rw [Rat.cast_def,absCast r.num rp.le]
  have den:r.den≤b:=by
    have z:((Rat.divInt a b).den:ℤ)≤(b:ℤ):=Int.le_of_dvd (by exact_mod_cast bp) (Rat.den_dvd ..)
    exact_mod_cast z
  have dpos:0 < (r.den:ℝ):=by exact_mod_cast r.den_pos
  have less:r.num.natAbs < r.den:=by
    have below:(r:ℝ) < 1:=by linarith [inner.2]
    rw [rep] at below
    exact_mod_cast (div_lt_one dpos).mp below
  refine ⟨r.num.natAbs,r.den,Int.natAbs_pos.mpr rp.ne',less,r.reduced,rep ▸ inner,?_⟩
  rw [←rep]
  apply err.trans_le (one_div_le_one_div_of_le (by positivity) ?_)
  have o:(r.den:ℝ)^3≤(b:ℝ)^3:=by exact_mod_cast Nat.pow_le_pow_left den 3
  rw [pow_succ]
  nlinarith only [mul_le_mul_of_nonneg_left o (by norm_num : (0:ℝ)≤32),mul_le_mul_of_nonneg_right b32.le (pow_nonneg br.le 3)]

theorem nearby_code_of_liouville {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (li:Liouville x):∃ p q:ℕ,0<p ∧ p<q ∧ p.Coprime q ∧ (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7) ∧
    |f ((p:ℝ)/q)-(p:ℝ)/q|<1/(8*(q:ℝ)^3) ∧ |x-(p:ℝ)/q|<1/(32*(q:ℝ)^3):=by
  have win:=MinkowskiSeparation.Bisection.seed_open (lower_seed hf half fx)
  obtain ⟨p,q,pp,pq,cop,inside,err⟩:=good_fraction li win
  let r:ℝ:=(p:ℝ)/q
  have qp:0 < q:=pp.trans pq
  have qr:0 < (q:ℝ):=by exact_mod_cast qp
  have q1:1≤(q:ℝ):=by exact_mod_cast qp
  obtain ⟨n,j,sz,birth,denom⟩:=reduced_birth pp pq cop
  obtain ⟨fit,ld,rd⟩:=birth_neighbors sz denom
  let t:=8*q
  have near:|x-point (n+1) (2*j+1)|<1/((q:ℝ)^2*(t+1)):=by
    rw [birth];apply err.trans_le (one_div_le_one_div_of_le (by positivity) ?_)
    dsimp only [t];push_cast
    nlinarith only [mul_le_mul_of_nonneg_right q1 (sq_nonneg (q:ℝ)),pow_pos qr 3]
  have flat:=flat_near_vertex hf fit denom ld rd (show x∈Icc (0:ℝ) 1 from ⟨half.1.le,by linarith [half.2]⟩) t near
  rw [fx,birth] at flat
  have big:32*q^3≤2^(n+1+t):=calc
    32*q^3 ≤ 2^5*(2^q)^3:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show q≤2^q from Nat.lt_two_pow_self.le) _)
    _ = 2^(5+q*3):=by rw [pow_add,pow_mul]
    _ ≤ 2^(n+1+t):=Nat.pow_le_pow_right (by decide) (by dsimp only [t];omega)
  have scale:(32:ℝ)*q^3≤2^(n+1+t):=by exact_mod_cast big
  have far:|x-f r|≤1/(32*(q:ℝ)^3):=by
    apply (le_div_iff₀ (by positivity)).mpr
    change (2:ℝ)^(n+1+t)*|x-f r|≤1 at flat
    nlinarith only [flat,mul_le_mul_of_nonneg_right scale (abs_nonneg (x-f r))]
  have tri:=abs_sub_le (f r) x r
  rw [abs_sub_comm (f r) x] at tri
  have eq:4*(1/(32*(q:ℝ)^3))=1/(8*(q:ℝ)^3):=by field_simp <;> norm_num
  refine ⟨p,q,pp,pq,cop,inside,?_,err⟩
  change |f r-r|<1/(8*(q:ℝ)^3)
  rw [←eq]
  linarith only [far,tri,err,show (0:ℝ) < 1/(32*(q:ℝ)^3) by positivity]

theorem nearby_step_of_liouville {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (li:Liouville x):∃ p q:ℕ,0<p ∧ p<q ∧ p.Coprime q ∧ (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7) ∧
    SmallStep f 0 ((p:ℝ)/q) ∧ |x-(p:ℝ)/q|<1/(32*(q:ℝ)^3):=by
  obtain ⟨p,q,pp,pq,cop,win,sm,err⟩:=nearby_code_of_liouville hf half fx li
  exact ⟨p,q,pp,pq,cop,win,⟨p,q,pp,pq,cop,rfl,sm⟩,err⟩

theorem exceptional_iff_rational {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    (∃ x∈Ioo (0:ℝ) (1/2),f x=x ∧ Liouville x) ↔ ∃ r∈Ioo (5/12:ℝ) (3/7),SmallStep f 0 r:=by
  constructor
  · rintro ⟨x,m,fx,li⟩
    obtain ⟨p,q,_,_,_,win,sm,_⟩:=nearby_step_of_liouville hf m fx li
    exact ⟨_,win,sm⟩
  · rintro ⟨r,m,sm⟩
    obtain ⟨x,mem,fx,li,_,_⟩:=exceptional_limit hf m sm
    exact ⟨x,mem,fx,li⟩

#print axioms exceptional_iff_rational
end MinkowskiSeparation.MixedGrowth

