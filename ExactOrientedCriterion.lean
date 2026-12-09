import OrientedProbeAudit
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Bisection Set

private theorem reciprocal_value {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (k:ℕ):
    f (1/((k:ℝ)+1))=1/(2:ℝ)^k:=by
  induction k with
  | zero=>simpa using hf.2.2.1
  | succ k ih=>
    have P:0<(k:ℝ)+1:=by positivity
    have I:1/((k:ℝ)+1)∈Icc (0:ℝ) 1:=⟨by positivity,(div_le_one P).mpr (by linarith only [Nat.cast_nonneg (α:=ℝ) k])⟩
    have A:=hf.2.2.2.2 _ I
    rw [ih] at A
    have E:(1/((k:ℝ)+1))/(1+1/((k:ℝ)+1))=1/(((k+1:ℕ):ℝ)+1):=by push_cast;field_simp <;> ring
    rw [E] at A
    simpa only [pow_succ,div_div] using A

def orientedHit (f:ℝ→ℝ) (b h:ℕ) (s:Bool) (v:ℝ):Prop:=
  inner b h ∧ 0<signedDisp b h s ∧ 0<v ∧ v≤1 ∧
  z b h s+mass b h*f (v/(1-v*θ b h s+v))<v

theorem reversal_reciprocal_witness {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (rev:reversedRow):
    ∃ b h k:ℕ,∃s:Bool,0<k ∧ orientedHit f b h s (1/(θ b h s+k)):=by
  obtain ⟨b,h,u,s,w,hit,_⟩:=first_fan rev
  let k:=u+1
  obtain ⟨sp,high⟩:=(edgeAt_iff w s k).mp hit
  let θ₀:=θ b h s
  have D:0<θ₀+k:=add_pos_of_pos_of_nonneg (theta_bounds b h s).1 (Nat.cast_nonneg _)
  have K:1≤(k:ℝ):=by exact_mod_cast Nat.succ_le_succ (Nat.zero_le u)
  let v:=1/(θ₀+k)
  have Y:0<θ₀:= (theta_bounds b h s).1
  have V:0<v:=one_div_pos.mpr D
  have N:neighborDisp b h s k<0:=by rw [neighbor_sign w];linarith only [high]
  have S:=mul_neg_of_pos_of_neg (sq_pos_of_pos (show 0<(den (level b+k) (neighborAt h s k):ℝ) by exact_mod_cast positive ..)) N
  rw [scaled w] at S
  have A: z b h s+mass b h/2^k<v:=by
    apply sub_neg.mp
    exact neg_of_mul_neg_right S (sq_nonneg _)
  have arg:v/(1-v*θ₀+v)=1/((k:ℝ)+1):=by
    dsimp only [v]
    field_simp
    <;> ring
  refine ⟨b,h,k,s,Nat.succ_pos _,w,sp,V,(div_le_one D).mpr (by linarith only [K,Y]),?_⟩
  change z b h s+mass b h*f (v/(1-v*θ₀+v))<v
  rw [arg,reciprocal_value hf,mul_one_div]
  exact A

theorem oriented_hit_nine {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {b h:ℕ} {s:Bool} {v:ℝ}
    (H:orientedHit f b h s v):hasNine f:=by
  obtain ⟨w,sp,V,U,G⟩:=H
  let n:=level b
  let j:=anchor h
  let p:=(vertex n j).1
  let q:=qden b h
  let r:ℝ:=(p:ℝ)/q
  have fit:j<2^n:=inner_fit w
  obtain ⟨l,rr⟩:=seed_point_values (b+1)
  have A:5/12<point n j:=l ▸ strict_point_order w.1 fit.le
  have B:point n j<3/7:=rr ▸ strict_point_order w.2 (seed_fits _)
  have win:r∈Ioo (5/12:ℝ) (3/7):=⟨A,B⟩
  have qp:0<(q:ℝ):=by exact_mod_cast positive n j
  have L:5*q<12*p:=by exact_mod_cast (by linarith only [(div_lt_div_iff₀ (by norm_num : (0:ℝ)<12) qp).mp win.1] : (5:ℝ)*q<12*p)
  have R:7*p<3*q:=by exact_mod_cast (by linarith only [(div_lt_div_iff₀ qp (by norm_num : (0:ℝ)<7)).mp win.2] : (7:ℝ)*p<3*q)
  have F:f r-r=disp n j:=by change f (point n j)-point n j=(j:ℝ)/2^n-point n j;rw [(mesh_value hf fit.le).2]
  have Z:signedDisp b h s=|f r-r|:=by
    rw [F]
    cases s
    · change -(disp n j)=|disp n j|
      exact (abs_of_neg (neg_pos.mp sp)).symm
    · exact (abs_of_pos sp).symm
  have T:(if r<f r then (den n (2*h+2):ℝ) else den n (2*h):ℝ)=(dden b h s:ℝ):=by
    cases s
    · have down: f r<r:=sub_neg.mp (F ▸ neg_pos.mp sp)
      rw [if_neg (not_lt_of_ge down.le)]
      rfl
    · have up:r<f r:=sub_pos.mp (F ▸ sp)
      rw [if_pos up]
      rfl
  have sz:2*h+2≤2^n:=by change 2*h+1<2^n at fit;omega
  apply oriented_barrier hf sz (p:=p) (q:=q) rfl rfl (neighbor_bound w false) (neighbor_bound w true) (by omega) win V U
  change (q:ℝ)^2*|f r-r|+(q^2/(2:ℝ)^n)*f (v/(1-v*(if r<f r then (den n (2*h+2):ℝ) else den n (2*h):ℝ)/q+v))<v
  rw [T,←Z,mul_div_assoc]
  exact G

theorem nine_iff_oriented_hit {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    hasNine f ↔ ∃ b h:ℕ,∃s:Bool,∃v:ℝ,orientedHit f b h s v:=by
  constructor
  · intro nine
    have rev:reversedRow:=by
      by_contra absent
      obtain ⟨fin,card⟩:=(five_iff_no_reversed_edge.mpr (fun n i e=>absent (integer_row_adjacent.mpr ⟨n,i,e⟩))) f hf
      obtain ⟨S,N,contained⟩:=nine
      have sub:(S:Set ℝ)⊆unitFixed f:=fun t h=>contained t h
      have ub:=Set.ncard_le_ncard sub fin
      rw [Set.ncard_coe_finset,N] at ub
      change (unitFixed f).ncard=5 at card
      omega
    obtain ⟨b,h,k,s,_,hit⟩:=reversal_reciprocal_witness hf rev
    exact ⟨b,h,s,_,hit⟩
  · rintro ⟨b,h,s,v,hit⟩
    exact oriented_hit_nine hf hit

#print axioms reversal_reciprocal_witness
#print axioms nine_iff_oriented_hit
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
