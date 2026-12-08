import EighthRationalWitness
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh

def floorBound (c:ℝ):Prop:=∀k j:ℕ,13*2^k≤j → j≤14*2^k →
    c≤(den (5+k) j:ℝ)^2*|disp (5+k) j|

noncomputable def fanError (θ z M:ℝ) (t:ℕ):ℝ:=(θ+t)^2*(z+M/2^t)-(θ+t)

theorem fan_error_eq {b h:ℕ} (w:inner b h) (s:Bool) (t:ℕ):
    fanError (θ b h s) (z b h s) (mass b h) t=
    (den (level b+t) (neighborAt h s t):ℝ)^2*neighborDisp b h s t:=by
  rw [scaled w]
  have up:0<θ b h s+t:=add_pos_of_pos_of_nonneg (theta_bounds b h s).1 (Nat.cast_nonneg t)
  unfold fanError;field_simp [up.ne'] <;> ring

theorem fan_error_floor {c:ℝ} (all_:floorBound c) {b h:ℕ} (w:inner b h) (s:Bool) (t:ℕ):
    c≤|fanError (θ b h s) (z b h s) (mass b h) t|:=by
  rw [fan_error_eq w,abs_mul,abs_of_nonneg (sq_nonneg _)]
  obtain ⟨lo,hi⟩:=fan_in_seed w s t
  have a:=all_ _ _ lo hi
  cases s <;> simpa only [neighborDisp,Bool.false_eq_true,if_false,if_true,abs_neg,level,Nat.add_assoc] using a

structure FirstFanData (c θ z M:ℝ) (t:ℕ):Prop where
  theta_pos:0<θ
  theta_lt:θ<1
  mass_pos:0<M
  center:c≤z
  new_:fanError θ z M t ≤ -c
  old:∀l<t,c≤fanError θ z M l
  same:∀l,c≤|fanError θ z M l|
  opposite:∀l,c≤|fanError (1-θ) (-z) M l|

theorem first_fan_data {c:ℝ} (all_:floorBound c) (rev:reversedRow):
    ∃ θ z M:ℝ,∃t:ℕ,0<t ∧ FirstFanData c θ z M t:=by
  obtain ⟨b,h,u,s,w,hit,old⟩:=first_fan rev
  obtain ⟨center,high⟩:=(edgeAt_iff w s (u+1)).mp hit
  have fc:=all_ (b+1) (anchor h) w.1.le w.2.le
  have absC:|signedDisp b h s|=|disp (level b) (anchor h)|:=by cases s <;> simp [signedDisp]
  change c≤(qden b h:ℝ)^2*|disp (level b) (anchor h)| at fc
  rw [←absC,abs_of_pos center] at fc
  refine ⟨θ b h s,z b h s,mass b h,u+1,Nat.succ_pos _,(theta_bounds b h s).1,(theta_bounds b h s).2,mass_pos b h,fc,?_,?_,fan_error_floor all_ w s,?_⟩
  · have hneg:neighborDisp b h s (u+1)<0:=by rw [neighbor_sign w];linarith only [high]
    have a:=fan_error_floor all_ w s (u+1)
    rw [fan_error_eq w,abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg.le)] at a
    rw [fan_error_eq w];linarith only [a]
  · intro l before
    have hp:0≤neighborDisp b h s l:=by
      by_contra! neg
      apply old l (by omega)
      rw [neighbor_sign w] at neg
      exact (edgeAt_iff w s l).mpr ⟨center,by linarith only [neg]⟩
    have a:=fan_error_floor all_ w s l
    rw [fan_error_eq w,abs_of_nonneg (mul_nonneg (sq_nonneg _) hp)] at a
    rwa [fan_error_eq w]
  · obtain ⟨a,b⟩:=complementary b h s
    rw [←a,←b];exact fan_error_floor all_ w (!s)

theorem first_age_bound {c θ z M:ℝ} {t:ℕ} (cp:0<c) (h:FirstFanData c θ z M t):
    c*t<1:=by
  let u:=θ+t
  have up:0<u:=add_pos_of_pos_of_nonneg h.theta_pos (Nat.cast_nonneg t)
  have den:0<M/2^t:=div_pos h.mass_pos (by positivity)
  have small:=h.new_
  change u^2*(z+M/2^t)-u≤ -c at small
  have Z:=mul_le_mul_of_nonneg_left h.center (sq_nonneg u)
  have C:c*u^2<u:=by nlinarith only [small,cp,Z,mul_pos (sq_pos_of_pos up) den]
  have lt:c*u<1:=by exact lt_of_mul_lt_mul_right (show (c*u)*u<1*u by nlinarith only [C]) up.le
  have add:=mul_pos cp h.theta_pos
  dsimp only [u] at lt;linarith only [lt,add]

#print axioms first_fan_data
#print axioms first_age_bound
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

