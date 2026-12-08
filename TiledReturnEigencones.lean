import FareyLoopTraceIdentities
import ReturnConeAttraction
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Christoffel MinkowskiSeparation.Swaps.Distortion MinkowskiSeparation.Jump MinkowskiSeparation.ReturnGap Set
open scoped NNReal

structure LoopEigen (w:Word) where
  ray:ℝ
  rate:ℝ
  pos:0<ray
  large:3≤rate
  one:(w.a:ℝ)+w.c*ray=rate
  two:(w.b:ℝ)+w.d*ray=rate*ray

theorem positive_of_trace {w:Word} (det:determinant w=1) (gt:3≤trace w):Floor 1 w:=by
  change (w.a:ℤ)*w.d-(w.b:ℤ)*w.c=1 at det
  change 3≤(w.a:ℤ)+w.d at gt
  have eq:w.a*w.d=w.b*w.c+1:=by exact_mod_cast (show (w.a:ℤ)*w.d=(w.b:ℤ)*w.c+1 by omega)
  have non:0<w.a*w.d:=by omega
  have aa:=Nat.pos_of_mul_pos_right non
  have dd:=Nat.pos_of_mul_pos_left non
  have both:0<w.b*w.c:=by
    by_contra! z
    have one:w.a*w.d=1:=by omega
    have A:=Nat.le_mul_of_pos_right w.a dd
    have D:=Nat.le_mul_of_pos_left w.d aa
    omega
  exact ⟨aa,Nat.pos_of_mul_pos_right both,Nat.pos_of_mul_pos_left both,dd⟩

theorem loop_eigen_exists {w:Word} (det:determinant w=1) (gt:4≤trace w):Nonempty (LoopEigen w):=by
  have floor_:=positive_of_trace det (by omega)
  obtain ⟨p,a,pp,ap,eq,trace_⟩:=positive_eigen w floor_ det
  have pos:(1:ℝ)<a:=by exact_mod_cast ap
  have tr:(a:ℝ)^2+1=((w.a:ℝ)+w.d)*a:=by exact_mod_cast trace_
  have high:(4:ℝ)≤(w.a:ℝ)+w.d:=by change 4≤(w.a:ℤ)+w.d at gt;exact_mod_cast gt
  have grow:(3:ℝ)≤a:=by
    by_contra! less
    have gap:(a:ℝ)^2<3*a:=by nlinarith only [mul_pos (show 0<(a:ℝ) by linarith) (sub_pos.mpr less)]
    nlinarith only [tr,gap,pos,mul_le_mul_of_nonneg_right high (show 0≤(a:ℝ) by linarith)]
  have head:=congrArg Prod.fst eq
  have tail:=congrArg Prod.snd eq
  simp only [applyWord,scaled,mul_one] at head tail
  exact ⟨⟨p,a,by exact_mod_cast pp,grow,by exact_mod_cast head,by exact_mod_cast tail⟩⟩

def projects (w:Word) (before_ after_:ℝ):Prop:=((w.a:ℝ)+w.c*after_)*before_=(w.b:ℝ)+w.d*after_

theorem project_range {w:Word} (floor_:Floor 1 w) {x y:ℝ} (yn:0≤y) (xy:projects w x y):x≤(w.b:ℝ)+w.d:=by
  obtain ⟨a,_,c,_⟩:=floor_
  have aa:(1:ℝ)≤w.a:=by exact_mod_cast a
  have cc:(1:ℝ)≤w.c:=by exact_mod_cast c
  have den:(0:ℝ)<w.a+w.c*y:=by linarith only [aa,mul_nonneg (Nat.cast_nonneg (α:=ℝ) w.c) yn]
  have h:(1:ℝ)+y≤w.a+w.c*y:=by linarith only [aa,mul_le_mul_of_nonneg_right cc yn]
  apply (mul_le_mul_iff_right₀ den).mp
  change ((w.a:ℝ)+w.c*y)*x≤_
  rw [xy]
  nlinarith only [mul_le_mul_of_nonneg_right h (show (0:ℝ)≤w.b+w.d by positivity),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) w.b) yn,Nat.cast_nonneg (α:=ℝ) w.d]

theorem project_step {w:Word} (floor_:Floor 1 w) (det:determinant w=1) (e:LoopEigen w)
    {x y:ℝ} (yn:0≤y) (xy:projects w x y):
    ∃s∈Icc (0:ℝ) (1/2),x=(1-s)*e.ray+s*y:=by
  change (w.a:ℤ)*w.d-(w.b:ℤ)*w.c=1 at det
  have de:(w.a:ℝ)*w.d-(w.b:ℝ)*w.c=1:=by exact_mod_cast det
  have aa:(1:ℝ)≤w.a:=by exact_mod_cast floor_.1
  obtain ⟨s,range_,eq⟩:=positive_mobius_step de yn aa (Nat.cast_nonneg w.c) e.large e.one e.two
  have den:(0:ℝ)<w.a+w.c*y:=by linarith only [aa,mul_nonneg (Nat.cast_nonneg (α:=ℝ) w.c) yn]
  refine ⟨s,range_,Eq.trans ?_ eq⟩
  exact (eq_div_iff den.ne').mpr (by rw [mul_comm];exact xy)

theorem tiled_future_in_cone {U D:Word} (uF:Floor 1 U) (dF:Floor 1 D)
    (uD:determinant U=1) (dD:determinant D=1) (up:LoopEigen U) (dp:LoopEigen D)
    (z:ℕ→ℝ) (pos:∀i,0≤z i) (step:∀i,projects U (z i) (z (i+1)) ∨ projects D (z i) (z (i+1))):
    ∀i,z i∈Icc (min up.ray dp.ray) (max up.ray dp.ray):=by
  let B:=max ((U.b:ℝ)+U.d) ((D.b:ℝ)+D.d)
  have bounded (i:ℕ):z i≤B:=(step i).elim
    (fun h=>(project_range uF (pos _) h).trans (le_max_left ..))
    (fun h=>(project_range dF (pos _) h).trans (le_max_right ..))
  apply backwards_in_cone (B:=B+up.ray+dp.ray)
  · intro i
    have u:=up.pos;have d:=dp.pos
    have nn:0≤B:= (pos i).trans (bounded i)
    dsimp [distanceOutside]
    apply max_le (by linarith only [nn,u,d])
    apply max_le
    · linarith only [min_le_left up.ray dp.ray,pos i,nn,d.le]
    · linarith only [bounded i,le_max_left up.ray dp.ray,u.le,d.le]
  · intro i
    rcases step i with h|h
    · obtain ⟨s,r,eq⟩:=project_step uF uD up (pos _) h
      rw [eq];exact contracts_to_interval ⟨min_le_left ..,le_max_left ..⟩ r.1 r.2
    · obtain ⟨s,r,eq⟩:=project_step dF dD dp (pos _) h
      rw [eq];exact contracts_to_interval ⟨min_le_right ..,le_max_right ..⟩ r.1 r.2

#print axioms loop_eigen_exists
#print axioms tiled_future_in_cone
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

