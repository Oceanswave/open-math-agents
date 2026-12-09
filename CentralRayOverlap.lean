import SplitFrontierTest
import DyadicFanCoordinates
namespace MinkowskiSeparation.LevelTest
open Set MinkowskiLocalSlopes.Mesh MixedGrowth

theorem central_ray_overlap {m i:ℕ} (fit:i+1<2^m) (k:ℕ):
    let j:=i+1;let J:=2^k*j;let h:=m+k;let M:ℝ:=2^m
    let z:ℝ:=j/M;let C:=point m j;let q:ℝ:=(vertex m j).2
    let b:ℝ:=(vertex m i).2;let d:ℝ:=(vertex m (i+2)).2;let e:ℝ:=1/2^h
    ((fineOverlap h (J-1)).Nonempty ↔ C-z≤1/(q*(b+k*q)) ∧ z-C≤e) ∧
    ((fineOverlap h J).Nonempty ↔ z-C≤1/(q*(d+k*q)) ∧ C-z≤e):=by
  dsimp only
  let j:=i+1;let J:=2^k*j;let h:=m+k
  have jp:0<J:=Nat.mul_pos (Nat.two_pow_pos k) (by dsimp [j];omega)
  have size:J<2^h:=by dsimp [J,j,h];rw [pow_add,mul_comm (2^m)];exact Nat.mul_lt_mul_of_pos_left fit (Nat.two_pow_pos _)
  have prev:J-1+1=J:=by omega
  obtain ⟨vl,vc,vr⟩:=fan_vertices m i k
  change vertex h (J-1)=_ at vl
  change vertex h J=_ at vc
  change vertex h (J+1)=_ at vr
  have mid:point h J=point m j:=by dsimp only [point];rw [vc]
  have D:(J:ℝ)/2^h=(j:ℝ)/2^m:=by dsimp [J,h];push_cast;rw [pow_add];field_simp
  have wl:=width h (J-1) (by omega)
  have wr:=width h J size
  rw [prev,mid,vl,vc] at wl
  rw [mid,vc,vr] at wr
  simp only [fanNeighbor,Nat.cast_add,Nat.cast_mul] at wl wr
  have dyLeft:((J-1:ℕ):ℝ)/2^h=(j:ℝ)/2^m-1/2^h:=by rw [Nat.cast_sub jp,Nat.cast_one,sub_div,D]
  have dyRight:(((J:ℝ)+1)/2^h)=(j:ℝ)/2^m+1/2^h:=by rw [add_div,D]
  have eqLeft:(((J-1:ℕ):ℝ)+1)/2^h=(j:ℝ)/2^m:=by rw [Nat.cast_sub jp,Nat.cast_one,sub_add_cancel,D]
  have intervals (a b c d:ℝ) (ab:a≤b) (cd:c≤d):(Icc a b ∩ Icc c d).Nonempty ↔ a≤d ∧ c≤b:=by
    constructor
    · rintro ⟨t,⟨at_,tb⟩,ct,td⟩;exact ⟨at_.trans td,ct.trans tb⟩
    · rintro ⟨ad,cb⟩;exact ⟨max a c,⟨le_max_left ..,max_le ab cb⟩,le_max_right ..,max_le ad cd⟩
  have pl:point h (J-1)≤point h J:=by rw [mid];apply sub_nonneg.mp;rw [wl];positivity
  have pr:point h J≤point h (J+1):=by rw [mid];apply sub_nonneg.mp;rw [wr];positivity
  change ((fineOverlap h (J-1)).Nonempty ↔ _) ∧ ((fineOverlap h J).Nonempty ↔ _)
  unfold fineOverlap meshInterval
  rw [prev,intervals _ _ _ _ (by gcongr;linarith) pl,intervals _ _ _ _ (by gcongr;linarith) pr,
    dyLeft,eqLeft,D,dyRight,mid]
  rw [mul_comm _ ((vertex m (i+1)).2:ℝ)] at wl
  dsimp only [j,h] at *
  constructor <;> constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith only [a,b,wl,wr]
#print axioms central_ray_overlap
end MinkowskiSeparation.LevelTest

