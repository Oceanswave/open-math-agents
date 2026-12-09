import OrbitProbeBounds
import TrappedSeedHull
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem ordinate_unit {b h:ℕ} (win:inner b h):ordinate b h∈Icc (0:ℝ) 1:=by
  constructor
  · dsimp [ordinate];positivity
  · rw [ordinate,div_le_iff₀ (by positivity)]
    simpa only [one_mul,Nat.cast_pow,Nat.cast_ofNat] using (show (anchor h:ℝ)≤((2^level b:ℕ):ℝ) by exact_mod_cast (inner_fit win).le)

theorem after_six_lower {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {b h:ℕ} {s:Bool} (win:inner b h)
    (box:ParameterBox (θ b h s) (z b h s) (mass b h)) (edge:edgeAt b h s 6) (k:ℕ):
    (7/1024:ℝ) ≤ imageCoord b h s ((f^[(k+1)]) (ordinate b h)) ∧
    (17/2048:ℝ) ≤ imageCoord b h s ((f^[(k+2)]) (ordinate b h)) ∧
    (79/8192:ℝ) ≤ imageCoord b h s ((f^[(k+3)]) (ordinate b h)) ∧
    (175/16384:ℝ) ≤ imageCoord b h s ((f^[(k+4)]) (ordinate b h)) ∧
    (191/16384:ℝ) ≤ imageCoord b h s ((f^[(k+5)]) (ordinate b h)) ∧
    (3/256:ℝ) ≤ imageCoord b h s ((f^[(k+6)]) (ordinate b h)):=by
  have t0:(0:ℝ) ≤ imageCoord b h s ((f^[k]) (ordinate b h)):=(dyadic_orbit_trapped hf s edge k).1
  have t1:(7/1024:ℝ) ≤ imageCoord b h s ((f^[(k+1)]) (ordinate b h)):=by
    have z:=advance_lower hf win box (unit_iterate hf (ordinate_unit win) k) (a:=0) (d:=7/1024) [true,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by simpa using t0)
    rw [←Function.iterate_succ_apply' f k (ordinate b h)] at z
    simpa only [Rat.cast_div,Rat.cast_ofNat] using z
  have t2:(17/2048:ℝ) ≤ imageCoord b h s ((f^[(k+2)]) (ordinate b h)):=by
    have z:=advance_lower hf win box (unit_iterate hf (ordinate_unit win) (k+1)) (a:=7/1024) (d:=17/2048) [true,false,false,false,false,false,false,true,false,false,false] (by decide +kernel) (by simpa using t1)
    rw [←Function.iterate_succ_apply' f (k+1) (ordinate b h)] at z
    simpa only [Rat.cast_div,Rat.cast_ofNat] using z
  have t3:(79/8192:ℝ) ≤ imageCoord b h s ((f^[(k+3)]) (ordinate b h)):=by
    have z:=advance_lower hf win box (unit_iterate hf (ordinate_unit win) (k+2)) (a:=17/2048) (d:=79/8192) [true,false,false,false,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by simpa using t2)
    rw [←Function.iterate_succ_apply' f (k+2) (ordinate b h)] at z
    simpa only [Rat.cast_div,Rat.cast_ofNat] using z
  have t4:(175/16384:ℝ) ≤ imageCoord b h s ((f^[(k+4)]) (ordinate b h)):=by
    have z:=advance_lower hf win box (unit_iterate hf (ordinate_unit win) (k+3)) (a:=79/8192) (d:=175/16384) [true,false,false,false,false,false,false,true,false,true,false,true,true,true] (by decide +kernel) (by simpa using t3)
    rw [←Function.iterate_succ_apply' f (k+3) (ordinate b h)] at z
    simpa only [Rat.cast_div,Rat.cast_ofNat] using z
  have t5:(191/16384:ℝ) ≤ imageCoord b h s ((f^[(k+5)]) (ordinate b h)):=by
    have z:=advance_lower hf win box (unit_iterate hf (ordinate_unit win) (k+4)) (a:=175/16384) (d:=191/16384) [true,false,false,false,false,false,false,true,false,true,true,true,true,true] (by decide +kernel) (by simpa using t4)
    rw [←Function.iterate_succ_apply' f (k+4) (ordinate b h)] at z
    simpa only [Rat.cast_div,Rat.cast_ofNat] using z
  have t6:(3/256:ℝ) ≤ imageCoord b h s ((f^[(k+6)]) (ordinate b h)):=by
    have z:=advance_lower hf win box (unit_iterate hf (ordinate_unit win) (k+5)) (a:=191/16384) (d:=3/256) [true,false,false,false,false,false,false,true] (by decide +kernel) (by simpa using t5)
    rw [←Function.iterate_succ_apply' f (k+5) (ordinate b h)] at z
    simpa only [Rat.cast_div,Rat.cast_ofNat] using z
  exact ⟨t1,t2,t3,t4,t5,t6⟩
#print axioms after_six_lower

theorem first_three_upper {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {b h:ℕ} {s:Bool} (win:inner b h)
    (box:ParameterBox (θ b h s) (z b h s) (mass b h)):
    imageCoord b h s ((f^[1]) (ordinate b h)) ≤ (127/16384:ℝ) ∧
    imageCoord b h s ((f^[2]) (ordinate b h)) ≤ (185/16384:ℝ) ∧
    imageCoord b h s ((f^[3]) (ordinate b h)) ≤ (225/16384:ℝ):=by
  have t0:imageCoord b h s ((f^[0]) (ordinate b h)) ≤ (0:ℝ):=by
    simp [imageCoord,ordinate,mul_div_cancel₀]
  have t1:imageCoord b h s ((f^[1]) (ordinate b h)) ≤ (127/16384:ℝ):=by
    have z:=advance_upper hf win box (unit_iterate hf (ordinate_unit win) 0) (a:=0) (d:=127/16384) [true,false,false,false,false,false,false,false,true,true,true,true,true,true] (by decide +kernel) (by simpa using t0)
    rw [←Function.iterate_succ_apply' f 0 (ordinate b h)] at z
    simpa only [Rat.cast_div,Rat.cast_ofNat] using z
  have t2:imageCoord b h s ((f^[2]) (ordinate b h)) ≤ (185/16384:ℝ):=by
    have z:=advance_upper hf win box (unit_iterate hf (ordinate_unit win) 1) (a:=127/16384) (d:=185/16384) [true,false,false,false,false,false,false,true,false,true,true,true,false,false] (by decide +kernel) (by simpa using t1)
    rw [←Function.iterate_succ_apply' f 1 (ordinate b h)] at z
    simpa only [Rat.cast_div,Rat.cast_ofNat] using z
  have t3:imageCoord b h s ((f^[3]) (ordinate b h)) ≤ (225/16384:ℝ):=by
    have z:=advance_upper hf win box (unit_iterate hf (ordinate_unit win) 2) (a:=185/16384) (d:=225/16384) [true,false,false,false,false,false,false,true,true,true,false,false,false,false] (by decide +kernel) (by simpa using t2)
    rw [←Function.iterate_succ_apply' f 2 (ordinate b h)] at z
    simpa only [Rat.cast_div,Rat.cast_ofNat] using z
  exact ⟨t1,t2,t3⟩
#print axioms first_three_upper

theorem advance_six_from {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {b h:ℕ} {s:Bool} (win:inner b h)
    (box:ParameterBox (θ b h s) (z b h s) (mass b h)) (x:ℝ) (unit:x∈Icc (0:ℝ) 1) (start:0 ≤ imageCoord b h s x):
    (7/1024:ℝ) ≤ imageCoord b h s ((f^[(1)]) x) ∧
    (17/2048:ℝ) ≤ imageCoord b h s ((f^[(2)]) x) ∧
    (79/8192:ℝ) ≤ imageCoord b h s ((f^[(3)]) x) ∧
    (175/16384:ℝ) ≤ imageCoord b h s ((f^[(4)]) x) ∧
    (191/16384:ℝ) ≤ imageCoord b h s ((f^[(5)]) x) ∧
    (3/256:ℝ) ≤ imageCoord b h s ((f^[(6)]) x):=by
  have t0:(0:ℝ) ≤ imageCoord b h s ((f^[0]) x):=by simpa using start
  have t1:(7/1024:ℝ) ≤ imageCoord b h s ((f^[(1)]) x):=by
    have z:=advance_lower hf win box (unit_iterate hf unit 0) (a:=0) (d:=7/1024) [true,false,false,false,false,false,false,false,true,true] (by decide +kernel) (by simpa using t0)
    rw [←Function.iterate_succ_apply' f 0 x] at z
    simpa only [Rat.cast_div,Rat.cast_ofNat] using z
  have t2:(17/2048:ℝ) ≤ imageCoord b h s ((f^[(2)]) x):=by
    have z:=advance_lower hf win box (unit_iterate hf unit (1)) (a:=7/1024) (d:=17/2048) [true,false,false,false,false,false,false,true,false,false,false] (by decide +kernel) (by simpa using t1)
    rw [←Function.iterate_succ_apply' f (1) x] at z
    simpa only [Rat.cast_div,Rat.cast_ofNat] using z
  have t3:(79/8192:ℝ) ≤ imageCoord b h s ((f^[(3)]) x):=by
    have z:=advance_lower hf win box (unit_iterate hf unit (2)) (a:=17/2048) (d:=79/8192) [true,false,false,false,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by simpa using t2)
    rw [←Function.iterate_succ_apply' f (2) x] at z
    simpa only [Rat.cast_div,Rat.cast_ofNat] using z
  have t4:(175/16384:ℝ) ≤ imageCoord b h s ((f^[(4)]) x):=by
    have z:=advance_lower hf win box (unit_iterate hf unit (3)) (a:=79/8192) (d:=175/16384) [true,false,false,false,false,false,false,true,false,true,false,true,true,true] (by decide +kernel) (by simpa using t3)
    rw [←Function.iterate_succ_apply' f (3) x] at z
    simpa only [Rat.cast_div,Rat.cast_ofNat] using z
  have t5:(191/16384:ℝ) ≤ imageCoord b h s ((f^[(5)]) x):=by
    have z:=advance_lower hf win box (unit_iterate hf unit (4)) (a:=175/16384) (d:=191/16384) [true,false,false,false,false,false,false,true,false,true,true,true,true,true] (by decide +kernel) (by simpa using t4)
    rw [←Function.iterate_succ_apply' f (4) x] at z
    simpa only [Rat.cast_div,Rat.cast_ofNat] using z
  have t6:(3/256:ℝ) ≤ imageCoord b h s ((f^[(6)]) x):=by
    have z:=advance_lower hf win box (unit_iterate hf unit (5)) (a:=191/16384) (d:=3/256) [true,false,false,false,false,false,false,true] (by decide +kernel) (by simpa using t5)
    rw [←Function.iterate_succ_apply' f (5) x] at z
    simpa only [Rat.cast_div,Rat.cast_ofNat] using z
  exact ⟨t1,t2,t3,t4,t5,t6⟩

#print axioms advance_six_from
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
