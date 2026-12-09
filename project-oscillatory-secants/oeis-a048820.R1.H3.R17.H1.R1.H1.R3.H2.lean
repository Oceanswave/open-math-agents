import OMAReductions.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R3
namespace MinkowskiSeparation.FareySlopes
end MinkowskiSeparation.FareySlopes
namespace MinkowskiSeparation.Bisection.FanDecision
end MinkowskiSeparation.Bisection.FanDecision
/-! Compact rational cover and exact equivalence with absence of a downward crossing. Credit: @Oceanswave. -/
namespace MinkowskiSeparation.Bisection.Fourfold
end MinkowskiSeparation.Bisection.Fourfold
namespace MinkowskiLocalSlopes.Mesh.Blocks.Base32
end MinkowskiLocalSlopes.Mesh.Blocks.Base32
namespace MinkowskiSeparation.CenterGrowth
end MinkowskiSeparation.CenterGrowth
namespace MinkowskiSeparation.Bisection
end MinkowskiSeparation.Bisection
namespace MinkowskiSeparation.MixedGrowth
end MinkowskiSeparation.MixedGrowth
namespace MinkowskiSeparation.RunGrowth
end MinkowskiSeparation.RunGrowth
namespace MinkowskiSeparation.Jump
end MinkowskiSeparation.Jump
namespace MinkowskiSeparation.MixedGrowth.Chords
end MinkowskiSeparation.MixedGrowth.Chords
namespace MinkowskiConstruction
end MinkowskiConstruction
namespace CapturedTuple
end CapturedTuple
namespace MinkowskiSeparation.Strong
end MinkowskiSeparation.Strong
namespace MinkowskiLocalSlopes.Mesh.Blocks
end MinkowskiLocalSlopes.Mesh.Blocks
namespace MinkowskiLocalSlopes.Mesh
end MinkowskiLocalSlopes.Mesh
namespace MinkowskiLocalSlopes.Mesh.Orbit
end MinkowskiLocalSlopes.Mesh.Orbit
namespace CapturedTuple
end CapturedTuple
namespace MinkowskiLocalSlopes.Mesh
end MinkowskiLocalSlopes.Mesh
namespace MinkowskiLocalSlopes.Mesh.Blocks
end MinkowskiLocalSlopes.Mesh.Blocks
namespace MinkowskiLocalSlopes.Mesh.Orbit
end MinkowskiLocalSlopes.Mesh.Orbit
namespace MinkowskiSeparation
end MinkowskiSeparation
namespace MinkowskiSeparation.Bisection
end MinkowskiSeparation.Bisection
namespace MinkowskiSeparation.Bisection.Fourfold
end MinkowskiSeparation.Bisection.Fourfold
namespace MinkowskiSeparation.CenterGrowth
end MinkowskiSeparation.CenterGrowth
namespace MinkowskiSeparation.CenterGrowth.Sibling
end MinkowskiSeparation.CenterGrowth.Sibling
namespace MinkowskiSeparation.Chart
end MinkowskiSeparation.Chart
namespace MinkowskiSeparation.ChordOscillation
end MinkowskiSeparation.ChordOscillation
namespace MinkowskiSeparation.LevelTest
end MinkowskiSeparation.LevelTest
namespace MinkowskiSeparation.MixedGrowth
end MinkowskiSeparation.MixedGrowth
namespace MinkowskiSeparation.MixedGrowth.Chords
end MinkowskiSeparation.MixedGrowth.Chords
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
namespace MinkowskiSeparation.Witnesses
end MinkowskiSeparation.Witnesses
namespace TwoLowerContacts
end TwoLowerContacts

section
-- FareyChordOscillation
namespace MinkowskiSeparation.ChordOscillation
structure Form where
  a:ℕ
  b:ℕ
  c:ℕ
def Form.value (q:Form) (u v:ℝ):ℝ:=q.a*u^2+q.b*u*v+q.c*v^2
def Form.twice (q:Form):Form:=⟨2*q.a,2*q.b,2*q.c⟩
def Form.below (x y:Form):Bool:=decide (100*x.a≤27*y.a ∧ 100*x.b≤27*y.b ∧ 100*x.c≤27*y.c)
structure Cell where
  a:ℕ
  b:ℕ
  c:ℕ
  d:ℕ
def Cell.x (w:Cell) (u v:ℝ):ℝ:=w.a*u+w.b*v
def Cell.y (w:Cell) (u v:ℝ):ℝ:=w.c*u+w.d*v
def Cell.mass (w:Cell):Form:=⟨w.a*w.c,w.a*w.d+w.b*w.c,w.b*w.d⟩
def Cell.left (w:Cell):Cell:=⟨w.a,w.b,w.a+w.c,w.b+w.d⟩
def Cell.right (w:Cell):Cell:=⟨w.a+w.c,w.b+w.d,w.c,w.d⟩
def Cell.splitA (w:Cell):Cell:=⟨w.a,w.a+w.b,w.c,w.c+w.d⟩
def Cell.splitB (w:Cell):Cell:=⟨w.a+w.b,w.b,w.c+w.d,w.d⟩
def separated (q:Form) (hist:List Form):Bool:=
  hist.any fun r=>q.below r || r.below q
def clear (w:Cell) (hist:List Form):ℕ→Bool
  | 0=>separated w.mass hist
  | k+1=>separated w.mass hist ||
      (let next:=(w.mass::hist).map Form.twice;clear w.left next k && clear w.right next k)
termination_by structural k=>k
def cones (w:Cell) (h:ℕ):ℕ→Bool
  | 0=>clear w [] h
  | d+1=>cones w.splitA h d && cones w.splitB h d
def Band (e z:ℝ):Prop:=27*e<100*z ∧ z≤e
def Survives (a b e:ℝ):ℕ→Prop
  | 0=>Band e (a*b)
  | k+1=>Band e (a*b) ∧ (Survives a (a+b) (2*e) k ∨ Survives (a+b) b (2*e) k)
termination_by structural k=>k
theorem mass_value (w:Cell) (u v:ℝ):(w.mass.value u v)=w.x u v*w.y u v:=by
  simp only [Cell.mass,Form.value,Cell.x,Cell.y,Nat.cast_add,Nat.cast_mul];ring
theorem twice_value (r:Form) (u v:ℝ):r.twice.value u v=2*r.value u v:=by
  simp only [Form.twice,Form.value,Nat.cast_mul,Nat.cast_ofNat];ring
theorem below_bound {x y:Form} (H:x.below y=true) {u v:ℝ} (U:0≤u) (V:0≤v):
    100*x.value u v≤27*y.value u v:=by
  obtain ⟨A,B,C⟩:=of_decide_eq_true H
  have A':100*(x.a:ℝ)≤27*y.a:=by exact_mod_cast A
  have B':100*(x.b:ℝ)≤27*y.b:=by exact_mod_cast B
  have C':100*(x.c:ℝ)≤27*y.c:=by exact_mod_cast C
  unfold Form.value
  nlinarith only [mul_le_mul_of_nonneg_right A' (sq_nonneg u),mul_le_mul_of_nonneg_right B' (mul_nonneg U V),
    mul_le_mul_of_nonneg_right C' (sq_nonneg v)]
theorem incompatible {x y:Form} {u v e:ℝ} (U:0≤u) (V:0≤v) (H:x.below y=true)
    (X:Band e (x.value u v)) (Y:Band e (y.value u v)):False:=by
  linarith only [below_bound H U V,X.1,Y.2]
theorem checked_node {u v e:ℝ} (U:0≤u) (V:0≤v) (w:Cell) (hist:List Form)
    (K:∀r∈hist,Band e (r.value u v)) (M:Band e (w.mass.value u v))
    (H:separated w.mass hist=true):False:=by
  obtain ⟨r,mem,comp⟩:=List.any_eq_true.mp H
  rcases Bool.or_eq_true_iff.mp comp with a|b
  · exact incompatible U V a M (K r mem)
  · exact incompatible U V b (K r mem) M
theorem clear_sound {u v:ℝ} (U:0≤u) (V:0≤v) (h:ℕ) (w:Cell) (hist:List Form) (e:ℝ)
    (K:∀r∈hist,Band e (r.value u v)) (ok:clear w hist h=true):
    ¬Survives (w.x u v) (w.y u v) e h:=by
  intro alive
  induction h generalizing w hist e with
  | zero=>
    rw [clear] at ok
    rw [Survives] at alive
    exact checked_node U V w hist K ((mass_value w u v).symm ▸ alive) ok
  | succ k ih=>
    rw [Survives] at alive
    have M:Band e (w.mass.value u v):=(mass_value w u v).symm ▸ alive.1
    rw [clear] at ok
    rcases Bool.or_eq_true_iff.mp ok with S|N
    · exact checked_node U V w hist K M S
    obtain ⟨L,R⟩:=Bool.and_eq_true_iff.mp N
    have T:∀r∈(w.mass::hist).map Form.twice,Band (2*e) (r.value u v):=by
      intro r hr
      obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hr
      have Y:Band e (y.value u v):=(List.mem_cons.mp hy).elim (fun H=>H ▸ M) (K y)
      rw [twice_value]
      exact ⟨by linarith only [Y.1],by linarith only [Y.2]⟩
    rcases alive.2 with A|B
    · apply ih w.left _ (2*e) T L
      convert A using 1 <;> simp [Cell.left,Cell.x,Cell.y] <;> ring
    · apply ih w.right _ (2*e) T R
      convert B using 1 <;> simp [Cell.right,Cell.x,Cell.y] <;> ring
theorem cones_sound (d h:ℕ) (w:Cell) {e u v:ℝ} (U:0≤u) (V:0≤v) (ok:cones w h d=true):
    ¬Survives (w.x u v) (w.y u v) e h:=by
  induction d generalizing w u v with
  | zero=>exact clear_sound U V h w [] e (by simp) ok
  | succ d ih=>
    rw [cones] at ok
    obtain ⟨A,B⟩:=Bool.and_eq_true_iff.mp ok
    by_cases H:v≤u
    · have P:=ih w.splitA (sub_nonneg.mpr H) V A
      convert P using 2 <;> simp [Cell.splitA,Cell.x,Cell.y] <;> ring
    · have P:=ih w.splitB U (sub_nonneg.mpr (le_of_not_ge H)) B
      convert P using 2 <;> simp [Cell.splitB,Cell.x,Cell.y] <;> ring
end MinkowskiSeparation.ChordOscillation
end

section
-- FareyChordBudget
namespace MinkowskiSeparation.ChordOscillation
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord0 : clear ⟨1,2,5,11⟩ [⟨8,34,36⟩,⟨12,52,56⟩,⟨16,72,80⟩,⟨16,80,96⟩,⟨0,32,64⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord1 : clear ⟨5,11,9,20⟩ [⟨40,178,198⟩,⟨16,68,72⟩,⟨24,104,112⟩,⟨32,144,160⟩,⟨32,160,192⟩,⟨0,64,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord2 : clear ⟨9,20,4,9⟩ [⟨40,178,198⟩,⟨16,68,72⟩,⟨24,104,112⟩,⟨32,144,160⟩,⟨32,160,192⟩,⟨0,64,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord3 : clear ⟨5,11,4,9⟩ [⟨8,34,36⟩,⟨12,52,56⟩,⟨16,72,80⟩,⟨16,80,96⟩,⟨0,32,64⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord1,chord2⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord4 : clear ⟨1,2,4,9⟩ [⟨6,26,28⟩,⟨8,36,40⟩,⟨8,40,48⟩,⟨0,16,32⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord0,chord3⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord5 : clear ⟨4,9,11,25⟩ [⟨56,254,288⟩,⟨48,220,252⟩,⟨24,104,112⟩,⟨32,144,160⟩,⟨32,160,192⟩,⟨0,64,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord6 : clear ⟨11,25,7,16⟩ [⟨56,254,288⟩,⟨48,220,252⟩,⟨24,104,112⟩,⟨32,144,160⟩,⟨32,160,192⟩,⟨0,64,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord7 : clear ⟨4,9,7,16⟩ [⟨24,110,126⟩,⟨12,52,56⟩,⟨16,72,80⟩,⟨16,80,96⟩,⟨0,32,64⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord5,chord6⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord8 : clear ⟨7,16,10,23⟩ [⟨42,194,224⟩,⟨48,220,252⟩,⟨24,104,112⟩,⟨32,144,160⟩,⟨32,160,192⟩,⟨0,64,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord9 : clear ⟨10,23,13,30⟩ [⟨60,278,322⟩,⟨84,388,448⟩,⟨96,440,504⟩,⟨48,208,224⟩,⟨64,288,320⟩,⟨64,320,384⟩,⟨0,128,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord10 : clear ⟨13,30,3,7⟩ [⟨60,278,322⟩,⟨84,388,448⟩,⟨96,440,504⟩,⟨48,208,224⟩,⟨64,288,320⟩,⟨64,320,384⟩,⟨0,128,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord11 : clear ⟨10,23,3,7⟩ [⟨42,194,224⟩,⟨48,220,252⟩,⟨24,104,112⟩,⟨32,144,160⟩,⟨32,160,192⟩,⟨0,64,128⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord9,chord10⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord12 : clear ⟨7,16,3,7⟩ [⟨24,110,126⟩,⟨12,52,56⟩,⟨16,72,80⟩,⟨16,80,96⟩,⟨0,32,64⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord8,chord11⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord13 : clear ⟨4,9,3,7⟩ [⟨6,26,28⟩,⟨8,36,40⟩,⟨8,40,48⟩,⟨0,16,32⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord7,chord12⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord14 : clear ⟨1,2,3,7⟩ [⟨4,18,20⟩,⟨4,20,24⟩,⟨0,8,16⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord4,chord13⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord15 : clear ⟨3,7,5,12⟩ [⟨12,58,70⟩,⟨8,36,40⟩,⟨8,40,48⟩,⟨0,16,32⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord16 : clear ⟨5,12,7,17⟩ [⟨20,98,120⟩,⟨24,116,140⟩,⟨16,72,80⟩,⟨16,80,96⟩,⟨0,32,64⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord17 : clear ⟨7,17,9,22⟩ [⟨28,138,170⟩,⟨40,196,240⟩,⟨48,232,280⟩,⟨32,144,160⟩,⟨32,160,192⟩,⟨0,64,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord18 : clear ⟨9,22,2,5⟩ [⟨28,138,170⟩,⟨40,196,240⟩,⟨48,232,280⟩,⟨32,144,160⟩,⟨32,160,192⟩,⟨0,64,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord19 : clear ⟨7,17,2,5⟩ [⟨20,98,120⟩,⟨24,116,140⟩,⟨16,72,80⟩,⟨16,80,96⟩,⟨0,32,64⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord17,chord18⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord20 : clear ⟨5,12,2,5⟩ [⟨12,58,70⟩,⟨8,36,40⟩,⟨8,40,48⟩,⟨0,16,32⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord16,chord19⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord21 : clear ⟨3,7,2,5⟩ [⟨4,18,20⟩,⟨4,20,24⟩,⟨0,8,16⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord15,chord20⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord22 : clear ⟨1,2,2,5⟩ [⟨2,10,12⟩,⟨0,4,8⟩] 32=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord14,chord21⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord23 : clear ⟨2,5,5,13⟩ [⟨12,62,80⟩,⟨8,44,60⟩,⟨8,40,48⟩,⟨0,16,32⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord24 : clear ⟨5,13,3,8⟩ [⟨12,62,80⟩,⟨8,44,60⟩,⟨8,40,48⟩,⟨0,16,32⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord25 : clear ⟨2,5,3,8⟩ [⟨4,22,30⟩,⟨4,20,24⟩,⟨0,8,16⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord23,chord24⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord26 : clear ⟨3,8,4,11⟩ [⟨6,34,48⟩,⟨8,44,60⟩,⟨8,40,48⟩,⟨0,16,32⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord27 : clear ⟨4,11,9,25⟩ [⟨40,222,308⟩,⟨16,92,132⟩,⟨24,136,192⟩,⟨32,176,240⟩,⟨32,160,192⟩,⟨0,64,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord28 : clear ⟨9,25,5,14⟩ [⟨40,222,308⟩,⟨16,92,132⟩,⟨24,136,192⟩,⟨32,176,240⟩,⟨32,160,192⟩,⟨0,64,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord29 : clear ⟨4,11,5,14⟩ [⟨8,46,66⟩,⟨12,68,96⟩,⟨16,88,120⟩,⟨16,80,96⟩,⟨0,32,64⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord27,chord28⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord30 : clear ⟨5,14,1,3⟩ [⟨8,46,66⟩,⟨12,68,96⟩,⟨16,88,120⟩,⟨16,80,96⟩,⟨0,32,64⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord31 : clear ⟨4,11,1,3⟩ [⟨6,34,48⟩,⟨8,44,60⟩,⟨8,40,48⟩,⟨0,16,32⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord29,chord30⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord32 : clear ⟨3,8,1,3⟩ [⟨4,22,30⟩,⟨4,20,24⟩,⟨0,8,16⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord26,chord31⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord33 : clear ⟨2,5,1,3⟩ [⟨2,10,12⟩,⟨0,4,8⟩] 32=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord25,chord32⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord34 : clear ⟨1,2,1,3⟩ [⟨0,2,4⟩] 33=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord22,chord33⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord35 : clear ⟨1,3,5,16⟩ [⟨8,50,78⟩,⟨12,76,120⟩,⟨16,104,168⟩,⟨16,112,192⟩,⟨0,32,96⟩,⟨0,64,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord36 : clear ⟨5,16,9,29⟩ [⟨40,258,416⟩,⟨16,100,156⟩,⟨24,152,240⟩,⟨32,208,336⟩,⟨32,224,384⟩,⟨0,64,192⟩,⟨0,128,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord37 : clear ⟨9,29,4,13⟩ [⟨40,258,416⟩,⟨16,100,156⟩,⟨24,152,240⟩,⟨32,208,336⟩,⟨32,224,384⟩,⟨0,64,192⟩,⟨0,128,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord38 : clear ⟨5,16,4,13⟩ [⟨8,50,78⟩,⟨12,76,120⟩,⟨16,104,168⟩,⟨16,112,192⟩,⟨0,32,96⟩,⟨0,64,128⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord36,chord37⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord39 : clear ⟨1,3,4,13⟩ [⟨6,38,60⟩,⟨8,52,84⟩,⟨8,56,96⟩,⟨0,16,48⟩,⟨0,32,64⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord35,chord38⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord40 : clear ⟨4,13,3,10⟩ [⟨6,38,60⟩,⟨8,52,84⟩,⟨8,56,96⟩,⟨0,16,48⟩,⟨0,32,64⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord41 : clear ⟨1,3,3,10⟩ [⟨4,26,42⟩,⟨4,28,48⟩,⟨0,8,24⟩,⟨0,16,32⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord39,chord40⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord42 : clear ⟨3,10,2,7⟩ [⟨4,26,42⟩,⟨4,28,48⟩,⟨0,8,24⟩,⟨0,16,32⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord43 : clear ⟨1,3,2,7⟩ [⟨2,14,24⟩,⟨0,4,12⟩,⟨0,8,16⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord41,chord42⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord44 : clear ⟨2,7,3,11⟩ [⟨4,30,56⟩,⟨4,28,48⟩,⟨0,8,24⟩,⟨0,16,32⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord45 : clear ⟨3,11,1,4⟩ [⟨4,30,56⟩,⟨4,28,48⟩,⟨0,8,24⟩,⟨0,16,32⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord46 : clear ⟨2,7,1,4⟩ [⟨2,14,24⟩,⟨0,4,12⟩,⟨0,8,16⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord44,chord45⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord47 : clear ⟨1,3,1,4⟩ [⟨0,2,6⟩,⟨0,4,8⟩] 32=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord43,chord46⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord48 : clear ⟨1,4,2,9⟩ [⟨2,18,40⟩,⟨0,4,16⟩,⟨0,8,24⟩,⟨0,16,32⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord49 : clear ⟨2,9,1,5⟩ [⟨2,18,40⟩,⟨0,4,16⟩,⟨0,8,24⟩,⟨0,16,32⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord50 : clear ⟨1,4,1,5⟩ [⟨0,2,8⟩,⟨0,4,12⟩,⟨0,8,16⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord48,chord49⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord51 : clear ⟨1,5,0,1⟩ [⟨0,2,8⟩,⟨0,4,12⟩,⟨0,8,16⟩] 31=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord52 : clear ⟨1,4,0,1⟩ [⟨0,2,6⟩,⟨0,4,8⟩] 32=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord50,chord51⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord53 : clear ⟨1,3,0,1⟩ [⟨0,2,4⟩] 33=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord47,chord52⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord54 : clear ⟨1,2,0,1⟩ [] 34=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord34,chord53⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord55 : clear ⟨2,1,9,5⟩ [⟨28,30,8⟩,⟨40,44,12⟩,⟨48,56,16⟩,⟨32,48,16⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord56 : clear ⟨9,5,16,9⟩ [⟨126,142,40⟩,⟨56,60,16⟩,⟨80,88,24⟩,⟨96,112,32⟩,⟨64,96,32⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord57 : clear ⟨16,9,23,13⟩ [⟨224,254,72⟩,⟨252,284,80⟩,⟨112,120,32⟩,⟨160,176,48⟩,⟨192,224,64⟩,⟨128,192,64⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord58 : clear ⟨23,13,30,17⟩ [⟨322,366,104⟩,⟨448,508,144⟩,⟨504,568,160⟩,⟨224,240,64⟩,⟨320,352,96⟩,⟨384,448,128⟩,⟨256,384,128⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord59 : clear ⟨30,17,7,4⟩ [⟨322,366,104⟩,⟨448,508,144⟩,⟨504,568,160⟩,⟨224,240,64⟩,⟨320,352,96⟩,⟨384,448,128⟩,⟨256,384,128⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord60 : clear ⟨23,13,7,4⟩ [⟨224,254,72⟩,⟨252,284,80⟩,⟨112,120,32⟩,⟨160,176,48⟩,⟨192,224,64⟩,⟨128,192,64⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord58,chord59⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord61 : clear ⟨16,9,7,4⟩ [⟨126,142,40⟩,⟨56,60,16⟩,⟨80,88,24⟩,⟨96,112,32⟩,⟨64,96,32⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord57,chord60⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord62 : clear ⟨9,5,7,4⟩ [⟨28,30,8⟩,⟨40,44,12⟩,⟨48,56,16⟩,⟨32,48,16⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord56,chord61⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord63 : clear ⟨2,1,7,4⟩ [⟨20,22,6⟩,⟨24,28,8⟩,⟨16,24,8⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord55,chord62⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord64 : clear ⟨7,4,33,19⟩ [⟨364,418,120⟩,⟨532,612,176⟩,⟨672,776,224⟩,⟨560,656,192⟩,⟨320,352,96⟩,⟨384,448,128⟩,⟨256,384,128⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord65 : clear ⟨33,19,26,15⟩ [⟨364,418,120⟩,⟨532,612,176⟩,⟨672,776,224⟩,⟨560,656,192⟩,⟨320,352,96⟩,⟨384,448,128⟩,⟨256,384,128⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord66 : clear ⟨7,4,26,15⟩ [⟨266,306,88⟩,⟨336,388,112⟩,⟨280,328,96⟩,⟨160,176,48⟩,⟨192,224,64⟩,⟨128,192,64⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord64,chord65⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord67 : clear ⟨26,15,19,11⟩ [⟨266,306,88⟩,⟨336,388,112⟩,⟨280,328,96⟩,⟨160,176,48⟩,⟨192,224,64⟩,⟨128,192,64⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord68 : clear ⟨7,4,19,11⟩ [⟨168,194,56⟩,⟨140,164,48⟩,⟨80,88,24⟩,⟨96,112,32⟩,⟨64,96,32⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord66,chord67⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord69 : clear ⟨19,11,12,7⟩ [⟨168,194,56⟩,⟨140,164,48⟩,⟨80,88,24⟩,⟨96,112,32⟩,⟨64,96,32⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord70 : clear ⟨7,4,12,7⟩ [⟨70,82,24⟩,⟨40,44,12⟩,⟨48,56,16⟩,⟨32,48,16⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord68,chord69⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord71 : clear ⟨12,7,29,17⟩ [⟨408,478,140⟩,⟨240,284,84⟩,⟨280,328,96⟩,⟨160,176,48⟩,⟨192,224,64⟩,⟨128,192,64⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord72 : clear ⟨29,17,17,10⟩ [⟨408,478,140⟩,⟨240,284,84⟩,⟨280,328,96⟩,⟨160,176,48⟩,⟨192,224,64⟩,⟨128,192,64⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord73 : clear ⟨12,7,17,10⟩ [⟨120,142,42⟩,⟨140,164,48⟩,⟨80,88,24⟩,⟨96,112,32⟩,⟨64,96,32⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord71,chord72⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord74 : clear ⟨17,10,56,33⟩ [⟨1326,1562,460⟩,⟨1496,1764,520⟩,⟨680,808,240⟩,⟨960,1136,336⟩,⟨1120,1312,384⟩,⟨640,704,192⟩,⟨768,896,256⟩,⟨512,768,256⟩] 26=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord75 : clear ⟨56,33,39,23⟩ [⟨1326,1562,460⟩,⟨1496,1764,520⟩,⟨680,808,240⟩,⟨960,1136,336⟩,⟨1120,1312,384⟩,⟨640,704,192⟩,⟨768,896,256⟩,⟨512,768,256⟩] 26=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord76 : clear ⟨17,10,39,23⟩ [⟨748,882,260⟩,⟨340,404,120⟩,⟨480,568,168⟩,⟨560,656,192⟩,⟨320,352,96⟩,⟨384,448,128⟩,⟨256,384,128⟩] 27=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord74,chord75⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord77 : clear ⟨39,23,22,13⟩ [⟨748,882,260⟩,⟨340,404,120⟩,⟨480,568,168⟩,⟨560,656,192⟩,⟨320,352,96⟩,⟨384,448,128⟩,⟨256,384,128⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord78 : clear ⟨17,10,22,13⟩ [⟨170,202,60⟩,⟨240,284,84⟩,⟨280,328,96⟩,⟨160,176,48⟩,⟨192,224,64⟩,⟨128,192,64⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord76,chord77⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord79 : clear ⟨22,13,5,3⟩ [⟨170,202,60⟩,⟨240,284,84⟩,⟨280,328,96⟩,⟨160,176,48⟩,⟨192,224,64⟩,⟨128,192,64⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord80 : clear ⟨17,10,5,3⟩ [⟨120,142,42⟩,⟨140,164,48⟩,⟨80,88,24⟩,⟨96,112,32⟩,⟨64,96,32⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord78,chord79⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord81 : clear ⟨12,7,5,3⟩ [⟨70,82,24⟩,⟨40,44,12⟩,⟨48,56,16⟩,⟨32,48,16⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord73,chord80⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord82 : clear ⟨7,4,5,3⟩ [⟨20,22,6⟩,⟨24,28,8⟩,⟨16,24,8⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord70,chord81⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord83 : clear ⟨2,1,5,3⟩ [⟨12,14,4⟩,⟨8,12,4⟩] 32=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord63,chord82⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord84 : clear ⟨5,3,23,14⟩ [⟨180,218,66⟩,⟨260,316,96⟩,⟨320,392,120⟩,⟨240,304,96⟩,⟨192,224,64⟩,⟨128,192,64⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord85 : clear ⟨23,14,41,25⟩ [⟨828,1010,308⟩,⟨360,436,132⟩,⟨520,632,192⟩,⟨640,784,240⟩,⟨480,608,192⟩,⟨384,448,128⟩,⟨256,384,128⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord86 : clear ⟨41,25,18,11⟩ [⟨828,1010,308⟩,⟨360,436,132⟩,⟨520,632,192⟩,⟨640,784,240⟩,⟨480,608,192⟩,⟨384,448,128⟩,⟨256,384,128⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord87 : clear ⟨23,14,18,11⟩ [⟨180,218,66⟩,⟨260,316,96⟩,⟨320,392,120⟩,⟨240,304,96⟩,⟨192,224,64⟩,⟨128,192,64⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord85,chord86⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord88 : clear ⟨5,3,18,11⟩ [⟨130,158,48⟩,⟨160,196,60⟩,⟨120,152,48⟩,⟨96,112,32⟩,⟨64,96,32⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord84,chord87⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord89 : clear ⟨18,11,13,8⟩ [⟨130,158,48⟩,⟨160,196,60⟩,⟨120,152,48⟩,⟨96,112,32⟩,⟨64,96,32⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord90 : clear ⟨5,3,13,8⟩ [⟨80,98,30⟩,⟨60,76,24⟩,⟨48,56,16⟩,⟨32,48,16⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord88,chord89⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord91 : clear ⟨13,8,8,5⟩ [⟨80,98,30⟩,⟨60,76,24⟩,⟨48,56,16⟩,⟨32,48,16⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord92 : clear ⟨5,3,8,5⟩ [⟨30,38,12⟩,⟨24,28,8⟩,⟨16,24,8⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord90,chord91⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord93 : clear ⟨8,5,35,22⟩ [⟨432,542,170⟩,⟨608,764,240⟩,⟨704,888,280⟩,⟨384,496,160⟩,⟨480,608,192⟩,⟨384,448,128⟩,⟨256,384,128⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord94 : clear ⟨35,22,27,17⟩ [⟨432,542,170⟩,⟨608,764,240⟩,⟨704,888,280⟩,⟨384,496,160⟩,⟨480,608,192⟩,⟨384,448,128⟩,⟨256,384,128⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord95 : clear ⟨8,5,27,17⟩ [⟨304,382,120⟩,⟨352,444,140⟩,⟨192,248,80⟩,⟨240,304,96⟩,⟨192,224,64⟩,⟨128,192,64⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord93,chord94⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord96 : clear ⟨27,17,19,12⟩ [⟨304,382,120⟩,⟨352,444,140⟩,⟨192,248,80⟩,⟨240,304,96⟩,⟨192,224,64⟩,⟨128,192,64⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord97 : clear ⟨8,5,19,12⟩ [⟨176,222,70⟩,⟨96,124,40⟩,⟨120,152,48⟩,⟨96,112,32⟩,⟨64,96,32⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord95,chord96⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord98 : clear ⟨19,12,11,7⟩ [⟨176,222,70⟩,⟨96,124,40⟩,⟨120,152,48⟩,⟨96,112,32⟩,⟨64,96,32⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord99 : clear ⟨8,5,11,7⟩ [⟨48,62,20⟩,⟨60,76,24⟩,⟨48,56,16⟩,⟨32,48,16⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord97,chord98⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord100 : clear ⟨11,7,36,23⟩ [⟨550,702,224⟩,⟨616,788,252⟩,⟨264,344,112⟩,⟨384,496,160⟩,⟨480,608,192⟩,⟨384,448,128⟩,⟨256,384,128⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord101 : clear ⟨36,23,25,16⟩ [⟨550,702,224⟩,⟨616,788,252⟩,⟨264,344,112⟩,⟨384,496,160⟩,⟨480,608,192⟩,⟨384,448,128⟩,⟨256,384,128⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord102 : clear ⟨11,7,25,16⟩ [⟨308,394,126⟩,⟨132,172,56⟩,⟨192,248,80⟩,⟨240,304,96⟩,⟨192,224,64⟩,⟨128,192,64⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord100,chord101⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord103 : clear ⟨25,16,14,9⟩ [⟨308,394,126⟩,⟨132,172,56⟩,⟨192,248,80⟩,⟨240,304,96⟩,⟨192,224,64⟩,⟨128,192,64⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord104 : clear ⟨11,7,14,9⟩ [⟨66,86,28⟩,⟨96,124,40⟩,⟨120,152,48⟩,⟨96,112,32⟩,⟨64,96,32⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord102,chord103⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord105 : clear ⟨14,9,3,2⟩ [⟨66,86,28⟩,⟨96,124,40⟩,⟨120,152,48⟩,⟨96,112,32⟩,⟨64,96,32⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord106 : clear ⟨11,7,3,2⟩ [⟨48,62,20⟩,⟨60,76,24⟩,⟨48,56,16⟩,⟨32,48,16⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord104,chord105⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord107 : clear ⟨8,5,3,2⟩ [⟨30,38,12⟩,⟨24,28,8⟩,⟨16,24,8⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord99,chord106⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord108 : clear ⟨5,3,3,2⟩ [⟨12,14,4⟩,⟨8,12,4⟩] 32=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord92,chord107⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord109 : clear ⟨2,1,3,2⟩ [⟨4,6,2⟩] 33=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord83,chord108⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord110 : clear ⟨3,2,13,9⟩ [⟨60,82,28⟩,⟨84,116,40⟩,⟨96,136,48⟩,⟨48,80,32⟩,⟨64,96,32⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord111 : clear ⟨13,9,23,16⟩ [⟨260,362,126⟩,⟨120,164,56⟩,⟨168,232,80⟩,⟨192,272,96⟩,⟨96,160,64⟩,⟨128,192,64⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord112 : clear ⟨23,16,33,23⟩ [⟨460,642,224⟩,⟨520,724,252⟩,⟨240,328,112⟩,⟨336,464,160⟩,⟨384,544,192⟩,⟨192,320,128⟩,⟨256,384,128⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord113 : clear ⟨33,23,43,30⟩ [⟨660,922,322⟩,⟨920,1284,448⟩,⟨1040,1448,504⟩,⟨480,656,224⟩,⟨672,928,320⟩,⟨768,1088,384⟩,⟨384,640,256⟩,⟨512,768,256⟩] 26=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord114 : clear ⟨43,30,10,7⟩ [⟨660,922,322⟩,⟨920,1284,448⟩,⟨1040,1448,504⟩,⟨480,656,224⟩,⟨672,928,320⟩,⟨768,1088,384⟩,⟨384,640,256⟩,⟨512,768,256⟩] 26=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord115 : clear ⟨33,23,10,7⟩ [⟨460,642,224⟩,⟨520,724,252⟩,⟨240,328,112⟩,⟨336,464,160⟩,⟨384,544,192⟩,⟨192,320,128⟩,⟨256,384,128⟩] 27=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord113,chord114⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord116 : clear ⟨23,16,10,7⟩ [⟨260,362,126⟩,⟨120,164,56⟩,⟨168,232,80⟩,⟨192,272,96⟩,⟨96,160,64⟩,⟨128,192,64⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord112,chord115⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord117 : clear ⟨13,9,10,7⟩ [⟨60,82,28⟩,⟨84,116,40⟩,⟨96,136,48⟩,⟨48,80,32⟩,⟨64,96,32⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord111,chord116⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord118 : clear ⟨3,2,10,7⟩ [⟨42,58,20⟩,⟨48,68,24⟩,⟨24,40,16⟩,⟨32,48,16⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord110,chord117⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord119 : clear ⟨10,7,17,12⟩ [⟨140,198,70⟩,⟨84,116,40⟩,⟨96,136,48⟩,⟨48,80,32⟩,⟨64,96,32⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord120 : clear ⟨17,12,24,17⟩ [⟨238,338,120⟩,⟨280,396,140⟩,⟨168,232,80⟩,⟨192,272,96⟩,⟨96,160,64⟩,⟨128,192,64⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord121 : clear ⟨24,17,31,22⟩ [⟨336,478,170⟩,⟨476,676,240⟩,⟨560,792,280⟩,⟨336,464,160⟩,⟨384,544,192⟩,⟨192,320,128⟩,⟨256,384,128⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord122 : clear ⟨31,22,7,5⟩ [⟨336,478,170⟩,⟨476,676,240⟩,⟨560,792,280⟩,⟨336,464,160⟩,⟨384,544,192⟩,⟨192,320,128⟩,⟨256,384,128⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord123 : clear ⟨24,17,7,5⟩ [⟨238,338,120⟩,⟨280,396,140⟩,⟨168,232,80⟩,⟨192,272,96⟩,⟨96,160,64⟩,⟨128,192,64⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord121,chord122⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord124 : clear ⟨17,12,7,5⟩ [⟨140,198,70⟩,⟨84,116,40⟩,⟨96,136,48⟩,⟨48,80,32⟩,⟨64,96,32⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord120,chord123⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord125 : clear ⟨10,7,7,5⟩ [⟨42,58,20⟩,⟨48,68,24⟩,⟨24,40,16⟩,⟨32,48,16⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord119,chord124⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord126 : clear ⟨3,2,7,5⟩ [⟨24,34,12⟩,⟨12,20,8⟩,⟨16,24,8⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord118,chord125⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord127 : clear ⟨7,5,11,8⟩ [⟨56,82,30⟩,⟨48,68,24⟩,⟨24,40,16⟩,⟨32,48,16⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord128 : clear ⟨11,8,15,11⟩ [⟨88,130,48⟩,⟨112,164,60⟩,⟨96,136,48⟩,⟨48,80,32⟩,⟨64,96,32⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord129 : clear ⟨15,11,34,25⟩ [⟨570,838,308⟩,⟨240,356,132⟩,⟨352,520,192⟩,⟨448,656,240⟩,⟨384,544,192⟩,⟨192,320,128⟩,⟨256,384,128⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord130 : clear ⟨34,25,19,14⟩ [⟨570,838,308⟩,⟨240,356,132⟩,⟨352,520,192⟩,⟨448,656,240⟩,⟨384,544,192⟩,⟨192,320,128⟩,⟨256,384,128⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord131 : clear ⟨15,11,19,14⟩ [⟨120,178,66⟩,⟨176,260,96⟩,⟨224,328,120⟩,⟨192,272,96⟩,⟨96,160,64⟩,⟨128,192,64⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord129,chord130⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord132 : clear ⟨19,14,4,3⟩ [⟨120,178,66⟩,⟨176,260,96⟩,⟨224,328,120⟩,⟨192,272,96⟩,⟨96,160,64⟩,⟨128,192,64⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord133 : clear ⟨15,11,4,3⟩ [⟨88,130,48⟩,⟨112,164,60⟩,⟨96,136,48⟩,⟨48,80,32⟩,⟨64,96,32⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord131,chord132⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord134 : clear ⟨11,8,4,3⟩ [⟨56,82,30⟩,⟨48,68,24⟩,⟨24,40,16⟩,⟨32,48,16⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord128,chord133⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord135 : clear ⟨7,5,4,3⟩ [⟨24,34,12⟩,⟨12,20,8⟩,⟨16,24,8⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord127,chord134⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord136 : clear ⟨3,2,4,3⟩ [⟨6,10,4⟩,⟨8,12,4⟩] 32=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord126,chord135⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord137 : clear ⟨4,3,17,13⟩ [⟨104,158,60⟩,⟨144,220,84⟩,⟨160,248,96⟩,⟨64,112,48⟩,⟨96,160,64⟩,⟨128,192,64⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord138 : clear ⟨17,13,13,10⟩ [⟨104,158,60⟩,⟨144,220,84⟩,⟨160,248,96⟩,⟨64,112,48⟩,⟨96,160,64⟩,⟨128,192,64⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord139 : clear ⟨4,3,13,10⟩ [⟨72,110,42⟩,⟨80,124,48⟩,⟨32,56,24⟩,⟨48,80,32⟩,⟨64,96,32⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord137,chord138⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord140 : clear ⟨13,10,9,7⟩ [⟨72,110,42⟩,⟨80,124,48⟩,⟨32,56,24⟩,⟨48,80,32⟩,⟨64,96,32⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord141 : clear ⟨4,3,9,7⟩ [⟨40,62,24⟩,⟨16,28,12⟩,⟨24,40,16⟩,⟨32,48,16⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord139,chord140⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord142 : clear ⟨9,7,14,11⟩ [⟨90,142,56⟩,⟨80,124,48⟩,⟨32,56,24⟩,⟨48,80,32⟩,⟨64,96,32⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord143 : clear ⟨14,11,5,4⟩ [⟨90,142,56⟩,⟨80,124,48⟩,⟨32,56,24⟩,⟨48,80,32⟩,⟨64,96,32⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord144 : clear ⟨9,7,5,4⟩ [⟨40,62,24⟩,⟨16,28,12⟩,⟨24,40,16⟩,⟨32,48,16⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord142,chord143⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord145 : clear ⟨4,3,5,4⟩ [⟨8,14,6⟩,⟨12,20,8⟩,⟨16,24,8⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord141,chord144⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord146 : clear ⟨5,4,11,9⟩ [⟨60,98,40⟩,⟨20,36,16⟩,⟨32,56,24⟩,⟨48,80,32⟩,⟨64,96,32⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord147 : clear ⟨11,9,6,5⟩ [⟨60,98,40⟩,⟨20,36,16⟩,⟨32,56,24⟩,⟨48,80,32⟩,⟨64,96,32⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord148 : clear ⟨5,4,6,5⟩ [⟨10,18,8⟩,⟨16,28,12⟩,⟨24,40,16⟩,⟨32,48,16⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord146,chord147⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord149 : clear ⟨6,5,1,1⟩ [⟨10,18,8⟩,⟨16,28,12⟩,⟨24,40,16⟩,⟨32,48,16⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord150 : clear ⟨5,4,1,1⟩ [⟨8,14,6⟩,⟨12,20,8⟩,⟨16,24,8⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord148,chord149⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord151 : clear ⟨4,3,1,1⟩ [⟨6,10,4⟩,⟨8,12,4⟩] 32=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord145,chord150⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord152 : clear ⟨3,2,1,1⟩ [⟨4,6,2⟩] 33=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord136,chord151⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord153 : clear ⟨2,1,1,1⟩ [] 34=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord109,chord152⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord154 : clear ⟨1,1,5,6⟩ [⟨8,18,10⟩,⟨12,28,16⟩,⟨16,40,24⟩,⟨16,48,32⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord155 : clear ⟨5,6,9,11⟩ [⟨40,98,60⟩,⟨16,36,20⟩,⟨24,56,32⟩,⟨32,80,48⟩,⟨32,96,64⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord156 : clear ⟨9,11,4,5⟩ [⟨40,98,60⟩,⟨16,36,20⟩,⟨24,56,32⟩,⟨32,80,48⟩,⟨32,96,64⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord157 : clear ⟨5,6,4,5⟩ [⟨8,18,10⟩,⟨12,28,16⟩,⟨16,40,24⟩,⟨16,48,32⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord155,chord156⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord158 : clear ⟨1,1,4,5⟩ [⟨6,14,8⟩,⟨8,20,12⟩,⟨8,24,16⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord154,chord157⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord159 : clear ⟨4,5,11,14⟩ [⟨56,142,90⟩,⟨48,124,80⟩,⟨24,56,32⟩,⟨32,80,48⟩,⟨32,96,64⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord160 : clear ⟨11,14,7,9⟩ [⟨56,142,90⟩,⟨48,124,80⟩,⟨24,56,32⟩,⟨32,80,48⟩,⟨32,96,64⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord161 : clear ⟨4,5,7,9⟩ [⟨24,62,40⟩,⟨12,28,16⟩,⟨16,40,24⟩,⟨16,48,32⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord159,chord160⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord162 : clear ⟨7,9,10,13⟩ [⟨42,110,72⟩,⟨48,124,80⟩,⟨24,56,32⟩,⟨32,80,48⟩,⟨32,96,64⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord163 : clear ⟨10,13,13,17⟩ [⟨60,158,104⟩,⟨84,220,144⟩,⟨96,248,160⟩,⟨48,112,64⟩,⟨64,160,96⟩,⟨64,192,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord164 : clear ⟨13,17,3,4⟩ [⟨60,158,104⟩,⟨84,220,144⟩,⟨96,248,160⟩,⟨48,112,64⟩,⟨64,160,96⟩,⟨64,192,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord165 : clear ⟨10,13,3,4⟩ [⟨42,110,72⟩,⟨48,124,80⟩,⟨24,56,32⟩,⟨32,80,48⟩,⟨32,96,64⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord163,chord164⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord166 : clear ⟨7,9,3,4⟩ [⟨24,62,40⟩,⟨12,28,16⟩,⟨16,40,24⟩,⟨16,48,32⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord162,chord165⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord167 : clear ⟨4,5,3,4⟩ [⟨6,14,8⟩,⟨8,20,12⟩,⟨8,24,16⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord161,chord166⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord168 : clear ⟨1,1,3,4⟩ [⟨4,10,6⟩,⟨4,12,8⟩] 32=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord158,chord167⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord169 : clear ⟨3,4,14,19⟩ [⟨66,178,120⟩,⟨96,260,176⟩,⟨120,328,224⟩,⟨96,272,192⟩,⟨64,160,96⟩,⟨64,192,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord170 : clear ⟨14,19,25,34⟩ [⟨308,838,570⟩,⟨132,356,240⟩,⟨192,520,352⟩,⟨240,656,448⟩,⟨192,544,384⟩,⟨128,320,192⟩,⟨128,384,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord171 : clear ⟨25,34,11,15⟩ [⟨308,838,570⟩,⟨132,356,240⟩,⟨192,520,352⟩,⟨240,656,448⟩,⟨192,544,384⟩,⟨128,320,192⟩,⟨128,384,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord172 : clear ⟨14,19,11,15⟩ [⟨66,178,120⟩,⟨96,260,176⟩,⟨120,328,224⟩,⟨96,272,192⟩,⟨64,160,96⟩,⟨64,192,128⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord170,chord171⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord173 : clear ⟨3,4,11,15⟩ [⟨48,130,88⟩,⟨60,164,112⟩,⟨48,136,96⟩,⟨32,80,48⟩,⟨32,96,64⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord169,chord172⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord174 : clear ⟨11,15,8,11⟩ [⟨48,130,88⟩,⟨60,164,112⟩,⟨48,136,96⟩,⟨32,80,48⟩,⟨32,96,64⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord175 : clear ⟨3,4,8,11⟩ [⟨30,82,56⟩,⟨24,68,48⟩,⟨16,40,24⟩,⟨16,48,32⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord173,chord174⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord176 : clear ⟨8,11,5,7⟩ [⟨30,82,56⟩,⟨24,68,48⟩,⟨16,40,24⟩,⟨16,48,32⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord177 : clear ⟨3,4,5,7⟩ [⟨12,34,24⟩,⟨8,20,12⟩,⟨8,24,16⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord175,chord176⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord178 : clear ⟨5,7,22,31⟩ [⟨170,478,336⟩,⟨240,676,476⟩,⟨280,792,560⟩,⟨160,464,336⟩,⟨192,544,384⟩,⟨128,320,192⟩,⟨128,384,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord179 : clear ⟨22,31,17,24⟩ [⟨170,478,336⟩,⟨240,676,476⟩,⟨280,792,560⟩,⟨160,464,336⟩,⟨192,544,384⟩,⟨128,320,192⟩,⟨128,384,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord180 : clear ⟨5,7,17,24⟩ [⟨120,338,238⟩,⟨140,396,280⟩,⟨80,232,168⟩,⟨96,272,192⟩,⟨64,160,96⟩,⟨64,192,128⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord178,chord179⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord181 : clear ⟨17,24,12,17⟩ [⟨120,338,238⟩,⟨140,396,280⟩,⟨80,232,168⟩,⟨96,272,192⟩,⟨64,160,96⟩,⟨64,192,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord182 : clear ⟨5,7,12,17⟩ [⟨70,198,140⟩,⟨40,116,84⟩,⟨48,136,96⟩,⟨32,80,48⟩,⟨32,96,64⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord180,chord181⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord183 : clear ⟨12,17,7,10⟩ [⟨70,198,140⟩,⟨40,116,84⟩,⟨48,136,96⟩,⟨32,80,48⟩,⟨32,96,64⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord184 : clear ⟨5,7,7,10⟩ [⟨20,58,42⟩,⟨24,68,48⟩,⟨16,40,24⟩,⟨16,48,32⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord182,chord183⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord185 : clear ⟨7,10,30,43⟩ [⟨322,922,660⟩,⟨448,1284,920⟩,⟨504,1448,1040⟩,⟨224,656,480⟩,⟨320,928,672⟩,⟨384,1088,768⟩,⟨256,640,384⟩,⟨256,768,512⟩] 26=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord186 : clear ⟨30,43,23,33⟩ [⟨322,922,660⟩,⟨448,1284,920⟩,⟨504,1448,1040⟩,⟨224,656,480⟩,⟨320,928,672⟩,⟨384,1088,768⟩,⟨256,640,384⟩,⟨256,768,512⟩] 26=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord187 : clear ⟨7,10,23,33⟩ [⟨224,642,460⟩,⟨252,724,520⟩,⟨112,328,240⟩,⟨160,464,336⟩,⟨192,544,384⟩,⟨128,320,192⟩,⟨128,384,256⟩] 27=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord185,chord186⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord188 : clear ⟨23,33,16,23⟩ [⟨224,642,460⟩,⟨252,724,520⟩,⟨112,328,240⟩,⟨160,464,336⟩,⟨192,544,384⟩,⟨128,320,192⟩,⟨128,384,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord189 : clear ⟨7,10,16,23⟩ [⟨126,362,260⟩,⟨56,164,120⟩,⟨80,232,168⟩,⟨96,272,192⟩,⟨64,160,96⟩,⟨64,192,128⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord187,chord188⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord190 : clear ⟨16,23,9,13⟩ [⟨126,362,260⟩,⟨56,164,120⟩,⟨80,232,168⟩,⟨96,272,192⟩,⟨64,160,96⟩,⟨64,192,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord191 : clear ⟨7,10,9,13⟩ [⟨28,82,60⟩,⟨40,116,84⟩,⟨48,136,96⟩,⟨32,80,48⟩,⟨32,96,64⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord189,chord190⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord192 : clear ⟨9,13,2,3⟩ [⟨28,82,60⟩,⟨40,116,84⟩,⟨48,136,96⟩,⟨32,80,48⟩,⟨32,96,64⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord193 : clear ⟨7,10,2,3⟩ [⟨20,58,42⟩,⟨24,68,48⟩,⟨16,40,24⟩,⟨16,48,32⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord191,chord192⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord194 : clear ⟨5,7,2,3⟩ [⟨12,34,24⟩,⟨8,20,12⟩,⟨8,24,16⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord184,chord193⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord195 : clear ⟨3,4,2,3⟩ [⟨4,10,6⟩,⟨4,12,8⟩] 32=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord177,chord194⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord196 : clear ⟨1,1,2,3⟩ [⟨2,6,4⟩] 33=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord168,chord195⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord197 : clear ⟨2,3,9,14⟩ [⟨28,86,66⟩,⟨40,124,96⟩,⟨48,152,120⟩,⟨32,112,96⟩,⟨32,96,64⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord198 : clear ⟨9,14,16,25⟩ [⟨126,394,308⟩,⟨56,172,132⟩,⟨80,248,192⟩,⟨96,304,240⟩,⟨64,224,192⟩,⟨64,192,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord199 : clear ⟨16,25,23,36⟩ [⟨224,702,550⟩,⟨252,788,616⟩,⟨112,344,264⟩,⟨160,496,384⟩,⟨192,608,480⟩,⟨128,448,384⟩,⟨128,384,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord200 : clear ⟨23,36,7,11⟩ [⟨224,702,550⟩,⟨252,788,616⟩,⟨112,344,264⟩,⟨160,496,384⟩,⟨192,608,480⟩,⟨128,448,384⟩,⟨128,384,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord201 : clear ⟨16,25,7,11⟩ [⟨126,394,308⟩,⟨56,172,132⟩,⟨80,248,192⟩,⟨96,304,240⟩,⟨64,224,192⟩,⟨64,192,128⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord199,chord200⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord202 : clear ⟨9,14,7,11⟩ [⟨28,86,66⟩,⟨40,124,96⟩,⟨48,152,120⟩,⟨32,112,96⟩,⟨32,96,64⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord198,chord201⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord203 : clear ⟨2,3,7,11⟩ [⟨20,62,48⟩,⟨24,76,60⟩,⟨16,56,48⟩,⟨16,48,32⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord197,chord202⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord204 : clear ⟨7,11,12,19⟩ [⟨70,222,176⟩,⟨40,124,96⟩,⟨48,152,120⟩,⟨32,112,96⟩,⟨32,96,64⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord205 : clear ⟨12,19,17,27⟩ [⟨120,382,304⟩,⟨140,444,352⟩,⟨80,248,192⟩,⟨96,304,240⟩,⟨64,224,192⟩,⟨64,192,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord206 : clear ⟨17,27,22,35⟩ [⟨170,542,432⟩,⟨240,764,608⟩,⟨280,888,704⟩,⟨160,496,384⟩,⟨192,608,480⟩,⟨128,448,384⟩,⟨128,384,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord207 : clear ⟨22,35,5,8⟩ [⟨170,542,432⟩,⟨240,764,608⟩,⟨280,888,704⟩,⟨160,496,384⟩,⟨192,608,480⟩,⟨128,448,384⟩,⟨128,384,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord208 : clear ⟨17,27,5,8⟩ [⟨120,382,304⟩,⟨140,444,352⟩,⟨80,248,192⟩,⟨96,304,240⟩,⟨64,224,192⟩,⟨64,192,128⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord206,chord207⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord209 : clear ⟨12,19,5,8⟩ [⟨70,222,176⟩,⟨40,124,96⟩,⟨48,152,120⟩,⟨32,112,96⟩,⟨32,96,64⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord205,chord208⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord210 : clear ⟨7,11,5,8⟩ [⟨20,62,48⟩,⟨24,76,60⟩,⟨16,56,48⟩,⟨16,48,32⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord204,chord209⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord211 : clear ⟨2,3,5,8⟩ [⟨12,38,30⟩,⟨8,28,24⟩,⟨8,24,16⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord203,chord210⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord212 : clear ⟨5,8,8,13⟩ [⟨30,98,80⟩,⟨24,76,60⟩,⟨16,56,48⟩,⟨16,48,32⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord213 : clear ⟨8,13,11,18⟩ [⟨48,158,130⟩,⟨60,196,160⟩,⟨48,152,120⟩,⟨32,112,96⟩,⟨32,96,64⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord214 : clear ⟨11,18,25,41⟩ [⟨308,1010,828⟩,⟨132,436,360⟩,⟨192,632,520⟩,⟨240,784,640⟩,⟨192,608,480⟩,⟨128,448,384⟩,⟨128,384,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord215 : clear ⟨25,41,14,23⟩ [⟨308,1010,828⟩,⟨132,436,360⟩,⟨192,632,520⟩,⟨240,784,640⟩,⟨192,608,480⟩,⟨128,448,384⟩,⟨128,384,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord216 : clear ⟨11,18,14,23⟩ [⟨66,218,180⟩,⟨96,316,260⟩,⟨120,392,320⟩,⟨96,304,240⟩,⟨64,224,192⟩,⟨64,192,128⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord214,chord215⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord217 : clear ⟨14,23,3,5⟩ [⟨66,218,180⟩,⟨96,316,260⟩,⟨120,392,320⟩,⟨96,304,240⟩,⟨64,224,192⟩,⟨64,192,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord218 : clear ⟨11,18,3,5⟩ [⟨48,158,130⟩,⟨60,196,160⟩,⟨48,152,120⟩,⟨32,112,96⟩,⟨32,96,64⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord216,chord217⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord219 : clear ⟨8,13,3,5⟩ [⟨30,98,80⟩,⟨24,76,60⟩,⟨16,56,48⟩,⟨16,48,32⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord213,chord218⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord220 : clear ⟨5,8,3,5⟩ [⟨12,38,30⟩,⟨8,28,24⟩,⟨8,24,16⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord212,chord219⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord221 : clear ⟨2,3,3,5⟩ [⟨4,14,12⟩,⟨4,12,8⟩] 32=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord211,chord220⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord222 : clear ⟨3,5,13,22⟩ [⟨60,202,170⟩,⟨84,284,240⟩,⟨96,328,280⟩,⟨48,176,160⟩,⟨64,224,192⟩,⟨64,192,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord223 : clear ⟨13,22,23,39⟩ [⟨260,882,748⟩,⟨120,404,340⟩,⟨168,568,480⟩,⟨192,656,560⟩,⟨96,352,320⟩,⟨128,448,384⟩,⟨128,384,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord224 : clear ⟨23,39,33,56⟩ [⟨460,1562,1326⟩,⟨520,1764,1496⟩,⟨240,808,680⟩,⟨336,1136,960⟩,⟨384,1312,1120⟩,⟨192,704,640⟩,⟨256,896,768⟩,⟨256,768,512⟩] 26=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord225 : clear ⟨33,56,10,17⟩ [⟨460,1562,1326⟩,⟨520,1764,1496⟩,⟨240,808,680⟩,⟨336,1136,960⟩,⟨384,1312,1120⟩,⟨192,704,640⟩,⟨256,896,768⟩,⟨256,768,512⟩] 26=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord226 : clear ⟨23,39,10,17⟩ [⟨260,882,748⟩,⟨120,404,340⟩,⟨168,568,480⟩,⟨192,656,560⟩,⟨96,352,320⟩,⟨128,448,384⟩,⟨128,384,256⟩] 27=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord224,chord225⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord227 : clear ⟨13,22,10,17⟩ [⟨60,202,170⟩,⟨84,284,240⟩,⟨96,328,280⟩,⟨48,176,160⟩,⟨64,224,192⟩,⟨64,192,128⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord223,chord226⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord228 : clear ⟨3,5,10,17⟩ [⟨42,142,120⟩,⟨48,164,140⟩,⟨24,88,80⟩,⟨32,112,96⟩,⟨32,96,64⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord222,chord227⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord229 : clear ⟨10,17,17,29⟩ [⟨140,478,408⟩,⟨84,284,240⟩,⟨96,328,280⟩,⟨48,176,160⟩,⟨64,224,192⟩,⟨64,192,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord230 : clear ⟨17,29,7,12⟩ [⟨140,478,408⟩,⟨84,284,240⟩,⟨96,328,280⟩,⟨48,176,160⟩,⟨64,224,192⟩,⟨64,192,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord231 : clear ⟨10,17,7,12⟩ [⟨42,142,120⟩,⟨48,164,140⟩,⟨24,88,80⟩,⟨32,112,96⟩,⟨32,96,64⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord229,chord230⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord232 : clear ⟨3,5,7,12⟩ [⟨24,82,70⟩,⟨12,44,40⟩,⟨16,56,48⟩,⟨16,48,32⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord228,chord231⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord233 : clear ⟨7,12,11,19⟩ [⟨56,194,168⟩,⟨48,164,140⟩,⟨24,88,80⟩,⟨32,112,96⟩,⟨32,96,64⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord234 : clear ⟨11,19,15,26⟩ [⟨88,306,266⟩,⟨112,388,336⟩,⟨96,328,280⟩,⟨48,176,160⟩,⟨64,224,192⟩,⟨64,192,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord235 : clear ⟨15,26,19,33⟩ [⟨120,418,364⟩,⟨176,612,532⟩,⟨224,776,672⟩,⟨192,656,560⟩,⟨96,352,320⟩,⟨128,448,384⟩,⟨128,384,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord236 : clear ⟨19,33,4,7⟩ [⟨120,418,364⟩,⟨176,612,532⟩,⟨224,776,672⟩,⟨192,656,560⟩,⟨96,352,320⟩,⟨128,448,384⟩,⟨128,384,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord237 : clear ⟨15,26,4,7⟩ [⟨88,306,266⟩,⟨112,388,336⟩,⟨96,328,280⟩,⟨48,176,160⟩,⟨64,224,192⟩,⟨64,192,128⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord235,chord236⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord238 : clear ⟨11,19,4,7⟩ [⟨56,194,168⟩,⟨48,164,140⟩,⟨24,88,80⟩,⟨32,112,96⟩,⟨32,96,64⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord234,chord237⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord239 : clear ⟨7,12,4,7⟩ [⟨24,82,70⟩,⟨12,44,40⟩,⟨16,56,48⟩,⟨16,48,32⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord233,chord238⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord240 : clear ⟨3,5,4,7⟩ [⟨6,22,20⟩,⟨8,28,24⟩,⟨8,24,16⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord232,chord239⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord241 : clear ⟨4,7,17,30⟩ [⟨104,366,322⟩,⟨144,508,448⟩,⟨160,568,504⟩,⟨64,240,224⟩,⟨96,352,320⟩,⟨128,448,384⟩,⟨128,384,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord242 : clear ⟨17,30,13,23⟩ [⟨104,366,322⟩,⟨144,508,448⟩,⟨160,568,504⟩,⟨64,240,224⟩,⟨96,352,320⟩,⟨128,448,384⟩,⟨128,384,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord243 : clear ⟨4,7,13,23⟩ [⟨72,254,224⟩,⟨80,284,252⟩,⟨32,120,112⟩,⟨48,176,160⟩,⟨64,224,192⟩,⟨64,192,128⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord241,chord242⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord244 : clear ⟨13,23,9,16⟩ [⟨72,254,224⟩,⟨80,284,252⟩,⟨32,120,112⟩,⟨48,176,160⟩,⟨64,224,192⟩,⟨64,192,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord245 : clear ⟨4,7,9,16⟩ [⟨40,142,126⟩,⟨16,60,56⟩,⟨24,88,80⟩,⟨32,112,96⟩,⟨32,96,64⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord243,chord244⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord246 : clear ⟨9,16,5,9⟩ [⟨40,142,126⟩,⟨16,60,56⟩,⟨24,88,80⟩,⟨32,112,96⟩,⟨32,96,64⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord247 : clear ⟨4,7,5,9⟩ [⟨8,30,28⟩,⟨12,44,40⟩,⟨16,56,48⟩,⟨16,48,32⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord245,chord246⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord248 : clear ⟨5,9,1,2⟩ [⟨8,30,28⟩,⟨12,44,40⟩,⟨16,56,48⟩,⟨16,48,32⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord249 : clear ⟨4,7,1,2⟩ [⟨6,22,20⟩,⟨8,28,24⟩,⟨8,24,16⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord247,chord248⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord250 : clear ⟨3,5,1,2⟩ [⟨4,14,12⟩,⟨4,12,8⟩] 32=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord240,chord249⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord251 : clear ⟨2,3,1,2⟩ [⟨2,6,4⟩] 33=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord221,chord250⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord252 : clear ⟨1,1,1,2⟩ [] 34=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord196,chord251⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord253 : clear ⟨1,0,5,1⟩ [⟨8,2,0⟩,⟨12,4,0⟩,⟨16,8,0⟩] 31=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord254 : clear ⟨5,1,9,2⟩ [⟨40,18,2⟩,⟨16,4,0⟩,⟨24,8,0⟩,⟨32,16,0⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord255 : clear ⟨9,2,4,1⟩ [⟨40,18,2⟩,⟨16,4,0⟩,⟨24,8,0⟩,⟨32,16,0⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord256 : clear ⟨5,1,4,1⟩ [⟨8,2,0⟩,⟨12,4,0⟩,⟨16,8,0⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord254,chord255⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord257 : clear ⟨1,0,4,1⟩ [⟨6,2,0⟩,⟨8,4,0⟩] 32=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord253,chord256⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord258 : clear ⟨4,1,11,3⟩ [⟨56,30,4⟩,⟨48,28,4⟩,⟨24,8,0⟩,⟨32,16,0⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord259 : clear ⟨11,3,7,2⟩ [⟨56,30,4⟩,⟨48,28,4⟩,⟨24,8,0⟩,⟨32,16,0⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord260 : clear ⟨4,1,7,2⟩ [⟨24,14,2⟩,⟨12,4,0⟩,⟨16,8,0⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord258,chord259⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord261 : clear ⟨7,2,10,3⟩ [⟨42,26,4⟩,⟨48,28,4⟩,⟨24,8,0⟩,⟨32,16,0⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord262 : clear ⟨10,3,13,4⟩ [⟨60,38,6⟩,⟨84,52,8⟩,⟨96,56,8⟩,⟨48,16,0⟩,⟨64,32,0⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord263 : clear ⟨13,4,29,9⟩ [⟨416,258,40⟩,⟨156,100,16⟩,⟨240,152,24⟩,⟨336,208,32⟩,⟨384,224,32⟩,⟨192,64,0⟩,⟨256,128,0⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord264 : clear ⟨29,9,16,5⟩ [⟨416,258,40⟩,⟨156,100,16⟩,⟨240,152,24⟩,⟨336,208,32⟩,⟨384,224,32⟩,⟨192,64,0⟩,⟨256,128,0⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord265 : clear ⟨13,4,16,5⟩ [⟨78,50,8⟩,⟨120,76,12⟩,⟨168,104,16⟩,⟨192,112,16⟩,⟨96,32,0⟩,⟨128,64,0⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord263,chord264⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord266 : clear ⟨16,5,3,1⟩ [⟨78,50,8⟩,⟨120,76,12⟩,⟨168,104,16⟩,⟨192,112,16⟩,⟨96,32,0⟩,⟨128,64,0⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord267 : clear ⟨13,4,3,1⟩ [⟨60,38,6⟩,⟨84,52,8⟩,⟨96,56,8⟩,⟨48,16,0⟩,⟨64,32,0⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord265,chord266⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord268 : clear ⟨10,3,3,1⟩ [⟨42,26,4⟩,⟨48,28,4⟩,⟨24,8,0⟩,⟨32,16,0⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord262,chord267⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord269 : clear ⟨7,2,3,1⟩ [⟨24,14,2⟩,⟨12,4,0⟩,⟨16,8,0⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord261,chord268⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord270 : clear ⟨4,1,3,1⟩ [⟨6,2,0⟩,⟨8,4,0⟩] 32=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord260,chord269⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord271 : clear ⟨1,0,3,1⟩ [⟨4,2,0⟩] 33=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord257,chord270⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord272 : clear ⟨3,1,14,5⟩ [⟨66,46,8⟩,⟨96,68,12⟩,⟨120,88,16⟩,⟨96,80,16⟩,⟨64,32,0⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord273 : clear ⟨14,5,25,9⟩ [⟨308,222,40⟩,⟨132,92,16⟩,⟨192,136,24⟩,⟨240,176,32⟩,⟨192,160,32⟩,⟨128,64,0⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord274 : clear ⟨25,9,11,4⟩ [⟨308,222,40⟩,⟨132,92,16⟩,⟨192,136,24⟩,⟨240,176,32⟩,⟨192,160,32⟩,⟨128,64,0⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord275 : clear ⟨14,5,11,4⟩ [⟨66,46,8⟩,⟨96,68,12⟩,⟨120,88,16⟩,⟨96,80,16⟩,⟨64,32,0⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord273,chord274⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord276 : clear ⟨3,1,11,4⟩ [⟨48,34,6⟩,⟨60,44,8⟩,⟨48,40,8⟩,⟨32,16,0⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord272,chord275⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord277 : clear ⟨11,4,8,3⟩ [⟨48,34,6⟩,⟨60,44,8⟩,⟨48,40,8⟩,⟨32,16,0⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord278 : clear ⟨3,1,8,3⟩ [⟨30,22,4⟩,⟨24,20,4⟩,⟨16,8,0⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord276,chord277⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord279 : clear ⟨8,3,13,5⟩ [⟨80,62,12⟩,⟨60,44,8⟩,⟨48,40,8⟩,⟨32,16,0⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord280 : clear ⟨13,5,5,2⟩ [⟨80,62,12⟩,⟨60,44,8⟩,⟨48,40,8⟩,⟨32,16,0⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord281 : clear ⟨8,3,5,2⟩ [⟨30,22,4⟩,⟨24,20,4⟩,⟨16,8,0⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord279,chord280⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord282 : clear ⟨3,1,5,2⟩ [⟨12,10,2⟩,⟨8,4,0⟩] 32=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord278,chord281⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord283 : clear ⟨5,2,22,9⟩ [⟨170,138,28⟩,⟨240,196,40⟩,⟨280,232,48⟩,⟨160,144,32⟩,⟨192,160,32⟩,⟨128,64,0⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord284 : clear ⟨22,9,17,7⟩ [⟨170,138,28⟩,⟨240,196,40⟩,⟨280,232,48⟩,⟨160,144,32⟩,⟨192,160,32⟩,⟨128,64,0⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord285 : clear ⟨5,2,17,7⟩ [⟨120,98,20⟩,⟨140,116,24⟩,⟨80,72,16⟩,⟨96,80,16⟩,⟨64,32,0⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord283,chord284⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord286 : clear ⟨17,7,12,5⟩ [⟨120,98,20⟩,⟨140,116,24⟩,⟨80,72,16⟩,⟨96,80,16⟩,⟨64,32,0⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord287 : clear ⟨5,2,12,5⟩ [⟨70,58,12⟩,⟨40,36,8⟩,⟨48,40,8⟩,⟨32,16,0⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord285,chord286⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord288 : clear ⟨12,5,7,3⟩ [⟨70,58,12⟩,⟨40,36,8⟩,⟨48,40,8⟩,⟨32,16,0⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord289 : clear ⟨5,2,7,3⟩ [⟨20,18,4⟩,⟨24,20,4⟩,⟨16,8,0⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord287,chord288⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord290 : clear ⟨7,3,30,13⟩ [⟨322,278,60⟩,⟨448,388,84⟩,⟨504,440,96⟩,⟨224,208,48⟩,⟨320,288,64⟩,⟨384,320,64⟩,⟨256,128,0⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord291 : clear ⟨30,13,23,10⟩ [⟨322,278,60⟩,⟨448,388,84⟩,⟨504,440,96⟩,⟨224,208,48⟩,⟨320,288,64⟩,⟨384,320,64⟩,⟨256,128,0⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord292 : clear ⟨7,3,23,10⟩ [⟨224,194,42⟩,⟨252,220,48⟩,⟨112,104,24⟩,⟨160,144,32⟩,⟨192,160,32⟩,⟨128,64,0⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord290,chord291⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord293 : clear ⟨23,10,16,7⟩ [⟨224,194,42⟩,⟨252,220,48⟩,⟨112,104,24⟩,⟨160,144,32⟩,⟨192,160,32⟩,⟨128,64,0⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord294 : clear ⟨7,3,16,7⟩ [⟨126,110,24⟩,⟨56,52,12⟩,⟨80,72,16⟩,⟨96,80,16⟩,⟨64,32,0⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord292,chord293⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord295 : clear ⟨16,7,25,11⟩ [⟨288,254,56⟩,⟨252,220,48⟩,⟨112,104,24⟩,⟨160,144,32⟩,⟨192,160,32⟩,⟨128,64,0⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord296 : clear ⟨25,11,9,4⟩ [⟨288,254,56⟩,⟨252,220,48⟩,⟨112,104,24⟩,⟨160,144,32⟩,⟨192,160,32⟩,⟨128,64,0⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord297 : clear ⟨16,7,9,4⟩ [⟨126,110,24⟩,⟨56,52,12⟩,⟨80,72,16⟩,⟨96,80,16⟩,⟨64,32,0⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord295,chord296⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord298 : clear ⟨7,3,9,4⟩ [⟨28,26,6⟩,⟨40,36,8⟩,⟨48,40,8⟩,⟨32,16,0⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord294,chord297⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord299 : clear ⟨9,4,20,9⟩ [⟨198,178,40⟩,⟨72,68,16⟩,⟨112,104,24⟩,⟨160,144,32⟩,⟨192,160,32⟩,⟨128,64,0⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord300 : clear ⟨20,9,11,5⟩ [⟨198,178,40⟩,⟨72,68,16⟩,⟨112,104,24⟩,⟨160,144,32⟩,⟨192,160,32⟩,⟨128,64,0⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord301 : clear ⟨9,4,11,5⟩ [⟨36,34,8⟩,⟨56,52,12⟩,⟨80,72,16⟩,⟨96,80,16⟩,⟨64,32,0⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord299,chord300⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord302 : clear ⟨11,5,2,1⟩ [⟨36,34,8⟩,⟨56,52,12⟩,⟨80,72,16⟩,⟨96,80,16⟩,⟨64,32,0⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord303 : clear ⟨9,4,2,1⟩ [⟨28,26,6⟩,⟨40,36,8⟩,⟨48,40,8⟩,⟨32,16,0⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord301,chord302⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord304 : clear ⟨7,3,2,1⟩ [⟨20,18,4⟩,⟨24,20,4⟩,⟨16,8,0⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord298,chord303⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord305 : clear ⟨5,2,2,1⟩ [⟨12,10,2⟩,⟨8,4,0⟩] 32=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord289,chord304⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord306 : clear ⟨3,1,2,1⟩ [⟨4,2,0⟩] 33=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord282,chord305⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
theorem chord307 : clear ⟨1,0,2,1⟩ [] 34=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord271,chord306⟩))
def identityCell:Cell:=⟨1,0,0,1⟩
theorem checked_four_cones:cones identityCell 34 2=true:=by
  simp only [cones,Bool.and_eq_true]
  exact ⟨⟨chord54,chord153⟩,⟨chord252,chord307⟩⟩
theorem leaves_chord_band {a b:ℝ} (A:0≤a) (B:0≤b) (e:ℝ):¬Survives a b e 34:=by
  simpa only [identityCell,Cell.x,Cell.y,Nat.cast_zero,Nat.cast_one,zero_mul,one_mul,add_zero,zero_add] using
    (cones_sound 2 34 identityCell (e:=e) A B checked_four_cones)
end MinkowskiSeparation.ChordOscillation
end

section
-- CapturedTuple
namespace CapturedTuple
open Set OMA.S_oeis_a048820
lemma minkRange {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) :
    ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1 := by
  have low (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
      ∃ t ∈ Icc (0 : ℝ) 1, f x = f t / 2 := by
    have hd : 0 < 1 - x := by linarith
    let t := x / (1 - x)
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hx0 hd.le, (div_le_iff₀ hd).2 (by linarith)⟩
    refine ⟨t, ht, ?_⟩
    have he : t / (1 + t) = x := by
      apply (div_eq_iff (by linarith [ht.1] : 1 + t ≠ 0)).2
      dsimp [t]; field_simp; ring
    simpa only [he] using hf.2.2.2.2 t ht
  obtain ⟨m, hm, hm'⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by norm_num)) hf.1
  have mx := isMaxOn_iff.mp hm'
  have hle1 : ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ 1 := by
    suffices h : f m ≤ 1 from fun x hx => (mx x hx).trans h
    by_cases hh : m ≤ 1 / 2
    · obtain ⟨t, ht, he⟩ := low m hm.1 hh
      linarith [mx t ht]
    · obtain ⟨t, ht, he⟩ := low (1 - m) (by linarith [hm.2]) (by linarith)
      have hmst := mx (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      linarith [hf.2.2.2.1 m hm, hf.2.2.2.1 t ht]
  intro x hx
  have h1 := hle1 x hx
  have h2 := hle1 (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hs := hf.2.2.2.1 x hx
  exact ⟨by linarith, h1⟩
abbrev Cell := ℕ × ℕ × ℕ × ℕ × ℕ
def left (u : Cell) : Cell := ⟨u.1,u.2.1,u.1+u.2.2.1,u.2.1+u.2.2.2.1,2*u.2.2.2.2⟩
def right (u : Cell) : Cell := ⟨u.1+u.2.2.1,u.2.1+u.2.2.2.1,u.2.2.1,u.2.2.2.1,2*u.2.2.2.2+1⟩
def possible (n : ℕ) (u : Cell) : Bool :=
  decide (u.2.2.2.2*(12*u.2.2.2.1-5*u.2.2.1) ≤ 2^n*(4*u.2.2.2.1+u.2.2.1) ∧
    2^n*(4*u.2.1+u.1) ≤ (u.2.2.2.2+1)*(12*u.2.1-5*u.1))
def live : ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
    Nat.rec [(0,1,1,1,0)] fun n prev =>
      (prev.flatMap fun (a,b,c,d,j) =>
        [(a,b,a+c,b+d,2*j),(a+c,b+d,c,d,2*j+1)]).filter fun (a,b,c,d,j) =>
        decide (j*(12*d-5*c) ≤ 2^(n+1)*(4*d+c) ∧
          2^(n+1)*(4*b+a) ≤ (j+1)*(12*b-5*a))
def encodes (f : ℝ → ℝ) (x : ℝ) (n : ℕ) (u : Cell) : Prop :=
  0<u.2.1 ∧ 0<u.2.2.2.1 ∧ u.1≤u.2.1 ∧ u.2.2.1≤u.2.2.2.1 ∧ u.1*u.2.2.2.1≤u.2.1*u.2.2.1 ∧
  ∃ z ∈ Icc (0:ℝ) 1,
    (1-z)*((u.1:ℝ)-x*u.2.1)+z*((u.2.2.1:ℝ)-x*u.2.2.2.1)=0 ∧
    (2:ℝ)^n*f x = u.2.2.2.2 + f z
theorem splitParam (f : ℝ → ℝ) (hf : IsMinkowskiQuestionMark f)
    (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) :
    (∃ t ∈ Icc (0:ℝ) 1, z*(1+t)=t ∧ 2*f z=f t) ∨
    (∃ t ∈ Icc (0:ℝ) 1, z*(2-t)=1 ∧ 2*f z=1+f t) := by
  have lower (v : ℝ) (h : v ∈ Icc (0:ℝ) (1/2)) :
      ∃ t ∈ Icc (0:ℝ) 1, v*(1+t)=t ∧ 2*f v=f t := by
    have hpos : 0<1-v := by linarith [h.2]
    let t := v/(1-v)
    have ht : t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg h.1 hpos.le,
      (div_le_one hpos).2 (by linarith [h.2])⟩
    have mult : t*(1-v)=v := div_mul_cancel₀ _ hpos.ne'
    have prod : v*(1+t)=t := by nlinarith
    have back : t/(1+t)=v := (div_eq_iff (by linarith [ht.1])).2 prod.symm
    have hv := hf.2.2.2.2 t ht
    rw [back] at hv
    exact ⟨t,ht,prod,by linarith⟩
  by_cases h : z≤1/2
  · exact Or.inl (lower z ⟨hz.1,h⟩)
  · obtain ⟨t,ht,prod,value⟩ := lower (1-z) ⟨by linarith [hz.2],by linarith⟩
    exact Or.inr ⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,
      by nlinarith,by linarith [hf.2.2.2.1 z hz,hf.2.2.2.1 t ht]⟩
theorem refineCell {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {x : ℝ} {n : ℕ} {u : Cell} (h : encodes f x n u) :
    encodes f x (n+1) (left u) ∨ encodes f x (n+1) (right u) := by
  obtain ⟨hb,hd,ha,hc,ordered,z,hz,bal,value⟩ := h
  rcases splitParam f hf z hz with ⟨t,ht,prod,out⟩|⟨t,ht,prod,out⟩
  · left
    refine ⟨hb,by dsimp [left];omega,ha,Nat.add_le_add ha hc,?_,t,ht,?_,?_⟩
    · dsimp [left]; nlinarith
    · dsimp [left]; push_cast
      linear_combination (1+t)*bal + ((u.1:ℝ)-x*u.2.1-((u.2.2.1:ℝ)-x*u.2.2.2.1))*prod
    · dsimp [left]; push_cast; rw [pow_succ]
      linear_combination 2*value + out
  · right
    refine ⟨by dsimp [right];omega,hd,Nat.add_le_add ha hc,hc,?_,t,ht,?_,?_⟩
    · dsimp [right]; nlinarith
    · dsimp [right]; push_cast
      linear_combination (2-t)*bal + ((u.1:ℝ)-x*u.2.1-((u.2.2.1:ℝ)-x*u.2.2.2.1))*prod
    · dsimp [right]; push_cast; rw [pow_succ]
      linear_combination 2*value + out
theorem bounds {f : ℝ → ℝ} {x : ℝ} {n : ℕ} {u : Cell}
    (h : encodes f x n u) : (u.1:ℝ) ≤ x*u.2.1 ∧ x*u.2.2.2.1 ≤ u.2.2.1 := by
  obtain ⟨hb,hd,_,_,order,z,hz,eq,_⟩ := h
  have bp : 0 < (u.2.1:ℝ) := by exact_mod_cast hb
  have dp : 0 < (u.2.2.2.1:ℝ) := by exact_mod_cast hd
  have ord : (u.1:ℝ)*u.2.2.2.1 ≤ (u.2.1:ℝ)*u.2.2.1 := by exact_mod_cast order
  let l : ℝ := u.1-x*u.2.1
  let r : ℝ := u.2.2.1-x*u.2.2.2.1
  have ord' : u.2.2.2.1*l ≤ u.2.1*r := by dsimp [l,r]; nlinarith
  have avg : (1-z)*l+z*r=0 := eq
  have z0 := hz.1
  have z1 := hz.2
  constructor
  · by_contra! lt
    have lp : 0<l := sub_pos.mpr lt
    have rp : 0<r := pos_of_mul_pos_right ((mul_pos dp lp).trans_le ord') bp.le
    by_cases zero : z=0
    · subst z; simp at avg; linarith
    · nlinarith [mul_pos (lt_of_le_of_ne z0 (Ne.symm zero)) rp, mul_nonneg (sub_nonneg.mpr z1) lp.le]
  · by_contra! lt
    have rn : r<0 := sub_neg.mpr lt
    have ln : l<0 := neg_of_mul_neg_right (ord'.trans_lt (mul_neg_of_pos_of_neg bp rn)) dp.le
    by_cases one : z=1
    · subst z; simp at avg; linarith
    · nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr (lt_of_le_of_ne z1 one)) ln,
        mul_nonpos_of_nonneg_of_nonpos z0 rn.le]
theorem checkPossible {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (cross : f x = (4+x)/(12-5*x))
    {n : ℕ} {u : Cell} (h : encodes f x n u) : possible n u = true := by
  obtain ⟨blo,dhi⟩ := bounds h
  obtain ⟨hb,hd,ha,hc,_,z,hz,_,val⟩ := h
  have pos := (minkRange hf x hx).1
  obtain ⟨flo,fhi⟩ := minkRange hf z hz
  have eq : f x*(12-5*x) = 4+x := (eq_div_iff (show (12:ℝ)-5*x ≠ 0 by linarith [hx.2])).mp cross
  have lb : 4*u.2.1+(u.1:ℝ) ≤ f x*(12*u.2.1-5*u.1) := by
    nlinarith [mul_nonneg pos (sub_nonneg.mpr blo),congrArg (· * (u.2.1:ℝ)) eq]
  have ub : f x*(12*u.2.2.2.1-5*u.2.2.1) ≤ 4*u.2.2.2.1+(u.2.2.1:ℝ) := by
    nlinarith [mul_nonneg pos (sub_nonneg.mpr dhi),congrArg (· * (u.2.2.2.1:ℝ)) eq]
  have ba : 5*u.1 ≤ 12*u.2.1 := by omega
  have dc : 5*u.2.2.1 ≤ 12*u.2.2.2.1 := by omega
  have ba' : (0:ℝ) ≤ 12*u.2.1-5*u.1 := sub_nonneg.mpr (by exact_mod_cast ba)
  have dc' : (0:ℝ) ≤ 12*u.2.2.2.1-5*u.2.2.1 := sub_nonneg.mpr (by exact_mod_cast dc)
  have p : (0:ℝ) ≤ 2^n := by positivity
  have low : (u.2.2.2.2:ℝ)*(12*u.2.2.2.1-5*u.2.2.1) ≤ 2^n*(4*u.2.2.2.1+u.2.2.1) := calc
    _ ≤ (2^n*f x)*(12*u.2.2.2.1-5*u.2.2.1) := mul_le_mul_of_nonneg_right (by linarith) dc'
    _ = 2^n*(f x*(12*u.2.2.2.1-5*u.2.2.1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ub p
  have high : (2:ℝ)^n*(4*u.2.1+u.1) ≤ (u.2.2.2.2+1)*(12*u.2.1-5*u.1) := calc
    _ ≤ 2^n*(f x*(12*u.2.1-5*u.1)) := mul_le_mul_of_nonneg_left lb p
    _ = (2^n*f x)*(12*u.2.1-5*u.1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) ba'
  unfold possible
  apply decide_eq_true
  constructor
  · exact_mod_cast (show (u.2.2.2.2:ℝ)*((12*u.2.2.2.1-5*u.2.2.1 : ℕ):ℝ) ≤ 2^n*(4*u.2.2.2.1+u.2.2.1) by
      push_cast [Nat.cast_sub dc];exact low)
  · exact_mod_cast (show (2:ℝ)^n*(4*u.2.1+u.1) ≤ ((u.2.2.2.2:ℝ)+1)*((12*u.2.1-5*u.1 : ℕ):ℝ) by
      push_cast [Nat.cast_sub ba];exact high)
theorem crossing_survives {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (cross : f x = (4+x)/(12-5*x)) (n : ℕ) :
    ∃ u ∈ live n, encodes f x n u := by
  induction n with
  | zero =>
    exact ⟨⟨0,1,1,1,0⟩,by simp [live],by
      refine ⟨by decide,by decide,by decide,by decide,by decide,x,hx,?_,?_⟩ <;> simp <;> ring⟩
  | succ n ih =>
    obtain ⟨u,hu,h⟩ := ih
    rcases u with ⟨a,b,c,d,j⟩
    rcases refineCell hf h with hl|hr
    · exact ⟨left (a,b,c,d,j),List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨(a,b,c,d,j),hu,by simp [left,right]⟩,checkPossible hf hx cross hl⟩,hl⟩
    · exact ⟨right (a,b,c,d,j),List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨(a,b,c,d,j),hu,by simp [left,right]⟩,checkPossible hf hx cross hr⟩,hr⟩
end CapturedTuple
open CapturedTuple OMA.S_oeis_a048820
theorem CapturedTuple.cover {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ} (hx : x∈Set.Icc 0 1) (hit : f x=(4+x)/(12-5*x)) (n : ℕ) :
    ∃ u∈live n,(u.2.2.2.2:ℝ)≤2^n*f x ∧ 2^n*f x≤u.2.2.2.2+1 := by
  change ∃ u ∈ live n, (u.2.2.2.2:ℝ) ≤ 2^n*f x ∧ 2^n*f x ≤ u.2.2.2.2+1
  obtain ⟨u,hu,_,_,_,_,_,z,hz,_,eq⟩ := crossing_survives hf hx hit n
  have bound := minkRange hf z hz
  exact ⟨u,hu,by linarith [bound.1],by linarith [bound.2]⟩
end

section
-- DyadicMesh
namespace MinkowskiLocalSlopes.Mesh
open Set OMA.S_oeis_a048820
abbrev Frac := ℕ×ℕ
def add (v w : Frac) : Frac := (v.1+w.1,v.2+w.2)
def vertex : ℕ→ℕ→Frac
  | 0,j=>if j=0 then (0,1) else (1,1)
  | n+1,j=>if j%2=0 then vertex n (j/2) else add (vertex n (j/2)) (vertex n (j/2+1))
theorem even_vertex (n j : ℕ) : vertex (n+1) (2*j)=vertex n j := by simp [vertex]
theorem odd_vertex (n j : ℕ) : vertex (n+1) (2*j+1)=add (vertex n j) (vertex n (j+1)) := by
  have div : (2*j+1)/2=j := by omega
  simp [vertex,div,Nat.add_mod]
def cell (n j : ℕ) : CapturedTuple.Cell :=
  ((vertex n j).1,(vertex n j).2,(vertex n (j+1)).1,(vertex n (j+1)).2,j)
theorem left_child (n j : ℕ) : CapturedTuple.left (cell n j)=cell (n+1) (2*j) := by
  simp [cell,CapturedTuple.left,even_vertex,odd_vertex,add]
theorem right_child (n j : ℕ) : CapturedTuple.right (cell n j)=cell (n+1) (2*j+1) := by
  have id : 2*j+1+1=2*(j+1) := by omega
  simp [cell,CapturedTuple.right,even_vertex,odd_vertex,id,add]
theorem cover {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) (n : ℕ) :
    ∃ j<2^n,CapturedTuple.encodes f x n (cell n j) := by
  induction n with
  | zero =>
    refine ⟨0,by decide,by
      change CapturedTuple.encodes f x 0 (0,1,1,1,0)
      refine ⟨by decide,by decide,by decide,by decide,by decide,x,hx,?_,?_⟩ <;> simp <;> ring⟩
  | succ n ih =>
    obtain ⟨j,lt,enc⟩:=ih
    rcases CapturedTuple.refineCell hf enc with lo|hi
    · exact ⟨2*j,by rw [pow_succ];omega,left_child n j ▸ lo⟩
    · exact ⟨2*j+1,by rw [pow_succ];omega,right_child n j ▸ hi⟩
theorem positive (n j : ℕ) : 0<(vertex n j).2 := by
  induction n generalizing j with
  | zero=>simp [vertex];split <;> decide
  | succ n ih=>
    rw [vertex];split
    · exact ih _
    · exact add_pos (ih _) (ih _)
theorem oriented (n j : ℕ) (lt : j<2^n) :
    (vertex n j).2*(vertex n (j+1)).1=(vertex n j).1*(vertex n (j+1)).2+1 := by
  induction n generalizing j with
  | zero=>have z : j=0 := by simpa using lt
          subst j;decide
  | succ n ih=>
    have bound : j/2<2^n := by rw [pow_succ] at lt;omega
    have det:=ih (j/2) bound
    rcases Nat.mod_two_eq_zero_or_one j with even|odd
    · have j0 : j=2*(j/2) := by omega
      have j1 : j+1=2*(j/2)+1 := by omega
      rw [(congrArg (vertex (n+1)) j1).trans (odd_vertex n _),(congrArg (vertex (n+1)) j0).trans (even_vertex n _)]
      simp only [add];nlinarith only [det]
    · have j0 : j=2*(j/2)+1 := by omega
      have j1 : j+1=2*(j/2+1) := by omega
      rw [(congrArg (vertex (n+1)) j1).trans (even_vertex n _),(congrArg (vertex (n+1)) j0).trans (odd_vertex n _)]
      simp only [add];nlinarith only [det]
noncomputable def point (n j : ℕ) : ℝ := (vertex n j).1/(vertex n j).2
theorem width (n j : ℕ) (lt : j<2^n) :
    point n (j+1)-point n j=1/((vertex n j).2*(vertex n (j+1)).2:ℝ) := by
  have h : ((vertex n j).2:ℝ)*(vertex n (j+1)).1=(vertex n j).1*(vertex n (j+1)).2+1 := by exact_mod_cast oriented n j lt
  have a : ((vertex n j).2:ℝ)≠0 := by exact_mod_cast (positive n j).ne'
  have b : ((vertex n (j+1)).2:ℝ)≠0 := by exact_mod_cast (positive n (j+1)).ne'
  unfold point
  field_simp [a,b]
  linarith
theorem locate {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) (n : ℕ) :
    ∃ j<2^n,point n j≤x ∧ x≤point n (j+1) ∧ (j:ℝ)≤(2:ℝ)^n*f x ∧ (2:ℝ)^n*f x≤j+1 := by
  obtain ⟨j,lt,enc⟩:=cover hf hx n
  obtain ⟨lo,hi⟩:=CapturedTuple.bounds enc
  obtain ⟨_,_,_,_,_,w,hw,_,e⟩:=enc
  obtain ⟨wl,wr⟩:=CapturedTuple.minkRange hf w hw
  change (2:ℝ)^n*f x=j+f w at e
  have bp : 0<((vertex n j).2:ℝ) := by exact_mod_cast positive n j
  have dp : 0<((vertex n (j+1)).2:ℝ) := by exact_mod_cast positive n (j+1)
  exact ⟨j,lt,(div_le_iff₀ bp).mpr lo,(le_div_iff₀ dp).mpr hi,by linarith,by linarith⟩
end MinkowskiLocalSlopes.Mesh
end

section
-- CenterGrowth
namespace MinkowskiLocalSlopes.Mesh
def den (n j : ℕ) := (vertex n j).2
end MinkowskiLocalSlopes.Mesh
end

section
-- RareDigits
namespace MinkowskiLocalSlopes.Mesh.Blocks
open Set Finset OMA.S_oeis_a048820
noncomputable def indexAt (y : ℝ) (n : ℕ) : ℕ := ⌊(2:ℝ)^n*y⌋₊
end MinkowskiLocalSlopes.Mesh.Blocks
end

section
-- DyadicOrbit
open private OMA.R_oeis_a048820_R1.branch_value from OMAReductions.R_oeis_a048820_R1
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820
theorem ordered (n : ℕ) {j k : ℕ} (jk : j≤k) (kb : k≤2^n) : point n j≤point n k := by
  induction k with
  | zero=>have h : j=0 := by omega
          simp [h]
  | succ k ih=>
    rcases Nat.eq_or_lt_of_le jk with rfl|lt
    · rfl
    · have pos : 0<(1:ℝ)/((vertex n k).2*(vertex n (k+1)).2:ℝ) := by
        have a : (0:ℝ)<(vertex n k).2 := by exact_mod_cast positive n k
        have b : (0:ℝ)<(vertex n (k+1)).2 := by exact_mod_cast positive n (k+1)
        exact div_pos zero_lt_one (mul_pos a b)
      have w:=width n k (by omega)
      exact (ih (by omega) (by omega)).trans (by linarith)
theorem increasing {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) : MonotoneOn f (Icc (0:ℝ) 1) := by
  intro a ha b hb le
  rcases le.eq_or_lt with rfl|lt
  · rfl
  by_contra! down
  obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt (2/(f a-f b)) (show (1:ℝ)<2 by norm_num)
  have gap:= (div_lt_iff₀ (sub_pos.mpr down)).mp hn
  obtain ⟨j,jb,aj,_,_,high⟩:=locate hf ha n
  obtain ⟨k,_,_,bk,low,_⟩:=locate hf hb n
  have ranks : (k:ℝ)+1<j := by linarith
  have ord : k+1≤j := by exact_mod_cast ranks.le
  exact (not_le.mpr lt) (bk.trans ((ordered n ord jb.le).trans aj))
end MinkowskiLocalSlopes.Mesh.Orbit
end

section
-- DyadicFiber
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820
theorem den_sum (n j : ℕ) (jb : j<2^n) : n+2≤(vertex n j).2+(vertex n (j+1)).2 := by
  induction n generalizing j with
  | zero=>have z : j=0 := by simpa using jb
          subst j;decide
  | succ n ih=>
    have under : j/2<2^n := by rw [pow_succ] at jb;omega
    have prev:=ih (j/2) under
    have pl:=positive n (j/2)
    have pr:=positive n (j/2+1)
    rcases Nat.mod_two_eq_zero_or_one j with h|h
    · have z : j=2*(j/2) := by omega
      have z' : j+1=2*(j/2)+1 := by omega
      rw [(congrArg (vertex (n+1)) z').trans (odd_vertex n _),(congrArg (vertex (n+1)) z).trans (even_vertex n _)]
      dsimp [add];omega
    · have z : j=2*(j/2)+1 := by omega
      have z' : j+1=2*(j/2+1) := by omega
      rw [(congrArg (vertex (n+1)) z').trans (even_vertex n _),(congrArg (vertex (n+1)) z).trans (odd_vertex n _)]
      dsimp [add];omega
theorem narrow (n j : ℕ) (jb : j<2^n) : point n (j+1)-point n j≤1/((n:ℝ)+1) := by
  have a:=positive n j
  have b:=positive n (j+1)
  have s:=den_sum n j jb
  have h : n+1≤(vertex n j).2*(vertex n (j+1)).2 := by
    have p:=Nat.zero_le (((vertex n j).2-1)*((vertex n (j+1)).2-1))
    have eq1 : (vertex n j).2=(vertex n j).2-1+1 := by omega
    have eq2 : (vertex n (j+1)).2=(vertex n (j+1)).2-1+1 := by omega
    calc
      n+1 ≤ ((vertex n j).2-1)+((vertex n (j+1)).2-1)+1 := by omega
      _ ≤ ((vertex n j).2-1+1)*((vertex n (j+1)).2-1+1) := by nlinarith only [p]
      _ = _ := congrArg₂ Nat.mul eq1.symm eq2.symm
  rw [width n j jb]
  gcongr
  exact_mod_cast h
theorem inherited (m k t : ℕ) : point (m+t) (2^t*k)=point m k := by
  induction t with
  | zero=>simp
  | succ t ih=>
    have eq : 2^(t+1)*k=2*(2^t*k) := by ring
    change point (m+t+1) (2^(t+1)*k)=_
    rw [eq]
    simpa only [point,even_vertex] using ih
theorem dyadic_fiber {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ} (hx : x∈Icc (0:ℝ) 1)
    (m k : ℕ) (val : f x=(k:ℝ)/2^m) : x=point m k := by
  have all (s : ℕ) : |x-point m k|≤1/((m+s:ℕ)+1:ℝ) := by
    obtain ⟨j,jb,low,hi,yl,yr⟩:=locate hf hx (m+s)
    have scale : (2:ℝ)^(m+s)*f x=(2^s*k:ℕ) := by rw [val,pow_add];push_cast;field_simp
    rw [scale] at yl yr
    have p : j≤2^s*k := by exact_mod_cast yl
    have q : 2^s*k≤j+1 := by exact_mod_cast yr
    have w:=narrow (m+s) j jb
    rw [←inherited m k s]
    rcases (show 2^s*k=j ∨ 2^s*k=j+1 by omega) with eq|eq
    · rw [eq,abs_of_nonneg (sub_nonneg.mpr low)];linarith
    · rw [eq,abs_of_nonpos (sub_nonpos.mpr hi)];linarith
  by_contra ne
  have pos : 0 < |x-point m k| := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨s,lt⟩:=exists_nat_gt (1 / |x-point m k|)
  have sep:=(div_lt_iff₀ pos).mp lt
  have den : 0<((m+s:ℕ):ℝ)+1 := by positivity
  have small:=(le_div_iff₀ den).mp (all s)
  push_cast at small
  nlinarith only [small,sep,mul_nonneg (Nat.cast_nonneg m) pos.le,pos]
theorem small_denom (n j : ℕ) (lim : j≤2^(n+2)) : (vertex (n+2) j).2<2^(n+2) := by
  induction n generalizing j with
  | zero=>have hj : j≤4 := lim
          interval_cases j <;> decide
  | succ n ih=>
    have lim' : j≤2^(n+2)*2 := by simpa only [show n+1+2=n+2+1 by omega,pow_succ (n:=n+2)] using lim
    have a:=ih (j/2) (by omega)
    change (vertex (n+2+1) j).2<2^(n+2+1)
    rw [vertex,pow_succ]
    split
    · omega
    · rename_i h
      have b:=ih (j/2+1) (by omega)
      dsimp [add];omega
theorem no_dyadic_fixed {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {m k : ℕ} (two : 2 ≤ m)
    (odd : k%2=1) (lim : k≤2^m) : f ((k:ℝ)/2^m)≠(k:ℝ)/2^m := by
  intro fixed
  have den : (0:ℝ)<2^m := by positivity
  have mem : (k:ℝ)/2^m∈Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one den).mpr (by exact_mod_cast lim)⟩
  have eq:=dyadic_fiber hf mem m k fixed
  have vp : (0:ℝ)<(vertex m k).2 := by exact_mod_cast positive m k
  have cross:= (div_eq_div_iff den.ne' vp.ne').mp eq
  have integral : k*(vertex m k).2=(vertex m k).1*2^m := by exact_mod_cast cross
  have cop : Nat.Coprime (2^m) k := (Nat.coprime_two_left.mpr (by exact Nat.odd_iff.mpr odd)).pow_left m
  have dvd : 2^m∣k*(vertex m k).2 := integral ▸ dvd_mul_left _ _
  have lead := Nat.le_of_dvd (positive m k) (cop.dvd_of_dvd_mul_left dvd)
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le two
  have hi:=small_denom n k (by simpa only [Nat.add_comm n 2] using lim)
  rw [Nat.add_comm n 2] at hi
  omega
end MinkowskiLocalSlopes.Mesh.Orbit
end

section
-- SeparationMesh
namespace MinkowskiSeparation
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh
structure Box where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  j : ℕ
  m : ℕ
deriving Repr, DecidableEq
def root : Box := ⟨0,1,1,1,0,1⟩
def Box.left (s : Box) : Box := ⟨s.a,s.b,s.a+s.c,s.b+s.d,2*s.j,2*s.m⟩
def Box.right (s : Box) : Box := ⟨s.a+s.c,s.b+s.d,s.c,s.d,2*s.j+1,2*s.m⟩
def mesh (n i : ℕ) : Box := ⟨(vertex n i).1,(vertex n i).2,(vertex n (i+1)).1,
  (vertex n (i+1)).2,i,2^n⟩
theorem mesh_zero : mesh 0 0=root := rfl
theorem mesh_left (n i : ℕ) : mesh (n+1) (2*i)=(mesh n i).left := by
  simp [mesh,Box.left,even_vertex,odd_vertex,add,pow_succ,Nat.mul_comm 2 (2^n)]
theorem mesh_right (n i : ℕ) : mesh (n+1) (2*i+1)=(mesh n i).right := by
  have e : 2*i+1+1=2*(i+1):=by omega
  simp [mesh,Box.right,e,even_vertex,odd_vertex,add,pow_succ,Nat.mul_comm 2 (2^n)]
theorem mesh_value {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {n i : ℕ} (hi : i≤2^n) :
    point n i∈Icc (0:ℝ) 1 ∧ f (point n i)=(i:ℝ)/2^n := by
  have bound : (i:ℝ)≤2^n:=by exact_mod_cast hi
  have ordinate : (i:ℝ)/2^n∈Icc (f 0) (f 1):=by
    rw [hf.2.1,hf.2.2.1]
    exact ⟨by positivity,(div_le_one (by positivity)).mpr bound⟩
  obtain ⟨z,hz,h⟩:=intermediate_value_Icc (show (0:ℝ)≤1 by norm_num) hf.1 ordinate
  have e:=Orbit.dyadic_fiber hf hz n i h
  rw [e] at hz h
  exact ⟨hz,h⟩
end MinkowskiSeparation
end

section
-- CenteredItinerary
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
def Located (n i:ℕ) (z:ℝ) := (i:ℝ) ≤ (2:ℝ)^n*z ∧ (2:ℝ)^n*z ≤ i+1
end MinkowskiSeparation.CenterGrowth
end

section
-- RationalOrbit
open private OMA.R_oeis_a048820_R1.right_branch from OMAReductions.R_oeis_a048820_R1
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820
/-- Integer numerator and binary denominator exponent of the image of p/q. -/
def question (p q : ℕ) : ℕ×ℕ :=
  if p=0 then (0,0) else if q≤p then (1,0) else if 2*p≤q then
    let d:=question p (q-p)
    (d.1,d.2+1)
  else
    let d:=question (2*p-q) p
    (2^d.2+d.1,d.2+1)
termination_by q
decreasing_by all_goals omega
noncomputable def dyad (v : ℕ×ℕ) : ℝ := (v.1:ℝ)/2^v.2
theorem question_eq {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) (p q : ℕ) (qp : 0<q) (le : p≤q) :
    f ((p:ℝ)/q)=dyad (question p q) := by
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih=>
    rw [question]
    split
    · rename_i z;subst p
      simp [dyad,hf.2.1]
    split
    · rename_i l
      have e : p=q := by omega
      subst p
      simp [dyad,Nat.ne_of_gt qp,hf.2.2.1]
    rename_i pq
    have ppos : 0<p := by omega
    have pR : (0:ℝ)<p := by exact_mod_cast ppos
    have qR : (0:ℝ)<q := by exact_mod_cast qp
    split
    · rename_i lower
      have less : q-p<q := by omega
      have pos : 0<q-p := by omega
      have cast : ((q-p:ℕ):ℝ)=(q:ℝ)-p := Nat.cast_sub le
      have pqr : (0:ℝ)<q-p := sub_pos.mpr (by exact_mod_cast (show p<q by omega))
      let v:=(p:ℝ)/(q-p:ℕ)
      have in_ : v∈Icc (0:ℝ) 1 := ⟨by dsimp [v];positivity,(div_le_one (by exact_mod_cast pos)).mpr (by exact_mod_cast (show p≤q-p by omega))⟩
      have domain : v/(1+v)=(p:ℝ)/q := by
        dsimp [v];rw [cast];field_simp [pqr.ne'];ring
      have left:=hf.2.2.2.2 v in_
      rw [domain] at left
      have u:=ih (q-p) less p pos (by omega)
      change f v=_ at u
      rw [left,u]
      dsimp [dyad]
      rw [pow_succ,div_div]
    · have other : 2*p-q≤p := by omega
      have fit : q≤2*p := by omega
      let v:=((2*p-q:ℕ):ℝ)/p
      have in_ : v∈Icc (0:ℝ) 1 := ⟨by dsimp [v];positivity,(div_le_one pR).mpr (by exact_mod_cast other)⟩
      have domain : 1/(2-v)=(p:ℝ)/q := by
        dsimp [v];rw [Nat.cast_sub fit,Nat.cast_mul,Nat.cast_ofNat]
        field_simp [pR.ne',qR.ne'] <;> ring <;> simp [qR.ne']
      have right:=(OMA.R_oeis_a048820_R1.right_branch hf in_).2
      rw [domain] at right
      have u:=ih p (by omega) _ ppos other
      change f v=_ at u
      rw [right,u]
      dsimp [dyad];push_cast
      rw [pow_succ]
      field_simp
end MinkowskiLocalSlopes.Mesh.Orbit
end

section
-- NontrivialFixedIrrational
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820
theorem no_left_dyadic {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ}
    (hx : x∈Ioo (0:ℝ) (1/2)) (fx : f x=x) (m k : ℕ) : x≠(k:ℝ)/2^m := by
  induction m generalizing k with
  | zero=>
    intro h
    have eq : x=(k:ℝ):=by simpa using h
    have a : (0:ℝ)<k:=eq ▸ hx.1
    have b : (k:ℝ)<1:=by linarith [hx.2]
    have a' : 0<k:=by exact_mod_cast a
    have b' : k<1:=by exact_mod_cast b
    omega
  | succ m ih=>
    intro h
    rcases Nat.mod_two_eq_zero_or_one k with even|odd
    · apply ih (k/2)
      have twice : k=2*(k/2):=by omega
      have cast : (k:ℝ)=2*(k/2:ℕ):=by exact_mod_cast twice
      rw [h,cast,pow_succ]
      field_simp
    · have lim : k≤2^(m+1) := by
        have less : (k:ℝ)/2^(m+1)<1 := h ▸ (show x<1 by linarith [hx.2])
        exact_mod_cast ((div_lt_one (by positivity)).mp less).le
      have two : 2 ≤ m+1 := by
        by_contra! bad
        have z : m=0:=by omega
        rw [z] at h
        norm_num at h
        have low : (0:ℝ)<k:=by linarith [hx.1]
        have high : (k:ℝ)<1:=by linarith [hx.2]
        have low' : 0<k:=by exact_mod_cast low
        have high' : k<1:=by exact_mod_cast high
        omega
      exact no_dyadic_fixed hf two odd lim (h ▸ fx)
end MinkowskiLocalSlopes.Mesh.Orbit
end

section
-- LocalRationalEvidence
open private OMA.R_oeis_a048820_R1.branch_value from OMAReductions.R_oeis_a048820_R1
namespace MinkowskiSeparation.Witnesses
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh.Orbit
noncomputable def pre (s : ℝ) := (5-2*s)/(12-5*s)
theorem precell {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {s : ℝ}
    (hs : s∈Ioo (0:ℝ) 1) (hit : f s=(4+s)/(12-5*s)) :
    pre s∈Ioo (0:ℝ) (1/2) ∧ f (pre s)=pre s ∧ 27549≤65536*pre s ∧ 65536*pre s≤27550 := by
  have den : 0<12-5*s:=by linarith [hs.2]
  have mem : pre s∈Ioo (0:ℝ) (1/2):=⟨div_pos (by linarith [hs.2]) den,(div_lt_iff₀ den).mpr (by linarith [hs.2])⟩
  have val_:=OMA.R_oeis_a048820_R1.branch_value hf ⟨hs.1.le,hs.2.le⟩
  change f (pre s)=(13+f s)/32 at val_
  have fixed : f (pre s)=pre s:=by
    rw [val_,hit,pre]
    apply (div_eq_div_iff (by norm_num : (32:ℝ)≠0) den.ne').mpr
    rw [add_mul,div_mul_cancel₀ _ den.ne'];ring
  have rows : (CapturedTuple.live 20).all (fun v=>decide (925*512≤v.2.2.2.2 ∧ v.2.2.2.2+1≤926*512))=true:=by decide +kernel
  obtain ⟨v,membership,lo,hi⟩:=CapturedTuple.cover hf ⟨hs.1.le,hs.2.le⟩ hit 20
  obtain ⟨left,right⟩:=of_decide_eq_true (List.all_eq_true.mp rows v membership)
  have l : (925:ℝ)*512≤v.2.2.2.2:=by exact_mod_cast left
  have r : (v.2.2.2.2:ℝ)+1≤926*512:=by exact_mod_cast right
  rw [fixed] at val_
  norm_num at lo hi
  exact ⟨mem,fixed,by linarith only [l,lo,val_],by linarith only [r,hi,val_]⟩
end MinkowskiSeparation.Witnesses
end

section
-- RealFareyConjugacy
namespace MinkowskiSeparation.Chart
open OMA.S_oeis_a048820 Set
noncomputable def frac (s:Box) (u v:ℝ) := ((s.a:ℝ)*u+s.c*v)/((s.b:ℝ)*u+s.d*v)
def ChartLaw (s:Box) := ∀ f:ℝ→ℝ, IsMinkowskiQuestionMark f → ∀ u v:ℝ,0≤u → 0≤v → 0<u+v →
  (s.m:ℝ)*f (frac s u v)=s.j+f (v/(u+v))
theorem lower {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {u v:ℝ} (hu:0≤u) (hv:0≤v)
    (hp:0<u+v) : 2*f (v/((u+v)+v))=f (v/(u+v)) := by
  let t:=v/(u+v)
  have ht:t∈Icc (0:ℝ) 1:=⟨div_nonneg hv hp.le,(div_le_one hp).mpr (by linarith)⟩
  have e : t/(1+t)=v/((u+v)+v):=by
    dsimp [t]; field_simp [hp.ne',show u+v+v≠0 by linarith]
  have a:=hf.2.2.2.2 t ht
  rw [e] at a;linarith
theorem upper {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {u v:ℝ} (hu:0≤u) (hv:0≤v)
    (hp:0<u+v) : 2*f ((u+v)/(u+(u+v)))=1+f (v/(u+v)) := by
  have qp:0<u+(u+v):=by linarith
  have a:=lower hf hv hu (by linarith : 0<v+u)
  have hz:u/(v+u)∈Icc (0:ℝ) 1:=⟨div_nonneg hu (by linarith),(div_le_one (by linarith)).mpr (by linarith)⟩
  have hw:u/((v+u)+u)∈Icc (0:ℝ) 1:=⟨div_nonneg hu (by linarith),(div_le_one (by linarith)).mpr (by linarith)⟩
  have e : 1-u/(v+u)=v/(u+v):=by field_simp [hp.ne',show v+u≠0 by linarith];ring
  have g : 1-u/((v+u)+u)=(u+v)/(u+(u+v)):=by field_simp [qp.ne',show v+u+u≠0 by linarith];ring
  have s:=hf.2.2.2.1 _ hz
  have r:=hf.2.2.2.1 _ hw
  rw [e] at s;rw [g] at r;linarith
theorem child_left {s:Box} (h:ChartLaw s) : ChartLaw s.left := by
  intro f hf u v hu hv hp
  have a:=h f hf (u+v) v hp.le hv (by linarith)
  have e:frac s.left u v=frac s (u+v) v:=by unfold frac;simp only [Box.left,Nat.cast_add];congr 1 <;> ring
  rw [e]
  simp only [Box.left,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [a,lower hf hu hv hp]
theorem child_right {s:Box} (h:ChartLaw s) : ChartLaw s.right := by
  intro f hf u v hu hv hp
  have a:=h f hf u (u+v) hu hp.le (by linarith)
  have e:frac s.right u v=frac s u (u+v):=by unfold frac;simp only [Box.right,Nat.cast_add];congr 1 <;> ring
  rw [e]
  simp only [Box.right,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  linarith only [a,upper hf hu hv hp]
theorem mesh_conjugacy (n i:ℕ) (hi:i<2^n) : ChartLaw (mesh n i) := by
  induction n generalizing i with
  | zero=>
    have e:i=0:=by simpa using hi
    subst i;rw [mesh_zero]
    intro f hf u v _ _ _
    simp [root,frac]
  | succ n ih=>
    have small:i/2<2^n:=by rw [pow_succ] at hi;omega
    by_cases even:i%2=0
    · have e : i=2*(i/2):=by omega
      have box_ : mesh (n+1) i=(mesh n (i/2)).left:=by nth_rw 1 [e];exact mesh_left ..
      rw [box_];exact child_left (ih _ small)
    · have e : i=2*(i/2)+1:=by omega
      have box_ : mesh (n+1) i=(mesh n (i/2)).right:=by nth_rw 1 [e];exact mesh_right ..
      rw [box_];exact child_right (ih _ small)
end MinkowskiSeparation.Chart
end

section
-- CompactCellExclusion
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set
def cell (n i:ℕ) : Set ℝ := Icc ((i:ℝ)/2^n) (((i:ℝ)+1)/2^n)
theorem mem_cell {n i:ℕ} {z:ℝ} : z∈cell n i ↔ Located n i z:=by
  have pos:0<(2:ℝ)^n:=by positivity
  change _ ≤ z ∧ z ≤ _ ↔ _ ≤ _ ∧ _ ≤ _
  rw [div_le_iff₀ pos,le_div_iff₀ pos,mul_comm z]
end MinkowskiSeparation.Bisection
end

section
-- SignedBisection
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set
theorem children (n i:ℕ) : cell (n+1) (2*i) ∪ cell (n+1) (2*i+1)=cell n i:=by
  ext z
  simp only [mem_union,mem_cell,Located,pow_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  constructor
  · rintro (⟨l,r⟩|⟨l,r⟩) <;> constructor <;> nlinarith only [l,r]
  · rintro ⟨l,r⟩
    by_cases mid:2*((2:ℝ)^n*z) ≤ 2*i+1
    · left;constructor <;> nlinarith only [l,r,mid]
    · right;constructor <;> nlinarith only [l,r,mid]
end MinkowskiSeparation.Bisection
end

section
-- HalfLocal
namespace OMA.P_oeis_a048820_R1_H2
open Set OMA.S_oeis_a048820
lemma minkRange {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) :
    ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1 := by
  have low (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
      ∃ t ∈ Icc (0 : ℝ) 1, f x = f t / 2 := by
    have hd : 0 < 1 - x := by linarith
    let t := x / (1 - x)
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hx0 hd.le, (div_le_iff₀ hd).2 (by linarith)⟩
    refine ⟨t, ht, ?_⟩
    have he : t / (1 + t) = x := by
      apply (div_eq_iff (by linarith [ht.1] : 1 + t ≠ 0)).2
      dsimp [t]; field_simp; ring
    simpa only [he] using hf.2.2.2.2 t ht
  obtain ⟨m, hm, hm'⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by norm_num)) hf.1
  have mx := isMaxOn_iff.mp hm'
  have hle1 : ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ 1 := by
    suffices h : f m ≤ 1 from fun x hx => (mx x hx).trans h
    by_cases hh : m ≤ 1 / 2
    · obtain ⟨t, ht, he⟩ := low m hm.1 hh
      linarith [mx t ht]
    · obtain ⟨t, ht, he⟩ := low (1 - m) (by linarith [hm.2]) (by linarith)
      have hmst := mx (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      linarith [hf.2.2.2.1 m hm, hf.2.2.2.1 t ht]
  intro x hx
  have h1 := hle1 x hx
  have h2 := hle1 (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hs := hf.2.2.2.1 x hx
  exact ⟨by linarith, h1⟩
lemma iter_left {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) (b : ℝ) (hb : 1 ≤ b) (n : ℕ) :
    f (1 / (b + n)) = f (1 / b) / 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd : 0 < b + n := by positivity
    have ht : 1 / (b + n) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_iff₀ hd).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    have hh := hf.2.2.2.2 _ ht
    have he : (1 / (b + n)) / (1 + 1 / (b + n)) = 1 / (b + (n + 1 : ℕ)) := by
      push_cast; field_simp; ring
    rw [he, ih] at hh
    rw [hh, pow_succ]; ring
lemma minkSmall {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    (x : ℝ) (hx : 0 < x) (hx' : x ≤ 1 / 4) : f x < x := by
  have hfour : 4 ≤ 1 / x := (le_div_iff₀ hx).2 (by linarith)
  let n := ⌊1 / x - 1⌋₊
  let b : ℝ := 1 / x - n
  have hn : 3 ≤ n := Nat.le_floor (by change (3 : ℝ) ≤ 1 / x - 1; linarith)
  have hb : 1 ≤ b := by dsimp [b, n]; linarith [Nat.floor_le (by linarith : 0 ≤ 1 / x - 1)]
  have hb' : b < 2 := by dsimp [b, n]; linarith [Nat.lt_floor_add_one (1 / x - 1)]
  have he : b + n = 1 / x := by dsimp [b]; ring
  have hfb := (minkRange hf (1 / b) ⟨by positivity, (div_le_iff₀ (by linarith : 0 < b)).2 (by linarith)⟩).2
  have hv := iter_left hf b hb n
  rw [he, one_div_one_div] at hv
  have hpow : ∀ k : ℕ, 3 ≤ k → (k : ℝ) + 2 < 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih => push_cast; rw [pow_succ]; linarith
  have h2 : (1 / x) < 2 ^ n := by linarith [hpow n hn]
  have h2pos : (0 : ℝ) < 2 ^ n := by positivity
  calc f x = f (1 / b) / 2 ^ n := hv
    _ ≤ 1 / 2 ^ n := div_le_div_of_nonneg_right hfb h2pos.le
    _ < x := by
      rw [div_lt_iff₀ h2pos]
      have := (div_lt_iff₀ hx).mp h2
      linarith
lemma minkHigh {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    (x : ℝ) (hx1 : 4 / 9 ≤ x) (hx2 : x < 1 / 2) : x < f x := by
  have h1x : 0 < 1 - x := by linarith
  let v := (1 - 2 * x) / (1 - x)
  have hv_pos : 0 < v := div_pos (by linarith) h1x
  have hv_le : v ≤ 1 / 5 := by
    dsimp [v]; rw [div_le_iff₀ h1x]; linarith
  have hfive : 5 ≤ 1 / v := (le_div_iff₀ hv_pos).2 (by linarith)
  let n := ⌊1 / v - 1⌋₊
  let b : ℝ := 1 / v - n
  have hn : 4 ≤ n := Nat.le_floor (by change (4 : ℝ) ≤ 1 / v - 1; linarith)
  have hb : 1 ≤ b := by dsimp [b, n]; linarith [Nat.floor_le (by linarith : 0 ≤ 1 / v - 1)]
  have hb' : b < 2 := by dsimp [b, n]; linarith [Nat.lt_floor_add_one (1 / v - 1)]
  have he : b + n = 1 / v := by dsimp [b]; ring
  have hfb := (minkRange hf (1 / b) ⟨by positivity, (div_le_iff₀ (by linarith : 0 < b)).2 (by linarith)⟩).2
  have hv_eq := iter_left hf b hb n
  rw [he, one_div_one_div] at hv_eq
  have hpow : ∀ k : ℕ, 4 ≤ k → 2 * (k : ℝ) + 3 < 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih => push_cast; rw [pow_succ]; linarith
  have h2 : 2 * (1 / v) - 1 < 2 ^ n := by linarith [hpow n hn]
  have h2pos : (0 : ℝ) < 2 ^ n := by positivity
  have hfv_lt : f v < v / (2 - v) := by
    have h2v : 0 < 2 - v := by linarith
    calc f v = f (1 / b) / 2 ^ n := hv_eq
      _ ≤ 1 / 2 ^ n := div_le_div_of_nonneg_right hfb h2pos.le
      _ < v / (2 - v) := by
        rw [div_lt_div_iff₀ h2pos h2v]
        have hmul2 : (2 - v) / v < 2 ^ n := by
          have : (2 - v) / v = 2 * (1 / v) - 1 := by field_simp [hv_pos.ne']
          linarith
        have := (div_lt_iff₀ hv_pos).mp hmul2
        linarith
  have h1v_mem : 1 - v ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hL : (1 - v) / (1 + (1 - v)) = x := by
    dsimp [v]; field_simp [h1x.ne']; ring
  have hfx : f x = (1 - f v) / 2 := by
    rw [← hL, hf.2.2.2.2 _ h1v_mem, hf.2.2.2.1 v ⟨by linarith, by linarith⟩]
  have hxv : x = (1 - v) / (2 - v) := by
    dsimp [v]; field_simp [h1x.ne']; ring
  have h2v : 0 < 2 - v := by linarith
  rw [hfx, hxv]
  have h1 : (1 - v / (2 - v)) / 2 = (1 - v) / (2 - v) := by field_simp [h2v.ne']; ring
  linarith
lemma of_L {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {a b lo hi : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (h : ∀ t ∈ Icc a b, f t ∈ Icc lo hi) :
    ∀ x ∈ Icc (a / (1 + a)) (b / (1 + b)), f x ∈ Icc (lo / 2) (hi / 2) := by
  intro x hx
  have hx1 : x < 1 := by
    have : b / (1 + b) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith [hb.1]) (by norm_num)]; linarith [hb.2]
    linarith [hx.2]
  have h1x : 0 < 1 - x := by linarith
  let t := x / (1 - x)
  have hta : a ≤ t := by
    dsimp [t]; rw [le_div_iff₀ h1x]
    have h1 := (div_le_iff₀ (by linarith [ha.1] : 0 < 1 + a)).mp hx.1
    linarith
  have htb : t ≤ b := by
    dsimp [t]; rw [div_le_iff₀ h1x]
    have h2 := (le_div_iff₀ (by linarith [hb.1] : 0 < 1 + b)).mp hx.2
    linarith
  have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha.1], by linarith [hb.2]⟩
  have hLt : t / (1 + t) = x := by
    apply (div_eq_iff (by linarith [ht01.1] : 1 + t ≠ 0)).2
    dsimp [t]; field_simp; ring
  have hft := h t ⟨hta, htb⟩
  rw [← hLt, hf.2.2.2.2 t ht01]
  exact ⟨by linarith [hft.1], by linarith [hft.2]⟩
lemma of_R {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {a b lo hi : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (h : ∀ t ∈ Icc a b, f t ∈ Icc lo hi) :
    ∀ x ∈ Icc (1 / (2 - a)) (1 / (2 - b)), f x ∈ Icc ((1 + lo) / 2) ((1 + hi) / 2) := by
  intro x hx
  have h2a : 0 < 2 - a := by linarith [ha.2]
  have h2b : 0 < 2 - b := by linarith [hb.2]
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hx.1
  let t := 2 - 1 / x
  have hta : a ≤ t := by
    dsimp [t]
    have h1 := (div_le_iff₀ h2a).mp hx.1
    have : 1 / x ≤ 2 - a := (div_le_iff₀ hxpos).mpr (by linarith)
    linarith
  have htb : t ≤ b := by
    dsimp [t]
    have h2 := (le_div_iff₀ h2b).mp hx.2
    have : 2 - b ≤ 1 / x := (le_div_iff₀ hxpos).mpr (by linarith)
    linarith
  have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha.1], by linarith [hb.2]⟩
  have h1t : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hL1t : (1 - t) / (1 + (1 - t)) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg h1t.1 (by linarith [h1t.1]), (div_le_one (by linarith [h1t.1])).mpr (by linarith)⟩
  have hRt : 1 - (1 - t) / (1 + (1 - t)) = x := by
    dsimp [t]; field_simp [hxpos.ne']; ring
  have hft := h t ⟨hta, htb⟩
  have hfx : f x = (1 + f t) / 2 := by
    rw [← hRt, hf.2.2.2.1 _ hL1t, hf.2.2.2.2 _ h1t, hf.2.2.2.1 t ht01]; ring
  rw [hfx]
  exact ⟨by linarith [hft.1], by linarith [hft.2]⟩
lemma band_le {f : ℝ → ℝ} {a b lo hi : ℝ}
    (h : ∀ x ∈ Icc a b, f x ∈ Icc lo hi) (hgap : hi < a) :
    ∀ x ∈ Icc a b, f x ≠ x := fun x hx hfx => by
  have := (h x hx).2; linarith [hx.1]
lemma band_ge {f : ℝ → ℝ} {a b lo hi : ℝ}
    (h : ∀ x ∈ Icc a b, f x ∈ Icc lo hi) (hgap : b < lo) :
    ∀ x ∈ Icc a b, f x ≠ x := fun x hx hfx => by
  have := (h x hx).1; linarith [hx.2]
end OMA.P_oeis_a048820_R1_H2
theorem OMA.half_localization : OMA.R_oeis_a048820_R1.H2 := by
  intro f hf x hx hfx
  have h01 := OMA.P_oeis_a048820_R1_H2.minkRange hf
  have hL := fun {a b lo hi} ha hb h => OMA.P_oeis_a048820_R1_H2.of_L hf (a := a) (b := b) (lo := lo) (hi := hi) ha hb h
  have hR := fun {a b lo hi} ha hb h => OMA.P_oeis_a048820_R1_H2.of_R hf (a := a) (b := b) (lo := lo) (hi := hi) ha hb h
  -- Build needed Stern-Brocot intervals
  have iL : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), f t ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    simpa only [show (0 : ℝ) / (1 + 0) = 0 by norm_num, show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num,
      show (0 : ℝ) / 2 = 0 by norm_num] using
      hL (by norm_num) (by norm_num) h01
  have iR : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1, f t ∈ Set.Icc (1 / 2 : ℝ) 1 := by
    simpa only [show (1 : ℝ) / (2 - 0) = 1 / 2 by norm_num, show (1 : ℝ) / (2 - 1) = 1 by norm_num,
      show (1 + (0 : ℝ)) / 2 = 1 / 2 by norm_num, show (1 + (1 : ℝ)) / 2 = 1 by norm_num] using
      hR (by norm_num) (by norm_num) h01
  have iLL : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 3), f t ∈ Set.Icc (0 : ℝ) (1 / 4) := by
    simpa only [show (0 : ℝ) / (1 + 0) = 0 by norm_num, show (1 / 2 : ℝ) / (1 + 1 / 2) = 1 / 3 by norm_num,
      show (0 : ℝ) / 2 = 0 by norm_num, show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] using
      hL (by norm_num) (by norm_num) iL
  have iRL : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (2 / 3), f t ∈ Set.Icc (1 / 2 : ℝ) (3 / 4) := by
    simpa only [show (1 : ℝ) / (2 - 0) = 1 / 2 by norm_num, show (1 : ℝ) / (2 - 1 / 2) = 2 / 3 by norm_num,
      show (1 + (0 : ℝ)) / 2 = 1 / 2 by norm_num, show (1 + (1 / 2 : ℝ)) / 2 = 3 / 4 by norm_num] using
      hR (by norm_num) (by norm_num) iL
  have iRR : ∀ t ∈ Set.Icc (2 / 3 : ℝ) 1, f t ∈ Set.Icc (3 / 4 : ℝ) 1 := by
    simpa only [show (1 : ℝ) / (2 - 1 / 2) = 2 / 3 by norm_num, show (1 : ℝ) / (2 - 1) = 1 by norm_num,
      show (1 + (1 / 2 : ℝ)) / 2 = 3 / 4 by norm_num, show (1 + (1 : ℝ)) / 2 = 1 by norm_num] using
      hR (by norm_num) (by norm_num) iR
  have iLRL : ∀ t ∈ Set.Icc (1 / 3 : ℝ) (2 / 5), f t ∈ Set.Icc (1 / 4 : ℝ) (3 / 8) := by
    simpa only [show (1 / 2 : ℝ) / (1 + 1 / 2) = 1 / 3 by norm_num, show (2 / 3 : ℝ) / (1 + 2 / 3) = 2 / 5 by norm_num,
      show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num, show (3 / 4 : ℝ) / 2 = 3 / 8 by norm_num] using
      hL (by norm_num) (by norm_num) iRL
  have iLRR : ∀ t ∈ Set.Icc (2 / 5 : ℝ) (1 / 2), f t ∈ Set.Icc (3 / 8 : ℝ) (1 / 2) := by
    simpa only [show (2 / 3 : ℝ) / (1 + 2 / 3) = 2 / 5 by norm_num, show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num,
      show (3 / 4 : ℝ) / 2 = 3 / 8 by norm_num, show (1 : ℝ) / 2 = 1 / 2 by norm_num] using
      hL (by norm_num) (by norm_num) iRR
  -- [1/4, 2/7] = LLRL
  have b1 : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (2 / 7), f t ∈ Set.Icc (1 / 8 : ℝ) (3 / 16) := by
    simpa only [show (1 / 3 : ℝ) / (1 + 1 / 3) = 1 / 4 by norm_num, show (2 / 5 : ℝ) / (1 + 2 / 5) = 2 / 7 by norm_num,
      show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num, show (3 / 8 : ℝ) / 2 = 3 / 16 by norm_num] using
      hL (by norm_num) (by norm_num) iLRL
  -- [2/7, 1/3] = LLRR
  have b2 : ∀ t ∈ Set.Icc (2 / 7 : ℝ) (1 / 3), f t ∈ Set.Icc (3 / 16 : ℝ) (1 / 4) := by
    simpa only [show (2 / 5 : ℝ) / (1 + 2 / 5) = 2 / 7 by norm_num, show (1 / 2 : ℝ) / (1 + 1 / 2) = 1 / 3 by norm_num,
      show (3 / 8 : ℝ) / 2 = 3 / 16 by norm_num, show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] using
      hL (by norm_num) (by norm_num) iLRR
  -- [1/3, 3/8] = LRLL
  have iRLL : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (3 / 5), f t ∈ Set.Icc (1 / 2 : ℝ) (5 / 8) := by
    simpa only [show (1 : ℝ) / (2 - 0) = 1 / 2 by norm_num, show (1 : ℝ) / (2 - 1 / 3) = 3 / 5 by norm_num,
      show (1 + (0 : ℝ)) / 2 = 1 / 2 by norm_num, show (1 + (1 / 4 : ℝ)) / 2 = 5 / 8 by norm_num] using
      hR (by norm_num) (by norm_num) iLL
  have b3 : ∀ t ∈ Set.Icc (1 / 3 : ℝ) (3 / 8), f t ∈ Set.Icc (1 / 4 : ℝ) (5 / 16) := by
    simpa only [show (1 / 2 : ℝ) / (1 + 1 / 2) = 1 / 3 by norm_num, show (3 / 5 : ℝ) / (1 + 3 / 5) = 3 / 8 by norm_num,
      show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num, show (5 / 8 : ℝ) / 2 = 5 / 16 by norm_num] using
      hL (by norm_num) (by norm_num) iRLL
  -- [3/8, 5/13] = LRLRL and [5/13, 2/5] = LRLRR
  have iRLRL : ∀ t ∈ Set.Icc (3 / 5 : ℝ) (5 / 8), f t ∈ Set.Icc (5 / 8 : ℝ) (11 / 16) := by
    simpa only [show (1 : ℝ) / (2 - 1 / 3) = 3 / 5 by norm_num, show (1 : ℝ) / (2 - 2 / 5) = 5 / 8 by norm_num,
      show (1 + (1 / 4 : ℝ)) / 2 = 5 / 8 by norm_num, show (1 + (3 / 8 : ℝ)) / 2 = 11 / 16 by norm_num] using
      hR (by norm_num) (by norm_num) iLRL
  have iRLRR : ∀ t ∈ Set.Icc (5 / 8 : ℝ) (2 / 3), f t ∈ Set.Icc (11 / 16 : ℝ) (3 / 4) := by
    simpa only [show (1 : ℝ) / (2 - 2 / 5) = 5 / 8 by norm_num, show (1 : ℝ) / (2 - 1 / 2) = 2 / 3 by norm_num,
      show (1 + (3 / 8 : ℝ)) / 2 = 11 / 16 by norm_num, show (1 + (1 / 2 : ℝ)) / 2 = 3 / 4 by norm_num] using
      hR (by norm_num) (by norm_num) iLRR
  have b4 : ∀ t ∈ Set.Icc (3 / 8 : ℝ) (5 / 13), f t ∈ Set.Icc (5 / 16 : ℝ) (11 / 32) := by
    simpa only [show (3 / 5 : ℝ) / (1 + 3 / 5) = 3 / 8 by norm_num, show (5 / 8 : ℝ) / (1 + 5 / 8) = 5 / 13 by norm_num,
      show (5 / 8 : ℝ) / 2 = 5 / 16 by norm_num, show (11 / 16 : ℝ) / 2 = 11 / 32 by norm_num] using
      hL (by norm_num) (by norm_num) iRLRL
  have b5 : ∀ t ∈ Set.Icc (5 / 13 : ℝ) (2 / 5), f t ∈ Set.Icc (11 / 32 : ℝ) (3 / 8) := by
    simpa only [show (5 / 8 : ℝ) / (1 + 5 / 8) = 5 / 13 by norm_num, show (2 / 3 : ℝ) / (1 + 2 / 3) = 2 / 5 by norm_num,
      show (11 / 16 : ℝ) / 2 = 11 / 32 by norm_num, show (3 / 4 : ℝ) / 2 = 3 / 8 by norm_num] using
      hL (by norm_num) (by norm_num) iRLRR
  -- [2/5, 7/17] = LRRLLL and [7/17, 5/12] = LRRLLR
  have iRRLLL : ∀ t ∈ Set.Icc (2 / 3 : ℝ) (7 / 10), f t ∈ Set.Icc (3 / 4 : ℝ) (25 / 32) := by
    have iRLLL : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (4 / 7), f t ∈ Set.Icc (1 / 2 : ℝ) (9 / 16) := by
      have iLLL : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4), f t ∈ Set.Icc (0 : ℝ) (1 / 8) := by
        simpa only [show (0 : ℝ) / (1 + 0) = 0 by norm_num, show (1 / 3 : ℝ) / (1 + 1 / 3) = 1 / 4 by norm_num,
          show (0 : ℝ) / 2 = 0 by norm_num, show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num] using
          hL (by norm_num) (by norm_num) iLL
      simpa only [show (1 : ℝ) / (2 - 0) = 1 / 2 by norm_num, show (1 : ℝ) / (2 - 1 / 4) = 4 / 7 by norm_num,
        show (1 + (0 : ℝ)) / 2 = 1 / 2 by norm_num, show (1 + (1 / 8 : ℝ)) / 2 = 9 / 16 by norm_num] using
        hR (by norm_num) (by norm_num) iLLL
    simpa only [show (1 : ℝ) / (2 - 1 / 2) = 2 / 3 by norm_num, show (1 : ℝ) / (2 - 4 / 7) = 7 / 10 by norm_num,
      show (1 + (1 / 2 : ℝ)) / 2 = 3 / 4 by norm_num, show (1 + (9 / 16 : ℝ)) / 2 = 25 / 32 by norm_num] using
      hR (by norm_num) (by norm_num) iRLLL
  have iLR : ∀ t ∈ Set.Icc (1 / 3 : ℝ) (1 / 2), f t ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := by
    simpa only [show (1 / 2 : ℝ) / (1 + 1 / 2) = 1 / 3 by norm_num, show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num,
      show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num, show (1 : ℝ) / 2 = 1 / 2 by norm_num] using
      hL (by norm_num) (by norm_num) iR
  have iRRLLR : ∀ t ∈ Set.Icc (7 / 10 : ℝ) (5 / 7), f t ∈ Set.Icc (25 / 32 : ℝ) (13 / 16) := by
    have iRLLR : ∀ t ∈ Set.Icc (4 / 7 : ℝ) (3 / 5), f t ∈ Set.Icc (9 / 16 : ℝ) (5 / 8) := by
      have iLLR : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (1 / 3), f t ∈ Set.Icc (1 / 8 : ℝ) (1 / 4) := by
        simpa only [show (1 / 3 : ℝ) / (1 + 1 / 3) = 1 / 4 by norm_num, show (1 / 2 : ℝ) / (1 + 1 / 2) = 1 / 3 by norm_num,
          show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num, show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] using
          hL (by norm_num) (by norm_num) iLR
      simpa only [show (1 : ℝ) / (2 - 1 / 4) = 4 / 7 by norm_num, show (1 : ℝ) / (2 - 1 / 3) = 3 / 5 by norm_num,
        show (1 + (1 / 8 : ℝ)) / 2 = 9 / 16 by norm_num, show (1 + (1 / 4 : ℝ)) / 2 = 5 / 8 by norm_num] using
        hR (by norm_num) (by norm_num) iLLR
    simpa only [show (1 : ℝ) / (2 - 4 / 7) = 7 / 10 by norm_num, show (1 : ℝ) / (2 - 3 / 5) = 5 / 7 by norm_num,
      show (1 + (9 / 16 : ℝ)) / 2 = 25 / 32 by norm_num, show (1 + (5 / 8 : ℝ)) / 2 = 13 / 16 by norm_num] using
      hR (by norm_num) (by norm_num) iRLLR
  have b6 : ∀ t ∈ Set.Icc (2 / 5 : ℝ) (7 / 17), f t ∈ Set.Icc (3 / 8 : ℝ) (25 / 64) := by
    simpa only [show (2 / 3 : ℝ) / (1 + 2 / 3) = 2 / 5 by norm_num, show (7 / 10 : ℝ) / (1 + 7 / 10) = 7 / 17 by norm_num,
      show (3 / 4 : ℝ) / 2 = 3 / 8 by norm_num, show (25 / 32 : ℝ) / 2 = 25 / 64 by norm_num] using
      hL (by norm_num) (by norm_num) iRRLLL
  have b7 : ∀ t ∈ Set.Icc (7 / 17 : ℝ) (5 / 12), f t ∈ Set.Icc (25 / 64 : ℝ) (13 / 32) := by
    simpa only [show (7 / 10 : ℝ) / (1 + 7 / 10) = 7 / 17 by norm_num, show (5 / 7 : ℝ) / (1 + 5 / 7) = 5 / 12 by norm_num,
      show (25 / 32 : ℝ) / 2 = 25 / 64 by norm_num, show (13 / 16 : ℝ) / 2 = 13 / 32 by norm_num] using
      hL (by norm_num) (by norm_num) iRRLLR
  -- [3/7, 10/23] = LRRRLLL, [10/23, 7/16] = LRRRLLR, [7/16, 4/9] = LRRRLR
  have iRRRLLL : ∀ t ∈ Set.Icc (3 / 4 : ℝ) (10 / 13), f t ∈ Set.Icc (7 / 8 : ℝ) (57 / 64) := by
    simpa only [show (1 : ℝ) / (2 - 2 / 3) = 3 / 4 by norm_num, show (1 : ℝ) / (2 - 7 / 10) = 10 / 13 by norm_num,
      show (1 + (3 / 4 : ℝ)) / 2 = 7 / 8 by norm_num, show (1 + (25 / 32 : ℝ)) / 2 = 57 / 64 by norm_num] using
      hR (by norm_num) (by norm_num) iRRLLL
  have iRRRLLR : ∀ t ∈ Set.Icc (10 / 13 : ℝ) (7 / 9), f t ∈ Set.Icc (57 / 64 : ℝ) (29 / 32) := by
    simpa only [show (1 : ℝ) / (2 - 7 / 10) = 10 / 13 by norm_num, show (1 : ℝ) / (2 - 5 / 7) = 7 / 9 by norm_num,
      show (1 + (25 / 32 : ℝ)) / 2 = 57 / 64 by norm_num, show (1 + (13 / 16 : ℝ)) / 2 = 29 / 32 by norm_num] using
      hR (by norm_num) (by norm_num) iRRLLR
  have iRRRLR : ∀ t ∈ Set.Icc (7 / 9 : ℝ) (4 / 5), f t ∈ Set.Icc (29 / 32 : ℝ) (15 / 16) := by
    have iRRLR : ∀ t ∈ Set.Icc (5 / 7 : ℝ) (3 / 4), f t ∈ Set.Icc (13 / 16 : ℝ) (7 / 8) := by
      have iRLR : ∀ t ∈ Set.Icc (3 / 5 : ℝ) (2 / 3), f t ∈ Set.Icc (5 / 8 : ℝ) (3 / 4) := by
        simpa only [show (1 : ℝ) / (2 - 1 / 3) = 3 / 5 by norm_num, show (1 : ℝ) / (2 - 1 / 2) = 2 / 3 by norm_num,
          show (1 + (1 / 4 : ℝ)) / 2 = 5 / 8 by norm_num, show (1 + (1 / 2 : ℝ)) / 2 = 3 / 4 by norm_num] using
          hR (by norm_num) (by norm_num) iLR
      simpa only [show (1 : ℝ) / (2 - 3 / 5) = 5 / 7 by norm_num, show (1 : ℝ) / (2 - 2 / 3) = 3 / 4 by norm_num,
        show (1 + (5 / 8 : ℝ)) / 2 = 13 / 16 by norm_num, show (1 + (3 / 4 : ℝ)) / 2 = 7 / 8 by norm_num] using
        hR (by norm_num) (by norm_num) iRLR
    simpa only [show (1 : ℝ) / (2 - 5 / 7) = 7 / 9 by norm_num, show (1 : ℝ) / (2 - 3 / 4) = 4 / 5 by norm_num,
      show (1 + (13 / 16 : ℝ)) / 2 = 29 / 32 by norm_num, show (1 + (7 / 8 : ℝ)) / 2 = 15 / 16 by norm_num] using
      hR (by norm_num) (by norm_num) iRRLR
  have b8 : ∀ t ∈ Set.Icc (3 / 7 : ℝ) (10 / 23), f t ∈ Set.Icc (7 / 16 : ℝ) (57 / 128) := by
    simpa only [show (3 / 4 : ℝ) / (1 + 3 / 4) = 3 / 7 by norm_num, show (10 / 13 : ℝ) / (1 + 10 / 13) = 10 / 23 by norm_num,
      show (7 / 8 : ℝ) / 2 = 7 / 16 by norm_num, show (57 / 64 : ℝ) / 2 = 57 / 128 by norm_num] using
      hL (by norm_num) (by norm_num) iRRRLLL
  have b9 : ∀ t ∈ Set.Icc (10 / 23 : ℝ) (7 / 16), f t ∈ Set.Icc (57 / 128 : ℝ) (29 / 64) := by
    simpa only [show (10 / 13 : ℝ) / (1 + 10 / 13) = 10 / 23 by norm_num, show (7 / 9 : ℝ) / (1 + 7 / 9) = 7 / 16 by norm_num,
      show (57 / 64 : ℝ) / 2 = 57 / 128 by norm_num, show (29 / 32 : ℝ) / 2 = 29 / 64 by norm_num] using
      hL (by norm_num) (by norm_num) iRRRLLR
  have b10 : ∀ t ∈ Set.Icc (7 / 16 : ℝ) (4 / 9), f t ∈ Set.Icc (29 / 64 : ℝ) (15 / 32) := by
    simpa only [show (7 / 9 : ℝ) / (1 + 7 / 9) = 7 / 16 by norm_num, show (4 / 5 : ℝ) / (1 + 4 / 5) = 4 / 9 by norm_num,
      show (29 / 32 : ℝ) / 2 = 29 / 64 by norm_num, show (15 / 16 : ℝ) / 2 = 15 / 32 by norm_num] using
      hL (by norm_num) (by norm_num) iRRRLR
  -- Exclude all outside (5/12, 3/7)
  constructor
  · by_contra hle; push Not at hle
    by_cases h1 : x ≤ 1 / 4
    · exact absurd hfx (ne_of_lt (OMA.P_oeis_a048820_R1_H2.minkSmall hf x hx.1 h1))
    · by_cases h2 : x ≤ 2 / 7
      · exact OMA.P_oeis_a048820_R1_H2.band_le b1 (by norm_num) x ⟨by linarith, h2⟩ hfx
      · by_cases h3 : x ≤ 1 / 3
        · exact OMA.P_oeis_a048820_R1_H2.band_le b2 (by norm_num) x ⟨by linarith, h3⟩ hfx
        · by_cases h4 : x ≤ 3 / 8
          · exact OMA.P_oeis_a048820_R1_H2.band_le b3 (by norm_num) x ⟨by linarith, h4⟩ hfx
          · by_cases h5 : x ≤ 5 / 13
            · exact OMA.P_oeis_a048820_R1_H2.band_le b4 (by norm_num) x ⟨by linarith, h5⟩ hfx
            · by_cases h6 : x ≤ 2 / 5
              · exact OMA.P_oeis_a048820_R1_H2.band_le b5 (by norm_num) x ⟨by linarith, h6⟩ hfx
              · by_cases h7 : x ≤ 7 / 17
                · exact OMA.P_oeis_a048820_R1_H2.band_le b6 (by norm_num) x ⟨by linarith, h7⟩ hfx
                · exact OMA.P_oeis_a048820_R1_H2.band_le b7 (by norm_num) x ⟨by linarith, hle⟩ hfx
  · by_contra hge; push Not at hge
    by_cases h1 : x ≤ 10 / 23
    · exact OMA.P_oeis_a048820_R1_H2.band_ge b8 (by norm_num) x ⟨hge, h1⟩ hfx
    · by_cases h2 : x ≤ 7 / 16
      · exact OMA.P_oeis_a048820_R1_H2.band_ge b9 (by norm_num) x ⟨by linarith, h2⟩ hfx
      · by_cases h3 : x ≤ 4 / 9
        · exact OMA.P_oeis_a048820_R1_H2.band_ge b10 (by norm_num) x ⟨by linarith, h3⟩ hfx
        · exact absurd hfx (ne_of_gt (OMA.P_oeis_a048820_R1_H2.minkHigh hf x (by linarith) hx.2))
end

section
-- FareyHeightSeparation
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh
def insideFarey (s:Box) (x:ℝ) := (s.a:ℝ) ≤ x*s.b ∧ x*s.d ≤ (s.c:ℝ)
end MinkowskiSeparation.Bisection
end

section
-- LowerFixedBisection
open private OMA.R_oeis_a048820_R1.crossing_preimage from OMAReductions.R_oeis_a048820_R1
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set
theorem lower_seed {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fixed:f x=x):x∈cell 16 27549:=by
  obtain ⟨s,hs,hx,hit⟩:=OMA.R_oeis_a048820_R1.crossing_preimage hf (OMA.half_localization f hf x half fixed) fixed
  obtain ⟨_,_,l,r⟩:=MinkowskiSeparation.Witnesses.precell hf hs hit
  change x=MinkowskiSeparation.Witnesses.pre s at hx
  rw [←hx] at l r
  apply mem_cell.mpr;norm_num [Located];exact ⟨l,r⟩
end MinkowskiSeparation.Bisection
end

section
-- DyadicMixing
namespace MinkowskiSeparation.MixedGrowth
noncomputable def address (y:ℝ) (n:ℕ):ℕ:=⌊(2:ℝ)^n*y⌋₊
noncomputable def bit (y:ℝ) (n:ℕ):Bool:=decide (address y (n+1)≠2*address y n)
theorem cell_address {y:ℝ} (yp:0≤y) (n:ℕ):
    (address y n:ℝ)≤(2:ℝ)^n*y ∧ (2:ℝ)^n*y<(address y n:ℝ)+1:=
  ⟨Nat.floor_le (mul_nonneg (by positivity) yp),Nat.lt_floor_add_one _⟩
theorem address_succ {y:ℝ} (yp:0≤y) (n:ℕ):
    address y (n+1)=2*address y n+(if bit y n then 1 else 0):=by
  obtain ⟨l,r⟩:=cell_address yp n
  obtain ⟨a,b⟩:=cell_address yp (n+1)
  rw [pow_succ] at a b
  have lo:2*(address y n:ℝ)<(address y (n+1):ℝ)+1:=by linarith only [l,b]
  have hi:(address y (n+1):ℝ)<2*((address y n:ℝ)+1):=by linarith only [a,r]
  have x:2*address y n<address y (n+1)+1:=by exact_mod_cast lo
  have z:address y (n+1)<2*(address y n+1):=by exact_mod_cast hi
  unfold bit;split <;> simp only [decide_eq_true_eq,ne_eq,not_not] at * <;> omega
def Nondyadic (y:ℝ):Prop:=∀ n j:ℕ,y≠(j:ℝ)/2^n
end MinkowskiSeparation.MixedGrowth
end

section
-- QuestionImageHeight
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Bisection OMA.S_oeis_a048820 Set
theorem located_address {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (hx:x∈Icc (0:ℝ) 1)
    (yp:0≤f x) (nd:Nondyadic (f x)) (n:ℕ):
    address (f x) n<2^n ∧ insideFarey (mesh n (address (f x) n)) x:=by
  obtain ⟨i,sz,lo,hi,l,r⟩:=locate hf hx n
  have strict:(2:ℝ)^n*f x<(i:ℝ)+1:=by
    apply lt_of_le_of_ne r
    intro eq
    apply nd n (i+1)
    apply (eq_div_iff (by positivity : (2:ℝ)^n≠0)).mpr
    rw [mul_comm,Nat.cast_add,Nat.cast_one];exact eq
  have idx:address (f x) n=i:=(Nat.floor_eq_iff (mul_nonneg (by positivity) yp)).mpr ⟨l,strict⟩
  rw [idx]
  exact ⟨sz,(div_le_iff₀ (by exact_mod_cast positive n i : (0:ℝ)<(vertex n i).2)).mp lo,
    (le_div_iff₀ (by exact_mod_cast positive n (i+1) : (0:ℝ)<(vertex n (i+1)).2)).mp hi⟩
end MinkowskiSeparation.MixedGrowth
end

section
-- FourfoldWidths
namespace MinkowskiSeparation.Bisection.Fourfold
open Set MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820
theorem den_even (n i:ℕ):den (n+1) (2*i)=den n i:=by unfold den;rw [even_vertex]
theorem den_mid (n i:ℕ):den (n+1) (2*i+1)=den n i+den n (i+1):=by unfold den;rw [odd_vertex];rfl
end MinkowskiSeparation.Bisection.Fourfold
end

section
-- OneSidedBirthBound
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Bisection.Fourfold OMA.S_oeis_a048820 Set
theorem birth_neighbors {n j q:ℕ} (sz:j<2^n) (center:den (n+1) (2*j+1)=q):
    let N:=n+1;let i:=2*j
    i+2≤2^N ∧ den N i≤q ∧ den N (i+2)≤q:=by
  rw [den_mid] at center
  dsimp only
  rw [den_even,show 2*j+2=2*(j+1) by omega,den_even,pow_succ]
  omega
end MinkowskiSeparation.MixedGrowth
end

section
-- TangentContactBlocks
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set Bisection
open scoped Topology
theorem point_order {n a b:ℕ} (ab:a≤b) (bound:b≤2^n):point n a≤point n b:=by
  induction b,ab using Nat.le_induction with
  | base=>rfl
  | succ j _ ih=>
    apply (ih (by omega)).trans
    have h:=width n j (by omega)
    have zero:(0:ℝ)≤1/((vertex n j).2*(vertex n (j+1)).2:ℝ):=by positivity
    linarith only [h,zero]
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- SignedRowReversal
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh Bisection
open scoped Topology
def reversedRow:Prop:=∃ n i j:ℕ,i < j ∧ j ≤ 2^n ∧
  5*(vertex n i).2 < 12*(vertex n i).1 ∧ 7*(vertex n j).1 < 3*(vertex n j).2 ∧
  2^n*(vertex n i).1 < i*(vertex n i).2 ∧ j*(vertex n j).2 < 2^n*(vertex n j).1
theorem vertex_comparison {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (n i j:ℕ) (si:i ≤ 2^n) (sj:j ≤ 2^n):
    (5*(vertex n i).2 < 12*(vertex n i).1 ∧ 7*(vertex n j).1 < 3*(vertex n j).2 ∧
     2^n*(vertex n i).1 < i*(vertex n i).2 ∧ j*(vertex n j).2 < 2^n*(vertex n j).1) ↔
    (5/12 < point n i ∧ point n j < 3/7 ∧ point n i < f (point n i) ∧ f (point n j) < point n j):=by
  rw [(mesh_value hf si).2,(mesh_value hf sj).2]
  have dp (v:ℕ):0 < ((vertex n v).2:ℝ):=by exact_mod_cast positive n v
  unfold point
  rw [div_lt_div_iff₀ (by norm_num : (0:ℝ)<12) (dp i),div_lt_div_iff₀ (dp j) (by norm_num : (0:ℝ)<7),
    div_lt_div_iff₀ (dp i) (by positivity : 0 < (2:ℝ)^n),div_lt_div_iff₀ (by positivity : 0 < (2:ℝ)^n) (dp j)]
  norm_cast
  constructor <;> rintro ⟨a,b,c,d⟩ <;> exact ⟨by simpa only [Nat.mul_comm] using a,by simpa only [Nat.mul_comm] using b,by simpa only [Nat.mul_comm] using c,by simpa only [Nat.mul_comm] using d⟩
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- NativeTwoContacts
open private OMA.R_oeis_a048820_R1.branch_value from OMAReductions.R_oeis_a048820_R1
namespace TwoLowerContacts
open OMA.S_oeis_a048820 Set
open scoped Topology
theorem middle {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ}
    (a0:0≤a) (b1:b≤1) (ab:a < b) (change_:(f a < a ∧ b < f b) ∨ (a < f a ∧ f b < b)):
    ∃ t∈Ioo a b,f t=t:=by
  let g:=fun z=>f z-z
  have sub_:Icc a b⊆Icc (0:ℝ) 1:=fun _ h=>⟨a0.trans h.1,h.2.trans b1⟩
  have cont:ContinuousOn g (Icc a b):=(hf.1.mono sub_).sub continuousOn_id
  have ex:∃ z∈Icc a b,g z=0:=by
    rcases change_ with ⟨l,r⟩|⟨l,r⟩
    · exact intermediate_value_Icc ab.le cont (show (0:ℝ)∈Icc (g a) (g b) from ⟨sub_nonpos.mpr l.le,sub_nonneg.mpr r.le⟩)
    · exact intermediate_value_Icc' ab.le cont (show (0:ℝ)∈Icc (g b) (g a) from ⟨sub_nonpos.mpr r.le,sub_nonneg.mpr l.le⟩)
  obtain ⟨t,ht,zero⟩:=ex
  have ft:f t=t:=sub_eq_zero.mp zero
  have la:a≠t:=by rintro rfl;rcases change_ with h|h <;> linarith [h.1]
  have rb:t≠b:=by rintro rfl;rcases change_ with h|h <;> linarith [h.2]
  exact ⟨t,⟨ht.1.lt_of_ne la,ht.2.lt_of_ne rb⟩,ft⟩
end TwoLowerContacts
end

section
-- AdjacentReversal
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh Bisection
def reversedEdge (n i:ℕ):Prop:=i < 2^n ∧
  5*(vertex n i).2 < 12*(vertex n i).1 ∧ 7*(vertex n (i+1)).1 < 3*(vertex n (i+1)).2 ∧
  2^n*(vertex n i).1 < i*(vertex n i).2 ∧ (i+1)*(vertex n (i+1)).2 < 2^n*(vertex n (i+1)).1
theorem adjacent_change {P:ℕ→Prop} {i j:ℕ} (lt:i < j) (left:P i) (right:¬P j):
    ∃ k:ℕ,i≤k ∧ k < j ∧ P k ∧ ¬P (k+1):=by
  induction j,lt using Nat.le_induction with
  | base=>exact ⟨i,by omega,by omega,left,right⟩
  | succ j bound ih=>
    by_cases now:P j
    · exact ⟨j,by omega,by omega,now,right⟩
    · obtain ⟨k,l,h,a,b⟩:=ih now
      exact ⟨k,l,by omega,a,b⟩
theorem deficit_area {M i a b c d:ℕ} (det:b*c=a*d+1)
    (left:M*a < i*b) (right:(i+1)*d < M*c):
    b*d+b+d ≤ M:=by
  have du:d*(M*a+1) ≤ d*(i*b):=Nat.mul_le_mul_left _ left
  have bv:b*((i+1)*d+1) ≤ b*(M*c):=Nat.mul_le_mul_left _ right
  have equal:=congrArg (fun k:ℕ=>M*k) det
  nlinarith only [du,bv,equal]
theorem reversed_edge_area {n i:ℕ} (rev:reversedEdge n i):
    let b:=(vertex n i).2
    let d:=(vertex n (i+1)).2
    b*d+b+d ≤ 2^n:=
  deficit_area (oriented n i rev.1) rev.2.2.2.1 rev.2.2.2.2
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- ArithmeticReversal
namespace MinkowskiSeparation.MixedGrowth.Chords
open Set MinkowskiLocalSlopes.Mesh
theorem nonzero_vertex {n i:ℕ} (fit:i≤2^n) (lo:0 < (vertex n i).1)
    (hi:2*(vertex n i).1 < (vertex n i).2):i*(vertex n i).2≠2^n*(vertex n i).1:=by
  induction n generalizing i with
  | zero=>
    norm_num at fit
    interval_cases i <;> norm_num [vertex] at *
  | succ n ih=>
    rcases Nat.mod_two_eq_zero_or_one i with h|h
    · obtain ⟨j,rfl⟩:∃j,i=2*j:=⟨i/2,by omega⟩
      rw [even_vertex] at lo hi ⊢
      rw [pow_succ] at fit ⊢
      intro eq
      apply ih (by omega : j≤2^n) lo hi
      nlinarith only [eq]
    · cases n with
      | zero=>
        norm_num at fit
        interval_cases i <;> norm_num [vertex,add] at *
      | succ n=>
        intro eq
        have cop:Nat.Coprime (2^(n+2)) i:=(Nat.coprime_two_left.mpr (Nat.odd_iff.mpr h)).pow_left _
        have dvd:2^(n+2) ∣ i*(vertex (n+2) i).2:=eq ▸ dvd_mul_right _ _
        exact (not_le_of_gt (MinkowskiLocalSlopes.Mesh.Orbit.small_denom n i fit)) (Nat.le_of_dvd (positive (n+2) i) (cop.dvd_of_dvd_mul_left dvd))
theorem bounds_at (n k:ℕ):
    (5*(vertex n k).2 < 12*(vertex n k).1 ↔ 5/12 < point n k) ∧
    (7*(vertex n k).1 < 3*(vertex n k).2 ↔ point n k < 3/7):=by
  have dp:0 < ((vertex n k).2:ℝ):=by exact_mod_cast positive n k
  unfold point
  rw [div_lt_div_iff₀ (by norm_num : (0:ℝ) < 12) dp,div_lt_div_iff₀ dp (by norm_num : (0:ℝ) < 7)]
  norm_cast
  constructor <;> simp only [Nat.mul_comm]
theorem integer_row_adjacent:reversedRow ↔ ∃ n i:ℕ,reversedEdge n i:=by
  constructor
  · rintro ⟨n,i,j,ij,fit,lo,hi,up,dn⟩
    let P:=fun k=>2^n*(vertex n k).1 < k*(vertex n k).2
    obtain ⟨k,ik,kj,pos,neg⟩:=adjacent_change (P:=P) ij up (not_lt_of_ge dn.le)
    have a:=((bounds_at n i).1.mp lo).trans_le (point_order ik (by omega))
    have b:point n (k+1) < 3/7:=(point_order (by omega : k+1≤j) fit).trans_lt ((bounds_at n j).2.mp hi)
    have a':5/12 < point n (k+1):=a.trans_le (point_order (by omega) (by omega))
    have low:5*(vertex n (k+1)).2 < 12*(vertex n (k+1)).1:=(bounds_at ..).1.mpr a'
    have high:7*(vertex n (k+1)).1 < 3*(vertex n (k+1)).2:=(bounds_at ..).2.mpr b
    have nz:=nonzero_vertex (by omega : k+1≤2^n) (by omega) (by omega)
    exact ⟨n,k,by omega,(bounds_at ..).1.mpr a,high,pos,lt_of_le_of_ne (le_of_not_gt neg) nz⟩
  · rintro ⟨n,i,fit,rest⟩
    exact ⟨n,i,i+1,by omega,by omega,rest⟩
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- ReversalDescent
namespace MinkowskiSeparation.MixedGrowth.Chords
open Set MinkowskiLocalSlopes.Mesh
theorem edge_children {n i:ℕ} (rev:reversedEdge n i):
  (reversedEdge (n+1) (2*i) ∨ reversedEdge (n+1) (2*i+1)) ∧
  ¬(reversedEdge (n+1) (2*i) ∧ reversedEdge (n+1) (2*i+1)):=by
  obtain ⟨fit,lo,hi,up,dn⟩:=rev
  let m:=2*i+1
  have ml:2*i ≤ m:=by dsimp [m];omega
  have mr:m≤2*(i+1):=by dsimp [m];omega
  have bound:2*(i+1)≤2^(n+1):=by rw [pow_succ];omega
  have e (j:ℕ):point (n+1) (2*j)=point n j:=by unfold point;rw [even_vertex]
  have l:5/12 < point (n+1) m:=by
    apply lt_of_lt_of_le _ (point_order ml (mr.trans bound))
    rw [e];exact (bounds_at ..).1.mp lo
  have r:point (n+1) m < 3/7:=by
    apply lt_of_le_of_lt (point_order mr bound) _
    rw [e];exact (bounds_at ..).2.mp hi
  have l':5*(vertex (n+1) m).2 < 12*(vertex (n+1) m).1:=(bounds_at ..).1.mpr l
  have r':7*(vertex (n+1) m).1 < 3*(vertex (n+1) m).2:=(bounds_at ..).2.mpr r
  have neq:=nonzero_vertex (mr.trans bound) (by omega) (by omega)
  have pos:2^(n+1)*(vertex (n+1) (2*i)).1 < 2*i*(vertex (n+1) (2*i)).2:=by
    rw [even_vertex,pow_succ];nlinarith only [up]
  have neg:2*(i+1)*(vertex (n+1) (2*(i+1))).2 < 2^(n+1)*(vertex (n+1) (2*(i+1))).1:=by
    rw [even_vertex,pow_succ];nlinarith only [dn]
  have eq:2*i+1+1=2*(i+1):=by omega
  constructor
  · rcases lt_or_gt_of_ne neq with low|high
    · apply Or.inl
      exact ⟨by omega,by rw [even_vertex];exact lo,r',pos,low⟩
    · apply Or.inr
      refine ⟨by omega, l',?_,high,?_⟩
      · rw [eq,even_vertex];exact hi
      · rw [eq];exact neg
  · rintro ⟨left,right⟩
    exact (not_lt_of_ge left.2.2.2.2.le) right.2.2.2.1
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- ReversalCensus
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh Finset
instance (n i : ℕ) : Decidable (reversedEdge n i) := by unfold reversedEdge;infer_instance
def reversedChild (n i : ℕ) := if reversedEdge (n+1) (2*i) then 2*i else 2*i+1
theorem child_on_edge {n i : ℕ} (hi:reversedEdge n i) :
    reversedEdge (n+1) (reversedChild n i) := by
  unfold reversedChild
  split <;> rename_i h
  · exact h
  · exact (edge_children hi).1.resolve_left h
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- ReversedRunAncestors
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.RunGrowth
def descent (n i:ℕ):ℕ→ℕ
  | 0=>i
  | k+1=>reversedChild (n+k) (descent n i k)
theorem descent_reversed {n i:ℕ} (rev:reversedEdge n i) (k:ℕ) :
    reversedEdge (n+k) (descent n i k) := by
  induction k with
  | zero=>exact rev
  | succ k ih=>exact child_on_edge ih
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- DescendingFixedPoint
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
def descentCell (n i k:ℕ): Set ℝ:=Bisection.cell (n+k) (descent n i k)
theorem descentCell_nested (n i k:ℕ):descentCell n i (k+1)⊆descentCell n i k := by
  intro z hz
  change z∈Bisection.cell (n+k) (descent n i k)
  rw [←Bisection.children]
  change z∈Bisection.cell ((n+k)+1) (reversedChild (n+k) (descent n i k)) at hz
  unfold reversedChild at hz;split at hz
  · exact Or.inl hz
  · exact Or.inr hz
theorem unique_descent_value (n i:ℕ) {x y:ℝ}
    (X:∀ k,x∈descentCell n i k) (Y:∀ k,y∈descentCell n i k):x=y:=by
  by_contra diff
  obtain ⟨k,high⟩:=pow_unbounded_of_one_lt (1/|x-y|) (by norm_num : (1:ℝ)<2)
  have ex:1 < (2:ℝ)^k*|x-y|:=(div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr diff))).mp high
  have big:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show k≤n+k by omega)) (abs_nonneg (x-y))
  obtain ⟨L,R⟩:=Bisection.mem_cell.mp (X k)
  obtain ⟨L',R'⟩:=Bisection.mem_cell.mp (Y k)
  have cap:(2:ℝ)^(n+k)*|x-y|≤1:=by
    rw [←abs_of_nonneg (show 0≤(2:ℝ)^(n+k) by positivity),←abs_mul,abs_le]
    constructor <;> nlinarith only [L,R,L',R']
  linarith only [ex,big,cap]
theorem reversed_cell_images {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (rev:reversedEdge n i)
    {x:ℝ} (inside:x∈Bisection.cell n i):
    x∈Ioo (point n i) (point n (i+1)) ∧ x∈Ioo (5/12:ℝ) (3/7) ∧ f x∈Bisection.cell n i := by
  obtain ⟨l,r,up,dn⟩:=(vertex_comparison hf n i (i+1) rev.1.le rev.1).mp rev.2
  obtain ⟨a,A⟩:=mesh_value hf rev.1.le
  obtain ⟨b,B⟩:=mesh_value hf rev.1
  change (i:ℝ)/2^n≤x ∧ x≤((i:ℝ)+1)/2^n at inside
  push_cast at B
  rw [←A,←B] at inside
  have X:=up.trans_le inside.1
  have Y:=inside.2.trans_lt dn
  have unit:x∈Icc (0:ℝ) 1:=⟨a.1.trans X.le,Y.le.trans b.2⟩
  have F:=Orbit.increasing hf a unit X.le
  have G:=Orbit.increasing hf unit b Y.le
  exact ⟨⟨X,Y⟩,⟨l.trans X,Y.trans r⟩,A ▸ F,B ▸ G⟩
theorem descending_fixed {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (rev:reversedEdge n i) :
    ∃! x:ℝ,f x=x ∧ ∀ k,x∈descentCell n i k := by
  let I:=descentCell n i
  have occ (k:ℕ):(I k).Nonempty:=Set.nonempty_Icc.mpr (by
    apply div_le_div_of_nonneg_right _ (by positivity : 0≤(2:ℝ)^(n+k));linarith)
  obtain ⟨x,h⟩:=IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed I (descentCell_nested n i)
    occ isCompact_Icc (fun _=>isClosed_Icc)
  have X:=mem_iInter.mp h
  have Y (k:ℕ):f x∈I k:=(reversed_cell_images hf (descent_reversed rev k) (X k)).2.2
  exact ⟨x,⟨unique_descent_value n i Y X,X⟩,fun _ good=>unique_descent_value n i good.2 X⟩
theorem endpoint_toward {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (fixed:f x=x)
    {n i:ℕ} (rev:reversedEdge n i) (inside:x∈Bisection.cell n i):
    point n i < f (point n i) ∧ f (point n i) < x ∧ x < f (point n (i+1)) ∧ f (point n (i+1)) < point n (i+1) := by
  obtain ⟨_,_,up,dn⟩:=(vertex_comparison hf n i (i+1) rev.1.le rev.1).mp rev.2
  obtain ⟨g,seed,_⟩:=reversed_cell_images hf rev inside
  have xunit:x∈Icc (0:ℝ) 1:=⟨by linarith only [seed.1],by linarith only [seed.2]⟩
  have half:x∈Ioo (0:ℝ) (1/2):=⟨by linarith only [seed.1],by linarith only [seed.2]⟩
  have L:=Orbit.increasing hf (mesh_value hf rev.1.le).1 xunit g.1.le
  have R:=Orbit.increasing hf xunit (mesh_value hf rev.1).1 g.2.le
  rw [fixed] at L R
  have no (j:ℕ) (fit:j≤2^n):x≠f (point n j):=by
    rw [(mesh_value hf fit).2];exact Orbit.no_left_dyadic hf half fixed n j
  exact ⟨up,L.lt_of_ne (no i rev.1.le).symm,R.lt_of_ne (no (i+1) rev.1),dn⟩
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- PeriodicLevelTest
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh
theorem mono_strict {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):StrictMonoOn f (Icc (0:ℝ) 1):=by
  intro x hx y hy xy
  have weak:=Orbit.increasing hf hx hy xy.le
  apply lt_of_le_of_ne weak
  intro eq
  obtain ⟨q,xq,qy⟩:=exists_rat_btwn xy
  have hq:(q:ℝ)∈Icc (0:ℝ) 1:=⟨hx.1.trans xq.le,qy.le.trans hy.2⟩
  have sign:0≤q.num:=Rat.num_nonneg.mpr (by exact_mod_cast hq.1)
  have rep:(q:ℝ)=(q.num.toNat:ℝ)/q.den:=by
    rw [show (q.num.toNat:ℝ)=(q.num:ℝ) by exact_mod_cast Int.toNat_of_nonneg sign,Rat.cast_def]
  have D:0<(q.den:ℝ):=by exact_mod_cast q.den_pos
  have fits:q.num.toNat≤q.den:=by
    apply (Nat.cast_le (α:=ℝ)).mp
    exact (div_le_one D).mp (rep ▸ hq.2)
  have img:=Orbit.question_eq hf q.num.toNat q.den q.den_pos fits
  rw [←rep] at img
  have left:=Orbit.increasing hf hx hq xq.le
  have right:=Orbit.increasing hf hq hy qy.le
  have same:f x=f q:=le_antisymm left (right.trans_eq eq.symm)
  have p:=Orbit.dyadic_fiber hf hq _ _ img
  have w:=Orbit.dyadic_fiber hf hx _ _ (same.trans img)
  exact xq.ne (w.trans p.symm)
end MinkowskiSeparation.LevelTest
end

section
-- EndpointDisplacementLaw
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
theorem recover_point (p q a d t:ℝ) (qp:0<q) :
    (p*(1-t*d/q)+a*t)/(q*(1-t*d/q)+d*t)=p/q+t*(q*a-p*d)/q^2 := by
  have D:q*(1-t*d/q)+d*t=q:=by field_simp;ring
  rw [D];field_simp;ring
end MinkowskiSeparation.MixedGrowth
end

section
-- GraphSupportUniqueness
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh
open scoped Topology
theorem graph_interior {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (dom:x∈Icc (0:ℝ) 1) (unit:f x∈Ico (0:ℝ) 1) (nd:Nondyadic (f x)) (n:ℕ):
    let i:=address (f x) n
    i < 2^n ∧ point n i < x ∧ x < point n (i+1):=by
  obtain ⟨sz,loc⟩:=located_address hf dom unit.1 nd n
  let i:=address (f x) n
  have avoid (k:ℕ) (bound:k≤2^n):point n k≠x:=by
    intro eq
    have val:=(mesh_value hf bound).2
    rw [eq] at val
    exact nd n k val
  have L:point n i≤x:=(div_le_iff₀ (by exact_mod_cast positive n i : 0 < ((vertex n i).2:ℝ))).mpr loc.1
  have R:x≤point n (i+1):=(le_div_iff₀ (by exact_mod_cast positive n (i+1) : 0 < ((vertex n (i+1)).2:ℝ))).mpr loc.2
  exact ⟨sz,L.lt_of_ne (avoid _ sz.le),R.lt_of_ne (avoid _ (by omega)).symm⟩
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- ExactOrientedCriterion
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Bisection Set
theorem reciprocal_value {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (k:ℕ):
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
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
end

section
-- NeighborSecantBound
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Jump OMA.S_oeis_a048820 Bisection.Fourfold Set
def areaPair (n i:ℕ):ℕ:=den n i*den n (i+1)
def heightPair (n i:ℕ):ℕ:=max (den n i) (den n (i+1))
end MinkowskiSeparation.CenterGrowth
end

section
-- ReversePointwiseBound
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh MinkowskiLocalSlopes.Mesh.Blocks MinkowskiLocalSlopes.Mesh.Blocks.Base32
open MixedGrowth.Chords Bisection OMA.S_oeis_a048820 Set
theorem located_index {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (hx:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) {n i:ℕ} (loc:Located n i x):indexAt x n=i:=by
  apply (Nat.floor_eq_iff (mul_nonneg (by positivity) hx.1.le)).mpr
  refine ⟨loc.1,lt_of_le_of_ne loc.2 ?_⟩
  intro E
  apply Orbit.no_left_dyadic hf hx fx n (i+1)
  apply (eq_div_iff (by positivity : (2:ℝ)^n≠0)).mpr
  push_cast
  linarith only [E,mul_comm x ((2:ℝ)^n)]
end MinkowskiSeparation.CenterGrowth
end

section
-- BirthEndpointSecants
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh MixedGrowth MixedGrowth.Chords Bisection OMA.S_oeis_a048820 Set
theorem rowSix:∀j:Fin 64,0<j.val → 5*(j.val+1)*(vertex 6 j.val).2≤6*64*(vertex 6 j.val).1:=by decide +kernel
theorem unit_endpoint_envelope {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {v:ℝ} (hv:v∈Icc (0:ℝ) 1):
    f v≤(6/5)*v:=by
  by_cases small:v<1/3
  · have G:f v≤v:=by
      by_contra! up
      have Z:=MinkowskiSeparation.MixedGrowth.Chords.BirthFan.reciprocal_value hf 2
      norm_num at Z
      obtain ⟨t,I,F⟩:=TwoLowerContacts.middle hf hv.1 (by norm_num) small (Or.inr ⟨up,by linarith only [Z]⟩)
      have S:=mem_cell.mp (lower_seed hf (show t∈Ioo (0:ℝ) (1/2) from ⟨hv.1.trans_lt I.1,by linarith [I.2]⟩) F)
      norm_num [Located] at S
      linarith only [S.1,I.2]
    linarith only [G,hv.1]
  obtain ⟨i,fit,L,R,_,U⟩:=locate hf hv 6
  have nz:0 < i:=by
    by_contra! H
    have eq:i=0:=by omega
    rw [eq] at R
    have one:point 6 1=(1/7:ℝ):=by norm_num [point,vertex,MinkowskiLocalSlopes.Mesh.add]
    rw [one] at R;linarith
  have qpos:0<((vertex 6 i).2:ℝ):=by exact_mod_cast positive 6 i
  have G:5*((i:ℝ)+1)*(vertex 6 i).2≤6*64*(vertex 6 i).1:=by exact_mod_cast rowSix ⟨i,fit⟩ nz
  have V:((vertex 6 i).1:ℝ)≤v*(vertex 6 i).2:=(div_le_iff₀ qpos).mp L
  norm_num at U
  have A:=mul_le_mul_of_nonneg_right U qpos.le
  apply (mul_le_mul_iff_left₀ qpos).mp
  nlinarith only [A,G,V]
theorem refined_sum (a b:ℕ):
    2*(a+b)^2≤ max (2*(max a b)^2+5*(a*b)) (10*(a*b)):=by
  wlog H:a≤b generalizing a b
  · simpa only [Nat.add_comm b a,Nat.mul_comm b a,max_comm b a] using this b a (by omega)
  rw [max_eq_right H]
  by_cases large:2*a≤b
  · apply le_trans _ (le_max_left _ _)
    nlinarith only [Nat.mul_le_mul_left a large]
  · apply le_trans _ (le_max_right _ _)
    nlinarith only [Nat.mul_le_mul_left b (show b≤2*a by omega),Nat.mul_le_mul_left a H]
theorem refined_height_child (n i:ℕ):2*heightPair (n+1) i^2≤
    max (2*heightPair n (i/2)^2+5*areaPair n (i/2)) (10*areaPair n (i/2)):=by
  rcases Nat.mod_two_eq_zero_or_one i with w|w
  · obtain ⟨j,rfl⟩:∃j,i=2*j:=⟨i/2,by omega⟩
    simp only [heightPair,areaPair,Fourfold.den_even,Fourfold.den_mid,Nat.mul_div_cancel_left _ (by decide:0<2),max_eq_right (Nat.le_add_right _ _)]
    exact refined_sum _ _
  · obtain ⟨j,rfl⟩:∃j,i=2*j+1:=⟨i/2,by omega⟩
    rw [show (2*j+1)/2=j by omega]
    simp only [heightPair,areaPair,show 2*j+1+1=2*(j+1) by omega,Fourfold.den_even,Fourfold.den_mid,max_eq_left (Nat.le_add_left _ _)]
    exact refined_sum _ _
end MinkowskiSeparation.CenterGrowth
end

section
-- FullSiblingDisplacement
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
theorem full_sibling_displacement {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ}
    (fit:i+2≤2^n) (ld:den n i ≤ den n (i+1)) (rd:den n (i+2) ≤ den n (i+1))
    (x:ℝ) (near:(den n (i+1):ℝ)^2*|x-point n (i+1)| *
      (if point n (i+1)≤x then (den n (i+2):ℝ) else (den n i:ℝ))≤den n (i+1)) :
    let q:ℝ:=den n (i+1)
    let t:=q^2*|x-point n (i+1)|
    let neighbor:ℝ:=if point n (i+1)≤x then den n (i+2) else den n i
    (2:ℝ)^n*|f x-f (point n (i+1))|=f (t/(1-t*neighbor/q+t)) := by
  let q:ℝ:=den n (i+1)
  let p:ℝ:=(vertex n (i+1)).1
  let t:=q^2*|x-point n (i+1)|
  have qp:0<q:=by dsimp only [q,den];exact_mod_cast positive n (i+1)
  have x0:point n (i+1)=p/q:=rfl
  have tp:0≤t:=mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have S:0<(2:ℝ)^n:=by positivity
  have mid:(2:ℝ)^n*f (point n (i+1))=(i+1:ℕ):=by
    rw [(mesh_value hf (by omega : i+1≤2^n)).2]
    field_simp
  by_cases dir:point n (i+1) ≤ x
  · let d:ℝ:=den n (i+2)
    let a:ℝ:=(vertex n (i+2)).1
    let u:=1-t*d/q
    have prod:t*d≤q:=by simpa only [if_pos dir] using near
    have U:0≤u:=sub_nonneg.mpr ((div_le_one qp).mpr prod)
    have dq:d≤q:=by dsimp only [d,q];exact_mod_cast rd
    have H:0<u+t:=by
      have L:t*d/q≤t:=(div_le_iff₀ qp).mpr (mul_le_mul_of_nonneg_left dq tp)
      dsimp only [u];linarith only [L]
    have args:t/(u+t)∈Icc (0:ℝ) 1:=⟨div_nonneg tp H.le,(div_le_one H).mpr (by linarith only [U])⟩
    have norm:0≤f (t/(u+t)):=hf.2.1 ▸ Orbit.increasing hf (by constructor <;> norm_num) args args.1
    have D:q*a-p*d=1:=by
      have e:=oriented n (i+1) (by omega)
      change (den n (i+1):ℝ)*(↑(vertex n (i+2)).1)-↑(vertex n (i+1)).1*↑(den n (i+2))=1
      exact sub_eq_iff_eq_add.mpr (by exact_mod_cast (show _ from e.trans (Nat.add_comm _ _)))
    have back:Chart.frac (mesh n (i+1)) u t=x:=by
      change (p*(1-t*d/q)+a*t)/(q*(1-t*d/q)+d*t)=x
      rw [MinkowskiSeparation.MixedGrowth.recover_point _ _ _ _ _ qp,D,mul_one]
      dsimp only [t];rw [abs_of_nonneg (sub_nonneg.mpr dir),x0];field_simp;ring
    have C:=Chart.mesh_conjugacy n (i+1) (by omega) f hf u t U tp H
    change (2^n:ℕ)*f (Chart.frac (mesh n (i+1)) u t)=((i+1:ℕ):ℝ)+f (t/(u+t)) at C
    rw [back,Nat.cast_pow,Nat.cast_ofNat] at C
    have v:f (point n (i+1))≤f x:=(le_of_mul_le_mul_left (by linarith only [C,mid,norm]) S)
    dsimp only;rw [if_pos dir,abs_of_nonneg (sub_nonneg.mpr v)]
    change _ = f (t/(u+t))
    linarith only [C,mid]
  · let d:ℝ:=den n i
    let a:ℝ:=(vertex n i).1
    let u:=1-t*d/q
    have prod:t*d≤q:=by simpa only [if_neg dir] using near
    have U:0≤u:=sub_nonneg.mpr ((div_le_one qp).mpr prod)
    have dq:d≤q:=by dsimp only [d,q];exact_mod_cast ld
    have H:0<u+t:=by
      have L:t*d/q≤t:=(div_le_iff₀ qp).mpr (mul_le_mul_of_nonneg_left dq tp)
      dsimp only [u];linarith only [L]
    have args:t/(u+t)∈Icc (0:ℝ) 1:=⟨div_nonneg tp H.le,(div_le_one H).mpr (by linarith only [U])⟩
    have norm:0≤f (t/(u+t)):=hf.2.1 ▸ Orbit.increasing hf (by constructor <;> norm_num) args args.1
    have D:q*a-p*d= -1:=by
      have e:=oriented n i (by omega)
      have E:(den n i:ℝ)*p=a*q+1:=by dsimp only [p,a,q,den];exact_mod_cast e
      linarith only [E]
    have back:Chart.frac (mesh n i) t u=x:=by
      change (a*t+p*(1-t*d/q))/(d*t+q*(1-t*d/q))=x
      rw [add_comm (a*t),add_comm (d*t),MinkowskiSeparation.MixedGrowth.recover_point _ _ _ _ _ qp,D]
      dsimp only [t];rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge dir)),x0];field_simp;ring
    have C:=Chart.mesh_conjugacy n i (by omega) f hf t u tp U (by linarith only [H] : 0<t+u)
    change (2^n:ℕ)*f (Chart.frac (mesh n i) t u)=(i:ℝ)+f (u/(t+u)) at C
    rw [back,Nat.cast_pow,Nat.cast_ofNat] at C
    have sym:=hf.2.2.2.1 _ args
    have flip:1-t/(u+t)=u/(t+u):=by rw [add_comm t u];field_simp [(show 0<u+t from H).ne'];ring
    rw [flip] at sym
    rw [Nat.cast_add,Nat.cast_one] at mid
    have v:f x≤f (point n (i+1)):=(le_of_mul_le_mul_left (by linarith only [C,mid,norm,sym]) S)
    dsimp only;rw [if_neg dir,abs_of_nonpos (sub_nonpos.mpr v)]
    change _ = f (t/(u+t))
    linarith only [C,mid,sym]
end MinkowskiSeparation.MixedGrowth
end

section
-- SiblingShapeTable
namespace MinkowskiSeparation.CenterGrowth.Sibling
open MinkowskiLocalSlopes.Mesh
def caps:Array ℕ:=#[
  14746,14746,14746,14746,14746,14746,14746,14746,14746,14746,14746,14746,
  14746,14746,14746,14746,14746,14746,14746,14746,14746,14746,14746,14746,
  14746,14746,14746,14746,14746,14746,14746,14746,14746,14746,14746,14746,
  14746,14746,14746,14746,14746,14815,14939,15063,15223,15414,15604,15795,
  16000,16224,16447,16671,16894,17118,17341,17565,17788,18012,18235,18459,
  18682,18906,19130,19367]
def rowData:Array (ℕ×ℕ):=#[
  (0,1),(1,10),(1,9),(2,17),(1,8),(3,23),(2,15),(3,22),(1,7),(4,27),(3,20),(5,33),
  (2,13),(5,32),(3,19),(4,25),(1,6),(5,29),(4,23),(7,40),(3,17),(8,45),(5,28),(7,39),
  (2,11),(7,38),(5,27),(8,43),(3,16),(7,37),(4,21),(5,26),(1,5),(6,29),(5,24),(9,43),
  (4,19),(11,52),(7,33),(10,47),(3,14),(11,51),(8,37),(13,60),(5,23),(12,55),(7,32),(9,41),
  (2,9),(9,40),(7,31),(12,53),(5,22),(13,57),(8,35),(11,48),(3,13),(10,43),(7,30),(11,47),
  (4,17),(9,38),(5,21),(6,25),(1,4),(7,27),(6,23),(11,42),(5,19),(14,53),(9,34),(13,49),
  (4,15),(15,56),(11,41),(18,67),(7,26),(17,63),(10,37),(13,48),(3,11),(14,51),(11,40),(19,69),
  (8,29),(21,76),(13,47),(18,65),(5,18),(17,61),(12,43),(19,68),(7,25),(16,57),(9,32),(11,39),
  (2,7),(11,38),(9,31),(16,55),(7,24),(19,65),(12,41),(17,58),(5,17),(18,61),(13,44),(21,71),
  (8,27),(19,64),(11,37),(14,47),(3,10),(13,43),(10,33),(17,56),(7,23),(18,59),(11,36),(15,49),
  (4,13),(13,42),(9,29),(14,45),(5,16),(11,35),(6,19),(7,22),(1,3),(8,23),(7,20),(13,37),
  (6,17),(17,48),(11,31),(16,45),(5,14),(19,53),(14,39),(23,64),(9,25),(22,61),(13,36),(17,47),
  (4,11),(19,52),(15,41),(26,71),(11,30),(29,79),(18,49),(25,68),(7,19),(24,65),(17,46),(27,73),
  (10,27),(23,62),(13,35),(16,43),(3,8),(17,45),(14,37),(25,66),(11,29),(30,79),(19,50),(27,71),
  (8,21),(29,76),(21,55),(34,89),(13,34),(31,81),(18,47),(23,60),(5,13),(22,57),(17,44),(29,75),
  (12,31),(31,80),(19,49),(26,67),(7,18),(23,59),(16,41),(25,64),(9,23),(20,51),(11,28),(13,33),
  (2,5),(13,32),(11,27),(20,49),(9,22),(25,61),(16,39),(23,56),(7,17),(26,63),(19,46),(31,75),
  (12,29),(29,70),(17,41),(22,53),(5,12),(23,55),(18,43),(31,74),(13,31),(34,81),(21,50),(29,69),
  (8,19),(27,64),(19,45),(30,71),(11,26),(25,59),(14,33),(17,40),(3,7),(16,37),(13,30),(23,53),
  (10,23),(27,62),(17,39),(24,55),(7,16),(25,57),(18,41),(29,66),(11,25),(26,59),(15,34),(19,43),
  (4,9),(17,38),(13,29),(22,49),(9,20),(23,51),(14,31),(19,42),(5,11),(16,35),(11,24),(17,37),
  (6,13),(13,28),(7,15),(8,17),(1,2),(9,17),(8,15),(15,28),(7,13),(20,37),(13,24),(19,35),
  (6,11),(23,42),(17,31),(28,51),(11,20),(27,49),(16,29),(21,38),(5,9),(24,43),(19,34),(33,59),
  (14,25),(37,66),(23,41),(32,57),(9,16),(31,55),(22,39),(35,62),(13,23),(30,53),(17,30),(21,37),
  (4,7),(23,40),(19,33),(34,59),(15,26),(41,71),(26,45),(37,64),(11,19),(40,69),(29,50),(47,81),
  (18,31),(43,74),(25,43),(32,55),(7,12),(31,53),(24,41),(41,70),(17,29),(44,75),(27,46),(37,63),
  (10,17),(33,56),(23,39),(36,61),(13,22),(29,49),(16,27),(19,32),(3,5),(20,33),(17,28),(31,51),
  (14,23),(39,64),(25,41),(36,59),(11,18),(41,67),(30,49),(49,80),(19,31),(46,75),(27,44),(35,57),
  (8,13),(37,60),(29,47),(50,81),(21,34),(55,89),(34,55),(47,76),(13,21),(44,71),(31,50),(49,79),
  (18,29),(41,66),(23,37),(28,45),(5,8),(27,43),(22,35),(39,62),(17,27),(46,73),(29,46),(41,65),
  (12,19),(43,68),(31,49),(50,79),(19,30),(45,71),(26,41),(33,52),(7,11),(30,47),(23,36),(39,61),
  (16,25),(41,64),(25,39),(34,53),(9,14),(29,45),(20,31),(31,48),(11,17),(24,37),(13,20),(15,23),
  (2,3),(15,22),(13,19),(24,35),(11,16),(31,45),(20,29),(29,42),(9,13),(34,49),(25,36),(41,59),
  (16,23),(39,56),(23,33),(30,43),(7,10),(33,47),(26,37),(45,64),(19,27),(50,71),(31,44),(43,61),
  (12,17),(41,58),(29,41),(46,65),(17,24),(39,55),(22,31),(27,38),(5,7),(28,39),(23,32),(41,57),
  (18,25),(49,68),(31,43),(44,61),(13,18),(47,65),(34,47),(55,76),(21,29),(50,69),(29,40),(37,51),
  (8,11),(35,48),(27,37),(46,63),(19,26),(49,67),(30,41),(41,56),(11,15),(36,49),(25,34),(39,53),
  (14,19),(31,42),(17,23),(20,27),(3,4),(19,25),(16,21),(29,38),(13,17),(36,47),(23,30),(33,43),
  (10,13),(37,48),(27,35),(44,57),(17,22),(41,53),(24,31),(31,40),(7,9),(32,41),(25,32),(43,55),
  (18,23),(47,60),(29,37),(40,51),(11,14),(37,47),(26,33),(41,52),(15,19),(34,43),(19,24),(23,29),
  (4,5),(21,26),(17,21),(30,37),(13,16),(35,43),(22,27),(31,38),(9,11),(32,39),(23,28),(37,45),
  (14,17),(33,40),(19,23),(24,29),(5,6),(21,25),(16,19),(27,32),(11,13),(28,33),(17,20),(23,27),
  (6,7),(19,22),(13,15),(20,23),(7,8),(15,17),(8,9),(9,10),(1,1)]
theorem row_exact:∀j:Fin 513,rowData[j.val]! = vertex 9 j.val:=by decide +kernel
def checkRow (k:ℕ):Bool:=(List.range 512).all fun j=>
  let v:=rowData[j]!
  let u:=rowData[j+1]!
  decide (3*u.1≤u.2 ∨
    16384*(j+1)*(64*v.2+(k+1)*v.1)≤512*v.1*64*caps[k]!+16384*(j+1)*64*v.1)
theorem row_checks:∀k:Fin 64,checkRow k.val=true:=by decide +kernel
theorem row_cap (k j:ℕ) (K:k<64) (J:j<512):
    3*(vertex 9 (j+1)).1≤(vertex 9 (j+1)).2 ∨
    16384*(j+1)*(64*(vertex 9 j).2+(k+1)*(vertex 9 j).1)≤
      512*(vertex 9 j).1*64*caps[k]!+16384*(j+1)*64*(vertex 9 j).1:=by
  have C:=row_checks ⟨k,K⟩
  rw [checkRow,List.all_eq_true] at C
  have H:=of_decide_eq_true (C j (List.mem_range.mpr J))
  change 3*rowData[j+1]!.1≤rowData[j+1]!.2 ∨ _ at H
  rw [row_exact ⟨j+1,by omega⟩,row_exact ⟨j,by omega⟩] at H
  exact H
theorem cap_min : ∀k:Fin 64,9*16384≤10*caps[k.val]!:=by decide +kernel
end MinkowskiSeparation.CenterGrowth.Sibling
end

section
-- SiblingShapeEnvelope
namespace MinkowskiSeparation.CenterGrowth.Sibling
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
theorem small_endpoint {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {s:ℝ} (lo:0  ≤  s) (hi:s ≤ 1/3):
    f s ≤ (9/10)*s:=by
  let u:=s/(1-s)
  have D:0<1-s:=by linarith
  have unit_:u∈Icc (0:ℝ) 1:=⟨div_nonneg lo D.le,(div_le_one D).mpr (by linarith)⟩
  have E:=hf.2.2.2.2 _ unit_
  have eq:u/(1+u)=s:=by dsimp only [u];field_simp [D.ne'];ring
  rw [eq] at E
  have L:=unit_endpoint_envelope hf unit_
  have B:f s*(1-s) ≤ (3/5)*s:=by
    apply (le_div_iff₀ D).mp
    rw [E]
    dsimp only [u] at L
    convert (div_le_div_of_nonneg_right L (by norm_num: (0:ℝ) ≤ 2)) using 1 <;> ring
  apply (mul_le_mul_iff_left₀ D).mp
  have M:=mul_nonneg lo (show 0 ≤ 1/3-s by linarith)
  nlinarith only [B,M]
theorem shape_envelope {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (k:ℕ) (K:k<64)
    {s θ:ℝ} (unit_:s∈Icc (0:ℝ) 1) (slope:0 ≤ θ) (upper:θ ≤ ((k:ℝ)+1)/64):
    f s*(1-(1-θ)*s) ≤ ((caps[k]!:ℝ)/16384)*s:=by
  have U:((k:ℝ)+1)/64 ≤ 1:=by
    have K':(k:ℝ) ≤ 63:=by exact_mod_cast (show k ≤ 63 by omega)
    linarith only [K']
  have norm:0 ≤ f s:=hf.2.1 ▸ Orbit.increasing hf (by constructor <;> norm_num) unit_ unit_.1
  have plus:0 ≤ 1-θ:=by linarith
  have damp:0 ≤ 1-(1-θ)*s:=by nlinarith only [mul_le_mul_of_nonneg_left unit_.2 plus,slope]
  have cap:9*16384 ≤ 10*(caps[k]!:ℝ):=by exact_mod_cast cap_min ⟨k,K⟩
  by_cases small:s ≤ 1/3
  · calc
      _  ≤  f s:=by nlinarith only [mul_nonneg norm (mul_nonneg plus unit_.1)]
      _  ≤  (9/10)*s:=small_endpoint hf unit_.1 small
      _  ≤  _:=mul_le_mul_of_nonneg_right (by linarith only [cap]) unit_.1
  obtain ⟨j,J,L,R,_,B⟩:=locate hf unit_ 9
  have D:0<((vertex 9 j).2:ℝ):=by exact_mod_cast positive 9 j
  have E:0<((vertex 9 (j+1)).2:ℝ):=by exact_mod_cast positive 9 (j+1)
  rcases row_cap k j K (by exact J) with H|H
  · have V:3*((vertex 9 (j+1)).1:ℝ) ≤ (vertex 9 (j+1)).2:=by exact_mod_cast H
    have P:point 9 (j+1) ≤ 1/3:=by apply (div_le_iff₀ E).mpr;linarith only [V]
    exact (small (R.trans P)).elim
  · let a:ℝ:=(vertex 9 j).1
    let b:ℝ:=(vertex 9 j).2
    let g:ℝ:=caps[k]!
    let u:ℝ:=((k:ℝ)+1)/64
    have G:16384*((j:ℝ)+1)*(64*b+((k:ℝ)+1)*a) ≤ 512*a*64*g+16384*((j:ℝ)+1)*64*a:=by
      dsimp only [a,b,g]
      exact_mod_cast H
    have bound:(((j:ℝ)+1)/512)*(1-(1-u)*(a/b)) ≤ (g/16384)*(a/b):=by
      dsimp only [u]
      field_simp [show b≠0 from D.ne']
      rw [div_le_div_iff_of_pos_right (show 0<b from D)]
      nlinarith only [G]
    have lower:a/b ≤ s:=L
    have w:0 ≤ 1-u:=by dsimp only [u];linarith only [U]
    have ord:(1-u)*(a/b) ≤ (1-θ)*s:=(mul_le_mul_of_nonneg_left lower w).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [u];linarith only [upper] : 1-u ≤ 1-θ) unit_.1)
    have B':f s ≤ ((j:ℝ)+1)/512:=by norm_num at B;linarith only [B]
    calc
      _  ≤  (((j:ℝ)+1)/512)*(1-(1-θ)*s):=mul_le_mul_of_nonneg_right B' damp
      _  ≤  (((j:ℝ)+1)/512)*(1-(1-u)*(a/b)):=mul_le_mul_of_nonneg_left (by linarith only [ord]) (by positivity)
      _  ≤  _:=bound.trans (mul_le_mul_of_nonneg_left lower (by dsimp [g];positivity))
end MinkowskiSeparation.CenterGrowth.Sibling
end

section
-- SiblingAreaCertificate
namespace MinkowskiSeparation.CenterGrowth.Sibling
structure Span where
  la:ℤ
  ua:ℤ
  lb:ℤ
  ub:ℤ
def Span.back (w:Span):Span:=
  ⟨max 0 (max (w.la-w.ub) (w.lb-w.ua)),max (w.ua-w.lb) (w.ub-w.la),min w.la w.lb,min w.ua w.ub⟩
def Span.weight (w:Span) (k:ℕ):ℤ:=max (5*2^k*w.la*w.lb) (2*2^k*(max w.la w.lb)^2)
def Span.history (w:Span) : ℕ→ℕ→ℤ
  | 0,k=>w.weight k
  | h+1,k=>max (w.weight k) (w.back.history h (k+1))
def initial (i:ℕ):Span:=⟨i,(i:ℤ)+1,4096-(i:ℤ)-1,4096-(i:ℤ)⟩
def budget (i:ℕ):ℤ:=max (5*4096*(4096-(i:ℤ)-1)) ((initial i).history 5 1)
def cost (i:ℕ):Bool:=decide (100*5*4096^2*(caps[i/64]!:ℤ)≤199*16384*budget i)
def batch (j:ℕ):Bool:=(List.range 64).all (fun k=>cost (64*j+k))
theorem batches:∀j:Fin 64,batch j.val=true:=by decide +kernel
theorem cost_valid (i:ℕ) (I:i<4096):
    100*5*4096^2*(caps[i/64]!:ℤ)≤199*16384*budget i:=by
  have C:=batches ⟨i/64,by omega⟩
  rw [batch,List.all_eq_true] at C
  have Y:=C (i%64) (List.mem_range.mpr (Nat.mod_lt i (by decide)))
  rw [show 64*(i/64)+i%64=i by omega] at Y
  exact of_decide_eq_true Y
def Span.Holds (w:Span) (u v:ℝ):Prop:=
    0≤w.la ∧ 0≤w.lb ∧ (w.la:ℝ)≤u ∧ u≤w.ua ∧ (w.lb:ℝ)≤v ∧ v≤w.ub
theorem Span.back_holds {w:Span} {u v:ℝ} (H:w.Holds u v):
    w.back.Holds (|u-v|) (min u v):=by
  obtain ⟨a,b,l,r,L,R⟩:=H
  dsimp only [Span.Holds,Span.back]
  push_cast
  refine ⟨le_max_left _ _,le_min a b,max_le (abs_nonneg _) (max_le ?_ ?_),?_,min_le_min l L,min_le_min r R⟩
  · exact (sub_le_sub l R).trans (le_abs_self _)
  · exact (sub_le_sub L r).trans (by simpa only [abs_sub_comm] using le_abs_self (v-u))
  · rw [abs_le]
    exact ⟨by linarith only [le_max_right ((w.ua:ℝ)-w.lb) ((w.ub:ℝ)-w.la),l,R],
       (sub_le_sub r L).trans (le_max_left _ _)⟩
theorem Span.weight_bound {w:Span} {u v B:ℝ} (H:w.Holds u v) (k:ℕ)
    (A:5*(2:ℝ)^k*u*v≤B) (D:2*(2:ℝ)^k*(max u v)^2≤B):((w.weight k:ℤ):ℝ)≤B:=by
  obtain ⟨a,b,l,r,L,R⟩:=H
  have al:0≤(w.la:ℝ):=by exact_mod_cast a
  have bl:0≤(w.lb:ℝ):=by exact_mod_cast b
  dsimp only [Span.weight]
  push_cast
  apply max_le
  · have M:=mul_le_mul l L bl (al.trans l)
    nlinarith only [mul_le_mul_of_nonneg_left M (show 0≤5*(2:ℝ)^k by positivity),A]
  · have M:=max_le_max l L
    have Q:=mul_self_le_mul_self (al.trans (le_max_left _ _)) M
    nlinarith only [mul_le_mul_of_nonneg_left Q (show 0≤2*(2:ℝ)^k by positivity),D]
end MinkowskiSeparation.CenterGrowth.Sibling
end

section
-- DescendingSiblingSecant
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh MixedGrowth MixedGrowth.Chords Bisection OMA.S_oeis_a048820 Set
theorem right_anchor {x r y t z K:ℝ} (xy:x≤y) (yr:y≤r) (rt:r≤t) (yz:y≤z)
    (one:1≤K) (cap:|z-y|≤K*|t-r|):|z-x|≤K*|t-x|:=by
  rw [abs_of_nonneg (sub_nonneg.mpr yz),abs_of_nonneg (sub_nonneg.mpr rt)] at cap
  rw [abs_of_nonneg (sub_nonneg.mpr (xy.trans yz)),abs_of_nonneg (sub_nonneg.mpr (xy.trans (yr.trans rt)))]
  nlinarith only [cap,yr,mul_le_mul_of_nonneg_right one (sub_nonneg.mpr (xy.trans yr))]
end MinkowskiSeparation.CenterGrowth
end

section
-- DescendingThreeSlope
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh MixedGrowth MixedGrowth.Chords Bisection OMA.S_oeis_a048820 Set
open MinkowskiLocalSlopes.Mesh.Blocks
theorem child_choice (n i:ℕ):reversedChild n i=2*i ∨ reversedChild n i=2*i+1:=by
  unfold reversedChild;split <;> simp
theorem height_on_descent {n i:ℕ} (rev:reversedEdge n i) (k:ℕ):
    2*heightPair (n+k) (descent n i k)^2≤2*heightPair n i^2+5*2^(n+k):=by
  induction k with
  | zero=>simp only [Nat.add_zero,descent];omega
  | succ k ih=>
    let m:=n+k
    let j:=descent n i k
    let c:=reversedChild m j
    have parent:c/2=j:=by rcases child_choice m j with A|A <;> dsimp only [c] <;> rw [A] <;> omega
    have H:=refined_height_child m c
    rw [parent] at H
    have V:areaPair m j<2^m:=by
      have G:=reversed_edge_area (descent_reversed rev k)
      change (vertex m j).2*(vertex m (j+1)).2<2^m
      have p:=positive m j
      change (vertex m j).2*(vertex m (j+1)).2+(vertex m j).2+(vertex m (j+1)).2≤2^m at G
      omega
    change 2*heightPair (m+1) c^2≤2*heightPair n i^2+5*2^(m+1)
    change 2*heightPair m j^2≤2*heightPair n i^2+5*2^m at ih
    rw [pow_succ (2:ℕ) m];omega
end MinkowskiSeparation.CenterGrowth
end

section
-- SiblingAncestorHistory
namespace MinkowskiSeparation.CenterGrowth.Sibling
open MinkowskiLocalSlopes.Mesh MixedGrowth.Chords Bisection OMA.S_oeis_a048820
def Span.Covers (w:Span) (x y:ℝ):Prop:=w.Holds x y ∨ w.Holds y x
theorem Span.remove_left {w:Span} {x y:ℝ} (X:0 ≤ x) (Y:0 ≤ y) (H:w.Covers x (x+y)):
    w.back.Covers x y:=by
  have L:x ≤ x+y:=by linarith
  right
  rcases H with a|a
  · have G:=w.back_holds a
    rwa [abs_of_nonpos (sub_nonpos.mpr L),min_eq_left L,show -(x-(x+y))=y by ring] at G
  · have G:=w.back_holds a
    rwa [abs_of_nonneg (sub_nonneg.mpr L),min_eq_right L,show x+y-x=y by ring] at G
def pathCovers (w:Span) (c:ℝ) (n i k:ℕ):Prop:=
  w.Covers (c*(den (n+k) (descent n i k):ℝ)) (c*(den (n+k) (descent n i k+1):ℝ))
theorem previous_covers {w:Span} {c:ℝ} (C:0 ≤ c) {n i k:ℕ} (H:pathCovers w c n i (k+1)):
    pathCovers w.back c n i k:=by
  let m:=n+k
  let j:=descent n i k
  change w.Covers (c*(den (m+1) (reversedChild m j):ℝ)) (c*(den (m+1) (reversedChild m j+1):ℝ)) at H
  change w.back.Covers (c*(den m j:ℝ)) (c*(den m (j+1):ℝ))
  rcases MinkowskiSeparation.CenterGrowth.child_choice m j with E|E
  · rw [E,Fourfold.den_even,Fourfold.den_mid,Nat.cast_add,mul_add] at H
    exact w.remove_left (by positivity) (by positivity) H
  · rw [E,Fourfold.den_mid,show 2*j+1+1=2*(j+1) by omega,Fourfold.den_even,Nat.cast_add,mul_add,add_comm] at H
    exact (w.remove_left (by positivity) (by positivity) H.symm).symm
theorem one_budget {w:Span} {c:ℝ} (C:0 ≤ c) {n i:ℕ} (rev:reversedEdge n i) (k p h:ℕ)
    (H:pathCovers w c n i k):
    ((w.weight p:ℤ):ℝ) ≤ c^2*(5*(2:ℝ)^(n+k+p)+2*2^(p+h)*(heightPair n i:ℝ)^2):=by
  let m:=n+k
  let j:=descent n i k
  let a:ℝ:=den m j
  let b:ℝ:=den m (j+1)
  let T:ℝ:=c^2*(5*(2:ℝ)^(n+k+p)+2*2^(p+h)*(heightPair n i:ℝ)^2)
  have ar:a*b ≤ 2^m:=by
    have V:=reversed_edge_area (descent_reversed rev k)
    dsimp only at V
    dsimp only [a,b,m,j,den]
    exact_mod_cast (show (vertex (n+k) (descent n i k)).2*(vertex (n+k) (descent n i k+1)).2 ≤ 2^(n+k) by omega)
  have ht:2*(max a b)^2 ≤ 2*(heightPair n i:ℝ)^2+5*2^m:=by
    dsimp only [a,b,m,j]
    have V:=height_on_descent rev k
    dsimp only [heightPair] at V ⊢
    exact_mod_cast V
  have up:(2:ℝ)^p ≤ 2^(p+h):=pow_le_pow_right₀ (by norm_num) (by omega)
  have Q:5*(2:ℝ)^p*(c*a)*(c*b) ≤ T:=by
    unfold T
    rw [pow_add (2:ℝ) (n+k) p]
    change _ ≤ c^2*(5*(2^m*2^p)+_)
    nlinarith only [mul_le_mul_of_nonneg_left ar (show 0 ≤ 5*(2:ℝ)^p*c^2 by positivity),
      (show 0 ≤ c^2*(2*2^(p+h)*(heightPair n i:ℝ)^2) by positivity)]
  have R:2*(2:ℝ)^p*(max (c*a) (c*b))^2 ≤ T:=by
    rw [←mul_max_of_nonneg _ _ C]
    unfold T
    rw [pow_add (2:ℝ) (n+k) p]
    change _ ≤ c^2*(5*(2^m*2^p)+_)
    nlinarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ (2:ℝ)^p*c^2 by positivity),
      mul_le_mul_of_nonneg_right up (show 0 ≤ 2*c^2*(heightPair n i:ℝ)^2 by positivity)]
  change w.Covers (c*a) (c*b) at H
  rcases H with F|F
  · exact w.weight_bound F p Q R
  · exact w.weight_bound F p (by linarith only [Q] <;> ring_nf at * <;> assumption) (by simpa only [max_comm (c*b)] using R)
theorem history_on_path {c:ℝ} (C:0 ≤ c) {n i:ℕ} (rev:reversedEdge n i) (h k p:ℕ)
    (fit:h ≤ k) {w:Span} (H:pathCovers w c n i k):
    ((w.history h p:ℤ):ℝ) ≤ c^2*(5*(2:ℝ)^(n+k+p)+2*2^(p+h)*(heightPair n i:ℝ)^2):=by
  induction h generalizing w k p with
  | zero=>exact one_budget C rev k p 0 H
  | succ h ih=>
    cases k with
    | zero=>omega
    | succ k=>
      simp only [Span.history,Int.cast_max,max_le_iff]
      refine ⟨one_budget C rev (k+1) p (h+1) H,?_⟩
      have G:=ih k (p+1) (by omega) (previous_covers C H)
      simpa only [show n+k+(p+1)=n+(k+1)+p by omega,show p+1+h=p+(h+1) by omega] using G
end MinkowskiSeparation.CenterGrowth.Sibling
end

section
-- CalibratedSiblingCost
namespace MinkowskiSeparation.CenterGrowth.Sibling
open MinkowskiLocalSlopes.Mesh MixedGrowth.Chords Bisection
noncomputable def angle (q d:ℕ):ℕ:=⌊4096/(q:ℝ)*d⌋₊
theorem angle_bounds {q d:ℕ} (dq:d<q):angle q d<4096 ∧
    (angle q d:ℝ) ≤ 4096/(q:ℝ)*d ∧ 4096/(q:ℝ)*d<(angle q d:ℝ)+1:=by
  let c:ℝ:=4096/(q:ℝ)
  have hp:0<(q:ℝ):=by exact_mod_cast (Nat.zero_lt_of_lt dq)
  have A:(angle q d:ℝ) ≤ c*d:=Nat.floor_le (show 0 ≤ c*d by dsimp only [c];positivity)
  have B:c*d<(angle q d:ℝ)+1:=Nat.lt_floor_add_one _
  have D:(d:ℝ)<q:=by exact_mod_cast dq
  have T:c*d<4096:=by dsimp [c];rw [div_mul_eq_mul_div,div_lt_iff₀ hp];linarith only [D]
  exact ⟨by exact_mod_cast A.trans_lt T,A,B⟩
theorem angle_group {q d:ℕ} (dq:d<q):
    angle q d/64<64 ∧ (d:ℝ)/q ≤ ((angle q d/64:ℕ)+1:ℝ)/64:=by
  obtain ⟨J,_,U⟩:=angle_bounds dq
  have Q:0<(q:ℝ):=by exact_mod_cast (Nat.zero_lt_of_lt dq)
  have B:(angle q d:ℝ)+1 ≤ 64*((angle q d/64:ℕ):ℝ)+64:=by
    exact_mod_cast (show angle q d+1 ≤ 64*(angle q d/64)+64 by omega)
  refine ⟨by omega,?_⟩
  have H:=U.trans_le B
  rw [div_mul_eq_mul_div,div_lt_iff₀ Q] at H
  rw [div_le_div_iff₀ Q (by norm_num)]
  nlinarith only [H]
theorem calibrated_cost {n i:ℕ} (rev:reversedEdge n i) (k:ℕ) (late:5 ≤ k) (d e:ℕ)
    (D:0<d) (E:0<e)
    (names:(d=den (n+k) (descent n i k) ∧ e=den (n+k) (descent n i k+1)) ∨
           (e=den (n+k) (descent n i k) ∧ d=den (n+k) (descent n i k+1)))
    (area:(d+e)*e ≤ 2^(n+k+1)):
    let q:=d+e
    (caps[angle q d/64]!:ℝ)/16384*(q:ℝ)^2 ≤ (199/100)*2^(n+k+1)+51*(heightPair n i:ℝ)^2:=by
  let q:=d+e
  let j:=angle q d
  let c:ℝ:=4096/q
  let H:ℝ:=(heightPair n i:ℝ)^2
  let M:ℝ:=2^(n+k+1)
  have dq:d<q:=by dsimp only [q];omega
  obtain ⟨fit,L,U⟩:=angle_bounds dq
  have qp:0<(q:ℝ):=by exact_mod_cast (Nat.zero_lt_of_lt dq)
  have cp:0<c:=by dsimp [c];positivity
  have scale:c*q=4096:=div_mul_cancel₀ _ qp.ne'
  have sum:c*d+c*e=4096:=by rw [←mul_add,←Nat.cast_add];exact scale
  change (j:ℝ) ≤ c*d at L
  change c*d<(j:ℝ)+1 at U
  have pair:(initial j).Holds (c*d) (c*e):=by
    dsimp only [Span.Holds,initial]
    push_cast
    have J':(j:ℤ)<4096:=by exact_mod_cast fit
    refine ⟨by positivity,by omega,L,U.le,by linarith only [sum,U],by linarith only [sum,L]⟩
  have P:pathCovers (initial j) c n i k:=by
    rcases names with ⟨a,b⟩|⟨a,b⟩
    · unfold pathCovers;rw [←a,←b];exact Or.inl pair
    · unfold pathCovers;rw [←a,←b];exact Or.inr pair
  have P':(((initial j).history 5 1:ℤ):ℝ) ≤ c^2*(5*M+128*H):=by
    simpa only [M,H,show (2:ℝ)*2^(1+5:ℕ)=128 by norm_num] using history_on_path cp.le rev 5 k 1 late P
  have ar:(q:ℝ)*e ≤ M:=by dsimp only [q,M];exact_mod_cast area
  have cap0:5*4096*(4096-(j:ℝ)-1) ≤ c^2*(5*M+128*H):=by
    have low:4096-(j:ℝ)-1 ≤ c*e:=by linarith only [sum,U]
    have W:=mul_le_mul_of_nonneg_left ar (sq_nonneg c)
    have sqH:0 ≤ H:=sq_nonneg _
    nlinarith only [mul_le_mul_of_nonneg_left low (by norm_num: (0:ℝ) ≤ 5*4096),W,
      mul_nonneg (sq_nonneg c) sqH,congrArg (fun z:ℝ=>z*(c*e)) scale]
  have cap:((budget j:ℤ):ℝ) ≤ c^2*(5*M+128*H):=by
    dsimp only [budget];push_cast;exact max_le (by norm_num at cap0;exact cap0) P'
  have F:100*5*(4096:ℝ)^2*(caps[j/64]!:ℝ) ≤ 199*16384*(budget j:ℝ):=by exact_mod_cast cost_valid j fit
  have R:=mul_le_mul_of_nonneg_right (F.trans (mul_le_mul_of_nonneg_left cap (by norm_num))) (sq_nonneg (q:ℝ))
  have eq:c^2*(q:ℝ)^2=4096^2:=by rw [←mul_pow,scale]
  have A:199*16384*(c^2*(5*M+128*H))*(q:ℝ)^2=199*16384*4096^2*(5*M+128*H):=by
    rw [show 199*16384*(c^2*(5*M+128*H))*(q:ℝ)^2=199*16384*(c^2*(q:ℝ)^2)*(5*M+128*H) by ring,eq]
  rw [A] at R
  change (caps[j/64]!:ℝ)/16384*(q:ℝ)^2 ≤ (199/100)*M+51*H
  nlinarith only [R,show 0 ≤ H from sq_nonneg _]
end MinkowskiSeparation.CenterGrowth.Sibling
end

section
-- OrientedSiblingSlope
namespace MinkowskiSeparation.CenterGrowth.Sibling
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.MixedGrowth OMA.S_oeis_a048820 Set
theorem spatial_radius {n i:ℕ} (fit:i+2 ≤ 2^n) {x:ℝ} (L:point n i ≤ x) (R:x ≤ point n (i+2)):
    let q:ℝ:=den n (i+1)
    let d:ℝ:=if point n (i+1) ≤ x then den n (i+2) else den n i
    q^2*|x-point n (i+1)| *d ≤ q:=by
  let q:ℝ:=den n (i+1)
  have qp:0<q:=by dsimp only [q,den];exact_mod_cast positive n (i+1)
  by_cases side:point n (i+1) ≤ x
  · let d:ℝ:=den n (i+2)
    have dp:0<d:=by dsimp only [d,den];exact_mod_cast positive n (i+2)
    have W:=width n (i+1) (by omega)
    change point n (i+2)-point n (i+1)=1/(q*d) at W
    have T:x-point n (i+1) ≤ 1/(q*d):=by linarith only [W,R]
    have A:=(le_div_iff₀ (mul_pos qp dp)).mp T
    simp only [if_pos side,abs_of_nonneg (sub_nonneg.mpr side)]
    change q^2*(x-point n (i+1))*d ≤ q
    nlinarith only [mul_le_mul_of_nonneg_left A qp.le]
  · let d:ℝ:=den n i
    have dp:0<d:=by dsimp only [d,den];exact_mod_cast positive n i
    have W:=width n i (by omega)
    change point n (i+1)-point n i=1/(d*q) at W
    have T:point n (i+1)-x ≤ 1/(d*q):=by linarith only [W,L]
    have A:=(le_div_iff₀ (mul_pos dp qp)).mp T
    simp only [if_neg side,abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge side))]
    change q^2* (-(x-point n (i+1)))*d ≤ q
    nlinarith only [mul_le_mul_of_nonneg_left A qp.le]
theorem full_shaped_endpoint {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ}
    (fit:i+2 ≤ 2^n) (ld:den n i<den n (i+1)) (rd:den n (i+2)<den n (i+1))
    (x:ℝ) (L:point n i ≤ x) (R:x ≤ point n (i+2)):
    let q:=den n (i+1)
    let d:=if point n (i+1) ≤ x then den n (i+2) else den n i
    (2:ℝ)^n*|f x-f (point n (i+1))| ≤ (caps[angle q d/64]!:ℝ)/16384*(q:ℝ)^2*|x-point n (i+1)|:=by
  let q:=den n (i+1)
  let d:=if point n (i+1) ≤ x then den n (i+2) else den n i
  let v:ℝ:=(q:ℝ)^2*|x-point n (i+1)|
  let θ:ℝ:=(d:ℝ)/q
  let Y:=1-v*(d:ℝ)/q+v
  have pos:0<(q:ℝ):=by exact_mod_cast positive n (i+1)
  have LT:d<q:=by dsimp only [d,q];split <;> assumption
  have u:0 ≤ v:=by dsimp [v];positivity
  have θpos:0 ≤ θ:=by dsimp [θ];positivity
  have θone:θ ≤ 1:=(div_le_one pos).mpr (by exact_mod_cast LT.le)
  have B:=spatial_radius fit L R
  have int_:v*(d:ℝ) ≤ q:=by
    simpa only [q,d,v,Nat.cast_ite] using B
  have eq:Y=1+(1-θ)*v:=by dsimp [Y,θ];ring
  have py:0<Y:=by rw [eq];nlinarith only [mul_nonneg (sub_nonneg.mpr θone) u]
  have arg:v/Y∈Icc (0:ℝ) 1:=⟨div_nonneg u py.le,(div_le_one py).mpr (by dsimp [Y];linarith only [(div_le_one pos).mpr int_])⟩
  obtain ⟨K,group⟩:=angle_group LT
  have shape:=shape_envelope hf (angle q d/64) K arg θpos group
  have cancel_:(1-(1-θ)*(v/Y))*Y=1:=by field_simp;linarith only [eq]
  have V:=mul_le_mul_of_nonneg_right shape py.le
  rw [mul_assoc,cancel_,mul_one,mul_assoc,div_mul_cancel₀ _ py.ne'] at V
  have E:=full_sibling_displacement hf fit ld.le rd.le x
  have img:(2:ℝ)^n*|f x-f (point n (i+1))|=f (v/Y):=by
    simpa only [q,d,v,Y,Nat.cast_ite] using E B
  change _ ≤ (caps[angle q d/64]!:ℝ)/16384*(q:ℝ)^2*_
  rw [img,mul_assoc]
  exact V
end MinkowskiSeparation.CenterGrowth.Sibling
end

section
-- CalibratedSiblingExit
namespace MinkowskiSeparation.CenterGrowth.Sibling
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.MixedGrowth MixedGrowth.Chords Bisection OMA.S_oeis_a048820 Set
theorem calibrated_exit {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x t:ℝ} (fx:f x=x)
    (unit_:t∈Icc (0:ℝ) 1) {n₀ i₀:ℕ} (start:reversedEdge n₀ i₀) (k:ℕ) (late:5 ≤ k)
    (hit:x∈descentCell n₀ i₀ (k+1)) (parent:f t∈descentCell n₀ i₀ k)
    (exit_:f t∉descentCell n₀ i₀ (k+1)) {K:ℝ} (one:1 ≤ K)
    (cost:(199/100)*(2:ℝ)^(n₀+k+1)+51*(heightPair n₀ i₀:ℝ)^2 ≤ K*2^(n₀+k+1)):
    |f t-x| ≤ K*|t-x|:=by
  let n:=n₀+k
  let j:=descent n₀ i₀ k
  let c:=reversedChild n j
  have rev:reversedEdge (n+1) c:=descent_reversed start (k+1)
  have fit:j<2^n:=(descent_reversed start k).1
  have child:c=2*j ∨ c=2*j+1:=MinkowskiSeparation.CenterGrowth.child_choice n j
  change x∈Bisection.cell (n+1) c at hit
  change f t∉Bisection.cell (n+1) c at exit_
  let r:=point (n+1) (2*j+1)
  let M:ℝ:=2^(n+1)
  have mp:0<M:=by dsimp [M];positivity
  obtain ⟨fit2,L,R⟩:=birth_neighbors (q:=den (n+1) (2*j+1)) fit rfl
  have bound:2*j+1 ≤ 2^(n+1):=by omega
  obtain ⟨ru,V⟩:=mesh_value hf bound
  have mid:M*f r=2*j+1:=by
    change M*f (point (n+1) (2*j+1))=_
    rw [V]
    push_cast
    dsimp only [M]
    field_simp
  obtain ⟨lo,hi⟩:=mem_cell.mp parent
  have A:2*(j:ℝ) ≤ M*f t:=by dsimp only [M];rw [pow_succ];nlinarith only [lo]
  have B:M*f t ≤ 2*(j:ℝ)+2:=by dsimp only [M];rw [pow_succ];nlinarith only [hi]
  let a:=den n j
  let b:=den n (j+1)
  have ap:0<a:=positive n j
  have bp:0<b:=positive n (j+1)
  have ld:den (n+1) (2*j)=a:=Fourfold.den_even n j
  have rd:den (n+1) (2*j+2)=b:=by rw [show 2*j+2=2*(j+1) by omega,Fourfold.den_even]
  have q:den (n+1) (2*j+1)=a+b:=Fourfold.den_mid n j
  have pleft:=mesh_value hf (show 2*j ≤ 2^(n+1) by omega)
  have pright:=mesh_value hf fit2
  have lbound:point (n+1) (2*j) ≤ t:=by
    apply ((LevelTest.mono_strict hf).le_iff_le pleft.1 unit_).mp
    rw [pleft.2]
    apply (div_le_iff₀ mp).mpr
    push_cast
    linarith only [A,mul_comm M (f t)]
  have rbound:t ≤ point (n+1) (2*j+2):=by
    apply ((LevelTest.mono_strict hf).le_iff_le unit_ pright.1).mp
    rw [pright.2]
    apply (le_div_iff₀ mp).mpr
    push_cast
    linarith only [B,mul_comm M (f t)]
  have image:=full_shaped_endpoint hf fit2 (by rw [ld,q];omega) (by rw [rd,q];omega) t lbound rbound
  have area:den (n+1) c*den (n+1) (c+1) ≤ 2^(n+1):=by
    have V:=reversed_edge_area rev
    dsimp only at V
    dsimp only [den]
    omega
  have transfer {d e:ℕ} (D:0<d) (E:0<e) (names:(d=a ∧ e=b) ∨ (e=a ∧ d=b)) (add_:a+b=d+e)
      (area':(d+e)*e ≤ 2^(n+1)) (dir:(if r ≤ t then b else a)=d):
      |f t-f r| ≤ K*|t-r|:=by
    have H:=calibrated_cost start k late d e D E names area'
    change M*|f t-f r| ≤ (caps[angle (den (n+1) (2*j+1)) (if r ≤ t then den (n+1) (2*j+2) else den (n+1) (2*j))/64]!:ℝ)/16384*(den (n+1) (2*j+1):ℝ)^2*|t-r| at image
    rw [ld,rd,q,dir,add_] at image
    apply (mul_le_mul_iff_right₀ mp).mp
    exact image.trans ((mul_le_mul_of_nonneg_right (H.trans cost) (abs_nonneg _)).trans_eq (by dsimp only [M,n];ring))
  obtain ⟨ll,ly,ry,rr⟩:=endpoint_toward hf fx rev hit
  rcases child with e|e
  · rw [e] at exit_ hit rev area ll ly ry rr
    have Y:f r<f t:=by
      by_contra! H
      apply exit_
      apply mem_cell.mpr
      unfold Located
      push_cast
      exact ⟨A,by change M*f t ≤ _;linarith only [mid,mul_le_mul_of_nonneg_left H mp.le]⟩
    have T:r<t:=(LevelTest.mono_strict hf).lt_iff_lt ru unit_ |>.mp Y
    have A':(b+a)*a ≤ 2^(n+1):=by rw [ld,q] at area;simpa only [Nat.add_comm b a,Nat.mul_comm (a+b)] using area
    exact MinkowskiSeparation.CenterGrowth.right_anchor ry.le rr.le T.le Y.le one (transfer bp ap (Or.inr ⟨rfl,rfl⟩) (Nat.add_comm ..) A' (if_pos T.le))
  · rw [e] at exit_ hit rev area ll ly ry rr
    have Y:f t<f r:=by
      by_contra! H
      apply exit_
      apply mem_cell.mpr
      unfold Located
      push_cast
      exact ⟨by change _ ≤ M*f t;linarith only [mid,mul_le_mul_of_nonneg_left H mp.le],by linarith only [B]⟩
    have T:t<r:=(LevelTest.mono_strict hf).lt_iff_lt unit_ ru |>.mp Y
    have A':(a+b)*b ≤ 2^(n+1):=by rw [q,rd] at area;exact area
    have cap:=transfer ap bp (Or.inl ⟨rfl,rfl⟩) rfl A' (if_neg (not_le.mpr T))
    have neg:=MinkowskiSeparation.CenterGrowth.right_anchor (x:= -x) (y:= -f r) (r:= -r) (t:= -t) (z:= -f t)
      (neg_le_neg ly.le) (neg_le_neg ll.le) (neg_le_neg T.le) (neg_le_neg Y.le) one (by simpa only [neg_sub_neg,abs_sub_comm (f r) (f t),abs_sub_comm r t] using cap)
    simpa only [neg_sub_neg,abs_sub_comm x (f t),abs_sub_comm x t] using neg
end MinkowskiSeparation.CenterGrowth.Sibling
end

section
-- SlopeTwoCriterion
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh MinkowskiLocalSlopes.Mesh.Blocks MixedGrowth MixedGrowth.Chords Bisection OMA.S_oeis_a048820 Set
theorem reverse_calibrated_with_area {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (rev:reversedRow):
    ∃x∈Ioo (5/12:ℝ) (3/7),f x=x ∧ (∃N:ℕ,∀m≥N,areaPair m (indexAt x m)<2^m) ∧ ∀ε:ℝ,0<ε →
      ∃δ:ℝ,0<δ ∧ ∀t∈Icc (0:ℝ) 1,|t-x|<δ → |f t-x|≤(199/100+ε)*|t-x|:=by
  obtain ⟨n,i,w⟩:=integer_row_adjacent.mp rev
  obtain ⟨x,⟨fx,path⟩,_⟩:=descending_fixed hf w
  have win: x∈Ioo (5/12:ℝ) (3/7):=(reversed_cell_images hf w (path 0)).2.1
  have unit_:x∈Icc (0:ℝ) 1:=⟨by linarith [win.1],by linarith [win.2]⟩
  have half:x∈Ioo (0:ℝ) (1/2):=⟨by linarith [win.1],by linarith [win.2]⟩
  have area (m:ℕ) (hm:n ≤ m):areaPair m (indexAt x m)<2^m:=by
    obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hm
    have w':=descent_reversed w k
    rw [located_index hf half fx (mem_cell.mp (path k))]
    have G:=reversed_edge_area w'
    dsimp only at G
    change (vertex (n+k) (descent n i k)).2*(vertex (n+k) (descent n i k+1)).2<2^(n+k)
    have p:=positive (n+k) (descent n i k)
    omega
  refine ⟨x,win,fx,⟨n,area⟩,?_⟩
  intro ε ep
  let init:ℝ:=(heightPair n i:ℝ)^2
  obtain ⟨K₀,large⟩:=pow_unbounded_of_one_lt (51*init/ε) (by norm_num : (1:ℝ)<2)
  let K:=K₀+5
  let j:=descent n i K
  let m:=n+K
  have V:=descent_reversed w K
  have E:=endpoint_toward hf fx V (path K)
  let e:=min (x-f (point m j)) (f (point m (j+1))-x)
  have epos:0<e:=lt_min (sub_pos.mpr E.2.1) (sub_pos.mpr E.2.2.1)
  obtain ⟨δ,dp,continuity⟩:=(Metric.continuousWithinAt_iff.mp (hf.1 x unit_)) e epos
  refine ⟨δ,dp,?_⟩
  intro t ut near_
  by_cases same:f t=x
  · rw [same,sub_self,abs_zero];positivity
  have d:|f t-x|<e:=by
    have h:=continuity ut (by simpa only [Real.dist_eq] using near_)
    simpa only [Real.dist_eq,fx] using h
  have inside:f t∈descentCell n i K:=by
    obtain ⟨l,u⟩:=abs_lt.mp d
    have L:f (point m j)≤f t:=by linarith only [l,min_le_left (x-f (point m j)) (f (point m (j+1))-x)]
    have R:f t≤f (point m (j+1)):=by linarith only [u,min_le_right (x-f (point m j)) (f (point m (j+1))-x)]
    rw [(mesh_value hf V.1.le).2] at L
    rw [(mesh_value hf V.1).2] at R
    push_cast at R
    exact ⟨L,R⟩
  have leaves:∃k:ℕ,f t∉descentCell n i (K+k):=by
    by_contra! all_
    have stays (k:ℕ):f t∈descentCell n i k:=(antitone_nat_of_succ_le (f:=descentCell n i) (descentCell_nested n i))
      (show k≤K+k by omega) (all_ k)
    exact same (unique_descent_value n i stays path)
  classical
  let h:=Nat.find leaves
  have bad:f t∉descentCell n i (K+h):=Nat.find_spec leaves
  have hz:0<h:=by
    by_contra! z
    have eq:h=0:=by omega
    exact bad (by simpa only [eq,Nat.add_zero] using inside)
  let k:=K+(h-1)
  have prev:f t∈descentCell n i k:=by
    have P:=Nat.find_min leaves (show h-1<h by omega)
    exact not_not.mp P
  have next:f t∉descentCell n i (k+1):=by
    rw [show k+1=K+h by dsimp only [k];omega]
    exact bad
  apply Sibling.calibrated_exit hf fx ut w k (by dsimp only [k,K];omega) (path (k+1)) prev next
    (by linarith only [ep] : 1≤199/100+ε)
  have V:=large.trans_le (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
    (show K₀≤n+k+1 by dsimp only [k,K];omega))
  have A:=(div_lt_iff₀ ep).mp V
  change (199/100)*(2:ℝ)^(n+k+1)+51*init≤(199/100+ε)*2^(n+k+1)
  nlinarith only [A]
end MinkowskiSeparation.CenterGrowth
end

section
-- ChordPathSeparation
namespace MinkowskiSeparation.ChordOscillation
open MinkowskiLocalSlopes.Mesh Bisection MixedGrowth.Chords CenterGrowth
theorem covered_path (p:ℕ→Box) (step:∀n,(p (n+1)=(p n).left ∨ p (n+1)=(p n).right))
    (K:ℝ) (m h:ℕ)
    (ok:∀k≤h,Band (K*(p (m+k)).m) (((p (m+k)).b:ℝ)*(p (m+k)).d)):
    Survives (p m).b (p m).d (K*(p m).m) h:=by
  induction h generalizing m with
  | zero=>rw [Survives];simpa using ok 0 le_rfl
  | succ h ih=>
    rw [Survives]
    refine ⟨by simpa using ok 0 (Nat.zero_le _),?_⟩
    have next:=ih (m+1) (fun k fit=>by
      simpa only [show m+1+k=m+(k+1) by omega] using ok (k+1) (by omega))
    rcases step m with eq|eq
    · left
      rw [eq] at next
      simpa only [Box.left,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,show K*(2*((p m).m:ℝ))=2*(K*(p m).m) by ring] using next
    · right
      rw [eq] at next
      simpa only [Box.right,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,show K*(2*((p m).m:ℝ))=2*(K*(p m).m) by ring] using next
theorem escapes_in_34 (p:ℕ→Box) (step:∀n,p (n+1)=(p n).left ∨ p (n+1)=(p n).right)
    (K:ℝ) (m:ℕ):∃k≤34,27*(K*(p (m+k)).m)≥100*((p (m+k)).b:ℝ)*(p (m+k)).d ∨
       K*(p (m+k)).m<((p (m+k)).b:ℝ)*(p (m+k)).d:=by
  by_contra! all_
  apply leaves_chord_band (Nat.cast_nonneg (p m).b) (Nat.cast_nonneg (p m).d) (K*(p m).m)
  apply covered_path p step
  intro k fit
  have H:=all_ k fit
  exact ⟨by linarith only [H.1],H.2⟩
end MinkowskiSeparation.ChordOscillation
end

section
-- FixedChordOscillation
namespace MinkowskiSeparation.ChordOscillation
open MinkowskiLocalSlopes.Mesh MinkowskiLocalSlopes.Mesh.Blocks Bisection MixedGrowth MixedGrowth.Chords CenterGrowth OMA.S_oeis_a048820 Set
noncomputable def rayBox (x:ℝ) (n:ℕ):Box:=mesh n (address x n)
theorem ray_step {x:ℝ} (xp:0≤x) (n:ℕ):rayBox x (n+1)=(rayBox x n).left ∨ rayBox x (n+1)=(rayBox x n).right:=by
  unfold rayBox
  rw [address_succ xp]
  cases h:bit x n <;> simp [mesh_left,mesh_right]
theorem flat_row {x:ℝ} (xp:0≤x) {N:ℕ} (cap:∀m≥N,areaPair m (indexAt x m)<2^m) (base:ℕ) (late:N≤base):
    ∃k≤34,100*areaPair (base+k) (indexAt x (base+k))≤27*2^(base+k):=by
  obtain ⟨k,K,H|H⟩:=escapes_in_34 (rayBox x) (ray_step xp) 1 base
  · refine ⟨k,K,?_⟩
    rw [one_mul] at H
    change 100*((vertex (base+k) (address x (base+k))).2*(vertex (base+k) (address x (base+k)+1)).2)≤27*2^(base+k)
    rw [←Nat.mul_assoc]
    exact_mod_cast H
  · change (1:ℝ)*(↑(2^(base+k):ℕ))<((vertex (base+k) (address x (base+k))).2:ℝ)*(vertex (base+k) (address x (base+k)+1)).2 at H
    rw [one_mul] at H
    have V:2^(base+k)<areaPair (base+k) (indexAt x (base+k)):=by
      change _<(vertex (base+k) (address x (base+k))).2*(vertex (base+k) (address x (base+k)+1)).2
      exact_mod_cast H
    exact ((not_lt_of_ge V.le) (cap _ (by omega))).elim
theorem flat_secant_at_row {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (half:x∈Ioo (0:ℝ) (1/2))
    (fx:f x=x) {n:ℕ} (cap:100*areaPair n (indexAt x n)≤27*2^n):
    ∃t∈Icc (0:ℝ) 1,t≠x ∧ |t-x|≤1/((n:ℝ)+1) ∧ 100*|f t-x|≤27*|t-x|:=by
  let i:=address x n
  have unit_:x∈Icc (0:ℝ) 1:=⟨half.1.le,by linarith [half.2]⟩
  have Yu:f x∈Ico (0:ℝ) 1:=fx.symm ▸ ⟨half.1.le,by linarith [half.2]⟩
  have nd:Nondyadic (f x):=fx.symm ▸ Orbit.no_left_dyadic hf half fx
  obtain ⟨fit,L,R⟩:=graph_interior hf unit_ Yu nd n
  rw [fx] at fit L R
  let a:=point n i
  let b:=point n (i+1)
  have A:a<x:=L
  have B:x<b:=R
  obtain ⟨au,fa⟩:=mesh_value hf fit.le
  obtain ⟨bu,fb⟩:=mesh_value hf (show i+1≤2^n by omega)
  have fa':f a≤x:=fx ▸ Orbit.increasing hf au unit_ A.le
  have fb':x≤f b:=fx ▸ Orbit.increasing hf unit_ bu B.le
  let P:ℝ:=((vertex n i).2:ℝ)*(vertex n (i+1)).2
  have pp:0<P:=mul_pos (by exact_mod_cast positive n i) (by exact_mod_cast positive n (i+1))
  have dy:f b-f a=1/(2:ℝ)^n:=by dsimp only [a,b];rw [fa,fb];push_cast;ring
  have spatial:b-a=1/P:=width n i fit
  have budget:100*P≤27*(2:ℝ)^n:=by
    unfold P
    change 100*((vertex n i).2*(vertex n (i+1)).2)≤27*2^n at cap
    have C:=cap
    exact_mod_cast C
  have slope:100*(f b-f a)≤27*(b-a):=by
    rw [dy,spatial,mul_one_div,mul_one_div]
    exact (div_le_div_iff₀ (by positivity) pp).mpr budget
  have w:b-a≤1/((n:ℝ)+1):=MinkowskiLocalSlopes.Mesh.Orbit.narrow n i fit
  by_cases G:100*(x-f a)≤27*(x-a)
  · refine ⟨a,au,A.ne,?_,?_⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr A.le)];linarith only [w,B]
    · rw [abs_of_nonpos (sub_nonpos.mpr fa'),abs_of_nonpos (sub_nonpos.mpr A.le)];linarith only [G]
  · refine ⟨b,bu,B.ne',?_,?_⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr B.le)];linarith only [w,A]
    · rw [abs_of_nonneg (sub_nonneg.mpr fb'),abs_of_nonneg (sub_nonneg.mpr B.le)];linarith only [lt_of_not_ge G,slope]
theorem reversing_flat_and_bounded {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (rev:reversedRow):
    ∃x∈Ioo (5/12:ℝ) (3/7),f x=x ∧ (∀δ:ℝ,0<δ → ∃t∈Icc (0:ℝ) 1,t≠x ∧ |t-x|<δ ∧
      100*|f t-x|≤27*|t-x|) ∧ ∀ε:ℝ,0<ε → ∃δ:ℝ,0<δ ∧
      ∀t∈Icc (0:ℝ) 1,|t-x|<δ → |f t-x|≤(199/100+ε)*|t-x|:=by
  obtain ⟨x,S,F,⟨N,A⟩,cap⟩:=reverse_calibrated_with_area hf rev
  have H:x∈Ioo (0:ℝ) (1/2):=⟨by linarith [S.1],by linarith [S.2]⟩
  refine ⟨x,S,F,?_,cap⟩
  intro δ dp
  obtain ⟨m,near_⟩:=exists_nat_one_div_lt dp
  obtain ⟨k,_,low⟩:=flat_row H.1.le A (N+m) (by omega)
  obtain ⟨t,U,ne,d,g⟩:=flat_secant_at_row hf H F low
  have dist:1/(((N+m+k:ℕ):ℝ)+1)≤1/((m:ℝ)+1):=one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast (show m+1≤N+m+k+1 by omega))
  exact ⟨t,U,ne,(d.trans dist).trans_lt near_,g⟩
end MinkowskiSeparation.ChordOscillation
end
namespace UnitRows
def V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
theorem eq_row (n j:ℕ):V n j=MinkowskiLocalSlopes.Mesh.vertex n j:=by
  induction n generalizing j with
  | zero=>rfl
  | succ n ih=>
    change (if j%2=0 then V n (j/2) else ((V n (j/2)).1+(V n (j/2+1)).1,(V n (j/2)).2+(V n (j/2+1)).2))=_
    rw [MinkowskiLocalSlopes.Mesh.vertex,ih,ih];rfl
end UnitRows
open MinkowskiSeparation.ChordOscillation
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R3.H2 := by
  intro f hf rev
  change ∃ n i j:ℕ,i < j ∧ j ≤ 2^n ∧ 5*(UnitRows.V n i).2 < 12*(UnitRows.V n i).1 ∧ 7*(UnitRows.V n j).1 < 3*(UnitRows.V n j).2 ∧ 2^n*(UnitRows.V n i).1 < i*(UnitRows.V n i).2 ∧ j*(UnitRows.V n j).2 < 2^n*(UnitRows.V n j).1 at rev
  simp only [UnitRows.eq_row] at rev
  obtain ⟨x,s,fx,flat,cap⟩:=reversing_flat_and_bounded hf rev
  obtain ⟨δ,dp,B⟩:=cap (1/100) (by norm_num)
  exact ⟨x,s,fx,flat,δ,dp,by simpa only [show (199/100:ℝ)+1/100=2 by norm_num] using B⟩
