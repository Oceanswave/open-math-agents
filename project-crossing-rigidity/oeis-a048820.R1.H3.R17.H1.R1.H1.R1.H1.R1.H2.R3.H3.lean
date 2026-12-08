import OMAReductions.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R3
/-! Recurrence and integer tests for downward crossings of the diagonal. Credit: @Oceanswave. -/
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
end MinkowskiLocalSlopes.Mesh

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
end MinkowskiLocalSlopes.Mesh.Orbit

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
def mesh (n i : ℕ) : Box := ⟨(vertex n i).1,(vertex n i).2,(vertex n (i+1)).1,
  (vertex n (i+1)).2,i,2^n⟩
end MinkowskiSeparation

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

-- AdjacentReversal
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh Bisection
def reversedEdge (n i:ℕ):Prop:=i < 2^n ∧
  5*(vertex n i).2 < 12*(vertex n i).1 ∧ 7*(vertex n (i+1)).1 < 3*(vertex n (i+1)).2 ∧
  2^n*(vertex n i).1 < i*(vertex n i).2 ∧ (i+1)*(vertex n (i+1)).2 < 2^n*(vertex n (i+1)).1
end MinkowskiSeparation.MixedGrowth.Chords

-- ArithmeticReversal
namespace MinkowskiSeparation.MixedGrowth.Chords
open Set MinkowskiLocalSlopes.Mesh
theorem bounds_at (n k:ℕ):
    (5*(vertex n k).2 < 12*(vertex n k).1 ↔ 5/12 < point n k) ∧
    (7*(vertex n k).1 < 3*(vertex n k).2 ↔ point n k < 3/7):=by
  have dp:0 < ((vertex n k).2:ℝ):=by exact_mod_cast positive n k
  unfold point
  rw [div_lt_div_iff₀ (by norm_num : (0:ℝ) < 12) dp,div_lt_div_iff₀ dp (by norm_num : (0:ℝ) < 7)]
  norm_cast
  constructor <;> simp only [Nat.mul_comm]
end MinkowskiSeparation.MixedGrowth.Chords

-- ReversedEndpointBalance
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set
theorem balanced_endpoint_bound {b d L R c:ℝ} (bp:0<b) (dp:0<d)
    (room:L+R < 1/(b*d)) (shape:b*d ≤ c*(b^2+d^2)) :
    b^2*L < c ∨ d^2*R < c := by
  by_contra! h
  have w: (L+R)*(b*d)<1:=(lt_div_iff₀ (mul_pos bp dp)).mp room
  have gap:=mul_lt_mul_of_pos_right w (mul_pos bp dp)
  have A:=mul_le_mul_of_nonneg_right h.1 (sq_nonneg d)
  have B:=mul_le_mul_of_nonneg_right h.2 (sq_nonneg b)
  nlinarith only [gap,shape,A,B]
theorem ratio_bound {a b k t:ℝ} (ap:0≤a) (kp:0<k) (tk:k≤t) (ratio:t*a≤k*b) :
    (t^2+k^2)*a*b ≤ (k*t)*(a^2+b^2) := by
  have diff:0≤t*b-k*a:=by
    have ab:a≤b:=(le_of_mul_le_mul_left (by nlinarith only [ratio,mul_le_mul_of_nonneg_right tk ap] : k*a≤k*b) kp)
    nlinarith only [mul_le_mul_of_nonneg_right tk (ap.trans ab),mul_le_mul_of_nonneg_left ab kp.le]
  nlinarith only [mul_nonneg (sub_nonneg.mpr ratio) diff]
end MinkowskiSeparation.MixedGrowth.Chords

-- ReversedBirthPrecision
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh
theorem birth_precision (n i:ℕ) (fit:i≤2^n):∃ h J:ℕ,h≤(vertex n i).2 ∧ J*2^n=i*2^h := by
  induction n generalizing i with
  | zero=>exact ⟨0,i,Nat.zero_le _,rfl⟩
  | succ n ih=>
    rcases Nat.mod_two_eq_zero_or_one i with even|odd
    · obtain ⟨j,rfl⟩:∃ j,i=2*j:=⟨i/2,by omega⟩
      obtain ⟨h,J,low,eq⟩:=ih j (by rw [pow_succ] at fit;omega)
      refine ⟨h,J,by rwa [even_vertex],?_⟩
      rw [pow_succ,←Nat.mul_assoc,eq];ring
    · obtain ⟨j,rfl⟩:∃ j,i=2*j+1:=⟨i/2,by omega⟩
      have jf:j<2^n:=by rw [pow_succ] at fit;omega
      have b:=MinkowskiLocalSlopes.Mesh.Orbit.den_sum n j jf
      refine ⟨n+1,2*j+1,?_,rfl⟩
      rw [odd_vertex];change n+1 ≤ (vertex n j).2+(vertex n (j+1)).2;omega
def intGap (n j:ℕ):ℤ:=(j:ℤ)*(vertex n j).2-(2:ℤ)^n*(vertex n j).1
theorem birth_gap {n j:ℕ} (fit:j≤2^n) (nonzero:intGap n j≠0):
    (2:ℤ)^n ≤ (2:ℤ)^(vertex n j).2*|intGap n j| := by
  obtain ⟨h,J,low,same⟩:=birth_precision n j fit
  let e:ℤ:=(J:ℤ)*(vertex n j).2-(2:ℤ)^h*(vertex n j).1
  have eq:(2:ℤ)^h*intGap n j=(2:ℤ)^n*e:=by
    have c:(J:ℤ)*2^n=j*2^h:=by exact_mod_cast same
    unfold intGap;dsimp [e]
    linear_combination -(↑(vertex n j).2:ℤ)*c
  have ne:e≠0:=by
    intro z;rw [z,mul_zero] at eq
    exact nonzero ((mul_eq_zero.mp eq).resolve_left (by positivity))
  have u:1≤|e|:=by have h:=abs_pos.mpr ne;omega
  have absEq:=congrArg abs eq
  simp only [abs_mul,abs_of_nonneg (show 0≤(2:ℤ)^h by positivity),abs_of_nonneg (show 0≤(2:ℤ)^n by positivity)] at absEq
  calc
    _ ≤ (2:ℤ)^n*|e|:=by nlinarith only [mul_le_mul_of_nonneg_left u (show 0≤(2:ℤ)^n by positivity)]
    _ = (2:ℤ)^h*|intGap n j| :=absEq.symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) low) (abs_nonneg _)
theorem gap_budget {n i:ℕ} (rev:reversedEdge n i) :
    let b:ℤ:=(vertex n i).2
    let d:ℤ:=(vertex n (i+1)).2
    d*|intGap n i|+b*|intGap n (i+1)|+b*d=(2:ℤ)^n := by
  let b:ℤ:=(vertex n i).2
  let d:ℤ:=(vertex n (i+1)).2
  have l:(2:ℤ)^n*(vertex n i).1 < (i:ℤ)*(vertex n i).2:=by exact_mod_cast rev.2.2.2.1
  have r:((i:ℤ)+1)*(vertex n (i+1)).2 < (2:ℤ)^n*(vertex n (i+1)).1:=by exact_mod_cast rev.2.2.2.2
  have det:b*(vertex n (i+1)).1=(vertex n i).1*d+1:=by dsimp [b,d];exact_mod_cast oriented n i rev.1
  dsimp only;unfold intGap;push_cast
  rw [abs_of_pos (sub_pos.mpr l),abs_of_neg (sub_neg.mpr r)]
  change d*(_-_)+b*(-(_-_))+b*d=_
  linear_combination (2:ℤ)^n*det
theorem arithmetic_height {n i:ℕ} (rev:reversedEdge n i) :
    n+2 < (vertex n i).2+2^(vertex n i).2 ∧ n+2 < (vertex n (i+1)).2+2^(vertex n (i+1)).2 := by
  let b:ℤ:=(vertex n i).2
  let d:ℤ:=(vertex n (i+1)).2
  have bp:0<b:=by dsimp[b];exact_mod_cast positive n i
  have dp:0<d:=by dsimp[d];exact_mod_cast positive n (i+1)
  have G:intGap n i>0:=by unfold intGap;apply sub_pos.mpr;exact_mod_cast rev.2.2.2.1
  have H:intGap n (i+1)<0:=by unfold intGap;apply sub_neg.mpr;exact_mod_cast rev.2.2.2.2
  have eq:d*|intGap n i|+b*|intGap n (i+1)|+b*d=(2:ℤ)^n:=gap_budget rev
  have L:=birth_gap rev.1.le G.ne'
  have R:=birth_gap rev.1 H.ne
  have dl:d<(2:ℤ)^(vertex n i).2:=by
    apply lt_of_mul_lt_mul_right (a:=|intGap n i|) _ (abs_nonneg _)
    nlinarith only [eq,L,mul_nonneg bp.le (abs_nonneg (intGap n (i+1))),mul_pos bp dp]
  have br:b<(2:ℤ)^(vertex n (i+1)).2:=by
    apply lt_of_mul_lt_mul_right (a:=|intGap n (i+1)|) _ (abs_nonneg _)
    nlinarith only [eq,R,mul_nonneg dp.le (abs_nonneg (intGap n i)),mul_pos bp dp]
  have D:(vertex n (i+1)).2<2^(vertex n i).2:=by dsimp[d] at dl;exact_mod_cast dl
  have B:(vertex n i).2<2^(vertex n (i+1)).2:=by dsimp[b] at br;exact_mod_cast br
  have A:=MinkowskiLocalSlopes.Mesh.Orbit.den_sum n i rev.1
  omega
end MinkowskiSeparation.MixedGrowth.Chords

-- FiveBlockRigidity
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh MinkowskiLocalSlopes.Mesh.Blocks
def narrowRatio (U:ℝ) (n i:ℕ):Prop :=
  ((mesh n i).b:ℝ) < U*(mesh n i).d ∧ ((mesh n i).d:ℝ) < U*(mesh n i).b
end MinkowskiSeparation.MixedGrowth.Chords

-- RigidityThreshold
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set
noncomputable def criticalRatio:ℝ:=(11+Real.sqrt 226)/5
noncomputable def criticalScore:ℝ:=criticalRatio/(1+criticalRatio^2)
theorem ratio_polynomial : 5*criticalRatio^2=22*criticalRatio+21 ∧ 5<criticalRatio := by
  have e:=Real.sq_sqrt (show (0:ℝ)≤226 by norm_num)
  have pos:=Real.sqrt_nonneg (226:ℝ)
  unfold criticalRatio
  constructor
  · nlinarith only [e]
  · nlinarith only [e,pos]
theorem score_polynomial : 1160*criticalScore^2+352*criticalScore=105 ∧ 0<criticalScore := by
  obtain ⟨eq,p⟩:=ratio_polynomial
  have d:0<1+criticalRatio^2:=by positivity
  unfold criticalScore
  constructor
  · field_simp [d.ne']
    linear_combination (-21*criticalRatio^2-22*criticalRatio+5)*eq
  · exact div_pos (by linarith only [p]) d
theorem score_test {z:ℝ} (pos:0≤z):
    z < criticalScore ↔ 1160*z^2+352*z < 105 := by
  obtain ⟨eq,cp⟩:=score_polynomial
  constructor
  · intro h
    nlinarith only [eq,h,mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg cp pos)]
  · contrapose!
    intro h
    nlinarith only [eq,h,mul_nonneg (sub_nonneg.mpr h) (add_nonneg pos cp.le)]
theorem critical_shape {n i:ℕ} (wide:¬narrowRatio criticalRatio n i) :
    let b:ℝ:=(mesh n i).b
    let d:ℝ:=(mesh n i).d
    b*d≤criticalScore*(b^2+d^2) := by
  let b:ℝ:=(mesh n i).b
  let d:ℝ:=(mesh n i).d
  have bp:0<b:=by dsimp [b];exact_mod_cast positive n i
  have dp:0<d:=by dsimp [d];exact_mod_cast positive n (i+1)
  change ¬(b<criticalRatio*d ∧ d<criticalRatio*b) at wide
  have big:1≤criticalRatio:=by linarith only [ratio_polynomial.2]
  have D:0<1+criticalRatio^2:=by positivity
  have bound {x y:ℝ} (xp:0<x) (w:criticalRatio*x≤y):x*y≤criticalScore*(x^2+y^2):=by
    have s:=ratio_bound xp.le (by norm_num : (0:ℝ)<1) big (by simpa only [one_mul] using w : criticalRatio*x≤1*y)
    unfold criticalScore
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ D).mpr
    linarith only [s]
  dsimp only
  by_cases h:b<criticalRatio*d
  · exact bound bp (le_of_not_gt (fun w=>wide ⟨h,w⟩))
  · simpa only [mul_comm d b,add_comm (d^2) (b^2)] using bound dp (le_of_not_gt h)
end MinkowskiSeparation.MixedGrowth.Chords

-- IntegerRigidityThreshold
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh
def wideInteger (n i:ℕ):Prop :=
  let v:=mesh n i
  let X:=max v.b v.d
  let Y:=min v.b v.d
  22*X*Y+21*Y^2≤5*X^2
theorem wide_scalar {x y:ℝ} (xp:0<x) (yp:0<y):
    criticalRatio*y≤x ↔ 22*x*y+21*y^2≤5*x^2 := by
  obtain ⟨eq,big⟩:=ratio_polynomial
  have co:0<5*x+(5*criticalRatio-22)*y:=by
    have h:0<5*criticalRatio-22:=by linarith only [big]
    positivity
  have id:(x-criticalRatio*y)*(5*x+(5*criticalRatio-22)*y)
      =5*x^2-22*x*y-21*y^2:=by linear_combination -(y^2)*eq
  constructor
  · intro h;have s:=mul_nonneg (sub_nonneg.mpr h) co.le;linarith only [s,id]
  · intro h;by_contra! g
    have s:=mul_neg_of_neg_of_pos (sub_neg.mpr g) co;linarith only [s,id,h]
theorem wide_integer_iff (n i:ℕ):wideInteger n i ↔ ¬narrowRatio criticalRatio n i := by
  let b:=(mesh n i).b
  let d:=(mesh n i).d
  have bp:0<(b:ℝ):=by dsimp[b];exact_mod_cast positive n i
  have dp:0<(d:ℝ):=by dsimp[d];exact_mod_cast positive n (i+1)
  change 22*max b d*min b d+21*(min b d)^2≤5*(max b d)^2 ↔ ¬((b:ℝ)<criticalRatio*d ∧ (d:ℝ)<criticalRatio*b)
  have big:1 < criticalRatio:=by linarith only [ratio_polynomial.2]
  rcases le_total b d with h|h
  · rw [max_eq_right h,min_eq_left h]
    have bd:(b:ℝ)≤d:=by exact_mod_cast h
    have small:(b:ℝ)<criticalRatio*d:=by nlinarith only [bd,mul_pos (sub_pos.mpr big) dp]
    simp only [small,true_and,not_lt]
    rw [wide_scalar dp bp]
    exact_mod_cast Iff.rfl
  · rw [max_eq_left h,min_eq_right h]
    have db:(d:ℝ)≤b:=by exact_mod_cast h
    have small:(d:ℝ)<criticalRatio*b:=by nlinarith only [db,mul_pos (sub_pos.mpr big) bp]
    simp only [small,and_true,not_lt]
    rw [wide_scalar bp dp]
    exact_mod_cast Iff.rfl
def scoreHit (n j:ℕ):Prop:=
  let z:ℤ:=(vertex n j).2*|intGap n j|
  let M:ℤ:=2^n
  1160*z^2+352*z*M<105*M^2
theorem integer_score_hit {n i:ℕ} (rev:reversedEdge n i) (wide:wideInteger n i):
    ∃ j∈({i,i+1}:Finset ℕ),scoreHit n j := by
  let b:ℝ:=(mesh n i).b
  let d:ℝ:=(mesh n i).d
  let M:ℝ:=2^n
  let L:ℝ:=↑|intGap n i|
  let R:ℝ:=↑|intGap n (i+1)|
  have bp:0<b:=by dsimp[b];exact_mod_cast positive n i
  have dp:0<d:=by dsimp[d];exact_mod_cast positive n (i+1)
  have mp:0<M:=by dsimp[M];positivity
  have lp:0≤L:=by dsimp[L];exact_mod_cast abs_nonneg (intGap n i)
  have rp:0≤R:=by dsimp[R];exact_mod_cast abs_nonneg (intGap n (i+1))
  have eq:d*L+b*R+b*d=M:=by dsimp[b,d,L,R,M];exact_mod_cast gap_budget rev
  have room:L/(b*M)+R/(d*M)<1/(b*d):=by
    field_simp
    nlinarith only [mul_pos bp dp,eq]
  have s:=critical_shape ((wide_integer_iff ..).mp wide)
  have smaller {x A:ℝ} (xp:0<x) (ap:0≤A) (h:x^2*(A/(x*M))<criticalScore):
      1160*(x*A)^2+352*(x*A)*M<105*M^2:=by
    have id:x^2*(A/(x*M))=x*A/M:=by field_simp
    have g:= (score_test (z:=x*A/M) (by positivity)).mp (id ▸ h)
    field_simp at g
    nlinarith only [g]
  rcases balanced_endpoint_bound bp dp room s with l|r
  · refine ⟨i,by simp,?_⟩
    have z:=smaller bp lp l
    dsimp[b,L,M] at z
    unfold scoreHit
    exact_mod_cast z
  · refine ⟨i+1,by simp,?_⟩
    have z:=smaller dp rp r
    dsimp[d,R,M] at z
    unfold scoreHit
    exact_mod_cast z
end MinkowskiSeparation.MixedGrowth.Chords

-- RigidityVertexTest
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh
def rigidRare (Q n j:ℕ):Prop :=
  let v:=vertex n j
  j≤2^n ∧ Q < v.2 ∧ 5*v.2<12*v.1 ∧ 7*v.1<3*v.2 ∧ scoreHit n j
theorem large_ratio_witness {Q n i:ℕ} (late:Q+2^Q≤n) (rev:reversedEdge n i) (wide:wideInteger n i):
    ∃ j∈({i,i+1}:Finset ℕ),rigidRare Q n j := by
  obtain ⟨a,b⟩:=arithmetic_height rev
  have large {q:ℕ} (bound:n+2 < q+2^q) : Q < q:=by
    by_contra! small;have P:2^q≤2^Q:=Nat.pow_le_pow_right (by decide) small;omega
  have mono:=point_order (Nat.le_succ i) rev.1
  obtain ⟨j,mem,gap⟩:=integer_score_hit rev wide
  obtain ⟨sz,L,R,_,_⟩:=rev
  have l:=((bounds_at ..).1.mp L).trans_le mono
  have r:=mono.trans_lt ((bounds_at ..).2.mp R)
  refine ⟨j,mem,?_⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact ⟨sz.le,large a,L,(bounds_at ..).2.mpr r,gap⟩
  · exact ⟨sz,large b,(bounds_at ..).1.mpr l,R,gap⟩
end MinkowskiSeparation.MixedGrowth.Chords
namespace RecurringRow
def V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
theorem eq_row (n j:ℕ) : V n j=MinkowskiLocalSlopes.Mesh.vertex n j:=by
  induction n generalizing j with
  | zero=>rfl
  | succ n ih=>
    change (if j%2=0 then V n (j/2) else ((V n (j/2)).1+(V n (j/2+1)).1,(V n (j/2)).2+(V n (j/2+1)).2))=_
    rw [MinkowskiLocalSlopes.Mesh.vertex,ih,ih];rfl
def E (n i:ℕ):Prop:=i < 2^n ∧ 5*(V n i).2 < 12*(V n i).1 ∧ 7*(V n (i+1)).1 < 3*(V n (i+1)).2 ∧ 2^n*(V n i).1 < i*(V n i).2 ∧ (i+1)*(V n (i+1)).2 < 2^n*(V n (i+1)).1
theorem eq_edge (n i:ℕ):E n i ↔ MinkowskiSeparation.MixedGrowth.Chords.reversedEdge n i:=by
  simp only [E,eq_row,MinkowskiSeparation.MixedGrowth.Chords.reversedEdge]
end RecurringRow
open MinkowskiSeparation.MixedGrowth.Chords
namespace RecurringRow
def W:=fun (n i:ℕ)=>let X:=max (V n i).2 (V n (i+1)).2;let Y:=min (V n i).2 (V n (i+1)).2;22*X*Y+21*Y^2≤5*X^2
theorem eq_wide (n i:ℕ):W n i ↔ wideInteger n i := by simp only [W,wideInteger,eq_row,MinkowskiSeparation.mesh]
end RecurringRow

namespace RecurringRow
def F:=fun (Q n j:ℕ)=>let v:=V n j;j≤2^n ∧ Q < v.2 ∧ 5*v.2<12*v.1 ∧ 7*v.1<3*v.2 ∧ (let z:ℤ:=v.2*|(j:ℤ)*v.2-(2:ℤ)^n*v.1|;let M:ℤ:=2^n;1160*z^2+352*z*M<105*M^2)
theorem eq_rare (Q n j:ℕ):F Q n j ↔ rigidRare Q n j:=by simp only [F,rigidRare,scoreHit,intGap,eq_row]
end RecurringRow

theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R3.H3 := by
  change ∀ Q m u:ℕ,Q+2^Q ≤ m → RecurringRow.E m u → RecurringRow.W m u → ∃ j∈({u,u+1}:Finset ℕ),RecurringRow.F Q m j
  simp only [RecurringRow.eq_edge,RecurringRow.eq_wide,RecurringRow.eq_rare]
  exact fun _ _ _ late a b=>large_ratio_witness late a b
