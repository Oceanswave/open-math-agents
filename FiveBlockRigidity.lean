import PeriodicReversalCap
open private MinkowskiSeparation.RunGrowth.zeros MinkowskiSeparation.RunGrowth.ones from RunWordMesh
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh MinkowskiLocalSlopes.Mesh.Blocks

theorem five_coefficients (t:Fin 32) :
    let w:=mat 5 t
    (t.val≠31 → w.a≤5*w.c ∧ w.a+w.b≤4*w.c+5*w.d ∧ w.b≤4*w.d) ∧
    (t.val≠0 → w.c≤4*w.a ∧ w.c+w.d≤5*w.a+4*w.b ∧ w.d≤5*w.b) := by
  revert t;decide +kernel

theorem five_ratios (t:ℕ) (size:t<32) (x y:ℕ):
    let v:=(mat 5 t).act (x,y)
    (t≠31 → (x+y)*v.1 ≤ (5*x+4*y)*v.2) ∧
    (t≠0 → (x+y)*v.2 ≤ (4*x+5*y)*v.1) := by
  obtain ⟨l,r⟩:=five_coefficients ⟨t,size⟩
  dsimp only [Mtx.act]
  constructor
  · intro h;obtain ⟨a,b,c⟩:=l h
    nlinarith only [Nat.mul_le_mul_right (x^2) a,Nat.mul_le_mul_right (x*y) b,Nat.mul_le_mul_right (y^2) c]
  · intro h;obtain ⟨a,b,c⟩:=r h
    nlinarith only [Nat.mul_le_mul_right (x^2) a,Nat.mul_le_mul_right (x*y) b,Nat.mul_le_mul_right (y^2) c]

theorem rigidity_algebra {U x y A B:ℝ} (cut:5*U^2≤22*U+21) (big:5 < U)
    (xp:0<x) (yp:0<y) (ap:0<A) (bp:0<B)
    (initial:x < U*y) (prior:(x+y)*A≤(5*x+4*y)*B) (final:5*A+B < U*A):False:=by
  have c1:(5*x+4*y)*(U+1)<(5*U+4)*(x+y):=by linarith only [initial]
  have c2:=mul_lt_mul_of_pos_right c1 bp
  have c3:=mul_le_mul_of_nonneg_right prior (show 0≤U+1 by linarith)
  have positive:0<x+y:=by positivity
  have bound:(U+1)*A < (5*U+4)*B:=by
    apply lt_of_mul_lt_mul_left (a:=x+y) _ positive.le
    nlinarith only [c2,c3]
  have f:B<(U-5)*A:=by linarith only [final]
  have strict:=mul_lt_mul_of_pos_left f (show 0<5*U+4 by linarith)
  nlinarith only [bound,strict,mul_le_mul_of_nonneg_right cut ap.le]

def narrowRatio (U:ℝ) (n i:ℕ):Prop :=
  ((mesh n i).b:ℝ) < U*(mesh n i).d ∧ ((mesh n i).d:ℝ) < U*(mesh n i).b

def fivePack (side:Bool) (i:ℕ):ℕ:=32*i+if side then 31 else 0

theorem force_prior_five {U:ℝ} (cut:5*U^2≤22*U+21) (big:5 < U)
    (n i t:ℕ) (size:t<32) (side:Bool)
    (initial:narrowRatio U n i)
    (final:narrowRatio U (n+5+5) (fivePack side (32*i+t))) :
    32*i+t=fivePack (!side) i := by
  let x:=(mesh n i).b
  let y:=(mesh n i).d
  let j:=32*i+t
  let A:=(mesh (n+5) j).b
  let B:=(mesh (n+5) j).d
  have xp:0<(x:ℝ):=by dsimp[x];exact_mod_cast positive n i
  have yp:0<(y:ℝ):=by dsimp[y];exact_mod_cast positive n (i+1)
  have ap:0<(A:ℝ):=by dsimp[A];exact_mod_cast positive (n+5) j
  have bp:0<(B:ℝ):=by dsimp[B];exact_mod_cast positive (n+5) (j+1)
  have matEq :=at_block 5 n i t size
  change (A,B)=(mat 5 t).act (x,y) at matEq
  have geom:=five_ratios t size x y
  dsimp only at geom
  rw [←matEq] at geom
  obtain ⟨L,R⟩:=initial
  cases side with
  | false=>
    by_contra ne
    have miss:t≠31:=by intro v;subst t;simp [fivePack] at ne
    have prior:(x+y:ℝ)*A≤(5*x+4*y)*B:=by exact_mod_cast geom.1 miss
    obtain ⟨x0,y0⟩:=MinkowskiSeparation.RunGrowth.zeros (n+5) j 5
    have idx:fivePack false (32*i+t)=j*2^5:=by simp [fivePack,j,Nat.mul_comm]
    rw [idx] at final
    have f:=final.2;rw [x0,y0] at f;push_cast at f
    exact rigidity_algebra cut big xp yp ap bp L prior f
  | true=>
    by_contra ne
    have miss:t≠0:=by intro v;subst t;simp [fivePack] at ne
    have prior:(y+x:ℝ)*B≤(5*y+4*x)*A:=by
      rw [add_comm (y:ℝ) x,add_comm (5*(y:ℝ)) (4*x)]
      exact_mod_cast geom.2 miss
    obtain ⟨x0,y0⟩:=MinkowskiSeparation.RunGrowth.ones (n+5) j 5
    have idx:fivePack true (32*i+t)=j*2^5+(2^5-1):=by simp [fivePack,j,Nat.mul_comm]
    rw [idx] at final
    have f:=final.1;rw [x0,y0] at f;push_cast at f
    exact rigidity_algebra cut big yp xp bp ap R prior f

#print axioms five_coefficients
#print axioms rigidity_algebra
#print axioms force_prior_five
end MinkowskiSeparation.MixedGrowth.Chords

