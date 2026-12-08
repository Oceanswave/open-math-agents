import OMAReductions.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R2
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
def Box.left (s : Box) : Box := ⟨s.a,s.b,s.a+s.c,s.b+s.d,2*s.j,2*s.m⟩
def Box.right (s : Box) : Box := ⟨s.a+s.c,s.b+s.d,s.c,s.d,2*s.j+1,2*s.m⟩
def mesh (n i : ℕ) : Box := ⟨(vertex n i).1,(vertex n i).2,(vertex n (i+1)).1,
  (vertex n (i+1)).2,i,2^n⟩
theorem mesh_left (n i : ℕ) : mesh (n+1) (2*i)=(mesh n i).left := by
  simp [mesh,Box.left,even_vertex,odd_vertex,add,pow_succ,Nat.mul_comm 2 (2^n)]
theorem mesh_right (n i : ℕ) : mesh (n+1) (2*i+1)=(mesh n i).right := by
  have e : 2*i+1+1=2*(i+1):=by omega
  simp [mesh,Box.right,e,even_vertex,odd_vertex,add,pow_succ,Nat.mul_comm 2 (2^n)]
end MinkowskiSeparation

-- RunWordMesh
namespace MinkowskiSeparation.RunGrowth
open MinkowskiLocalSlopes.Mesh
theorem zeros (n i r:ℕ) :
    (mesh (n+r) (i*2^r)).b=(mesh n i).b ∧
    (mesh (n+r) (i*2^r)).d=r*(mesh n i).b+(mesh n i).d:=by
  induction r with
  | zero=>simp
  | succ r ih=>
    rw [show i*2^(r+1)=2*(i*2^r) by rw [pow_succ];ring,show n+(r+1)=n+r+1 by omega,mesh_left]
    simp only [Box.left,ih.1,ih.2,Nat.add_mul,Nat.one_mul]
    constructor <;> first | trivial | ring | omega
theorem ones (n i r:ℕ) :
    (mesh (n+r) (i*2^r+(2^r-1))).b=r*(mesh n i).d+(mesh n i).b ∧
    (mesh (n+r) (i*2^r+(2^r-1))).d=(mesh n i).d:=by
  induction r with
  | zero=>simp
  | succ r ih=>
    have pos:0<(2:ℕ)^r:=by positivity
    have split_id : i*2^(r+1)+(2^(r+1)-1)=2*(i*2^r+(2^r-1))+1:=by
      rw [pow_succ,←Nat.mul_assoc];omega
    rw [split_id,show n+(r+1)=n+r+1 by omega,mesh_right]
    simp only [Box.right,ih.1,ih.2,Nat.add_mul,Nat.one_mul]
    constructor <;> first | trivial | ring | omega
end MinkowskiSeparation.RunGrowth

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

-- SquaredReversalWitness
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh
def squaredHit (n i:ℕ):Prop :=
  ∃ j∈({i,i+1}:Finset ℕ),29*((vertex n j).2*|intGap n j|:ℤ)^2<((2:ℤ)^n)^2
theorem integer_shape {x y:ℤ} (xp:0 < x) (yp:0 < y) (gap:5*x*y≤x^2-y^2):
    29*(x*y)^2 ≤ (x^2+y^2)^2 := by
  have G:=pow_le_pow_left₀ (show 0≤5*x*y by positivity) gap 2
  nlinarith only [G]
theorem integer_balance {b d L R M:ℤ} (bp:0 < b) (dp:0 < d) (lp:0≤L) (rp:0≤R)
    (budget:d*L+b*R+b*d=M) (shape:29*(b*d)^2 ≤ (b^2+d^2)^2):
    29*(b*L)^2 < M^2 ∨ 29*(d*R)^2 < M^2 := by
  let C:=min (b*L) (d*R)
  have cp:0≤C:=le_min (mul_nonneg bp.le lp) (mul_nonneg dp.le rp)
  have l:=mul_le_mul_of_nonneg_right (min_le_left (b*L) (d*R)) (sq_nonneg d)
  have r:=mul_le_mul_of_nonneg_right (min_le_right (b*L) (d*R)) (sq_nonneg b)
  have room:C*(b^2+d^2)<M*(b*d):=by
    unfold C
    nlinarith only [l,r,congrArg (·*(b*d)) budget,sq_pos_of_pos (mul_pos bp dp)]
  have A:C^2*(b^2+d^2)^2 < M^2*(b*d)^2:=by
    have pos:0 < M*(b*d)+C*(b^2+d^2):=by
      have g:0≤C*(b^2+d^2):=by positivity
      linarith only [room,g]
    nlinarith only [mul_pos (sub_pos.mpr room) pos]
  have B:=mul_le_mul_of_nonneg_left shape (sq_nonneg C)
  have small:29*C^2 < M^2:=by
    apply lt_of_mul_lt_mul_right (a:=(b*d)^2) _ (sq_nonneg _)
    nlinarith only [A,B]
  rcases le_total (b*L) (d*R) with h|h
  · left;simpa only [C,min_eq_left h] using small
  · right;simpa only [C,min_eq_right h] using small
theorem squared_of_shape {n i:ℕ} (rev:reversedEdge n i)
    (shape:let b:ℤ:=(mesh n i).b;let d:ℤ:=(mesh n i).d;29*(b*d)^2≤(b^2+d^2)^2):squaredHit n i := by
  have bp:0<((vertex n i).2:ℤ):=by exact_mod_cast positive n i
  have dp:0<((vertex n (i+1)).2:ℤ):=by exact_mod_cast positive n (i+1)
  rcases integer_balance bp dp (abs_nonneg _) (abs_nonneg _) (gap_budget rev) shape with l|r
  · exact ⟨i,by simp,l⟩
  · exact ⟨i+1,by simp,r⟩
theorem squared_five {n i j:ℕ} (start:reversedEdge n i) (finish:reversedEdge (n+5) j)
    (same:j=i*32 ∨ j=i*32+31):squaredHit n i ∨ squaredHit (n+5) j := by
  let b:ℤ:=(mesh n i).b
  let d:ℤ:=(mesh n i).d
  have bp:0<b:=by dsimp[b];exact_mod_cast positive n i
  have dp:0<d:=by dsimp[d];exact_mod_cast positive n (i+1)
  rcases same with h|h
  · subst j
    obtain ⟨B,D⟩:=MinkowskiSeparation.RunGrowth.zeros n i 5
    norm_num at B D
    by_cases shape:5*b*d≤b^2-d^2
    · exact Or.inl (squared_of_shape start (integer_shape bp dp shape))
    · right;apply squared_of_shape finish;dsimp only
      rw [B,D];push_cast
      have DP:0<5*b+d:=by positivity
      have g:5*(5*b+d)*b≤(5*b+d)^2-b^2:=by linarith only [shape]
      change 29*(b*(5*b+d))^2≤(b^2+(5*b+d)^2)^2
      simpa only [mul_comm (5*b+d) b,add_comm ((5*b+d)^2) (b^2)] using integer_shape DP bp g
  · subst j
    obtain ⟨B,D⟩:=MinkowskiSeparation.RunGrowth.ones n i 5
    norm_num at B D
    by_cases shape:5*d*b≤d^2-b^2
    · left;apply squared_of_shape start
      simpa only [mul_comm d b,add_comm (d^2) (b^2)] using integer_shape dp bp shape
    · right;apply squared_of_shape finish;dsimp only
      rw [B,D];push_cast
      exact integer_shape (show 0<5*d+b by positivity) dp (by linarith only [shape])
end MinkowskiSeparation.MixedGrowth.Chords

-- IntegerRecurrentSeparation
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh
def rareVertex (Q n j:ℕ):Prop :=
  let v:=vertex n j
  j≤2^n ∧ Q<v.2 ∧ 5*v.2<12*v.1 ∧ 7*v.1<3*v.2 ∧ 29*(v.2*|intGap n j|:ℤ)^2<((2:ℤ)^n)^2
theorem hit_rare {Q n i:ℕ} (late:Q+2^Q≤n+2) (rev:reversedEdge n i) (hit:squaredHit n i) :
    ∃ j∈({i,i+1}:Finset ℕ),rareVertex Q n j := by
  obtain ⟨a,b⟩:=arithmetic_height rev
  have large {q:ℕ} (bound:n+2<q+2^q) : Q < q:=by
    by_contra! small;have := Nat.pow_le_pow_right (n:=2) (by decide) small;omega
  have mono:=point_order (Nat.le_succ i) rev.1
  obtain ⟨sz,L,R,_,_⟩:=rev
  have l:=((bounds_at ..).1.mp L).trans_le mono
  have r:=mono.trans_lt ((bounds_at ..).2.mp R)
  obtain ⟨j,mem,gap⟩:=hit
  refine ⟨j,mem,?_⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact ⟨sz.le,large a,L,(bounds_at ..).2.mpr r,gap⟩
  · exact ⟨sz,large b,(bounds_at ..).1.mpr l,R,gap⟩
theorem long_block_witness {Q n u v:ℕ} (late:Q+2^Q≤n) (start:reversedEdge n u)
    (finish:reversedEdge (n+5) v) (hit:v=u*32 ∨ v=u*32+31) :
    ∃ m j:ℕ,rareVertex Q m j := by
  rcases squared_five start finish hit with a|b
  · obtain ⟨j,_,good⟩:=hit_rare (Q:=Q) (by omega) start a
    exact ⟨_,_,good⟩
  · obtain ⟨j,_,good⟩:=hit_rare (Q:=Q) (by omega) finish b
    exact ⟨_,_,good⟩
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
def F:=fun (Q n j:ℕ)=>let v:=V n j;j≤2^n ∧ Q < v.2 ∧ 5*v.2<12*v.1 ∧ 7*v.1<3*v.2 ∧ 29*((v.2:ℤ)*|(j:ℤ)*v.2-(2:ℤ)^n*v.1|)^2<((2:ℤ)^n)^2
theorem eq_rare (Q n j:ℕ):F Q n j ↔ rareVertex Q n j:=by simp only [F,rareVertex,intGap,eq_row]
end RecurringRow

theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R2.H3 := by
  change ∀ Q m u v:ℕ,Q+2^Q ≤ m → RecurringRow.E m u → RecurringRow.E (m+5) v → (v=u*32 ∨ v=u*32+31) → ∃ n j:ℕ,RecurringRow.F Q n j
  simp only [RecurringRow.eq_edge,RecurringRow.eq_rare]
  exact fun _ _ _ _ late a b block=>long_block_witness late a b block
