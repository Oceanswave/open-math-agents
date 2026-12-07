import HomogeneousBounds
namespace MinkowskiProjective.Bounds
open Set MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820
def castFour (v : Four ℤ) : Four ℝ:=v.map (fun x : ℤ=>(x:ℝ))
structure Region where
  l : Four ℤ
  h : Four ℤ
  deriving DecidableEq
def Contains (r : Region) (v : Four ℝ) := between (castFour r.l) v (castFour r.h)
def topZ (r : Region) : Four ℤ:=⟨r.h.a,r.h.b,r.l.c,r.l.d⟩
def bottomZ (r : Region) : Four ℤ:=⟨r.l.a,r.l.b,r.h.c,r.h.d⟩
def dot (s v : Four ℤ) : ℤ:=s.a*v.a+s.b*v.b+s.c*v.c+s.d*v.d
def covector (N k a b : ℕ) : Four ℤ:=
  ⟨(N:ℤ)*((b:ℤ)-a),(N:ℤ)*a,-(k:ℤ)*((b:ℤ)-a),-(k:ℤ)*a⟩
structure Window where
  ll : Four ℤ
  lr : Four ℤ
  hl : Four ℤ
  hr : Four ℤ
  deriving DecidableEq
def window (w i : ℕ) : Window:=
  let a:=vertex w i
  let b:=vertex w (i+1)
  ⟨covector (2^w) i a.1 a.2,covector (2^w) i b.1 b.2,
    covector (2^w) (i+1) a.1 a.2,covector (2^w) (i+1) b.1 b.2⟩
def passes (r : Region) (s : Window) : Bool:=
  (decide (0≤dot s.ll (topZ r)) || decide (0≤dot s.lr (topZ r))) &&
    (decide (dot s.hl (bottomZ r)≤0) || decide (dot s.hr (bottomZ r)≤0))

private theorem integral (N k a b : ℕ) (v : Four ℤ) (bp : 0<b) (np : 0<N) :
    (dot (covector N k a b) v:ℝ)=((N:ℝ)*b)*delta (castFour v) ((k:ℝ)/N) ((a:ℝ)/b) := by
  have positiveB : (b:ℝ)≠0:=by exact_mod_cast bp.ne'
  have positiveN : (N:ℝ)≠0:=by exact_mod_cast np.ne'
  simp only [dot,covector,castFour,Four.map,delta,line,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_neg,Int.cast_natCast]
  field_simp [positiveB,positiveN]
  ring
private theorem lower_sign (w i j : ℕ) (v : Four ℤ) :
    (0≤delta (castFour v) ((i:ℝ)/2^w) (point w j)) ↔
    0≤dot (covector (2^w) i (vertex w j).1 (vertex w j).2) v := by
  have e:=integral (2^w) i (vertex w j).1 (vertex w j).2 v (positive w j) (by positivity)
  push_cast at e
  have scale : 0<(2:ℝ)^w*((vertex w j).2:ℝ):=mul_pos (by positivity) (by exact_mod_cast positive w j)
  rw [←Int.cast_nonneg_iff (R:=ℝ),e,mul_nonneg_iff_of_pos_left scale]
  rfl
private theorem upper_sign (w i j : ℕ) (v : Four ℤ) :
    (delta (castFour v) ((i:ℝ)/2^w) (point w j)≤0) ↔
    dot (covector (2^w) i (vertex w j).1 (vertex w j).2) v≤0 := by
  have e:=integral (2^w) i (vertex w j).1 (vertex w j).2 v (positive w j) (by positivity)
  push_cast at e
  have scale : 0<(2:ℝ)^w*((vertex w j).2:ℝ):=mul_pos (by positivity) (by exact_mod_cast positive w j)
  rw [←Int.cast_nonpos (R:=ℝ),e]
  constructor
  · exact fun h=>mul_nonpos_of_nonneg_of_nonpos scale.le h
  · intro h
    by_contra! fail
    exact (not_lt_of_ge h) (mul_pos scale fail)

theorem integer_corners {v : Four ℝ} {r : Region} {w i : ℕ} {x y : ℝ} (inside_ : Contains r v)
    (pc : 0≤v.c) (pd : 0≤v.d) (hx : x∈Icc (0:ℝ) 1) (hit : onGraph v x y)
    (l : point w i≤x) (h : x≤point w (i+1)) (a : (i:ℝ)/2^w≤y) (b : y≤(i+1:ℝ)/2^w) :
    passes r (window w i)=true := by
  obtain ⟨lo,hi⟩:=corners inside_ pc pd hx hit l h a b (by positivity)
  simp only [passes,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · exact lo.imp ((lower_sign w i i (topZ r)).mp) ((lower_sign w i (i+1) (topZ r)).mp)
  · have hi' : delta (castFour (bottomZ r)) (((i+1:ℕ):ℝ)/2^w) (point w i)≤0 ∨
        delta (castFour (bottomZ r)) (((i+1:ℕ):ℝ)/2^w) (point w (i+1))≤0:=by simpa only [Nat.cast_add,Nat.cast_one,bottom,bottomZ,castFour,Four.map] using hi
    exact hi'.imp ((upper_sign w (i+1) i (bottomZ r)).mp) ((upper_sign w (i+1) (i+1) (bottomZ r)).mp)
#print axioms integer_corners
end MinkowskiProjective.Bounds

