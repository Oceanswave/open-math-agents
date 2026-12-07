import Jump
namespace MinkowskiMidpoints

theorem descend_append (a i b j : ℕ) (hi : i<2^a) (hj : j<2^b) (v : Residual) :
    descendR (a+b) (i*2^b+j) v = descendR b j (descendR a i v) := by
  induction a generalizing i v with
  | zero =>
    have : i=0 := by simpa using hi
    simp [this,descendR]
  | succ s ih =>
    rw [show s+1+b=(s+b)+1 by omega,descendR]
    by_cases lo : i<2^s
    · have chk : i*2^b+j<2^(s+b) := by
        rw [pow_add]
        have e := Nat.mul_le_mul_right (2^b) (show i+1≤2^s by omega)
        rw [Nat.add_mul,one_mul] at e
        omega
      rw [if_pos chk,descendR,if_pos lo]
      exact ih i lo (leftR v)
    · have ge : 2^s≤ i := by omega
      have chk : 2^(s+b)≤ i*2^b+j := by rw [pow_add];exact (Nat.mul_le_mul_right _ ge).trans (by omega)
      rw [if_neg (not_lt.mpr chk),descendR,if_neg lo]
      have sub : i*2^b+j-2^(s+b)=(i-2^s)*2^b+j := by
        rw [pow_add,Nat.sub_mul]
        have e := Nat.mul_le_mul_right (2^b) ge
        omega
      rw [sub]
      apply ih
      rw [pow_succ] at hi
      omega

structure JMat where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def JMat.comp (x y : JMat) : JMat :=
  ⟨x.a*y.a+x.c*y.b,x.b*y.a+x.d*y.b,x.a*y.c+x.c*y.d,x.b*y.c+x.d*y.d⟩

def JMat.act (x : JMat) (s j : ℕ) (v : Residual) : Residual :=
  let t := v.t*x.a+v.u*x.b
  let u := v.t*x.c+v.u*x.d
  ⟨t,u,(2:ℤ)^s*(v.d*x.a+v.e*x.b)+j*t,(2:ℤ)^s*(v.d*x.c+v.e*x.d)+j*u⟩

theorem JMat.act_comp (x y : JMat) (s i t j : ℕ) (v : Residual) :
    (x.comp y).act (s+t) (i*2^t+j) v=y.act t j (x.act s i v) := by
  unfold JMat.act JMat.comp
  push_cast
  rw [pow_add]
  congr 1 <;> ring

inductive JPath where
  | left | right | join (first second : JPath)

def JPath.size : JPath → ℕ
  | .left | .right => 1
  | .join p q => p.size+q.size

def JPath.idx : JPath → ℕ
  | .left => 0
  | .right => 1
  | .join p q => p.idx*2^q.size+q.idx

def JPath.mat : JPath → JMat
  | .left => ⟨1,0,1,1⟩
  | .right => ⟨1,1,0,1⟩
  | .join p q => p.mat.comp q.mat

theorem JPath.bound (p : JPath) : p.idx<2^p.size := by
  induction p with
  | left | right => decide
  | join p q hp hq =>
    simp only [JPath.size,JPath.idx,pow_add]
    have h := Nat.mul_le_mul_right (2^q.size) (show p.idx+1≤2^p.size by omega)
    rw [Nat.add_mul,one_mul] at h
    omega

theorem JPath.exact (p : JPath) (v : Residual) :
    descendR p.size p.idx v=p.mat.act p.size p.idx v := by
  induction p generalizing v with
  | left => simp [JPath.size,JPath.idx,JPath.mat,descendR,leftR,JMat.act]
  | right =>
    simp [JPath.size,JPath.idx,JPath.mat,descendR,rightR,JMat.act]
    ring
  | join p q hp hq =>
    simp only [JPath.size,JPath.idx,JPath.mat,descend_append _ _ _ _ p.bound q.bound,hp,hq,JMat.act_comp]

theorem jump_matrix (n : ℕ) (p : JPath) (v : Residual)
    (live : rowsR n=[v]) (box : inside p.size p.idx v) :
    rowsR (n+p.size)=[p.mat.act p.size p.idx v] := by
  rw [←p.exact]
  exact jump_single n _ _ live p.bound box

end MinkowskiMidpoints
