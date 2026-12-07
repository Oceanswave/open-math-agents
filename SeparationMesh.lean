import DyadicFiber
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

structure Interior (s : Box) (p q : ℕ) : Prop where
  bp : 0<s.b
  dp : 0<s.d
  mp : 0<s.m
  qp : 0<q
  first : s.a*q<s.b*p
  last : p*s.d<s.c*q
  determinant : s.b*s.c=s.a*s.d+1

theorem Interior.den {s p q} (h : Interior s p q) : s.b+s.d≤q := by
  have lo:=h.first
  have hi:=h.last
  let u:=s.b*p-s.a*q
  let v:=s.c*q-p*s.d
  have eu : s.a*q+u=s.b*p:=by dsimp [u];omega
  have ev : p*s.d+v=s.c*q:=by dsimp [v];omega
  have up : 1≤u:=by dsimp [u];omega
  have vp : 1≤v:=by dsimp [v];omega
  have sum : s.b*v+s.d*u=q:=by
    nlinarith only [congrArg (·*q) h.determinant,congrArg (s.d*·) eu,congrArg (s.b*·) ev]
  have h1:=Nat.mul_le_mul_left s.b vp
  have h2:=Nat.mul_le_mul_left s.d up
  simpa only [Nat.mul_one] using (show s.b*1+s.d*1≤q by omega)

def Except (x : ℝ) : Prop :=
  x=1/2 ∨ x=3/7 ∨ x=8/19 ∨ x=4/7 ∨ x=11/19

def Good (Q : ℕ) (s : Box) : Prop :=
  ∀ {n i : ℕ}, i<2^n → s=mesh n i → ∀ {f : ℝ→ℝ}, IsMinkowskiQuestionMark f →
    ∀ p q : ℕ, q≤Q → Interior s p q →
      Except ((p:ℝ)/q) ∨ 1/(2*(q:ℝ)^2) < |f ((p:ℝ)/q)-(p:ℝ)/q|

theorem range_bound {n i p q : ℕ} (hi : i<2^n) (h : Interior (mesh n i) p q)
    {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) :
    ((i:ℝ)/2^n)≤f ((p:ℝ)/q) ∧ f ((p:ℝ)/q)≤((i:ℝ)+1)/2^n := by
  obtain ⟨l,vl⟩:=mesh_value hf hi.le
  obtain ⟨r,vr⟩:=mesh_value hf (show i+1≤2^n by omega)
  have br : 0<((vertex n i).2:ℝ):=by exact_mod_cast h.bp
  have dr : 0<((vertex n (i+1)).2:ℝ):=by exact_mod_cast h.dp
  have qr : 0<(q:ℝ):=by exact_mod_cast h.qp
  have lo : point n i<(p:ℝ)/q:=(div_lt_div_iff₀ br qr).mpr (by
    simpa only [mul_comm (p:ℝ)] using (show ((vertex n i).1:ℝ)*q<(vertex n i).2*p by exact_mod_cast h.first))
  have up : (p:ℝ)/q<point n (i+1):=(div_lt_div_iff₀ qr dr).mpr (by exact_mod_cast h.last)
  have mem : (p:ℝ)/q∈Icc (0:ℝ) 1:=⟨l.1.trans lo.le,up.le.trans r.2⟩
  have inc:=Orbit.increasing hf
  rw [←vl,show ((i:ℝ)+1)/2^n=f (point n (i+1)) by simpa using vr.symm]
  exact ⟨inc l mem lo.le,inc mem r up.le⟩
end MinkowskiSeparation

