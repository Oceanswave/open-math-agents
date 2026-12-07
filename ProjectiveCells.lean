import DyadicFiber
namespace MinkowskiProjective
open Set MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820

structure Four (α : Type) where
  a : α
  b : α
  c : α
  d : α
  deriving DecidableEq

def Four.map {α β} (f : α→β) (v : Four α) : Four β:=⟨f v.a,f v.b,f v.c,f v.d⟩
def Sorted {α} [LT α] (v : Four α) := v.a<v.b ∧ v.b<v.c ∧ v.c<v.d
def Below {α} [LE α] (v w : Four α) := v.a≤w.a ∧ v.b≤w.b ∧ v.c≤w.c ∧ v.d≤w.d
def MinEnd {α} (lo hi : Four α) : Four α := ⟨lo.a,hi.b,lo.c,hi.d⟩
def MaxEnd {α} (lo hi : Four α) : Four α := ⟨hi.a,lo.b,hi.c,lo.d⟩
def cross {α} [Field α] (v : Four α) :=
  (1+(v.c-v.b)/(v.b-v.a))*(1+(v.c-v.b)/(v.d-v.c))

theorem monotone_cross {v w : Four ℝ} (hv : Sorted v) (hw : Sorted w)
    (a : v.a≤w.a) (b : w.b≤v.b) (c : v.c≤w.c) (d : w.d≤v.d) : cross v≤cross w := by
  obtain ⟨e,f,g⟩:=hv
  obtain ⟨h,i,j⟩:=hw
  unfold cross
  gcongr <;> linarith

theorem cross_bounds {lo hi v : Four ℝ} (l : Below lo v) (h : Below v hi)
    (sep : hi.a<lo.b ∧ hi.b<lo.c ∧ hi.c<lo.d) :
    cross (MinEnd lo hi)≤cross v ∧ cross v≤cross (MaxEnd lo hi) := by
  obtain ⟨a,b,c,d⟩:=l
  obtain ⟨A,B,C,D⟩:=h
  obtain ⟨e,f,g⟩:=sep
  have ord : Sorted v := ⟨by linarith,by linarith,by linarith⟩
  constructor
  · apply monotone_cross (v:=MinEnd lo hi) _ ord a B c D
    exact ⟨by dsimp [MinEnd];linarith,by dsimp [MinEnd];linarith,by dsimp [MinEnd];linarith⟩
  · apply monotone_cross (w:=MaxEnd lo hi) ord _ A b C d
    exact ⟨by dsimp [MaxEnd];linarith,by dsimp [MaxEnd];linarith,by dsimp [MaxEnd];linarith⟩

def Lies (A B C D u y : ℝ) := y*(C+D*u)=A+B*u
theorem projective_cross {A B C D : ℝ} {u y : Four ℝ}
    (ua : Lies A B C D u.a y.a) (ub : Lies A B C D u.b y.b)
    (uc : Lies A B C D u.c y.c) (ud : Lies A B C D u.d y.d)
    (pa : 0<C+D*u.a) (pb : 0<C+D*u.b) (pc : 0<C+D*u.c) (pd : 0<C+D*u.d)
    (su : Sorted u) (sy : Sorted y) : cross u=cross y := by
  have diff {s t v w : ℝ} (hs : Lies A B C D s v) (ht : Lies A B C D t w) :
      (w-v)*(C+D*s)*(C+D*t)=(B*C-A*D)*(t-s) := by
    unfold Lies at hs ht
    linear_combination (C+D*s)*ht-(C+D*t)*hs
  have ratio (z : Four ℝ) (h : Sorted z) :
      cross z=((z.c-z.a)*(z.d-z.b))/((z.b-z.a)*(z.d-z.c)) := by
    obtain ⟨x,_,y⟩:=h
    unfold cross
    field_simp [ne_of_gt (sub_pos.mpr x),ne_of_gt (sub_pos.mpr y)]
    <;> ring
  rw [ratio u su,ratio y sy]
  apply (div_eq_div_iff (mul_ne_zero (sub_pos.mpr su.1).ne' (sub_pos.mpr su.2.2).ne')
    (mul_ne_zero (sub_pos.mpr sy.1).ne' (sub_pos.mpr sy.2.2).ne')).mpr
  let q:=(C+D*u.a)*(C+D*u.b)*(C+D*u.c)*(C+D*u.d)
  have qp : 0<q:=mul_pos (mul_pos (mul_pos pa pb) pc) pd
  apply (mul_left_inj' qp.ne').mp
  calc
    _ = (u.c-u.a)*(u.d-u.b)*(((y.b-y.a)*(C+D*u.a)*(C+D*u.b))*((y.d-y.c)*(C+D*u.c)*(C+D*u.d))) := by dsimp [q];ring
    _ = _ := by rw [diff ua ub,diff uc ud]
                conv_rhs => dsimp [q]
                linear_combination -(u.b-u.a)*(u.d-u.c)*(y.d-y.b)*(C+D*u.b)*(C+D*u.d)*(diff ua uc)
                  -(u.b-u.a)*(u.d-u.c)*(B*C-A*D)*(u.c-u.a)*(diff ub ud)
#print axioms projective_cross
end MinkowskiProjective

