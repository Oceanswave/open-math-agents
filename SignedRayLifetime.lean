import CentralRayOverlap
namespace MinkowskiSeparation.LevelTest
open Set MinkowskiLocalSlopes.Mesh MixedGrowth

def rayDet (m j:ℕ):ℤ:=(2:ℤ)^m*(vertex m j).1-(j:ℤ)*(vertex m j).2

private theorem cancel_bound (v x y u:ℝ) (X:0<x) (Y:0<y) (U:0<u):
    v/(x*y)≤1/(x*u) ↔ v*u≤y:=by
  rw [div_le_div_iff₀ (mul_pos X Y) (mul_pos X U),one_mul,show v*(x*u)=x*(v*u) by ring,mul_le_mul_iff_right₀ X]

theorem signed_ray_law {m i:ℕ} (fit:i+1<2^m) (k:ℕ):
    let j:=i+1;let J:=2^k*j;let D:=rayDet m j;let M:ℤ:=2^m
    let q:ℤ:=(vertex m j).2;let b:ℤ:=(vertex m i).2;let d:ℤ:=(vertex m (i+2)).2
    ((fineOverlap (m+k) (J-1)).Nonempty ↔ D*(b+k*q)≤M ∧ (-D)*2^k≤q) ∧
    ((fineOverlap (m+k) J).Nonempty ↔ (-D)*(d+k*q)≤M ∧ D*2^k≤q):=by
  dsimp only
  let j:=i+1
  let M:ℝ:=2^m
  let q:ℝ:=(vertex m j).2
  let p:ℝ:=(vertex m j).1
  let b:ℝ:=(vertex m i).2
  let d:ℝ:=(vertex m (i+2)).2
  let D:ℝ:=rayDet m j
  have Q:0<q:=by dsimp only [q];exact_mod_cast positive m j
  have B:0<b:=by dsimp only [b];exact_mod_cast positive m i
  have R:0<d:=by dsimp only [d];exact_mod_cast positive m (i+2)
  have P:0<M:=by dsimp [M];positivity
  have K:0<(2:ℝ)^k:=by positivity
  have Z:D=M*p-j*q:=by simp [D,M,p,q,rayDet]
  have disp:point m j-(j:ℝ)/M=D/(M*q):=by
    change p/q-(j:ℝ)/M=_
    rw [Z];field_simp
  have nd:(j:ℝ)/M-point m j=(-D)/(M*q):=by rw [neg_div,←disp];ring
  have E:=central_ray_overlap fit k
  dsimp only at E
  change ((_ ↔ point m j-(j:ℝ)/M≤1/(q*(b+k*q)) ∧ (j:ℝ)/M-point m j≤1/(2:ℝ)^(m+k)) ∧
    (_ ↔ (j:ℝ)/M-point m j≤1/(q*(d+k*q)) ∧ point m j-(j:ℝ)/M≤1/(2:ℝ)^(m+k))) at E
  rw [disp,nd,pow_add] at E
  have L (x t:ℝ) (pos:0<t):x/(M*q)≤1/(q*t) ↔ x*t≤M:=by rw [mul_comm M q];exact cancel_bound x q M t Q P pos
  rw [L D _ (by positivity),L (-D) _ (by positivity),cancel_bound (-D) M q _ P Q K,cancel_bound D M q _ P Q K] at E
  dsimp only [D,M,b,d,q,j] at E
  exact_mod_cast E

theorem ray_cutoffs {m i:ℕ} (fit:i+1<2^m) (k:ℕ) (delta:rayDet m (i+1)≠0):
    let j:=i+1;let J:=2^k*j;let M:=2^m;let q:=(vertex m j).2
    M≤k*q → q<2^k → fineOverlap (m+k) (J-1)=∅ ∧ fineOverlap (m+k) J=∅:=by
  dsimp only
  intro far near
  obtain ⟨L,R⟩:=signed_ray_law fit k
  try dsimp only at L R
  have B:0<((vertex m i).2:ℤ):=by exact_mod_cast positive m i
  have S:0<((vertex m (i+2)).2:ℤ):=by exact_mod_cast positive m (i+2)
  have Q:0<((vertex m (i+1)).2:ℤ):=by exact_mod_cast positive m (i+1)
  have F:(2:ℤ)^m≤(k:ℤ)*(vertex m (i+1)).2:=by exact_mod_cast far
  have N:((vertex m (i+1)).2:ℤ)<(2:ℤ)^k:=by exact_mod_cast near
  have n:(0:ℤ)≤(2:ℤ)^k:=by positivity
  have nk:0≤(k:ℤ)*(vertex m (i+1)).2:=by positivity
  by_cases sign:0<rayDet m (i+1)
  · have h:1≤rayDet m (i+1):=by omega
    refine ⟨Set.not_nonempty_iff_eq_empty.mp (fun hit=>?_),Set.not_nonempty_iff_eq_empty.mp (fun hit=>?_)⟩
    · have x:=(L.mp hit).1
      have G:=mul_le_mul_of_nonneg_right h (add_nonneg B.le nk)
      nlinarith only [x,F,B,G]
    · have x:=(R.mp hit).2;nlinarith only [x,N,mul_le_mul_of_nonneg_right h n]
  · have h:1≤ -rayDet m (i+1):=by omega
    refine ⟨Set.not_nonempty_iff_eq_empty.mp (fun hit=>?_),Set.not_nonempty_iff_eq_empty.mp (fun hit=>?_)⟩
    · have x:=(L.mp hit).2;nlinarith only [x,N,mul_le_mul_of_nonneg_right h n]
    · have x:=(R.mp hit).1
      have G:=mul_le_mul_of_nonneg_right h (add_nonneg S.le nk)
      nlinarith only [x,F,S,G]
#print axioms signed_ray_law
#print axioms ray_cutoffs
end MinkowskiSeparation.LevelTest

