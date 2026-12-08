import RationalFareyBirth
import FourfoldWidths
open private MinkowskiLocalSlopes.Mesh.Orbit.inherited from DyadicFiber
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Bisection.Fourfold OMA.S_oeis_a048820 Set

theorem fan_dens (n i t:ℕ):let J:=2^t*(i+1)
    den (n+t) (J-1)=den n i+t*den n (i+1) ∧
    den (n+t) J=den n (i+1) ∧ den (n+t) (J+1)=den n (i+2)+t*den n (i+1):=by
  induction t with
  | zero=>simp
  | succ t ih=>
    let J:=2^t*(i+1)
    obtain ⟨l,c,r⟩:=ih
    have jp:0<J:=Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    have step:2^(t+1)*(i+1)=2*J:=by dsimp only [J];rw [pow_succ];ring
    dsimp only
    rw [step,←Nat.add_assoc,show 2*J-1=2*(J-1)+1 by omega,den_mid,den_even,den_mid,
      show J-1+1=J by omega]
    dsimp only [J] at *
    rw [l,c,r,Nat.succ_mul]
    omega

theorem strict_flat_near_vertex {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (fit:i+2≤2^n)
    {q:ℕ} (center:den n (i+1)=q) (ld:den n i≤q) (rd:den n (i+2)≤q)
    {x:ℝ} (unit:x∈Icc (0:ℝ) 1) (t:ℕ)
    (close:|x-point n (i+1)|<1/((q:ℝ)^2*(t+1))):
    (2:ℝ)^(n+t)*|f x-f (point n (i+1))|<1:=by
  let J:=2^t*(i+1)
  let m:=n+t
  have S:0<(2:ℝ)^m:=by positivity
  have naturalS:0<(2:ℕ)^t:=Nat.two_pow_pos _
  have jp:0<J:=Nat.mul_pos naturalS (by omega)
  have right:J+1≤2^m:=by
    have z:=Nat.mul_le_mul_left (2^t) fit
    dsimp only [m,J];rw [pow_add];nlinarith only [z,naturalS]
  have left:J-1<2^m:=by omega
  have plus:J-1+1=J:=by omega
  obtain ⟨l,c,r⟩:=fan_dens n i t
  change den m (J-1)=_ at l
  change den m J=_ at c
  change den m (J+1)=_ at r
  rw [center] at l c r
  have mid:point m J=point n (i+1):=MinkowskiLocalSlopes.Mesh.Orbit.inherited n (i+1) t
  have qp:0<q:=center ▸ positive n (i+1)
  have capL:den m (J-1)*den m J≤q^2*(t+1):=by rw [l,c];nlinarith only [Nat.mul_le_mul_right q ld]
  have capR:den m J*den m (J+1)≤q^2*(t+1):=by rw [c,r];nlinarith only [Nat.mul_le_mul_left q rd]
  have wl:=width m (J-1) left
  have wr:=width m J (by omega)
  rw [plus] at wl
  have scale {a b:ℕ} (ap:0<a) (bp:0<b) (cap:a*b≤q^2*(t+1)):1/((q:ℝ)^2*(t+1))≤1/((a:ℝ)*b):=by
    exact one_div_le_one_div_of_le (by exact_mod_cast Nat.mul_pos ap bp) (by exact_mod_cast cap)
  have gl:=scale (positive m (J-1)) (positive m J) capL
  have gr:=scale (positive m J) (positive m (J+1)) capR
  change point m J-point m (J-1)=1/((den m (J-1):ℝ)*den m J) at wl
  change point m (J+1)-point m J=1/((den m J:ℝ)*den m (J+1)) at wr
  rw [←mid,abs_lt] at close
  have a:=mesh_value hf (n:=m) (i:=J-1) left.le
  have b:=mesh_value hf right
  have cval:=mesh_value hf (n:=m) (i:=J) (by omega)
  unfold den at wl wr
  have low:point m (J-1)<x:=by linarith only [close.1,gl,wl]
  have high:x<point m (J+1):=by linarith only [close.2,gr,wr]
  have lowf:=lt_of_le_of_ne (Orbit.increasing hf a.1 unit low.le) (by
    intro equal
    exact low.ne ((Orbit.dyadic_fiber hf unit m (J-1) (equal.symm.trans a.2)).symm))
  have highf:=lt_of_le_of_ne (Orbit.increasing hf unit b.1 high.le) (by
    intro equal
    exact high.ne (Orbit.dyadic_fiber hf unit m (J+1) (equal.trans b.2)))
  rw [a.2] at lowf;rw [b.2] at highf
  have lowNum:((J-1:ℕ):ℝ)=(J:ℝ)-1:=by rw [Nat.cast_sub jp,Nat.cast_one]
  rw [lowNum,div_lt_iff₀ S] at lowf
  rw [Nat.cast_add,Nat.cast_one,lt_div_iff₀ S] at highf
  rw [←mid,cval.2]
  change (2:ℝ)^m*|f x-(J:ℝ)/2^m|<1
  have eq:(2:ℝ)^m*|f x-(J:ℝ)/2^m|=|(2:ℝ)^m*f x-J|:=by
    calc
      _ = |(2:ℝ)^m*(f x-(J:ℝ)/2^m)|:=by rw [abs_mul,abs_of_pos S]
      _ = _:=by congr 1;field_simp
  rw [eq,abs_lt]
  constructor <;> linarith only [lowf,highf]

theorem flat_near_vertex {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (fit:i+2≤2^n)
    {q:ℕ} (center:den n (i+1)=q) (ld:den n i≤q) (rd:den n (i+2)≤q)
    {x:ℝ} (unit:x∈Icc (0:ℝ) 1) (t:ℕ)
    (close:|x-point n (i+1)|<1/((q:ℝ)^2*(t+1))):
    (2:ℝ)^(n+t)*|f x-f (point n (i+1))|≤1:=
  (strict_flat_near_vertex hf fit center ld rd unit t close).le

#print axioms flat_near_vertex
end MinkowskiSeparation.MixedGrowth

