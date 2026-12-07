import MillionOrbit
import OrbitGrid
import ArithmeticOrbitRate
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820 MinkowskiMidpoints.IndexRecovery

theorem fixed_bracket_paths {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f)
    {a b z : ℝ} (al : 0≤a) (br : b≤1) (fa : f a=a) (fb : f b=b) (az : a≤z) (zb : z≤b) (i : ℕ) :
    a≤(f^[i]) z ∧ (f^[i]) z≤b := by
  induction i with
  | zero=>exact ⟨az,zb⟩
  | succ i ih=>
    rw [Function.iterate_succ_apply']
    have mid : (f^[i]) z∈Icc (0:ℝ) 1 := ⟨al.trans ih.1,ih.2.trans br⟩
    have ab:=az.trans zb
    exact ⟨fa ▸ increasing hf ⟨al,ab.trans br⟩ mid ih.1,fb ▸ increasing hf mid ⟨al.trans ab,br⟩ ih.2⟩

private theorem scale_grid {a s t : ℕ} (le : s≤t) : (2:ℝ)^s*((a:ℝ)/2^t)=(a:ℝ)/2^(t-s) := by
  have poweq : (2:ℝ)^t=2^s*2^(t-s) := (congrArg (fun j:ℕ=>(2:ℝ)^j) (show t=s+(t-s) by omega)).trans (pow_add _ _ _)
  rw [poweq]
  field_simp

theorem trapped_prefix {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {m k : ℕ}
    (deep : 1000005 < m) (odd : k%2=1) (mem : (k:ℝ)/2^m∈Ioo (5/12:ℝ) (3/7))
    (stays : ∀ n : ℕ, |(f^[n]) ((k:ℝ)/2^m)-(k:ℝ)/2^m|≤1/2^m) (i : ℕ) :
    let v:=(nextDyad^[i]) (k,m)
    v.1/2^(v.2-1000005)=13*2^1000000+j1000000 := by
  let J:=13*2^1000000+j1000000
  let z:=(k:ℝ)/2^m
  let v:=(nextDyad^[i]) (k,m)
  obtain ⟨a,ha,b,hb,fa,fb,az,zb⟩:=strict_bracket hf odd mem stays
  obtain ⟨l,u⟩:=fixed_bracket_paths hf ha.1.le (by linarith [hb.2]) fa fb az.le zb.le i
  have pos : 0<k := by omega
  have fit : k<2^m := by exact_mod_cast (div_lt_one (by positivity)).mp (show (k:ℝ)/2^m<1 by linarith [mem.2])
  obtain ⟨od,_,small,two,rate⟩:=orbit_rate odd pos fit (by omega) i
  change 10^i*(m-1)≤7^i*(v.2-1) at rate
  have high : 1000005 ≤ v.2 := by
    by_contra! bad
    have scaled:=Nat.mul_le_mul_right (m-1) (Nat.pow_le_pow_left (by decide : 7≤10) i)
    have less:=Nat.mul_lt_mul_of_pos_left (show v.2-1 < m-1 by omega) (by positivity : 0<7^i)
    omega
  have eq:=orbit_eq hf (k,m) fit.le i
  change (f^[i]) z=dyad v at eq
  change a≤(f^[i]) z at l
  change (f^[i]) z≤b at u
  rw [eq] at l u
  have ne : f (dyad v)≠dyad v := no_dyadic_fixed hf two od small.le
  have left:=l.lt_of_ne (by rintro same;apply ne;simpa only [←same] using fa)
  have right:=u.lt_of_ne (by rintro same;apply ne;simpa only [same] using fb)
  have low:= (fixed_cell MinkowskiMidpoints.Batch.Compact.p1000000 index1000000 hf ha fa).1
  have upper:=(fixed_cell MinkowskiMidpoints.Batch.Compact.p1000000 index1000000 hf hb fb).2
  change (J:ℝ)≤2^1000005*a at low
  change 2^1000005*b≤(J:ℝ)+1 at upper
  have L:=low.trans_lt (mul_lt_mul_of_pos_left left (by positivity))
  have U:=(mul_lt_mul_of_pos_left right (by positivity)).trans_le upper
  let d:=v.2-1000005
  have e : (2:ℝ)^1000005*dyad v=(v.1:ℝ)/2^d := scale_grid high
  rw [e] at L U
  have lb : J*2^d<v.1 := by exact_mod_cast (lt_div_iff₀ (by positivity)).mp L
  have ub : v.1<(J+1)*2^d := by exact_mod_cast (div_lt_iff₀ (by positivity)).mp U
  have h:= (Nat.div_lt_iff_lt_mul (by positivity)).mpr ub
  have g:= (Nat.le_div_iff_mul_le (by positivity)).mpr lb.le
  change v.1/2^d=J
  omega
end MinkowskiLocalSlopes.Mesh.Orbit

