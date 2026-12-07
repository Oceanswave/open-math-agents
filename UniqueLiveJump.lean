import LiveFareyPaths
import RationalJumpBound
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump

def Locked (s:Box) := ∃ k:ℕ,s.m=2^k ∧ s=mesh k s.j ∧ UniqueAt k s.j

def Nested (s t:Box) := s.m ≤ t.m ∧ t.j*s.b<t.m*s.a ∧ t.m*s.c<(t.j+1)*s.d
instance (s t:Box) : Decidable (Nested s t):=by unfold Nested;infer_instance

theorem lock {s t:Box} (source:Locked s) (reach:Reach t) (nest:Nested s t) : Locked t := by
  obtain ⟨k,scale,cell,unique⟩:=source
  obtain ⟨n,j,hj,eq⟩:=reach
  have tm : t.m=2^n:=by rw [eq];rfl
  have tj : t.j=j:=by rw [eq];rfl
  refine ⟨n,tm,by rw [tj];exact eq,?_⟩
  intro i hi live
  obtain ⟨x,hx⟩:=track_of_live hi live
  obtain ⟨small,L,R⟩:=nest
  rw [scale,tm] at small
  have kn : k ≤ n:=(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp small
  let a:=i/2^(n-k)
  have e : k+(n-k)=n:=by omega
  have raw : Track (mesh (k+(n-k)) i) x ∧ Touch (mesh (k+(n-k)) i):=by rwa [e]
  have ancestor:=track_ancestor raw
  have am : a<2^k:=(Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rwa [←pow_add,e])
  have idx : a=s.j:=unique _ am (live_of_track ancestor)
  change Track (mesh k a) x ∧ _ at ancestor
  rw [idx,←cell] at ancestor
  obtain ⟨⟨l,r,_,_⟩,_⟩:=ancestor
  have sb : 0<(s.b:ℝ):=by rw [cell];exact_mod_cast MinkowskiLocalSlopes.Mesh.positive k s.j
  have sd : 0<(s.d:ℝ):=by rw [cell];exact_mod_cast MinkowskiLocalSlopes.Mesh.positive k (s.j+1)
  have LL : (t.j:ℝ)*s.b < (t.m:ℝ)*s.a:=by exact_mod_cast L
  have RR : (t.m:ℝ)*s.c < ((t.j:ℝ)+1)*s.d:=by exact_mod_cast R
  have u : (t.j:ℝ)<(t.m:ℝ)*x:=lt_of_mul_lt_mul_right
    (by nlinarith only [LL,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) t.m)] : (t.j:ℝ)*s.b<((t.m:ℝ)*x)*s.b) sb.le
  have v : (t.m:ℝ)*x<(t.j:ℝ)+1:=lt_of_mul_lt_mul_right
    (by nlinarith only [RR,mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) t.m)] : ((t.m:ℝ)*x)*s.d<((t.j:ℝ)+1)*s.d) sd.le
  obtain ⟨⟨_,_,a0,a1⟩,_⟩:=hx
  change (i:ℝ) ≤ (2^n:ℕ)*x at a0
  change ((2^n:ℕ):ℝ)*x ≤ (i:ℝ)+1 at a1
  rw [tm] at u v
  have low : i<t.j+1:=by exact_mod_cast (a0.trans_lt v)
  have high : t.j < i+1:=by exact_mod_cast (u.trans_le a1)
  omega

theorem locked_depth {s:Box} {n:ℕ} (h:Locked s) (scale:s.m=2^n) : s=mesh n s.j ∧ UniqueAt n s.j := by
  obtain ⟨k,m,cell,un⟩:=h
  have eq : k=n:=by
    have a:2^k=2^n:=m.symm.trans scale
    exact (Nat.pow_right_injective (by decide : 2≤2)) a
  subst k;exact ⟨cell,un⟩
end MinkowskiSeparation.CenterGrowth

