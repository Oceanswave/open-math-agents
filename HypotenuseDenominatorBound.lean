import FactoredHypotenuseSearch
import PrimeHeightSearch
namespace PowerfulEuclid.CongruentFilter

def outerValue (e f r s:ℕ):ℕ:=
  let A:=e*r^2
  let B:=f*s^2
  (A+B)^2+4*A*B

def coverPairsClear (e f K:ℕ):Bool:=(List.range K).all fun i=>
  let r:=i+1
  (List.range (K/r)).all fun j=> !maybeSquare (outerValue e f r (j+1))

theorem clear_pairs_sound {e f K r s:ℕ} (rp:0<r) (sp:0<s) (rs:r*s≤K)
    (ok:coverPairsClear e f K=true):¬IsSquare (outerValue e f r s):=by
  have rk:r≤K:=le_trans (by simpa using Nat.mul_le_mul_left r sp : r≤r*s) rs
  have first:=List.all_eq_true.mp ok (r-1) (List.mem_range.mpr (by omega))
  simp only [show r-1+1=r by omega] at first
  have sk:s≤K/r:=(Nat.le_div_iff_mul_le rp).mpr (by simpa only [mul_comm] using rs)
  have step:=List.all_eq_true.mp first (s-1) (List.mem_range.mpr (by omega))
  simp only [show s-1+1=s by omega] at step
  exact fun sq=>by simpa [square_test.mpr sq] using step

def coverDivisors (b:ℕ):List ℕ:=((List.range (2*b)).map (·+1)).filter (·∣2*b)

theorem cover_divisors_mem {e f b:ℕ} (bp:0<b) (eq:e*f=2*b):e∈coverDivisors b:=by
  have d:e∣2*b:=⟨f,eq.symm⟩
  have en:e≠0:=by rintro rfl;simp at eq;omega
  have small:=Nat.le_of_dvd (show 0<2*b by positivity) d
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨e-1,List.mem_range.mpr (by omega),by omega⟩,decide_eq_true d⟩

def denominatorClear (b K:ℕ):Bool:=(coverDivisors b).all fun e=>coverPairsClear e (2*b/e) K

theorem denominator_lower_bound {K b x y z w:ℕ} (bp:0<b) (sf:Squarefree (2*b)) (odd:b%2=1)
    (xp:0<x) (zp:0<z) (co:y.Coprime x) (lo:z^2+2*b*x^2=y^2) (hi:y^2+2*b*x^2=w^2)
    (ok:denominatorClear b K=true):2*K<x:=by
  obtain ⟨e,f,r,s,ef,X,rp,sp,W⟩:=progression_factors bp sf odd xp zp co lo hi
  have ep:0<e:=by
    by_contra! h
    have zero:e=0:=by omega
    rw [zero,zero_mul] at ef
    omega
  have check:=List.all_eq_true.mp ok e (cover_divisors_mem bp ef)
  have eqf:2*b/e=f:=by rw [←ef,Nat.mul_div_cancel_left _ ep]
  change coverPairsClear e (2*b/e) K=true at check
  rw [eqf] at check
  by_contra! small
  apply clear_pairs_sound rp sp (by omega : r*s≤K) check
  exact ⟨w,by simpa [outerValue,pow_two] using W.symm⟩

#print axioms clear_pairs_sound
#print axioms denominator_lower_bound
end PowerfulEuclid.CongruentFilter
