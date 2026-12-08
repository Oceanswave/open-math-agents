import ReversedRunAncestors
import ReversedShearBound
open private MinkowskiLocalSlopes.Mesh.Orbit.den_sum from DyadicFiber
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
#print axioms birth_precision
#print axioms gap_budget
#print axioms arithmetic_height
end MinkowskiSeparation.MixedGrowth.Chords

