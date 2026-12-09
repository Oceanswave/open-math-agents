import SplitOverlapRows
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MixedGrowth

def frontier : ℕ→Box→ℚ→ℚ→Bool
  | 0,s,a,b=>intersectsQ s a b
  | k+1,s,a,b=>intersectsQ s a b && (frontier k s.left a b || frontier k s.right a b)

theorem frontier_here {k s a b} (H:frontier k s a b=true):intersectsQ s a b=true:=by
  cases k with
  | zero=>exact H
  | succ k=>exact (Bool.and_eq_true_iff.mp H).1

theorem nested_overlap {n i j:ℕ} (fit:i<2^n) (child:j=2*i ∨ j=2*i+1):
    fineOverlap (n+1) j ⊆ fineOverlap n i:=by
  have bound:2*i+1<2^(n+1):=by rw [pow_succ];omega
  have mid₁:=width (n+1) (2*i) (by omega)
  have mid₂:=width (n+1) (2*i+1) bound
  have start:point (n+1) (2*i)=point n i:=by simp only [point,even_vertex]
  have finish:point (n+1) (2*i+1+1)=point n (i+1):=by
    simp only [show 2*i+1+1=2*(i+1) by omega,point,even_vertex]
  have sl:point n i≤point (n+1) (2*i+1):=by rw [←start];apply sub_nonneg.mp;rw [mid₁];positivity
  have sr:point (n+1) (2*i+1)≤point n (i+1):=by rw [←finish];apply sub_nonneg.mp;rw [mid₂];positivity
  rintro t ⟨dy,lo,hi⟩
  constructor
  · change t∈Bisection.cell n i
    rw [←Bisection.children n i]
    rcases child with rfl|rfl
    · exact Or.inl dy
    · exact Or.inr dy
  · rcases child with rfl|rfl
    · exact ⟨start ▸ lo,hi.trans sr⟩
    · exact ⟨sl.trans lo,finish ▸ hi⟩

theorem frontier_correct (k n i:ℕ) (fit:i<2^n) (a b:ℚ):frontier k (mesh n i) a b=true ↔
    ∃j:ℕ,2^k*i≤j ∧ j<2^k*(i+1) ∧ intersectsQ (mesh (n+k) j) a b=true:=by
  induction k generalizing n i with
  | zero=>
    simp only [frontier,pow_zero,one_mul,Nat.add_zero]
    exact ⟨fun h=>⟨i,le_rfl,Nat.lt_succ_self i,h⟩,fun ⟨j,l,r,h⟩=>(show j=i by omega) ▸ h⟩
  | succ k ih=>
    have lfit:2*i<2^(n+1):=by rw [pow_succ];omega
    have rfit:2*i+1<2^(n+1):=by rw [pow_succ];omega
    have hered {j:ℕ} (child:j=2*i ∨ j=2*i+1) (h:frontier k (mesh (n+1) j) a b=true):intersectsQ (mesh n i) a b=true:=by
      obtain ⟨t,T,mem⟩:=(intersects_correct ..).mp (frontier_here h)
      exact (intersects_correct ..).mpr ⟨t,T,nested_overlap fit child mem⟩
    have elim:frontier (k+1) (mesh n i) a b=true ↔ frontier k (mesh (n+1) (2*i)) a b=true ∨ frontier k (mesh (n+1) (2*i+1)) a b=true:=by
      simp only [frontier,←mesh_left,←mesh_right,Bool.and_eq_true,Bool.or_eq_true]
      exact ⟨And.right,fun h=>⟨h.elim (hered (Or.inl rfl)) (hered (Or.inr rfl)),h⟩⟩
    rw [elim,ih _ _ lfit,ih _ _ rfit]
    rw [show n+1+k=n+(k+1) by omega]
    have low:2^k*(2*i)=2^(k+1)*i:=by ring
    have high:2^k*(2*i+1+1)=2^(k+1)*(i+1):=by ring
    rw [low,high]
    have ml:2^(k+1)*i≤2^k*(2*i+1):=by rw [←low];gcongr <;> omega
    have mr:2^k*(2*i+1)≤2^(k+1)*(i+1):=by rw [←high];gcongr <;> omega
    constructor
    · rintro (⟨j,L,R,H⟩|⟨j,L,R,H⟩)
      · exact ⟨j,L,R.trans_le mr,H⟩
      · exact ⟨j,ml.trans L,R,H⟩
    · rintro ⟨j,L,R,H⟩
      by_cases mid:j<2^k*(2*i+1)
      · exact Or.inl ⟨j,L,mid,H⟩
      · exact Or.inr ⟨j,le_of_not_gt mid,R,H⟩

theorem root_frontier (h:ℕ) (a b:ℚ):frontier h (mesh 0 0) a b=overlapsAt h a b:=by
  apply Bool.eq_iff_iff.mpr
  simpa only [overlapsAt,List.any_eq_true,List.mem_range,Nat.zero_add,Nat.mul_zero,Nat.zero_le,true_and,Nat.reduceAdd,Nat.mul_one] using frontier_correct h 0 0 (by decide) a b
#print axioms nested_overlap
#print axioms frontier_correct
#print axioms root_frontier
end MinkowskiSeparation.LevelTest

