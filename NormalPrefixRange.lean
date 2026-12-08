import NormalCellAncestors
import TenMillionFarey
open private MinkowskiSeparation.Bisection.locked_forced_ten from TenMillionFarey
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh Bisection CenterGrowth Jump

def frontier:ℕ→List ℕ
  | 0=>[0]
  | n+1=>(frontier n).flatMap (fun i=>[2*i,2*i+1].filter (fun k=>decide (normalCell (n+1) k)))

theorem frontier_iff {n i:ℕ}:i∈frontier n ↔ normalCell n i:=by
  induction n generalizing i with
  | zero=>
    constructor
    · intro mem
      have e:i=0:=by simpa [frontier] using mem
      subst i;decide
    · intro c
      have e:i=0:=by have z:=c.1;simpa using z
      simp [frontier,e]
  | succ n ih=>
    simp only [frontier,List.mem_flatMap,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨_,_,_,c⟩;exact c
    · intro c
      refine ⟨i/2,ih.mpr (normal_parent c),?_,c⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega

private theorem frontier16:frontier 16=[27549]:=by decide +kernel

theorem normal_live_after_seed {n i:ℕ} (c:normalCell n i) (late:16 ≤ n):Live (mesh n i):=by
  have P:=frontier_iff.mpr (normal_ancestor c late)
  rw [frontier16,List.mem_singleton] at P
  let t:=2^(n-16)
  have tp:0 < t:=Nat.two_pow_pos _
  have divided:i/t=27549:=P
  have lo:27549*t ≤ i:=by rw [←divided];exact Nat.div_mul_le_self .. 
  have hi:i < 27550*t:=(Nat.div_lt_iff_lt_mul tp).mp (by omega)
  have pow:2^n=65536*t:=by
    change _=2^16*2^(n-16)
    rw [←pow_add,show 16+(n-16)=n by omega]
  refine ⟨?_,c.2.2.2.1,c.2.2.2.2.1⟩
  change 27549*2^n ≤ 65536*(i+1) ∧ 65536*i ≤ 27550*2^n
  rw [pow];omega

theorem normal_prefix_range (h:ℕ) (covered:h ≤ 11432464):∃ n:ℕ,h ≤ n ∧ ∀ i j:ℕ,normalCell n i → normalCell n j →
    i/2^(n-h)=j/2^(n-h):=by
  refine ⟨11432464,covered,?_⟩
  intro i j ci cj
  have uniq:UniqueAt 11432464 forcedIndexTenMillion:=(locked_depth MinkowskiSeparation.Bisection.locked_forced_ten (n:=11432464) rfl).2
  have left:=uniq i ci.1 (normal_live_after_seed ci (by decide))
  have right:=uniq j cj.1 (normal_live_after_seed cj (by decide))
  exact congrArg (fun v:ℕ=>v/2^(11432464-h)) (left.trans right.symm)

#print axioms frontier_iff
#print axioms normal_prefix_range
end MinkowskiSeparation.MixedGrowth

