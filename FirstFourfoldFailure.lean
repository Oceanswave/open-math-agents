import FourfoldCriterion
import SignedBlockScore
import FiveMillionSignedArea
namespace MinkowskiSeparation.Bisection.Fourfold
open MinkowskiSeparation.CenterGrowth MinkowskiLocalSlopes.Mesh MinkowskiLocalSlopes.Mesh.Blocks

def strong (n:ℕ):Prop:=4*2^(16+n)<pathArea n
instance (n:ℕ):Decidable (strong n):=by unfold strong;infer_instance

theorem strong_early (n:ℕ) (early:16+n ≤ 5715804):strong n:=by
  have six:=area5715804 n early
  rw [←area_cast] at six
  have b:6*2^(16+n)<pathArea n:=by exact_mod_cast six
  unfold strong;have p:=Nat.two_pow_pos (16+n);omega

theorem criterion (h:∀ n:ℕ,5715804 < 16+n → strong n):type_of% @OMA.S_oeis_a048820.main:=by
  apply five_of_four
  intro n _
  rw [←area_cast];have st:strong n:=by
    by_cases small:16+n≤5715804
    · exact strong_early n small
    · exact h n (by omega)
  exact_mod_cast st

def tailWord (n w:ℕ):ℕ:=(path n).j%2^w

theorem tail_gain (n w:ℕ) (small:w ≤ n):
    gain w (tailWord n w)*pathArea (n-w) ≤ pathArea n:=by
  let a:=n-w
  let j:=(path n).j
  let k:=tailWord n w
  have add:a+w=n:=by dsimp [a];omega
  have sz:k<2^w:=Nat.mod_lt _ (Nat.two_pow_pos w)
  have prev:j/2^w=(path a).j:=by simpa only [add,j] using path_ancestor a w
  have same:2^w*(path a).j+k=j:=by rw [←prev];exact Nat.div_add_mod _ _
  have dsEq:=at_block w (16+a) (path a).j k sz
  rw [same,show (16+a)+w=16+n by omega] at dsEq
  rw [path_area_index,path_area_index]
  change gain w k*((ds (16+a) (path a).j).1*(ds (16+a) (path a).j).2) ≤ (ds (16+n) j).1*(ds (16+n) j).2
  rw [dsEq]
  exact gain_le .. 

theorem suffix_of_first_failure {n:ℕ} (bad:¬strong n) (earlier:∀ m<n,strong m) {w:ℕ}
    (pos:0<w) (sz:w ≤ n):gain w (tailWord n w) < 2^w:=by
  have start:=earlier (n-w) (by omega)
  unfold strong at start bad
  have mul:=Nat.mul_lt_mul_of_pos_left start (Nat.two_pow_pos w)
  have exp:2^w*(4*2^(16+(n-w)))=4*2^(16+n):=by
    rw [←Nat.mul_left_comm,←pow_add,show w+(16+(n-w))=16+n by omega]
  rw [exp] at mul
  by_contra! high
  have h:2^w*pathArea (n-w) ≤ pathArea n:=(Nat.mul_le_mul_right _ high).trans (tail_gain n w sz)
  exact bad (mul.trans_le h)

def suffixPass (h i:ℕ):Bool:=(List.range h).all (fun j=>decide (gain (j+1) (i%2^(j+1)) < 2^(j+1)))

theorem first_failure_word {n:ℕ} (bad:¬strong n) (earlier:∀ m<n,strong m) {w:ℕ} (sz:w ≤ n):
    suffixPass w (tailWord n w)=true:=by
  apply List.all_eq_true.mpr
  intro j hj
  have lt:j<w:=List.mem_range.mp hj
  apply decide_eq_true
  have power:2^(j+1) ∣ 2^w:=pow_dvd_pow _ (by omega)
  simpa only [tailWord,Nat.mod_mod_of_dvd _ power] using suffix_of_first_failure bad earlier (w:=j+1) (by omega) (by omega)

theorem first_failure_of_counterexample (no:¬(type_of% @OMA.S_oeis_a048820.main)):
    ∃ n:ℕ,5715804 < 16+n ∧ ¬strong n ∧ ∀ w≤n,suffixPass w (tailWord n w)=true:=by
  have miss:∃ n:ℕ,¬strong n:=by
    by_contra! all
    exact no (criterion (fun n _=>all n))
  let n:=Nat.find miss
  have bad:¬strong n:=Nat.find_spec miss
  have e:∀ m<n,strong m:=by intro m lt;exact not_not.mp (Nat.find_min miss lt)
  exact ⟨n,lt_of_not_ge (fun h=>bad (strong_early n h)),bad,fun _ sz=>first_failure_word bad e sz⟩

#print axioms first_failure_of_counterexample
end MinkowskiSeparation.Bisection.Fourfold
