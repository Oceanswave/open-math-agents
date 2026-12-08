import RecordMatrixComparison
namespace MinkowskiSeparation.Bisection.Fourfold
open MinkowskiLocalSlopes.Mesh.Blocks
def frontier (keep:ℕ→ℕ→Bool) : ℕ→List ℕ
  | 0=>[0]
  | h+1=>((frontier keep h).flatMap fun j=>[j,j+2^h]).filter (keep (h+1))

theorem frontier_complete (keep:ℕ→ℕ→Bool) {h i:ℕ} (sz:i<2^h)
    (all:∀ k:ℕ,0<k → k≤h → keep k (i%2^k)=true):i∈frontier keep h:=by
  induction h generalizing i with
  | zero=>
    have eq:i=0:=by simpa using sz
    simp [frontier,eq]
  | succ h ih=>
    let j:=i%2^h
    have jp:j<2^h:=Nat.mod_lt _ (Nat.two_pow_pos _)
    have inJ:j∈frontier keep h:=ih jp (by
      intro k pos up
      dsimp only [j];rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 up)]
      exact all k pos (by omega))
    have pair:i=j ∨ i=j+2^h:=by
      rw [pow_succ] at sz
      have eq:=Nat.div_add_mod i (2^h)
      have d:i/2^h < 2:=(Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by omega)
      have twoCases (m:ℕ) (v:m<2):m=0 ∨ m=1:=by omega
      rcases twoCases _ d with z|o
      · left;dsimp only [j];simpa [z] using eq.symm
      · right;dsimp only [j];rw [o,Nat.mul_one] at eq;omega
    apply List.mem_filter.mpr
    refine ⟨List.mem_flatMap.mpr ⟨j,inJ,by simp only [List.mem_cons,List.not_mem_nil,or_false];exact pair⟩,?_⟩
    simpa only [Nat.mod_eq_of_lt sz] using all (h+1) (Nat.succ_pos _) le_rfl


def rejectFive (h i:ℕ):Bool:=prefixTest h i && decide (h≠5 ∨ (i≠0 ∧ i≠31))

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem empty_seventeen : frontier rejectFive 17=[]:=by decide +kernel

theorem five_equal_at_first {n:ℕ} (enough:17≤n) (bad:¬strong n) (earlier:∀ m<n,strong m):
    tailWord n 5=0 ∨ tailWord n 5=31:=by
  by_contra! both
  let i:=tailWord n 17
  have bound:i<2^17:=Nat.mod_lt _ (Nat.two_pow_pos _)
  have huh:i∈frontier rejectFive 17:=frontier_complete rejectFive bound (by
    intro k _ len
    have eq:i%2^k=tailWord n k:=Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 len)
    rw [eq,rejectFive,Bool.and_eq_true]
    refine ⟨prefix_first bad earlier (by omega),decide_eq_true ?_⟩
    by_cases same:k=5
    · subst k;exact Or.inr both
    · exact Or.inl same)
  rw [empty_seventeen] at huh
  contradiction

theorem five_of_run_ends (ok:∀ n:ℕ,5715804<16+n → (tailWord n 5=0 ∨ tailWord n 5=31) → strong n):
    type_of% @OMA.S_oeis_a048820.main:=by
  apply criterion
  intro n late
  by_contra bad
  have anyBad:∃ m:ℕ,¬strong m:=⟨n,bad⟩
  let m:=Nat.find anyBad
  have first:¬strong m:=Nat.find_spec anyBad
  have e:∀ a < m,strong a:=by intro a less;exact not_not.mp (Nat.find_min anyBad less)
  have far:5715804 < 16+m:=lt_of_not_ge (fun h=>first (strong_early m h))
  exact first (ok m far (five_equal_at_first (by omega) first e))

#print axioms empty_seventeen
#print axioms five_equal_at_first
#print axioms five_of_run_ends
end MinkowskiSeparation.Bisection.Fourfold
