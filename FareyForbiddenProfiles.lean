import PalindromeFactorTest
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation
namespace FareyBracket
variable {α : ℝ} (x : FareyBracket α)

theorem unique_forbidden_profile (irr : Irrational α) :
    let L:=x.m+x.n
    let W:=if (L:ℝ)*α < (x.a+x.b:ℤ) then upperProfile α L else lowerProfile α L
    properBalanced α W L ∧ ¬mechanicalPrefix α W L ∧
      ∀ P:ℕ→ℤ,P 0=0 → properBalanced α P L → ¬mechanicalPrefix α P L →
        ∀ h≤L,P h=W h := by
  let L:=x.m+x.n
  let k:=x.a+x.b
  have pos:0 < L:=by dsimp[L];have:=x.mp;omega
  have two:2≤L:=by dsimp[L];have:=x.mp;have:=x.np;omega
  have ml:x.m < L:=by dsimp[L];have:=x.np;omega
  have nl:x.n < L:=by dsimp[L];have:=x.mp;omega
  rcases x.mediant_records irr with ⟨_,sign,record_,other⟩|⟨_,sign,record_,other⟩
  · dsimp only
    rw [if_pos (sub_pos.mp sign)]
    have good:=upper_record_forbidden pos record_
    refine ⟨good.1,good.2,?_⟩
    intro P z proper bad h fit
    rcases forbidden_prefixes z two proper bad with ⟨last,pre⟩|⟨_,pre⟩
    · change P h=upperProfile α L h
      by_cases hz:h=0
      · simp [hz,z,upperProfile]
      by_cases hl:h=L
      · subst h;simpa [upperProfile,pos.ne'] using last
      · simpa [upperProfile,hz,hl] using (pre h (by omega) (by omega)).1
    · exact False.elim ((not_lt_of_ge other.le) (pre x.n x.np nl).2)
  · dsimp only
    rw [if_neg (not_lt_of_ge (sub_pos.mp sign).le)]
    have good:=lower_record_forbidden pos record_
    refine ⟨good.1,good.2,?_⟩
    intro P z proper bad h fit
    rcases forbidden_prefixes z two proper bad with ⟨_,pre⟩|⟨last,pre⟩
    · exact False.elim ((not_lt_of_ge other.le) (pre x.m x.mp ml).2)
    · change P h=lowerProfile α L h
      by_cases hz:h=0
      · simp [hz,z,lowerProfile]
      by_cases hl:h=L
      · subst h;simpa [lowerProfile,pos.ne'] using last
      · simpa [lowerProfile,hz,hl] using (pre h (by omega) (by omega)).1

theorem ceil_floor_gap (irr : Irrational α) {r:ℕ} (rp:0 < r) :
    ⌈(r:ℝ)*α⌉=⌊(r:ℝ)*α⌋+1 := by
  apply Int.ceil_eq_iff.mpr
  rw [Int.cast_add,Int.cast_one]
  have low:0 < below α r:=(errors_positive irr rp).2
  unfold below at low
  constructor <;> linarith only [low,Int.lt_floor_add_one ((r:ℝ)*α)]

theorem upper_parent_split (irr : Irrational α) {r:ℕ} (rp : 0 < r) (rm : r < x.m) :
    ⌈((x.m-r:ℕ):ℝ)*α⌉=x.a-⌊(r:ℝ)*α⌋ := by
  have ub:=(x.early_bounds irr rp (by have:=x.np;omega)).1
  unfold above at ub
  rw [x.ends.1,ceil_floor_gap irr rp,Int.cast_add,Int.cast_one] at ub
  have ne:((x.m-r:ℕ):ℝ)*α≠(x.a-⌊(r:ℝ)*α⌋-1:ℤ):=sub_ne_zero.mp (Pair.nonzero_error irr (show 0 < x.m-r by omega) _)
  rw [Nat.cast_sub rm.le] at ne
  push_cast at ne
  apply Int.ceil_eq_iff.mpr
  rw [Nat.cast_sub rm.le,Int.cast_sub]
  constructor
  · apply lt_of_le_of_ne
    · linarith only [ub]
    · exact ne.symm
  · have low:=Int.floor_le ((r:ℝ)*α)
    linarith only [x.up,low]

theorem lower_parent_split (irr : Irrational α) {r:ℕ} (rp : 0 < r) (rn : r < x.n) :
    ⌊((x.n-r:ℕ):ℝ)*α⌋=x.b-⌈(r:ℝ)*α⌉ := by
  have lb:=(x.early_bounds irr rp (by have:=x.mp;omega)).2
  unfold below at lb
  rw [x.ends.2] at lb
  have gap:=ceil_floor_gap irr rp
  have ne:((x.n-r:ℕ):ℝ)*α≠(x.b-⌈(r:ℝ)*α⌉+1:ℤ):=sub_ne_zero.mp (Pair.nonzero_error irr (show 0 < x.n-r by omega) _)
  rw [Nat.cast_sub rn.le] at ne
  push_cast at ne
  apply Int.floor_eq_iff.mpr
  rw [Nat.cast_sub rn.le,Int.cast_sub]
  constructor
  · linarith only [x.down,Int.le_ceil ((r:ℝ)*α)]
  · apply lt_of_le_of_ne _ ne
    rw [gap,Int.cast_add,Int.cast_one]
    linarith only [lb]

end FareyBracket
#print axioms FareyBracket.unique_forbidden_profile
#print axioms FareyBracket.upper_parent_split
#print axioms FareyBracket.lower_parent_split
end MinkowskiSeparation.MixedGrowth.Chords.Rotation

