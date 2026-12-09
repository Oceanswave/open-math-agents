import RowCoverEvents
import TangentContactBlocks
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MixedGrowth.Chords

def crossing (up:Bool) (h:ℕ) (t:ℝ):Prop:=∃j≤2^h,vout up h j<t ∧ t<vin up h j

/-- At a dyadic ordinate, one adjacent vertex is extremal among all eligible vertices. -/
def neighbor (up:Bool) (h m:ℕ):Prop:=
  if up then (0 < m ∧ (m:ℝ)/2^h < point h (m-1))
  else (m < 2^h ∧ point h (m+1) < (m:ℝ)/2^h)

theorem crossing_dyadic (up:Bool) (h m:ℕ) (fit:m≤2^h):
    crossing up h (vout up h m) ↔ neighbor up h m:=by
  have P:0<(2:ℝ)^h:=by positivity
  cases up
  · simp only [crossing,neighbor,vin,vout,coordinate,Bool.false_eq_true,if_false,neg_lt_neg_iff,div_lt_div_iff_of_pos_right P,Nat.cast_lt]
    constructor
    · rintro ⟨j,in_,gt,low⟩
      exact ⟨gt.trans_le in_,(point_order (show m+1≤j by omega) in_).trans_lt low⟩
    · rintro ⟨lt,sign⟩
      exact ⟨m+1,by omega,by omega,sign⟩
  · simp only [crossing,neighbor,vin,vout,coordinate,if_true,div_lt_div_iff_of_pos_right P,Nat.cast_lt]
    constructor
    · rintro ⟨j,in_,lt,high⟩
      exact ⟨by omega,high.trans_le (point_order (show j ≤ m-1 by omega) (show m-1≤2^h by omega))⟩
    · rintro ⟨pos,sign⟩
      exact ⟨m-1,by omega,by omega,sign⟩

def localRowPass (up:Bool) (h:ℕ) (x y:ℝ):Prop:=
  coordinate up x<coordinate up y ∨
    crossing up h (coordinate up x) ∧
      ∀m≤2^h,vout up h m∈Icc (coordinate up y) (coordinate up x) → neighbor up h m

theorem events_local (up:Bool) (h:ℕ) (x y:ℝ):eventsPass up h x y ↔ localRowPass up h x y:=by
  let X:=coordinate up x;let Y:=coordinate up y;let S:=Finset.range (2^h+1)
  have memS (j:ℕ):j∈S ↔ j≤2^h:=Finset.mem_range.trans Nat.lt_succ_iff
  change (∀t∈insert X (S.image (vout up h)),t∈Icc Y X →
    ∃j∈S,vout up h j<t ∧ t<vin up h j) ↔ _
  simp only [memS]
  change (∀t∈insert X (S.image (vout up h)),t∈Icc Y X → crossing up h t) ↔ _
  constructor
  · intro all_
    by_cases done:X<Y
    · exact Or.inl done
    · refine Or.inr ⟨all_ X (Finset.mem_insert_self ..) ⟨le_of_not_gt done,le_rfl⟩,?_⟩
      intro m fit win
      exact (crossing_dyadic up h m fit).mp (all_ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ((memS m).mpr fit))) win)
  · intro ok t event win
    rcases ok with done|⟨endpoint,others⟩
    · exact (done.not_ge (win.1.trans win.2)).elim
    rcases Finset.mem_insert.mp event with eq|inner
    · exact eq ▸ endpoint
    · obtain ⟨m,mem,rfl⟩:=Finset.mem_image.mp inner
      exact (crossing_dyadic up h m ((memS m).mp mem)).mpr (others m ((memS m).mp mem) win)

theorem orbit_ever_iff_local_row {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x y:ℝ}
    (X:x∈Icc (0:ℝ) 1) (Y:y∈Icc (0:ℝ) 1) (up:Bool):
    (∃k:ℕ,before up ((f^[k]) x) y) ↔ ∃h:ℕ,localRowPass up h x y:=by
  rw [orbit_ever_iff_events hf X Y up]
  simp only [events_local]
#print axioms crossing_dyadic
#print axioms orbit_ever_iff_local_row
end MinkowskiSeparation.LevelTest
