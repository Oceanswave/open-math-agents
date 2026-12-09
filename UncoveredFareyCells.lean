import FailedRowPrecision
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MixedGrowth.Chords

def meshInterval (h j:ℕ):Set ℝ:=Icc ((j:ℝ)/2^h) (((j:ℝ)+1)/2^h)
def sameMeshCell (h:ℕ) (x y:ℝ):Prop:=∃j:ℕ,j<2^h ∧ x∈meshInterval h j ∧ y∈meshInterval h j
def fineOverlap (h j:ℕ):Set ℝ:=meshInterval h j ∩ Icc (point h j) (point h (j+1))

private theorem ordered_mesh_cell (h:ℕ) {a b:ℝ} (a0:0≤a) (b1:b≤1) (ab:a≤b):
    sameMeshCell h a b ↔ ¬∃k:ℕ,k≤2^h ∧ a<(k:ℝ)/2^h ∧ (k:ℝ)/2^h<b:=by
  let M:ℕ:=2^h
  have P:0<(M:ℝ):=by dsimp [M];positivity
  have p:0<M:=Nat.two_pow_pos _
  unfold sameMeshCell meshInterval
  rw [show (2:ℝ)^h=(M:ℝ) by simp [M]]
  change (∃j:ℕ,j<M ∧ a∈Icc ((j:ℝ)/M) (((j:ℝ)+1)/M) ∧ b∈Icc ((j:ℝ)/M) (((j:ℝ)+1)/M)) ↔ ¬∃k:ℕ,k≤M ∧ a<(k:ℝ)/M ∧ (k:ℝ)/M<b
  constructor
  · rintro ⟨j,_,⟨lo,_⟩,⟨_,hi⟩⟩ ⟨k,_,kl,kr⟩
    have low:j<k:=by exact_mod_cast (div_lt_div_iff_of_pos_right P).mp (lo.trans_lt kl)
    have high:(k:ℝ)<j+1:=(div_lt_div_iff_of_pos_right P).mp (kr.trans_le hi)
    have hk:k<j+1:=by exact_mod_cast high
    omega
  · intro miss
    by_cases at_one:a=1
    · have eq:b=1:=by linarith
      subst a;subst b
      refine ⟨M-1,by omega,?_ ,?_⟩
      all_goals constructor
      all_goals first | apply (div_le_one P).mpr;exact_mod_cast Nat.sub_le M 1 | apply (le_div_iff₀ P).mpr;rw [one_mul,Nat.cast_sub (by omega : 1≤M)];push_cast;linarith
    · let j:ℕ:=⌊a*M⌋₊
      have jm:j<M:=(Nat.floor_lt (mul_nonneg a0 P.le)).mpr (mul_lt_of_lt_one_left P (by grind))
      have l:(j:ℝ)/M≤a:=(div_le_iff₀ P).mpr (Nat.floor_le (mul_nonneg a0 P.le))
      have r:a<((j:ℝ)+1)/M:=(lt_div_iff₀ P).mpr (Nat.lt_floor_add_one _)
      have upper:b≤((j:ℝ)+1)/M:=by
        by_contra! bad
        exact miss ⟨j+1,by omega,by simpa using r,by simpa using bad⟩
      exact ⟨j,jm,⟨l,r.le⟩,l.trans ab,upper⟩

theorem cell_iff_no_separator {h:ℕ} {x y:ℝ} (X:x∈Icc (0:ℝ) 1) (Y:y∈Icc (0:ℝ) 1):
    sameMeshCell h x y ↔ (¬∃j:ℕ,j≤2^h ∧ x<(j:ℝ)/2^h ∧ (j:ℝ)/2^h<y) ∧
      (¬∃j:ℕ,j≤2^h ∧ y<(j:ℝ)/2^h ∧ (j:ℝ)/2^h<x):=by
  rcases le_total x y with le|le
  · rw [ordered_mesh_cell h X.1 Y.2 le]
    exact ⟨fun z=>⟨z,fun ⟨_,_,a,b⟩=>(a.trans b).not_ge le⟩,And.left⟩
  · have flip:sameMeshCell h x y ↔ sameMeshCell h y x:=by
      constructor <;> rintro ⟨j,fit,A,B⟩ <;> exact ⟨j,fit,B,A⟩
    rw [flip,ordered_mesh_cell h Y.1 X.2 le]
    exact ⟨fun z=>⟨fun ⟨_,_,a,b⟩=>(a.trans b).not_ge le,z⟩,And.right⟩

theorem crossing_at_point {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (h:ℕ) {t:ℝ} (T:t∈Icc (0:ℝ) 1):
    (crossing true h t ↔ ∃j:ℕ,j≤2^h ∧ f t<(j:ℝ)/2^h ∧ (j:ℝ)/2^h<t) ∧
    (crossing false h (-t) ↔ ∃j:ℕ,j≤2^h ∧ t<(j:ℝ)/2^h ∧ (j:ℝ)/2^h<f t):=by
  have ord:=mono_strict hf
  have e (j:ℕ) (fit:j≤2^h):
      (f t<(j:ℝ)/2^h ↔ t<point h j) ∧ ((j:ℝ)/2^h<f t ↔ point h j<t):=by
    obtain ⟨dom,val⟩:=mesh_value hf fit
    rw [←val];exact ⟨ord.lt_iff_lt T dom,ord.lt_iff_lt dom T⟩
  simp only [crossing,vout,vin,coordinate,Bool.false_eq_true,if_false,if_true,neg_lt_neg_iff]
  constructor
  · constructor
    · rintro ⟨j,fit,lo,hi⟩;exact ⟨j,fit,(e j fit).1.mpr hi,lo⟩
    · rintro ⟨j,fit,lo,hi⟩;exact ⟨j,fit,hi,(e j fit).1.mp lo⟩
  · constructor
    · rintro ⟨j,fit,lo,hi⟩;exact ⟨j,fit,lo,(e j fit).2.mpr hi⟩
    · rintro ⟨j,fit,lo,hi⟩;exact ⟨j,fit,lo,(e j fit).2.mp hi⟩

theorem overlap_iff_uncovered {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (h:ℕ) {t:ℝ} (T:t∈Icc (0:ℝ) 1):
    (∃j:ℕ,j<2^h ∧ t∈fineOverlap h j) ↔ ¬crossing true h t ∧ ¬crossing false h (-t):=by
  have F:f t∈Icc (0:ℝ) 1:=unit_iterate hf T 1
  rw [(crossing_at_point hf h T).1,(crossing_at_point hf h T).2,and_comm,←cell_iff_no_separator T F]
  unfold sameMeshCell
  apply exists_congr
  intro j
  apply and_congr_right
  intro fit
  have l :=mesh_value (f:=f) hf fit.le
  have r :=mesh_value (f:=f) hf (show j+1≤2^h by omega)
  have ord:=mono_strict hf
  change (_ ∧ point h j≤t ∧ t≤point h (j+1)) ↔ _ ∧ (j:ℝ)/2^h≤f t ∧ f t≤((j:ℝ)+1)/2^h
  rw [←l.2,←Nat.cast_one (R:=ℝ),←Nat.cast_add,←r.2,ord.le_iff_le l.1 T,ord.le_iff_le T r.1]
#print axioms cell_iff_no_separator
#print axioms overlap_iff_uncovered
end MinkowskiSeparation.LevelTest
