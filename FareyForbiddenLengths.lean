import MechanicalFareyRecords
import MinimalForbiddenPalindromes
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation

noncomputable def above (α : ℝ) (h : ℕ) : ℝ := (⌈(h:ℝ)*α⌉:ℤ)-(h:ℝ)*α
noncomputable def below (α : ℝ) (h : ℕ) : ℝ := (h:ℝ)*α-(⌊(h:ℝ)*α⌋:ℤ)

theorem errors_positive {α : ℝ} (irr : Irrational α) {h : ℕ} (hp : 0 < h) :
    0 < above α h ∧ 0 < below α h := by
  have ne (p:ℤ) : (h:ℝ)*α≠p:=sub_ne_zero.mp (Pair.nonzero_error irr hp p)
  exact ⟨sub_pos.mpr (lt_of_le_of_ne (Int.le_ceil _) (ne _)),
    sub_pos.mpr (lt_of_le_of_ne (Int.floor_le _) (ne _).symm)⟩

structure FareyBracket (α : ℝ) where
  a : ℤ
  b : ℤ
  m : ℕ
  n : ℕ
  mp : 0 < m
  np : 0 < n
  det : a*n-b*m=1
  up : 0 < (a:ℝ)-m*α
  up_lt : (a:ℝ)-m*α < 1
  down : 0 < (n:ℝ)*α-b
  down_lt : (n:ℝ)*α-b < 1

namespace FareyBracket
variable {α : ℝ} (x : FareyBracket α)

theorem ends : ⌈(x.m:ℝ)*α⌉=x.a ∧ ⌊(x.n:ℝ)*α⌋=x.b := by
  constructor
  · apply Int.ceil_eq_iff.mpr;constructor <;> linarith only [x.up,x.up_lt]
  · apply Int.floor_eq_iff.mpr;constructor <;> linarith only [x.down,x.down_lt]

theorem early_bounds (irr : Irrational α) {h : ℕ} (pos : 0 < h) (short : h < x.m+x.n) :
    above α x.m ≤ above α h ∧ below α x.n ≤ below α h := by
  obtain ⟨a,b⟩:=x.ends
  have gen (p:ℤ) (better : (0 < (p:ℝ)-h*α ∧ (p:ℝ)-h*α < x.a-x.m*α) ∨
        (0 < (h:ℝ)*α-p ∧ (h:ℝ)*α-p < x.n*α-x.b)) : False := by
    obtain ⟨eq,_⟩:=first_improvement (q:=(h:ℤ)) x.det
      (by exact_mod_cast x.mp) (by exact_mod_cast x.np) (by exact_mod_cast pos)
      (by exact_mod_cast short.le) (by simpa using x.up) (by simpa using x.down) (by simpa using better)
    have e:h=x.m+x.n:=by exact_mod_cast eq
    omega
  obtain ⟨u,v⟩:=errors_positive irr pos
  constructor
  · by_contra! g
    unfold above at u g;rw [a] at g;exact gen _ (Or.inl ⟨u,g⟩)
  · by_contra! g
    unfold below at v g;rw [b] at g;exact gen _ (Or.inr ⟨v,g⟩)

theorem no_forbidden_between (irr : Irrational α) {P : ℕ→ℤ} {h : ℕ}
    (hm : x.m < h) (hn : x.n < h) (short : h < x.m+x.n) (start : P 0=0)
    (proper : properBalanced α P h) : mechanicalPrefix α P h := by
  by_contra bad
  have bounds:=x.early_bounds irr (x.mp.trans hm) short
  rcases forbidden_prefixes start (by have:=x.mp;omega) proper bad with ⟨_,g⟩|⟨_,g⟩
  · exact (not_lt_of_ge bounds.1) (g x.m x.mp hm).2
  · exact (not_lt_of_ge bounds.2) (g x.n x.np hn).2

theorem mediant_records (irr : Irrational α) :
    let L:=x.m+x.n
    let k:=x.a+x.b
    (⌈(L:ℝ)*α⌉=k ∧ 0 < (k:ℝ)-L*α ∧
      (∀ h:ℕ,0 < h → h < L → above α L < above α h) ∧ below α x.n < below α L) ∨
    (⌊(L:ℝ)*α⌋=k ∧ 0 < (L:ℝ)*α-k ∧
      (∀ h:ℕ,0 < h → h < L → below α L < below α h) ∧ above α x.m < above α L) := by
  let L:=x.m+x.n
  let k:=x.a+x.b
  change (⌈(L:ℝ)*α⌉=k ∧ _ ∧ _ ∧ _) ∨ (⌊(L:ℝ)*α⌋=k ∧ _ ∧ _ ∧ _)
  have pos:0 < L:=by dsimp[L];have:=x.mp;omega
  have ne:(L:ℝ)*α≠k:=sub_ne_zero.mp (Pair.nonzero_error irr pos k)
  have id:(k:ℝ)-L*α=((x.a:ℝ)-x.m*α)-((x.n:ℝ)*α-x.b):=by dsimp[k,L];push_cast;ring
  obtain ⟨a,b⟩:=x.ends
  rcases lt_or_gt_of_ne ne with s|s
  · have ceil:⌈(L:ℝ)*α⌉=k:=by
      apply Int.ceil_eq_iff.mpr;constructor <;> linarith only [x.up_lt,x.down,id,s]
    have floor:⌊(L:ℝ)*α⌋=k-1:=by
      apply Int.floor_eq_iff.mpr;push_cast;constructor <;> linarith only [x.up_lt,x.down,id,s]
    refine Or.inl ⟨ceil,sub_pos.mpr s,?_,?_⟩
    · intro h hp hl
      apply lt_of_lt_of_le _ (x.early_bounds irr hp hl).1
      unfold above;rw [ceil,a];linarith only [id,x.down]
    · change below α x.n < below α L;unfold below;rw [floor,b,Int.cast_sub,Int.cast_one];linarith only [id,x.up_lt]
  · have floor:⌊(L:ℝ)*α⌋=k:=by
      apply Int.floor_eq_iff.mpr;constructor <;> linarith only [x.down_lt,x.up,id,s]
    have ceil:⌈(L:ℝ)*α⌉=k+1:=by
      apply Int.ceil_eq_iff.mpr;push_cast;constructor <;> linarith only [x.down_lt,x.up,id,s]
    refine Or.inr ⟨floor,sub_pos.mpr s,?_,?_⟩
    · intro h hp hl
      apply lt_of_lt_of_le _ (x.early_bounds irr hp hl).2
      unfold below;rw [floor,b];linarith only [id,x.up]
    · change above α x.m < above α L;unfold above;rw [ceil,a,Int.cast_add,Int.cast_one];linarith only [id,x.down_lt]

end FareyBracket
#print axioms FareyBracket.no_forbidden_between
#print axioms FareyBracket.mediant_records
end MinkowskiSeparation.MixedGrowth.Chords.Rotation

