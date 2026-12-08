import SturmianAllSlopes
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation
open Set

def disc (α : ℝ) (P : ℕ→ℤ) (h : ℕ) : ℝ := (P h:ℝ)-h*α

def mechanicalPrefix (α : ℝ) (P : ℕ→ℤ) (L : ℕ) : Prop :=
  ∃ β∈Ico (0:ℝ) 1,∀ h≤L,⌊β+h*α⌋=P h

theorem intercept_iff_spread {α : ℝ} {P : ℕ→ℤ} {L : ℕ} (start : P 0=0) :
    mechanicalPrefix α P L ↔ ∀ i≤L,∀ j≤L,disc α P j-disc α P i<1 := by
  have z:disc α P 0=0:=by simp [disc,start]
  constructor
  · rintro ⟨β,_,word⟩ i hi j hj
    obtain ⟨a,_⟩:=Int.floor_eq_iff.mp (word j hj)
    obtain ⟨_,b⟩:=Int.floor_eq_iff.mp (word i hi)
    unfold disc;linarith only [a,b]
  · intro legal
    let s:=Finset.range (L+1)
    have mem (h:ℕ) : h∈s ↔ h≤L:=by simp [s,Nat.lt_succ_iff]
    have zero:0∈s:=(mem 0).mpr (by omega)
    obtain ⟨t,ht,great⟩:=s.exists_max_image (disc α P) ⟨0,zero⟩
    have tp:0≤disc α P t:=by simpa only [z] using great 0 zero
    have tl:disc α P t<1:=by simpa only [z,sub_zero] using legal 0 (by omega) t ((mem t).mp ht)
    refine ⟨disc α P t,⟨tp,tl⟩,?_⟩
    intro h hh
    apply Int.floor_eq_iff.mpr
    obtain ⟨a,b⟩:=And.intro (great h ((mem h).mpr hh)) (legal h hh t ((mem t).mp ht))
    unfold disc at *;constructor <;> linarith only [a,b]

def properBalanced (α : ℝ) (P : ℕ→ℤ) (L : ℕ) : Prop :=
  ∀ i j:ℕ,i<j → j≤L → j-i<L → |disc α P j-disc α P i|<1

theorem failure_at_ends {α : ℝ} {P : ℕ→ℤ} {L : ℕ} (start : P 0=0)
    (proper : properBalanced α P L) (bad : ¬mechanicalPrefix α P L) : 1≤|disc α P L| := by
  by_contra! total
  apply bad
  rw [intercept_iff_spread start]
  have z:disc α P 0=0:=by simp [disc,start]
  have both (i j:ℕ) (ij:i<j) (last:j≤L) : |disc α P j-disc α P i|<1:=by
    by_cases len:j-i<L
    · exact proper i j ij last len
    · have a:i=0:=by omega
      have b:j=L:=by omega
      simpa only [a,b,z,sub_zero] using total
  intro i hi j hj
  rcases lt_trichotomy i j with u|u|u
  · exact (abs_lt.mp (both i j u hj)).2
  · simp [u]
  · linarith only [(abs_lt.mp (both j i u hi)).1]

theorem forbidden_prefixes {α : ℝ} {P : ℕ→ℤ} {L : ℕ} (start : P 0=0) (two : 2≤L)
    (proper : properBalanced α P L) (bad : ¬mechanicalPrefix α P L) :
    (P L=⌈L*α⌉+1 ∧ ∀ h:ℕ,0<h → h<L → P h=⌈h*α⌉ ∧
      (⌈L*α⌉:ℤ)-(L:ℝ)*α < (⌈h*α⌉:ℤ)-(h:ℝ)*α) ∨
    (P L=⌊L*α⌋-1 ∧ ∀ h:ℕ,0<h → h<L → P h=⌊h*α⌋ ∧
      (L:ℝ)*α-(⌊L*α⌋:ℤ) < (h:ℝ)*α-(⌊h*α⌋:ℤ)) := by
  have z:disc α P 0=0:=by simp [disc,start]
  have sides (h:ℕ) (hp:0<h) (hl:h<L) :
      |disc α P h|<1 ∧ |disc α P L-disc α P h|<1 := by
    have a:=proper 0 h hp hl.le (by omega);rw [z,sub_zero] at a
    exact ⟨a,proper h L hl le_rfl (by omega)⟩
  have one:=sides 1 (by decide) (by omega)
  have total: -2<disc α P L ∧ disc α P L<2:=by
    obtain ⟨a,b⟩:=abs_lt.mp one.1
    obtain ⟨c,d⟩:=abs_lt.mp one.2
    constructor <;> linarith only [a,b,c,d]
  have fail:=failure_at_ends start proper bad
  rcases le_total 0 (disc α P L) with pos|neg
  · rw [abs_of_nonneg pos] at fail
    have end_:⌈(L:ℝ)*α⌉=P L-1:=by
      apply Int.ceil_eq_iff.mpr
      unfold disc at total fail;push_cast;constructor <;> linarith only [total.2,fail]
    left;refine ⟨by omega,?_⟩
    intro h hp hl
    have e:=sides h hp hl
    have a:=(abs_lt.mp e.1).2;have b:=(abs_lt.mp e.2).2
    have id:⌈(h:ℝ)*α⌉=P h:=by
      apply Int.ceil_eq_iff.mpr
      unfold disc at a b fail;constructor <;> linarith only [a,b,fail]
    refine ⟨id.symm,?_⟩
    rw [id,end_];push_cast;unfold disc at b;linarith only [b]
  · rw [abs_of_nonpos neg] at fail
    have end_:⌊(L:ℝ)*α⌋=P L+1:=by
      apply Int.floor_eq_iff.mpr
      unfold disc at total fail;push_cast;constructor <;> linarith only [total.1,fail]
    right;refine ⟨by omega,?_⟩
    intro h hp hl
    have e:=sides h hp hl
    have a:=(abs_lt.mp e.1).1;have b:=(abs_lt.mp e.2).1
    have id:⌊(h:ℝ)*α⌋=P h:=by
      apply Int.floor_eq_iff.mpr
      unfold disc at a b fail;constructor <;> linarith only [a,b,fail]
    refine ⟨id.symm,?_⟩
    rw [id,end_];push_cast;unfold disc at b;linarith only [b]

#print axioms intercept_iff_spread
#print axioms forbidden_prefixes
end MinkowskiSeparation.MixedGrowth.Chords.Rotation

