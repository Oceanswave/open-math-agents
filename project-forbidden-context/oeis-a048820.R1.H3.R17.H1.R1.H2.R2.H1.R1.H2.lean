import OMAReductions.R_oeis_a048820_R1_H3_R17_H1_R1_H2_R2_H1_R1
/-! Recognition using only palindromic subwords of one-sided record lengths. Credit: @Oceanswave. -/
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

end MinkowskiSeparation.MixedGrowth.Chords.Rotation
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation
open Set

theorem reflected_prefix_sum {α : ℝ} {P : ℕ→ℤ} {L : ℕ} (start : P 0=0)
    (proper : properBalanced α P L) (bad : ¬mechanicalPrefix α P L) (h : ℕ) (fit : h≤ L) :
    P h+P (L-h)=P L := by
  by_cases nonzero:h=0
  · simp [nonzero,start]
  by_cases ne:h=L
  · simp [ne,start]
  have hp:0< h:=by omega
  have hl:h< L:=by omega
  have kp:0< L-h:=by omega
  have kl:L-h< L:=by omega
  have z:disc α P 0=0:=by simp [disc,start]
  have side (i:ℕ) (ip:0< i) (il:i< L) : -1< disc α P i ∧ disc α P i<1 ∧
      -1< disc α P L-disc α P i ∧ disc α P L-disc α P i<1 := by
    have b:=proper 0 i ip il.le (by omega)
    rw [z,sub_zero] at b
    exact ⟨(abs_lt.mp b).1,(abs_lt.mp b).2,abs_lt.mp (proper i L il le_rfl (by omega))⟩
  obtain ⟨a,b,c,d⟩:=side h hp hl
  obtain ⟨A,B,C,D⟩:=side (L-h) kp kl
  have large:=failure_at_ends start proper bad
  let X:=P h+P (L-h)-P L
  have eq:(X:ℝ)=disc α P h+disc α P (L-h)-disc α P L:=by
    dsimp[X,disc];rw [Nat.cast_sub fit];push_cast;ring
  have dist:(-1:ℝ)< X ∧ (X:ℝ)<1:=by
    rcases le_total 0 (disc α P L) with s|s
    · rw [abs_of_nonneg s] at large
      constructor <;> linarith only [eq,b,B,d,D,large]
    · rw [abs_of_nonpos s] at large
      constructor <;> linarith only [eq,a,A,c,C,large]
  have left:(-1:ℤ)< X:=by exact_mod_cast dist.1
  have right:X<(1:ℤ):=by exact_mod_cast dist.2
  dsimp[X] at left right;omega

theorem minimal_forbidden_palindrome {α : ℝ} {P : ℕ→ℤ} {L : ℕ} (start : P 0=0)
    (proper : properBalanced α P L) (bad : ¬mechanicalPrefix α P L) {i : ℕ} (fit : i< L) :
    P (i+1)-P i=P (L-i)-P (L-i-1) := by
  have x:=reflected_prefix_sum start proper bad i fit.le
  have y:=reflected_prefix_sum start proper bad (i+1) fit
  rw [show L-(i+1)=L-i-1 by omega] at y
  omega

end MinkowskiSeparation.MixedGrowth.Chords.Rotation
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation

noncomputable def above (α : ℝ) (h : ℕ) : ℝ := (⌈(h:ℝ)*α⌉:ℤ)-(h:ℝ)*α
noncomputable def below (α : ℝ) (h : ℕ) : ℝ := (h:ℝ)*α-(⌊(h:ℝ)*α⌋:ℤ)

end MinkowskiSeparation.MixedGrowth.Chords.Rotation
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation

def subcounts (P : ℕ→ℤ) (t h : ℕ) : ℤ := P (t+h)-P t

def palindromeAt (P : ℕ→ℤ) (t h : ℕ) : Prop :=
  ∀ i < h, P (t+(i+1))-P (t+i)=P (t+(h-i))-P (t+(h-i-1))

def recordLength (α : ℝ) (h : ℕ) : Prop :=
  (∀ r:ℕ,0 < r → r < h → above α h < above α r) ∨
  (∀ r:ℕ,0 < r → r < h → below α h < below α r)

theorem shifted_disc (α : ℝ) (P : ℕ→ℤ) (t i j : ℕ) (ij : i ≤ j) :
    disc α (subcounts P t) j-disc α (subcounts P t) i =
      disc α (subcounts P (t+i)) (j-i) := by
  unfold disc subcounts
  rw [show t+i+(j-i)=t+j by omega,Nat.cast_sub ij]
  push_cast;ring

theorem palindrome_test {α : ℝ} {P : ℕ→ℤ} {L : ℕ} (start : P 0=0) :
    mechanicalPrefix α P L ↔
      ∀ t h:ℕ,t+h ≤ L → palindromeAt P t h → recordLength α h →
        |disc α (subcounts P t) h| < 1 := by
  constructor
  · intro legal t h cap _ _
    have all_:=(intercept_iff_spread start).mp legal
    have direct:disc α (subcounts P t) h=disc α P (t+h)-disc α P t:=by
      unfold disc subcounts;push_cast;ring
    rw [direct,abs_lt]
    constructor
    · linarith only [all_ (t+h) cap t (by omega)]
    · exact all_ t (by omega) (t+h) cap
  · intro tests
    have all_ (h:ℕ) : ∀ t:ℕ,t+h ≤ L → |disc α (subcounts P t) h| < 1 := by
      induction h using Nat.strong_induction_on with
      | h h ih =>
        intro t cap
        let Q:=subcounts P t
        have z:Q 0=0:=by simp [Q,subcounts]
        have proper:properBalanced α Q h:=by
          intro i j ij fit short
          rw [show disc α Q j-disc α Q i=disc α (subcounts P (t+i)) (j-i) from shifted_disc α P t i j ij.le]
          exact ih (j-i) short (t+i) (by omega)
        by_contra! fail
        have bad:¬mechanicalPrefix α Q h:=by
          intro ok
          have bounds:=(intercept_iff_spread z).mp ok
          have zero:disc α Q 0=0:=by simp [disc,z]
          have l:=bounds h le_rfl 0 (by omega)
          have r:=bounds 0 (by omega) h le_rfl
          rw [zero] at l r
          change 1≤|disc α Q h| at fail
          exact (not_lt_of_ge fail) (abs_lt.mpr ⟨by linarith only [l],by linarith only [r]⟩)
        have pal:palindromeAt P t h:=by
          intro i fit
          have sym:=minimal_forbidden_palindrome z proper bad fit
          dsimp[Q,subcounts] at sym;omega
        have rec_:recordLength α h:=by
          by_cases two:2≤h
          · rcases forbidden_prefixes z two proper bad with ⟨_,g⟩|⟨_,g⟩
            · left;intro r rp rh;exact (g r rp rh).2
            · right;intro r rp rh;exact (g r rp rh).2
          · left;intro r rp rh;omega
        exact (not_lt_of_ge fail) (tests t h cap pal rec_)
    apply (intercept_iff_spread start).mpr
    intro i fi j fj
    have ordered (a b:ℕ) (ab:a≤b) (fit:b≤L) : |disc α P b-disc α P a| < 1:=by
      have w:=all_ (b-a) a (by omega)
      have e:disc α (subcounts P a) (b-a)=disc α P b-disc α P a:=by
        unfold disc subcounts
        rw [show a+(b-a)=b by omega,Nat.cast_sub ab];push_cast;ring
      rwa [e] at w
    rcases le_total i j with g|g
    · exact (abs_lt.mp (ordered i j g fj)).2
    · linarith only [(abs_lt.mp (ordered j i g fi)).1]

end MinkowskiSeparation.MixedGrowth.Chords.Rotation

open MinkowskiSeparation.MixedGrowth.Chords.Rotation
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H2_R2_H1_R1.H2 := by
  intro α P L z
  exact palindrome_test z
