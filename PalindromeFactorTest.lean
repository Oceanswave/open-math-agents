import FareyForbiddenLengths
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

#print axioms palindrome_test
end MinkowskiSeparation.MixedGrowth.Chords.Rotation

