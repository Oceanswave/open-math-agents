import RepeatedMixedBlocks
namespace MinkowskiSeparation.Shadow
open MinkowskiSeparation.Jump MinkowskiSeparation.CenterGrowth
theorem short_entries {m w:ℕ} (word : w < 2^m) :
    0 < (short m w).a ∧ 0 < (short m w).d ∧
    (0 < w → 0 < (short m w).b) ∧ (w+1 < 2^m → 0 < (short m w).c):=by
  induction m generalizing w with
  | zero=>
    have z:w=0:=by simpa using word
    subst w;simp [short,unit]
  | succ m ih=>
    rw [pow_succ] at word ⊢
    obtain ⟨a,d,b,c⟩:=ih (w:=w/2) (by omega)
    rw [short]
    split
    next even=>
      simp only [Word.merge,lbit,Nat.mul_zero,Nat.mul_one,Nat.zero_add,Nat.add_zero]
      omega
    next odd=>
      simp only [Word.merge,rbit,Nat.mul_zero,Nat.mul_one,Nat.zero_add,Nat.add_zero]
      omega

theorem mixed_words {m w:ℕ} (nonzero:0 < w) (nonfull:w+1 < 2^m) : Positive (short m w):=by
  obtain ⟨a,d,b,c⟩:=short_entries (show w < 2^m by omega)
  exact ⟨a,b nonzero,c nonfull,d⟩

theorem finite_period_cutoff {n m w I t:ℕ} (pref:I < 2^n) (len:2 ≤ m)
    (nonzero:0 < w) (nonfull:w+1 < 2^m) (many:2*(n+m+1) ≤ t) :
    ¬ Live (mesh (n+t*m) (append m w I t)):=by
  have twice:=Nat.mul_le_mul_left t len
  exact no_mixed_repeat pref (by omega) (by omega) (mixed_words nonzero nonfull) (by omega) (by omega)

theorem short_period_cutoff {n m w I t:ℕ} (pref:I < 2^n) (len:4 ≤ m)
    (nonzero:0 < w) (nonfull:w+1 < 2^m) (many:n+m ≤ t) :
    ¬ Live (mesh (n+t*m) (append m w I t)):=by
  have four:=Nat.mul_le_mul_left t len
  exact no_mixed_repeat pref (by omega) (by omega) (mixed_words nonzero nonfull) many (by omega)
#print axioms finite_period_cutoff
#print axioms short_period_cutoff
end MinkowskiSeparation.Shadow

