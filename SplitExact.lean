import SplitRow
namespace PrimeFourthUniversal.Cross
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide PrimeFourthChunks PrimeFourthWindows.SplitCount FullCountInput PrimeFourthBand

theorem cap_fit (x w : ℕ) : capWord x w < 2^w := by
  rw [cap_mask,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem add_pop {x l h s w : ℕ} (size : s+w < 4294967295) (fits : x < 2^(s+w))
    (lf : l < 2^s) (hf : h < 2^w)
    (before : ∀ i, i < s → x.testBit i=l.testBit i)
    (after : ∀ i, i < w → x.testBit (s+i)=h.testBit i) :
    ones (s+w) x=ones s l+ones w h := by
  have eq : x=l ||| (h <<< s) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases small : i < s
    · simp [show ¬s ≤ i by omega,before i small]
    · have z := Nat.testBit_lt_two_pow (lf.trans_le (Nat.pow_le_pow_right (by decide) (by omega : s ≤ i)))
      simp only [z,Bool.false_or,decide_eq_true (by omega : s ≤ i),Bool.true_and]
      by_cases wi : i-s < w
      · simpa only [show s+(i-s)=i by omega] using after _ wi
      · rw [Nat.testBit_lt_two_pow (fits.trans_le (Nat.pow_le_pow_right (by decide) (by omega : s+w ≤ i))),
          Nat.testBit_lt_two_pow (hf.trans_le (Nat.pow_le_pow_right (by decide) (by omega : w ≤ i-s)))]
  rw [ones_eq (s+w) x fits size,ones_eq s l lf (by omega),ones_eq w h hf (by omega),eq,pop_separate,pop_shift]
  intro i lit
  have small : i < s := by
    by_contra! bad
    have f := Nat.testBit_lt_two_pow (lf.trans_le (Nat.pow_le_pow_right (by decide) bad))
    simp [f] at lit
  simp [Nat.testBit_shiftLeft,show ¬s ≤ i by omega]

def rawLow (j s w : ℕ) := (table s w j inputs.reverse)[j]?.getD (0,0)
def firstPart (j s w : ℕ) := capWord (rawLow j s w).1 s
def lastPart (j k b s w : ℕ) := capWord ((rawLow j s w).2 ||| field (fastRow (Compact.build k b)) k) w

theorem components {j k b s w : ℕ} (sz : s+w=b) (sp : 0 < s) (half : w ≤ s) (end_ : b < 4294967295)
    (base : Compact.base k=s) (cj : certified j b) :
    ones b (both j k b)=ones s (firstPart j s w)+ones w (lastPart j k b s w) := by
  have lowbit (q : ℕ) (lt : q < b) : (readWord j b).testBit q=probe s (rawLow j s w) q := by
    rw [read_bit cj _ lt,same]
    exact (table_bit sp half (by omega) (le_refl j) inputs.reverse).symm
  have maskbit (q : ℕ) (lt : q < b) : (both j k b).testBit q=
      ((readWord j b).testBit q || (readWord k b).testBit q) := by simp [both,cap_bit,lt,Nat.testBit_or]
  have underlying : ones (s+w) (both j k b)=ones s (firstPart j s w)+ones w (lastPart j k b s w) := by
    apply add_pop (by omega) (by rw [sz];exact cap_fit _ _) (cap_fit _ _) (cap_fit _ _)
    · intro i lo
      rw [maskbit i (by omega),lowbit i (by omega)]
      change (_ || (_ <<< Compact.base k).testBit i)=(capWord _ s).testBit i
      rw [base,Nat.testBit_shiftLeft,cap_bit]
      simp [probe,lo,show ¬s ≤ i by omega]
    · intro i hi
      rw [maskbit (s+i) (by omega),lowbit (s+i) (by omega)]
      change (_ || (_ <<< Compact.base k).testBit (s+i))=(capWord _ w).testBit i
      rw [base,Nat.testBit_shiftLeft,cap_bit,Nat.testBit_or]
      simp [probe,hi,show ¬s+i < s by omega]
  simpa only [sz] using underlying
end PrimeFourthUniversal.Cross
