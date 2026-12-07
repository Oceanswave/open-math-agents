import CoreEnumeration
namespace PowerfulEuclid.Four
open PowerfulEuclid.Five
def smallFixed (a : ℕ) (xs : List ℕ) : List ℕ := xs.flatMap fun b =>
  if a≥b || a*b^3>30071232849 then [] else xs.filterMap fun c =>
    let D:=a*b*c
    if b<c ∧ D*c≤30071232849 ∧ D^3≤2*1325648472^2 then some D else none
def smalls := (numbers.filter (fun a => decide (a^4≤30071232849))).flatMap fun a => smallFixed a numbers

theorem small_listed {a b c : ℕ} (ha : Good a) (hb : Good b) (hc : Good c)
    (ab : a<b) (bc : b<c) (small : c≤6569) (cap : a*b*c*c≤30071232849)
    (big : (a*b*c)^3≤2*1325648472^2) : a*b*c∈smalls := by
  have mono (v w x y : ℕ) (V : v≤a) (W : w≤b) (X : x≤c) (Y : y≤c) :
      v*w*x*y≤30071232849 := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul V W) X) Y).trans cap
  have aa : a^4≤30071232849 := by simpa only [pow_succ,pow_zero,one_mul] using mono a a a a le_rfl ab.le (ab.trans bc).le (ab.trans bc).le
  have bb : a*b^3≤30071232849 := by simpa only [pow_succ,pow_zero,one_mul,Nat.mul_assoc] using mono a b b b le_rfl le_rfl bc.le bc.le
  apply List.mem_flatMap.mpr;refine ⟨a,List.mem_filter.mpr ⟨in_numbers ha (by omega),decide_eq_true aa⟩,?_⟩
  apply List.mem_flatMap.mpr;refine ⟨b,in_numbers hb (by omega),?_⟩
  simp only [not_le.mpr ab,not_lt_of_ge bb,decide_false,Bool.false_or,Bool.false_eq_true,if_false]
  exact List.mem_filterMap.mpr ⟨c,in_numbers hc small,by simp only [if_pos (And.intro bc (And.intro cap big))]⟩
end PowerfulEuclid.Four
