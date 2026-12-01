import PascalOneFifth

namespace PascalCoercive
open PascalOneFifth

/-- Each pair selects two supporting lines for a positive absolute-value feature. -/
def slopes : List (ℤ × ℤ) := [
  (0,0),
  (0,0),
  (101,101),
  (0,0),
  (2551,2551),
  (-23719,-23719),
  (-493,-493),
  (0,0),
  (-10275,-10275),
  (-22273,33787),
  (0,0),
  (-2801,-2801),
  (-16898,-16898),
  (9149,9149),
  (0,0),
  (4069,4069),
  (0,0),
  (-14015,14015),
  (0,0),
  (-3817,-3817),
  (-8627,-8627),
  (0,0),
  (14877,14877),
  (-4929,-4929),
  (-9989,-9989),
  (6133,6133),
  (3376,3376),
  (0,0),
  (-2118,-2118),
  (-998,-998),
  (888,888),
  (0,0),
  (-1526,-1526),
  (-14960,-14960),
  (520,520),
  (0,0),
  (-9832,-9832),
  (2489,2489),
  (-1047,-1047),
  (3597,3597)]

private def coefficient (w t a : ℤ) := if w < 0 then w*|a| else t*a

private theorem support (w t a b c : ℤ) (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (ok : w < 0 ∨ |t| ≤ w) :
    (coefficient w t a:ℝ)*x + (coefficient w t b:ℝ)*y + (coefficient w t c:ℝ)*z ≤
      w*|a*x+b*y+c*z| := by
  by_cases neg : w < 0
  · have h₁ := abs_add_le ((a:ℝ)*x) ((b:ℝ)*y)
    have h₂ := abs_add_le ((a:ℝ)*x+b*y) ((c:ℝ)*z)
    simp only [abs_mul,abs_of_nonneg hx,abs_of_nonneg hy,abs_of_nonneg hz] at h₁ h₂
    have h := mul_le_mul_of_nonpos_left (h₂.trans (add_le_add_left h₁ _))
      (show (w:ℝ) ≤ 0 by exact_mod_cast neg.le)
    simp only [coefficient,if_pos neg,Int.cast_mul,Int.cast_abs]
    linarith only [h]
  · have bound : |(t:ℝ)| ≤ (w:ℝ) := by exact_mod_cast ok.resolve_left neg
    let v : ℝ := a*x+b*y+c*z
    have h : (t:ℝ)*v ≤ (w:ℝ)*|v| := (le_abs_self ((t:ℝ)*v)).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right bound (abs_nonneg v))
    simp only [coefficient,if_neg neg,Int.cast_mul]
    dsimp [v] at h
    linarith only [h]

private abbrev Item := Feature × (ℤ × ℤ)

private def good (i : Item) : Prop :=
  let (_,_,_,w,_) := i.1
  w < 0 ∨ (|i.2.1| ≤ w ∧ |i.2.2| ≤ w)

private instance (i : Item) : Decidable (good i) := by unfold good; infer_instance

private def term (i : Item) (x y z : ℝ) : ℝ :=
  let (a,b,c,w,_) := i.1
  (w:ℝ)*|a*x+b*y+c*z|+(w:ℝ)*|c*x+b*y+a*z|

private def vector (i : Item) : ℤ × ℤ × ℤ :=
  let (a,b,c,w,_) := i.1
  let (s,t) := i.2
  (coefficient w s a+coefficient w t c, coefficient w s b+coefficient w t b,
   coefficient w s c+coefficient w t a)

private def total : List Item → ℤ × ℤ × ℤ
  | [] => (0,0,0)
  | i::rest => ((vector i).1+(total rest).1, (vector i).2.1+(total rest).2.1, (vector i).2.2+(total rest).2.2)

private theorem lower (l : List Item) (ok : ∀ i ∈ l, good i) (x y z : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ((total l).1:ℝ)*x + ((total l).2.1:ℝ)*y + ((total l).2.2:ℝ)*z ≤
      (l.map fun i => term i x y z).sum := by
  induction l with
  | nil => simp [total]
  | cons i rest ih =>
    obtain ⟨⟨a,b,c,w,f⟩,s,t⟩ := i
    have valid := ok _ (List.mem_cons_self ..)
    change w < 0 ∨ (|s| ≤ w ∧ |t| ≤ w) at valid
    have v₁ := support w s a b c x y z hx hy hz (valid.imp_right And.left)
    have v₂ := support w t c b a x y z hx hy hz (valid.imp_right And.right)
    have h := ih (fun i hi => ok i (List.mem_cons_of_mem _ hi))
    simp only [total,vector,Int.cast_add,List.map_cons,List.sum_cons,term] at h ⊢
    linarith only [h,v₁,v₂]

/-- The local observable controls the total of the three parents from below. -/
theorem coercive (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    53034*(x+y+z) ≤ observable false x y z := by
  let l := features.zip slopes
  have valid : ∀ i ∈ l, good i := by decide +kernel
  have computed : total l = (48144,53034,48144) := by decide +kernel
  have h := lower l valid x y z hx hy hz
  rw [computed] at h
  change 53034*(x+y+z) ≤ 4890*(x+z)+(l.map fun i => term i x y z).sum
  norm_num only [Int.cast_ofNat] at h
  linarith only [h]

#print axioms coercive
end PascalCoercive
