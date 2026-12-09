import SiblingAreaCertificate
import DescendingThreeSlope
open private MinkowskiSeparation.CenterGrowth.child_choice from DescendingThreeSlope
namespace MinkowskiSeparation.CenterGrowth.Sibling
open MinkowskiLocalSlopes.Mesh MixedGrowth.Chords Bisection OMA.S_oeis_a048820

def Span.Covers (w:Span) (x y:ℝ):Prop:=w.Holds x y ∨ w.Holds y x
theorem Span.symm {w:Span} {x y:ℝ} (H:w.Covers x y):w.Covers y x:=H.symm
theorem Span.remove_left {w:Span} {x y:ℝ} (X:0 ≤ x) (Y:0 ≤ y) (H:w.Covers x (x+y)):
    w.back.Covers x y:=by
  have L:x ≤ x+y:=by linarith
  right
  rcases H with a|a
  · have G:=w.back_holds a
    rwa [abs_of_nonpos (sub_nonpos.mpr L),min_eq_left L,show -(x-(x+y))=y by ring] at G
  · have G:=w.back_holds a
    rwa [abs_of_nonneg (sub_nonneg.mpr L),min_eq_right L,show x+y-x=y by ring] at G

def pathCovers (w:Span) (c:ℝ) (n i k:ℕ):Prop:=
  w.Covers (c*(den (n+k) (descent n i k):ℝ)) (c*(den (n+k) (descent n i k+1):ℝ))

theorem previous_covers {w:Span} {c:ℝ} (C:0 ≤ c) {n i k:ℕ} (H:pathCovers w c n i (k+1)):
    pathCovers w.back c n i k:=by
  let m:=n+k
  let j:=descent n i k
  change w.Covers (c*(den (m+1) (reversedChild m j):ℝ)) (c*(den (m+1) (reversedChild m j+1):ℝ)) at H
  change w.back.Covers (c*(den m j:ℝ)) (c*(den m (j+1):ℝ))
  rcases MinkowskiSeparation.CenterGrowth.child_choice m j with E|E
  · rw [E,Fourfold.den_even,Fourfold.den_mid,Nat.cast_add,mul_add] at H
    exact w.remove_left (by positivity) (by positivity) H
  · rw [E,Fourfold.den_mid,show 2*j+1+1=2*(j+1) by omega,Fourfold.den_even,Nat.cast_add,mul_add,add_comm] at H
    exact (w.remove_left (by positivity) (by positivity) H.symm).symm

theorem one_budget {w:Span} {c:ℝ} (C:0 ≤ c) {n i:ℕ} (rev:reversedEdge n i) (k p h:ℕ)
    (H:pathCovers w c n i k):
    ((w.weight p:ℤ):ℝ) ≤ c^2*(5*(2:ℝ)^(n+k+p)+2*2^(p+h)*(heightPair n i:ℝ)^2):=by
  let m:=n+k
  let j:=descent n i k
  let a:ℝ:=den m j
  let b:ℝ:=den m (j+1)
  let T:ℝ:=c^2*(5*(2:ℝ)^(n+k+p)+2*2^(p+h)*(heightPair n i:ℝ)^2)
  have ar:a*b ≤ 2^m:=by
    have V:=reversed_edge_area (descent_reversed rev k)
    dsimp only at V
    dsimp only [a,b,m,j,den]
    exact_mod_cast (show (vertex (n+k) (descent n i k)).2*(vertex (n+k) (descent n i k+1)).2 ≤ 2^(n+k) by omega)
  have ht:2*(max a b)^2 ≤ 2*(heightPair n i:ℝ)^2+5*2^m:=by
    dsimp only [a,b,m,j]
    have V:=height_on_descent rev k
    dsimp only [heightPair] at V ⊢
    exact_mod_cast V
  have up:(2:ℝ)^p ≤ 2^(p+h):=pow_le_pow_right₀ (by norm_num) (by omega)
  have Q:5*(2:ℝ)^p*(c*a)*(c*b) ≤ T:=by
    unfold T
    rw [pow_add (2:ℝ) (n+k) p]
    change _ ≤ c^2*(5*(2^m*2^p)+_)
    nlinarith only [mul_le_mul_of_nonneg_left ar (show 0 ≤ 5*(2:ℝ)^p*c^2 by positivity),
      (show 0 ≤ c^2*(2*2^(p+h)*(heightPair n i:ℝ)^2) by positivity)]
  have R:2*(2:ℝ)^p*(max (c*a) (c*b))^2 ≤ T:=by
    rw [←mul_max_of_nonneg _ _ C]
    unfold T
    rw [pow_add (2:ℝ) (n+k) p]
    change _ ≤ c^2*(5*(2^m*2^p)+_)
    nlinarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ (2:ℝ)^p*c^2 by positivity),
      mul_le_mul_of_nonneg_right up (show 0 ≤ 2*c^2*(heightPair n i:ℝ)^2 by positivity)]
  change w.Covers (c*a) (c*b) at H
  rcases H with F|F
  · exact w.weight_bound F p Q R
  · exact w.weight_bound F p (by linarith only [Q] <;> ring_nf at * <;> assumption) (by simpa only [max_comm (c*b)] using R)

theorem history_on_path {c:ℝ} (C:0 ≤ c) {n i:ℕ} (rev:reversedEdge n i) (h k p:ℕ)
    (fit:h ≤ k) {w:Span} (H:pathCovers w c n i k):
    ((w.history h p:ℤ):ℝ) ≤ c^2*(5*(2:ℝ)^(n+k+p)+2*2^(p+h)*(heightPair n i:ℝ)^2):=by
  induction h generalizing w k p with
  | zero=>exact one_budget C rev k p 0 H
  | succ h ih=>
    cases k with
    | zero=>omega
    | succ k=>
      simp only [Span.history,Int.cast_max,max_le_iff]
      refine ⟨one_budget C rev (k+1) p (h+1) H,?_⟩
      have G:=ih k (p+1) (by omega) (previous_covers C H)
      simpa only [show n+k+(p+1)=n+(k+1)+p by omega,show p+1+h=p+(h+1) by omega] using G
#print axioms previous_covers
#print axioms history_on_path
end MinkowskiSeparation.CenterGrowth.Sibling
