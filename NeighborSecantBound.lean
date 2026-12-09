import AbnormalLowerFixedPoint
import ExactOrientedCriterion
open private MinkowskiLocalSlopes.Mesh.choose_level from RecurringWide
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Jump OMA.S_oeis_a048820 Bisection.Fourfold Set

theorem three_denominators (n j:ℕ):
    den n j≤den n (j+1)+den n (j+2) ∧ den n (j+2)≤den n j+den n (j+1):=by
  induction n generalizing j with
  | zero=>simp [den,vertex];split <;> simp_all
  | succ n ih=>
    rcases Nat.mod_two_eq_zero_or_one j with w|w
    · obtain ⟨i,rfl⟩:∃i,j=2*i:=⟨j/2,by omega⟩
      rw [den_even,den_mid,show 2*i+2=2*(i+1) by omega,den_even]
      omega
    · obtain ⟨i,rfl⟩:∃i,j=2*i+1:=⟨j/2,by omega⟩
      rw [show 2*i+1+1=2*(i+1) by omega,show 2*i+1+2=2*(i+1)+1 by omega,den_mid,den_even,den_mid]
      rw [show i+1+1=i+2 by omega]
      have :=ih i
      omega

def areaPair (n i:ℕ):ℕ:=den n i*den n (i+1)
def heightPair (n i:ℕ):ℕ:=max (den n i) (den n (i+1))

theorem neighbor_area_right (n j:ℕ):areaPair n (j+1)≤2*(heightPair n j)^2:=by
  have H:den n (j+2)≤2*heightPair n j:=by
    have A:= (three_denominators n j).2
    have B:den n j≤heightPair n j:=le_max_left _ _
    have C:den n (j+1)≤heightPair n j:=le_max_right _ _
    omega
  have B:den n (j+1)≤heightPair n j:=le_max_right _ _
  exact (Nat.mul_le_mul B H).trans_eq (by ring)

theorem neighbor_area_left (n j:ℕ):areaPair n j≤2*(heightPair n (j+1))^2:=by
  have H:den n j≤2*heightPair n (j+1):=by
    have A:= (three_denominators n j).1
    have B:den n (j+1)≤heightPair n (j+1):=le_max_left _ _
    have C:den n (j+2)≤heightPair n (j+1):=le_max_right _ _
    omega
  have B:den n (j+1)≤heightPair n (j+1):=le_max_left _ _
  exact (Nat.mul_le_mul H B).trans_eq (by ring)

theorem secant_from_mesh {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ}
    (ha:a∈Icc (0:ℝ) 1) (hb:b∈Icc (0:ℝ) 1) {n:ℕ} {C:ℝ}
    (pos:0<C) (lo:3≤(2:ℝ)^n*(f b-f a)) (hi:(2:ℝ)^n*(f b-f a)<6)
    (cap:(∀j:ℕ,j<2^n → Located n j (f a) → (heightPair n j:ℝ)^2≤C*2^n) ∨
         (∀j:ℕ,j<2^n → Located n j (f b) → (heightPair n j:ℝ)^2≤C*2^n)):
    f b-f a≤12*C*(b-a):=by
  obtain ⟨j,jb,_,aj,jl,ju⟩:=locate hf ha n
  obtain ⟨k,kb,bk,_,kl,ku⟩:=locate hf hb n
  have JK:j+2≤k:=by exact_mod_cast (by linarith only [lo,jl,ku] : (j:ℝ)+2≤k)
  let M:ℝ:=2^n
  have mp:0<M:=by dsimp [M];positivity
  have enclosed (i:ℕ) (L:j+1 ≤ i) (R:i+1≤k)
      (H:(areaPair n i:ℝ)≤2*C*M) : 1/(2*C*M)≤b-a:=by
    have P:0<(areaPair n i:ℝ):=by exact_mod_cast Nat.mul_pos (positive n i) (positive n (i+1))
    have gap:=one_div_le_one_div_of_le P H
    have left:=aj.trans (MixedGrowth.Chords.point_order L (by omega : i≤2^n))
    have right:point n (i+1)≤b:=(MixedGrowth.Chords.point_order R kb.le).trans bk
    have W:=width n i (by omega)
    have E:((areaPair n i:ℕ):ℝ)=((vertex n i).2:ℝ)*(vertex n (i+1)).2:=by simp [areaPair,den]
    rw [E,←W] at gap
    linarith only [gap,left,right]
  have small:1/(2*C*M)≤b-a:=by
    rcases cap with left|right
    · have H: (areaPair n (j+1):ℝ)≤2*(heightPair n j:ℝ)^2:=by exact_mod_cast neighbor_area_right n j
      exact enclosed (j+1) le_rfl JK (H.trans (by nlinarith only [left j jb ⟨jl,ju⟩]))
    · let i:=k-1
      have E:i+1=k:=by dsimp [i];omega
      have H:(areaPair n i:ℝ)≤2*(heightPair n k:ℝ)^2:=by rw [←E];exact_mod_cast neighbor_area_left n i
      exact enclosed i (by dsimp [i];omega) E.le (H.trans (by nlinarith only [right k kb ⟨kl,ku⟩]))
  have fp:0<2*C*M:=by positivity
  have low:1≤(b-a)*(2*C*M):=(div_le_iff₀ fp).mp small
  apply (le_of_mul_le_mul_left (a:=M) _ mp)
  dsimp only [M] at *
  nlinarith only [hi,low]

theorem near_pointwise_secant {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x t:ℝ}
    (hx:x∈Icc (0:ℝ) 1) (ht:t∈Icc (0:ℝ) 1) {C:ℝ} (pos:0<C) (N:ℕ)
    (cap:∀n:ℕ,N<n → ∀j:ℕ,j<2^n → Located n j (f x) → (heightPair n j:ℝ)^2≤C*2^n)
    (small:|f t-f x|<3/(2:ℝ)^N):
    |f t-f x|≤12*C*|t-x|:=by
  by_cases eq:f t=f x
  · rw [eq,sub_self,abs_zero];positivity
  obtain ⟨n,late,lo,hi⟩:=MinkowskiLocalSlopes.Mesh.choose_level (abs_pos.mpr (sub_ne_zero.mpr eq)) N small
  rcases lt_trichotomy t x with before|same|after
  · have lt:f t<f x:=(Orbit.increasing hf ht hx before.le).lt_of_ne eq
    rw [abs_of_neg (sub_neg.mpr lt),neg_sub] at lo hi ⊢
    rw [abs_of_neg (sub_neg.mpr before),neg_sub]
    exact secant_from_mesh hf ht hx pos lo hi (Or.inr (cap n late))
  · exact (eq (congrArg f same)).elim
  · have lt:f x<f t:=(Orbit.increasing hf hx ht after.le).lt_of_ne (Ne.symm eq)
    rw [abs_of_pos (sub_pos.mpr lt)] at lo hi ⊢
    rw [abs_of_pos (sub_pos.mpr after)]
    exact secant_from_mesh hf hx ht pos lo hi (Or.inl (cap n late))
#print axioms three_denominators
#print axioms near_pointwise_secant
end MinkowskiSeparation.CenterGrowth
