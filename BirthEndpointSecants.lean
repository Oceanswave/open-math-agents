import ReversePointwiseBound
open private TwoLowerContacts.middle from NativeTwoContacts
open private MinkowskiSeparation.MixedGrowth.Chords.BirthFan.reciprocal_value from ExactOrientedCriterion
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh MixedGrowth MixedGrowth.Chords Bisection OMA.S_oeis_a048820 Set

private theorem rowSix:∀j:Fin 64,0<j.val → 5*(j.val+1)*(vertex 6 j.val).2≤6*64*(vertex 6 j.val).1:=by decide +kernel

theorem unit_endpoint_envelope {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {v:ℝ} (hv:v∈Icc (0:ℝ) 1):
    f v≤(6/5)*v:=by
  by_cases small:v<1/3
  · have G:f v≤v:=by
      by_contra! up
      have Z:=MinkowskiSeparation.MixedGrowth.Chords.BirthFan.reciprocal_value hf 2
      norm_num at Z
      obtain ⟨t,I,F⟩:=TwoLowerContacts.middle hf hv.1 (by norm_num) small (Or.inr ⟨up,by linarith only [Z]⟩)
      have S:=mem_cell.mp (lower_seed hf (show t∈Ioo (0:ℝ) (1/2) from ⟨hv.1.trans_lt I.1,by linarith [I.2]⟩) F)
      norm_num [Located] at S
      linarith only [S.1,I.2]
    linarith only [G,hv.1]
  obtain ⟨i,fit,L,R,_,U⟩:=locate hf hv 6
  have nz:0 < i:=by
    by_contra! H
    have eq:i=0:=by omega
    rw [eq] at R
    have one:point 6 1=(1/7:ℝ):=by norm_num [point,vertex,MinkowskiLocalSlopes.Mesh.add]
    rw [one] at R;linarith
  have qpos:0<((vertex 6 i).2:ℝ):=by exact_mod_cast positive 6 i
  have G:5*((i:ℝ)+1)*(vertex 6 i).2≤6*64*(vertex 6 i).1:=by exact_mod_cast rowSix ⟨i,fit⟩ nz
  have V:((vertex 6 i).1:ℝ)≤v*(vertex 6 i).2:=(div_le_iff₀ qpos).mp L
  norm_num at U
  have A:=mul_le_mul_of_nonneg_right U qpos.le
  apply (mul_le_mul_iff_left₀ qpos).mp
  nlinarith only [A,G,V]

theorem birth_endpoint_secant {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ}
    (fit:i+2≤2^n) (ld:den n i≤den n (i+1)) (rd:den n (i+2)≤den n (i+1))
    {t:ℝ} (near_: (2:ℝ)^n*|f t-f (point n (i+1))|≤1):
    (2:ℝ)^n*|f t-f (point n (i+1))|≤(6/5)*(den n (i+1):ℝ)^2*|t-point n (i+1)|:=by
  let v:ℝ:=(den n (i+1):ℝ)^2*|t-point n (i+1)|
  have pos:0≤v:=by dsimp only [v];positivity
  by_cases h:v≤1
  · have A:=endpoint_modulus_le hf fit ld rd t (v:=v) le_rfl h
    have B:=unit_endpoint_envelope hf ⟨pos,h⟩
    dsimp only [v] at B
    rw [mul_assoc]
    exact A.trans B
  · change _ ≤(6/5)*((den n (i+1):ℝ)^2)*_
    rw [mul_assoc]
    change _ ≤(6/5)*v
    linarith only [near_,h]

private theorem refined_sum (a b:ℕ):
    2*(a+b)^2≤ max (2*(max a b)^2+5*(a*b)) (10*(a*b)):=by
  wlog H:a≤b generalizing a b
  · simpa only [Nat.add_comm b a,Nat.mul_comm b a,max_comm b a] using this b a (by omega)
  rw [max_eq_right H]
  by_cases large:2*a≤b
  · apply le_trans _ (le_max_left _ _)
    nlinarith only [Nat.mul_le_mul_left a large]
  · apply le_trans _ (le_max_right _ _)
    nlinarith only [Nat.mul_le_mul_left b (show b≤2*a by omega),Nat.mul_le_mul_left a H]

theorem refined_height_child (n i:ℕ):2*heightPair (n+1) i^2≤
    max (2*heightPair n (i/2)^2+5*areaPair n (i/2)) (10*areaPair n (i/2)):=by
  rcases Nat.mod_two_eq_zero_or_one i with w|w
  · obtain ⟨j,rfl⟩:∃j,i=2*j:=⟨i/2,by omega⟩
    simp only [heightPair,areaPair,Fourfold.den_even,Fourfold.den_mid,Nat.mul_div_cancel_left _ (by decide:0<2),max_eq_right (Nat.le_add_right _ _)]
    exact refined_sum _ _
  · obtain ⟨j,rfl⟩:∃j,i=2*j+1:=⟨i/2,by omega⟩
    rw [show (2*j+1)/2=j by omega]
    simp only [heightPair,areaPair,show 2*j+1+1=2*(j+1) by omega,Fourfold.den_even,Fourfold.den_mid,max_eq_left (Nat.le_add_left _ _)]
    exact refined_sum _ _
#print axioms unit_endpoint_envelope
#print axioms birth_endpoint_secant
#print axioms refined_height_child
end MinkowskiSeparation.CenterGrowth
