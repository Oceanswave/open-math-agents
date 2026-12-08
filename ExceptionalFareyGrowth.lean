import ExceptionalAllOrders
import QuestionImageHeight
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Filter
open scoped Topology

def rayArea (bits:ℕ→Bool) (n:ℕ):ℕ:=(pair bits n).1*(pair bits n).2

theorem area_lower_linear (bits:ℕ→Bool) (n:ℕ):n+1≤rayArea bits n:=by
  induction n with
  | zero=>exact Nat.le_refl 1
  | succ n ih=>
    obtain ⟨A,B⟩:=grow_coordinates bits
    have ap:=A (Nat.zero_le n)
    have bp:=B (Nat.zero_le n)
    change 1≤(pair bits n).1 at ap
    change 1≤(pair bits n).2 at bp
    have a2:=Nat.mul_le_mul ap ap
    have b2:=Nat.mul_le_mul bp bp
    unfold rayArea at ih ⊢
    rw [pair]
    split <;> dsimp only <;> nlinarith only [ih,a2,b2]

theorem exceptional_area {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (li:Liouville x) (m:ℕ):
    ∃ N:ℕ,∀ n≥N,(rayArea (bit x) n)^m≤2^n:=by
  have localBound:=Asymptotics.isLittleO_iff.mp (flat_to_all_orders hf half fx li m) (by norm_num : (0:ℝ)<1/2)
  obtain ⟨δ,dp,bound⟩:=Metric.eventually_nhds_iff.mp localBound
  obtain ⟨N,big⟩:=exists_nat_gt (1/δ)
  have hu:x<1:=by linarith [half.2]
  have nd:Nondyadic (f x):=by rw [fx];exact fun k j=>Orbit.no_left_dyadic hf half fx k j
  refine ⟨N,fun n hn=>?_⟩
  obtain ⟨sz,box⟩:=located_address hf ⟨half.1.le,hu.le⟩ (by rw [fx];exact half.1.le) nd n
  rw [fx] at sz box
  let i:=address x n
  let A:=rayArea (bit x) n
  have area:A=(vertex n i).2*(vertex n (i+1)).2:=by
    unfold A rayArea;rw [pair_address half.1.le hu];rfl
  have growth:n+1≤A:=area_lower_linear _ _
  have positiveA:0<(A:ℝ):=by exact_mod_cast (show 0<A by omega)
  have limit:1/(A:ℝ)<δ:=by
    have upper:(1/δ:ℝ)<A:=big.trans_le (by exact_mod_cast (show N≤A by omega))
    apply (div_lt_iff₀ positiveA).mpr
    linarith only [(div_lt_iff₀ dp).mp upper,mul_comm (A:ℝ) δ]
  let L:=point n i
  let R:=point n (i+1)
  have span:R-L=1/(A:ℝ):=by simp only [L,R,width n i sz,area,Nat.cast_mul]
  have ll:L≤x:=(div_le_iff₀ (by exact_mod_cast positive n i : (0:ℝ)<(vertex n i).2)).mpr box.1
  have rr:x≤R:=(le_div_iff₀ (by exact_mod_cast positive n (i+1) : (0:ℝ)<(vertex n (i+1)).2)).mpr box.2
  have atPoint (z:ℝ) (zl:L≤z) (zr:z≤R):|f z-f x|≤(1/2:ℝ)*(1/(A:ℝ))^m:=by
    have dist:|z-x|≤1/(A:ℝ):=abs_le.mpr ⟨by linarith,by linarith⟩
    have h:=bound (y:=z) (by rw [Real.dist_eq];exact dist.trans_lt limit)
    simp only [Real.norm_eq_abs,abs_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) dist _) (by norm_num))
  have right:=le_abs_self (f R-f x)
  have diff:f R-f L≤(1/(A:ℝ))^m:=by
    linarith only [neg_le_abs (f L-f x),right,atPoint L le_rfl (ll.trans rr),atPoint R (ll.trans rr) le_rfl]
  have il:= (mesh_value hf (n:=n) (i:=i) sz.le).2
  have ir:= (mesh_value hf (n:=n) (i:=i+1) sz).2
  change f L=_ at il
  change f R=_ at ir
  rw [ir,il,Nat.cast_add,Nat.cast_one,←sub_div,add_sub_cancel_left,one_div_pow] at diff
  exact_mod_cast (le_of_one_div_le_one_div (by positivity : 0 < (2:ℝ)^n) diff)
#print axioms area_lower_linear
#print axioms exceptional_area
end MinkowskiSeparation.MixedGrowth

