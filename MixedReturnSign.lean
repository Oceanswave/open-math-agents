import ReturnConeDirection
import ContactSecantOrder
namespace MinkowskiSeparation.ReturnGap
open Matrix Set
/-- The trace decides expansion or contraction for every positive pair of rays in the two eigencones. -/
theorem mixed_return_sign {M N:Mat} {A B:ℝ} {r s t u:Vec} {τ L:ℕ}
    (lr:r ᵥ* M=A • r) (rt:M *ᵥ t=A • t) (ls:s ᵥ* N=B • s) (ru:N *ᵥ u=B • u)
    (trM:M.trace=A+1/A) (trN:N.trace=B+1/B) (a:3 ≤ A) (b:3 ≤ B)
    (tr:(M*N).trace=τ) (big:6 ≤ L) (pr:τ%2=1-L%2) (large:max A B ≤ τ)
    (fricke:M.trace^2+N.trace^2+(M*N).trace^2-M.trace*N.trace*(M*N).trace=5)
    (rt0:0 ≤ r ⬝ᵥ t) (ru0:0 ≤ r ⬝ᵥ u) (st0:0 ≤ s ⬝ᵥ t) (su0:0 ≤ s ⬝ᵥ u)
    {x y z v:ℝ} (xp:0 ≤ x) (yp:0 ≤ y) (zp:0 ≤ z) (vp:0 ≤ v)
    (positive:0 < blend r s x y ⬝ᵥ blend t u z v):
    let g:= eval (M*N) (blend r s x y) (blend t u z v)/(blend r s x y ⬝ᵥ blend t u z v)
    (τ^2 < 2^L ∧ g^2 < (2:ℝ)^L) ∨ (2^L+8 ≤ τ^2 ∧ (2:ℝ)^L < g^2):=by
  have G:=rate_in_cone lr rt ls ru trM trN a b fricke (tr ▸ large) rt0 ru0 st0 su0 xp yp zp vp positive
  rw [trM,trN,tr] at fricke
  rw [tr] at G
  rcases direction_decided a b large big pr fricke with ⟨down,all_⟩|⟨up,all_⟩
  · exact Or.inl ⟨down,all_ _ G⟩
  · exact Or.inr ⟨up,all_ _ G⟩

end MinkowskiSeparation.ReturnGap
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiSeparation.ReturnGap Matrix MinkowskiSeparation.Jump
noncomputable def wordMatrix (w:Word):Mat:=!![(w.a:ℝ), w.c; w.b,w.d]
noncomputable def pastRow (s:Box):Vec:=![(s.b:ℝ),s.d]
noncomputable def futureCol (z:ℝ):Vec:=![(1:ℝ),z]

theorem projective_gain (s:Box) (w:Word) (z:ℝ):
    eval (wordMatrix w) (pastRow s) (futureCol z)=weight (w.act s) z ∧
    (pastRow s ⬝ᵥ futureCol z)=weight s z:=by
  simp [Matrix.mulVec,eval,pastRow,futureCol,wordMatrix,weight,Jump.Word.act,dotProduct,Fin.sum_univ_two]
  ring

theorem order_of_expansion {s:Box} {w:Word} {z u:ℝ} {F:ℝ→ℝ} (zp:0 ≤ z) (up:0 ≤ u)
    (bp:0 < s.b) (bm:0 < s.m) (cp:0 < (w.act s).b) (wp:0 < w.m)
    (one:SecantSupport F s z) (two:SecantSupport F (w.act s) u)
    (Z:(w.m:ℝ) < (weight (w.act s) z/weight s z)^2)
    (U:(w.m:ℝ) < (weight (w.act s) u/weight s u)^2):z ≤ u:=by
  have wz:0 < weight s z:=by unfold weight;positivity
  have wu:0 < weight s u:=by unfold weight;positivity
  have tz:0 < weight (w.act s) z:=by unfold weight;positivity
  have tu:0 < weight (w.act s) u:=by unfold weight;positivity
  have sq:=Real.sq_sqrt (by positivity : 0 ≤ (w.m:ℝ))
  have az:Real.sqrt (w.m:ℝ)*weight s z < weight (w.act s) z:=(lt_div_iff₀ wz).mp
    ((sq_lt_sq₀ (Real.sqrt_nonneg _) (div_pos tz wz).le).mp (by rwa [sq]))
  have au:Real.sqrt (w.m:ℝ)*weight s u < weight (w.act s) u:=(lt_div_iff₀ wu).mp
    ((sq_lt_sq₀ (Real.sqrt_nonneg _) (div_pos tu wu).le).mp (by rwa [sq]))
  apply secant_order zp up one two
  apply (div_lt_div_iff₀ (mul_pos tz tu) (mul_pos wz wu)).mpr
  have prod':=mul_le_mul_of_nonneg_left au.le (mul_nonneg (Real.sqrt_nonneg (w.m:ℝ)) wz.le)
  have c: (w.m:ℝ)*(weight s z*weight s u) < weight (w.act s) z*weight (w.act s) u:=by
    nlinarith only [prod',mul_lt_mul_of_pos_right az tu,congrArg (fun t=>t*(weight s z*weight s u)) sq]
  change ((s.m*w.m:ℕ):ℝ)*_ < _
  rw [Nat.cast_mul,mul_assoc]
  exact mul_lt_mul_of_pos_left c (by exact_mod_cast bm)

#print axioms MinkowskiSeparation.ReturnGap.mixed_return_sign
#print axioms projective_gain
#print axioms order_of_expansion
end MinkowskiSeparation.MixedGrowth.Chords
