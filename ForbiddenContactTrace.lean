import IntegerSwapMargins
namespace MinkowskiSeparation.Swaps.Distortion
open MinkowskiSeparation.Jump MinkowskiSeparation.MixedGrowth MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiSeparation.MixedGrowth.Chords.Swap MinkowskiLocalSlopes.Mesh
open MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel
open OMA.S_oeis_a048820 Set
open scoped NNReal
noncomputable section

theorem digit_diagonals (s:ℕ→Bool) (n k:ℕ):
    0<(digitsMatrix s n k).a ∧ 0<(digitsMatrix s n k).d ∧ determinant (digitsMatrix s n k)=1:=by
  induction k with
  | zero=>simp [digitsMatrix,Jump.unit,determinant]
  | succ k ih=>
    rw [digitsMatrix,determinant_merge,ih.2.2,one_mul]
    cases h:s (n+k) <;> simp [lbit,rbit,determinant,Word.merge] <;> omega

theorem pair_floor {v:Word} (ap:0<v.a) (dp:0<v.d) (b:Bool):
    Floor 1 (v.merge (swapWord b)):=by
  cases b <;> simp [Floor,swapWord,A,B,Word.merge,lbit,rbit] <;> omega

theorem contact_trace_test {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (un:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (peak:IsLocalMax (fun y=>f y-y) x):
    ∃ N:ℕ,∀ n≥N,∀ d:ℕ,let m:=n+(2+d)
      let b:=bit x n
      let v:=digitsMatrix (bit x) (n+2) d
      let w:=v.merge (swapWord (!b))
      let u:=finalTail x n d
      let l:=boxRow (cellAt x n)
      bit x (n+1)=!b → bit x m=!b → bit x (m+1)=b → v.a=v.d →
      ∃ z lam:ℝ≥0,0<z ∧ 1<lam ∧ applyWord w (1,z)=scaled lam (1,z) ∧
        ∀ area:ℕ,0<area → let h:ℝ≥0:=1+1/(area:ℝ≥0)
          cone h (1,z) u → cone h (z,1) l → traceTest area (w.a+w.d) (2+d) b=false:=by
  obtain ⟨N,good⟩:=contact_margin hf un fx nd peak
  refine ⟨N,?_⟩
  intro n late d
  dsimp only
  intro first second last pal
  let b:=bit x n
  let v:=digitsMatrix (bit x) (n+2) d
  let t:=swapWord (!b)
  let w:=v.merge t
  have ⟨vp,dp,det⟩:=digit_diagonals (bit x) (n+2) d
  have td:determinant t=1:=by dsimp [t,swapWord];split <;> decide
  have wd:determinant w=1:=by dsimp [w];rw [determinant_merge,det,td,mul_one]
  obtain ⟨z,lam,zp,lp,eig,tr⟩:=positive_eigen w (pair_floor vp dp (!b)) wd
  refine ⟨z,lam,zp,lp,eig,?_⟩
  intro area ap
  intro hu hl
  have bound:=good n late d first second last pal z lam _ _ zp eig hu hl
  change (if b then lam^2 ≤ (1+1/(area:ℝ≥0))^3*(1+1/area)*(2:ℝ≥0)^(2+d)
     else (2:ℝ≥0)^(2+d) ≤ (1+1/(area:ℝ≥0))^3*(1+1/area)*lam^2) at bound
  rw [←pow_succ] at bound
  change traceTest area (w.a+w.d) (2+d) b=false
  by_contra! fail
  have hit:traceTest area (w.a+w.d) (2+d) b=true:=Bool.eq_true_of_not_eq_false fail
  have tr':(lam:ℝ)^2+1=((w.a+w.d:ℕ):ℝ)*lam:=by exact_mod_cast tr
  have bad:=traceTest_sound ap (by exact_mod_cast lp : 1<(lam:ℝ)) tr' b hit
  cases dir:b <;> simp only [dir, Bool.false_eq_true,if_false,if_true] at bad bound
  · exact (not_lt_of_ge (show (2:ℝ)^(2+d) ≤ (1+1/(area:ℝ))^4*(lam:ℝ)^2 by exact_mod_cast bound)) bad
  · exact (not_lt_of_ge (show (lam:ℝ)^2 ≤ (1+1/(area:ℝ))^4*(2:ℝ)^(2+d) by exact_mod_cast bound)) bad

#print axioms contact_trace_test
end
end MinkowskiSeparation.Swaps.Distortion

