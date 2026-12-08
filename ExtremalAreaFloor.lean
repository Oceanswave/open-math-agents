import ExtremalOuterSigns
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection

theorem outer_area_floor {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (side:LeftOuter f x ∨ RightOuter f x)
    {n:ℕ} (large:16≤n):2^n≤2*(n+1)^2*rayArea (bit x) n:=by
  let i:=address x n
  have half:x∈Ioo (0:ℝ) (1/2):=⟨by linarith [win.1],by linarith [win.2]⟩
  obtain ⟨ip,fit,low,high⟩:=outer_indices hf half fx large
  change 0 < i at ip
  change i+2≤2^n at fit
  have P:0<(2:ℝ)^n:=by positivity
  obtain ⟨l,r⟩:=cell_address half.1.le n
  change (i:ℝ)≤(2:ℝ)^n*x at l
  change (2:ℝ)^n*x<(i:ℝ)+1 at r
  have exp_:ExponentAtMostTwo x:=by
    rcases side with s|s
    · exact exponent_left hf half fx win.1 (fun _ a b=>(s _ ⟨a,b⟩).le)
    · exact exponent_right hf half fx win.2 (fun _ a b=>(s _ ⟨a,b⟩).le)
  have valid:=normal_cell_of_exponent hf win fx exp_ n
  change normalCell n i at valid
  have near:∃ j:ℕ,j<2^n ∧ (i+1=j ∨ j+1=i) ∧ 2^n≤2*meshArea n j:=by
    rcases side with outer|outer
    · let j:=i-1
      have succ:j+1=i:=by dsimp [j];omega
      have J:(j:ℝ)=(i:ℝ)-1:=by dsimp [j];rw [Nat.cast_sub ip,Nat.cast_one]
      have below:(j:ℝ)/2^n<x:=(div_lt_iff₀ P).mpr (by rw [J];linarith only [l,mul_comm x ((2:ℝ)^n)])
      have sign:=leftSignAt hf half fx outer (show j≤2^n by omega) below (by simpa only [J] using low)
      have overlap:=valid.2.2.2.1
      rw [mul_comm (vertex n i).1] at overlap
      refine ⟨j,by omega,Or.inr succ,outer_strip_area (by omega) sign ?_⟩
      simpa only [succ,show j+2=i+1 by omega,den] using overlap
    · have above:x<((i+2:ℕ):ℝ)/2^n:=(lt_div_iff₀ P).mpr (by push_cast;linarith only [r,mul_comm x ((2:ℝ)^n)])
      have sign:=rightSignAt hf half fx outer fit above (by simpa only [Nat.cast_add,Nat.cast_ofNat] using high)
      have overlap:=valid.2.2.2.2.1
      rw [mul_comm (vertex n (i+1)).1] at overlap
      exact ⟨i+1,by omega,Or.inl rfl,outer_strip_area_right (by omega) overlap sign⟩
  obtain ⟨j,sz,adj,area⟩:=near
  have bound:=neighbor_area_bound (show i<2^n by omega) sz adj
  rw [address_area_eq half.1.le (by linarith [half.2])]
  change 2^n≤2*(n+1)^2*meshArea n i
  calc 2^n≤2*meshArea n j:=area
       _ ≤ 2*((n+1)^2*meshArea n i):=Nat.mul_le_mul_left _ bound
       _ = _:=by ring

#print axioms outer_area_floor
end MinkowskiSeparation.MixedGrowth

