import SwitchAreaFloor
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection

theorem denominator_triangle (n k:ℕ):
    den n k≤den n (k+1)+den n (k+2) ∧ den n (k+2)≤den n k+den n (k+1):=by
  induction n generalizing k with
  | zero=>
    have unit (j:ℕ):den 0 j=1:=by simp [den,vertex];split <;> rfl
    simp only [unit];decide
  | succ n ih=>
    let j:=k/2
    rcases Nat.mod_two_eq_zero_or_one k with e|o
    · have eq:k=2*j:=by dsimp [j];omega
      rw [eq,Fourfold.den_even,Fourfold.den_mid,show 2*j+2=2*(j+1) by omega,Fourfold.den_even]
      omega
    · have eq:k=2*j+1:=by dsimp [j];omega
      have z:=ih j
      rw [eq,Fourfold.den_mid,show 2*j+1+1=2*(j+1) by omega,Fourfold.den_even,
        show 2*j+1+2=2*(j+1)+1 by omega,Fourfold.den_mid]
      rw [show j+1+1=j+2 by omega]
      omega

theorem adjacent_area_sum_bound {i j:ℕ} (n:ℕ) (adj:i+1=j ∨ j+1=i):
    meshArea n j ≤ max (den n i) (den n (i+1))*(den n i+den n (i+1)):=by
  rcases adj with rfl|rfl
  · unfold meshArea
    exact Nat.mul_le_mul (le_max_right ..) (denominator_triangle n i).2
  · unfold meshArea
    rw [mul_comm (den n j)]
    exact Nat.mul_le_mul (le_max_left ..) (denominator_triangle n j).1

theorem outer_denominator_floor {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (outer:LeftOuter f x ∨ RightOuter f x)
    {n:ℕ} (late:16≤n):let i:=address x n;let a:=den n i;let b:=den n (i+1)
    2^n≤2*max a b*(a+b):=by
  dsimp only
  have hf2:x∈Ioo (0:ℝ) (1/2):=⟨by linarith [win.1],by linarith [win.2]⟩
  obtain ⟨pos,cap,_,_⟩:=outer_indices hf hf2 fx late
  have near:∃ j:ℕ,j<2^n ∧ (address x n+1=j ∨ j+1=address x n) ∧ 2^n≤2*meshArea n j:=by
    rcases outer with l|u
    · exact large_neighbor pos cap late (outer_cell_of_side hf win fx true l n)
    · exact large_neighbor pos cap late (outer_cell_of_side hf win fx false u n)
  obtain ⟨j,_,adj,big⟩:=near
  simpa only [Nat.mul_assoc] using big.trans (Nat.mul_le_mul_left 2 (adjacent_area_sum_bound n adj))

theorem outer_height_uniform {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (outer:LeftOuter f x ∨ RightOuter f x)
    {n:ℕ} (late:16≤n):let i:=address x n; 2^n≤4*(max (den n i) (den n (i+1)))^2:=by
  let a:=den n (address x n)
  let b:=den n (address x n+1)
  have h:2^n≤2*max a b*(a+b):=outer_denominator_floor hf win fx outer late
  have s:a+b≤2*max a b:=by have x:=le_max_left a b;have y:=le_max_right a b;omega
  have t:=Nat.mul_le_mul_left (2*max a b) s
  exact h.trans (by nlinarith only [t])

#print axioms denominator_triangle
#print axioms outer_denominator_floor
#print axioms outer_height_uniform
end MinkowskiSeparation.MixedGrowth

