import RepeatedSwapArea
namespace MinkowskiSeparation.Swaps.Distortion
open MinkowskiSeparation.Jump MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel
open scoped NNReal
noncomputable section

theorem forced_orientation {tr L area:ℕ} {lam:ℝ≥0} (big:2≤L)
    (lp:1<lam) (eig:lam^2+1=(tr:ℝ≥0)*lam) (a:9≤area) (wide:5*tr^2≤area) (b:Bool)
    (crit:let h:ℝ≥0:=1+1/(area:ℝ≥0)
          if b then lam^2 ≤ h^4*2^L else (2:ℝ≥0)^L ≤ h^4*lam^2):
    if b then tr^2≤2^L+1 else 2^L+4≤tr^2:=by
  obtain ⟨lo,hi⟩:=uniform_margin big (by exact_mod_cast lp : 1<(lam:ℝ))
    (by exact_mod_cast eig : (lam:ℝ)^2+1=(tr:ℝ)*lam) a wide
  cases b
  · simp only [Bool.false_eq_true,if_false] at crit ⊢
    rcases integer_trace_gap tr L big with small|large
    · exact False.elim ((not_lt_of_ge (by exact_mod_cast crit : (2:ℝ)^L ≤ (1+1/(area:ℝ))^4*(lam:ℝ)^2)) (lo small))
    · exact large
  · simp only [if_true] at crit ⊢
    rcases integer_trace_gap tr L big with small|large
    · exact small
    · exact False.elim ((not_lt_of_ge (by exact_mod_cast crit : (lam:ℝ)^2 ≤ (1+1/(area:ℝ))^4*2^L)) (hi large))

theorem word_trace_length (v:List Bool) (b:Bool):
    v.length+3≤trN ((matrixWord v).merge (swapWord b)):=by
  induction v with
  | nil=>cases b <;> decide
  | cons c v ih=>
    let w:=(matrixWord v).merge (swapWord b)
    have low:Floor 1 w:=pair_floor (matrix_diagonal v).1 (matrix_diagonal v).2 b
    have a:=low.2.1
    have h:=low.2.2.1
    rw [matrixWord,assoc_word]
    change v.length+1+3≤trN ((if c then rbit else lbit).merge w)
    change v.length+3≤w.a+w.d at ih
    cases c <;> simp [trN,rbit,lbit,Word.merge] <;> omega

theorem trace_independent (v:List Bool) (pal:v.reverse=v) (b:Bool):
    trN ((matrixWord v).merge (swapWord b))=trN ((matrixWord v).merge A):=by
  have diag:=pal_diagonal pal
  cases b <;> simp [trN,swapWord,A,B,Word.merge,lbit,rbit,diag] <;> ring

theorem small_square_test:∀ t:Fin 7,∀ L:Fin 6,3≤t.val → 2≤L.val → L.val<t.val →
    2^L.val+4≤t.val^2 ∧ traceTest ((t.val-2)*t.val^2) t.val L.val true=true:=by decide +kernel

theorem square_forces {w:Word} {L:ℕ} {lam:ℝ≥0} (low:Floor 1 w) (det:determinant w=1)
    (big:2≤L) (fit:L<trN w) (lp:1<lam) (eig:lam^2+1=(trN w:ℝ≥0)*lam) (b:Bool)
    (crit:let h:ℝ≥0:=1+1/(areaN (squareW w):ℝ≥0)
          if b then lam^2 ≤ h^4*2^L else (2:ℝ≥0)^L ≤ h^4*lam^2):
    if b then (trN w)^2 ≤ 2^L+1 else 2^L+4 ≤ (trN w)^2:=by
  by_cases high:7≤trN w
  · obtain ⟨a,r⟩:=square_room low det high
    exact forced_orientation big lp eig a r b crit
  have three:=trace_three low det
  let t:=trN w
  let m:=(t-2)*t^2
  have area:m≤areaN (squareW w):=by
    rw [square_area]
    exact Nat.mul_le_mul_right _ (by have h:=lower_area low det;dsimp [t];omega)
  have mp:0 < m:=Nat.mul_pos (Nat.sub_pos_of_lt (by dsimp[t];omega)) (pow_pos (by dsimp[t];omega) _)
  obtain ⟨gap,test⟩:=small_square_test ⟨t,by dsimp[t];omega⟩ ⟨L,by omega⟩ three big fit
  cases b
  · exact gap
  · simp only [if_true] at crit ⊢
    have mis:=traceTest_sound mp (by exact_mod_cast lp : 1<(lam:ℝ)) (by exact_mod_cast eig : (lam:ℝ)^2+1=(t:ℝ)*lam) true test
    simp only [if_true] at mis
    have aw:1/(areaN (squareW w):ℝ)≤1/(m:ℝ):=one_div_le_one_div_of_le (by exact_mod_cast mp) (by exact_mod_cast area)
    have upper:(1+1/(areaN (squareW w):ℝ))^4*(2:ℝ)^L≤(1+1/(m:ℝ))^4*(2:ℝ)^L:=by gcongr
    have contradiction:(lam:ℝ)^2 < (lam:ℝ)^2:=lt_of_le_of_lt
      (by exact_mod_cast crit : (lam:ℝ)^2 ≤ (1+1/(areaN (squareW w):ℝ))^4*2^L)
      (upper.trans_lt mis)
    exact False.elim ((lt_irrefl _) contradiction)

#print axioms word_trace_length
#print axioms trace_independent
#print axioms square_forces
end
end MinkowskiSeparation.Swaps.Distortion

