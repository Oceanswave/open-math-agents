import RealizedForbiddenSwap
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open MinkowskiSeparation.Swaps.Distortion MinkowskiSeparation.Jump Christoffel Swap
noncomputable section

theorem end_digits {k L:ℤ} (kp:0 < k) (kl:k < L):
    Christoffel.digit k L 0=true ∧ Christoffel.digit k L (L-1)=false:=by
  have lp:0 < L:=kp.trans kl
  have tail:(L-1)*k/L < k:=(Int.ediv_lt_iff_lt_mul lp).mpr (by nlinarith only [kp])
  have full:L*k/L=k:=by rw [Int.mul_ediv_cancel_left _ lp.ne']
  simp [Christoffel.digit,Christoffel.count,Int.ediv_eq_zero_of_lt kp.le kl,full,tail.ne']

theorem word_from_forbidden_center {α:ℝ} (v:FareyBracket α) (irr:Irrational α) {s:ℕ→Bool} {t:ℕ}
    (short:shortCounts α (zeroPrefix s) (v.m+v.n)) (bad:¬mechanicalPrefix α (subcounts (zeroPrefix s) t) (v.m+v.n))
    (kp:0<v.a+v.b) (kl:v.a+v.b<(v.m:ℤ)+v.n):
    let L:=v.m+v.n
    Christoffel.word (v.a+v.b) L=true::(FareyBracket.segment s (t+1) (L-2)++[false]):=by
  let L:=v.m+v.n
  let k:=v.a+v.b
  let V:=FareyBracket.segment s (t+1) (L-2)
  have lz:(L:ℤ)=(v.m:ℤ)+v.n:=by simp [L]
  have two:2≤L:=by dsimp [L];have:=v.mp;have:=v.np;omega
  have vn:V.length=L-2:=FareyBracket.segment_size _ _ _
  have ends:=end_digits kp (lz ▸ kl)
  let Q:=zeroPrefix s
  let P:=subcounts Q t
  have z:P 0=0:=by simp [P,subcounts]
  have inner (h:ℕ) (hp:0<h) (hl:h+1<L):s (t+h)=Christoffel.digit k L h:=by
    have step:=central_increments v irr z (short.proper t) bad hp hl
    have count_:=zero_delta s t h
    change P (h+1)-P h=_ at count_
    change P (h+1)-P h=Christoffel.count k L ((h:ℤ)+1)-Christoffel.count k L h at step
    unfold Christoffel.digit
    cases b:s (t+h) <;> simp [b] at count_ ⊢ <;> omega
  change word k L=true::(V++[false])
  apply List.ext_getElem
  · simp only [word,List.length_ofFn,List.length_cons,List.length_append,List.length_nil];omega
  · intro i li ri
    have lt_:i<L:=by simpa [word] using li
    rw [word_get]
    cases i with
    | zero=>exact ends.1
    | succ j=>
      rw [List.getElem_cons_succ]
      by_cases pre:j<V.length
      · rw [List.getElem_append_left pre]
        change Christoffel.digit k L (j+1:ℕ)=(FareyBracket.segment s (t+1) (L-2))[j]
        rw [FareyBracket.segment_digit]
        exact (show t+1+j=t+(j+1) by omega) ▸ (inner (j+1) (by omega) (by omega)).symm
      · have last:j=V.length:=by omega
        rw [List.getElem_append_right (by omega)]
        have zero:j-V.length=0:=by omega
        simp only [zero,List.getElem_cons_zero]
        have id:((j+1:ℕ):ℤ)=(L:ℤ)-1:=by omega
        rw [id]
        exact ends.2

theorem forbidden_word_trace {α:ℝ} (v:FareyBracket α) (irr:Irrational α) {s:ℕ→Bool} {t:ℕ}
    (short:shortCounts α (zeroPrefix s) (v.m+v.n)) (bad:¬mechanicalPrefix α (subcounts (zeroPrefix s) t) (v.m+v.n))
    (kp:0<v.a+v.b) (kl:v.a+v.b<(v.m:ℤ)+v.n) (b:Bool):
    let V:=FareyBracket.segment s (t+1) (v.m+v.n-2)
    trN ((matrixWord V).merge (swapWord b))=(christoffelTrace (v.a+v.b) (v.m+v.n)).toNat:=by
  let V:=FareyBracket.segment s (t+1) (v.m+v.n-2)
  have eq:=word_from_forbidden_center v irr short bad kp kl
  have pal:V.reverse=V:=FareyBracket.central_palindrome short bad
  change word (v.a+v.b) (v.m+v.n)=[true]++(V++[false]) at eq
  change trN ((matrixWord V).merge (swapWord b))=_
  rw [trace_independent V pal b,christoffelTrace,eq,append_matrix,trace_conjugate,append_matrix,assoc_word]
  simp [matrixWord,unit_right,A,trace,trN]
  omega

#print axioms word_from_forbidden_center
#print axioms forbidden_word_trace
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

