import UnimodularReturnGap
namespace MinkowskiSeparation.ReturnGap

theorem fricke_twist {A B τ:ℝ} (a:3 ≤ A) (b:3 ≤ B) (large:max A B ≤ τ)
    (fricke:(A+1/A)^2+(B+1/B)^2+τ^2-(A+1/A)*(B+1/B)*τ=5):
    let h:=τ-A*B-1/(A*B)
    0 < h ∧ h*((A-1/A)*(B-1/B)+h)=1:=by
  have ap:0 < A:=by linarith
  have bp:0 < B:=by linarith
  let h:=τ-A*B-1/(A*B)
  have eq:h*((A-1/A)*(B-1/B)+h)=1:=by
    dsimp [h]
    field_simp [ap.ne',bp.ne'] at fricke ⊢
    linarith only [fricke]
  have de:(A-1/A)*(B-1/B)+h=τ-A/B-B/A:=by
    dsimp [h];field_simp [ap.ne',bp.ne'];ring
  have pos:0 < τ-A/B-B/A:=by
    rcases le_total A B with ab|ba
    · have m: A/B ≤ 1:=(div_le_one bp).mpr ab
      have n:B/A ≤ B/3:=div_le_div_of_nonneg_left bp.le (by norm_num) a
      linarith only [(le_max_right A B).trans large,b,m,n]
    · have m:B/A ≤ 1:=(div_le_one ap).mpr ba
      have n:A/B ≤ A/3:=div_le_div_of_nonneg_left ap.le (by norm_num) b
      linarith only [(le_max_left A B).trans large,a,m,n]
  refine ⟨?_,eq⟩
  have good:0 < h*((A-1/A)*(B-1/B)+h):=by rw [eq];norm_num
  exact (mul_pos_iff_of_pos_right (de ▸ pos)).mp good

theorem direction_decided {A B:ℝ} {t L:ℕ} (a:3 ≤ A) (b:3 ≤ B) (large:max A B ≤ (t:ℝ))
    (big:6 ≤ L) (parity:t%2=1-L%2)
    (fricke:(A+1/A)^2+(B+1/B)^2+(t:ℝ)^2-(A+1/A)*(B+1/B)*t=5):
    let h:ℝ:=t-A*B-1/(A*B)
    let D:=Set.Icc (A*B) (A*B+max (A/(A-1/A)) (B/(B-1/B))*h)
    (t^2 < 2^L ∧ ∀ g∈D,g^2 < (2:ℝ)^L) ∨
    (2^L+8 ≤ t^2 ∧ ∀ g∈D,(2:ℝ)^L < g^2):=by
  let h:ℝ:=t-A*B-1/(A*B)
  obtain ⟨hp,identity⟩:=fricke_twist a b large fricke
  obtain ⟨_,hi,lo⟩:=four_rates a b hp identity
  have rearr:A*B+1/(A*B)+h=t:=by dsimp [h];ring
  change _ < A*B+1/(A*B)+h at hi
  change (A*B+1/(A*B)+h)^2 < (A*B)^2+8 at lo
  rw [rearr] at hi lo
  have kp:0 < A*B:=mul_pos (by linarith) (by linarith)
  rcases trace_gap t L big parity with contract|expand
  · refine Or.inl ⟨contract,?_⟩
    intro g mem
    have gp:0 < g:=kp.trans_le mem.1
    have top:g < t:=mem.2.trans_lt hi
    have hq:(t:ℝ)^2 < (2:ℝ)^L:=by exact_mod_cast contract
    exact (sq_lt_sq' (by linarith) top).trans hq
  · refine Or.inr ⟨expand,?_⟩
    intro g mem
    have hq:(2:ℝ)^L+8 ≤ (t:ℝ)^2:=by exact_mod_cast expand
    have low:A*B ≤ g:=mem.1
    nlinarith only [lo,hq,mul_nonneg (sub_nonneg.mpr low) (show 0 ≤ g+A*B by linarith)]

#print axioms fricke_twist
#print axioms direction_decided
end MinkowskiSeparation.ReturnGap
