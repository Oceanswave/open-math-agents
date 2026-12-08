import TraceDriftBudget
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket MinkowskiSeparation.ReturnGap
noncomputable section

theorem integer_rate_gap {t L:ℕ} (big:5 ≤ L) (parity:t%2=1-L%2):
    t^2 < 2^L ∨ 2^L+4 ≤ t^2:=by
  by_cases eq:L=5
  · subst L
    by_cases s:t ≤ 5
    · left
      have le_:=Nat.pow_le_pow_left s 2
      omega
    · right
      have le_:=Nat.pow_le_pow_left (by omega : 6 ≤ t) 2
      omega
  · rcases trace_gap t L (by omega) parity with low|high
    · exact Or.inl low
    · exact Or.inr (by omega)

theorem relative_log_gap {U R:ℝ} (up:1 ≤ U) (rp:0 < R) (gap:R*U+1 ≤ U ∨ U+1 ≤ R*U):
    1/(4*U)  ≤  |Real.log R/2|:=by
  have pos:0 < U:=by linarith
  rcases gap with below|above
  · have hl:=Real.log_le_sub_one_of_pos rp
    have lock:R  ≤  1-1/U:=by
      have h:1/U  ≤  1-R:=(div_le_iff₀ pos).mpr (by nlinarith only [below])
      linarith only [h]
    have q:1/(4*U)  ≤  -(Real.log R/2):=by
      rw [show 1/(4*U)=(1/U)/4 by ring]
      linarith only [hl,lock,one_div_pos.mpr pos]
    exact q.trans (neg_le_abs _)
  · have inv:R⁻¹  ≤  U/(U+1):=by
      rw [←one_div,div_le_div_iff₀ rp (by linarith)]
      linarith only [above]
    have log:=Real.log_le_sub_one_of_pos (inv_pos.mpr rp)
    rw [Real.log_inv] at log
    have id:U/(U+1)=1-1/(U+1):=by field_simp [show U+1≠0 by linarith];ring
    rw [id] at inv
    have half:1/(2*U) ≤ 1/(U+1):=one_div_le_one_div_of_le (by linarith) (by linarith)
    have q:1/(4*U)  ≤  Real.log R/2:=by
      rw [show 1/(4*U)=(1/(2*U))/2 by ring]
      linarith only [half,log,inv]
    exact q.trans (le_abs_self _)

theorem word_rate_gap {a:ℤ} {m:ℕ} (big:5 ≤ m) (gt:4 ≤ christoffelTrace a m)
    (par:christoffelTrace a m%2=1-(m:ℤ)%2):
    1/(4*(2:ℝ)^m)  ≤  |rate a m|:=by
  let Z:=christoffelTrace a m
  let t:=Z.toNat
  let E:=wordRoot a m
  have ge_:4 ≤ Z:=gt
  have ci:(t:ℤ)=Z:=Int.toNat_of_nonneg (by omega)
  have cr:(t:ℝ)=(Z:ℝ):=by exact_mod_cast ci
  have z4:(4:ℝ) ≤ Z:=by exact_mod_cast ge_
  obtain ⟨ep,tr⟩:=perron_trace z4
  change 3 ≤ E at ep
  change (Z:ℝ)=E+1/E at tr
  have p:0 < E:=by linarith
  have inv:1/E ≤ 1:=(div_le_one p).mpr (by linarith)
  have eq:E*(1/E)=1:=by field_simp
  have lim:(t:ℝ)^2 ≤ E^2+3:=by rw [cr,tr];nlinarith only [eq,pow_le_pow_left₀ (one_div_pos.mpr p).le inv 2]
  have low:E^2+1 ≤ (t:ℝ)^2:=by rw [cr,tr];nlinarith only [eq,sq_nonneg (1/E)]
  have parity:t%2=1-m%2:=by change Z%2=1-(m:ℤ)%2 at par;rw [←ci] at par;omega
  let U:ℝ:=2^m
  have up:1 ≤ U:=one_le_pow₀ (by norm_num)
  have pos:0 < U:=by linarith
  apply relative_log_gap up (div_pos (pow_pos p 2) pos)
  change E^2/U*U+1 ≤ U ∨ U+1 ≤ E^2/U*U
  rw [div_mul_cancel₀ _ pos.ne']
  rcases integer_rate_gap big parity with small|large
  · left
    have z:(t:ℝ)^2 < (2:ℝ)^m:=by exact_mod_cast small
    exact low.trans z.le
  · right
    have z:(2:ℝ)^m+4 ≤ (t:ℝ)^2:=by exact_mod_cast large
    change (2:ℝ)^m+1 ≤ E^2
    linarith only [z,lim]

theorem parent_rate_gaps (i:ℕ):
    let v:=stage i
    1/(4*(2:ℝ)^v.m)  ≤  rate v.a v.m ∧ 1/(4*(2:ℝ)^v.n)  ≤  -rate v.b v.n:=by
  let h:=(stage_refines i).invariants
  obtain ⟨p,n⟩:=selected_rate_signs i
  have a:=word_rate_gap h.mp h.x4 h.xp
  have b:=word_rate_gap h.np h.y4 h.yp
  rw [abs_of_pos p] at a;rw [abs_of_neg n] at b;exact ⟨a,b⟩

#print axioms word_rate_gap
#print axioms parent_rate_gaps
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

