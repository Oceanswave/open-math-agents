import SiblingAncestorHistory
namespace MinkowskiSeparation.CenterGrowth.Sibling
open MinkowskiLocalSlopes.Mesh MixedGrowth.Chords Bisection

noncomputable def angle (q d:ℕ):ℕ:=⌊4096/(q:ℝ)*d⌋₊
theorem angle_bounds {q d:ℕ} (dq:d<q):angle q d<4096 ∧
    (angle q d:ℝ) ≤ 4096/(q:ℝ)*d ∧ 4096/(q:ℝ)*d<(angle q d:ℝ)+1:=by
  let c:ℝ:=4096/(q:ℝ)
  have hp:0<(q:ℝ):=by exact_mod_cast (Nat.zero_lt_of_lt dq)
  have A:(angle q d:ℝ) ≤ c*d:=Nat.floor_le (show 0 ≤ c*d by dsimp only [c];positivity)
  have B:c*d<(angle q d:ℝ)+1:=Nat.lt_floor_add_one _
  have D:(d:ℝ)<q:=by exact_mod_cast dq
  have T:c*d<4096:=by dsimp [c];rw [div_mul_eq_mul_div,div_lt_iff₀ hp];linarith only [D]
  exact ⟨by exact_mod_cast A.trans_lt T,A,B⟩

theorem angle_group {q d:ℕ} (dq:d<q):
    angle q d/64<64 ∧ (d:ℝ)/q ≤ ((angle q d/64:ℕ)+1:ℝ)/64:=by
  obtain ⟨J,_,U⟩:=angle_bounds dq
  have Q:0<(q:ℝ):=by exact_mod_cast (Nat.zero_lt_of_lt dq)
  have B:(angle q d:ℝ)+1 ≤ 64*((angle q d/64:ℕ):ℝ)+64:=by
    exact_mod_cast (show angle q d+1 ≤ 64*(angle q d/64)+64 by omega)
  refine ⟨by omega,?_⟩
  have H:=U.trans_le B
  rw [div_mul_eq_mul_div,div_lt_iff₀ Q] at H
  rw [div_le_div_iff₀ Q (by norm_num)]
  nlinarith only [H]

theorem calibrated_cost {n i:ℕ} (rev:reversedEdge n i) (k:ℕ) (late:5 ≤ k) (d e:ℕ)
    (D:0<d) (E:0<e)
    (names:(d=den (n+k) (descent n i k) ∧ e=den (n+k) (descent n i k+1)) ∨
           (e=den (n+k) (descent n i k) ∧ d=den (n+k) (descent n i k+1)))
    (area:(d+e)*e ≤ 2^(n+k+1)):
    let q:=d+e
    (caps[angle q d/64]!:ℝ)/16384*(q:ℝ)^2 ≤ (199/100)*2^(n+k+1)+51*(heightPair n i:ℝ)^2:=by
  let q:=d+e
  let j:=angle q d
  let c:ℝ:=4096/q
  let H:ℝ:=(heightPair n i:ℝ)^2
  let M:ℝ:=2^(n+k+1)
  have dq:d<q:=by dsimp only [q];omega
  obtain ⟨fit,L,U⟩:=angle_bounds dq
  have qp:0<(q:ℝ):=by exact_mod_cast (Nat.zero_lt_of_lt dq)
  have cp:0<c:=by dsimp [c];positivity
  have scale:c*q=4096:=div_mul_cancel₀ _ qp.ne'
  have sum:c*d+c*e=4096:=by rw [←mul_add,←Nat.cast_add];exact scale
  change (j:ℝ) ≤ c*d at L
  change c*d<(j:ℝ)+1 at U
  have pair:(initial j).Holds (c*d) (c*e):=by
    dsimp only [Span.Holds,initial]
    push_cast
    have J':(j:ℤ)<4096:=by exact_mod_cast fit
    refine ⟨by positivity,by omega,L,U.le,by linarith only [sum,U],by linarith only [sum,L]⟩
  have P:pathCovers (initial j) c n i k:=by
    rcases names with ⟨a,b⟩|⟨a,b⟩
    · unfold pathCovers;rw [←a,←b];exact Or.inl pair
    · unfold pathCovers;rw [←a,←b];exact Or.inr pair
  have P':(((initial j).history 5 1:ℤ):ℝ) ≤ c^2*(5*M+128*H):=by
    simpa only [M,H,show (2:ℝ)*2^(1+5:ℕ)=128 by norm_num] using history_on_path cp.le rev 5 k 1 late P
  have ar:(q:ℝ)*e ≤ M:=by dsimp only [q,M];exact_mod_cast area
  have cap0:5*4096*(4096-(j:ℝ)-1) ≤ c^2*(5*M+128*H):=by
    have low:4096-(j:ℝ)-1 ≤ c*e:=by linarith only [sum,U]
    have W:=mul_le_mul_of_nonneg_left ar (sq_nonneg c)
    have sqH:0 ≤ H:=sq_nonneg _
    nlinarith only [mul_le_mul_of_nonneg_left low (by norm_num: (0:ℝ) ≤ 5*4096),W,
      mul_nonneg (sq_nonneg c) sqH,congrArg (fun z:ℝ=>z*(c*e)) scale]
  have cap:((budget j:ℤ):ℝ) ≤ c^2*(5*M+128*H):=by
    dsimp only [budget];push_cast;exact max_le (by norm_num at cap0;exact cap0) P'
  have F:100*5*(4096:ℝ)^2*(caps[j/64]!:ℝ) ≤ 199*16384*(budget j:ℝ):=by exact_mod_cast cost_valid j fit
  have R:=mul_le_mul_of_nonneg_right (F.trans (mul_le_mul_of_nonneg_left cap (by norm_num))) (sq_nonneg (q:ℝ))
  have eq:c^2*(q:ℝ)^2=4096^2:=by rw [←mul_pow,scale]
  have A:199*16384*(c^2*(5*M+128*H))*(q:ℝ)^2=199*16384*4096^2*(5*M+128*H):=by
    rw [show 199*16384*(c^2*(5*M+128*H))*(q:ℝ)^2=199*16384*(c^2*(q:ℝ)^2)*(5*M+128*H) by ring,eq]
  rw [A] at R
  change (caps[j/64]!:ℝ)/16384*(q:ℝ)^2 ≤ (199/100)*M+51*H
  nlinarith only [R,show 0 ≤ H from sq_nonneg _]
#print axioms angle_group
#print axioms calibrated_cost
end MinkowskiSeparation.CenterGrowth.Sibling
