import FixedPointTangencies
namespace MinkowskiSeparation.Bisection.FanDecision
open MinkowskiSeparation.Bisection OMA.S_oeis_a048820

noncomputable def lowerRisk (n:ℕ):ℝ:=lowerEnvelope n (peak n 0) 0
noncomputable def upperRisk (n:ℕ):ℝ:=max (lowerEnvelope n 0 1) (max (lowerEnvelope n 1 1) (lowerEnvelope n (peak n 1) 1))

theorem upper_attained (n i:ℕ):lowerEnvelope n i 1 ≤ upperRisk n:=by
  rcases i with _|i
  · exact le_max_left .. 
  rcases i with _|i
  · exact (le_max_left ..).trans (le_max_right ..)
  · exact (peak_max n 1 _ (by omega)).trans ((le_max_right ..).trans (le_max_right ..))

theorem clear_of_upper {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (n:ℕ)
    (m:0 ≤ margin (registers n)) (good:upperRisk n < |f (medPoint n)-medPoint n|):
    extinct (lastProbe (registers n)+1) (other (registers n))=true:=by
  apply finite_clear_of_flag n m
  cases yes:probeFlag 2 false (registers n) with
  | false=>rfl
  | true=>
    obtain ⟨i,_,test⟩:=List.any_eq_true.mp yes
    have h:=(of_decide_eq_true test).2.2
    have e:=(rational_envelope hf n i 1).mp (by simpa only [pow_one] using h)
    exact (not_lt_of_ge (e.trans (upper_attained n i)) good).elim

theorem nine_of_lower {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (n:ℕ)
    (small:|f (medPoint n)-medPoint n| ≤ lowerRisk n):hasNine f:=nine_of_envelope hf n _ small

theorem envelope_shift (n i:ℕ):
    lowerEnvelope n i 1=lowerEnvelope n (i+1) 0+1/((edgeDen n i:ℝ)*(edgeDen n (i+1):ℝ)):=by
  have q:0 < (medDen n:ℝ):=by exact_mod_cast qpos n
  have d:0 < (edgeDen n i:ℝ):=by exact_mod_cast edge_pos n i
  have s:0 < (edgeDen n i:ℝ)+(medDen n:ℝ):=add_pos d q
  unfold lowerEnvelope
  rw [edge_next,Int.cast_add,Int.cast_natCast,show 17+n+(i+1+0)=17+n+(i+1) by omega]
  field_simp;ring

noncomputable def bandWidth (n:ℕ):ℝ:=1/((edgeDen n (peak n 1):ℝ)*(edgeDen n (peak n 1+1):ℝ))

theorem peak_gap (n:ℕ):lowerEnvelope n (peak n 1) 1 ≤ lowerRisk n+bandWidth n:=by
  rw [envelope_shift]
  exact add_le_add (peak_positive_max n (peak n 1+1) (Nat.succ_pos _)) le_rfl

theorem peak_order (n:ℕ):peak n 1 ≤ peak n 0:=by
  obtain ⟨lo,_,d,_⟩:=peak_spec n 0
  by_contra! wrong
  have notd:=(peak_spec n 1).2.2.2 _ lo wrong
  apply notd
  exact d.trans (pow_le_pow_right₀ (by norm_num) (by omega))

private theorem down_after_two {n i:ℕ} (lo:5 ≤ i) (h:down n 1 i):down n 0 (i+2):=by
  let q:ℤ:=medDen n
  let D:=edgeDen n i
  have cmp:5*q ≤ D:=by
    have m:=mul_le_mul_of_nonneg_right (show (5:ℤ) ≤ i by exact_mod_cast lo) (qpos n).le
    have p:=epos n;dsimp only [D,edgeDen,q];linarith
  have d5:0 ≤ D-5*q:=by linarith
  have qn:0 ≤ q:=(qpos n).le
  have expand:(D+2*q)*(D+3*q) ≤ 2*(D*(D+q)):=by
    nlinarith only [sq_nonneg (D-5*q),mul_nonneg d5 qn,sq_nonneg q]
  have step (k:ℕ):edgeDen n (k+1)=edgeDen n k+q:=edge_next n k
  unfold down at h ⊢
  rw [step i] at h
  rw [show i+2=i+1+1 by omega,step (i+1+1),step (i+1),step i,
    show 18+n+(i+1+1)+0=(18+n+i+1)+1 by omega,pow_succ]
  change D*(D+q) ≤ _ at h
  change (D+q+q)*(D+q+q+q) ≤ _
  nlinarith only [expand,h]

theorem peak_nearby (n:ℕ) (big:5 ≤ peak n 1):peak n 0 ≤ peak n 1+2:=by
  by_contra! bad
  exact (peak_spec n 0).2.2.2 _ (by omega) bad (down_after_two big (peak_spec n 1).2.2.1)

private theorem nonpositive_start (n i:ℕ) (large:(2:ℤ)^(17+n+(i+1)) ≤ (medDen n:ℤ)*edgeDen n i):
    lowerEnvelope n i 1 ≤ 0:=by
  have pos:0 < (2:ℝ)^(17+n+(i+1)):=by positivity
  have realbound:(2:ℝ)^(17+n+(i+1)) ≤ (medDen n:ℝ)*(edgeDen n i:ℝ):=by exact_mod_cast large
  exact sub_nonpos.mpr (one_div_le_one_div_of_le pos realbound)

theorem narrow_error_at_fork {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (n:ℕ)
    (few:¬hasNine f) (m:0 ≤ margin (registers n)) (live:persistent (other (registers n)))
    (w0:(2:ℤ)^(17+n+1) ≤ (medDen n:ℤ)*edgeDen n 0)
    (w1:(2:ℤ)^(17+n+2) ≤ (medDen n:ℤ)*edgeDen n 1):
    lowerRisk n < |f (medPoint n)-medPoint n| ∧ |f (medPoint n)-medPoint n| ≤ lowerRisk n+bandWidth n:=by
  let err:=|f (medPoint n)-medPoint n|
  have no:lowerRisk n < err:=lt_of_not_ge (fun h=>few (nine_of_lower hf n h))
  have upper:err ≤ upperRisk n:=by
    by_contra! bad
    have d:=clear_of_upper hf n m bad
    have block:=live (lastProbe (registers n)+1)
    rw [d] at block;contradiction
  have positive:0 < err:=by
    have g:=strict_midpoint n
    have eq:=mediant_error hf n
    have nz:((midpoint (registers n):ℤ):ℝ)≠0:=by exact_mod_cast g
    have z:=abs_pos.mpr nz
    rw [←eq] at z
    exact pos_of_mul_pos_right z (mul_nonneg (by positivity) (Nat.cast_nonneg _))
  change err ≤ max _ (max _ _) at upper
  rcases le_max_iff.mp upper with small|rest
  · exact False.elim (not_lt_of_ge (small.trans (nonpositive_start n 0 w0)) positive)
  rcases le_max_iff.mp rest with small|last
  · exact False.elim (not_lt_of_ge (small.trans (nonpositive_start n 1 w1)) positive)
  exact ⟨no,last.trans (peak_gap n)⟩

#print axioms peak_order
#print axioms peak_nearby
#print axioms narrow_error_at_fork
end MinkowskiSeparation.Bisection.FanDecision



