import TenBranchEquivalence
import PersistentMediantApproximation
namespace MinkowskiSeparation.Bisection.FanDecision
open MinkowskiSeparation.Bisection OMA.S_oeis_a048820

theorem oriented_mass (n:ℕ) : let s:=registers n
    (s.1+s.2.1)*margin s+outerDen s*|midpoint s|=(2:ℤ)^(17+n):=by
  change _=(2:ℤ)^(17+n)
  rw [←weights_exact n]
  generalize registers n=s
  rcases s with ⟨b,d,l,h⟩
  by_cases g:midpoint (b,d,l,h) ≤ 0
  · have cmp:d-2*h ≤ b-2*l:=by dsimp [midpoint] at g;omega
    simp only [margin,weightV,weightU,min_eq_right cmp,outerDen,if_pos g,abs_of_nonpos g]
    dsimp only [midpoint]
    ring
  · have cmp:b-2*l ≤ d-2*h:=by dsimp [midpoint] at g;omega
    simp only [margin,weightV,weightU,min_eq_left cmp,outerDen,if_neg g,abs_of_nonneg (le_of_not_ge g)]
    dsimp only [midpoint]
    ring

private theorem scalar_test {q e m g S:ℤ} (qpos:0 < q) (mass:q*m+e*g=S) (i j:ℕ):
    hitAt ((2:ℤ)^j) e q m g i ↔ (e+(i:ℤ)*q)*((2:ℤ)^(i+j)*g+q) ≤ (2:ℤ)^(i+j)*S:=by
  unfold hitAt
  rw [←mass,pow_add]
  constructor
  · intro h
    have z:=mul_le_mul_of_nonneg_left h qpos.le
    nlinarith only [z]
  · intro h
    apply le_of_mul_le_mul_left (a:=q) _ qpos
    nlinarith only [h]

def edgeDen (n i:ℕ):ℤ:=outerDen (registers n)+(i:ℤ)*medDen n

private theorem den_cast (n:ℕ):((medDen n:ℕ):ℤ)=(registers n).1+(registers n).2.1:=by
  rw [←encode_path];dsimp [medDen,encode]

theorem integer_envelope (n i j:ℕ) : let s:=registers n
    hitAt ((2:ℤ)^j) (outerDen s) (s.1+s.2.1) (margin s) |midpoint s| i ↔
      edgeDen n i*((2:ℤ)^(i+j)*|midpoint s|+medDen n) ≤ (2:ℤ)^(17+n+(i+j)):=by
  let s:=registers n
  change hitAt _ _ _ _ _ _ ↔ _
  rw [scalar_test (add_pos (den_positive n).1 (den_positive n).2) (oriented_mass n),edgeDen,den_cast,pow_add (2:ℤ) (17+n),mul_comm ((2:ℤ)^(17+n))]

private theorem real_test {q d s p err:ℝ} (hq:0 < q) (hd:0 < d) (hs:0 < s) (hp:0 < p):
    d*(p*(s*q*err)+q) ≤ s*p ↔ err ≤ 1/(q*d)-1/(s*p):=by
  rw [le_sub_iff_add_le,le_div_iff₀ (mul_pos hq hd)]
  constructor
  · intro h
    apply le_of_mul_le_mul_left (a:=s*p) _ (mul_pos hs hp)
    field_simp
    nlinarith only [h]
  · intro h
    have z:=mul_le_mul_of_nonneg_left h (mul_pos hs hp).le
    field_simp at z
    nlinarith only [z]

noncomputable def lowerEnvelope (n i j:ℕ):ℝ:=
    1/((medDen n:ℝ)*(edgeDen n i:ℝ))-1/(2:ℝ)^(17+n+(i+j))

theorem rational_envelope {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (n i j:ℕ) : let s:=registers n
    hitAt ((2:ℤ)^j) (outerDen s) (s.1+s.2.1) (margin s) |midpoint s| i ↔
      |f (medPoint n)-medPoint n| ≤ lowerEnvelope n i j:=by
  dsimp only
  have scalar:=integer_envelope n i j
  dsimp only at scalar
  rw [scalar]
  have den:=den_cast n
  have qpos:0 < ((medDen n:ℕ):ℤ):=den ▸ add_pos (den_positive n).1 (den_positive n).2
  have epos:0 < outerDen (registers n):=by unfold outerDen;split <;> first | exact (den_positive n).1 | exact (den_positive n).2
  have dpos:0 < edgeDen n i:=by unfold edgeDen;positivity
  have rq:0 < (medDen n:ℝ):=by exact_mod_cast qpos
  have rd:0 < (edgeDen n i:ℝ):=by exact_mod_cast dpos
  have eq:((|midpoint (registers n)|:ℤ):ℝ)=(2:ℝ)^(17+n)*medDen n*|f (medPoint n)-medPoint n|:=by
    rw [Int.cast_abs,mediant_error hf]
  unfold lowerEnvelope
  rw [pow_add (2:ℝ) (17+n),←real_test rq rd (by positivity) (by positivity),←eq]
  rw [pow_add (2:ℤ) (17+n)]
  exact_mod_cast (Iff.rfl : _ ↔ _)

theorem displacement_required {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    (five:type_of% @OMA.S_oeis_a048820.main) (n i:ℕ) (pos:0 < i):
    lowerEnvelope n i 0 < |f (medPoint n)-medPoint n|:=by
  by_contra! h
  have hit:=(rational_envelope hf n i 0).mpr h
  exact signed_fan_counterexample n i pos (by simpa only [hitAt,pow_zero,one_mul] using hit) five

theorem five_of_rational_envelopes {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    (sep:∀ n:ℕ,3429736 ≤ 16+n → passes (registers n) →
      ∀ i ∈ probeList (lastProbe (registers n)),i ≤ lastProbe (registers n) →
        lowerEnvelope n i 1 < |f (medPoint n)-medPoint n|):
    type_of% @OMA.S_oeis_a048820.main:=by
  apply five_sharp_iff.mpr
  intro n _ pass
  by_cases early:16+n < 3429736
  · exact ⟨1,(forced_scan n early).2⟩
  · refine ⟨_,finite_clear_of_flag n pass.1.le ?_⟩
    cases yes:probeFlag 2 false (registers n) with
    | false=>rfl
    | true=>
      obtain ⟨i,mem,test⟩:=List.any_eq_true.mp yes
      obtain ⟨it,_,hi⟩:=of_decide_eq_true test
      have bound:=(rational_envelope hf n i 1).mp (by simpa only [pow_one] using hi)
      exact ((not_lt_of_ge bound) (sep n (by omega) pass i mem it)).elim

#print axioms oriented_mass
#print axioms rational_envelope
#print axioms displacement_required
#print axioms five_of_rational_envelopes
end MinkowskiSeparation.Bisection.FanDecision



