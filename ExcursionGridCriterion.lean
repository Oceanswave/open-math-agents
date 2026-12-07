import NormalizedSplitLaw
namespace MinkowskiSeparation.Bisection.Excursion
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set
open MinkowskiSeparation.Bisection.FanDecision

private theorem err_pos {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (n:ℕ):
    0 < |f (medPoint n)-medPoint n|:=by
  have nz:((midpoint (registers n):ℤ):ℝ)≠0:=by exact_mod_cast strict_midpoint n
  have pos:=abs_pos.mpr nz
  rw [←mediant_error hf] at pos
  exact pos_of_mul_pos_right pos (mul_nonneg (by positivity) (Nat.cast_nonneg _))

theorem eventual_grid {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (n:ℕ):
    (∃ d:ℕ,extinct d (other (registers n))=true) ↔
      ∃ h:ℕ,∀ i:ℕ,0 < i → i ≤ 2^h →
        sample (medDen n) (outerDen (registers n)) (2^(17+n)) h i+1/((2:ℝ)^h*2^(17+n)) <
          |f (medPoint n)-medPoint n|:=by
  have q:0 < (medDen n:ℝ):=by exact_mod_cast qpos n
  have e:0 < (outerDen (registers n):ℝ):=by exact_mod_cast epos n
  rw [←strict_iff_grid hf q e (by positivity),←no_equality_iff hf q e (err_pos hf n),sibling_test hf]
  constructor
  · intro none u hu equal
    have hit:=(coordinate_iff hf n hu).mpr equal
    obtain ⟨x,hx,fx⟩:=(oriented_chart_iff hf n).mpr ⟨u,hu,hit⟩
    exact none x hx fx
  · intro none x hx fx
    obtain ⟨u,hu,hit⟩:=(oriented_chart_iff hf n).mp ⟨x,hx,fx⟩
    exact none u hu ((coordinate_iff hf n hu).mp hit)

def gridDen (q e:ℤ) (h i:ℕ):ℤ:=
    (((vertex h i).2:ℤ)-(vertex h i).1)*q+((vertex h i).1:ℤ)*e

private theorem grid_span {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {q e:ℤ} (qp:0 < q) (ep:0 < e)
    {h i:ℕ} (sz:i ≤ 2^h):
    0 < gridDen q e h i ∧ span q e (point h i)=((vertex h i).1:ℝ)/((q:ℝ)*(gridDen q e h i:ℝ)):=by
  let a:ℝ:=(vertex h i).1
  let b:ℝ:=(vertex h i).2
  let Q:ℝ:=q
  let E:ℝ:=e
  have qpos:0 < Q:=by dsimp [Q];exact_mod_cast qp
  have epos:0 < E:=by dsimp [E];exact_mod_cast ep
  have bp:0 < b:=by dsimp [b];exact_mod_cast positive h i
  have ht:a/b ∈ Icc (0:ℝ) 1:=(mesh_value hf sz).1
  have bl:=blend_pos qpos epos ht
  have id:(gridDen q e h i:ℝ)=b*blend Q E (a/b):=by
    dsimp only [gridDen];push_cast
    change (b-a)*Q+a*E=b*blend Q E (a/b)
    unfold blend;field_simp <;> ring
  have dpos:0 < (gridDen q e h i:ℝ):=id ▸ mul_pos bp bl
  refine ⟨by exact_mod_cast dpos,?_⟩
  change (a/b)/(Q*blend Q E (a/b))=a/(Q*(gridDen q e h i:ℝ))
  rw [id];field_simp

private theorem residual_test {q d M T a i k err:ℝ} (qp:0 < q) (dp:0 < d) (Mp:0 < M) (Tp:0 < T):
    a/(q*d)-i/(T*M)+k/(T*M) < err ↔ T*M*a < d*(T*(M*q*err)+(i-k)*q):=by
  have id:(a/(q*d)-i/(T*M)+k/(T*M)-err)*(q*d*T*M)=T*M*a-d*(T*(M*q*err)+(i-k)*q):=by field_simp;ring
  rw [←sub_neg,←sub_neg (b:=d*(T*(M*q*err)+(i-k)*q)),←id]
  constructor
  · intro h;exact mul_neg_of_neg_of_pos h (by positivity)
  · intro h;exact neg_of_mul_neg_left h (by positivity)

def gridPass (n h i:ℕ):Prop:=
    (2:ℤ)^h*2^(17+n)*((vertex h i).1:ℤ) <
      gridDen (medDen n) (outerDen (registers n)) h i*
        ((2:ℤ)^h*|midpoint (registers n)|+((i:ℤ)-1)*(medDen n:ℤ))

theorem integer_sample {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (n h i:ℕ) (sz:i ≤ 2^h):
    sample (medDen n) (outerDen (registers n)) (2^(17+n)) h i+1/((2:ℝ)^h*2^(17+n)) <
      |f (medPoint n)-medPoint n| ↔ gridPass n h i:=by
  obtain ⟨dp,span_⟩:=grid_span hf (qpos n) (epos n) sz
  have q:0 < (medDen n:ℝ):=by exact_mod_cast qpos n
  have d:0 < (gridDen (medDen n) (outerDen (registers n)) h i:ℝ):=by exact_mod_cast dp
  unfold sample gridPass
  simp only [Int.cast_natCast] at span_
  rw [span_,residual_test q d (by positivity) (by positivity),mediant_error hf n]
  exact_mod_cast (Iff.rfl : _ ↔ _)

theorem sibling_grid_iff (n:ℕ):
    (∃ d:ℕ,extinct d (other (registers n))=true) ↔
      ∃ h:ℕ,∀ i:ℕ,0 < i → i ≤ 2^h → gridPass n h i:=by
  have hf:=MinkowskiConstruction.exists_question
  rw [eventual_grid hf]
  exact exists_congr (fun h=>forall_congr' (fun i=>imp_congr_right (fun _=>imp_congr_right (fun sz=>integer_sample hf n h i sz))))

theorem five_iff_integer_grid : (type_of% @OMA.S_oeis_a048820.main) ↔
    ∀ n:ℕ,3429736 ≤ 16+n → passes (registers n) → ∃ h:ℕ,∀ i:ℕ,0 < i → i ≤ 2^h → gridPass n h i:=by
  constructor
  · intro full n _ _;exact (sibling_grid_iff n).mp (five_iff.mp full n)
  · intro all;apply five_sharp_iff.mpr
    intro n _ pass
    by_cases early:16+n < 3429736
    · exact ⟨1,(forced_scan n early).2⟩
    · exact (sibling_grid_iff n).mpr (all n (by omega) pass)
#print axioms sibling_grid_iff
#print axioms five_iff_integer_grid
end MinkowskiSeparation.Bisection.Excursion


