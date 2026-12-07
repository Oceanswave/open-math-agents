import EnvelopePeak
namespace MinkowskiSeparation.Bisection.FanDecision
open MinkowskiSeparation.Bisection
open private MinkowskiSeparation.Bisection.FanDecision.den_cast from MediantFanEnvelope

def indexCap (n:ℕ):ℕ:=4*Nat.log 2 (medDen n)+40

private theorem linear_bound (l:ℕ):4*l+42 ≤ 2^(l+6):=by
  induction l with
  | zero=>decide
  | succ l ih=>rw [show l+1+6=(l+6)+1 by omega,pow_succ];omega

private theorem outer_le (n:ℕ):outerDen (registers n) ≤ (medDen n:ℤ):=by
  rw [MinkowskiSeparation.Bisection.FanDecision.den_cast]
  obtain ⟨b,d⟩:=den_positive n
  unfold outerDen;split <;> omega

theorem down_cap (n j:ℕ):down n j (indexCap n):=by
  let l:=Nat.log 2 (medDen n)
  have q:(medDen n:ℤ) ≤ (2:ℤ)^(l+1):=by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (medDen n)).le
  have lin:(4*(l:ℤ)+42) ≤ (2:ℤ)^(l+6):=by exact_mod_cast linear_bound l
  have pos:0 ≤ 4*(l:ℤ)+42:=by positivity
  have bound:=mul_le_mul lin q (qpos n).le (by positivity)
  have eq:(2:ℤ)^(l+6)*(2:ℤ)^(l+1)=(2:ℤ)^(2*l+7):=by rw [←pow_add];congr 1;omega
  rw [eq] at bound
  have end_:edgeDen n (indexCap n+1) ≤ (2:ℤ)^(2*l+7):=by
    apply le_trans _ bound
    have cap:indexCap n=4*l+40:=rfl
    rw [edgeDen,cap];push_cast
    nlinarith only [outer_le n]
  have smaller:edgeDen n (indexCap n) ≤ (2:ℤ)^(2*l+7):=by
    rw [edge_next] at end_;linarith only [end_,qpos n]
  have prod:=mul_le_mul smaller end_ (edge_pos n _).le (by positivity)
  rw [←pow_add] at prod
  apply prod.trans
  apply pow_le_pow_right₀ (by norm_num)
  dsimp only [indexCap,l];omega

private theorem has_down (n j:ℕ):∃ k:ℕ,down n j (2+k):=by
  refine ⟨indexCap n-2,?_⟩
  have eq:2+(indexCap n-2)=indexCap n:=by unfold indexCap;omega
  rw [eq];exact down_cap n j

def peak (n j:ℕ):ℕ:=2+Nat.find (has_down n j)

theorem peak_spec (n j:ℕ):
    2 ≤ peak n j ∧ peak n j ≤ indexCap n ∧ down n j (peak n j) ∧
      ∀ i:ℕ,2 ≤ i → i < peak n j → ¬down n j i:=by
  have low:2 ≤ indexCap n:=by unfold indexCap;omega
  have cut:down n j (2+(indexCap n-2)):=by simpa only [show 2+(indexCap n-2)=indexCap n by omega] using down_cap n j
  have bound:=Nat.find_min' (has_down n j) cut
  unfold peak
  refine ⟨by omega,by omega,Nat.find_spec (has_down n j),?_⟩
  intro i lo hi
  have w:=Nat.find_min (has_down n j) (m:=i-2) (by omega)
  rwa [show 2+(i-2)=i by omega] at w

theorem peak_max (n j t:ℕ) (ht:2 ≤ t):lowerEnvelope n t j ≤ lowerEnvelope n (peak n j) j:=by
  obtain ⟨lo,_,dp,first⟩:=peak_spec n j
  exact peak_bound lo dp first ht

private theorem square_mass (n:ℕ):4*(2:ℤ)^(16+n) ≤ (medDen n:ℤ)^2:=by
  have h:=product_large n
  have cast:(2:ℤ)^(16+n) ≤ ((path n).b:ℤ)*(path n).d:=by exact_mod_cast h
  dsimp only [medDen];push_cast
  nlinarith only [cast,sq_nonneg (((path n).b:ℤ)-(path n).d)]

private theorem first_rise (n:ℕ):lowerEnvelope n 1 0 ≤ lowerEnvelope n 2 0:=by
  apply (increases n 1 0).mpr
  have mass:=square_mass n
  let e:=outerDen (registers n)
  let q:ℤ:=medDen n
  have pp:0 ≤ e*q:=mul_nonneg (epos n).le (qpos n).le
  have mul:2*q^2 ≤ (e+q)*(e+2*q):=by nlinarith only [sq_nonneg e,pp]
  have eq:(2:ℤ)^(18+n+1+0)=8*(2:ℤ)^(16+n):=by
    rw [show 18+n+1+0=(16+n)+3 by omega,pow_add];ring
  rw [eq]
  dsimp only [edgeDen];norm_num only [Nat.cast_one,Nat.cast_ofNat,one_mul]
  exact (by dsimp only [q] at mul;dsimp only [e] at mul;nlinarith only [mass,mul])

theorem peak_positive_max (n t:ℕ) (pos:0 < t):
    lowerEnvelope n t 0 ≤ lowerEnvelope n (peak n 0) 0:=by
  by_cases ht:2 ≤ t
  · exact peak_max n 0 t ht
  · have eq:t=1:=by omega
    rw [eq];exact (first_rise n).trans (peak_max n 0 2 le_rfl)

open OMA.S_oeis_a048820

theorem unique_disproof_test {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (n:ℕ):
    (∃ i:ℕ,0 < i ∧ |f (medPoint n)-medPoint n| ≤ lowerEnvelope n i 0) ↔
    |f (medPoint n)-medPoint n| ≤ lowerEnvelope n (peak n 0) 0:=by
  constructor
  · rintro ⟨i,pos,hi⟩;exact hi.trans (peak_positive_max n i pos)
  · intro h;exact ⟨_,by have a:=(peak_spec n 0).1;omega,h⟩

#print axioms down_cap
#print axioms peak_positive_max
#print axioms unique_disproof_test
end MinkowskiSeparation.Bisection.FanDecision

