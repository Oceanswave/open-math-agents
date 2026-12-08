import ContactSixDigits
import FareyRunRatio
open private MinkowskiSeparation.Bisection.one_gap from FareyHeightSeparation
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh Bisection

theorem first_high_after_mix {s:ℕ→Bool} {T B:ℕ} (mix:∀ m≥T,Mixed s m (m+B))
    {q:ℕ} (big:height s (T+B) < q):
    ∃ n:ℕ,q < height s n ∧ maxDen s n ≤ (B+1)*q:=by
  have extended:∀ m:ℕ,Mixed s m (m+(T+B)):=by
    intro m v
    obtain ⟨i,l,r,b⟩:=mix (max m T) (le_max_right ..) v
    exact ⟨i,(le_max_left ..).trans l,by omega,b⟩
  obtain ⟨w,hw,_⟩:=first_high_pair extended (by omega : 0 < q)
  have ex:∃ t,q < height s t:=⟨w,hw⟩
  let n:=Nat.find ex
  have high:q < height s n:=Nat.find_spec ex
  have late:T+B < n:=by
    by_contra! le
    have z:=height_mono s le
    omega
  have pred:n-1+1=n:=by omega
  have small:height s (n-1) ≤ q:=le_of_not_gt (Nat.find_min ex (show n-1<n by omega))
  let m:=n-1-B
  have end_:m+B=n-1:=Nat.sub_add_cancel (by omega)
  have ratio:=ratio_of_recent_mix (mix m (by dsimp [m];omega))
  rw [end_] at ratio
  have total:maxDen s n=maxDen s (n-1)+height s (n-1):=by
    conv_lhs=>rw [←pred]
    unfold maxDen height
    rw [pair.eq_2]
    cases h:s (n-1) <;> simp only [Bool.false_eq_true,if_false,if_true]
    all_goals rcases le_total (pair s (n-1)).1 (pair s (n-1)).2 with z|z <;> omega
  exact ⟨n,high,by rw [total,Nat.succ_mul];have z:=Nat.mul_le_mul_left B small;omega⟩

/-- One absolute constant works for all sufficiently large denominators at every lower contact. -/
theorem uniform_contact_separation {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x)
    (contact:IsLocalMax (fun t=>f t-t) x ∨ IsLocalMin (fun t=>f t-t) x):
    ∃ Q:ℕ,∀ q≥Q,∀ p:ℤ,1 ≤ 7*(q:ℝ)^2*|x-(p:ℝ)/q|:=by
  obtain ⟨T,mix⟩:=contact_six_window hf half fx contact
  refine ⟨max 2 (height (bit x) (T+6)+1),?_⟩
  intro q large p
  have qp:0 < q:=by omega
  obtain ⟨n,high,cap⟩:=first_high_after_mix mix (show height (bit x) (T+6) < q by omega)
  have nd:Nondyadic x:=fun n j=>Orbit.no_left_dyadic hf half fx n j
  have xu:x < 1:=by linarith [half.2]
  obtain ⟨sz,loc⟩:=located_address hf ⟨half.1.le,xu.le⟩ (by rw [fx];exact half.1.le) (by rwa [fx]) n
  rw [fx] at sz loc
  unfold height at high
  unfold maxDen at cap
  rw [pair_address half.1.le (by linarith [half.2] : x < 1)] at high cap
  cases p with
  | ofNat k=>
    have sep:=MinkowskiSeparation.Bisection.one_gap (p:=k) qp (oriented n _ sz) high
      ((le_max_left ..).trans cap) ((le_max_right ..).trans cap) loc
    change 1 ≤ 7*(q:ℝ)^2*|x-((k:ℤ):ℝ)/q|
    rw [Int.cast_natCast]
    push_cast at sep
    convert sep using 1 <;> ring
  | negSucc k=>
    have nz:((Int.negSucc k:ℤ):ℝ) ≤ -1:=by rw [Int.cast_negSucc];push_cast;linarith [Nat.cast_nonneg (α:=ℝ) k]
    have qr:1 ≤ (q:ℝ):=by exact_mod_cast qp
    have z:1 ≤ (q:ℝ)*(x-((Int.negSucc k:ℤ):ℝ)/q):=by
      rw [mul_sub,mul_comm (q:ℝ) (((Int.negSucc k:ℤ):ℝ)/q),div_mul_cancel₀ _ (by linarith : (q:ℝ)≠0)]
      linarith only [nz,mul_nonneg (by linarith : 0 ≤ (q:ℝ)) half.1.le]
    have a:=mul_le_mul_of_nonneg_left (le_abs_self (x-((Int.negSucc k:ℤ):ℝ)/q)) (by linarith : 0 ≤ (q:ℝ))
    have b:=mul_le_mul_of_nonneg_right (show (q:ℝ) ≤ 7*(q:ℝ)^2 by nlinarith [sq_nonneg ((q:ℝ)-1)]) (abs_nonneg (x-((Int.negSucc k:ℤ):ℝ)/q))
    exact z.trans (a.trans b)

#print axioms first_high_after_mix
#print axioms uniform_contact_separation
end MinkowskiSeparation.MixedGrowth.Chords
