import SignedDyadicFans
import DyadicWitnessPrefix
open private MinkowskiLocalSlopes.Mesh.Orbit.den_sum from DyadicFiber
open private MinkowskiSeparation.MixedGrowth.integer_gap from ExceptionalIntegerCriterion
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection Bisection.Fourfold

def birthResidualTest (n j:ℕ):Prop:=
  let N:=n+1;let J:=2*j+1;let Q:ℕ:=2^N
  j<2^n ∧ 5*Q<12*J ∧ 7*J<3*Q ∧
    (2*(N:ℤ)+4)*(den N J:ℤ)*|fanResidual N (2*j)|<(Q:ℤ)

instance (n j:ℕ):Decidable (birthResidualTest n j):=by unfold birthResidualTest;infer_instance

theorem residual_score (n i:ℕ):
    ((2:ℝ)^n*(den n (i+1):ℝ))*|((i+1:ℕ):ℝ)/2^n-point n (i+1)|=|(fanResidual n i:ℝ)|:=by
  have P:0<(2:ℝ)^n:=by positivity
  have D:0<(den n (i+1):ℝ):=by exact_mod_cast positive n (i+1)
  rw [←abs_of_pos (mul_pos P D),←abs_mul]
  congr 1
  unfold fanResidual point den;push_cast
  unfold den at D
  field_simp

theorem fan_of_birth_test {n j:ℕ} (w:birthResidualTest n j):dyadicFanTest (n+1) (2*j):=by
  obtain ⟨sz,lo,hi,gap⟩:=w
  exact small_residual_suffices sz ((Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))).pow_right _) lo hi
    (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using gap)

theorem birth_test_of_cubic {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {p q:ℕ}
    (pp:0<p) (pq:p<q) (cop:p.Coprime q) (win:f ((p:ℝ)/q)∈Ioo (5/12:ℝ) (3/7))
    (small:|f ((p:ℝ)/q)-(p:ℝ)/q|<1/(8*(q:ℝ)^3)):
    ∃ n j:ℕ,birthResidualTest n j:=by
  obtain ⟨n,j,sz,birth,denom⟩:=reduced_birth pp pq cop
  let N:=n+1
  let J:=2*j+1
  have level:N≤q:=by
    have orig:=MinkowskiLocalSlopes.Mesh.Orbit.den_sum n j sz
    have s:=denom
    rw [den_mid] at s
    change (vertex n j).2+(vertex n (j+1)).2=q at s
    dsimp only [N];omega
  have fit:J<2^N:=by dsimp only [J,N];rw [pow_succ];omega
  have val:= (mesh_value hf fit.le).2
  change f (point (n+1) (2*j+1))=_ at val
  rw [birth] at val
  rw [val] at win small
  have P:0<(2:ℝ)^N:=by positivity
  have Q:0<(q:ℝ):=by exact_mod_cast pp.trans pq
  have A:=(div_lt_div_iff₀ (by norm_num : (0:ℝ)<12) P).mp win.1
  have B:=(div_lt_div_iff₀ P (by norm_num : (0:ℝ)<7)).mp win.2
  rw [mul_comm (J:ℝ) 12] at A
  rw [mul_comm (J:ℝ) 7] at B
  have score:=residual_score N (2*j)
  rw [birth,denom] at score
  let e:=|((J:ℝ)/2^N)-(p:ℝ)/q|
  let v:ℤ:=fanResidual N (2*j)
  change (2^N*(q:ℝ))*e=|(v:ℝ)| at score
  change e<1/(8*(q:ℝ)^3) at small
  have coef:2*(N:ℝ)+4 ≤ 8*q:=by exact_mod_cast (show 2*N+4≤8*q by omega)
  have pos:0≤(q:ℝ)^2*e:=mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have cs:=(mul_le_mul_of_nonneg_right coef pos).trans_lt (show (8*(q:ℝ))*((q:ℝ)^2*e)<1 by
    linarith only [(lt_div_iff₀ (by positivity : (0:ℝ)<8*(q:ℝ)^3)).mp small])
  have result:(2*(N:ℝ)+4)*q*|(v:ℝ)|<(2:ℝ)^N:=by
    rw [←score];nlinarith only [mul_lt_mul_of_pos_left cs P]
  refine ⟨n,j,sz,by exact_mod_cast A,by exact_mod_cast B,?_⟩
  change (2*(N:ℤ)+4)*(den (n+1) (2*j+1):ℤ)*|v|<((2^N:ℕ):ℤ)
  rw [denom];exact_mod_cast result

theorem exceptional_iff_birth_residual {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    (∃ x∈Ioo (0:ℝ) (1/2),f x=x ∧ Liouville x) ↔ ∃ n j:ℕ,birthResidualTest n j:=by
  constructor
  · rintro ⟨x,h,fx,li⟩
    obtain ⟨p,q,pp,pq,cop,win,sm,err⟩:=nearby_code_of_liouville hf h fx li
    have Q:0<(q:ℝ):=by exact_mod_cast pp.trans pq
    have lo:5*(q:ℝ)<12*p:=by simpa only [mul_comm (p:ℝ) 12] using
      (div_lt_div_iff₀ (by norm_num : (0:ℝ)<12) Q).mp win.1
    have hi:7*(p:ℝ)<3*q:=by simpa only [mul_comm (p:ℝ) 7] using
      (div_lt_div_iff₀ Q (by norm_num : (0:ℝ)<7)).mp win.2
    have l:5*q<12*p:=by exact_mod_cast lo
    have r:7*p<3*q:=by exact_mod_cast hi
    have q8:8≤q:=by omega
    have cub:(512:ℝ)≤(q:ℝ)^3:=by
      simpa only [show (8:ℝ)^3=512 by norm_num] using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤8) (by exact_mod_cast q8 : (8:ℝ)≤q) 3
    obtain ⟨L,U⟩:=Bisection.mem_cell.mp (lower_seed hf h fx)
    norm_num [CenterGrowth.Located] at L U
    have E:=abs_lt.mp (err.trans_le (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2000) (by linarith only [cub])))
    have S:=abs_lt.mp (sm.trans_le (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2000) (by linarith only [cub])))
    exact birth_test_of_cubic hf pp pq cop ⟨by linarith only [L,E.2,S.1],by linarith only [U,E.1,S.2]⟩ sm
  · rintro ⟨n,j,w⟩;exact (exceptional_iff_fan hf).mpr ⟨n+1,2*j,fan_of_birth_test w⟩
#print axioms residual_score
#print axioms birth_test_of_cubic
#print axioms exceptional_iff_birth_residual
end MinkowskiSeparation.MixedGrowth

