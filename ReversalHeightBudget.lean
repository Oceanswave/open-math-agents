import ThinReversalExceptional
import QuadraticBirthWitness
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh Bisection Bisection.Fourfold CenterGrowth

theorem mesh_error_of_ordinary {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    (none:¬∃ x∈Ioo (0:ℝ) (1/2),f x=x ∧ Liouville x)
    (n i:ℕ) (fit:i≤2^n) (inside:f (point n i)∈Ioo (5/12:ℝ) (3/7)):
    1 ≤ (2*(n:ℝ)+4)*(den n i:ℝ)^2*|f (point n i)-point n i| := by
  induction n generalizing i with
  | zero =>
    norm_num at fit
    interval_cases i <;> norm_num [point,vertex,hf.2.1,hf.2.2.1] at inside
  | succ n ih =>
    rcases Nat.mod_two_eq_zero_or_one i with l|r
    · obtain ⟨k,rfl⟩ : ∃ k, i=2*k := ⟨i/2,by omega⟩
      have pe : point (n+1) (2*k)=point n k := by unfold point;rw [even_vertex]
      rw [pe] at inside ⊢
      rw [den_even]
      have pre:=ih k (by rw [pow_succ] at fit;omega) inside
      have z:0 ≤ (den n k:ℝ)^2*|f (point n k)-point n k|:=by positivity
      push_cast
      linarith only [pre,z]
    · obtain ⟨k,rfl⟩ : ∃ k, i=2*k+1 := ⟨i/2,by omega⟩
      let N:=n+1
      let J:=2*k+1
      let P:ℝ:=2^N
      have pp : 0<P := by dsimp[P];positivity
      have eq : f (point N J)=(J:ℝ)/P := (mesh_value hf fit).2
      change f (point N J)∈Ioo (5/12:ℝ) (3/7) at inside
      rw [eq] at inside
      have lp := (div_lt_div_iff₀ (by norm_num : (0:ℝ)<12) pp).mp inside.1
      have rp := (div_lt_div_iff₀ pp (by norm_num : (0:ℝ)<7)).mp inside.2
      have low : 5*2^N < 12*J := by dsimp [P] at lp;rw [mul_comm (J:ℝ) 12] at lp;exact_mod_cast lp
      have high : 7*J < 3*2^N := by dsimp [P] at rp;rw [mul_comm (J:ℝ) 7] at rp;exact_mod_cast rp
      have nk:k<2^n := by rw [pow_succ] at fit;omega
      have score := residual_score N (2*k)
      by_contra! small
      change (2*(N:ℝ)+4)*(den N J:ℝ)^2*|f (point N J)-point N J| < 1 at small
      rw [eq] at small
      apply none ((exceptional_iff_birth_residual hf).mpr ⟨n,k,nk,low,high,?_⟩)
      have sc : P*(den N J:ℝ)*|(J:ℝ)/P-point N J|=|(fanResidual N (2*k):ℝ)| := score
      have sr : (2*(N:ℝ)+4)*(den N J:ℝ)*|(fanResidual N (2*k):ℝ)| < P := by
        rw [←sc]
        linarith only [mul_lt_mul_of_pos_left small pp]
      have castAbs : ((|fanResidual N (2*k)|:ℤ):ℝ)=|(fanResidual N (2*k):ℝ)| := by norm_cast
      rw [←castAbs] at sr
      dsimp [P] at sr
      exact_mod_cast sr

theorem height_reversal_budget {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    (none:¬∃ x∈Ioo (0:ℝ) (1/2),f x=x ∧ Liouville x)
    {n i:ℕ} (rev:reversedEdge n i):
    let b:ℝ:=den n i
    let d:ℝ:=den n (i+1)
    let H:ℝ:=2*n+4
    1/(H*b^2) + 1/(2:ℝ)^n + 1/(H*d^2) ≤ 1/(b*d) := by
  obtain ⟨fit,lo,hi,up,dn⟩:=rev
  obtain ⟨l,r,pos,neg⟩:=(vertex_comparison hf n i (i+1) fit.le (by omega)).mp ⟨lo,hi,up,dn⟩
  have dyad:f (point n (i+1))-f (point n i)=1/(2:ℝ)^n:=by
    rw [(mesh_value hf (by omega : i+1≤2^n)).2,(mesh_value hf fit.le).2];push_cast;ring
  have mono:f (point n i) < f (point n (i+1)) := by linarith only [dyad,show 0<1/(2:ℝ)^n by positivity]
  have A:=mesh_error_of_ordinary hf none n i fit.le ⟨l.trans pos,mono.trans (neg.trans r)⟩
  have B:=mesh_error_of_ordinary hf none n (i+1) (by omega) ⟨(l.trans pos).trans mono,neg.trans r⟩
  rw [abs_of_pos (sub_pos.mpr pos)] at A
  rw [abs_of_neg (sub_neg.mpr neg)] at B
  have dp (k:ℕ):0 < (den n k:ℝ) := by exact_mod_cast positive n k
  have pos_ (k:ℕ):0 < (2*(n:ℝ)+4)*(den n k:ℝ)^2 := mul_pos (by positivity) (sq_pos_of_pos (dp k))
  have L:1/((2*(n:ℝ)+4)*(den n i:ℝ)^2)≤f (point n i)-point n i :=
    (div_le_iff₀ (pos_ i)).mpr (by linarith only [A])
  have R:1/((2*(n:ℝ)+4)*(den n (i+1):ℝ)^2)≤point n (i+1)-f (point n (i+1)) :=
    (div_le_iff₀ (pos_ (i+1))).mpr (by linarith only [B])
  have w:=width n i fit
  change point n (i+1)-point n i=1/((den n i:ℝ)*(den n (i+1):ℝ)) at w
  linarith only [L,R,w,dyad]
#print axioms mesh_error_of_ordinary
#print axioms height_reversal_budget
end MinkowskiSeparation.MixedGrowth.Chords

