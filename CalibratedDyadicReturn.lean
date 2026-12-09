import EndpointDisplacementLaw
import ConfinedFrontier32000000
import ExpandedDyadicCensus
import DyadicSevenDigitReturn
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem endpoint_modulus {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ}
    (fit:i+2≤2^n) (ld:den n i ≤ den n (i+1)) (rd:den n (i+2) ≤ den n (i+1))
    (x:ℝ) {v:ℝ} (close:(den n (i+1):ℝ)^2*|x-point n (i+1)|<v) (hi:v≤1) :
    (2:ℝ)^n*|f x-f (point n (i+1))|<f v := by
  let q:ℝ:=den n (i+1)
  let t:=q^2*|x-point n (i+1)|
  let d:ℝ:=if point n (i+1)≤x then den n (i+2) else den n i
  have qp:0<q:=by dsimp only [q,den];exact_mod_cast positive n (i+1)
  have dp:0≤d:=by dsimp only [d];split <;> positivity
  have dq:d≤q:=by dsimp only [d,q];split <;> first | exact_mod_cast rd | exact_mod_cast ld
  have tp:0≤t:=by dsimp [t];positivity
  have tv:t<v:=close
  have E:=endpoint_displacement_exact hf fit ld rd x (tv.le.trans hi)
  change (2:ℝ)^n*|f x-f (point n (i+1))|=f (t/(1-t*d/q+t)) at E
  have td:t*d/q≤t:=(div_le_iff₀ qp).mpr (mul_le_mul_of_nonneg_left dq tp)
  have one:1≤1-t*d/q+t:=by linarith only [td]
  have pos:0<1-t*d/q+t:=zero_lt_one.trans_le one
  have tail:t/(1-t*d/q+t)≤t:=(div_le_iff₀ pos).mpr (by nlinarith only [mul_le_mul_of_nonneg_left one tp])
  rw [E]
  exact LevelTest.mono_strict hf ⟨div_nonneg tp pos.le,tail.trans (tv.le.trans hi)⟩ ⟨tp.trans tv.le,hi⟩ (tail.trans_lt tv)

namespace Chords.BirthFan
private theorem threshold_value {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) :
    f (242/1967)=261057/33554432 := by
  have e:vertex 25 261057=(242,1967):=by decide +kernel
  have h:point 25 261057=(242/1967:ℝ):=by unfold point;rw [e];norm_num
  have value:=(mesh_value hf (by decide : 261057≤2^25)).2
  rw [h] at value
  norm_num at value
  exact value

theorem calibrated_return {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    (extra:¬(type_of% @OMA.S_oeis_a048820.main)) :
    ∃p q j n:ℕ,2^18293230<q ∧ p.Coprime q ∧ (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7) ∧
      1967*(q:ℝ)^2*|f ((p:ℝ)/q)-(p:ℝ)/q|<242 ∧ j%2=1 ∧ 22865466<n ∧
      (j:ℝ)/2^n∈Ioo (5/12:ℝ) (3/7) ∧ f ((p:ℝ)/q)=(j:ℝ)/2^n ∧
      CenterGrowth.normalizedStep f n j < 261057/33554432 := by
  obtain ⟨p,q,huge,cop,win,small⟩:=confined_frontier_witness hf extra
  have four:2^2≤2^18293230:=Nat.pow_le_pow_right (by decide) (by decide)
  have qp:0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
  have pp:0<p:=by exact_mod_cast (div_pos_iff_of_pos_right qp).mp ((by norm_num : (0:ℝ)<5/12).trans win.1)
  have pq:p<q:=by exact_mod_cast (div_lt_one qp).mp (win.2.trans (by norm_num))
  obtain ⟨n,k,sz,birth,de⟩:=reduced_birth pp pq cop
  obtain ⟨room,ld,rd⟩:=birth_neighbors sz de
  let N:=n+1
  let j:=2*k+1
  let x:ℝ:=(p:ℝ)/q
  let y:ℝ:=(j:ℝ)/2^N
  have fit:j<2^N:=by dsimp only [j,N];rw [pow_succ];omega
  have mid:point N j=x:=birth
  have value:f x=y:=mid ▸ (mesh_value hf fit.le).2
  have around:y∈Ioo (5/12:ℝ) (3/7):=value ▸ image_inside_seed (by omega) win (by linarith only [small])
  have bound:(den N j:ℝ)^2*|y-point N j|<242/1967:=by
    rw [mid,de,←value];change (q:ℝ)^2*|f ((p:ℝ)/q)-(p:ℝ)/q|<_ ;linarith only [small]
  have g:=endpoint_modulus hf room (de ▸ ld) (de ▸ rd) y bound (by norm_num)
  rw [show point (n+1) (2*k+1)=x from mid,value,threshold_value hf] at g
  have step:CenterGrowth.normalizedStep f N j < 261057/33554432:=g
  have odd:j%2=1:=by dsimp [j];omega
  have deep:22865466<N:=by
    by_contra! earlier
    have e:=(CenterGrowth.expanded_step_census hf odd earlier around).2.1
    linarith only [step,e]
  exact ⟨p,q,j,N,huge,cop,win,small,odd,deep,around,value,step⟩

#print axioms endpoint_modulus
#print axioms calibrated_return
end Chords.BirthFan
end MinkowskiSeparation.MixedGrowth
