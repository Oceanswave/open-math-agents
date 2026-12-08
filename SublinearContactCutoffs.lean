import GrowingTraceParents
import LongRunCutoff
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket OMA.S_oeis_a048820
noncomputable section

theorem eventual_small_increment {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (c:InteriorPeak f x):
    ∃I N:ℕ,∀i ≥ I,∀T ≥ N,stageLegal x i T →
      ∃S, T ≤ S ∧ 1000*(S-T) ≤ retainedLength (stage i) ∧ stageLegal x (i+1) S:=by
  obtain ⟨B₀,lb⟩:=eventual_rate_lower hf c
  let B:=max 7 B₀
  have lower (i:ℕ) (fit:B ≤ (stage i).length):1/((stage i).length:ℝ)^70 ≤ newMagnitude (stage i):=
    lb i ((Nat.le_max_right _ _).trans fit)
  let D:=1+(logDet (stage 0)+9/128)
  have dp:0<D:=by
    have h:=initial_determinant;dsimp [D];linarith only [h]
  obtain ⟨B₁,short⟩:=small_context_for_polynomial 4900 (D^70) (pow_pos dp 70)
  obtain ⟨I,both⟩:=both_parents_grow (max B B₁)
  obtain ⟨N,fast⟩:=stage_fast_cutoff hf c
  refine ⟨I,N,?_⟩
  intro i large T late legal
  let v:=stage i
  let a:=min v.m v.n
  have len:max B B₁ ≤ a:=both i large
  have b1:B₁ ≤ a:=(Nat.le_max_right _ _).trans len
  have bi:B ≤ a:=(Nat.le_max_left _ _).trans len
  obtain ⟨j,cost,gap⟩:=short a b1
  have ling:(v.length:ℝ) ≤ D*(a:ℝ)^70:=polynomial_parent_lengths (Nat.le_max_left _ _) lower i bi
  have apos:0<(a:ℝ):=by exact_mod_cast (by dsimp [B] at bi;omega : 0<a)
  have alen:a ≤ v.length:=(Nat.min_le_left _ _).trans (Nat.le_add_right _ _)
  have lengthpos:0<(v.length:ℝ):=by exact_mod_cast (by dsimp [B] at bi;omega : 0<v.length)
  have pl:=pow_le_pow_left₀ lengthpos.le ling 70
  rw [mul_pow,←pow_mul] at pl
  have high:2/(4:ℝ)^j < newMagnitude v:=gap.trans_le ((one_div_le_one_div_of_le (pow_pos lengthpos 70) pl).trans (lower i (bi.trans alen)))
  let g:=6*(j+1)+1
  change 1000*g ≤ a at cost
  have minret:a ≤ retainedLength v:=by unfold retainedLength;split <;> first | exact Nat.min_le_left .. | exact Nat.min_le_right ..
  have minupd:a ≤ updatedLength v:=by unfold updatedLength;split <;> first | exact Nat.min_le_left .. | exact Nat.min_le_right ..
  have fit:g<updatedLength v:=by
    have gp:0<g:=by dsimp [g];omega
    omega
  have hit:=fast i T j late legal fit high
  refine ⟨T+g,by omega,?_,?_⟩
  · rw [Nat.add_sub_cancel_left];exact cost.trans minret
  · change stageLegal x (i+1) (T+6*(j+1)+1) at hit
    rwa [show T+g=T+6*(j+1)+1 by dsimp [g];omega]

theorem no_interior_fixed_peak {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}:
    ¬InteriorPeak f x:=by
  intro c
  obtain ⟨I,N,advance⟩:=eventual_small_increment hf c
  obtain ⟨C,need⟩:=necessary_cutoff_growth hf c
  obtain ⟨_,all_⟩:=polynomial_stage_cutoff hf c
  obtain ⟨T₀,_,start⟩:=all_ I
  let T:=max T₀ N
  have initial:stageLegal x I T:=stage_legal_later (Nat.le_max_left _ _) start
  have trace (k:ℕ):∃S, N ≤ S ∧ 1000*S ≤ 1000*T+(stage (I+k)).length ∧ stageLegal x (I+k) S:=by
    induction k with
    | zero=>exact ⟨T,Nat.le_max_right _ _,Nat.le_add_right _ _,initial⟩
    | succ k ih=>
      obtain ⟨S,late,bound,legal⟩:=ih
      obtain ⟨R,after_,cost,new_⟩:=advance (I+k) (by omega) S late legal
      have gain:=(next_retained_sum (stage (I+k))).1
      change (stage (I+(k+1))).length=(stage (I+k)).length+retainedLength (stage (I+k)) at gain
      refine ⟨R,by omega,?_,new_⟩
      omega
  let k:=1000*(T+C+3)
  obtain ⟨S,_,cap,legal⟩:=trace k
  have demand:=need S _ legal
  have len:=stage_height (I+k)
  change (stage (I+k)).length ≤ 400*(S+C+3) at demand
  have id:k=1000*(T+C+3):=rfl
  omega

#print axioms eventual_rate_lower
#print axioms eventual_small_increment
#print axioms no_interior_fixed_peak
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

