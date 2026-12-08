import BoundedFareyCover
import RationalGapExponent5716233
import ReversedEndpointDepth
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem seed_half_gap_of {T:ℕ} {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {p q:ℕ}
    (sep:∀ a b:ℕ,0<a → a<b → a.Coprime b → 19<b → b≤T → 1/(2*(b:ℝ)^2) < |f ((a:ℝ)/b)-(a:ℝ)/b|)
    (qp:4096≤q) (bound:q≤T) (seed:(p:ℝ)/q∈Icc (5/12:ℝ) (3/7)):
    1/(2*(q:ℝ)^2) < |f ((p:ℝ)/q)-(p:ℝ)/q| := by
  let g:=p.gcd q
  let a:=p/g
  let b:=q/g
  have qp':0<q:=by omega
  have gp:0<g:=Nat.gcd_pos_of_pos_right p qp'
  have pe:a*g=p:=Nat.div_mul_cancel (Nat.gcd_dvd_left p q)
  have qe:b*g=q:=Nat.div_mul_cancel (Nat.gcd_dvd_right p q)
  have bp:0<b:=by
    apply Nat.pos_of_ne_zero
    intro hb
    exact qp'.ne' (qe.symm.trans (by rw [hb,zero_mul]))
  have bq:b≤q:=qe ▸ Nat.le_mul_of_pos_right b gp
  have same:(p:ℝ)/q=(a:ℝ)/b:=by
    rw [←pe,←qe];push_cast
    have G:0<(g:ℝ):=by exact_mod_cast gp
    have B:0<(b:ℝ):=by exact_mod_cast bp
    field_simp
  rw [same] at seed ⊢
  have B:0<(b:ℝ):=by exact_mod_cast bp
  have z:0<(a:ℝ)/b:=by linarith only [seed.1]
  have one:(a:ℝ)/b<1:=by linarith only [seed.2]
  have ap:0<a:=by exact_mod_cast (div_pos_iff_of_pos_right B).mp z
  have ab:a<b:=by exact_mod_cast (div_lt_one B).mp one
  by_cases large : 19 < b
  · have gap:=sep a b ap ab (Nat.coprime_div_gcd_div_gcd gp) large (bq.trans bound)
    apply lt_of_le_of_lt _ gap
    apply one_div_le_one_div_of_le (by positivity)
    have le:(b:ℝ)≤q:=by exact_mod_cast bq
    gcongr
  have neq:f ((a:ℝ)/b)≠(a:ℝ)/b:=by
    intro eq
    have bad:=Orbit.left_irrational hf ⟨z,by linarith only [seed.2]⟩ eq
    exact bad ⟨(a:ℚ)/b,by push_cast;rfl⟩
  have fval:=Orbit.question_eq hf a b bp ab.le
  rw [fval] at neq ⊢
  change (↑(Orbit.question a b).1:ℝ)/2^(Orbit.question a b).2≠_ at neq
  have space:=rational_dyadic_spacing bp neq
  apply lt_of_lt_of_le _ space
  apply one_div_lt_one_div_of_lt (by positivity)
  have n: (Orbit.question a b).2≤19:=(MinkowskiSeparation.Strong.depth_le a b).trans (by omega)
  have e:(2:ℝ)^(Orbit.question a b).2≤2^19:=pow_le_pow_right₀ (by norm_num) n
  have bc:(b:ℝ)≤19:=by exact_mod_cast (show b≤19 by omega)
  have qc:(4096:ℝ)≤q:=by exact_mod_cast qp
  calc
    (b:ℝ)*2^(Orbit.question a b).2≤19*2^19:=mul_le_mul bc e (by positivity) (by norm_num)
    _ < 2*(4096:ℝ)^2:=by norm_num
    _ ≤ 2*(q:ℝ)^2:=by gcongr

theorem seed_half_gap {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {p q:ℕ}
    (qp:4096≤q) (bound:q≤2^5716233) (seed:(p:ℝ)/q∈Icc (5/12:ℝ) (3/7)):
    1/(2*(q:ℝ)^2) < |f ((p:ℝ)/q)-(p:ℝ)/q| :=
  seed_half_gap_of hf (fun _ _ => MinkowskiSeparation.Jump.global5716233 hf) qp bound seed

theorem forbidden_of_gap {f:ℝ→ℝ} {x:ℝ} {p q:ℕ} (qp:0<q)
    (error_:(q:ℝ)^2*|x-(p:ℝ)/q|≤1/2)
    (gap:1/(2*(q:ℝ)^2) < |f ((p:ℝ)/q)-(p:ℝ)/q|):x∈forbiddenInterval f p q:=by
  have Q:0<(q:ℝ):=by exact_mod_cast qp
  have two:0<2*(q:ℝ)^2:=by positivity
  have close:|x-(p:ℝ)/q|≤1/(2*(q:ℝ)^2):=(le_div_iff₀ two).mpr (by linarith only [error_])
  have tighter:=close.trans_lt gap
  have radi:1/(2*(q:ℝ)^2)<1/(q:ℝ)^2:=by
    apply one_div_lt_one_div_of_lt (by positivity)
    linarith only [sq_pos_of_pos Q]
  have endpoints:=abs_lt.mp (close.trans_lt radi)
  refine ⟨⟨by linarith only [endpoints.1],by linarith only [endpoints.2]⟩,?_⟩
  split <;> rename_i h
  · rw [abs_of_pos (sub_pos.mpr h)] at tighter
    exact show x < _ by linarith only [(abs_lt.mp tighter).2]
  split <;> rename_i h'
  · rw [abs_of_neg (sub_neg.mpr h')] at tighter
    exact show _ < x by linarith only [(abs_lt.mp tighter).1]
  · trivial

theorem explicit_seed_cover {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (Q:ℕ)
    (limit:8*(max Q 4096+1)^2+max Q 4096+12≤2^5716233):rationalCoverAt f Q:=by
  intro x hx
  obtain ⟨p,q,lo,hi,seed,near⟩:=seed_band_approx (max Q 4096) hx
  have big:4096≤q:=(le_max_right Q _).trans lo.le
  have pos:0<q:=lt_of_lt_of_le (by decide : 0<4096) big
  have qr:0<(q:ℝ):=by exact_mod_cast pos
  have fit:p≤q:=by exact_mod_cast (div_le_one qr).mp (seed.2.trans (by norm_num))
  exact ⟨p,q,(le_max_left Q _).trans_lt lo,fit,forbidden_of_gap pos near (seed_half_gap hf big (hi.trans limit) seed)⟩

#print axioms seed_half_gap
#print axioms forbidden_of_gap
#print axioms explicit_seed_cover
end MinkowskiSeparation.MixedGrowth.Chords

