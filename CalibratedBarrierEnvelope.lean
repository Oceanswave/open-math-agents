import BarrierEnvelope
import DyadicOrbitLadders
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

private theorem chart_value {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n j p q:ℕ}
    (fit:j<2^n) (V:(Ladders.fastBox n j).a=p ∧ (Ladders.fastBox n j).b=q) :
    f ((p:ℝ)/q)=(j:ℝ)/2^n:=by
  rw [Ladders.fast_box_mesh fit] at V
  have h:point n j=(p:ℝ)/q:=by
    change ((mesh n j).a:ℝ)/(mesh n j).b=_
    rw [V.1,V.2]
  exact h ▸ (mesh_value hf fit.le).2

theorem probe_value {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) :
    f (1568319/9180239)=2234491372561/70368744177664 := by
  have e:=chart_value (p:=1568319) (q:=9180239) (n:=46) (j:=2234491372561) hf (by decide) (by decide +kernel)
  norm_num at e
  exact e

set_option maxRecDepth 10000 in
private theorem envelope_a:envelopeTree 242 1967 1505522406333 1000000000000 92 root=true:=by decide +kernel
set_option maxRecDepth 10000 in
private theorem envelope_b:envelopeTree 49 400 1522213039882 1000000000000 92 root=true:=by decide +kernel

theorem calibrated_envelopes {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (x:ℝ) (unit:x∈Icc (0:ℝ) 1):
    x ≤ 242/1967+(1505522406333/1000000000000)*f x ∧
    x ≤ 49/400+(1522213039882/1000000000000)*f x := by
  exact ⟨global_envelope hf (by decide) (by decide) envelope_a unit,
         global_envelope hf (by decide) (by decide) envelope_b unit⟩

theorem nine_of_calibrated_mass {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n k p q:ℕ}
    (sz:k<2^n) (center:point (n+1) (2*k+1)=(p:ℝ)/q) (denom:den (n+1) (2*k+1)=q)
    (large:12<q) (win:(p:ℝ)/q∈Ioo (5/12:ℝ) (3/7))
    (hit:((q:ℝ)^2*|f ((p:ℝ)/q)-(p:ℝ)/q|≤242/1967 ∧ (q:ℝ)^2/2^(n+1)≤1505522406331/1000000000000) ∨
         ((q:ℝ)^2*|f ((p:ℝ)/q)-(p:ℝ)/q|≤49/400 ∧ (q:ℝ)^2/2^(n+1)≤1522213039880/1000000000000)) :
    ∃S:Finset ℝ,S.card=9 ∧ ∀t∈S,t∈Icc (0:ℝ) 1 ∧ f t=t := by
  obtain ⟨room,ld,rd⟩:=birth_neighbors sz denom
  apply nine_of_barrier (v:=1568319/9180239) hf room center denom ld rd large win (by norm_num) (by norm_num)
  rw [probe_value hf]
  rcases hit with ⟨small,m⟩|⟨small,m⟩ <;> linarith only [small,m]

#print axioms calibrated_envelopes
#print axioms nine_of_calibrated_mass
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
