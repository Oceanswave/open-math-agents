import FareyRefinementTraces
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Christoffel MinkowskiSeparation.Jump MinkowskiSeparation.ReturnGap Set
open OMA.S_oeis_a048820

theorem Refinement.band {a b:ℤ} {m n:ℕ} (v:Refinement a m b n):
    5*a ≤ m ∧ (m:ℤ) ≤ 6*a ∧ 5*b ≤ n ∧ (n:ℤ) ≤ 6*b:=by
  induction v with
  | initial=>decide
  | lower _ ih=>push_cast;omega
  | upper _ ih=>push_cast;omega

theorem refinement_contact_isolation_interior {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (c:InteriorPeak f x):
    ∃C:ℕ,∀(T:ℕ) {α:ℝ} (v:FareyBracket α),Refinement v.a v.m v.b v.n → Irrational α →
    shortCounts α (zeroPrefix (fun j=>bit x (T+j))) (v.m+v.n) →
    let L:=v.m+v.n;let k:=v.a+v.b;let τ:=(christoffelTrace k L).toNat
    ∃(H:ℕ→ℤ) (b s:ℕ),Walk k L H ∧
      (∀p t:ℕ,t  <  L → profile k L (H p) t=subcounts (zeroPrefix (fun j=>bit x (T+j))) p t) ∧
      let A:=visits H k v.m v.n b
      let tag:=if τ^2 < 2^L then k-1 else k
      b < L ∧ (∀i,central k (H (A i))) ∧ StrictMono A ∧
      (∀i j,A i < j → j < A (i+1) → ¬central k (H j)) ∧
      T+A s < 2*T+18*L+C ∧ H (A s) ≠ tag ∧ ∀i ≥ s,¬(H (A i)=tag ∧ H (A (i+1))=tag):=by
  obtain ⟨C,all_⟩:=directed_return_isolation_interior hf c
  refine ⟨C,?_⟩
  intro T α v ref irr legal L k τ
  have h:=ref.invariants
  obtain ⟨a5,_,_,b6⟩:=ref.band
  have a':5*(v.a:ℝ) ≤ v.m:=by exact_mod_cast a5
  have b':(v.n:ℝ) ≤ 6*v.b:=by exact_mod_cast b6
  have mp:0 < (v.m:ℝ):=by exact_mod_cast v.mp
  have np:0 < (v.n:ℝ):=by exact_mod_cast v.np
  have lo:1 ≤ 6*α:=by
    apply (le_of_mul_le_mul_left (a:=(v.n:ℝ)) _ np)
    nlinarith only [v.down,b']
  have hi:6*α ≤ 5:=by
    apply (le_of_mul_le_mul_left (a:=(v.m:ℝ)) _ mp)
    nlinarith only [v.up,a',mp]
  have tz:0 ≤ christoffelTrace k L:=(show 0 ≤ christoffelTrace v.a v.m by have:=h.x4;omega).trans ((max_le_iff.mp h.zmax).1)
  have cast_:(τ:ℤ)=christoffelTrace k L:=Int.toNat_of_nonneg tz
  have parity:τ%2=1-L%2:=by
    have par:=h.zp
    have len:((L:ℕ):ℤ)=(v.m:ℤ)+v.n:=by push_cast [L];rfl
    change christoffelTrace k L%2=1-((v.m:ℤ)+v.n)%2 at par
    rw [←cast_,←len] at par
    omega
  apply all_ T v τ irr legal
  · have:=h.anum;have:=h.bnum;omega
  · dsimp [k,L];push_cast;have:=h.aban;have:=h.bban;omega
  · have:=h.mp;omega
  · have:=h.mp;have:=h.np;omega
  · exact lo
  · exact hi
  · exact h.x4
  · exact h.y4
  · exact cast_.symm
  · rw [cast_];exact h.fricke
  · rw [cast_];exact h.zmax
  · exact parity

theorem refinement_contact_isolation {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (peak:IsLocalMax (fun y=>f y-y) x):
    ∃C:ℕ,∀(T:ℕ) {α:ℝ} (v:FareyBracket α),Refinement v.a v.m v.b v.n → Irrational α →
    shortCounts α (zeroPrefix (fun j=>bit x (T+j))) (v.m+v.n) →
    let L:=v.m+v.n;let k:=v.a+v.b;let τ:=(christoffelTrace k L).toNat
    ∃(H:ℕ→ℤ) (b s:ℕ),Walk k L H ∧
      (∀p t:ℕ,t  <  L → profile k L (H p) t=subcounts (zeroPrefix (fun j=>bit x (T+j))) p t) ∧
      let A:=visits H k v.m v.n b
      let tag:=if τ^2 < 2^L then k-1 else k
      b < L ∧ (∀i,central k (H (A i))) ∧ StrictMono A ∧
      (∀i j,A i < j → j < A (i+1) → ¬central k (H j)) ∧
      T+A s < 2*T+18*L+C ∧ H (A s) ≠ tag ∧ ∀i ≥ s,¬(H (A i)=tag ∧ H (A (i+1))=tag):=
  refinement_contact_isolation_interior hf (lower_peak hf half fx peak)

#print axioms balanced_context_floor
#print axioms common_fixed_past
#print axioms reference_loop_sign
#print axioms distorted_loop_secant
#print axioms fixed_mixed_visit_order
#print axioms directed_return_isolation
#print axioms Refinement.invariants
#print axioms refinement_contact_isolation
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

