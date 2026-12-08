import FixedMixedVisitOrder
import InteriorPeakData
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Christoffel MinkowskiSeparation.Jump MinkowskiSeparation.Swaps.Distortion MinkowskiSeparation.ReturnGap Set
open MinkowskiLocalSlopes.Mesh Swap OMA.S_oeis_a048820
noncomputable section

theorem cross_visit {A:ℕ→ℕ} (inc:StrictMono A) {L:ℕ} (step:∀i,A (i+1)  <  A i+L) (K:ℕ) (start:A 0 ≤ K) (pos:0  <  L):
    ∃r,K ≤ A r ∧ A r < K+L:=by
  have grows (i:ℕ):i ≤ A i:=by
    induction i with
    | zero=>omega
    | succ i ih=>exact Nat.succ_le_of_lt (ih.trans_lt (inc (Nat.lt_succ_self i)))
  have reaches:∃i,K ≤ A i:=⟨K,grows K⟩
  let r:=Nat.find reaches
  have hit:K ≤ A r:=Nat.find_spec reaches
  refine ⟨r,hit,?_⟩
  cases eq:r with
  | zero=>omega
  | succ j=>
    have a:j < r:=by omega
    have before:=Nat.find_min reaches a
    have after_:=step j
    omega

theorem directed_return_isolation_interior {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (c:InteriorPeak f x):
    ∃C:ℕ,∀(T:ℕ) {α:ℝ} (v:FareyBracket α) (τ:ℕ),Irrational α →
    shortCounts α (zeroPrefix (fun j=>bit x (T+j))) (v.m+v.n) →
    let L:=v.m+v.n;let k:=v.a+v.b
    let X:=trace (matrixWord (word v.a v.m));let Y:=trace (matrixWord (word v.b v.n))
    0  <  k → k  <  (L:ℤ) → 2 ≤ v.m → 6  <  L → 1 ≤ 6*α → 6*α ≤ 5 →
    4 ≤ X → 4 ≤ Y → trace (matrixWord (word k L))=τ → FrickeFive X Y τ → max X Y ≤ τ → τ%2=1-L%2 →
    ∃(H:ℕ→ℤ) (b s:ℕ),Walk k L H ∧
      (∀p t:ℕ,t  <  L → profile k L (H p) t=subcounts (zeroPrefix (fun j=>bit x (T+j))) p t) ∧
      let A:=visits H k v.m v.n b
      let tag:=if τ^2 < 2^L then k-1 else k
      b < L ∧ (∀i,central k (H (A i))) ∧ StrictMono A ∧
      (∀i j,A i < j → j < A (i+1) → ¬central k (H j)) ∧
      T+A s < 2*T+18*L+C ∧ H (A s) ≠ tag ∧ ∀i ≥ s,¬(H (A i)=tag ∧ H (A (i+1))=tag):=by
  obtain ⟨N,orders⟩:=fixed_mixed_visit_order hf c.unit c.fixed c.nd c.peak
  obtain ⟨C,limits⟩:=c.return_cutoff hf
  refine ⟨2*N+C+36,?_⟩
  intro T α v τ irr legal L k X Y kp kl mh long lo hi x4 y4 trace_ fr grows parity
  obtain ⟨H,walk,read_,budget⟩:=limits T α v irr legal
  have len:(L:ℤ)=(v.m:ℤ)+v.n:=by push_cast [L];rfl
  have det:k*(v.m:ℤ)+1=v.a*(L:ℤ):=by rw [len];dsimp[k];linear_combination -v.det
  obtain ⟨b,bl,entry⟩:=first_visit kp kl det walk 0
  simp only [Nat.zero_add] at entry
  have fit:b < L:=by exact_mod_cast bl
  let A:=visits H k v.m v.n b
  obtain ⟨hits,inc,between⟩:=visit_schedule kp kl v.mp v.np len det walk b entry
  let upper:=fun i=>decide (H (A i)=k)
  let U:=matrixWord (profileWord k L k v.m)
  let D:=matrixWord (profileWord k L (k-1) v.n)
  have tiles:ReturnTiles (fun t=>bit x (T+t)) A upper v.m v.n U D:=schedule_tiles v.mp v.np read_ hits
  obtain ⟨uTrace,dTrace,mixTrace,_⟩:=loop_trace_identities v kp kl mh
  have uX:trace U=X:=uTrace
  have dY:trace D=Y:=dTrace
  have joint:JointTrace U D τ L:=⟨mixTrace.trans trace_,uX ▸ dY ▸ fr,uX ▸ dY ▸ grows,by omega,parity⟩
  have up4:4 ≤ trace U:=uX ▸ x4
  have dn4:4 ≤ trace D:=dY ▸ y4
  have mx:0 < v.m:=v.mp
  have nx:0 < v.n:=v.np
  have small (i:ℕ):A (i+1) < A i+L:=by rw [tiles.step];dsimp [L];split <;>omega
  have a0:A 0=b:=rfl
  obtain ⟨r,late,soon⟩:=cross_visit (A:=A) inc small (N+b+6*(L+3)) (by omega) (by omega)
  change N+b+6*(L+3) ≤ A r at late
  change A r < N+b+6*(L+3)+L at soon
  let E:=fun i=>A (r+i)
  let tag:=if τ^2 < 2^L then k-1 else k
  let q:=if τ^2 < 2^L then v.n else v.m
  have qp:0 < q:=by dsimp[q];split <;>omega
  have ql:q < L:=by dsimp[q,L];split <;>omega
  have step (i:ℕ) (tagged:H (E i)=tag):E (i+1)=E i+q:=by
    change A ((r+i)+1)=A (r+i)+q
    rw [tiles.step];change H (A (r+i))=tag at tagged
    by_cases cut:τ^2 < 2^L
    · simp [q,tag,cut] at tagged ⊢
      simp [upper,show H (A (r+i)) ≠ k by omega]
    · simp [q,tag,cut] at tagged ⊢
      simp [upper,tagged]
  have forbid (i:ℕ) (old:H (E i) ≠ tag) (new_:H (E (i+1))=tag):H (E (i+2)) ≠ tag:=by
    intro after_
    let j:=r+i
    have lj:A r ≤ A j:=inc.monotone (by dsimp[j];omega)
    have opp:upper j ≠ upper (j+1):=by
      have opts:=hits j
      change H (A j)=k-1 ∨ H (A j)=k at opts
      change H (A j) ≠ tag at old
      change H (A (j+1))=tag at new_
      by_cases cut:τ^2 < 2^L
      · simp [tag,cut] at old new_
        simp [upper,opts.resolve_left old,show H (A (j+1)) ≠ k by omega]
      · simp [tag,cut] at old new_
        simp [upper,old,new_]
    have ord:=orders (A:=A) tiles inc long lo hi legal joint (determinant_one _) (determinant_one _) up4 dn4 j (by omega) (by omega) opp
    change H (A j) ≠ tag at old
    change H (A (j+2))=tag at after_
    have opts:=hits j
    change H (A j)=k-1 ∨ H (A j)=k at opts
    by_cases cut:τ^2 < 2^L
    · simp [tag,cut] at old after_
      change (if τ^2 < 2^L then _ else _) at ord
      rw [if_pos cut] at ord
      exact (not_lt_of_ge ord) (shifted_label_order c.unit.1 T kp kl det read_ (opts.resolve_left old) after_)
    · simp [tag,cut] at old after_
      change (if τ^2 < 2^L then _ else _) at ord
      rw [if_neg cut] at ord
      exact (not_lt_of_ge ord) (shifted_label_order c.unit.1 T kp kl det read_ after_ (opts.resolve_right old))
  obtain ⟨s,bound,other,all_⟩:=label_cutoff qp (fun b N h=>budget b q N qp ql h) step forbid
  refine ⟨H,b,r+s,walk,read_,fit,hits,inc,between,?_,other,?_⟩
  · change T+A (r+s) < 2*(T+A (r+0))+2*q+C at bound
    simp only [Nat.add_zero] at bound
    change T+A (r+s) < 2*T+18*L+(2*N+C+36)
    omega
  · intro i late_
    have hi:s ≤ i-r:=by omega
    have now:=all_ (i-r) hi
    dsimp only [E] at now
    rwa [show r+(i-r)=i by omega,show r+(i-r+1)=i+1 by omega] at now

theorem directed_return_isolation {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (peak:IsLocalMax (fun t=>f t-t) x):
    ∃C:ℕ,∀(T:ℕ) {α:ℝ} (v:FareyBracket α) (τ:ℕ),Irrational α →
    shortCounts α (zeroPrefix (fun j=>bit x (T+j))) (v.m+v.n) →
    let L:=v.m+v.n;let k:=v.a+v.b
    let X:=trace (matrixWord (word v.a v.m));let Y:=trace (matrixWord (word v.b v.n))
    0  <  k → k  <  (L:ℤ) → 2 ≤ v.m → 6  <  L → 1 ≤ 6*α → 6*α ≤ 5 →
    4 ≤ X → 4 ≤ Y → trace (matrixWord (word k L))=τ → FrickeFive X Y τ → max X Y ≤ τ → τ%2=1-L%2 →
    ∃(H:ℕ→ℤ) (b s:ℕ),Walk k L H ∧
      (∀p t:ℕ,t  <  L → profile k L (H p) t=subcounts (zeroPrefix (fun j=>bit x (T+j))) p t) ∧
      let A:=visits H k v.m v.n b
      let tag:=if τ^2 < 2^L then k-1 else k
      b < L ∧ (∀i,central k (H (A i))) ∧ StrictMono A ∧
      (∀i j,A i < j → j < A (i+1) → ¬central k (H j)) ∧
      T+A s < 2*T+18*L+C ∧ H (A s) ≠ tag ∧ ∀i ≥ s,¬(H (A i)=tag ∧ H (A (i+1))=tag):=
  directed_return_isolation_interior hf (lower_peak hf half fx peak)

#print axioms directed_return_isolation
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

