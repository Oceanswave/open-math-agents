import NonrecordCountExtension
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Christoffel Set OMA.S_oeis_a048820

theorem record_step_counts_interior {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (c:InteriorPeak f x):
    ∃C:ℕ,∀(T:ℕ) {α:ℝ} (v:FareyBracket α),Refinement v.a v.m v.b v.n → Irrational α →
    shortCounts α (zeroPrefix (fun j=>bit x (T+j))) (v.m+v.n) →
    let L:=v.m+v.n;let k:=v.a+v.b;let τ:=(christoffelTrace k L).toNat
    (τ^2 < 2^L ↔ (k:ℝ) < (L:ℝ)*α) →
    ∃(T':ℕ) (w:FareyBracket α),T ≤ T' ∧ T' < 2*T+18*L+C ∧
      (if τ^2 < 2^L then w.a=v.a ∧ w.m=v.m ∧ w.b=k ∧ w.n=L
        else w.a=k ∧ w.m=L ∧ w.b=v.b ∧ w.n=v.n) ∧
      Refinement w.a w.m w.b w.n ∧ shortCounts α (zeroPrefix (fun j=>bit x (T'+j))) (w.m+w.n):=by
  obtain ⟨C,cut⟩:=refinement_contact_isolation_interior hf c
  refine ⟨C,?_⟩
  intro T α v ref irr legal L k τ direction
  obtain ⟨H,b,s,walk,read_,_,hits,inc,empty_,time,_,ban⟩:=cut T v ref irr legal
  let A:=visits H k v.m v.n b
  let Q:=zeroPrefix (fun j=>bit x (T+j))
  let S:=T+A s
  have time':S < 2*T+18*L+C:=time
  have len:(L:ℤ)=(v.m:ℤ)+v.n:=by push_cast [L];rfl
  have det:k*(v.m:ℤ)+1=v.a*(L:ℤ):=by rw [len];dsimp[k];linear_combination -v.det
  have dual:k*(v.n:ℤ)=v.b*(L:ℤ)+1:=by rw [len];dsimp[k];linear_combination v.det
  have h:=ref.invariants
  have kp:0 < k:=by dsimp[k];have:=h.anum;have:=h.bnum;omega
  have kl:k < (L:ℤ):=by rw [len];dsimp[k];have:=h.aban;have:=h.bban;omega
  have lp:0 < L:=by dsimp[L];have:=v.mp;omega
  have ne:(L:ℝ)*α ≠ k:=sub_ne_zero.mp (Pair.nonzero_error irr lp k)
  have shift (p r:ℕ):subcounts (zeroPrefix (fun j=>bit x (S+j))) p r=subcounts Q (A s+p) r:=by
    rw [shifted_zero_counts (bit x),show Q=zeroPrefix (fun j=>bit x (T+j)) from rfl,shifted_zero_counts (bit x)]
    dsimp [S];rw [Nat.add_assoc]
  let high:=decide (¬τ^2 < 2^L)
  have same:(if high then k else k-1)=(if τ^2 < 2^L then k-1 else k):=by by_cases h:τ^2 < 2^L <;> simp [high,h]
  have exclude:∀i≥s,let tag:=if high then k else k-1;¬(H (A i)=tag ∧ H (A (i+1))=tag):=by
    intro i late;dsimp only;rw [same];exact ban i late
  have counts:=isolated_mediant_counts v.mp v.np (L:=L) rfl kp kl det dual walk read_ inc hits empty_
    (show ∀i,A (i+1)=A i+(if H (A i)=k then v.m else v.n) from fun _=>rfl) high s exclude
  have base (floorBound:∀p,⌊(L:ℝ)*α⌋ ≤ subcounts Q (A s+p) L ∧ subcounts Q (A s+p) L ≤ ⌈(L:ℝ)*α⌉):
      shortCounts α (zeroPrefix (fun j=>bit x (S+j))) (L+1):=by
    intro p r rp fit
    rw [shift]
    by_cases eq:r=L
    · simpa only [eq] using floorBound p
    · exact legal _ _ rp (by change r < L;omega)
  have Tle:T≤S:=by dsimp[S];omega
  by_cases low:τ^2 < 2^L
  · have above:((v.a+v.b:ℤ):ℝ) < ((v.m+v.n:ℕ):ℝ)*α:=direction.mp low
    let w:=lowerChild v above
    have floor:⌊(L:ℝ)*α⌋=k:=w.ends.2
    have ceil:⌈(L:ℝ)*α⌉=k+1:=(FareyBracket.ceil_floor_gap irr lp).trans (by rw [floor])
    refine ⟨S,w,Tle,time',by simp [low,w,lowerChild,L,k],Refinement.upper ref,?_⟩
    apply extend_short_counts w irr (S:=L) (by dsimp [w,lowerChild,L];omega) le_rfl
    apply base
    intro p
    have c:=counts (A s+p) (by change A s≤A s+p;omega)
    simpa only [high,low,not_true_eq_false,decide_false,Bool.false_eq_true,if_false,floor,ceil] using c
  · have below:((v.m+v.n:ℕ):ℝ)*α < ((v.a+v.b:ℤ):ℝ):=lt_of_le_of_ne (le_of_not_gt (fun a=>low (direction.mpr a))) ne
    let w:=upperChild v below
    have ceil:⌈(L:ℝ)*α⌉=k:=w.ends.1
    have floor:⌊(L:ℝ)*α⌋=k-1:=by have gap:=FareyBracket.ceil_floor_gap irr lp;omega
    refine ⟨S,w,Tle,time',by simp [low,w,upperChild,L,k],Refinement.lower ref,?_⟩
    apply extend_short_counts w irr (S:=L) le_rfl (by dsimp [w,upperChild,L];omega)
    apply base
    intro p
    have c:=counts (A s+p) (by change A s≤A s+p;omega)
    simpa only [high,low,not_false_eq_true,decide_true,if_true,floor,ceil] using c

theorem record_step_counts {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (peak:IsLocalMax (fun y=>f y-y) x):
    ∃C:ℕ,∀(T:ℕ) {α:ℝ} (v:FareyBracket α),Refinement v.a v.m v.b v.n → Irrational α →
    shortCounts α (zeroPrefix (fun j=>bit x (T+j))) (v.m+v.n) →
    let L:=v.m+v.n;let k:=v.a+v.b;let τ:=(christoffelTrace k L).toNat
    (τ^2 < 2^L ↔ (k:ℝ) < (L:ℝ)*α) →
    ∃(T':ℕ) (w:FareyBracket α),T ≤ T' ∧ T' < 2*T+18*L+C ∧
      (if τ^2 < 2^L then w.a=v.a ∧ w.m=v.m ∧ w.b=k ∧ w.n=L
        else w.a=k ∧ w.m=L ∧ w.b=v.b ∧ w.n=v.n) ∧
      Refinement w.a w.m w.b w.n ∧ shortCounts α (zeroPrefix (fun j=>bit x (T'+j))) (w.m+w.n):=
  record_step_counts_interior hf (lower_peak hf half fx peak)

#print axioms record_step_counts
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

