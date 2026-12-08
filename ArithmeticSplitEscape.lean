import LocalSplitOrbit
namespace MinkowskiSeparation.MixedGrowth.LocalSplit
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

def allowed (s:Box) (p q:ℕ):Prop:=insideCell s p q ∧
    5*q≤12*p ∧ 7*p≤3*q ∧ s.j*q ≤ s.m*p ∧ s.m*p≤(s.j+1)*q
instance (s:Box) (p q:ℕ):Decidable (allowed s p q):=by unfold allowed;infer_instance

private theorem compare_fractions (a b c d:ℕ) (bp:0<b) (dp:0<d):
    ((a:ℝ)/b≤(c:ℝ)/d) ↔ a*d≤c*b:=by
  rw [div_le_div_iff₀ (by exact_mod_cast bp) (by exact_mod_cast dp)]
  exact_mod_cast Iff.rfl

theorem allowed_iff (n i p q:ℕ) (qp:0<q):allowed (mesh n i) p q ↔ (p:ℝ)/q∈splitBand n i:=by
  let s:=mesh n i
  have mp:0<s.m:=Nat.two_pow_pos _
  have bp:0<s.b:=positive n i
  have dp:0<s.d:=positive n (i+1)
  change (insideCell s p q ∧ _) ↔ _ ∈ Icc _ _
  rw [Set.mem_Icc,max_le_iff,max_le_iff,le_min_iff,le_min_iff]
  change _ ↔ ((5:ℝ)/12≤p/q ∧ (s.j:ℝ)/2^n≤p/q ∧ (s.a:ℝ)/s.b≤p/q) ∧
    ((p:ℝ)/q≤3/7 ∧ (p:ℝ)/q≤((s.j:ℝ)+1)/2^n ∧ (p:ℝ)/q≤(s.c:ℝ)/s.d)
  have M:(s.m:ℝ)=2^n:=by simp [s,mesh]
  rw [←M,←Nat.cast_add_one]
  have seedL:=compare_fractions 5 12 p q (by decide) qp
  have seedR:=compare_fractions p q 3 7 qp (by decide)
  simp only [Nat.cast_ofNat] at seedL seedR
  rw [seedL,seedR,compare_fractions _ _ _ _ mp qp,compare_fractions _ _ _ _ bp qp,
    compare_fractions _ _ _ _ qp mp,compare_fractions _ _ _ _ qp dp]
  simp only [insideCell,mul_comm p 12,mul_comm p s.b,mul_comm p s.m,mul_comm p 7]
  tauto

def survives (s:Box):ℕ→ℕ→ℕ→Bool
  | 0,p,q=>decide (allowed s p q)
  | k+1,p,q=>(decide (allowed s p q)) && (let w:=advance s p q; survives s k w.1 w.2)

theorem survives_iff {n i:ℕ} (fit:i<2^n) {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (k p q:ℕ) (qp:0<q):
    survives (mesh n i) k p q=true ↔ ∀ j:ℕ,j≤k → (f^[j]) ((p:ℝ)/q)∈splitBand n i:=by
  induction k generalizing p q with
  | zero=>simp [survives,allowed_iff _ _ _ _ qp]
  | succ k ih=>
    rw [survives,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨a,tail⟩ j hj
      obtain ⟨up,eq⟩:=advance_correct fit qp a.1 hf
      cases j with
      | zero=>exact (allowed_iff _ _ _ _ qp).mp a
      | succ j=>
        rw [Function.iterate_succ_apply,eq]
        exact (ih _ _ up).mp tail j (by omega)
    · intro all_
      have a:allowed (mesh n i) p q:=(allowed_iff _ _ _ _ qp).mpr (all_ 0 (by omega))
      obtain ⟨up,eq⟩:=advance_correct fit qp a.1 hf
      refine ⟨a,(ih _ _ up).mpr ?_⟩
      intro j hj
      rw [←eq,←Function.iterate_succ_apply]
      exact all_ (j+1) (by omega)

theorem midpoint_escape_iff {n i:ℕ} (fit:i<2^n) {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    (∃j:ℕ,(f^[j]) (((2*i+1:ℕ):ℝ)/2^(n+1))∉splitBand n i) ↔
    ∃k:ℕ,survives (mesh n i) k (2*i+1) (2^(n+1))=false:=by
  have e (k:ℕ):survives (mesh n i) k (2*i+1) (2^(n+1))=true ↔
      ∀j:ℕ,j≤k → (f^[j]) (((2*i+1:ℕ):ℝ)/2^(n+1))∈splitBand n i:=by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using survives_iff fit hf k (2*i+1) (2^(n+1)) (Nat.two_pow_pos _)
  constructor
  · rintro ⟨j,out⟩
    refine ⟨j,?_⟩
    cases v:survives (mesh n i) j (2*i+1) (2^(n+1)) with
    | false=>rfl
    | true=>exact False.elim (out ((e j).mp v j le_rfl))
  · rintro ⟨k,exit_⟩
    by_contra! every
    have good:=(e k).mpr (fun j _=>every j)
    rw [exit_] at good
    contradiction
#print axioms allowed_iff
#print axioms survives_iff
#print axioms midpoint_escape_iff
end MinkowskiSeparation.MixedGrowth.LocalSplit

