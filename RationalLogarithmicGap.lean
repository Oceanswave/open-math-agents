import LogarithmicFanWitness
import OneSidedBirthBound
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Bisection OMA.S_oeis_a048820 Set

theorem inner_of_point {n j:ℕ} (fit:j<2^n)
    (win:point (n+1) (2*j+1)∈Ioo (5/12:ℝ) (3/7)):
    ∃b:ℕ,n=5+b ∧ inner b j:=by
  have late:5≤n:=by
    by_contra! early
    have no:∀a:Fin 5,∀i:Fin 16,i.val<2^a.val →
        ¬(5*(vertex (a.val+1) (2*i.val+1)).2<12*(vertex (a.val+1) (2*i.val+1)).1 ∧
          7*(vertex (a.val+1) (2*i.val+1)).1<3*(vertex (a.val+1) (2*i.val+1)).2):=by decide +kernel
    have bound:2^n≤16:=Nat.pow_le_pow_right (by decide : 0<2) (show n≤4 by omega)
    exact no ⟨n,early⟩ ⟨j,fit.trans_le bound⟩ fit
      ⟨(bounds_at ..).1.mpr win.1,(bounds_at ..).2.mpr win.2⟩
  obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le late
  refine ⟨b,rfl,?_⟩
  have bound:2*j+1≤2^(5+(b+1)):=by rw [←Nat.add_assoc,pow_succ];omega
  have hi:=seed_fits (b+1)
  obtain ⟨left,right⟩:=seed_point_values (b+1)
  constructor
  · by_contra! h
    have m:=point_order (show 2*j+1≤13*2^(b+1) from h) (show 13*2^(b+1)≤2^(5+(b+1)) by omega)
    rw [left] at m
    exact (not_lt_of_ge m) win.1
  · by_contra! h
    have m:=point_order (show 14*2^(b+1)≤2*j+1 from h) bound
    rw [right] at m
    exact (not_lt_of_ge m) win.2

theorem rational_logarithmic_witness {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {p q:ℕ}
    (pos:0<p) (proper:p<q) (cop:p.Coprime q) (win:(p:ℝ)/q∈Ioo (5/12:ℝ) (3/7))
    (close:((witnessAge q:ℝ)+2)*(q:ℝ)^2*|f ((p:ℝ)/q)-(p:ℝ)/q|<1):reversedRow:=by
  obtain ⟨n,j,fit,birth,denom⟩:=reduced_birth pos proper cop
  obtain ⟨b,rfl,inner_⟩:=inner_of_point fit (birth ▸ win)
  have limit:2*j+1≤2^((5+b)+1):=by rw [pow_succ];omega
  have image: f (point (level b) (anchor j))=((anchor j:ℕ):ℝ)/2^level b:=(mesh_value hf limit).2
  have D:qden b j=q:=denom
  have loc:point (level b) (anchor j)=(p:ℝ)/q:=birth
  apply logarithmic_birth_witness inner_
  rwa [disp,D,←image,loc]

theorem nine_of_logarithmic_gap {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {p q:ℕ}
    (pos:0<p) (proper:p<q) (cop:p.Coprime q) (win:(p:ℝ)/q∈Ioo (5/12:ℝ) (3/7))
    (close:((witnessAge q:ℝ)+2)*(q:ℝ)^2*|f ((p:ℝ)/q)-(p:ℝ)/q|<1):hasNine f:=
  nine_of_reversed_row hf (rational_logarithmic_witness hf pos proper cop win close)

#print axioms inner_of_point
#print axioms rational_logarithmic_witness
#print axioms nine_of_logarithmic_gap
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

