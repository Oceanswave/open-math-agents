import CanonicalAreaCriterion
import AreaAlternative
import LocalRationalEvidence
open private MinkowskiSeparation.Bisection.absolute_narrow from CanonicalAreaCriterion
open private MinkowskiSeparation.Witnesses.precell from LocalRationalEvidence
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set
theorem forbid_sibling {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (fx:f x=x) (hx:∀ n,x∈bracket n)
    (n:ℕ) (bound:∀ t:ℕ,n ≤ t → 6*(2:ℤ)^(16+t) < denProduct t)
    {y:ℝ} (off:y∈discarded n) (fy:f y=y):False:=by
  have wx:=seed 0 (hx 0)
  have thin:∀ m≥16+n,narrowAt x m:=by
    intro m hm
    have e:16+(m-16)=m:=by omega
    rw [←e]
    exact MinkowskiSeparation.Bisection.absolute_narrow hf fx hx _ (bound _ (by omega))
  have wy:=discarded_seed n off
  have keep:=hx (n+1)
  have ne:x≠y:=by intro eq;exact disjoint_at_fixed hf fx n keep (eq ▸ off)
  let s:=path n
  have order {a b:ℝ} {m i:ℕ} (l:a∈cell m i) (r:b∈cell m (i+1)) (different:a≠b):a < b:=by
    apply lt_of_le_of_ne _ different
    exact l.2.trans (by simpa only [Nat.cast_add,Nat.cast_one] using r.1)
  change x∈cell (16+n+1) (if takeLeft s then s.left else s.right).j at keep
  change y∈cell (16+n+1) (if takeLeft s then 2*s.j+1 else 2*s.j) at off
  by_cases dir:takeLeft s
  · simp only [if_pos dir,Box.left] at keep off
    exact split_impossible hf wx wy fx fy keep off (order keep off ne) (Or.inl rfl) thin
  · simp only [if_neg dir,Box.right] at keep off
    exact split_impossible hf wy wx fy fx off keep (order off keep ne.symm) (Or.inr rfl) thin

theorem two_roots_small {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {u v:ℝ}
    (wu:u∈cell 16 27549) (wv:v∈cell 16 27549) (fu:f u=u) (fv:f v=v) (ne:u≠v):
    ∃ n:ℕ,denProduct n ≤ 6*(2:ℤ)^(16+n):=by
  by_contra! all
  obtain ⟨x,fx,hx⟩:=canonical_exists hf
  have follow (y:ℝ) (wy:y∈cell 16 27549) (fy:f y=y) (n:ℕ):y∈bracket n:=by
    induction n with
    | zero=>exact wy
    | succ n ih=>
      rw [←split_union n] at ih
      rcases ih with keep|off
      · exact keep
      · exact (forbid_sibling hf fx hx n (fun k _=>all k) off fy).elim
  exact ne (path_unique (follow u wu fu) (follow v wv fv))
theorem area_obstruction : OMA.R_oeis_a048820_R1_H3_R14.H3:=by
  change ∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∀ s∈Ioo (0:ℝ) 1,f s=(4+s)/(12-5*s) →
    ∀ t∈Ioo (0:ℝ) 1,f t=(4+t)/(12-5*t) → s<t → ∃ n:ℕ,denProduct n ≤ 6*(2:ℤ)^(16+n)
  intro f hf s hs fs t ht ft st
  obtain ⟨_,as_,sl,sr⟩:=MinkowskiSeparation.Witnesses.precell hf hs fs
  obtain ⟨_,at_,tl,tr⟩:=MinkowskiSeparation.Witnesses.precell hf ht ft
  have law (v:ℝ) (l:27549 ≤ 65536*v) (r:65536*v ≤ 27550):v∈cell 16 27549:=by
    apply mem_cell.mpr
    norm_num [Located]
    exact ⟨l,r⟩
  apply two_roots_small hf (law _ sl sr) (law _ tl tr) as_ at_
  apply ne_of_lt
  apply (div_lt_div_iff₀ (by linarith [hs.2]) (by linarith [ht.2])).mpr
  nlinarith only [st]

end MinkowskiSeparation.Bisection
#print axioms MinkowskiSeparation.Bisection.area_obstruction
