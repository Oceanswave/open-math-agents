import UncoveredFareyCells
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MixedGrowth.Chords

private def downSet (h:ℕ):Set ℝ:={t|crossing true h t}
private def upSet (h:ℕ):Set ℝ:={t|crossing false h (-t)}
private theorem crossing_open (h:ℕ):IsOpen (downSet h) ∧ IsOpen (upSet h):=by
  have d:downSet h=⋃j:Fin (2^h+1),Ioo ((j.val:ℝ)/2^h) (point h j.val):=by
    ext t
    simp only [downSet,crossing,vin,vout,coordinate,if_true,mem_ofPred_eq,mem_iUnion,mem_Ioo]
    constructor
    · rintro ⟨j,fit,lo,hi⟩;exact ⟨⟨j,by omega⟩,lo,hi⟩
    · rintro ⟨⟨j,fit⟩,lo,hi⟩;exact ⟨j,by omega,lo,hi⟩
  have u:upSet h=⋃j:Fin (2^h+1),Ioo (point h j.val) ((j.val:ℝ)/2^h):=by
    ext t
    simp only [upSet,crossing,vin,vout,coordinate,Bool.false_eq_true,if_false,neg_lt_neg_iff,mem_ofPred_eq,mem_iUnion,mem_Ioo]
    constructor
    · rintro ⟨j,fit,hi,lo⟩;exact ⟨⟨j,by omega⟩,lo,hi⟩
    · rintro ⟨⟨j,fit⟩,lo,hi⟩;exact ⟨j,by omega,hi,lo⟩
  rw [d,u];exact ⟨isOpen_iUnion (fun _=>isOpen_Ioo),isOpen_iUnion (fun _=>isOpen_Ioo)⟩

private theorem crossing_disjoint (h:ℕ):Disjoint (downSet h) (upSet h):=by
  apply Set.disjoint_left.mpr
  intro t do_ up_
  let hf:=MinkowskiConstruction.exists_question
  have unit:t∈Icc (0:ℝ) 1:=by
    obtain ⟨j,fit,lo,hi⟩:=do_
    change (j:ℝ)/2^h<t at lo
    change t<point h j at hi
    exact ⟨(by positivity : 0≤(j:ℝ)/2^h).trans lo.le,hi.le.trans (mesh_value hf fit).1.2⟩
  obtain ⟨j,_,a,b⟩:=(crossing_at_point hf h unit).1.mp do_
  obtain ⟨k,_,c,d⟩:=(crossing_at_point hf h unit).2.mp up_
  exact (a.trans b).not_ge (c.trans d).le

private theorem directed_subsets (h:ℕ) (a b:ℝ):
    (rowCover true h b a ↔ Icc a b⊆downSet h) ∧ (rowCover false h a b ↔ Icc a b⊆upSet h):=by
  refine ⟨⟨fun all_ _ ht=>all_ _ ht,fun all_ _ ht=>all_ ht⟩,?_⟩
  constructor
  · intro all_ t ht
    exact all_ (-t) ⟨neg_le_neg ht.2,neg_le_neg ht.1⟩
  · intro all_ t ht
    change -b≤t ∧ t≤-a at ht
    have mem:-t∈Icc a b:=⟨by linarith only [ht.2],by linarith only [ht.1]⟩
    have yes:crossing false h (-(-t)):=all_ mem
    rw [neg_neg] at yes
    exact yes

theorem paired_failure {a b:ℚ} (A:a∈Icc (0:ℚ) 1) (B:b∈Icc (0:ℚ) 1) (h:ℕ):
    (fastSweep true h b a=false ∧ fastSweep false h a b=false) ↔
      ∃j:ℕ,j<2^h ∧ (Icc (a:ℝ) b ∩ fineOverlap h j).Nonempty:=by
  let hf:=MinkowskiConstruction.exists_question
  let S:=Icc (a:ℝ) b
  have unit {t:ℝ} (ht:t∈S):t∈Icc (0:ℝ) 1:=
    ⟨(show 0≤(a:ℝ) by exact_mod_cast A.1).trans ht.1,ht.2.trans (by exact_mod_cast B.2)⟩
  have down:fastSweep true h b a=true ↔ S⊆downSet h:=(fast_iff_cover B A true h).trans (directed_subsets ..).1
  have up:fastSweep false h a b=true ↔ S⊆upSet h:=(fast_iff_cover A B false h).trans (directed_subsets ..).2
  constructor
  · rintro ⟨d,u⟩
    by_contra! absent
    have all_:S⊆downSet h ∪ upSet h:=by
      intro t ht
      by_contra! neither
      have nd:¬(t∈downSet h ∨ t∈upSet h):=neither
      obtain ⟨j,fit,hit⟩:=(overlap_iff_uncovered hf h (unit ht)).mpr ⟨fun y=>nd (Or.inl y),fun y=>nd (Or.inr y)⟩
      exact (show (Icc (a:ℝ) b ∩ fineOverlap h j).Nonempty from ⟨t,ht,hit⟩).ne_empty (absent j fit)
    rcases IsPreconnected.subset_or_subset (crossing_open h).1 (crossing_open h).2 (crossing_disjoint h) all_ isPreconnected_Icc with left|right
    · simpa [d] using down.mpr left
    · simpa [u] using up.mpr right
  · rintro ⟨j,fit,t,dom,hit⟩
    obtain ⟨nd,nu⟩:=(overlap_iff_uncovered hf h (unit dom)).mp ⟨j,fit,hit⟩
    exact ⟨Bool.eq_false_iff.mpr (fun yes=>nd (down.mp yes dom)),Bool.eq_false_iff.mpr (fun yes=>nu (up.mp yes dom))⟩
#print axioms paired_failure
end MinkowskiSeparation.LevelTest
