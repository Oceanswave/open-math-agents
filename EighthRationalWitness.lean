import FirstFanFloor
import ExactReversalCensus
import RationalGapExponent5716233
import ThinReversalExceptional
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem seed_floor (k:ℕ):
    1/8≤(den (5+k) (13*2^k):ℝ)^2*|disp (5+k) (13*2^k)| ∧
    1/8≤(den (5+k) (14*2^k):ℝ)^2*|disp (5+k) (14*2^k)| := by
  obtain ⟨l,r⟩:=seed_vertices k
  unfold den disp point
  rw [l,r,pow_add]
  push_cast
  have p:(2:ℝ)^k≠0:=by positivity
  have id (a:ℝ):a*2^k/(2^5*2^k)=a/32:=by field_simp;ring
  rw [id,id]
  norm_num

theorem small_rational {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (rev:reversedRow):
    ∃ p q:ℕ,0<p ∧ p < q ∧ p.Coprime q ∧ (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7) ∧
      8*(q:ℝ)^2*|f ((p:ℝ)/q)-(p:ℝ)/q| < 1 := by
  by_contra! no
  apply no_reversal_of_floor _ rev
  intro k j lo hi
  by_cases L:j=13*2^k
  · exact L ▸ (seed_floor k).1
  by_cases R:j=14*2^k
  · exact R ▸ (seed_floor k).2
  let n:=5+k
  have bounds:=seed_fits k
  have fit:j<2^n:=lt_of_lt_of_le (hi.lt_of_ne R) bounds
  obtain ⟨l,r⟩:=seed_point_values k
  have a:5/12<point n j:=l ▸ strict_point_order (lo.lt_of_ne (Ne.symm L)) fit.le
  have b:point n j<3/7:=r ▸ strict_point_order (hi.lt_of_ne R) bounds
  have cop:=(coprime_endpoints (oriented n j fit)).1
  let p:=(vertex n j).1;let q:=den n j
  have qp:0<(q:ℝ):=by dsimp[q,den];exact_mod_cast positive n j
  change 5/12<(p:ℝ)/q at a
  change (p:ℝ)/q<3/7 at b
  have pp:0<p:=by exact_mod_cast (div_pos_iff_of_pos_right qp).mp ((by norm_num : (0:ℝ)<5/12).trans a)
  have pq:p < q:=by exact_mod_cast (div_lt_one qp).mp (b.trans (by norm_num))
  have bound:=no p q pp pq cop ⟨a,b⟩
  have eq:f ((p:ℝ)/q)=(j:ℝ)/2^n:=(mesh_value hf fit.le).2
  rw [eq] at bound
  change 1/8≤(q:ℝ)^2*|(j:ℝ)/2^n-(p:ℝ)/q|
  linarith only [bound]

theorem small_rational_large {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (rev:reversedRow):
    ∃ p q:ℕ,2^5716233 < q ∧ p.Coprime q ∧ (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7) ∧
      8*(q:ℝ)^2*|f ((p:ℝ)/q)-(p:ℝ)/q| < 1 := by
  obtain ⟨p,q,pp,pq,cop,win,near⟩:=small_rational hf rev
  have qp:0<(q:ℝ):=by exact_mod_cast pp.trans pq
  have left:5*q<12*p:=by
    have h:=(div_lt_div_iff₀ (by norm_num : (0:ℝ)<12) qp).mp win.1
    exact_mod_cast (by linarith only [h] : (5:ℝ)*q<12*p)
  have right:7*p<3*q:=by
    have h:=(div_lt_div_iff₀ qp (by norm_num : (0:ℝ)<7)).mp win.2
    exact_mod_cast (by linarith only [h] : (7:ℝ)*p<3*q)
  have large:19 < q:=by
    by_contra! small
    have ep:p=8:=by omega
    have eq:q=19:=by omega
    subst p;subst q
    have v:vertex 6 27=(8,19):=by decide
    have val: f (8/19)=27/64:=by
      have z:=(mesh_value hf (by decide : 27≤2^6)).2
      unfold point at z;rw [v] at z;norm_num at z ⊢;exact z
    norm_num [val] at near
  refine ⟨p,q,?_,cop,win,near⟩
  by_contra! small
  have g:=Jump.global5716233 hf pp pq cop large small
  have z:=(div_lt_iff₀ (by positivity : 0<2*(q:ℝ)^2)).mp g
  linarith only [z,near]

theorem five_of_eighth {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (noc:¬lowerContact f)
    (separation:∀ p q:ℕ,2^5716233 < q → p.Coprime q → (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7) →
       1≤8*(q:ℝ)^2*|f ((p:ℝ)/q)-(p:ℝ)/q|):
    (unitFixed f).Finite ∧ (unitFixed f).ncard=5 := by
  have no:¬reversedRow:=by
    intro r
    obtain ⟨p,q,sz,cop,win,small⟩:=small_rational_large hf r
    exact not_lt_of_ge (separation p q sz cop win) small
  have all_ (k:ℕ):(reversedEdges (5+k)).card≤0:=by
    have eq:reversedEdges (5+k)=∅:=Finset.eq_empty_iff_forall_notMem.mpr fun j hit=>
      no (integer_row_adjacent.mpr ⟨5+k,j,mem_reversedEdges.mp hit⟩)
    simp [eq]
  obtain ⟨fin,ub⟩:=(census_cap hf noc 0).mpr all_
  have lb:=reversal_lower_card hf fin 0
  exact ⟨fin,by omega⟩

#print axioms small_rational
#print axioms small_rational_large
#print axioms five_of_eighth
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

