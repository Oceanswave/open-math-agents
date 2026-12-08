import CertifiedFirstFanTrees
import FixedContactExcluded
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem no_reversal_of_selected_floor (all_:floorBound selectedFloor):¬reversedRow:=by
  intro rev
  obtain ⟨θ,z,M,t,tp,data⟩:=first_fan_data all_ rev
  have p:0 < (selectedFloor:ℝ):=by norm_num [selectedFloor]
  have h:=first_age_bound p data
  norm_num [selectedFloor] at h
  have ht:t<9:=by exact_mod_cast (show (t:ℝ)<9 by linarith only [h])
  obtain ⟨a,s,rows⟩:=table_realizable p.le data
  let k:Fin 8:=⟨t-1,by omega⟩
  have equ:k.val+1=t:=by dsimp [k];omega
  have ok:=check_fan_trees k a s
  rw [equ] at ok
  exact certificate_sound _ _ rows 0 1 (by norm_num) (by exact_mod_cast data.theta_pos.le)
    (by exact_mod_cast data.theta_lt.le) (by norm_num) ok

theorem below_selected_floor {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (rev:reversedRow):
    ∃p q:ℕ,2^5716233 < q ∧ p.Coprime q ∧ (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7) ∧
      4096*(q:ℝ)^2*|f ((p:ℝ)/q)-(p:ℝ)/q|<509:=by
  by_contra! no
  apply no_reversal_of_selected_floor _ rev
  intro k j lo hi
  have c:(selectedFloor:ℝ)≤1/8:=by norm_num [selectedFloor]
  by_cases L:j=13*2^k
  · exact L ▸ c.trans (seed_floor k).1
  by_cases R:j=14*2^k
  · exact R ▸ c.trans (seed_floor k).2
  let n:=5+k
  have bounds:=seed_fits k
  have fit:j<2^n:=lt_of_lt_of_le (hi.lt_of_ne R) bounds
  obtain ⟨l,r⟩:=seed_point_values k
  have a:5/12<point n j:=l ▸ strict_point_order (lo.lt_of_ne (Ne.symm L)) fit.le
  have b:point n j<3/7:=r ▸ strict_point_order (hi.lt_of_ne R) bounds
  let p:=(vertex n j).1
  let q:=den n j
  have cop:p.Coprime q:=(coprime_endpoints (oriented n j fit)).1
  have qp:0<(q:ℝ):=by dsimp [q,den];exact_mod_cast positive n j
  change 5/12<(p:ℝ)/q at a
  change (p:ℝ)/q<3/7 at b
  have pp:0<p:=by exact_mod_cast (div_pos_iff_of_pos_right qp).mp ((by norm_num : (0:ℝ)<5/12).trans a)
  have pq:p < q:=by exact_mod_cast (div_lt_one qp).mp (b.trans (by norm_num))
  have lower:(selectedFloor:ℝ)≤(q:ℝ)^2*|f ((p:ℝ)/q)-(p:ℝ)/q|:=by
    by_cases big:2^5716233 < q
    · have gap:=no p q big cop ⟨a,b⟩
      norm_num [selectedFloor];linarith only [gap]
    by_cases large:19 < q
    · have gap:=Jump.global5716233 hf pp pq cop large (le_of_not_gt big)
      have m:=(div_lt_iff₀ (by positivity : 0<2*(q:ℝ)^2)).mp gap
      norm_num [selectedFloor];linarith only [m]
    have A:5*q<12*p:=by
      have t:=(div_lt_div_iff₀ (by norm_num : (0:ℝ)<12) qp).mp a
      exact_mod_cast (by linarith only [t] : (5:ℝ)*q<12*p)
    have B:7*p<3*q:=by
      have t:=(div_lt_div_iff₀ qp (by norm_num : (0:ℝ)<7)).mp b
      exact_mod_cast (by linarith only [t] : (7:ℝ)*p<3*q)
    have Q:q=19:=by omega
    have P:p=8:=by omega
    have val:f (8/19)=27/64:=by
      have v:vertex 6 27=(8,19):=by decide
      have z:=(mesh_value hf (by decide : 27≤2^6)).2
      unfold point at z;rw [v] at z;norm_num at z ⊢;exact z
    rw [P,Q];norm_num [selectedFloor,val]
  have eq:f ((p:ℝ)/q)=(j:ℝ)/2^n:=(mesh_value hf fit.le).2
  rw [eq] at lower
  exact lower

theorem five_of_selected_floor (all_:∀f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∀p q:ℕ,2^5716233 < q →
    p.Coprime q → (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7) → 509≤4096*(q:ℝ)^2*|f ((p:ℝ)/q)-(p:ℝ)/q|):
    type_of% @OMA.S_oeis_a048820.main:=by
  apply five_iff_no_reversed_edge.mpr
  intro n i rev
  have hf:=MinkowskiConstruction.exists_question
  obtain ⟨p,q,large,cop,win,hit⟩:=below_selected_floor hf (integer_row_adjacent.mpr ⟨n,i,rev⟩)
  exact hit.not_ge (all_ _ hf p q large cop win)

#print axioms no_reversal_of_selected_floor
#print axioms below_selected_floor
#print axioms five_of_selected_floor
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

