import CertifiedSignedWalks
import FareyFrontier12000000Audit
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem no_reversal_of_signed_floor (all_:floorBound signedFloor):¬reversedRow:=by
  intro rev
  obtain ⟨θ,z,M,t,tp,data,past⟩:=ordered_trace_data all_ rev (by norm_num [signedFloor])
  have pos:0 < (signedFloor:ℝ):=by norm_num [signedFloor]
  have h:=first_age_bound pos data
  norm_num [signedFloor] at h
  have lt:t<9:=by exact_mod_cast (show (t:ℝ)<9 by linarith only [h])
  obtain ⟨p,s,rows⟩:=table_realizable pos.le data
  let k:Fin 8:=⟨t-1,by omega⟩
  have eq:k.val+1=t:=by dsimp[k];omega
  have check:=signed_walks_checked k p s
  rw [eq] at check
  apply walk_intervals_sound (pos.le.trans data.center) data.mass_pos.le _ rows _ 0 1 (by norm_num)
    (by exact_mod_cast data.theta_pos.le) (by exact_mod_cast data.theta_lt.le) (by norm_num) check
  simpa [SymbolicAncestor.eval,sub_eq_add_neg] using past

theorem local_floor_witness {c:ℝ} (small:c ≤ 1/8) (exclude:floorBound c → ¬reversedRow) {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (rev:reversedRow):
    ∃p q:ℕ,2^6859316 < q ∧ p.Coprime q ∧ (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7) ∧
      (q:ℝ)^2*|f ((p:ℝ)/q)-(p:ℝ)/q|<c:=by
  by_contra! no
  apply exclude _ rev
  intro k j lo hi
  by_cases L:j=13*2^k
  · exact L ▸ small.trans (seed_floor k).1
  by_cases R:j=14*2^k
  · exact R ▸ small.trans (seed_floor k).2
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
  have lower:c≤(q:ℝ)^2*|f ((p:ℝ)/q)-(p:ℝ)/q|:=by
    by_cases big:2^6859316 < q
    · have gap:=no p q big cop ⟨a,b⟩
      exact gap
    by_cases large:19 < q
    · have gap:=Jump.global6859316 hf pp pq cop large (le_of_not_gt big)
      have m:=(div_lt_iff₀ (by positivity : 0<2*(q:ℝ)^2)).mp gap
      linarith only [m,small]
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
    rw [P,Q];norm_num [val];linarith only [small]
  have eq:f ((p:ℝ)/q)=(j:ℝ)/2^n:=(mesh_value hf fit.le).2
  rw [eq] at lower
  exact lower

theorem signed_witness {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    (extra:¬(type_of% @OMA.S_oeis_a048820.main)):
    ∃p q:ℕ,2^6859316<q ∧ p.Coprime q ∧ (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7) ∧
      65*(q:ℝ)^2*|f ((p:ℝ)/q)-(p:ℝ)/q|<8:=by
  have rev:reversedRow:=by
    by_contra h
    exact extra (five_iff_no_reversed_edge.mpr (fun n i edge=>h (integer_row_adjacent.mpr ⟨n,i,edge⟩)))
  obtain ⟨p,q,large,cop,win,hit⟩:=local_floor_witness (by norm_num [signedFloor]) no_reversal_of_signed_floor hf rev
  refine ⟨p,q,large,cop,win,?_⟩
  norm_num [signedFloor] at hit;linarith only [hit]

#print axioms no_reversal_of_signed_floor
#print axioms local_floor_witness
#print axioms signed_witness
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
