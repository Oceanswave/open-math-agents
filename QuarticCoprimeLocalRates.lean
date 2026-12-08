import QuarticCoprimePatternLaw
namespace PowerfulEuclid.EqualityCase
open Filter
open scoped Topology

noncomputable def coprimeHitRate (p:ℕ):ℝ:=4*((p:ℝ)-1)/((p:ℝ)*(p+1))

theorem conditional_local_rate {p:ℕ} (hp:splitPrime p) (b:Bool):
    (filterMass p (some b):ℝ)/(unitMass p:ℝ)=(if b then coprimeHitRate p else 1-coprimeHitRate p):=by
  have p1:1≤p:=hp.1.one_le
  have ps:p^2≤p^4:=pow_le_pow_right₀ p1 (by decide)
  have mass:hitMass p≤unitMass p:=filter_mass_le hp true
  have den:0<(unitMass p:ℝ):=by exact_mod_cast unit_mass_pos hp.1
  have unit:(unitMass p:ℝ)=(p:ℝ)^4-p^2:=by unfold unitMass;rw [Nat.cast_sub ps];push_cast;rfl
  have val:(hitMass p:ℝ)=4*(p:ℝ)*((p:ℝ)-1)^2:=by simp [hitMass,Nat.cast_sub p1]
  have pos:0<(p:ℝ):=by exact_mod_cast hp.1.pos
  have neq:(p:ℝ)^4-p^2≠0:=unit ▸ den.ne'
  have eq:(hitMass p:ℝ)/(unitMass p:ℝ)=coprimeHitRate p:=by
    rw [unit,val];unfold coprimeHitRate
    apply (div_eq_div_iff neq (show (p:ℝ)*(p+1)≠0 by positivity)).mpr
    ring
  cases b
  · change (((unitMass p-hitMass p:ℕ):ℝ)/(unitMass p:ℝ))=1-coprimeHitRate p
    rw [Nat.cast_sub mass,sub_div,div_self den.ne',eq]
  · exact eq

theorem coprime_pattern_product (s:List (ℕ × Bool)) (nd:(s.map Prod.fst).Nodup) (hs:∀p∈s.map Prod.fst,splitPrime p):
    Tendsto (conditionalFraction (matchesPattern s)) atTop
      (𝓝 ((s.map (fun z=>if z.2 then coprimeHitRate z.1 else 1-coprimeHitRate z.1)).prod)):=by
  have eq:primitivePatternRate s=(s.map (fun z=>if z.2 then coprimeHitRate z.1 else 1-coprimeHitRate z.1)).prod:=by
    unfold primitivePatternRate
    congr 1
    apply List.map_congr_left
    intro z h
    exact conditional_local_rate (hs _ (List.mem_map_of_mem h)) _
  exact eq ▸ coprime_pattern_limit s nd hs

#print axioms conditional_local_rate
#print axioms coprime_pattern_product
end PowerfulEuclid.EqualityCase

