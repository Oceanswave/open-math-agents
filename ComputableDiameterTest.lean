import RegisterOccupancyDecision
namespace MinkowskiSeparation.Bisection.Occupancy.SeedNode
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh MixedGrowth.Chords

theorem distance_in_cell {n j : ℕ} {x y : ℝ} (a : x∈cell n j) (b : y∈cell n j) :
    |x-y|≤1/(2:ℝ)^n := by
  have p:0<(2:ℝ)^n:=by positivity
  obtain ⟨l,r⟩:=mem_cell.mp a
  obtain ⟨l',r'⟩:=mem_cell.mp b
  apply (le_div_iff₀ p).mpr
  rw [mul_comm,←abs_of_pos p,←abs_mul]
  rw [mul_sub,abs_le]
  constructor <;> linarith

theorem five_iff_codes_agree (test : finiteRepeatTest) :
    (type_of% @OMA.S_oeis_a048820.main) ↔
    ∀ n:ℕ,endpointCode test false n=endpointCode test true n := by
  let hf:=MinkowskiConstruction.exists_question
  let f:=MinkowskiConstruction.minkowski
  obtain ⟨l,u,hl,hu,fl,fu,extremes,codes⟩:=extreme_names hf test
  rw [five_iff,←lower_uniqueness_iff hf]
  constructor
  · intro unique n
    have eq:=unique l hl u hu fl fu
    have b:=eq ▸ (codes n).1
    exact cell_ne _ _ _ (Orbit.no_left_dyadic hf hu fu) b (codes n).2
  · intro agree
    have bound (n:ℕ):|l-u|≤1/(2:ℝ)^(16+n):=by
      have loc:=(codes n).1
      rw [agree n] at loc
      exact distance_in_cell loc (codes n).2
    have same:l=u:=by
      by_contra ne
      have p:0 < |l-u|:=abs_pos.mpr (sub_ne_zero.mpr ne)
      obtain ⟨n,h⟩:=pow_unbounded_of_one_lt (1/|l-u|) (by norm_num : (1:ℝ)<2)
      have powle: (2:ℝ)^n≤2^(16+n):=pow_le_pow_right₀ (by norm_num) (by omega)
      have v:1<2^(16+n)*|l-u|:=(div_lt_iff₀ p).mp (h.trans_le powle)
      have z:=(le_div_iff₀ (by positivity : 0<(2:ℝ)^(16+n))).mp (bound n)
      linarith only [v,z,mul_comm |l-u| ((2:ℝ)^(16+n))]
    intro a ha b hb fa fb
    obtain ⟨al,au⟩:=extremes a ha fa
    obtain ⟨bl,bu⟩:=extremes b hb fb
    linarith only [al,au,bl,bu,same]

#print axioms five_iff_codes_agree
end MinkowskiSeparation.Bisection.Occupancy.SeedNode

