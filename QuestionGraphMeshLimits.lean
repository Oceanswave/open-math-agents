import ProjectiveMeshChord
open private MinkowskiLocalSlopes.Mesh.Orbit.narrow from DyadicFiber
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Filter Set
open scoped Topology

def bracketsGraph (f : ℝ → ℝ) (x : ℝ) (index : ℕ → ℕ) : Prop := ∀ n : ℕ,
    index n < 2^n ∧ point n (index n) ≤ x ∧ x ≤ point n (index n+1) ∧
    (index n:ℝ) ≤ (2:ℝ)^n*f x ∧ (2:ℝ)^n*f x ≤ (index n:ℝ)+1

theorem graph_bracket_exists {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ}
    (dom : x ∈ Icc (0:ℝ) 1) : ∃ ix : ℕ → ℕ,bracketsGraph f x ix := by
  choose ix h using fun n=>locate hf dom n
  exact ⟨ix,h⟩

theorem tendsto_from_below {w : ℕ → ℝ} {x : ℝ} (below : ∀ n,w n ≤ x)
    (error : ∀ n : ℕ,x-w n ≤ 1/((n:ℝ)+1)) : Tendsto w atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε ep
  obtain ⟨N,h⟩:=exists_nat_gt (1/ε)
  refine ⟨N,?_⟩
  intro n late
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (below n)),neg_sub]
  apply (error n).trans_lt
  apply (div_lt_iff₀ (by positivity)).mpr
  have large:=(div_lt_iff₀ ep).mp h
  have ordered:(N:ℝ) ≤ n:=by exact_mod_cast late
  nlinarith only [large,mul_le_mul_of_nonneg_right ordered ep.le,ep]

theorem mesh_limits {f : ℝ → ℝ} {x : ℝ} {ix : ℕ → ℕ} (box : bracketsGraph f x ix) :
    Tendsto (fun n=>point n (ix n)) atTop (𝓝 x) ∧
    Tendsto (fun n=>levelValue n (ix n)) atTop (𝓝 (f x)) := by
  constructor
  · apply tendsto_from_below (fun n=>(box n).2.1)
    intro n
    have h:=MinkowskiLocalSlopes.Mesh.Orbit.narrow n (ix n) (box n).1
    linarith only [h,(box n).2.2.1]
  · have below (n : ℕ) : levelValue n (ix n) ≤ f x :=
      (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using (box n).2.2.2.1)
    apply tendsto_from_below below
    intro n
    have p:0 < (2:ℝ)^n:=by positivity
    have h:(f x)-levelValue n (ix n) ≤ 1/2^n:=by
      unfold levelValue
      rw [sub_div' p.ne',div_le_div_iff_of_pos_right p]
      linarith only [(box n).2.2.2.2]
    apply h.trans (one_div_le_one_div_of_le (by positivity) ?_)
    exact_mod_cast (Nat.lt_two_pow_self : n < 2^n)

theorem projective_limit {w : ℕ → ℝ} {x : ℝ} (h : Tendsto w atTop (𝓝 x)) (interior : x < 1) :
    Tendsto (fun n=>projective (w n)) atTop (𝓝 (projective x)) := by
  exact h.div (tendsto_const_nhds.sub h) (sub_pos.mpr interior).ne'

theorem mesh_step_zero : Tendsto (fun n : ℕ=>1/(2:ℝ)^n) atTop (𝓝 0) := by
  simp only [one_div,←inv_pow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

#print axioms mesh_limits
#print axioms projective_limit
end MinkowskiSeparation.MixedGrowth.Chords

