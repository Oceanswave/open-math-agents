import QuantitativeTwistLimit
import ConditionalTwistAbel
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Asymptotics Filter Finset Topology

noncomputable def color {b:ℕ} (w:ZMod b→ℂ) (z:GaussianInt) : ℂ :=
  if normalized z then w z.norm else 0

theorem color_congr {b:ℕ} (w:ZMod b→ℂ) {u v:GaussianInt} (E:residue (4*b) u=residue (4*b) v) :
    color w u=color w v := by
  obtain ⟨R,I⟩:=Prod.mk.inj E
  have A:= (ZMod.intCast_eq_intCast_iff _ _ _).mp R
  have B:= (ZMod.intCast_eq_intCast_iff _ _ _).mp I
  have r4:u.re ≡ v.re [ZMOD 4]:= Int.ModEq.of_dvd ⟨b,by push_cast;ring⟩ A
  have i2:u.im ≡ v.im [ZMOD 2]:= Int.ModEq.of_dvd ⟨2*(b:ℤ),by push_cast;ring⟩ B
  have same:normalized u ↔ normalized v:=by
    unfold normalized;rw [r4.eq,i2.eq]
  have dvd:(b:ℤ)∣((4*b:ℕ):ℤ):=⟨4,by push_cast;ring⟩
  have nm:u.norm ≡ v.norm [ZMOD b]:=by
    rw [norm_squares,norm_squares]
    exact ((Int.ModEq.of_dvd dvd A).pow 2).add ((Int.ModEq.of_dvd dvd B).pow 2)
  simp only [color,same,(ZMod.intCast_eq_intCast_iff _ _ _).mpr nm]

theorem color_fiber_sums {b:ℕ} [NeZero (4*b)] (w:ZMod b→ℂ) (N:ℕ) :
    ∑ n∈Icc 0 N,w (n:ZMod b)*((baseCurve ℚ).LFunction n:ℂ) =
      ∑ r:Residues (4*b),color w (representative r) *
        ((halfMass r N:ℂ)-(halfMass (mirror r) N:ℂ)) := by
  classical
  have diskSum: ∑z∈disk N,w (z.norm:ZMod b)*(z.re:ℂ) =
      ∑ n∈Icc 0 N,w (n:ZMod b)*((baseCurve ℚ).LFunction n:ℂ) := by
    have sep:Set.PairwiseDisjoint (↑(range (N+1)):Set ℕ) shell:=by
      intro i _ j _ ne;apply disjoint_left.mpr
      intro z I J;have A:=(mem_shell.mp I).1;have B:=(mem_shell.mp J).1;exact ne (by omega)
    rw [disk,sum_biUnion sep,←Nat.range_succ_eq_Icc_zero]
    apply sum_congr rfl
    intro n _
    rw [real_coefficient,Int.cast_sum,mul_sum]
    apply sum_congr rfl
    intro z Z
    rw [(mem_shell.mp Z).1,Int.cast_natCast]
  rw [←diskSum]
  calc
    _ = ∑z∈wholeDisk N,color w z*(z.re:ℂ) := by
      rw [←wholeDisk_normalized,sum_filter]
      apply sum_congr rfl
      intro z _
      by_cases u:normalized z <;> simp [color,u]
    _ = ∑r:Residues (4*b),∑z∈fiber r N,color w z*(z.re:ℂ) :=
      (sum_fiberwise (wholeDisk N) (residue (4*b)) _).symm
    _ = _ := by
      apply sum_congr rfl
      intro r _
      have H:=congrArg (fun x:ℤ=>(x:ℂ)) (reflected_sum (N:=N) r)
      push_cast at H
      rw [←H,mul_sum]
      apply sum_congr rfl
      intro z Z
      rw [color_congr w ((mem_fiber.mp Z).2.trans (residue_rep r).symm)]

theorem color_growth (bound:halfDiskEstimate) {b:ℕ} (pos:0<b) (w:ZMod b→ℂ):
    (fun N:ℕ=>∑n∈Icc 0 N,w (n:ZMod b)*((baseCurve ℚ).LFunction n:ℂ)) =O[atTop]
      (fun N:ℕ=>(N:ℝ)^(5/6:ℝ)) := by
  have bp:0<4*b:=by omega
  letI : NeZero (4*b):=⟨bp.ne'⟩
  let v:=fun (r:Residues (4*b)) (N:ℕ)=>color w (representative r)*
    ((halfMass r N:ℂ)-(halfMass (mirror r) N:ℂ))
  have each (r:Residues (4*b)) : v r =O[atTop] (fun N:ℕ=>(N:ℝ)^(5/6:ℝ)):=by
    have d: (fun N:ℕ=>(halfMass r N:ℝ)-(halfMass (mirror r) N:ℝ)) =O[atTop] _ :=
      ((bound _ bp r).sub (bound _ bp (mirror r))).congr_left (fun N=>by ring)
    have c: (fun N:ℕ=>((halfMass r N:ℂ)-(halfMass (mirror r) N:ℂ))) =O[atTop]
        (fun N:ℕ=>(N:ℝ)^(5/6:ℝ)) := by
      apply isBigO_norm_left.mp
      simpa only [←Complex.ofReal_intCast,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using isBigO_norm_left.mpr d
    exact c.const_mul_left _
  apply (IsBigO.sum (s:=Finset.univ) (fun r _=>each r)).congr_left
  intro N
  simpa [v,Finset.sum_apply] using (color_fiber_sums w N).symm

theorem color_central_limit (bound:halfDiskEstimate) {b:ℕ} (pos:0<b) (w:ZMod b→ℂ) :
    ∃L:ℂ,Tendsto (fun N:ℕ=>∑n∈range N,w (n:ZMod b)*((baseCurve ℚ).LFunction n:ℂ)/(n:ℂ)) atTop (𝓝 L) ∧
    Tendsto (fun m:ℕ=>∑n∈range ((m+1)^2),w (n:ZMod b)*((baseCurve ℚ).LFunction n:ℂ)/(n:ℂ)*((m:ℂ)/(m+1))^n) atTop (𝓝 L) := by
  obtain ⟨L,H⟩:=ordinary_at_one (r:=5/6) (c:=fun n:ℕ=>w (n:ZMod b)*((baseCurve ℚ).LFunction n:ℂ)) (by simp)
    (by norm_num) (by norm_num) (color_growth bound pos w)
  exact ⟨L,H,PowerfulEuclid.RadialLimits.conditional_cutoff H⟩

#print axioms color_fiber_sums
#print axioms color_central_limit
end PowerfulEuclid.CoefficientGrowth.GaussianShells
