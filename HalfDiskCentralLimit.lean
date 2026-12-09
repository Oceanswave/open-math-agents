import PeriodicGaussianWeights
import OrdinaryDirichletLimit

namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Asymptotics Filter Finset Topology

/-- The main term in the sum of the positive real coordinates of one residue class. -/
noncomputable def volumeTerm (L N : ℕ) : ℝ :=
  (2/3:ℝ) * (Real.sqrt N)^3 / (L:ℝ)^2

/-- The translated half-disk estimate, with the squared radius as argument. -/
def halfDiskEstimate : Prop := ∀ L:ℕ, 0<L → ∀r:Residues L,
  (fun N:ℕ=>(halfMass r N:ℝ) - volumeTerm L N) =O[atTop] (fun N:ℕ=>(N:ℝ)^(5/6:ℝ))

theorem central_disk_growth (bound:halfDiskEstimate) {b:ℕ} (hb:0<b) :
    (fun N:ℕ=>∑ z∈disk N,(jacobiSym z.norm b:ℂ)*(z.re:ℂ)) =O[atTop]
      (fun N:ℕ=>(N:ℝ)^(5/6:ℝ)) := by
  have pos:0<4*b:=by omega
  letI : NeZero (4*b) := ⟨pos.ne'⟩
  let term := fun (r:Residues (4*b)) (N:ℕ)=>
    (twistWeight b (representative r):ℝ) * ((halfMass r N:ℝ) - (halfMass (mirror r) N:ℝ))
  have each (r:Residues (4*b)) : (term r) =O[atTop] (fun N:ℕ=>(N:ℝ)^(5/6:ℝ)) := by
    have diff := (bound _ pos r).sub (bound _ pos (mirror r))
    have same : (fun N:ℕ=>(halfMass r N:ℝ)-(halfMass (mirror r) N:ℝ)) =O[atTop]
        (fun N:ℕ=>(N:ℝ)^(5/6:ℝ)) := diff.congr_left (fun N => by ring)
    exact same.const_mul_left _
  have all : (fun N:ℕ=>∑r:Residues (4*b),term r N) =O[atTop] (fun N:ℕ=>(N:ℝ)^(5/6:ℝ)) := by
    exact (IsBigO.sum (s:=Finset.univ) (fun r _=>each r)).congr_left (fun N => by simp only [Finset.sum_apply])
  have result : (fun N:ℕ=>((∑r:Residues (4*b),term r N:ℝ):ℂ)) =O[atTop]
      (fun N:ℕ=>(N:ℝ)^(5/6:ℝ)) := by
    apply isBigO_norm_left.mp
    simpa only [Complex.norm_real,Real.norm_eq_abs] using isBigO_norm_left.mpr all
  apply result.congr_left
  intro N
  have H:=congrArg (fun a:ℤ=>(a:ℂ)) (weighted_fibers (b:=b) N)
  push_cast at H
  simpa [term] using H.symm

theorem central_twist_growth (bound:halfDiskEstimate) {b:ℕ} (hb:0<b) :
    (fun N:ℕ=>∑ k∈Icc 0 N,(jacobiSym (k:ℤ) b:ℂ)*((baseCurve ℚ).LFunction k:ℂ)) =O[atTop]
      (fun N:ℕ=>(N:ℝ)^(5/6:ℝ)) := by
  apply (central_disk_growth bound hb).congr_left
  intro N
  have E := congrArg (fun a:ℤ=>(a:ℂ)) (weighted_disk (fun k=>jacobiSym (k:ℤ) b) N)
  push_cast at E
  simpa only [Nat.range_succ_eq_Icc_zero,Int.toNat_of_nonneg (GaussianInt.norm_nonneg _)] using E.symm

theorem central_twist_converges (bound:halfDiskEstimate) {b:ℕ} (hb:0<b) :
    ∃ L:ℂ,Tendsto (fun N:ℕ=>∑k∈range N,
      (jacobiSym (k:ℤ) b:ℂ)*((baseCurve ℚ).LFunction k:ℂ)/(k:ℂ)) atTop (𝓝 L) := by
  apply ordinary_at_one (r:=5/6) _ (by norm_num) (by norm_num) (central_twist_growth bound hb)
  simp

#print axioms central_disk_growth
#print axioms central_twist_converges
end PowerfulEuclid.CoefficientGrowth.GaussianShells
