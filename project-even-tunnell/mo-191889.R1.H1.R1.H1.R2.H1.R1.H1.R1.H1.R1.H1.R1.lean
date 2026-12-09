import OMAReductions.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1
import Mathlib
/-! Identify the ordinary central quadratic twist series with its square-truncated radial limit by conditional Abel convergence. Credit: @Oceanswave. -/
namespace OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1
def H1 : Prop := let W:=(⟨0,0,0,-4,0⟩:WeierstrassCurve ℚ);let a:=fun (b n:ℕ)=>(jacobiSym (n:ℤ) b:ℂ)*((W.LFunction n:ℂ)/n);
  ∀b:ℕ,0<b → Squarefree b → b%8=1 → ∃L:ℂ,Filter.Tendsto (fun k=>∑n∈Finset.range k,a b n) Filter.atTop (nhds L)
def H2 : Prop := let W:=(⟨0,0,0,-4,0⟩:WeierstrassCurve ℚ);let a:=fun (b n:ℕ)=>(jacobiSym (n:ℤ) b:ℂ)*((W.LFunction n:ℂ)/n);
  let E:=fun b:ℕ=>(⟨0,0,0,-(2*(b:ℚ))^2,0⟩:WeierstrassCurve ℚ);
  ∀b:ℕ,0<b → Squarefree b → b%8=1 → ∀L:ℂ,L≠0 → Filter.Tendsto (fun k=>∑n∈Finset.range k,a b n) Filter.atTop (nhds L) → ∀P:(E b).toAffine.Point,IsOfFinAddOrder P
def H3 : Prop := ∀(a:ℕ→ℂ) (L:ℂ),Filter.Tendsto (fun k=>∑n∈Finset.range k,a n) Filter.atTop (nhds L) →
  Filter.Tendsto (fun m=>∑n∈Finset.range ((m+1)^2),a n*((m:ℂ)/(m+1))^n) Filter.atTop (nhds L)
theorem main:H1 → H2 → H3 → OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1.H1:=by
  intro conv rank abel b pos sq res ⟨T,nonzero,rad⟩
  let W:=(⟨0,0,0,-4,0⟩:WeierstrassCurve ℚ)
  let a:=fun (b n:ℕ)=>(jacobiSym (n:ℤ) b:ℂ)*((W.LFunction n:ℂ)/n)
  obtain ⟨L,ord⟩:=conv b pos sq res
  have same:=abel (a b) L ord
  have val:T=L:=tendsto_nhds_unique (rad.congr (fun m=>Finset.sum_congr rfl (fun n _=>by dsimp [a,W];ring))) same
  exact rank b pos sq res L (val ▸ nonzero) ord
end OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1
