import OMAReductions.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
/-! Identify the central value of each squarefree quadratic twist of residue one modulo eight with an absolutely convergent series before the rank implication. Credit: @Oceanswave. -/
namespace OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2
open Filter Topology Finset
def H1 : Prop := let W:=(⟨0,0,0,-4,0⟩:WeierstrassCurve ℚ);let a:=fun (b n:ℕ)=>(jacobiSym (n:ℤ) b:ℂ)*((W.LFunction n:ℂ)/n);
∀b:ℕ,0<b → Squarefree b → b%8=1 → ∀L:ℂ,Tendsto (fun k=>∑n∈range k,a b n) atTop (𝓝 L) → L=2*∑'n:ℕ,a b n*(Real.exp (-(Real.pi/(4*b))*(n:ℝ)):ℝ)
def H2 : Prop := let W:=(⟨0,0,0,-4,0⟩:WeierstrassCurve ℚ);let a:=fun (b n:ℕ)=>(jacobiSym (n:ℤ) b:ℂ)*((W.LFunction n:ℂ)/n);
let E:=fun b:ℕ=>(⟨0,0,0,-(2*(b:ℚ))^2,0⟩:WeierstrassCurve ℚ);
∀b:ℕ,0<b → Squarefree b → b%8=1 → (2*∑'n:ℕ,a b n*(Real.exp (-(Real.pi/(4*b))*(n:ℝ)):ℝ))≠0 → ∀P:(E b).toAffine.Point,IsOfFinAddOrder P
theorem main:H1 → H2 → OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1.H2:=by
  intro ident good b bp sq mod L ne ordinary
  exact good b bp sq mod ((ident b bp sq mod L ordinary) ▸ ne)
end OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2
