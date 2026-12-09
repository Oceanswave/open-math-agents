import OMAReductions.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
/-! Reduce ordinary central convergence to sublinear power cancellation in unweighted coefficient sums. Credit: @Oceanswave. -/

namespace OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open Filter Finset Asymptotics
def H1 : Prop := let T:=fun p:ℕ=>if hp:p.Prime then
    letI : Fact p.Prime:=⟨hp⟩
    (p:ℤ)-((Finset.univ:Finset (ZMod p×ZMod p)).filter (fun z=>z.2^2=z.1^3-4*z.1)).card else 0;
  let V:=fun p e:ℕ=>if p=2 then (if e=0 then (1:ℤ) else 0) else
    (Nat.rec (motive:=fun _=>ℤ×ℤ) ((1:ℤ),T p) (fun _ v=>(v.2,T p*v.2-p*v.1)) e).1;
  let A:=fun n:ℕ=>if n=0 then (0:ℤ) else n.factorization.prod V;
  ∀b:ℕ,0<b → Squarefree b → b%8=1 → ∃r:ℝ,0≤r ∧ r<1 ∧
    (fun n:ℕ=>∑k∈Icc 0 n,(jacobiSym (k:ℤ) b:ℂ)*(A k:ℂ)) =O[atTop] (fun n:ℕ=>(n:ℝ)^r)
def H2 : Prop := ∀c:ℕ→ℂ,c 0=0 → ∀r:ℝ,0≤r → r<1 →
    ((fun n:ℕ=>∑k∈Icc 0 n,c k) =O[atTop] (fun n:ℕ=>(n:ℝ)^r)) →
    ∃L:ℂ,Tendsto (fun n:ℕ=>∑k∈range n,c k/(k:ℂ)) atTop (nhds L)
theorem main:H1 → H2 → OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1:=by
  intro cancel bridge b pos sq res
  obtain ⟨r,hr,lt,growth⟩:=cancel b pos sq res
  obtain ⟨L,lim⟩:=bridge _ (by simp) r hr lt growth
  refine ⟨L,lim.congr (fun n=>sum_congr rfl (fun k _=>?_))⟩
  dsimp only
  rw [mul_div_assoc]
end OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
