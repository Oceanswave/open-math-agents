import OMAReductions.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
/-! Reduce ordinary quadratic twist convergence to coefficients obtained by counting points modulo primes and applying integral Euler recurrences. Credit: @Oceanswave. -/
namespace OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
def H1 : Prop := let T:=fun p:ℕ=>if hp:p.Prime then
    letI : Fact p.Prime:=⟨hp⟩
    (p:ℤ)-((Finset.univ:Finset (ZMod p×ZMod p)).filter (fun z=>z.2^2=z.1^3-4*z.1)).card else 0;
  let V:=fun p e:ℕ=>if p=2 then (if e=0 then (1:ℤ) else 0) else
    (Nat.rec (motive:=fun _=>ℤ×ℤ) ((1:ℤ),T p) (fun _ v=>(v.2,T p*v.2-p*v.1)) e).1;
  let A:=fun n:ℕ=>if n=0 then (0:ℤ) else n.factorization.prod V;
  ∀b:ℕ,0<b → Squarefree b → b%8=1 → ∃L:ℂ,Filter.Tendsto (fun k=>∑n∈Finset.range k,(jacobiSym (n:ℤ) b:ℂ)*((A n:ℂ)/n)) Filter.atTop (nhds L)
def H2 : Prop := let T:=fun p:ℕ=>if hp:p.Prime then
    letI : Fact p.Prime:=⟨hp⟩
    (p:ℤ)-((Finset.univ:Finset (ZMod p×ZMod p)).filter (fun z=>z.2^2=z.1^3-4*z.1)).card else 0;
  let V:=fun p e:ℕ=>if p=2 then (if e=0 then (1:ℤ) else 0) else
    (Nat.rec (motive:=fun _=>ℤ×ℤ) ((1:ℤ),T p) (fun _ v=>(v.2,T p*v.2-p*v.1)) e).1;
  let A:=fun n:ℕ=>if n=0 then (0:ℤ) else n.factorization.prod V;
  ∀n:ℕ,(⟨0,0,0,-4,0⟩:WeierstrassCurve ℚ).LFunction n=A n
theorem main:H1 → H2 → OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1.H1:=by
  intro conv coefficient b pos sq res
  obtain ⟨L,limit⟩:=conv b pos sq res
  refine ⟨L,limit.congr (fun k=>Finset.sum_congr rfl (fun n _=>?_))⟩
  dsimp only
  rw [coefficient n]
end OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
