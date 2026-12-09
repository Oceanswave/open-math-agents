import OMAReductions.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
/-! Reduce the central coefficient estimate to cancellation over explicitly normalized Gaussian lattice points. Credit: @Oceanswave. -/
namespace OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open Filter Finset Asymptotics
def H1 : Prop := let S:=fun n:ℕ=>
    ((((Icc (-(n:ℤ)) (n:ℤ)) ×ˢ (Icc (-(n:ℤ)) (n:ℤ))).image
      (fun v:ℤ×ℤ=>(⟨v.1,v.2⟩:GaussianInt))).filter (fun z=>z.norm=(n:ℤ) ∧ (z.re%4=1 ∧ z.im%2=0)));
  let D:=fun N:ℕ=>(range (N+1)).biUnion S;
  ∀b:ℕ,0<b → Squarefree b → b%8=1 → ∃r:ℝ,0≤r ∧ r<1 ∧
    (fun n:ℕ=>∑z∈D n,(jacobiSym z.norm b:ℂ)*(z.re:ℂ)) =O[atTop] (fun n:ℕ=>(n:ℝ)^r)
def H2 : Prop := let T:=fun p:ℕ=>if hp:p.Prime then
    letI : Fact p.Prime:=⟨hp⟩
    (p:ℤ)-((Finset.univ:Finset (ZMod p×ZMod p)).filter (fun z=>z.2^2=z.1^3-4*z.1)).card else 0;
  let V:=fun p e:ℕ=>if p=2 then (if e=0 then (1:ℤ) else 0) else
    (Nat.rec (motive:=fun _=>ℤ×ℤ) ((1:ℤ),T p) (fun _ v=>(v.2,T p*v.2-p*v.1)) e).1;
  let A:=fun n:ℕ=>if n=0 then (0:ℤ) else n.factorization.prod V;
  let S:=fun n:ℕ=>
    ((((Icc (-(n:ℤ)) (n:ℤ)) ×ˢ (Icc (-(n:ℤ)) (n:ℤ))).image
      (fun v:ℤ×ℤ=>(⟨v.1,v.2⟩:GaussianInt))).filter (fun z=>z.norm=(n:ℤ) ∧ (z.re%4=1 ∧ z.im%2=0)));
  let D:=fun N:ℕ=>(range (N+1)).biUnion S;
  ∀b n:ℕ,(∑k∈Icc 0 n,(jacobiSym (k:ℤ) b:ℂ)*(A k:ℂ))=∑z∈D n,(jacobiSym z.norm b:ℂ)*(z.re:ℂ)
theorem main:H1 → H2 → OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1:=by
  intro bound formula b pos sq ar
  obtain ⟨r,hr,lt,G⟩:=bound b pos sq ar
  refine ⟨r,hr,lt,?_⟩
  exact G.congr_left (fun n=>(formula b n).symm)
end OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
