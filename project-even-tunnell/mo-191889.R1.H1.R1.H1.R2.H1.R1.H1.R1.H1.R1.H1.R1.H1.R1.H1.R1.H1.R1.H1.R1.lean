import OMAReductions.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
/-! Deduce cancellation of the signed disk sum from reflected residue-class pairs and a translated half-disk estimate. Credit: @Oceanswave. -/
namespace OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open Filter Finset Asymptotics
def H1 : Prop := let P:=fun (L:ℕ) (r:ZMod L × ZMod L) (N:ℕ)=>
    let T:=(((Icc (-(N:ℤ)) (N:ℤ)) ×ˢ (Icc (-(N:ℤ)) (N:ℤ))).image
      (fun v:ℤ×ℤ=>(⟨v.1,v.2⟩:GaussianInt))).filter (fun z=>z.norm≤(N:ℤ));
    ∑z ∈ T.filter (fun z=>((z.re:ZMod L),(z.im:ZMod L))=r),max z.re 0;
  let V:=fun (L N:ℕ)=>(2/3:ℝ)*(Real.sqrt N)^3/(L:ℝ)^2;
  ∀L:ℕ,0<L → ∀r:ZMod L × ZMod L,(fun N:ℕ=>(P L r N:ℝ)-V L N) =O[atTop] (fun N:ℕ=>(N:ℝ)^(5/6:ℝ))
def H2 : Prop := let S:=fun n:ℕ=>
    ((((Icc (-(n:ℤ)) (n:ℤ)) ×ˢ (Icc (-(n:ℤ)) (n:ℤ))).image
      (fun v:ℤ×ℤ=>(⟨v.1,v.2⟩:GaussianInt))).filter (fun z=>z.norm=(n:ℤ) ∧ (z.re%4=1 ∧ z.im%2=0)));
  let D:=fun N:ℕ=>(range (N+1)).biUnion S;
  let P:=fun (L:ℕ) (r:ZMod L × ZMod L) (N:ℕ)=>
    let T:=(((Icc (-(N:ℤ)) (N:ℤ)) ×ˢ (Icc (-(N:ℤ)) (N:ℤ))).image
      (fun v:ℤ×ℤ=>(⟨v.1,v.2⟩:GaussianInt))).filter (fun z=>z.norm≤(N:ℤ));
    ∑z ∈ T.filter (fun z=>((z.re:ZMod L),(z.im:ZMod L))=r),max z.re 0;
  let W:=fun (b:ℕ) (r:ZMod (4*b) × ZMod (4*b))=>
    let z:GaussianInt:=⟨(r.1.val:ℤ),(r.2.val:ℤ)⟩;
    if z.re%4=1 ∧ z.im%2=0 then jacobiSym z.norm b else 0;
  ∀(b:ℕ) [NeZero (4*b)] (N:ℕ),∑z∈D N,jacobiSym z.norm b*z.re = ∑ r:ZMod (4*b) × ZMod (4*b),W b r*(P (4*b) r N - P (4*b) (-r.1,r.2) N)
theorem main : H1 → H2 → OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro bound formula b hb _ _
  let P:=fun (L:ℕ) (r:ZMod L × ZMod L) (N:ℕ)=>
    let T:=(((Icc (-(N:ℤ)) (N:ℤ)) ×ˢ (Icc (-(N:ℤ)) (N:ℤ))).image
      (fun v:ℤ×ℤ=>(⟨v.1,v.2⟩:GaussianInt))).filter (fun z=>z.norm≤(N:ℤ));
    ∑z ∈ T.filter (fun z=>((z.re:ZMod L),(z.im:ZMod L))=r),max z.re 0
  let V:=fun (L N:ℕ)=>(2/3:ℝ)*(Real.sqrt N)^3/(L:ℝ)^2
  let W:=fun (b:ℕ) (r:ZMod (4*b) × ZMod (4*b))=>
    let z:GaussianInt:=⟨(r.1.val:ℤ),(r.2.val:ℤ)⟩;
    if z.re%4=1 ∧ z.im%2=0 then jacobiSym z.norm b else 0
  let S:=fun n:ℕ=>
    ((((Icc (-(n:ℤ)) (n:ℤ)) ×ˢ (Icc (-(n:ℤ)) (n:ℤ))).image
      (fun v:ℤ×ℤ=>(⟨v.1,v.2⟩:GaussianInt))).filter (fun z=>z.norm=(n:ℤ) ∧ (z.re%4=1 ∧ z.im%2=0)))
  let D:=fun N:ℕ=>(range (N+1)).biUnion S
  change ∀L:ℕ,0<L → ∀r:ZMod L × ZMod L,(fun N:ℕ=>(P L r N:ℝ)-V L N) =O[atTop] (fun N:ℕ=>(N:ℝ)^(5/6:ℝ)) at bound
  change ∀(b:ℕ) [NeZero (4*b)] (N:ℕ),∑z∈D N,jacobiSym z.norm b*z.re = ∑ r:ZMod (4*b) × ZMod (4*b),W b r*(P (4*b) r N - P (4*b) (-r.1,r.2) N) at formula
  refine ⟨5/6,by norm_num,by norm_num,?_⟩
  change (fun N:ℕ=>∑z∈D N,(jacobiSym z.norm b:ℂ)*(z.re:ℂ)) =O[atTop] _
  have pos:0<4*b:=by omega
  letI : NeZero (4*b):=⟨pos.ne'⟩
  let term:=fun (r:ZMod (4*b) × ZMod (4*b)) (N:ℕ)=>
    (W b r:ℝ)*((P (4*b) r N:ℝ)-(P (4*b) (-r.1,r.2) N:ℝ))
  have each (r:ZMod (4*b) × ZMod (4*b)) : term r =O[atTop] (fun N:ℕ=>(N:ℝ)^(5/6:ℝ)) := by
    have diff: (fun N:ℕ=>(P (4*b) r N:ℝ)-(P (4*b) (-r.1,r.2) N:ℝ)) =O[atTop] _ :=
      ((bound _ pos r).sub (bound _ pos (-r.1,r.2))).congr_left (fun N=>by ring)
    exact diff.const_mul_left _
  have all : (fun N:ℕ=>∑r,term r N) =O[atTop] (fun N:ℕ=>(N:ℝ)^(5/6:ℝ)) :=
    (IsBigO.sum (s:=Finset.univ) (fun r _=>each r)).congr_left (fun N=>by simp only [Finset.sum_apply])
  have complex : (fun N:ℕ=>((∑r,term r N:ℝ):ℂ)) =O[atTop] (fun N:ℕ=>(N:ℝ)^(5/6:ℝ)) := by
    apply isBigO_norm_left.mp
    simpa only [Complex.norm_real,Real.norm_eq_abs] using isBigO_norm_left.mpr all
  apply complex.congr_left
  intro N
  have H:=congrArg (fun a:ℤ=>(a:ℂ)) (formula b N)
  push_cast at H
  simpa [term] using H.symm
end OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
