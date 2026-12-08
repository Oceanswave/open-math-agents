import OMAReductions.R_oeis_a048820_R1_H3_R16
/-! The logarithmic approximation of the extremal fixed points was studied by Gayfulin and Shulga, Acta Arith. 195 (2020), Theorem 3. Here an explicit denominator-dependent constant follows from Fibonacci growth and the two fans adjacent to a rational vertex. Formalization: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R16_H1_R2
open OMA.S_oeis_a048820 Set
def H1 : Prop := let depth:=fun q:ℕ=>Nat.find (show ∃d:ℕ,q≤Nat.fib (d+2) from ⟨q+5,(show q≤q+5+2 by omega).trans (Nat.le_fib_self (by omega))⟩)
  let age:=fun q:ℕ=>let m:=2*(Nat.log 2 q+1)-depth q;m+2*(Nat.log 2 (m+4)+1)+4
  let sep:=fun x:ℝ=>∀p q:ℕ,0<p → p<q → p.Coprime q → (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7) →
    1≤((age q:ℝ)+4)*(q:ℝ)^2*|x-(p:ℝ)/q|
  ∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∀ l∈Ioo (5/12:ℝ) (3/7),∀ u∈Ioo (5/12:ℝ) (3/7), f l=l → f u=u → sep l → sep u → l=u

def H2 : Prop := let depth:=fun q:ℕ=>Nat.find (show ∃d:ℕ,q≤Nat.fib (d+2) from ⟨q+5,(show q≤q+5+2 by omega).trans (Nat.le_fib_self (by omega))⟩)
  let age:=fun q:ℕ=>let m:=2*(Nat.log 2 q+1)-depth q;m+2*(Nat.log 2 (m+4)+1)+4
  let sep:=fun x:ℝ=>∀p q:ℕ,0<p → p<q → p.Coprime q → (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7) →
    1≤((age q:ℝ)+4)*(q:ℝ)^2*|x-(p:ℝ)/q|
  ∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∃ l u:ℝ,l∈Ioo (5/12:ℝ) (3/7) ∧ u∈Ioo (5/12:ℝ) (3/7) ∧
    f l=l ∧ f u=u ∧ sep l ∧ sep u ∧ ∀ x∈Icc (5/12:ℝ) (3/7),f x=x → l≤x ∧ x≤u

theorem main:H1 → H2 → OMA.R_oeis_a048820_R1_H3_R16.H1:=by
  intro uniq bounds f hf x hx y hy fx fy _ _
  obtain ⟨l,u,hl,hu,fl,fu,sl,su,cover⟩:=bounds f hf
  have eq:=uniq f hf l hl u hu fl fu sl su
  have bx:=cover x ⟨hx.1.le,hx.2.le⟩ fx
  have by_:=cover y ⟨hy.1.le,hy.2.le⟩ fy
  linarith only [bx.1,bx.2,by_.1,by_.2,eq]
end OMA.R_oeis_a048820_R1_H3_R16_H1_R2
