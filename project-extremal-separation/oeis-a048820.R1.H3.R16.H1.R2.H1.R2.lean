import OMAReductions.R_oeis_a048820_R1_H3_R16_H1_R2
/-! One rational height per binary prefix suffices for this uniqueness reduction. The least denominator has a determinant-one Farey certificate. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R2
open OMA.S_oeis_a048820 Set
def H1 : Prop := let good:=fun x:ℝ => ∀ N:ℕ,16≤N → (let M:=2^N; let i:=⌊(2:ℝ)^N*x⌋₊;
    let hit:=fun q:ℕ=>0<q ∧ i*q≤M*((i+1)*q/M);
    ∀ q:ℕ,hit q → (∀ w:ℕ,hit w → q≤w) →
      (let D:=max 12 (Nat.log 2 q+1); M≤(D+2*(Nat.log 2 (D+4)+1)+8)*q^2));
  ∀f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∀l∈Ioo (5/12:ℝ) (3/7),∀u∈Ioo (5/12:ℝ) (3/7),
    f l=l → f u=u → good l → good u → l=u
def H2 : Prop := let depth:=fun q:ℕ=>Nat.find (show ∃d:ℕ,q≤Nat.fib (d+2) from ⟨q+5,(show q≤q+5+2 by omega).trans (Nat.le_fib_self (by omega))⟩)
  let age:=fun q:ℕ=>let m:=2*(Nat.log 2 q+1)-depth q;m+2*(Nat.log 2 (m+4)+1)+4
  let sep:=fun x:ℝ=>∀p q:ℕ,0<p → p<q → p.Coprime q → (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7) →
    1≤((age q:ℝ)+4)*(q:ℝ)^2*|x-(p:ℝ)/q|
  let good:=fun x:ℝ => ∀ N:ℕ,16≤N → (let M:=2^N; let i:=⌊(2:ℝ)^N*x⌋₊;
    let hit:=fun q:ℕ=>0<q ∧ i*q≤M*((i+1)*q/M);
    ∀ q:ℕ,hit q → (∀ w:ℕ,hit w → q≤w) →
      (let D:=max 12 (Nat.log 2 q+1); M≤(D+2*(Nat.log 2 (D+4)+1)+8)*q^2));
  ∀f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∀x∈Ioo (5/12:ℝ) (3/7),f x=x → sep x → good x
theorem main:H1 → H2 → OMA.R_oeis_a048820_R1_H3_R16_H1_R2.H1:=by
  intro only_ height f hf l wl u wu fl fu sl su
  exact only_ f hf l wl u wu fl fu (height f hf l wl fl sl) (height f hf u wu fu su)
end OMA.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R2
