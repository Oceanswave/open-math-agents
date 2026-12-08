import OMAReductions.R_oeis_a048820_R1_H3_R15
/-! It suffices to check a fourfold denominator bound at reversals after at least five same-direction steps. The finite suffix enumeration and the implication to the parent have complete proofs. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R15_H1_R1
def H1 : Prop := let G:ℤ×ℤ×ℤ×ℤ→ℤ:=fun v=>2*v.2.2.1-2*v.2.2.2+v.2.1-v.1
  let L:ℤ×ℤ×ℤ×ℤ→ℤ×ℤ×ℤ×ℤ:=fun v=> (v.1,v.1+v.2.1,2*v.2.2.1,-G v)
  let R:ℤ×ℤ×ℤ×ℤ→ℤ×ℤ×ℤ×ℤ:=fun v=> (v.1+v.2.1,v.2.1,G v,2*v.2.2.2)
  let next:=fun v=>if G v ≤ 0 then L v else R v
  let state:ℕ→ℤ×ℤ×ℤ×ℤ:=Nat.rec (1237,697,607,302) (fun _ v=>next v)
  ∀ j:ℕ,4096 ≤ j → ((5*(state j).1 < (state j).2.1 ∧ 0<G (state j)) ∨ (5*(state j).2.1 < (state j).1 ∧ G (state j) ≤ 0)) → 4*(2:ℤ)^(16+j) < (state j).1*(state j).2.1
def H2 : Prop := let G:ℤ×ℤ×ℤ×ℤ→ℤ:=fun v=>2*v.2.2.1-2*v.2.2.2+v.2.1-v.1
  let L:ℤ×ℤ×ℤ×ℤ→ℤ×ℤ×ℤ×ℤ:=fun v=> (v.1,v.1+v.2.1,2*v.2.2.1,-G v)
  let R:ℤ×ℤ×ℤ×ℤ→ℤ×ℤ×ℤ×ℤ:=fun v=> (v.1+v.2.1,v.2.1,G v,2*v.2.2.2)
  let next:=fun v=>if G v ≤ 0 then L v else R v
  let state:ℕ→ℤ×ℤ×ℤ×ℤ:=Nat.rec (1237,697,607,302) (fun _ v=>next v)
  ∀ n:ℕ,4096 ≤ n → (state n).1*(state n).2.1 ≤ 4*(2:ℤ)^(16+n) → ∃ j:ℕ,4096 ≤ j ∧ ((5*(state j).1 < (state j).2.1 ∧ 0<G (state j)) ∨ (5*(state j).2.1 < (state j).1 ∧ G (state j) ≤ 0)) ∧ (state j).1*(state j).2.1 ≤ 4*(2:ℤ)^(16+j)

theorem main : H1 → H2 → OMA.R_oeis_a048820_R1_H3_R15.H1:=by
  intro check force n late
  by_contra! weak
  obtain ⟨j,after,ratio,bad⟩:=force n late weak
  exact (not_lt_of_ge bad) (check j after ratio)

end OMA.R_oeis_a048820_R1_H3_R15_H1_R1
