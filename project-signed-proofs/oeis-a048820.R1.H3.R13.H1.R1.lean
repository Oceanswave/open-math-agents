import OMAReductions.R_oeis_a048820_R1_H3_R13
/-! An interval that survives every subdivision must pass one numerical test. For denominators b,d and endpoint offsets L,H put m=min(b−2L,d−2H), g=d−2H−(b−2L). The test requires m>0 and min(b,d)≤2^(⌊m/|g|⌋+1)m. When it fails, the outer children on the discarded side are excluded until the inward child is also excluded. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R13_H1_R1
def H1 : Prop := let G:ℤ×ℤ×ℤ×ℤ→ℤ:=fun v=>2*v.2.2.1-2*v.2.2.2+v.2.1-v.1
  let L:ℤ×ℤ×ℤ×ℤ→ℤ×ℤ×ℤ×ℤ:=fun v=> (v.1,v.1+v.2.1,2*v.2.2.1,-G v)
  let R:ℤ×ℤ×ℤ×ℤ→ℤ×ℤ×ℤ×ℤ:=fun v=> (v.1+v.2.1,v.2.1,G v,2*v.2.2.2)
  let next:=fun v=>if G v ≤ 0 then L v else R v
  let off:=fun v=>if G v ≤ 0 then R v else L v
  let state:ℕ→ℤ×ℤ×ℤ×ℤ:=Nat.rec (1237,697,607,302) (fun _ v=>next v)
  let ok:ℤ×ℤ×ℤ×ℤ→Bool:=fun v=>decide (v.2.2.1 ≤ v.1 ∧ v.2.2.2 ≤ v.2.1)
  let dead:ℕ→ℤ×ℤ×ℤ×ℤ→Bool:=Nat.rec (fun v=> !ok v) (fun _ prev v=> !ok v || (prev (L v) && prev (R v)))
  let gap:=fun (s:ℤ×ℤ×ℤ×ℤ)=>min (s.1-2*s.2.2.1) (s.2.1-2*s.2.2.2)
  let test:=fun (s:ℤ×ℤ×ℤ×ℤ)=>0 < gap s ∧ min s.1 s.2.1 ≤ (2:ℤ)^((gap s/|G s|).toNat+1)*gap s
  ∀ n:ℕ,4096 ≤ n → test (state n) → ∃ t:ℕ,dead t (off (state n))=true

def H2 : Prop := let G:ℤ×ℤ×ℤ×ℤ→ℤ:=fun v=>2*v.2.2.1-2*v.2.2.2+v.2.1-v.1
  let L:ℤ×ℤ×ℤ×ℤ→ℤ×ℤ×ℤ×ℤ:=fun v=> (v.1,v.1+v.2.1,2*v.2.2.1,-G v)
  let R:ℤ×ℤ×ℤ×ℤ→ℤ×ℤ×ℤ×ℤ:=fun v=> (v.1+v.2.1,v.2.1,G v,2*v.2.2.2)
  let next:=fun v=>if G v ≤ 0 then L v else R v
  let off:=fun v=>if G v ≤ 0 then R v else L v
  let state:ℕ→ℤ×ℤ×ℤ×ℤ:=Nat.rec (1237,697,607,302) (fun _ v=>next v)
  let ok:ℤ×ℤ×ℤ×ℤ→Bool:=fun v=>decide (v.2.2.1 ≤ v.1 ∧ v.2.2.2 ≤ v.2.1)
  let dead:ℕ→ℤ×ℤ×ℤ×ℤ→Bool:=Nat.rec (fun v=> !ok v) (fun _ prev v=> !ok v || (prev (L v) && prev (R v)))
  let gap:=fun (s:ℤ×ℤ×ℤ×ℤ)=>min (s.1-2*s.2.2.1) (s.2.1-2*s.2.2.2)
  let test:=fun (s:ℤ×ℤ×ℤ×ℤ)=>0 < gap s ∧ min s.1 s.2.1 ≤ (2:ℤ)^((gap s/|G s|).toNat+1)*gap s
  ∀ n:ℕ,4096 ≤ n → (¬∃ t:ℕ,dead t (off (state n))=true) → test (state n)

theorem main : H1 → H2 → OMA.R_oeis_a048820_R1_H3_R13.H1:=by
  intro sufficient necessary n lower
  by_contra none
  exact none (sufficient n lower (necessary n lower none))
end OMA.R_oeis_a048820_R1_H3_R13_H1_R1
