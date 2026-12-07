import OMAReductions.R_oeis_a048820_R1_H3_R13_H1_R1
/-! At a possible split, six integer inequalities detect a further crossing or discard the interval. In the undecided case only ten specified outward children can survive. The remaining hypothesis asks for extinction on those children. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R13_H1_R1_H1_R1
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
  let flags:=fun (c:ℤ) (positive:Bool) (s:(ℤ×ℤ×ℤ×ℤ))=>
    let m:=gap s
    let g:=|G s|
    let e:=if G s ≤ 0 then s.2.1 else s.1
    let q:=s.1+s.2.1
    let t:ℕ:=(m/g).toNat
    [0,1,t-3,t-2,t-1,t].any (fun i=>decide (i ≤ t ∧ (positive=true → 0 < i) ∧ e+(i:ℤ)*q ≤ c*(2:ℤ)^i*(m-(i:ℤ)*g)))
  let close:=fun (s:(ℤ×ℤ×ℤ×ℤ))=>
    let m:=gap s
    let g:=|G s|
    let e:=if G s ≤ 0 then s.2.1 else s.1
    let q:=s.1+s.2.1
    let t:ℕ:=(m/g).toNat
    flags 1 true s=false ∧ (flags 2 false s=true →
      ∀ i:ℕ,i ≤ t → i∈[0,1,t-7,t-6,t-5,t-4,t-3,t-2,t-1,t] →
        ∃ d:ℕ,dead d (L (e+i*q,q,e+i*q+2^i*((i:ℤ)*g-m),-(2:ℤ)^i*g))=true)
  ∀ n:ℕ,4096 ≤ n → test (state n) → close (state n)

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
  let flags:=fun (c:ℤ) (positive:Bool) (s:(ℤ×ℤ×ℤ×ℤ))=>
    let m:=gap s
    let g:=|G s|
    let e:=if G s ≤ 0 then s.2.1 else s.1
    let q:=s.1+s.2.1
    let t:ℕ:=(m/g).toNat
    [0,1,t-3,t-2,t-1,t].any (fun i=>decide (i ≤ t ∧ (positive=true → 0 < i) ∧ e+(i:ℤ)*q ≤ c*(2:ℤ)^i*(m-(i:ℤ)*g)))
  let close:=fun (s:(ℤ×ℤ×ℤ×ℤ))=>
    let m:=gap s
    let g:=|G s|
    let e:=if G s ≤ 0 then s.2.1 else s.1
    let q:=s.1+s.2.1
    let t:ℕ:=(m/g).toNat
    flags 1 true s=false ∧ (flags 2 false s=true →
      ∀ i:ℕ,i ≤ t → i∈[0,1,t-7,t-6,t-5,t-4,t-3,t-2,t-1,t] →
        ∃ d:ℕ,dead d (L (e+i*q,q,e+i*q+2^i*((i:ℤ)*g-m),-(2:ℤ)^i*g))=true)
  ∀ n:ℕ,0 < gap (state n) → close (state n) → ∃ d:ℕ,dead d (off (state n))=true

theorem main : H1 → H2 → OMA.R_oeis_a048820_R1_H3_R13_H1_R1.H1:=by
  intro tests sufficient n late cond
  exact sufficient n cond.1 (tests n late cond)
end OMA.R_oeis_a048820_R1_H3_R13_H1_R1_H1_R1
