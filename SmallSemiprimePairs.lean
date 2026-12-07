import DivisorBand
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three

def examine (a d : RootData) :=
  let b:=a.p*d.p
  if a.p<d.p ∧ 1520417≤b ∧ b%16=1 then pairCheck b a d else true

def tile (small high : List RootData) := small.all fun a=>high.all (examine a)

theorem tile_sound {small high : List RootData} (checked : tile small high=true)
    {a d : RootData} (ma : a∈small) (md : d∈high) (ap : a.p.Prime) (dp : d.p.Prime)
    (lt : a.p<d.p) (large : 1520417≤a.p*d.p) (shape : (a.p*d.p)%16=1) :
    Excludes (a.p*d.p) (a.p*d.p) := by
  have yes:=List.all_eq_true.mp (List.all_eq_true.mp checked a ma) d md
  simp only [examine,if_pos (And.intro lt (And.intro large shape))] at yes
  exact pair_sound ap dp yes
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime

