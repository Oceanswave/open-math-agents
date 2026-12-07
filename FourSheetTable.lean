import FourSheetSieve
namespace PowerfulEuclid.PrimeFactorBound.ShortPairs
open PowerfulEuclid.Three

def passCode (C:ℕ) (a d:RootData) (z:ℕ) :=
  if a.p<d.p ∧ 1520417≤a.p*d.p ∧ (a.p*d.p)%16=1 ∧ a.p*d.p≤C then
    if z=0 then pairCheck (a.p*d.p) a d else fourSheet a d z
  else true

def lineTable (C:ℕ) (d:RootData) : List RootData → List ℕ → Bool
  | [],_=>true
  | _::_,[]=>false
  | a::as_,z::zs=> passCode C a d z && lineTable C d as_ zs

def rectTable (C:ℕ) (as_:List RootData) : List RootData → List (List ℕ) → Bool
  | [],_=>true
  | _::_,[]=>false
  | d::ds,z::zs=> lineTable C d as_ z && rectTable C as_ ds zs

private theorem line_sound {C:ℕ} {d a:RootData} {A:List RootData} {cs:List ℕ}
    (ok:lineTable C d A cs=true) (ma:a∈A) : ∃ z:ℕ,passCode C a d z=true:=by
  induction A generalizing cs with
  | nil=>simp at ma
  | cons h t ih=>
    cases cs with
    | nil=>simp [lineTable] at ok
    | cons z zs=>
      obtain ⟨p,q⟩:=Bool.and_eq_true_iff.mp ok
      rcases List.mem_cons.mp ma with rfl|m
      · exact ⟨z,p⟩
      · exact ih q m

theorem rect_sound {C:ℕ} {d a:RootData} {A D:List RootData} {cs:List (List ℕ)}
    (ok:rectTable C A D cs=true) (ma:a∈A) (md:d∈D) (ap:a.p.Prime) (dp:d.p.Prime)
    (lt:a.p<d.p) (big:1520417≤a.p*d.p) (shape:(a.p*d.p)%16=1) (cap:a.p*d.p≤C) :
    Excludes (a.p*d.p) (a.p*d.p):=by
  have someLine : ∃ zs:List ℕ,lineTable C d A zs=true:=by
    induction D generalizing cs with
    | nil=>simp at md
    | cons h t ih=>
      cases cs with
      | nil=>simp [rectTable] at ok
      | cons z zs=>
        obtain ⟨p,q⟩:=Bool.and_eq_true_iff.mp ok
        rcases List.mem_cons.mp md with rfl|m
        · exact ⟨z,p⟩
        · exact ih q m
  obtain ⟨zs,hl⟩:=someLine
  obtain ⟨z,h⟩:=line_sound hl ma
  simp only [passCode,if_pos (And.intro lt (And.intro big (And.intro shape cap)))] at h
  split at h
  · exact pair_sound ap dp h
  · exact fourSheet_sound ap dp h
#print axioms rect_sound
end PowerfulEuclid.PrimeFactorBound.ShortPairs
