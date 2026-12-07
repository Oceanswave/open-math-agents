import NormalizedQuarticSlopes
open private PowerfulEuclid.PrimeFactorBound.ShortPairs.clash from ShortPairRows
namespace PowerfulEuclid.PrimeFactorBound.ShortPairs
open PowerfulEuclid.Three PowerfulEuclid.Three.Directions PowerfulCRT

def checkSheets (D:ℕ) : List ℕ → List (ℕ×ℕ) → Bool
  | [],_=>true
  | _::_,[]=>false
  | t::ts,v::vs=> guard D v && onLine (D^3) t v.1 v.2 && checkSheets D ts vs

theorem sheet_witness {D:ℕ} {ts:List ℕ} {vs:List (ℕ×ℕ)} (ok:checkSheets D ts vs=true)
    {t:ℕ} (mem:t∈ts) : ∃ u w:ℕ,guard D (u,w)=true ∧ onLine (D^3) t u w=true:=by
  induction ts generalizing vs with
  | nil=>simp at mem
  | cons head tail ih=>
    cases vs with
    | nil=>simp [checkSheets] at ok
    | cons v vs=>
      obtain ⟨⟨g,l⟩,next⟩:=Bool.and_eq_true_iff.mp ok |> fun h=>And.intro (Bool.and_eq_true_iff.mp h.1) h.2
      rcases List.mem_cons.mp mem with rfl|m
      · exact ⟨v.1,v.2,g,l⟩
      · exact ih next m

def fourSheet (a d:RootData) (z:ℕ) :=
  let c:=den a*(z%2^64)
  goodCoeff (den a) (den d) c &&
    decide (a.p≠2 ∧ d.p≠2 ∧ den a∣a.lift^4+1 ∧ den d∣d.lift^4+1) &&
    checkSheets (a.p*d.p) (sheets a d c) [vec z 0,vec z 1,vec z 2,vec z 3]

theorem fourSheet_sound {a d:RootData} {z:ℕ} (ap:a.p.Prime) (dp:d.p.Prime)
    (pass:fourSheet a d z=true) : Excludes (a.p*d.p) (a.p*d.p):=by
  simp only [fourSheet,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨coeff,an,dn,ar,dr⟩,checked⟩:=pass
  intro b k x y bound dv xp xy yh co eq cap
  have bp : 0<b:=by
    by_contra! h
    rw [show b=0 by omega] at eq
    simp at eq;omega
  have same : b=a.p*d.p:=le_antisymm bound (Nat.le_of_dvd bp dv)
  subst b
  have ppos :=Nat.mul_pos ap.pos dp.pos
  have div : (a.p*d.p)^3∣x^4+y^4:=eq ▸ dvd_mul_right _ _
  obtain ⟨t,_,root,line⟩:=PowerfulLattice.fourth_root_slope (pow_pos ppos 3) co div
  have rt : den a*den d∣t^4+1:=by simpa only [den,Nat.mul_pow] using root
  obtain ⟨s,mem,orb⟩:=orbit_sheets ap an ar dp (decide_eq_true ⟨dp,dn,dr⟩) coeff rt
  obtain ⟨u,w,g,along⟩:=sheet_witness checked mem
  have par :=orbit_parallel rt orb (by simpa only [den,Nat.mul_pow] using along : onLine (den a*den d) s u w=true)
  change (onLine (a.p^3*d.p^3) t u w || onLine (a.p^3*d.p^3) t w u)=true at par
  rw [←Nat.mul_pow] at par
  rcases Bool.or_eq_true_iff.mp par with s|s
  · exact PowerfulEuclid.PrimeFactorBound.ShortPairs.clash g xp (xp.trans xy) (xy.le.trans yh) yh co xy.ne eq cap line s
  · have flip : guard (a.p*d.p) (w,u)=true:=by
      simpa only [guard,Nat.add_comm,and_assoc,and_left_comm,and_comm,Nat.coprime_comm,
        eq_comm,Bool.or_assoc,Bool.or_left_comm,Bool.or_comm] using g
    exact PowerfulEuclid.PrimeFactorBound.ShortPairs.clash flip xp (xp.trans xy) (xy.le.trans yh) yh co xy.ne eq cap line s
#print axioms fourSheet_sound
end PowerfulEuclid.PrimeFactorBound.ShortPairs
