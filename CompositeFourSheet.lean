import NormalizedQuarticSlopes
import PrimeDirection

namespace PowerfulEuclid.PrimeFactorBound.GeneralSheets
open ShortPairs
open PowerfulEuclid.Three PowerfulEuclid.Three.Directions PowerfulCRT

def validVector (B D:ℕ) (v:ℕ×ℕ) := decide (0<v.1 ∧ 0<v.2 ∧ H*(v.1+v.2)<D^3 ∧ v.1.Coprime v.2) && Direction.clear B D v.1 v.2

private theorem clash {B b D k x y t a c:ℕ} (pos:0<D) (bound:b≤B) (dv:D∣b)
    (valid:validVector B D (a,c)=true) (xp:0<x) (yp:0<y) (xh:x≤H) (yh:y≤H) (cop:x.Coprime y) (ne:x≠y)
    (eq:x^4+y^4=b^3*k^2) (cap:x^4+y^4<N) (line:x ≡ t*y [MOD D^3]) (aligned:onLine (D^3) t a c=true) : False:=by
  obtain ⟨g,ready⟩:=Bool.and_eq_true_iff.mp valid
  obtain ⟨ap,_,short,ac⟩:=of_decide_eq_true g
  obtain ⟨ax,cy⟩:=normalized ap xp cop (collinear ap yp short xh yh line aligned)
  simp only [ac.gcd_eq_one,Nat.div_one] at ax cy
  subst a;subst c
  obtain ⟨h,bv⟩:=dv
  have hp : 0<h:=by
    by_contra! no
    rw [bv,show h=0 by omega] at eq
    simp at eq;omega
  have z : (x^4+y^4)/D^3=h^3*k^2:=by rw [eq,bv,mul_pow,Nat.mul_assoc,Nat.mul_div_cancel_left _ (pow_pos pos 3)]
  have qt : squareQuotient ((x^4+y^4)/D^3) h=true:=by
    simp [squareQuotient,z,hp.ne',Nat.mul_div_cancel_left _ (pow_pos hp 3),Nat.sqrt_eq]
  have mem : h∈List.range (B/D+1):=by
    apply List.mem_range.mpr
    have cut:=(Nat.le_div_iff_mul_le pos).mpr (by simpa only [Nat.mul_comm h D,←bv] using bound : h*D≤B)
    omega
  have any_:=(List.any_eq_true).mpr ⟨h,mem,qt⟩
  simp [Direction.clear,xh.not_gt,yh.not_gt,ne,cap.not_ge,any_] at ready

def checkSheets (B D:ℕ) : List ℕ → List (ℕ×ℕ) → Bool
  | [],_=>true
  | _::_,[]=>false
  | t::ts,v::vs=> validVector B D v && onLine (D^3) t v.1 v.2 && checkSheets B D ts vs

theorem sheet_witness {B D:ℕ} {ts:List ℕ} {vs:List (ℕ×ℕ)} (ok:checkSheets B D ts vs=true)
    {t:ℕ} (mem:t∈ts) : ∃ u w:ℕ,validVector B D (u,w)=true ∧ onLine (D^3) t u w=true:=by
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

def fourSheet (B:ℕ) (a d:RootData) (z:ℕ) :=
  let c:=den a*(z%2^64)
  goodCoeff (den a) (den d) c &&
    decide (a.p≠2 ∧ d.p≠2 ∧ den a∣a.lift^4+1 ∧ den d∣d.lift^4+1) &&
    checkSheets B (a.p*d.p) (sheets a d c) [vec z 0,vec z 1,vec z 2,vec z 3]

theorem fourSheet_sound {B:ℕ} {a d:RootData} {z:ℕ} (ap:a.p.Prime) (dp:d.p.Prime)
    (pass:fourSheet B a d z=true) : Excludes B (a.p*d.p):=by
  simp only [fourSheet,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨coeff,an,dn,ar,dr⟩,checked⟩:=pass
  intro b k x y bound dv xp xy yh co eq cap
  have ppos :=Nat.mul_pos ap.pos dp.pos
  have div : (a.p*d.p)^3∣x^4+y^4:=eq ▸ (pow_dvd_pow_of_dvd dv 3).trans (dvd_mul_right _ _)
  obtain ⟨t,_,root,line⟩:=PowerfulLattice.fourth_root_slope (pow_pos ppos 3) co div
  have rt : den a*den d∣t^4+1:=by simpa only [den,Nat.mul_pow] using root
  obtain ⟨s,mem,orb⟩:=orbit_sheets ap an ar dp (decide_eq_true ⟨dp,dn,dr⟩) coeff rt
  obtain ⟨u,w,g,along⟩:=sheet_witness checked mem
  have par :=orbit_parallel rt orb (by simpa only [den,Nat.mul_pow] using along : onLine (den a*den d) s u w=true)
  change (onLine (a.p^3*d.p^3) t u w || onLine (a.p^3*d.p^3) t w u)=true at par
  rw [←Nat.mul_pow] at par
  rcases Bool.or_eq_true_iff.mp par with s|s
  · exact clash ppos bound dv g xp (xp.trans xy) (xy.le.trans yh) yh co xy.ne eq cap line s
  · have flip : validVector B (a.p*d.p) (w,u)=true:=by
      simpa only [validVector,Direction.clear,Nat.add_comm,and_assoc,and_left_comm,and_comm,Nat.coprime_comm,
        eq_comm,Bool.or_assoc,Bool.or_left_comm,Bool.or_comm] using g
    exact clash ppos bound dv flip xp (xp.trans xy) (xy.le.trans yh) yh co xy.ne eq cap line s
#print axioms fourSheet_sound
end PowerfulEuclid.PrimeFactorBound.GeneralSheets
