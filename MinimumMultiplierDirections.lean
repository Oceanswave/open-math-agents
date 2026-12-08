import MinimumRepresentation
import Directions
open private PowerfulEuclid.EqualityCase.prime73993169 PowerfulEuclid.EqualityCase.prime338837713 from MinimumRepresentation
namespace PowerfulEuclid.EqualityCase.MinimumMultiplier
open PowerfulEuclid.Three PowerfulEuclid.Three.Directions PowerfulCRT
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000

def nextT:ℕ:=858813503643924871898517336921121
def nextX:ℕ:=201265570107674
def nextY:ℕ:=226935841296489503
def boxH:ℕ:=226935841296524603
private def r1:=signs (1022:ZMod (17^3))
private def r2:=signs (1774713917823331:ZMod (73993169^2))
private def r3:=signs (25579076760763499:ZMod (338837713^2))
private def r12:=fusion (17^3) (73993169^2) 25546298947719509627 r1 r2
def rootList:=fusion (17^3*73993169^2) (338837713^2) 3058183971139124524160788801778988491 r12 r3

private theorem coverPower {p e : ℕ} (prime : p.Prime) (odd : p≠2) (ep:0<e) (r : ZMod (p^e))
    (valid : r^4= -1) : Covers (p^e) (signs r) := by
  letI : NeZero (p^e) := ⟨pow_ne_zero _ prime.ne_zero⟩
  intro x hx
  have zero := (ZMod.natCast_eq_zero_iff (x^4+1) (p^e)).mpr hx
  push_cast at zero
  have root : (x:ZMod (p^e))^4= -1 := by linear_combination zero
  rcases PowerfulHensel.four_roots_prime_power prime odd ep root valid with h|h|h|h <;>
    have e := congrArg ZMod.val h <;> rw [ZMod.val_natCast] at e <;> simp [signs,e]

theorem rootList_complete:Covers minimum rootList:=by
  change Covers ((17^3*73993169^2)*338837713^2) _
  apply fusion_covers (by decide +kernel : goodCoeff (17^3*73993169^2) (338837713^2) 3058183971139124524160788801778988491=true)
  · apply fusion_covers (by decide +kernel : goodCoeff (17^3) (73993169^2) 25546298947719509627=true)
    · exact coverPower (by decide : Nat.Prime 17) (by decide) (by decide) (1022:ZMod (17^3)) (by decide +kernel)
    · exact coverPower PowerfulEuclid.EqualityCase.prime73993169 (by decide) (by decide) (1774713917823331:ZMod (73993169^2)) (by decide +kernel)
  · exact coverPower PowerfulEuclid.EqualityCase.prime338837713 (by decide) (by decide) (25579076760763499:ZMod (338837713^2)) (by decide +kernel)

def shortDirections:List (ℕ×ℕ):=[
  (427511122,1322049209),
  (1322049209,427511122),
  (2100362142386,6495227763817),
  (6495227763817,2100362142386),
  (201265570107674,226935841296489503),
  (226935841296489503,201265570107674),
  (285220844499867008,1297083105547946243),
  (303543567307853168,422977831227103613),
  (422977831227103613,303543567307853168),
  (458479433019527812,1492302493293301417),
  (470047548745124593,1660161792904698749),
  (479471487744261156,1460691886630298593),
  (496081953989629654,633866486193403255),
  (594166556884300882,1441929536500772943),
  (633866486193403255,496081953989629654),
  (763010344247365341,1592014174208948947),
  (788071994974084905,1099004966251199338),
  (878575478121371021,1129474184318207492),
  (1081021731331346503,1151762952863902737),
  (1099004966251199338,788071994974084905),
  (1129474184318207492,878575478121371021),
  (1151762952863902737,1081021731331346503),
  (1297083105547946243,285220844499867008),
  (1441929536500772943,594166556884300882),
  (1460691886630298593,479471487744261156),
  (1492302493293301417,458479433019527812),
  (1592014174208948947,763010344247365341),
  (1660161792904698749,470047548745124593)]

def classified (x y:ℕ):Prop:=x^4+y^4=minimum ∨ ((x=nextX ∧ y=nextY) ∨ (x=nextY ∧ y=nextX))
instance (x y:ℕ):Decidable (classified x y):=by unfold classified;infer_instance
def verifiedDir (v:ℕ×ℕ):Bool:=
  let (a,c):=v
  let x:=a/a.gcd c
  let y:=c/a.gcd c
  decide (0<a ∧ boxH*(a+c)< minimum ∧ (x^4+y^4≤ minimum*nextT → classified x y))
theorem verified_directions:shortDirections.all verifiedDir=true:=by decide +kernel
theorem verified_roots:rootList.all (fun t=>shortDirections.any (fun v=>onLine minimum t v.1 v.2))=true:=by decide +kernel
#print axioms rootList_complete
#print axioms verified_directions
#print axioms verified_roots
end PowerfulEuclid.EqualityCase.MinimumMultiplier
