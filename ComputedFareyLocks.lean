import LockSeedTo174
import OctetWord
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump

def digitJump (s:Box) (h:ℕ):Box:=
  let m:=2^h
  let k:=(s.m*m*s.a/s.b)%m
  (evaluateOctets 30 h k).act s

theorem digit_jump_reaches (s:Box) (h:ℕ) (reach:Reach s):Reach (digitJump s h):=
  computed_octets (depth:=30) (n:=h) (k:=_) rfl s reach

def checkedJumps:List ℕ→Box→Option Box
  | [],s=>some s
  | h::tail,s=>
    let t:=digitJump s h
    if Nested s t then checkedJumps tail t else none

theorem checked_jumps_lock (hs:List ℕ) {s t:Box} (ls:Locked s) (rs:Reach s)
    (ok:checkedJumps hs s=some t):Locked t ∧ Reach t:=by
  induction hs generalizing s with
  | nil=>cases ok;exact ⟨ls,rs⟩
  | cons h tail ih=>
    simp only [checkedJumps] at ok
    split at ok
    · rename_i yes
      have rt:=digit_jump_reaches s h rs
      exact ih (lock ls rt yes) rt ok
    · contradiction

def finalAddress (s:Box) (n:ℕ):ℕ:=2^n*s.a/s.b
def containsAddress (s:Box) (n:ℕ):Bool:=
  let j:=finalAddress s n
  decide (j<2^n ∧ s.m≤2^n ∧ j*s.b<2^n*s.a ∧ 2^n*s.c<(j+1)*s.d)

def certifiesPrefix (ds:List ℕ) (n:ℕ):Bool:=
  match checkedJumps ds initialCell174 with
  | some s=>containsAddress s n
  | none=>false

theorem certified_prefix {ds:List ℕ} {n:ℕ} (ok:certifiesPrefix ds n=true):
    ∃j:ℕ,Locked (mesh n j) ∧ j<2^n:=by
  unfold certifiesPrefix at ok
  split at ok
  · rename_i s eq
    have reach:Reach initialCell174:=⟨174,initialCell174.j,by decide +kernel,(locked_depth locked174 (n:=174) (by decide +kernel)).1⟩
    have ls:=(checked_jumps_lock ds locked174 reach eq).1
    obtain ⟨fit,within,l,r⟩:=of_decide_eq_true ok
    let j:=finalAddress s n
    exact ⟨j,lock ls ⟨n,j,fit,rfl⟩ ⟨within,l,r⟩,fit⟩
  · contradiction

#print axioms checked_jumps_lock
#print axioms certified_prefix
end MinkowskiSeparation.CenterGrowth
