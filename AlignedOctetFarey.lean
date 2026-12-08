import ComputedFareyLocks
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump

def alignedOctets:ℕ→ℕ→ℕ→Word
  | 0,n,k=>short n k
  | depth+1,n,k=>if n≤8 then evaluateOctets 1 n k else
    let e:=8*max 1 (n/16)
    (alignedOctets depth (n-e) (k >>> e)).merge (alignedOctets depth e (k%2^e))

theorem aligned_valid (depth n k:ℕ):(alignedOctets depth n k).Valid:=by
  induction depth generalizing n k with
  | zero=>exact computed (depth:=0) (n:=n) (k:=k) rfl
  | succ d ih=>
    simp only [alignedOctets]
    split
    · exact computed_octets (depth:=1) (n:=n) (k:=k) rfl
    · exact merge_valid (ih _ _) (ih _ _) rfl

def alignedJump (s:Box) (h:ℕ):Box:=
  let m:=2^h
  let k:=(s.m*m*s.a/s.b)%m
  (alignedOctets 30 h k).act s

def alignedJumps:List ℕ→Box→Option Box
  | [],s=>some s
  | h::tail,s=>
    let t:=alignedJump s h
    if Nested s t then alignedJumps tail t else none

theorem aligned_jumps_lock (hs:List ℕ) {s t:Box} (ls:Locked s) (rs:Reach s)
    (ok:alignedJumps hs s=some t):Locked t ∧ Reach t:=by
  induction hs generalizing s with
  | nil=>cases ok;exact ⟨ls,rs⟩
  | cons h tail ih=>
    simp only [alignedJumps] at ok
    split at ok
    · rename_i yes
      have rt:Reach (alignedJump s h):=aligned_valid _ _ _ s rs
      exact ih (lock ls rt yes) rt ok
    · contradiction

def alignedPrefix (ds:List ℕ) (n:ℕ):Bool:=
  match alignedJumps ds initialCell174 with
  | some s=>containsAddress s n
  | none=>false

theorem verified_aligned_prefix {ds:List ℕ} {n:ℕ} (ok:alignedPrefix ds n=true):∃j:ℕ,Locked (mesh n j) ∧ j<2^n:=by
  unfold alignedPrefix at ok
  split at ok
  · rename_i s eq
    have reach:Reach initialCell174:=⟨174,initialCell174.j,by decide +kernel,(locked_depth locked174 (n:=174) (by decide +kernel)).1⟩
    have ls:=(aligned_jumps_lock ds locked174 reach eq).1
    obtain ⟨fit,within,l,r⟩:=of_decide_eq_true ok
    let j:=finalAddress s n
    exact ⟨j,lock ls ⟨n,j,fit,rfl⟩ ⟨within,l,r⟩,fit⟩
  · contradiction

#print axioms verified_aligned_prefix
end MinkowskiSeparation.CenterGrowth
