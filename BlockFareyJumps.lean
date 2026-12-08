import PackedFareyBlocks
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump

def blockWords:ℕ→ℕ→ℕ→Word
  | 0,n,k=>short n k
  | depth+1,n,k=>if n=128 ∧ k<2^128 then word128 k else if n≤128 then alignedOctets 10 n k else
    let e:=128*max 1 (n/256)
    (blockWords depth (n-e) (k >>> e)).merge (blockWords depth e (k%2^e))

theorem block_valid (depth n k:ℕ):(blockWords depth n k).Valid:=by
  induction depth generalizing n k with
  | zero=>exact computed (depth:=0) (n:=n) (k:=k) rfl
  | succ d ih=>
    simp only [blockWords]
    split
    · rename_i yes; exact word128_valid yes.2
    split
    · exact aligned_valid 10 n k
    · exact merge_valid (ih _ _) (ih _ _) rfl

def blockJump (s:Box) (h:ℕ):Box:=
  let m:=2^h
  let k:=(s.m*m*s.a/s.b)%m
  (blockWords 30 h k).act s

def blockJumps:List ℕ→Box→Option Box
  | [],s=>some s
  | h::tail,s=>
    let t:=blockJump s h
    if Nested s t then blockJumps tail t else none

theorem block_jumps_lock (hs:List ℕ) {s t:Box} (ls:Locked s) (rs:Reach s)
    (ok:blockJumps hs s=some t):Locked t ∧ Reach t:=by
  induction hs generalizing s with
  | nil=>cases ok;exact ⟨ls,rs⟩
  | cons h tail ih=>
    simp only [blockJumps] at ok
    split at ok
    · rename_i yes
      have rt:Reach (blockJump s h):=block_valid _ _ _ s rs
      exact ih (lock ls rt yes) rt ok
    · contradiction

def blockPrefix (ds:List ℕ) (n:ℕ):Bool:=
  match blockJumps ds initialCell174 with
  | some s=>containsAddress s n
  | none=>false

theorem verified_block_prefix {ds:List ℕ} {n:ℕ} (ok:blockPrefix ds n=true):∃j:ℕ,Locked (mesh n j) ∧ j<2^n:=by
  unfold blockPrefix at ok
  split at ok
  · rename_i s eq
    have reach:Reach initialCell174:=⟨174,initialCell174.j,by decide +kernel,(locked_depth locked174 (n:=174) (by decide +kernel)).1⟩
    have ls:=(block_jumps_lock ds locked174 reach eq).1
    obtain ⟨fit,within,l,r⟩:=of_decide_eq_true ok
    let j:=finalAddress s n
    exact ⟨j,lock ls ⟨n,j,fit,rfl⟩ ⟨within,l,r⟩,fit⟩
  · contradiction

#print axioms verified_block_prefix
end MinkowskiSeparation.CenterGrowth
