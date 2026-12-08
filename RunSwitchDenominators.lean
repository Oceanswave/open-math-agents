import SignedRunFormula
namespace MinkowskiSeparation.Bisection.Fourfold
open MinkowskiLocalSlopes.Mesh MinkowskiLocalSlopes.Mesh.Blocks MinkowskiSeparation.CenterGrowth

def unbalanced (s:Registers) (side:Bool):Prop:=
  if side then 5*s.1 < s.2.1 else 5*s.2.1 < s.1

private theorem den_path (n:ℕ):((registers n).1,(registers n).2.1)=
    (((ds (16+n) (path n).j).1:ℤ),((ds (16+n) (path n).j).2:ℤ)):=by
  rw [←encode_path]
  let i:=(path n).j
  change ((↑(path n).b:ℤ),(↑(path n).d:ℤ))=((↑(ds (16+n) i).1:ℤ),(↑(ds (16+n) i).2:ℤ))
  have eq:path n=mesh (16+n) i:=(shape n).1
  rw [eq];rfl

theorem five_ratio {n:ℕ} (size:5≤n) (side:Bool) (five:sameFive n side):unbalanced (registers n) side:=by
  let a:=n-5
  have part:a+5=n:=by dsimp [a];omega
  let i:=(path a).j
  let j:=(path n).j
  let k:=j%32
  have former:j/32=i:=by simpa only [j,i,part,show (2:ℕ)^5=32 by decide] using path_ancestor a 5
  have combine:2^5*i+k=j:=by rw [←former];exact Nat.div_add_mod j 32
  have m:=at_block 5 (16+a) i k (Nat.mod_lt j (by decide))
  rw [combine,show 16+a+5=16+n by omega] at m
  have reg:=den_path n
  have bp:0<(ds (16+a) i).1:=positive _ _
  have dp:0<(ds (16+a) i).2:=positive _ _
  change ((registers n).1,(registers n).2.1)=((↑(ds (16+n) j).1:ℤ),(↑(ds (16+n) j).2:ℤ)) at reg
  rw [m] at reg
  cases side
  · change k=31 at five
    rw [five,show mat 5 31=⟨1,5,0,1⟩ by decide] at reg
    simp only [Mtx.act,one_mul,zero_mul,zero_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Prod.mk.injEq] at reg
    change 5*(registers n).2.1 < (registers n).1
    omega
  · change k=0 at five
    rw [five,show mat 5 0=⟨1,0,5,1⟩ by decide] at reg
    simp only [Mtx.act,one_mul,zero_mul,add_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Prod.mk.injEq] at reg
    change 5*(registers n).1 < (registers n).2.1
    omega

def switchTarget (n:ℕ):Prop:=∃ side:Bool,unbalanced (registers n) side ∧ goesLeft n≠side

theorem weak_at_switch {n:ℕ} (_late:4096≤n) (weak:¬strong n)
    (initial:∀ i<4096,strong i):∃ j:ℕ,4096≤j ∧ switchTarget j ∧ ¬strong j:=by
  have ex:∃ m:ℕ,¬strong m:=⟨n,weak⟩
  let m:=Nat.find ex
  have bad:¬strong m:=Nat.find_spec ex
  have after:4096 ≤ m:=by by_contra! early;exact bad (initial m early)
  have first:∀ k < m,strong k:=by intro k lt;exact not_not.mp (Nat.find_min ex lt)
  have word:=five_equal_at_first (by omega : 17 ≤ m) bad first
  have sideExists:∃ s:Bool,sameFive m s:=word.elim (fun z=>⟨true,z⟩) (fun o=>⟨false,o⟩)
  obtain ⟨s,five⟩:=sideExists
  have changes:=direction_changes m s
  let t:=Nat.find changes
  have earlier (j:ℕ) (lt:j<t):goesLeft (m+j)=s:=not_not.mp (Nat.find_min changes lt)
  have travel (j:ℕ) (up:j≤t):sameFive (m+j) s ∧ ¬strong (m+j):=by
    induction j with
    | zero=>exact ⟨five,bad⟩
    | succ j ih=>
      obtain ⟨old,poor⟩:=ih (by omega)
      exact continue_five old (earlier j (by omega)) poor
  obtain ⟨end_,small⟩:=travel t le_rfl
  exact ⟨m+t,by omega,⟨s,five_ratio (by omega) s end_,Nat.find_spec changes⟩,small⟩

#print axioms five_ratio
#print axioms weak_at_switch
end MinkowskiSeparation.Bisection.Fourfold

