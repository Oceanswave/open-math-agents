import ContinuantSieveRanges
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan

def residueAt (m j:ℕ):ℕ := 2147483647*j-31*m
def massPossible (m a b:ℕ):Bool :=
  let u:=residueAt m a
  let v:=residueAt m b
  let K:=((100*(v*v)-1)/121).log2
  decide (50*(u*u)<63*2^K)

theorem mass_possible_of_candidate {cap m j a b:ℕ} (A:a≤j) (B:j≤b) (yes:candidate cap m j=true) :
    massPossible m a b=true:=by
  let r:=residueAt m j
  let K:=(r*r).log2
  have lower:121*2^K<100*(r*r):=by
    simp only [candidate,Bool.and_eq_true,decide_eq_true_eq] at yes
    exact yes.1.1.1.1.1.1.2
  have upper:50*(r*r)<63*2^K:=by
    simp only [candidate,Bool.and_eq_true,decide_eq_true_eq] at yes
    exact yes.1.1.1.1.1.2
  have L:residueAt m a ≤ r:=Nat.sub_le_sub_right (Nat.mul_le_mul_left _ A) _
  have U:r ≤ residueAt m b:=Nat.sub_le_sub_right (Nat.mul_le_mul_left _ B) _
  have LL:=Nat.mul_self_le_mul_self L
  have UU:=Nat.mul_self_le_mul_self U
  let top:=(100*(residueAt m b*residueAt m b)-1)/121
  have bound:2^K ≤ top:=by dsimp only [top];omega
  have kp:0<2^K:=Nat.two_pow_pos _
  have ke:K≤top.log2:=(Nat.le_log2 (by omega : top≠0)).mpr bound
  have power:=Nat.pow_le_pow_right (by decide : 0<2) ke
  apply decide_eq_true
  change 50*(residueAt m a*residueAt m a)<63*2^top.log2
  omega

def prunedSegment (m a len:ℕ):Bool :=
  !massPossible m a (a+len-1) || (List.range len).all (fun t=> !(candidate sieveCap m (a+t)))

def prunedSlice (m:ℕ):Bool :=
  let a:=loIndex m
  let w:=hiIndex m+1-a
  !massPossible m a (hiIndex m) || (List.range ((w+63)/64)).all (fun j=>
    prunedSegment m (a+64*j) (min 64 (w-64*j)))

theorem pruned_sound {m:ℕ} (ok:prunedSlice m=true):slicePass sieveCap m=true:=by
  apply List.all_eq_true.mpr
  intro t T
  have lt:=List.mem_range.mp T
  let a:=loIndex m
  let w:=hiIndex m+1-a
  change t<w at lt
  change (!(candidate sieveCap m (a+t)))=true
  by_contra! p
  have yes:candidate sieveCap m (a+t)=true:=by simpa using p
  have A:a≤a+t:=by omega
  have B:a+t≤hiIndex m:=by dsimp only [w] at lt;omega
  have large:=mass_possible_of_candidate A B yes
  unfold prunedSlice at ok
  change (!massPossible m a (hiIndex m) || _)=true at ok
  rw [large] at ok
  simp only [Bool.not_true,Bool.false_or] at ok
  let j:=t/64
  have J:j<(w+63)/64:=by dsimp [j];omega
  have g:=List.all_eq_true.mp ok j (List.mem_range.mpr J)
  let b:=a+64*j
  let n:=min 64 (w-64*j)
  have rem:t%64<n:=by dsimp only [j,n];omega
  have eq:b+t%64=a+t:=by dsimp only [b,j];omega
  have small:=mass_possible_of_candidate (by omega : b≤a+t) (by omega : a+t≤b+n-1) yes
  change (!massPossible m b (b+n-1) || _)=true at g
  rw [small] at g
  simp only [Bool.not_true,Bool.false_or] at g
  have H:=List.all_eq_true.mp g (t%64) (List.mem_range.mpr rem)
  change (!(candidate sieveCap m (b+t%64)))=true at H
  simp [eq,yes] at H

def fastBlock (a k:ℕ):Bool := (List.range k).all (fun j=>prunedSlice (a+j))
theorem fastBlock_sound {a k:ℕ} (H:fastBlock a k=true) : blockPass a k=true:=by
  apply List.all_eq_true.mpr
  intro i hi
  exact pruned_sound (List.all_eq_true.mp H i hi)

#print axioms fastBlock_sound
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
