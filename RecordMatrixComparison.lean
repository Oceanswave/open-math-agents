import FirstFourfoldFailure
namespace MinkowskiSeparation.Bisection.Fourfold
open MinkowskiLocalSlopes.Mesh MinkowskiLocalSlopes.Mesh.Blocks MinkowskiSeparation.CenterGrowth

def dominates (m k:Mtx) (T:ℕ):Bool:=
  decide (T*(k.a*k.c) ≤ m.a*m.c ∧ T*(k.a*k.d+k.b*k.c) ≤ m.a*m.d+m.b*m.c ∧ T*(k.b*k.d) ≤ m.b*m.d)

theorem dominates_sound {m k:Mtx} {T:ℕ} (yes:dominates m k T=true) (p q:ℕ):
    T*((k.act (p,q)).1*(k.act (p,q)).2) ≤ (m.act (p,q)).1*(m.act (p,q)).2:=by
  obtain ⟨x,y,z⟩:=of_decide_eq_true yes
  dsimp only [Mtx.act]
  nlinarith only [Nat.mul_le_mul_right (p^2) x,Nat.mul_le_mul_right (p*q) y,Nat.mul_le_mul_right (q^2) z]

private theorem word_area (a h:ℕ) :
    pathArea (a+h)=let v:=(mat h (tailWord (a+h) h)).act (ds (16+a) (path a).j);v.1*v.2:=by
  let j:=(path (a+h)).j
  have prev:j/2^h=(path a).j:=path_ancestor a h
  have exactIndex:2^h*(path a).j+tailWord (a+h) h=j:=by rw [←prev];exact Nat.div_add_mod j _
  have pair:=at_block h (16+a) (path a).j (tailWord (a+h) h) (Nat.mod_lt _ (Nat.two_pow_pos _))
  rw [exactIndex,show 16+a+h=16+(a+h) by omega] at pair
  rw [path_area_index]
  change (ds (16+(a+h)) j).1*(ds (16+(a+h)) j).2=_
  rw [pair]

theorem word_prefix (a h k:ℕ) (small:k ≤ h):
    tailWord (a+h) h/2^(h-k)=tailWord (a+k) k:=by
  have po:2^h=2^(h-k)*2^k:=by rw [←pow_add,Nat.sub_add_cancel small]
  have anc:(path (a+h)).j/2^(h-k)=(path (a+k)).j:=by
    simpa only [show a+k+(h-k)=a+h by omega] using path_ancestor (a+k) (h-k)
  unfold tailWord;rw [po,Nat.mod_mul_right_div_self,anc]

def prefixTest (h i:ℕ):Bool:=(List.range h).all (fun k=>
  !(dominates (mat h i) (mat k (i/2^(h-k))) (2^(h-k))))

theorem prefix_first {n:ℕ} (bad:¬strong n) (earlier:∀ m<n,strong m) {h:ℕ} (len:h≤n):
    prefixTest h (tailWord n h)=true:=by
  apply List.all_eq_true.mpr
  intro k hk
  have lt:k<h:=List.mem_range.mp hk
  let a:=n-h
  have split_:a+h=n:=by dsimp only [a];omega
  rw [show n=a+h from split_.symm]
  rw [word_prefix a h k lt.le]
  cases condition:dominates (mat h (tailWord (a+h) h)) (mat k (tailWord (a+k) k)) (2^(h-k)) with
  | false=>rfl
  | true=>
    have z:=dominates_sound condition (ds (16+a) (path a).j).1 (ds (16+a) (path a).j).2
    have bound:2^(h-k)*pathArea (a+k) ≤ pathArea (a+h):=by rw [word_area a k,word_area a h];exact z
    have prev:=earlier (a+k) (by omega)
    unfold strong at bad prev
    have lower:=Nat.mul_lt_mul_of_pos_left prev (Nat.two_pow_pos (h-k))
    rw [←Nat.mul_left_comm,←pow_add,show h-k+(16+(a+k))=16+n by omega] at lower
    rw [split_] at bound
    exact (bad (lower.trans_le bound)).elim

#print axioms prefix_first
end MinkowskiSeparation.Bisection.Fourfold
