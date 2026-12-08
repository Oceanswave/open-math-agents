import DescendingPeriodicBlocks
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh MinkowskiLocalSlopes.Mesh.Blocks

def flatFive (side:Bool):ℕ:=if side then 31 else 0
def turnTen (side:Bool):ℕ:=if side then 543 else 480
def plainTen (side:Bool):ℕ:=if side then 31 else 992
def major (side:Bool) (v:ℕ×ℕ):ℕ:=if side then v.1 else v.2
def minor (side:Bool) (v:ℕ×ℕ):ℕ:=major (!side) v
def hot (side:Bool) (v:ℕ×ℕ):Prop:=26*minor side v < 5*major side v
def capped (side:Bool) (v:ℕ×ℕ):Prop:=150*major side v < 781*minor side v

private theorem table (side:Bool) (t:Fin 1024):
    let w:=mat 10 t
    (∀ e∈[(1,0),(0,1)], t.val%32≠flatFive side ∨ t.val=plainTen side →
      5*major side (w.act e) ≤ 26*minor side (w.act e)) ∧
    (∀ e∈[(1,0),(0,1)], t.val%32=flatFive side → t.val≠plainTen side → t.val≠turnTen side →
      781*minor side (w.act e) ≤ 150*major side (w.act e)):=by
  revert side t;decide +kernel

private theorem compare_columns (w:Mtx) (side:Bool) (p q x y:ℕ)
    (a:p*major side (w.act (1,0))≤q*minor side (w.act (1,0)))
    (b:p*major side (w.act (0,1))≤q*minor side (w.act (0,1))):
    p*major side (w.act (x,y))≤q*minor side (w.act (x,y)):=by
  cases side <;> simp [major,minor,Mtx.act] at * <;>
    nlinarith only [Nat.mul_le_mul_right x a,Nat.mul_le_mul_right y b]

theorem hot_forces_flat {side:Bool} {t:ℕ} (fit:t<1024) (v:ℕ×ℕ) (h:hot side ((mat 10 t).act v)):
    t%32=flatFive side ∧ t≠plainTen side:=by
  have all_:= (table side ⟨t,fit⟩).1
  have deny (e:t%32≠flatFive side ∨ t=plainTen side):False:=
    (not_lt_of_ge (compare_columns _ side 5 26 v.1 v.2 (all_ _ (by simp) e) (all_ _ (by simp) e))) h
  exact ⟨by by_contra ne;exact deny (Or.inl ne),fun eq=>deny (Or.inr eq)⟩

theorem ten_step_rule {side:Bool} {t:ℕ} (fit:t<1024) (v:ℕ×ℕ)
    (flat:t%32=flatFive side) (cap:capped side ((mat 10 t).act v)):
    t=plainTen side ∨ (t=turnTen side ∧ hot (!side) v):=by
  by_cases plain:t=plainTen side
  · exact Or.inl plain
  have turn:t=turnTen side:=by
    by_contra ne
    have all_:= (table side ⟨t,fit⟩).2
    have a:=all_ (1,0) (by simp) flat plain ne
    have b:=all_ (0,1) (by simp) flat plain ne
    have z:=compare_columns (mat 10 t) (!side) 781 150 v.1 v.2
      (by simpa only [minor,Bool.not_not] using a) (by simpa only [minor,Bool.not_not] using b)
    exact (not_lt_of_ge (by simpa only [minor,Bool.not_not] using z)) cap
  refine Or.inr ⟨turn,?_⟩
  subst t
  obtain ⟨x,y⟩:=v
  cases side
  · change 150*(26*x+21*y)<781*(5*x+4*y) at cap
    change 26*y<5*x;omega
  · change 150*(21*x+26*y)<781*(4*x+5*y) at cap
    change 26*x<5*y;omega

#print axioms hot_forces_flat
#print axioms ten_step_rule
end MinkowskiSeparation.MixedGrowth.Chords

