import FiniteForkWindow
import FiniteFanCutoff
open private MinkowskiSeparation.Bisection.FiniteFan.fan MinkowskiSeparation.Bisection.FiniteFan.fan_succ
  MinkowskiSeparation.Bisection.FiniteFan.failed MinkowskiSeparation.Bisection.FiniteFan.possible_of_alive from FiniteFanCutoff
namespace MinkowskiSeparation.Bisection.FanDecision
open MinkowskiSeparation.Bisection
open private MinkowskiSeparation.Bisection.FiniteFan.mirror MinkowskiSeparation.Bisection.FiniteFan.mirror_dead
  MinkowskiSeparation.Bisection.FiniteFan.flip_right from FiniteFanCutoff

def edgeClear (e w m g:ℤ) (k:ℕ):Prop:=∀ i:ℕ,i < k →
    (2:ℤ)^(i+1)*(m-(i:ℤ)*g) < e+(i:ℤ)*w

theorem clear_fan (e w m g:ℤ) (k:ℕ) (past:m < (k:ℤ)*g) (narrow:edgeClear e w m g k):
    extinct k (MinkowskiSeparation.Bisection.FiniteFan.fan e w m g 0)=true:=by
  by_contra! no
  have root:extinct k (MinkowskiSeparation.Bisection.FiniteFan.fan e w m g 0)=false:=by cases h:extinct k (MinkowskiSeparation.Bisection.FiniteFan.fan e w m g 0) <;> simp_all
  have all (i:ℕ) (le:i ≤ k):extinct (k-i) (MinkowskiSeparation.Bisection.FiniteFan.fan e w m g i)=false:=by
    induction i with
    | zero=>simpa using root
    | succ i ih=>
      rw [MinkowskiSeparation.Bisection.FiniteFan.fan_succ]
      have edge:=narrow i (by omega)
      have absent:¬possible (left (MinkowskiSeparation.Bisection.FiniteFan.fan e w m g i)):=by
        intro ok
        have cond:=ok.1
        change 2*(e+(i:ℤ)*w+(2:ℤ)^i*((i:ℤ)*g-m)) ≤ e+(i:ℤ)*w at cond
        rw [pow_succ] at edge
        nlinarith only [edge,cond]
      have prev:=ih (by omega : i ≤ k)
      rw [show k-i=(k-(i+1))+1 by omega,extinct_succ,MinkowskiSeparation.Bisection.FiniteFan.failed absent,Bool.true_and] at prev
      exact (Bool.or_eq_false_iff.mp prev).2
  have z:=all k le_rfl
  simp only [Nat.sub_self,extinct_zero,Bool.not_eq_false',decide_eq_true_eq] at z
  have val:=z.1
  change e+(k:ℤ)*w+(2:ℤ)^k*((k:ℤ)*g-m) ≤ e+(k:ℤ)*w at val
  have pos:=mul_pos (show (0:ℤ) < 2^k by positivity) (sub_pos.mpr past)
  linarith only [val,pos]

def outerDen (s:Registers):ℤ:=if midpoint s ≤ 0 then s.2.1 else s.1

theorem clear_sibling (s:Registers) (k:ℕ) (past:margin s < (k:ℤ)*|midpoint s|)
    (narrow:edgeClear (outerDen s) (s.1+s.2.1) (margin s) |midpoint s| k):
    extinct k (other s)=true:=by
  rcases s with ⟨b,d,l,h⟩
  let g:=midpoint (b,d,l,h)
  by_cases hdir:g ≤ 0
  · have cmp:d-2*h ≤ b-2*l:=by dsimp [g,midpoint] at hdir;omega
    have mg:margin (b,d,l,h)=d-2*h:=min_eq_right cmp
    have rev:midpoint (d,b,h,l)= -g:=by unfold midpoint;dsimp only [g,midpoint];ring
    rw [mg,abs_of_nonpos hdir] at past narrow
    have e:outerDen (b,d,l,h)=d:=if_pos hdir
    rw [e] at narrow
    have proven:=clear_fan d (b+d) (d-2*h) (-g) k past narrow
    rw [other,if_pos hdir,←MinkowskiSeparation.Bisection.FiniteFan.mirror_dead,MinkowskiSeparation.Bisection.FiniteFan.flip_right]
    change extinct k (left (d,b,h,l))=true
    convert proven using 1 <;> simp [MinkowskiSeparation.Bisection.FiniteFan.fan,left,rev,add_comm]
  · have cmp:b-2*l ≤ d-2*h:=by dsimp [g,midpoint] at hdir;omega
    have mg:margin (b,d,l,h)=b-2*l:=min_eq_left cmp
    rw [mg,abs_of_nonneg (le_of_not_ge hdir)] at past narrow
    have e:outerDen (b,d,l,h)=b:=if_neg hdir
    rw [e] at narrow
    have proven:=clear_fan b (b+d) (b-2*l) g k past narrow
    rw [other,if_neg hdir]
    convert proven using 1 <;> simp [MinkowskiSeparation.Bisection.FiniteFan.fan,left,g]

#print axioms clear_sibling
end MinkowskiSeparation.Bisection.FanDecision

