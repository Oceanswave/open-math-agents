import SharpAreaWindow
import DigitBlocks
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiLocalSlopes.Mesh.Blocks
open MinkowskiSeparation.CenterGrowth MinkowskiSeparation.Jump

def pathArea (n:ℕ):ℕ:=(path n).b*(path n).d

theorem area_cast (n:ℕ):(pathArea n:ℤ)=denProduct n:=by
  rw [denProduct,←encode_path];simp only [pathArea,Nat.cast_mul,encode]

theorem path_area_index (n:ℕ):pathArea n=Blocks.area (16+n) (path n).j:=by
  have h:=shape n
  let i:=(path n).j
  change (path n).b*(path n).d=Blocks.area (16+n) i
  have eq:path n=mesh (16+n) i:=h.1
  rw [eq];rfl

private theorem parent_index (n:ℕ):(path (n+1)).j/2=(path n).j:=by
  change (if takeLeft (path n) then (path n).left else (path n).right).j/2=(path n).j
  split <;> simp only [Box.left,Box.right] <;> omega

theorem path_ancestor (n t:ℕ):(path (n+t)).j/2^t=(path n).j:=by
  induction t with
  | zero=>simp
  | succ t ih=>
    rw [pow_succ,Nat.mul_comm (2^t) 2,←Nat.div_div_eq_div_mul,←Nat.add_assoc,parent_index,ih]

def lastBlock (n:ℕ):ℕ:=(path (n+6)).j%64

theorem six_step_gain (n:ℕ):gain 6 (lastBlock n)*pathArea n ≤ pathArea (n+6):=by
  let j:=(path (n+6)).j
  have eq:j/64=(path n).j:=path_ancestor n 6
  have combine:64*(path n).j+lastBlock n=j:=by
    rw [←eq];exact Nat.div_add_mod j 64
  have st:=expand6 (16+n) (path n).j (lastBlock n) (Nat.mod_lt _ (by decide))
  rw [combine] at st
  rw [path_area_index,path_area_index,←Nat.add_assoc]
  exact st

/-- Lower binary logarithm of the eighth power of each six-bit block gain. -/
def scoreFrom (a:ℕ):ℕ→ℕ
  | 0=>0
  | m+1=>scoreFrom a m+Nat.log 2 ((gain 6 (lastBlock (a+6*m)))^8)

theorem score_growth (a m:ℕ):2^(scoreFrom a m)*(pathArea a)^8 ≤ (pathArea (a+6*m))^8:=by
  induction m with
  | zero=>simp [scoreFrom]
  | succ m ih=>
    let g:=gain 6 (lastBlock (a+6*m))
    have gp:0 < g:=by dsimp [g,gain];omega
    have logb:2^(Nat.log 2 (g^8)) ≤ g^8:=Nat.pow_log_le_self _ (by positivity)
    have step:=Nat.pow_le_pow_left (six_step_gain (a+6*m)) 8
    change _ ≤ (pathArea (a+6*(m+1)))^8
    rw [scoreFrom,pow_add,show a+6*(m+1)=a+6*m+6 by omega]
    change 2^(scoreFrom a m)*2^(Nat.log 2 (g^8))*_ ≤ _
    calc
      _ = 2^(Nat.log 2 (g^8))*(2^(scoreFrom a m)*(pathArea a)^8):=by ring
      _ ≤ g^8*(pathArea (a+6*m))^8:=Nat.mul_le_mul logb ih
      _ = (g*pathArea (a+6*m))^8:=(Nat.mul_pow ..).symm
      _ ≤ _:=step

#print axioms six_step_gain
#print axioms score_growth
end MinkowskiSeparation.Bisection

