import Mathlib.Tactic
namespace MinkowskiSeparation.Swaps

def energy (x y : ℝ) := x^2+3*x*y+y^2
def mass (b d x y : ℝ) := b*x+d*y
def small (x y : ℝ) := (2*x+y,x+y)
def large (x y : ℝ) := (x+y,x+2*y)

theorem displacement (a b c d x y : ℝ) (det : b*c=a*d+1)
    (hl : mass b d (small x y).1 (small x y).2 ≠ 0)
    (hr : mass b d (large x y).1 (large x y).2 ≠ 0) :
    mass a c (large x y).1 (large x y).2 / mass b d (large x y).1 (large x y).2 -
    mass a c (small x y).1 (small x y).2 / mass b d (small x y).1 (small x y).2 =
    energy x y / (mass b d (small x y).1 (small x y).2 * mass b d (large x y).1 (large x y).2) := by
  field_simp
  dsimp [mass,energy,small,large]
  linear_combination (x^2+3*x*y+y^2)*det

def pal (a b c x y : ℝ) := (a*x+b*y,c*x+a*y)

theorem mirror_pairing (a b c x y : ℝ) :
    let p:=small x y
    let q:=large x y
    let v:=pal a b c p.1 p.2
    let w:=pal a b c q.1 q.2
    mass y x (small v.1 v.2).1 (small v.1 v.2).2 =
    mass y x (large w.1 w.2).1 (large w.1 w.2).2 := by
  dsimp [small,large,mass,pal]
  ring

theorem swap_order {dx dy fg : ℝ} (dpos : 0 < dx)
    (inc : fg=dy-dx) :
    (fg≤0 ↔ dy/dx≤1) ∧ (0≤fg ↔ 1≤dy/dx) := by
  rw [inc,div_le_one dpos,one_le_div dpos]
  exact ⟨sub_nonpos,sub_nonneg⟩

theorem ratio_cancel {a b c d e m D : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hm : m ≠ 0) (hD : D ≠ 0) :
    (a*c/(m*D*e))/(a*b/(m*d)) = (d*c)/(D*e*b) := by
  field_simp

theorem tiling_margin {u L : ℕ} (big : 4≤L) (h : 2^L+8≤u^2) : 2^L+9≤u^2 := by
  by_contra! bad
  have eq : u^2=2^L+8 := by omega
  have e : L=4+(L-4) := by omega
  have z : 2^L % 16=0 := by
    rw [e,pow_add]
    change (16*2^(L-4))%16=0
    simp
  have g := congrArg (fun t:ℕ=>t%16) eq
  change u^2%16=(2^L+8)%16 at g
  rw [Nat.add_mod,z] at g
  have powmod : (u%16)^2%16 = u^2%16 := Nat.pow_mod .. |>.symm
  have range_ := Nat.mod_lt u (by decide : 0 < 16)
  generalize u%16=k at powmod range_
  interval_cases k <;> norm_num at powmod g <;> omega

#print axioms displacement
#print axioms mirror_pairing
#print axioms ratio_cancel
#print axioms tiling_margin
end MinkowskiSeparation.Swaps

