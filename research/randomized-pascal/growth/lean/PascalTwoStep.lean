import PascalTwoStep012
import PascalTwoStep021
import PascalTwoStep102

namespace PascalTwoStep
open PascalQuartic
set_option maxHeartbeats 3000000

def last (h t u v : ℝ) := h*(u+v)^4+t*(u-v)^4

/-- Two independent parent coins followed by a single independent grandchild coin. -/
def grand (h t a b c : ℝ) :=
  h^2*last h t (a+b) (b+c) + h*t*last h t (a+b) |b-c| +
  t*h*last h t |a-b| (b+c) + t^2*last h t |a-b| |b-c|

def parent (a b c : ℝ) := 24348*a^4+51304*b^4+24348*c^4

def surplus (X Y a b c : ℝ) :=
  1000000000*grand (9448*X+10500*Y) (90552*X+89500*Y) a b c -
    10001*(100000*(X+Y))^3*parent a b c

private theorem flip (X Y a b c : ℝ) : surplus X Y c b a = surplus X Y a b c := by
  unfold surplus grand last parent
  rw [abs_sub_comm c b,abs_sub_comm b a]
  ring

private theorem chart012 {X Y x y z : ℝ} (hX : 0≤X) (hY : 0≤Y)
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) : 0 ≤ surplus X Y x (x+y) (x+y+z) := by
  have e : surplus X Y x (x+y) (x+y+z) =
      X^3*Case012.q0.val x y z + X^2*Y*Case012.q1.val x y z +
      X*Y^2*Case012.q2.val x y z + Y^3*Case012.q3.val x y z := by
    unfold surplus grand last parent
    rw [abs_of_nonpos (by linarith : x-(x+y)≤0),abs_of_nonpos (by linarith : (x+y)-(x+y+z)≤0)]
    norm_num [Case012.q0,Case012.q1,Case012.q2,Case012.q3,Quartic.val]
    ring
  rw [e]
  have h0 := Case012.positive0 hx hy hz
  have h1 := Case012.positive1 hx hy hz
  have h2 := Case012.positive2 hx hy hz
  have h3 := Case012.positive3 hx hy hz
  positivity

private theorem chart021 {X Y x y z : ℝ} (hX : 0≤X) (hY : 0≤Y)
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) : 0 ≤ surplus X Y x (x+y+z) (x+y) := by
  have e : surplus X Y x (x+y+z) (x+y) =
      X^3*Case021.q0.val x y z + X^2*Y*Case021.q1.val x y z +
      X*Y^2*Case021.q2.val x y z + Y^3*Case021.q3.val x y z := by
    unfold surplus grand last parent
    rw [abs_of_nonpos (by linarith : x-(x+y+z)≤0),abs_of_nonneg (by linarith : (x+y+z)-(x+y)≥0)]
    norm_num [Case021.q0,Case021.q1,Case021.q2,Case021.q3,Quartic.val]
    ring
  rw [e]
  have h0 := Case021.positive0 hx hy hz
  have h1 := Case021.positive1 hx hy hz
  have h2 := Case021.positive2 hx hy hz
  have h3 := Case021.positive3 hx hy hz
  positivity

private theorem chart102 {X Y x y z : ℝ} (hX : 0≤X) (hY : 0≤Y)
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) : 0 ≤ surplus X Y (x+y) x (x+y+z) := by
  have e : surplus X Y (x+y) x (x+y+z) =
      X^3*Case102.q0.val x y z + X^2*Y*Case102.q1.val x y z +
      X*Y^2*Case102.q2.val x y z + Y^3*Case102.q3.val x y z := by
    unfold surplus grand last parent
    rw [abs_of_nonneg (by linarith : (x+y)-x≥0),abs_of_nonpos (by linarith : x-(x+y+z)≤0)]
    norm_num [Case102.q0,Case102.q1,Case102.q2,Case102.q3,Quartic.val]
    ring
  rw [e]
  have h0 := Case102.positive0 hx hy hz
  have h1 := Case102.positive1 hx hy hz
  have h2 := Case102.positive2 hx hy hz
  have h3 := Case102.positive3 hx hy hz
  positivity

private theorem ordered {X Y a b c : ℝ} (hX : 0≤X) (hY : 0≤Y) (ha : 0≤a)
    (hb : 0≤b) (hac : a≤c) : 0 ≤ surplus X Y a b c := by
  rcases le_total a b with hab|hab
  · rcases le_total b c with hbc|hbc
    · convert chart012 hX hY ha (sub_nonneg.mpr hab) (sub_nonneg.mpr hbc) using 1 <;> ring_nf
    · convert chart021 hX hY ha (sub_nonneg.mpr hac) (sub_nonneg.mpr hbc) using 1 <;> ring_nf
  · convert chart102 hX hY hb (sub_nonneg.mpr hab) (sub_nonneg.mpr hac) using 1 <;> ring_nf

theorem surplus_nonneg {X Y a b c : ℝ} (hX : 0≤X) (hY : 0≤Y)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) : 0 ≤ surplus X Y a b c := by
  rcases le_total a c with h|h
  · exact ordered hX hY ha hb h
  · rw [← flip]
    exact ordered hX hY hc hb h

private theorem scale (d h t a b c : ℝ) :
    grand (d*h) (d*t) a b c = d^3*grand h t a b c := by
  unfold grand last
  ring

/-- Uniform two-step fourth-moment gain, with no numerical approximations. -/
theorem two_step_gain {p a b c : ℝ} (hlo : 1181/12500 ≤ p) (hhi : p ≤ 21/200)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    (10001/10000)*(parent a b c/100000) ≤ grand p (1-p) a b c := by
  let X := 10500-100000*p
  let Y := 100000*p-9448
  have h := surplus_nonneg (by dsimp [X]; linarith : 0≤X)
    (by dsimp [Y]; linarith : 0≤Y) ha hb hc
  unfold surplus at h
  rw [show 9448*X+10500*Y=105200000*p by dsimp [X,Y]; ring,
      show 90552*X+89500*Y=105200000*(1-p) by dsimp [X,Y]; ring,
      show X+Y=1052 by dsimp [X,Y]; ring, scale] at h
  linarith only [h]


private theorem extra_tail {h t d : ℝ} (hh : 0≤h) (ht : 0≤t) (hd : 0≤d) (a b c : ℝ) :
    grand h t a b c+h^2*d*(|a-b|+(b+c))^4 ≤ grand h (t+d) a b c := by
  have e : grand h (t+d) a b c = grand h t a b c+h^2*d*(|a-b|+(b+c))^4 +
      h^2*d*(((a+b)-(b+c))^4+((a+b)+|b-c|)^4) +
      h*d*(2*t+d)*(((a+b)-|b-c|)^4+(|a-b|-(b+c))^4+(|a-b|+|b-c|)^4) +
      d*(3*t^2+3*t*d+d^2)*(|a-b|-|b-c|)^4 := by
    unfold grand last
    ring
  rw [e]
  linarith only [show 0≤h^2*d*(((a+b)-(b+c))^4+((a+b)+|b-c|)^4) by positivity,
    show 0≤h*d*(2*t+d)*(((a+b)-|b-c|)^4+(|a-b|-(b+c))^4+(|a-b|+|b-c|)^4) by positivity,
    show 0≤d*(3*t^2+3*t*d+d^2)*(|a-b|-|b-c|)^4 by positivity]

noncomputable abbrev q : ℝ := 1181/12500

/-- Keep one surplus tail outcome when lowering the bias below the certificate interval. -/
theorem below_gain {p a b c : ℝ} (hp : 0≤p) (hu : p≤q) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    ((10001/10000)*(p/q)^3 + p^2*(1-p/q))*(parent a b c/100000) ≤ grand p (1-p) a b c := by
  let s := p/q
  have hs : 0 ≤ s := by dsimp [s,q]; positivity
  have hd : 0≤1-s := by dsimp [s,q]; dsimp [q] at hu; linarith
  have hcap : parent a b c/100000 ≤ (|a-b|+(b+c))^4 := by
    have h1 : a≤|a-b|+(b+c) := by linarith [le_abs_self (a-b)]
    have h2 : b≤|a-b|+(b+c) := by linarith [abs_nonneg (a-b)]
    have h3 : c≤|a-b|+(b+c) := by linarith [abs_nonneg (a-b)]
    unfold parent
    linarith only [pow_le_pow_left₀ ha h1 4,pow_le_pow_left₀ hb h2 4,pow_le_pow_left₀ hc h3 4]
  have first := mul_le_mul_of_nonneg_left (two_step_gain (p:=q) le_rfl (by norm_num [q]) ha hb hc)
    (pow_nonneg hs 3)
  have ex := extra_tail hp (mul_nonneg hs (by norm_num [q] : 0≤1-q)) hd a b c
  have hsq : s*q=p := by dsimp [s,q]; ring
  rw [show s*(1-q)+(1-s)=1-p by linarith only [hsq]] at ex
  have sc := scale s q (1-q) a b c
  rw [hsq] at sc
  rw [sc] at ex
  have cap := mul_le_mul_of_nonneg_left hcap (mul_nonneg (sq_nonneg p) hd)
  change ((10001/10000)*s^3+p^2*(1-s))*(parent a b c/100000) ≤ _
  calc
    _ = s^3*((10001/10000)*(parent a b c/100000)) + p^2*(1-s)*(parent a b c/100000) := by ring
    _ ≤ _ := (add_le_add first cap).trans ex

/-- A strict gain also holds at the algebraic lower endpoint. -/
theorem below_strict {p : ℝ} (hp : 0<p) (hu : p<q)
    (hc : 1 ≤ (10001/10000)*(p/q)^3) :
    1 < (10001/10000)*(p/q)^3 + p^2*(1-p/q) := by
  have : 0 < 1-p/q := by dsimp [q] at hu ⊢; linarith
  linarith only [hc,mul_pos (sq_pos_of_pos hp) this]

#print axioms two_step_gain
#print axioms below_gain
#print axioms below_strict
end PascalTwoStep
