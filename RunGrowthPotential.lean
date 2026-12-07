import Mathlib
/-! A quantitative continuant estimate for partial quotients in {1,2,3,4}.
The bounded-by-four derivative criterion is due to Dushistova and Moshchevitin.
The four linear forms below also keep a lower bound when longer runs intervene. -/
namespace MinkowskiSeparation.RunGrowth

def potential (Q P:ℕ) := min (26562500000*Q+21562500000*P)
  (min (26682265050*Q+20329344800*P)
  (min (28867669616*Q+9021146755*P) (30618750000*Q+7100000000*P)))

private theorem one_run {r Q P:ℕ} (pos:0<r) (short:r ≤ 4) (ord:P ≤ Q) :
    71^r*potential Q P ≤ 50^r*potential (r*Q+P) Q:=by
  interval_cases r <;> simp only [potential] <;> norm_num <;> omega

private theorem monotone {Q P A B:ℕ} (h:Q ≤ A) (g:P ≤ B) : potential Q P ≤ potential A B:=by
  unfold potential
  gcongr

def den : List ℕ→ℕ×ℕ
  | []=>(1,1)
  | r::rs=>let prev:=den rs; (r*prev.1+prev.2,prev.1)
def good : List ℕ→ℕ
  | []=>0
  | r::rs=> (if r ≤ 4 then r else 0)+good rs
def long : List ℕ→ℕ
  | []=>0
  | r::rs=> (if r ≤ 4 then 0 else r)+long rs
theorem split_digits (rs:List ℕ): good rs+long rs=rs.sum:=by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>simp only [good,long,List.sum_cons];split <;> omega

theorem order (rs:List ℕ) (positive:∀ r∈rs,0<r) : (den rs).2 ≤ (den rs).1:=by
  cases rs with
  | nil=>rfl
  | cons r rs=>
    have rpos:1 ≤ r:=positive r (by simp)
    have z:=Nat.mul_le_mul_right (den rs).1 rpos
    simp only [den,Nat.one_mul] at *;omega

theorem growth (rs:List ℕ) (positive:∀ r∈rs,0<r) :
    71^(good rs)*potential 1 1 ≤ 50^(good rs)*potential (den rs).1 (den rs).2:=by
  induction rs with
  | nil=>simp [good,den]
  | cons r rs ih=>
    have tail:∀ t∈rs,0<t:=fun t ht=>positive t (by simp [ht])
    have pos:=positive r (by simp)
    have ord:=order rs tail
    have past:=ih tail
    by_cases small:r ≤ 4
    · simp only [good,if_pos small,pow_add,den]
      calc
        _ = 71^r*(71^(good rs)*potential 1 1):=by ring
        _ ≤ 71^r*(50^(good rs)*potential (den rs).1 (den rs).2):=Nat.mul_le_mul_left _ past
        _ = 50^(good rs)*(71^r*potential (den rs).1 (den rs).2):=by ring
        _ ≤ 50^(good rs)*(50^r*potential (r*(den rs).1+(den rs).2) (den rs).1):=
          Nat.mul_le_mul_left _ (one_run pos small ord)
        _ = _:=by ring
    · simp only [good,if_neg small,Nat.zero_add,den]
      apply past.trans (Nat.mul_le_mul_left _ (monotone _ ord))
      have z:=Nat.mul_le_mul_right (den rs).1 (show 1 ≤ r by omega)
      simp only [Nat.one_mul] at z;omega

theorem growth_bound (rs:List ℕ) (positive:∀ r∈rs,0<r) :
    (71/50:ℝ)^(good rs) ≤ 2*(den rs).1:=by
  have pot:=growth rs positive
  have ord:=order rs positive
  have cap:potential (den rs).1 (den rs).2 ≤ 2*potential 1 1*(den rs).1:=by
    unfold potential
    norm_num
    omega
  have a:=pot.trans (Nat.mul_le_mul_left _ cap)
  have qr:(0:ℝ)<potential 1 1:=by norm_num [potential]
  rw [div_pow,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right (a:=(potential 1 1:ℝ)) _ qr
  push_cast at *
  exact_mod_cast (by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using a :
    71^good rs*potential 1 1 ≤ 2*(den rs).1*50^good rs*potential 1 1)
#print axioms growth_bound
end MinkowskiSeparation.RunGrowth

