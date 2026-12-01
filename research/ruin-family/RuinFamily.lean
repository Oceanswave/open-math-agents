import Mathlib

open Filter Topology

namespace RuinFamily

/-- Three jumps +b, 0 and -b, with mean -e, variance one, and prescribed
ratio r of the up and down probabilities. -/
theorem prescribed_law {r e : ℝ} (hr : 0 < r) (hr1 : r < 1) (he : 0 < e)
    (small : e ≤ (1-r)/(1+r)) :
    ∃ b u d : ℝ, 0<b ∧ 0<u ∧ 0<d ∧ u+d≤1 ∧ u=r*d ∧
      b*u-b*d = -e ∧ b^2*u+b^2*d = 1+e^2 := by
  let q := e*(1+r)/(1-r)
  have sub : 0 < 1-r := sub_pos.mpr hr1
  have add : 0 < 1+r := by linarith
  have qp : 0 < q := div_pos (mul_pos he add) sub
  have qle : q ≤ 1 := (div_le_one sub).mpr ((le_div_iff₀ add).mp small)
  let b := (1+e^2)/q
  let d := q^2/((1+e^2)*(1+r))
  have bp : 0 < b := div_pos (by positivity) qp
  have dp : 0 < d := div_pos (sq_pos_of_pos qp) (mul_pos (by positivity) add)
  refine ⟨b,r*d,d,bp,mul_pos hr dp,dp,?_,rfl,?_,?_⟩
  · have sum : r*d+d = q^2/(1+e^2) := by dsimp [d]; field_simp; ring
    rw [sum]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_self_le_mul_self qp.le qle,sq_nonneg e]
  · dsimp [b,d]
    field_simp [qp.ne',add.ne',show 1+e^2≠0 by positivity]
    dsimp [q]
    field_simp
    ring
  · dsimp [b,d]
    field_simp [qp.ne',add.ne',show 1+e^2≠0 by positivity]
    ring

/-- The finite-barrier first-step equations uniquely determine the probability
of hitting zero before M from each starting distance k. -/
theorem barrier {r d : ℝ} (hr : 0<r) (hr1 : r<1) (hd : 0<d)
    {M : ℕ} (hM : 0<M) (f : ℕ → ℝ) (zero : f 0=1) (endpt : f M=0)
    (step : ∀ k, k+2≤M → f (k+1)=r*d*f k+(1-r*d-d)*f (k+1)+d*f (k+2)) :
    ∀ k ≤ M, f k = (r^k-r^M)/(1-r^M) := by
  have diff_step (k : ℕ) (hk : k+2≤M) : f (k+2)-r*f (k+1)=f (k+1)-r*f k := by
    apply mul_left_cancel₀ hd.ne'
    linarith only [step k hk]
  have invariant (k : ℕ) (hk : k+1≤M) : f (k+1)-r*f k=f 1-r := by
    induction k with
    | zero => simp [zero]
    | succ k ih => exact (diff_step k hk).trans (ih (by omega))
  have affine (k : ℕ) (hk : k≤M) : (1-r)*f k = (f 1-r)+(1-f 1)*r^k := by
    induction k with
    | zero => rw [zero,pow_zero];ring
    | succ k ih =>
      rw [pow_succ]
      have E := invariant k hk
      linear_combination (1-r)*E + r*(ih (by omega))
  have powlt : r^M < 1 := pow_lt_one₀ hr.le hr1 hM.ne'
  have endEq := affine M le_rfl
  rw [endpt,mul_zero] at endEq
  intro k hk
  apply (eq_div_iff (sub_pos.mpr powlt).ne').mpr
  have A := affine k hk
  apply mul_left_cancel₀ (sub_pos.mpr hr1).ne'
  linear_combination (1-r^M)*A + (r^k-1)*endEq

/-- Starting one step below the upper boundary, the finite-barrier
probabilities tend to r as the lower barrier recedes. -/
theorem infinite_barrier {r : ℝ} (hr : 0<r) (hr1 : r<1) :
    Tendsto (fun M : ℕ => (r-r^M)/(1-r^M)) atTop (𝓝 r) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1
  simpa [Pi.div_def] using (tendsto_const_nhds.sub h).div (tendsto_const_nhds.sub h)
    (by norm_num : (1:ℝ)-0≠0)

/-- First-passage probability by time t, starting k lattice units below the target.
The three coefficients are the probabilities of an upward step, a hold, and
a downward step. Distance zero is absorbing. -/
noncomputable def hitBy (u d : ℝ) : ℕ → ℕ → ℝ
  | 0, k => if k=0 then 1 else 0
  | _+1, 0 => 1
  | t+1, k+1 => u*hitBy u d t k+(1-u-d)*hitBy u d t (k+1)+d*hitBy u d t (k+2)

/-- The time-horizon limit of the passage probability is exactly r^k. -/
theorem eventual_hit {r d : ℝ} (hr : 0 < r) (hr1 : r < 1) (hd : 0 < d)
    (valid : r*d+d≤1) (k : ℕ) :
    Tendsto (fun t => hitBy (r*d) d t k) atTop (𝓝 (r^k)) := by
  let u := r*d
  let s := 1-u-d
  have up : 0≤u := (mul_pos hr hd).le
  have stay : 0 ≤ s := by dsimp [s,u];linarith
  have shift {a b c A B C : ℝ} (aA : a≤A) (bB : b≤B) (cC : c≤C) :
      u*a+s*b+d*c ≤ u*A+s*B+d*C :=
    add_le_add (add_le_add (mul_le_mul_of_nonneg_left aA up) (mul_le_mul_of_nonneg_left bB stay))
      (mul_le_mul_of_nonneg_left cC hd.le)
  have harm (j : ℕ) : u*r^j+s*r^(j+1)+d*r^(j+2) = r^(j+1) := by
    dsimp [s,u];rw [pow_succ r (j+1),pow_succ];ring
  have bounded (t j : ℕ) : 0 ≤ hitBy u d t j ∧ hitBy u d t j ≤ r^j := by
    induction t generalizing j with
    | zero => cases j <;> simp [hitBy,hr.le]
    | succ t ih =>
      cases j with
      | zero => simp [hitBy]
      | succ j =>
        change 0 ≤ u*_+s*_+d*_ ∧ _ ≤ _
        refine ⟨?_,(shift (ih j).2 (ih (j+1)).2 (ih (j+2)).2).trans (harm j).le⟩
        simpa using shift (ih j).1 (ih (j+1)).1 (ih (j+2)).1
  have incr (t j : ℕ) : hitBy u d t j ≤ hitBy u d (t+1) j := by
    induction t generalizing j with
    | zero => cases j with
              | zero => simp [hitBy]
              | succ j => exact (bounded 1 (j+1)).1
    | succ t ih =>
      cases j with
      | zero => exact le_rfl
      | succ j => exact shift (ih j) (ih (j+1)) (ih (j+2))
  let H (j : ℕ) := ⨆ t, hitBy u d t j
  have conv (j : ℕ) : Tendsto (fun t => hitBy u d t j) atTop (𝓝 (H j)) :=
    tendsto_atTop_ciSup (monotone_nat_of_le_succ (fun t => incr t j))
      ⟨r^j,fun _ ⟨t,et⟩ => et ▸ (bounded t j).2⟩
  have zero : H 0=1 := by
    apply tendsto_nhds_unique (conv 0)
    have all (t : ℕ) : hitBy u d t 0=1 := by cases t <;> simp [hitBy]
    simpa only [all] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1))
  have vanish : Tendsto H atTop (𝓝 0) := by
    apply squeeze_zero (fun j => ge_of_tendsto' (conv j) fun t => (bounded t j).1)
      (fun j => le_of_tendsto' (conv j) fun t => (bounded t j).2)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1)
  have eqn (j : ℕ) : H (j+1) = u*H j+s*H (j+1)+d*H (j+2) := by
    apply tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 (conv (j+1)))
    exact (((conv j).const_mul u).add ((conv (j+1)).const_mul s)).add ((conv (j+2)).const_mul d)
  have diff (j : ℕ) : H (j+1)-r*H j=H 1-r := by
    induction j with
    | zero => simp [zero]
    | succ j ih =>
      apply Eq.trans _ ih
      apply mul_left_cancel₀ hd.ne'
      have E := eqn j
      dsimp [s,u] at E
      linarith only [E]
  have value : H 1-r = 0 := by
    have a := ((tendsto_add_atTop_iff_nat 1).2 vanish).sub (vanish.const_mul r)
    have b : Tendsto (fun j => H (j+1)-r*H j) atTop (𝓝 (H 1-r)) := by
      simp only [diff]
      exact tendsto_const_nhds
    simpa using tendsto_nhds_unique b a
  have identified (j : ℕ) : H j = r^j := by
    induction j with
    | zero => simpa using zero
    | succ j ih =>
      rw [pow_succ]
      have D := diff j
      rw [ih,value] at D
      linarith
  simpa only [identified] using conv k

#print axioms prescribed_law
#print axioms barrier
#print axioms eventual_hit
end RuinFamily
