import UpperSupportTails
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem fixed_chart_trace {s : Box} {z : ℝ} (zp : 0 ≤ z) (bp : 0 < s.b)
    (unit : s.b*s.c=s.a*s.d+1) (fix : ray s z=z) :
    (weight s z)^2+1=((s.b:ℝ)+s.c)*weight s z := by
  have wp:0 < weight s z:=by unfold weight;positivity
  change ((s.a:ℝ)*1+s.c*z)/((s.b:ℝ)*1+s.d*z)=z at fix
  simp only [mul_one] at fix
  have h:=(div_eq_iff (show (s.b:ℝ)+s.d*z≠0 from wp.ne')).mp fix
  have det:(s.b:ℝ)*s.c=s.a*s.d+1:=by exact_mod_cast unit
  unfold weight
  linear_combination -(s.d:ℝ)*h-det

theorem no_integral_trace_at_scale (M A : ℕ) (big : 1 < M) {w : ℝ}
    (tr : w^2+1=(A:ℝ)*w) (eq : w^2=M) : False := by
  have sq:=congrArg (fun v:ℝ=>v^2) tr
  rw [eq,mul_pow,eq] at sq
  have natEq:(M+1)^2=A^2*M:=by exact_mod_cast sq
  have dv:M ∣ (M+1)^2:=natEq ▸ dvd_mul_left _ _
  have cop:M.Coprime ((M+1)^2):=(Nat.coprime_self_add_right.mpr (Nat.coprime_one_right M)).pow_right 2
  have one:=Nat.eq_one_of_dvd_coprimes cop (dvd_refl M) dv
  omega

theorem bounded_scale_fixed {G : ℝ → Prop} {P k c u : ℝ} (pos : 0 < P) (kp : 0 < k)
    (cp : 0 < c) (initial : G P) (bounds : ∀ p,G p → c ≤ p ∧ p ≤ u)
    (step : ∀ p,0 < p → G p → G (k*p)) : k=1 := by
  have orbit (n : ℕ) : G (k^n*P) := by
    induction n with
    | zero=>simpa using initial
    | succ n ih=>rw [pow_succ];convert step _ (by positivity) ih using 1 <;> ring
  rcases lt_trichotomy k 1 with less|eq|more
  · obtain ⟨n,h⟩:=pow_unbounded_of_one_lt (P/c) ((one_lt_inv₀ kp).mpr less)
    rw [inv_pow] at h
    have hp:0 < k^n:=by positivity
    have b:=(bounds _ (orbit n)).1
    have v:(P/c)*k^n < 1:=by simpa only [one_div] using (lt_div_iff₀ hp).mp (show P/c < 1/k^n by simpa only [one_div] using h)
    exfalso
    have e:(P/c)*k^n=(P*k^n)/c:=by ring
    rw [e,div_lt_one cp] at v
    linarith only [v,b]
  · exact eq
  · obtain ⟨n,h⟩:=pow_unbounded_of_one_lt (u/P) more
    have v:=(div_lt_iff₀ pos).mp h
    exact False.elim (not_lt_of_ge (bounds _ (orbit n)).2 v)

#print axioms fixed_chart_trace
#print axioms no_integral_trace_at_scale
#print axioms bounded_scale_fixed
end MinkowskiSeparation.MixedGrowth.Chords

