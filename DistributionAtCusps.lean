import PeriodicDiskFourier
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Filter Topology Finset

noncomputable def seriesTerm (n:ℕ):ℂ := ((baseCurve ℚ).LFunction n:ℂ)/(n:ℂ)
noncomputable def weightedSum (w:ℕ→ℂ) (N:ℕ):ℂ := ∑n∈range N,w n * seriesTerm n

private theorem multiples_sum (p N:ℕ) (pos:0<p) (v:ℕ→ℂ):
    (∑n∈range (p*N),if p∣n then v (n/p) else 0)=∑n∈range N,v n := by
  classical
  rw [←sum_filter]
  apply sum_bij (fun n _=>n/p)
  · intro n hn
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul pos).mpr (by
      simpa only [Nat.mul_comm N p] using mem_range.mp (mem_filter.mp hn).1))
  · intro x hx y hy eq
    have X:=Nat.div_mul_cancel (mem_filter.mp hx).2
    have Y:=Nat.div_mul_cancel (mem_filter.mp hy).2
    rw [←X,←Y,eq]
  · intro m hm
    refine ⟨m*p,mem_filter.mpr ⟨mem_range.mpr ?_,dvd_mul_left _ _⟩,Nat.mul_div_cancel _ pos⟩
    simpa only [Nat.mul_comm p N] using Nat.mul_lt_mul_of_pos_right (mem_range.mp hm) pos
  · intro _ _;rfl

theorem curve_hecke_coeff {p:ℕ} (hp:p.Prime) (odd:p≠2) (n:ℕ) :
    ((baseCurve ℚ).LFunction (p*n):ℂ) = (arithmeticTrace p:ℂ)*((baseCurve ℚ).LFunction n:ℂ) -
      (if p∣n then (p:ℂ)*((baseCurve ℚ).LFunction (n/p):ℂ) else 0) := by
  have H:=odd_hecke hp odd n
  simp only [backTerm,lattice_coefficient] at H
  have K:(baseCurve ℚ).LFunction (p*n)=arithmeticTrace p*(baseCurve ℚ).LFunction n -
      (if p∣n then (p:ℤ)*(baseCurve ℚ).LFunction (n/p) else 0) := by
    by_cases d:p∣n <;> simp only [d,if_true,if_false] at H ⊢
    all_goals
      apply_fun Zsqrtd.re at H
      simpa using H
  exact_mod_cast K

theorem distribution_finite {p:ℕ} (hp:p.Prime) (odd:p≠2) (w:ℕ→ℂ) (N:ℕ):
    (p:ℂ)*weightedSum (fun n=>if p∣n then w (n/p) else 0) (p*(p*N)) +
      weightedSum (fun n=>w (p*n)) N =
      (arithmeticTrace p:ℂ)*weightedSum w (p*N) := by
  have P:(p:ℂ)≠0:=by exact_mod_cast hp.ne_zero
  have A (k:ℕ) : (p:ℂ)*seriesTerm (p*k)=((baseCurve ℚ).LFunction (p*k):ℂ)/(k:ℂ):=by
    simp only [seriesTerm,Nat.cast_mul,div_eq_mul_inv,mul_inv_rev]
    field_simp
  have group (m:ℕ) : (p:ℂ)*weightedSum (fun n=>if p∣n then w (n/p) else 0) (p*m)=
      ∑ k∈range m,w k*((baseCurve ℚ).LFunction (p*k):ℂ)/(k:ℂ) := by
    rw [weightedSum,mul_sum]
    calc
      _ = ∑n∈range (p*m),if p∣n then
          w (n/p)*((baseCurve ℚ).LFunction (p*(n/p)):ℂ)/(n/p:ℕ) else 0 := by
        apply sum_congr rfl
        intro n _
        by_cases h:p∣n
        · obtain ⟨k,rfl⟩:=h
          simp only [dvd_mul_right,if_true,Nat.mul_div_cancel_left _ hp.pos]
          rw [mul_left_comm,A];ring
        · simp [h]
      _ = _ := multiples_sum p m hp.pos (fun k=>w k*((baseCurve ℚ).LFunction (p*k):ℂ)/(k:ℂ))
  rw [group,weightedSum,weightedSum,mul_sum]
  have back:(∑n∈range (p*N),if p∣n then
      w n*((p:ℂ)*((baseCurve ℚ).LFunction (n/p):ℂ))/(n:ℂ) else 0)=∑n∈range N,w (p*n)*seriesTerm n := by
    rw [←multiples_sum p N hp.pos (fun n=>w (p*n)*seriesTerm n)]
    apply sum_congr rfl
    intro n _
    by_cases d:p∣n
    · obtain ⟨k,rfl⟩:=d
      simp only [dvd_mul_right,if_true,Nat.mul_div_cancel_left _ hp.pos,seriesTerm,Nat.cast_mul]
      simp [div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_left_comm,mul_comm,P]
    · simp [d]
  rw [←back,←sum_add_distrib]
  apply sum_congr rfl
  intro n _
  rw [curve_hecke_coeff hp odd]
  by_cases d:p∣n <;> simp only [d,if_true,if_false,seriesTerm] <;> ring

#print axioms curve_hecke_coeff
#print axioms distribution_finite
end PowerfulEuclid.CoefficientGrowth.GaussianShells
