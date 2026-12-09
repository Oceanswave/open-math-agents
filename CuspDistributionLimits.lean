import DistributionAtCusps
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Filter Topology Finset

noncomputable def periodValue (w:ℕ→ℂ):ℂ := limUnder atTop (weightedSum w)

theorem periodic_sum_tends (est:halfDiskEstimate) {m:ℕ} (posM:0 < m) (w:ℕ→ℂ)
    (period:∀n:ℕ,w (n % m)=w n) : Tendsto (weightedSum w) atTop (𝓝 (periodValue w)) := by
  letI : NeZero m:=⟨posM.ne'⟩
  let W:=fun a:ZMod m=>w a.val
  obtain ⟨L,H,_⟩:=color_central_limit est posM W
  have limit:Tendsto (weightedSum w) atTop (𝓝 L):=by
    apply H.congr
    intro N
    unfold weightedSum
    apply sum_congr rfl
    intro n _
    simp [W,ZMod.val_natCast,period,seriesTerm,div_eq_mul_inv,mul_assoc]
  exact tendsto_nhds_limUnder ⟨L,limit⟩

theorem distribution_limit (est:halfDiskEstimate) {p:ℕ} (prime:p.Prime) (odd:p≠2)
    {m:ℕ} (posM:0 < m) (w:ℕ→ℂ) (period:∀n:ℕ,w (n % m)=w n) :
    (p:ℂ)*periodValue (fun n=>if p∣n then w (n/p) else 0) +
      periodValue (fun n=>w (p*n))=(arithmeticTrace p:ℂ)*periodValue w := by
  let u:=fun n:ℕ=>if p∣n then w (n/p) else 0
  let v:=fun n:ℕ=>w (p*n)
  have up:∀n:ℕ,u (n%(p*m))=u n:=by
    intro n
    have dv:p∣n%(p*m) ↔ p∣n:=Nat.dvd_mod_iff (dvd_mul_right p m)
    by_cases h:p∣n
    · obtain ⟨k,rfl⟩:=h
      simp only [u,Nat.mul_mod_mul_left,Nat.dvd_mul_right,if_true,Nat.mul_div_cancel_left _ prime.pos,period]
    · simp only [u,dv,h,if_false]
  have vp:∀n:ℕ,v (n % m)=v n:=by
    intro n
    dsimp only [v]
    calc
      _ = w ((p*(n % m)) % m) := (period _).symm
      _ = w ((p*n) % m) := by rw [Nat.mul_mod_mod]
      _ = _ := period _
  have T:Tendsto (fun k:ℕ=>p*k) atTop atTop:=by
    apply tendsto_atTop_mono (f:=fun k:ℕ=>k) _ tendsto_id
    exact fun k=>Nat.le_mul_of_pos_left k prime.pos
  have Ut:= (periodic_sum_tends est (Nat.mul_pos prime.pos posM) u up).comp (T.comp T)
  have Vt:=periodic_sum_tends est posM v vp
  have Wt:=(periodic_sum_tends est posM w period).comp T
  have total:=(Ut.const_mul (p:ℂ)).add Vt
  exact tendsto_nhds_unique (total.congr (distribution_finite prime odd w)) (Wt.const_mul _)

noncomputable def cuspWeight (b:ℕ) [NeZero b] (a:ℤ) (n:ℕ):ℂ :=
  ZMod.stdAddChar ((n:ZMod b)*(a:ZMod b))

theorem cuspWeight_period (b:ℕ) [NeZero b] (a:ℤ) (n:ℕ) :
    cuspWeight b a (n%b)=cuspWeight b a n := by simp [cuspWeight]

theorem cusp_ordinary_and_radial (est:halfDiskEstimate) (b:ℕ) [NeZero b] (a:ℤ) :
    Tendsto (weightedSum (cuspWeight b a)) atTop (𝓝 (periodValue (cuspWeight b a))) ∧
    Tendsto (fun m:ℕ=>∑n∈range ((m+1)^2),cuspWeight b a n*seriesTerm n*((m:ℂ)/(m+1))^n) atTop
      (𝓝 (periodValue (cuspWeight b a))) := by
  have S:=periodic_sum_tends est (NeZero.pos b) (cuspWeight b a) (cuspWeight_period b a)
  exact ⟨S,PowerfulEuclid.RadialLimits.conditional_cutoff S⟩

#print axioms distribution_limit
#print axioms cusp_ordinary_and_radial
end PowerfulEuclid.CoefficientGrowth.GaussianShells
