import IntegerPhaseBudget
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh

theorem phaseWeights_append (r n m c A B:ℕ) :
    phaseWeights r (n+m) c A B =
      let v:=phaseWeights r n c A B
      phaseWeights r m ((nextPhase r)^[n] c) v.1 v.2 := by
  induction n generalizing c A B with
  | zero=>simp [phaseWeights]
  | succ n ih=>
    rw [Nat.succ_add,Function.iterate_succ_apply]
    by_cases h:c%2=1 <;> simp only [phaseWeights,h,if_true,if_false,ih]

theorem phaseWeights_mono (r n c:ℕ) {a b A B:ℕ} (L:a≤A) (R:b≤B) :
    let p:=phaseWeights r n c a b
    let q:=phaseWeights r n c A B
    p.1 ≤ q.1 ∧ p.2 ≤ q.2 := by
  induction n generalizing c a b A B with
  | zero=>exact ⟨L,R⟩
  | succ n ih=>
    by_cases h:c%2=1 <;> simp only [phaseWeights,h,if_true,if_false]
    · exact ih _ L (Nat.add_le_add L R)
    · exact ih _ (Nat.add_le_add L R) R

theorem phaseWeights_scale (r n c a b t:ℕ) :
    phaseWeights r n c (t*a) (t*b)=
      let p:=phaseWeights r n c a b
      (t*p.1,t*p.2) := by
  induction n generalizing c a b with
  | zero=>rfl
  | succ n ih=>by_cases h:c%2=1 <;> simp only [phaseWeights,h,if_true,if_false,←Nat.mul_add,ih]

theorem repeated_growth {r c p g:ℕ} (cycle:((nextPhase r)^[p]) c=c)
    (first:g≤(phaseWeights r p c 1 1).1) (second:g≤(phaseWeights r p c 1 1).2) (k:ℕ):
    g^k ≤ (phaseWeights r (p*k) c 1 1).1 ∧ g^k ≤ (phaseWeights r (p*k) c 1 1).2 := by
  induction k with
  | zero=>simp [phaseWeights]
  | succ k ih=>
    rw [Nat.mul_succ,Nat.add_comm (p*k),phaseWeights_append,cycle]
    have m:=phaseWeights_mono r (p*k) c first second
    have sc:=phaseWeights_scale r (p*k) c 1 1 g
    simp only [Nat.mul_one] at sc
    dsimp only at m ⊢
    rw [sc] at m
    rw [pow_succ']
    exact ⟨(Nat.mul_le_mul_left _ ih.1).trans m.1,(Nat.mul_le_mul_left _ ih.2).trans m.2⟩

theorem supercritical_gain {g T:ℕ} (tp:0<T) (gain:T<g*g) :
    3*T^(2*T) ≤ (g^(2*T))^2 := by
  have tp':0<(T:ℝ):=by exact_mod_cast tp
  have G:(T:ℝ)+1 ≤ (g:ℝ)^2:=by exact_mod_cast (show T+1≤g^2 by rw [pow_two];omega)
  have C:(1:ℝ)+1/T ≤ (g:ℝ)^2/T:=by rw [le_div_iff₀ tp'];field_simp; nlinarith only [G,tp']
  have nb:(0:ℝ)≤1+1/T:=by positivity
  have K:=pow_le_pow_left₀ nb C (2*T)
  have H:=one_add_mul_le_pow (a:=1/(T:ℝ)) (by linarith only [show 0<(1:ℝ)/T by positivity] : (-2:ℝ) ≤ 1/(T:ℝ)) (2*T)
  have E:1+((2*T:ℕ):ℝ)*(1/T)=3:=by push_cast;field_simp;ring
  rw [E] at H
  rw [div_pow] at K
  have out:3*(T:ℝ)^(2*T) ≤ ((g:ℝ)^2)^(2*T):=(le_div_iff₀ (pow_pos tp' _)).mp (H.trans K)
  have flip:((g:ℝ)^2)^(2*T)=((g:ℝ)^(2*T))^2:=by rw [←pow_mul,←pow_mul,Nat.mul_comm 2 (2*T)]
  rw [flip] at out
  exact_mod_cast out

theorem growing_period_limits_depth {b h t r k e:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s)
    (odd:Odd r) (S:PrimitiveScale b h s t r k e) (p:ℕ)
    (cycle:((nextPhase r)^[p]) ((r-e)/2)=(r-e)/2)
    (grow: let v:=phaseWeights r p ((r-e)/2) 1 1; 2^p < (min v.1 v.2)^2) :
    b < p*(2*2^p) ∨ t+k ≤ p*(2*2^p) := by
  by_contra! Dp
  let c:=(r-e)/2
  let v:=phaseWeights r p c 1 1
  let g:=min v.1 v.2
  let T:=2^p
  let n:=p*(2*T)
  let u:=phaseWeights r n c 1 1
  have G:=primitive_phase_budget fl D odd S n Dp.1 (by dsimp [n,T];omega)
  change 49*u.2^2+400*u.1*u.2 < 50+504*2^(n+1) at G
  have low:=repeated_growth (g:=g) cycle (Nat.min_le_left _ _) (Nat.min_le_right _ _) (2*T)
  change g^(2*T) ≤ u.1 ∧ g^(2*T) ≤ u.2 at low
  have gain:T<g*g:=by simpa only [pow_two] using grow
  have Tpos:0<T:=Nat.two_pow_pos _
  have a:=supercritical_gain Tpos gain
  have bnd:3*T^(2*T) ≤ u.1*u.2:=a.trans (by rw [pow_two];exact Nat.mul_le_mul low.1 low.2)
  have E:2^(n+1)=T^(2*T)*2:=by dsimp only [n,T];rw [pow_succ,pow_mul]
  have pos:0<T^(2*T):=Nat.pow_pos Tpos
  rw [E,Nat.mul_assoc 400] at G
  omega

#print axioms growing_period_limits_depth
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
