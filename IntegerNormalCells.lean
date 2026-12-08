import EffectiveFixedAddresses
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection

def normalCell (n i:ℕ):Prop:=
  i<2^n ∧ 5*2^n≤12*(i+1) ∧ 7*i≤3*2^n ∧
  (vertex n i).1*2^n≤(i+1)*(vertex n i).2 ∧
  i*(vertex n (i+1)).2≤(vertex n (i+1)).1*2^n ∧
  ∀ a:Fin (n+1),3*a.val+4≤n → interiorWord n i a.val

instance (n i:ℕ):Decidable (normalCell n i):=by unfold normalCell;infer_instance

theorem normal_cell_of_exponent {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (two:ExponentAtMostTwo x) (n:ℕ):
    normalCell n (address x n):=by
  have half:x∈Ioo (0:ℝ) (1/2):=⟨by linarith [win.1],by linarith [win.2]⟩
  have fin:=excludes_liouville half.1 two
  have nd:Nondyadic (f x):=by rw [fx];exact fun m i=>Orbit.no_left_dyadic hf half fx m i
  obtain ⟨sz,box⟩:=located_address hf ⟨half.1.le,by linarith [half.2]⟩ (by rw [fx];exact half.1.le) nd n
  rw [fx] at sz box
  let i:=address x n
  let l:=vertex n i
  let r:=vertex n (i+1)
  change (l.1:ℝ)≤x*l.2 ∧ x*r.2≤(r.1:ℝ) at box
  have addr:=cell_address half.1.le n
  change (i:ℝ)≤(2:ℝ)^n*x ∧ (2:ℝ)^n*x<(i:ℝ)+1 at addr
  have P:0≤(2:ℝ)^n:=by positivity
  have xlo:5≤12*x:=by linarith [win.1]
  have xhi:7*x≤3:=by linarith [win.2]
  refine ⟨sz,?_,?_,?_,?_,fun a h=>fixed_address_interior hf half fx fin n a.val h⟩
  · exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_left xlo P,addr.2] : (5:ℝ)*2^n≤12*((i:ℝ)+1))
  · exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_left xhi P,addr.1] : (7:ℝ)*i≤3*2^n)
  · exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_right box.1 P,mul_le_mul_of_nonneg_right addr.2.le (Nat.cast_nonneg l.2)] : (l.1:ℝ)*2^n≤((i:ℝ)+1)*l.2)
  · exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_right box.2 P,mul_le_mul_of_nonneg_right addr.1 (Nat.cast_nonneg r.2)] : (i:ℝ)*r.2≤(r.1:ℝ)*2^n)

def UniformCellDecision:Prop:=∀ h:ℕ,∃ n:ℕ,h≤n ∧ ∀ i j:ℕ,normalCell n i → normalCell n j →
  i/2^(n-h)=j/2^(n-h)

theorem equal_of_same_addresses {x y:ℝ} (xp:0≤x) (yp:0≤y) (same:∀ h,address x h=address y h):x=y:=by
  by_contra neq
  have dp:0 < |x-y|:=abs_pos.mpr (sub_ne_zero.mpr neq)
  obtain ⟨n,hn⟩:=exists_nat_gt (1/|x-y|)
  have growth:n<2^n:=Nat.lt_two_pow_self
  have far:1 < (2:ℝ)^n*|x-y|:=by
    have gr:(n:ℝ)<2^n:=by exact_mod_cast growth
    exact (div_lt_iff₀ dp).mp (hn.trans gr)
  obtain ⟨L,U⟩:=cell_address xp n
  obtain ⟨A,B⟩:=cell_address yp n
  rw [same n] at L U
  have bound:|(2:ℝ)^n*x-2^n*y|≤1:=abs_le.mpr ⟨by linarith only [L,B],by linarith only [U,A]⟩
  rw [←mul_sub,abs_mul,abs_of_pos (by positivity : 0<(2:ℝ)^n)] at bound
  exact (not_lt_of_ge bound) far

theorem unique_of_cell_decision {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (works:UniformCellDecision)
    {x y:ℝ} (hx:x∈Ioo (5/12:ℝ) (3/7)) (hy:y∈Ioo (5/12:ℝ) (3/7))
    (fx:f x=x) (fy:f y=y) (tx:ExponentAtMostTwo x) (ty:ExponentAtMostTwo y):x=y:=by
  have xp:0≤x:=by linarith [hx.1]
  have yp:0≤y:=by linarith [hy.1]
  apply equal_of_same_addresses xp yp
  intro h
  obtain ⟨n,hn,agree⟩:=works h
  simpa only [address_div xp hn,address_div yp hn] using
    agree _ _ (normal_cell_of_exponent hf hx fx tx n) (normal_cell_of_exponent hf hy fy ty n)

#print axioms normal_cell_of_exponent
#print axioms unique_of_cell_decision
end MinkowskiSeparation.MixedGrowth

