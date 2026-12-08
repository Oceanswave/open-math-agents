import FiniteCoverReversal
namespace MinkowskiSeparation.MixedGrowth.Chords
open Set

def bracketData (H:ℕ) (l x r:ℝ) (a b c d:ℕ):Prop :=
  0<b ∧ 0<d ∧ b*c=a*d+1 ∧ b≤H ∧ d≤H ∧
    l≤(a:ℝ)/b ∧ (a:ℝ)/b≤x ∧ x≤(c:ℝ)/d ∧ (c:ℝ)/d≤r

theorem farey_width_real {a b c d:ℕ} (bp:0<b) (dp:0<d) (det:b*c=a*d+1):
    (c:ℝ)/d-(a:ℝ)/b=1/((b:ℝ)*d) := by
  have B:0<(b:ℝ):=by exact_mod_cast bp
  have D:0<(d:ℝ):=by exact_mod_cast dp
  have eq:(b:ℝ)*c=a*d+1:=by exact_mod_cast det
  field_simp;linarith only [eq]

theorem bounded_bracket (H:ℕ) (l x r:ℝ) (a b c d:ℕ) (init:bracketData H l x r a b c d):
    ∃ A B C D:ℕ,bracketData H l x r A B C D ∧ H < B+D := by
  by_cases enough:H < b+d
  · exact ⟨a,b,c,d,init,enough⟩
  obtain ⟨bp,dp,det,bh,dh,L,al,cr,R⟩:=init
  have bb:0<(b:ℝ):=by exact_mod_cast bp
  have dd:0<(d:ℝ):=by exact_mod_cast dp
  let m:ℝ:=((a+c:ℕ):ℝ)/(b+d:ℕ)
  have sep:(b:ℝ)*c=a*d+1:=by exact_mod_cast det
  have midL:(a:ℝ)/b < m:=by
    dsimp [m];push_cast
    apply (div_lt_div_iff₀ bb (add_pos bb dd)).mpr
    linarith only [sep]
  have midR:m < (c:ℝ)/d:=by
    dsimp [m];push_cast
    apply (div_lt_div_iff₀ (add_pos bb dd) dd).mpr
    linarith only [sep]
  by_cases lower : x ≤ m
  · apply bounded_bracket H l x r a b (a+c) (b+d)
    exact ⟨bp,by omega,by nlinarith only [det],bh,by omega,L,al,lower,midR.le.trans R⟩
  · apply bounded_bracket H l x r (a+c) (b+d) c d
    exact ⟨by omega,dp,by nlinarith only [det],by omega,dh,L.trans midL.le,(le_of_not_ge lower),cr,R⟩
termination_by H+1-(b+d)
decreasing_by all_goals omega

theorem half_approx_in_bracket {H Q a b c d:ℕ} {l x r:ℝ}
    (frame:bracketData H l x r a b c d) (tall:H < b+d) (big:8*(Q+1)^2+Q≤H) :
    ∃ p q:ℕ,Q < q ∧ q≤H ∧ (p:ℝ)/q∈Icc l r ∧ (q:ℝ)^2*|x-(p:ℝ)/q|≤1/2 := by
  obtain ⟨bp,dp,det,bh,dh,L,lo,hi,R⟩:=frame
  have B:0<(b:ℝ):=by exact_mod_cast bp
  have D:0<(d:ℝ):=by exact_mod_cast dp
  have width_:=farey_width_real bp dp det
  have whole:(c:ℝ)/d-(a:ℝ)/b=1/((b:ℝ)*d):=width_
  have upLeft:|x-(a:ℝ)/b|≤1/((b:ℝ)*d):=by rw [abs_of_nonneg (sub_nonneg.mpr lo)];linarith only [hi,whole]
  have upRight:|x-(c:ℝ)/d|≤1/((d:ℝ)*b):=by rw [abs_of_nonpos (sub_nonpos.mpr hi),mul_comm (d:ℝ) (b:ℝ)];linarith only [lo,whole]
  have scale {P q e:ℕ} (positive:0<q) (small:q≤Q) (large:H < q+e)
      (loc:(P:ℝ)/q∈Icc l r) (near:|x-(P:ℝ)/q|≤1/((q:ℝ)*e)) :
      ∃ p q:ℕ,Q < q ∧ q≤H ∧ (p:ℝ)/q∈Icc l r ∧ (q:ℝ)^2*|x-(p:ℝ)/q|≤1/2 := by
    let t:=Q/q+1
    have floor:Q < q*t:=by dsimp[t];have z:=Nat.mod_add_div Q q;have u:=Nat.mod_lt Q positive;rw [Nat.mul_add,Nat.mul_one];omega
    have ceil:q*t≤Q+q:=by dsimp[t];rw [Nat.mul_add,Nat.mul_one];have:=Nat.mod_add_div Q q;omega
    have cap:q*t≤H:=by nlinarith only [ceil,small,big,Nat.zero_le Q]
    have ee:8*(Q+1)^2 < e:=by omega
    have ep:0<e:=by omega
    have qpos:0<(q:ℝ):=by exact_mod_cast positive
    have epos:0<(e:ℝ):=by exact_mod_cast ep
    have same:((P*t:ℕ):ℝ)/(q*t:ℕ)=(P:ℝ)/q:=by
      have tp:0<(t:ℝ):=by dsimp[t];positivity
      push_cast;field_simp
    refine ⟨P*t,q*t,floor,cap,same ▸ loc,?_⟩
    rw [same]
    have top:(q*t)^2 ≤ (2*(Q+1))^2:=Nat.pow_le_pow_left (by omega) _
    have cut:2*(q*t)^2≤q*e:=by
      have z:e≤q*e:=Nat.le_mul_of_pos_left _ positive
      nlinarith only [ee,z,top]
    have fc:2*((q*t:ℕ):ℝ)^2≤(q:ℝ)*e:=by exact_mod_cast cut
    apply (mul_le_mul_of_nonneg_left near (sq_nonneg ((q*t:ℕ):ℝ))).trans
    rw [mul_one_div]
    exact (div_le_iff₀ (mul_pos qpos epos)).mpr (by linarith only [fc])
  by_cases small:b≤Q
  · exact scale bp small tall ⟨L,(lo.trans hi).trans R⟩ upLeft
  by_cases small':d≤Q
  · exact scale dp small' (by omega) ⟨L.trans (lo.trans hi),R⟩ upRight
  have sum:|x-(a:ℝ)/b|+|x-(c:ℝ)/d|=1/((b:ℝ)*d):=by
    rw [abs_of_nonneg (sub_nonneg.mpr lo),abs_of_nonpos (sub_nonpos.mpr hi)];linarith only [whole]
  have shape:(b:ℝ)*d≤(1/2:ℝ)*(b^2+d^2):=by nlinarith only [sq_nonneg ((b:ℝ)-d)]
  rcases balanced_root_bound B D sum shape with g|g
  · exact ⟨a,b,by omega,bh,⟨L,(lo.trans hi).trans R⟩,g⟩
  · exact ⟨c,d,by omega,dh,⟨L.trans (lo.trans hi),R⟩,g⟩

theorem seed_band_approx (Q:ℕ) {x:ℝ} (seed:x∈Icc (5/12:ℝ) (3/7)):
    ∃ p q:ℕ,Q < q ∧ q≤8*(Q+1)^2+Q+12 ∧ (p:ℝ)/q∈Icc (5/12:ℝ) (3/7) ∧
      (q:ℝ)^2*|x-(p:ℝ)/q|≤1/2 := by
  let H:=8*(Q+1)^2+Q+12
  have start:bracketData H (5/12) x (3/7) 5 12 3 7:=by
    refine ⟨by decide,by decide,by decide,by dsimp[H];omega,by dsimp[H];omega,?_,?_,?_,?_⟩
    · norm_num
    · exact seed.1
    · exact seed.2
    · norm_num
  obtain ⟨a,b,c,d,frame,tall⟩:=bounded_bracket H _ _ _ _ _ _ _ start
  exact half_approx_in_bracket frame tall (by omega)

#print axioms bounded_bracket
#print axioms half_approx_in_bracket
#print axioms seed_band_approx
end MinkowskiSeparation.MixedGrowth.Chords

