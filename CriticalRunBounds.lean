import RunLengthArea
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection CenterGrowth

theorem inward_maxDen {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (inward:Inward f x):
    ∃ K:ℕ,∀ n:ℕ,(maxDen (bit x) n)^2≤K*2^n:=by
  have unit:x∈Icc (0:ℝ) 1:=⟨half.1.le,by linarith [half.2]⟩
  obtain ⟨N,center⟩:=inward_centered_bound hf unit fx inward
  obtain ⟨K,cap⟩:=uniform_bound center
  refine ⟨K,fun n=>?_⟩
  obtain ⟨a,b⟩:=cell_address half.1.le n
  have loc:Located n (address x n) x:=⟨a,b.le⟩
  have sz:address x n<2^n:=by
    apply (Nat.floor_lt (mul_nonneg (by positivity) half.1.le)).mpr
    push_cast
    simpa using mul_lt_mul_of_pos_left (by linarith [half.2] : x<1) (by positivity : 0<(2:ℝ)^n)
  unfold maxDen;rw [pair_address half.1.le (by linarith [half.2])]
  exact cap n _ sz loc

theorem bounded_runs_of_area {s:ℕ→Bool} {K:ℕ}
    (cap:∀ n:ℕ,(maxDen s n)^2≤K*2^n)
    (floor_:∀ n:ℕ,16≤n+2 → s n≠s (n+1) → 2^(n+2)≤4*rayArea s (n+2))
    (recur:∀ a:ℕ,∀ v:Bool,∃ j:ℕ,s (a+j)=v):
    ∀ a:ℕ,Mixed s a (a+(16+8*K)):=by
  intro a v
  let t:=Nat.find (recur a v)
  have hit:s (a+t)=v:=Nat.find_spec (recur a v)
  have zero:∀ j<t,s (a+j)=(!v):=by
    intro j jlt
    have ne:=Nat.find_min (recur a v) jlt
    cases h:s (a+j) <;> cases v <;> simp_all
  have bound:t<16+8*K:=by
    by_cases early:a+t+1<16
    · omega
    by_cases tp:t=0
    · omega
    let n:=a+(t-1)
    have last:n+1=a+t:=by dsimp [n];omega
    have pre:s n=(!v):=zero (t-1) (by omega)
    have change_:s n≠s (n+1):=by rw [last,pre,hit];cases v <;> decide
    have lo:=floor_ n (by omega) change_
    rw [show n+2=a+t+1 by omega] at lo
    have hi:=area_after_run s a t (!v) zero
    have max_:=Nat.mul_le_mul_left (4*(t+1)^2) (cap a)
    have comp:=lo.trans (Nat.mul_le_mul_left 4 (hi.trans max_))
    have pp:0<2^a:=Nat.two_pow_pos a
    have z:2^t*2^a≤(8*K*(t+1)^2)*2^a:=by
      rw [pow_succ,pow_add] at comp
      nlinarith only [comp]
    exact run_polynomial_cap (Nat.le_of_mul_le_mul_right z pp)
  exact ⟨a+t,by omega,by omega,hit⟩

theorem semistable_bounded_runs {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (side:LeftOuter f x ∨ RightOuter f x)
    (inward:Inward f x):∃ B:ℕ,0<B ∧ ∀ a:ℕ,Mixed (bit x) a (a+B):=by
  have half:x∈Ioo (0:ℝ) (1/2):=⟨by linarith [win.1],by linarith [win.2]⟩
  obtain ⟨K,cap⟩:=inward_maxDen hf half fx inward
  have finite:¬Liouville x:=by
    apply excludes_liouville half.1
    rcases side with s|s
    · exact exponent_left hf half fx win.1 (fun v a b=>(s v ⟨a,b⟩).le)
    · exact exponent_right hf half fx win.2 (fun v a b=>(s v ⟨a,b⟩).le)
  have recur (a:ℕ) (v:Bool):∃ j:ℕ,bit x (a+j)=v:=by
    obtain ⟨i,l,_,val⟩:=fixed_mixed_block hf half fx finite a v
    exact ⟨i-a,by rwa [Nat.add_sub_of_le l]⟩
  exact ⟨16+8*K,by omega,bounded_runs_of_area cap (fun n h sw=>switch_area_floor hf win fx side h sw) recur⟩

#print axioms inward_maxDen
#print axioms bounded_runs_of_area
#print axioms semistable_bounded_runs
end MinkowskiSeparation.MixedGrowth

