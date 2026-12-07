import SignedBisection
import NontrivialFixedIrrational
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set

theorem path_unique {x y:ℝ} (bx:∀ n,x∈bracket n) (by_:∀ n,y∈bracket n) : x=y:=by
  by_contra ne
  have p:0 < |x-y|:=abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨n,large⟩:=pow_unbounded_of_one_lt (1/|x-y|) (by norm_num : (1:ℝ)<2)
  have mp:0<(2:ℝ)^(16+n):=by positivity
  obtain ⟨l,r⟩:=mem_cell.mp (bx n)
  obtain ⟨u,v⟩:=mem_cell.mp (by_ n)
  have lim:(2:ℝ)^(16+n)*|x-y|≤1:=by
    rw [←abs_of_nonneg mp.le,←abs_mul,mul_sub]
    apply abs_le.mpr
    exact ⟨by linarith only [l,v],by linarith only [r,u]⟩
  have grow:(2:ℝ)^n ≤ 2^(16+n):=pow_le_pow_right₀ (by norm_num) (by omega)
  exact (not_lt_of_ge lim) ((div_lt_iff₀ p).mp (large.trans_le grow))

theorem disjoint_at_fixed {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (fixed:f x=x) (n:ℕ) (chosen:x∈bracket (n+1)) : x∉discarded n:=by
  intro off
  let s:=path n
  let k:=16+n+1
  have pair:x∈cell k (2*s.j) ∧ x∈cell k (2*s.j+1):=by
    change x∈cell k (if takeLeft s then s.left else s.right).j at chosen
    change x∈cell k (if takeLeft s then 2*s.j+1 else 2*s.j) at off
    by_cases h:takeLeft s
    · simpa only [if_pos h,Box.left] using And.intro chosen off
    · simpa only [if_neg h,Box.right] using And.intro off chosen
  have lo:=(mem_cell.mp pair.2).1
  have hi:=(mem_cell.mp pair.1).2
  push_cast at lo hi
  have eq:x=((2*s.j+1:ℕ):ℝ)/2^k:=by
    apply (eq_div_iff (by positivity : (2:ℝ)^k≠0)).mpr
    push_cast
    linarith only [lo,hi,mul_comm x ((2:ℝ)^k)]
  exact Orbit.no_left_dyadic hf (unit (seed (n+1) chosen)) fixed k _ eq

theorem uniqueness_iff_clear {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) :
    (∀ x∈cell 16 27549,∀ y∈cell 16 27549,f x=x → f y=y → x=y) ↔
    ∀ n:ℕ,Clear (16+n+1) (sibling n):=by
  obtain ⟨x,fx,hx⟩:=canonical_exists hf
  constructor
  · intro single n
    apply (clear_iff hf (discarded_seed n)).mpr
    intro z hz fz
    have eq:=single z (discarded_seed n hz) x (seed 0 (hx 0)) fz fx
    exact disjoint_at_fixed hf fx n (hx (n+1)) (eq ▸ hz)
  · intro all
    have follow:∀ y∈cell 16 27549,f y=y → ∀ n:ℕ,y∈bracket n:=by
      intro y hy fy n
      induction n with
      | zero=>exact hy
      | succ n ih=>
        rw [←split_union n] at ih
        rcases ih with kept|off
        · exact kept
        · exact ((clear_iff hf (discarded_seed n)).mp (all n) y off fy).elim
    intro a ha b hb fa fb
    exact path_unique (follow a ha fa) (follow b hb fb)
#print axioms uniqueness_iff_clear
end MinkowskiSeparation.Bisection

