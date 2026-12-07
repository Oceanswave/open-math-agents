import ProjectiveTree
namespace MinkowskiProjective.Scale
open Set Finset OMA.S_oeis_a048820
noncomputable def cells (f : ℝ→ℝ) (w n j : ℕ) : Finset ℕ:=by
  classical
  exact (range (2^w)).filter (Occupied f n j w)
noncomputable def tree (f : ℝ→ℝ) (w n j : ℕ) : ℕ→Finset ℕ
  | 0=>{j}
  | m+1=>by
    classical
    exact (tree f w n j m).biUnion fun z=>(cells f w (n+w*m) z).image (fun i=>2^w*z+i)

theorem size {f : ℝ→ℝ} {K w : ℕ} (bound : ∀ n j,(cells f w n j).card≤K)
    (n j m : ℕ) : (tree f w n j m).card≤K^m := by
  classical
  induction m with
  | zero=>simp [tree]
  | succ m ih=>
    simp only [tree,pow_succ]
    apply le_trans (Finset.card_biUnion_le_card_mul _ _ K ?_) (Nat.mul_le_mul_right K ih)
    intro z hz
    exact Finset.card_image_le.trans (bound _ _)

theorem member {f : ℝ→ℝ} {x : ℝ} (hx : x∈Icc (0:ℝ) 1) (fx : f x=x) (w m z : ℕ)
    (low : (z:ℝ)<((2:ℝ)^w)^m*x) (high : ((2:ℝ)^w)^m*x<z+1) :
    z∈tree f w 0 0 m := by
  classical
  induction m generalizing z with
  | zero=>
    simp only [pow_zero,one_mul] at low
    have one : z<1:=by exact_mod_cast low.trans_le hx.2
    simp [tree,show z=0 by omega]
  | succ m ih=>
    let b:ℕ:=2^w
    let j:=z/b
    let i:=z%b
    have pos : 0<b:=by dsimp [b];positivity
    have pos' : (0:ℝ)<b:=by exact_mod_cast pos
    have lim : i<b:=Nat.mod_lt _ pos
    have split : b*j+i=z:=Nat.div_add_mod z b
    have eq : (b:ℝ)*j+i=z:=by exact_mod_cast split
    have bz : (b:ℝ)=(2:ℝ)^w:=by simp [b]
    have round : ((2:ℝ)^w)^(m+1)*x=b*(((2:ℝ)^w)^m*x):=by rw [bz,pow_succ];ring
    rw [round] at low high
    have i0 : (0:ℝ) ≤ i:=by positivity
    have il : (i:ℝ)+1≤b:=by exact_mod_cast lim
    have a : (j:ℝ)<((2:ℝ)^w)^m*x:=by
      apply (mul_lt_mul_iff_right₀ pos').mp
      linarith only [low,eq,i0]
    have h : ((2:ℝ)^w)^m*x<j+1:=by
      apply (mul_lt_mul_iff_right₀ pos').mp
      rw [mul_add,mul_one]
      linarith only [high,eq,il]
    apply Finset.mem_biUnion.mpr
    refine ⟨j,ih j a h,Finset.mem_image.mpr ⟨i,?_,split⟩⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr lim,x,hx,fx,?_,?_⟩
    all_goals
      simp only [zero_add,show 2^w*j+i=z from split,pow_add,pow_mul]
      rw [show ((2:ℝ)^w)^m*2^w*x=b*(((2:ℝ)^w)^m*x) by rw [bz];ring]
      assumption

def dyadics (w : ℕ) : Set ℝ:=Set.range fun p : ℕ×ℕ=>(p.2:ℝ)/((2:ℝ)^w)^p.1
noncomputable def box (w m j : ℕ) : Set ℝ:=Icc ((j:ℝ)/((2:ℝ)^w)^m) ((j+1:ℝ)/((2:ℝ)^w)^m)
theorem cover {f : ℝ→ℝ} (w m : ℕ) :
    {x∈Icc (0:ℝ) 1 | f x=x} \ dyadics w ⊆ ⋃ j : tree f w 0 0 m, box w m j.val := by
  rintro x ⟨⟨hx,fx⟩,outside⟩
  let z:=⌊((2:ℝ)^w)^m*x⌋₊
  have pos : (0:ℝ)<((2:ℝ)^w)^m:=by positivity
  have ha : (z:ℝ)≤((2:ℝ)^w)^m*x:=Nat.floor_le (mul_nonneg pos.le hx.1)
  have hb : ((2:ℝ)^w)^m*x<z+1:=Nat.lt_floor_add_one _
  have strict : (z:ℝ)<((2:ℝ)^w)^m*x:=by
    apply lt_of_le_of_ne ha
    intro e
    apply outside
    exact ⟨(m,z),(div_eq_iff pos.ne').mpr (by linarith only [e,mul_comm (((2:ℝ)^w)^m) x])⟩
  refine Set.mem_iUnion.mpr ⟨⟨z,member hx fx w m z strict hb⟩,?_,?_⟩
  · exact (div_le_iff₀ pos).mpr (by linarith only [ha,mul_comm (((2:ℝ)^w)^m) x])
  · exact (le_div_iff₀ pos).mpr (by linarith only [hb,mul_comm (((2:ℝ)^w)^m) x])
#print axioms cover
end MinkowskiProjective.Scale

