import ProjectiveCapacity
namespace MinkowskiProjective
open Set Finset OMA.S_oeis_a048820
noncomputable def children (f : ℝ→ℝ) (n j : ℕ) : Finset ℕ := by
  classical
  exact (range 64).filter (Occupied f n j 6)
noncomputable def descendants (f : ℝ→ℝ) (n j : ℕ) : ℕ→Finset ℕ
  | 0=>{j}
  | m+1=>by
    classical
    exact (descendants f n j m).biUnion fun z=>(children f (n+6*m) z).image (fun i=>64*z+i)

theorem tree_card {f : ℝ→ℝ} {K : ℕ} (bound : ∀ n j,(children f n j).card≤K)
    (n j m : ℕ) : (descendants f n j m).card≤K^m := by
  classical
  induction m with
  | zero=>simp [descendants]
  | succ m ih=>
    simp only [descendants,pow_succ]
    apply le_trans (Finset.card_biUnion_le_card_mul _ _ K ?_) (Nat.mul_le_mul_right K ih)
    intro z hz
    exact Finset.card_image_le.trans (bound _ _)

theorem tree_mem {f : ℝ→ℝ} {x : ℝ} (hx : x∈Icc (0:ℝ) 1) (fx : f x=x) (m z : ℕ)
    (low : (z:ℝ)<64^m*x) (high : (64:ℝ)^m*x<z+1) :
    z∈descendants f 0 0 m := by
  classical
  induction m generalizing z with
  | zero=>
    simp only [pow_zero,one_mul] at low
    have small : (z:ℝ)<1:=low.trans_le hx.2
    have zero : z=0:=by exact_mod_cast (show (z:ℝ)=0 by
      have z' : z<1:=by exact_mod_cast small
      exact_mod_cast (by omega : z=0))
    simp [descendants,zero]
  | succ m ih=>
    let j:=z/64
    let i:=z%64
    have iz : i<64:=Nat.mod_lt _ (by decide)
    have split : 64*j+i=z:=by dsimp [i,j];omega
    have splitR : (64:ℝ)*j+i=z:=by exact_mod_cast split
    have i0 : (0:ℝ) ≤ i:=by positivity
    have i64 : (i:ℝ)+1≤64:=by exact_mod_cast iz
    rw [pow_succ] at low high
    have a : (j:ℝ)<64^m*x:=by nlinarith only [low,splitR,i0]
    have b : (64:ℝ)^m*x<j+1:=by nlinarith only [high,splitR,i64]
    have tree := ih j a b
    change z∈(descendants f 0 0 m).biUnion _
    apply Finset.mem_biUnion.mpr
    refine ⟨j,tree,Finset.mem_image.mpr ⟨i,?_,split⟩⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr iz,x,hx,fx,?_,?_⟩
    all_goals
      simp only [zero_add,show (2:ℕ)^6=64 by decide,split,pow_add,pow_mul,show (2:ℝ)^6=64 by norm_num]
      assumption

def dyadics : Set ℝ:=Set.range fun p : ℕ×ℕ=>(p.2:ℝ)/64^p.1
theorem dyadics_countable : dyadics.Countable:=Set.countable_range _
noncomputable def intervalBox (m j : ℕ) : Set ℝ:=Icc ((j:ℝ)/64^m) ((j+1:ℝ)/64^m)

theorem tree_cover {f : ℝ→ℝ} (m : ℕ) :
    {x∈Icc (0:ℝ) 1 | f x=x} \ dyadics ⊆ ⋃ j : descendants f 0 0 m, intervalBox m j.val := by
  rintro x ⟨⟨hx,fx⟩,outside⟩
  let z:=⌊(64:ℝ)^m*x⌋₊
  have pos : (0:ℝ)<64^m:=by positivity
  have ha : (z:ℝ)≤64^m*x:=Nat.floor_le (mul_nonneg pos.le hx.1)
  have hb : (64:ℝ)^m*x<z+1:=Nat.lt_floor_add_one _
  have strict : (z:ℝ)<64^m*x:=by
    apply lt_of_le_of_ne ha
    intro e
    apply outside
    exact ⟨(m,z),(div_eq_iff pos.ne').mpr (by linarith only [e,mul_comm ((64:ℝ)^m) x])⟩
  refine Set.mem_iUnion.mpr ⟨⟨z,tree_mem hx fx m z strict hb⟩,?_,?_⟩
  · exact (div_le_iff₀ pos).mpr (by linarith only [ha,mul_comm ((64:ℝ)^m) x])
  · exact (le_div_iff₀ pos).mpr (by linarith only [hb,mul_comm ((64:ℝ)^m) x])
#print axioms tree_cover
end MinkowskiProjective

