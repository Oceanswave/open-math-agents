import NormalCrossing
open private MinkowskiLocalSlopes.Mesh.Blocks.local_area from RareDigits
namespace MinkowskiLocalSlopes.Mesh.Blocks
open Set OMA.S_oeis_a048820

def weight (i : ℕ) := Nat.log2 ((gain 6 i)^64)
def score (m j : ℕ) := ((digits m j).map weight).sum

private theorem lower_weight (xs : List ℕ) :
    2^(xs.map weight).sum ≤ (xs.map (gain 6)).prod^64 := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    simp only [List.map_cons,List.sum_cons,List.prod_cons,pow_add,mul_pow]
    have nz : gain 6 x≠0 := by simp [gain]
    exact Nat.mul_le_mul (Nat.log2_self_le (pow_ne_zero _ nz)) ih

theorem score_bound (n j : ℕ) :
    2^(score (n/6) (j/2^(n%6)))≤(area n j)^64 := by
  have a:=lower_weight (digits (n/6) (j/2^(n%6)))
  have b:=total_gain (n/6) (j/2^(n%6))
  have c:=area_ancestor (6*(n/6)) (n%6) j
  rw [Nat.div_add_mod] at c
  exact a.trans (Nat.pow_le_pow_left (b.trans c) _)

theorem exponent_bound {n j : ℕ} (small : area n j≤(n+1)^8*2^n) :
    score (n/6) (j/2^(n%6))≤64*n+512*(Nat.log2 (n+1)+1) := by
  have a:=score_bound n j
  have b:=Nat.pow_le_pow_left small 64
  have k : n+1≤2^(Nat.log2 (n+1)+1) := Nat.lt_log2_self.le
  have g:=Nat.mul_le_mul_right (2^n) (Nat.pow_le_pow_left k 8)
  have e:=Nat.pow_le_pow_left g 64
  have z:=a.trans (b.trans e)
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_add] at z
  have one:= (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp z
  omega

theorem rare_score {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x y : ℝ}
    (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) (xy : x<y)
    (cx : f x=curve x) (cy : f y=curve y) :
    ∃ z∈Icc (24/55:ℝ) (7/16), f z=curve z ∧ ∀ base : ℕ,∃ n>base,
      score (n/6) (indexAt (curve z) n/2^(n%6))≤64*n+512*(Nat.log2 (n+1)+1) := by
  obtain ⟨z,hz,eq,wide⟩:=recurring_wide hf hx hy xy cx cy
  have nonneg : 0≤curve z := by unfold curve;exact div_nonneg (by linarith [hz.1]) (by linarith [hz.2])
  have ltOne : curve z<1 := by unfold curve;apply (div_lt_one (by linarith [hz.2])).mpr;linarith [hz.2]
  refine ⟨z,hz,eq,?_⟩
  intro base
  obtain ⟨n,late,j,bound,cheap,near⟩:=wide base
  exact ⟨n,late,exponent_bound (MinkowskiLocalSlopes.Mesh.Blocks.local_area nonneg ltOne bound near cheap)⟩
end MinkowskiLocalSlopes.Mesh.Blocks

