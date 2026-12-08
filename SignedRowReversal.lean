import RepeatTestExcludesSeven
open private MinkowskiLocalSlopes.Mesh.Orbit.narrow from DyadicFiber
open private MinkowskiSeparation.Bisection.nine_reverse from FixedPointTangencies
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh Bisection
open scoped Topology

def reversedRow:Prop:=∃ n i j:ℕ,i < j ∧ j ≤ 2^n ∧
  5*(vertex n i).2 < 12*(vertex n i).1 ∧ 7*(vertex n j).1 < 3*(vertex n j).2 ∧
  2^n*(vertex n i).1 < i*(vertex n i).2 ∧ j*(vertex n j).2 < 2^n*(vertex n j).1

def reversedGraph (f:ℝ→ℝ):Prop:=∃ a b:ℝ,5/12 < a ∧ a < b ∧ b < 3/7 ∧ a < f a ∧ f b < b

theorem row_at {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (unit:x∈Icc (0:ℝ) 1)
    {U:Set ℝ} (near:U∈𝓝 x):∃ N:ℕ,∀ n≥N,∃ i:ℕ,i < 2^n ∧ point n i∈U:=by
  obtain ⟨δ,dp,ball⟩:=Metric.mem_nhds_iff.mp near
  obtain ⟨N,hn⟩:=exists_nat_gt (1/δ)
  refine ⟨N,?_⟩
  intro n late
  obtain ⟨i,fit,L,R,_,_⟩:=locate hf unit n
  have width:=MinkowskiLocalSlopes.Mesh.Orbit.narrow n i fit
  have small:1/((n:ℝ)+1) < δ:=(div_lt_iff₀ (by positivity)).mpr (by
    have g:1 < (N:ℝ)*δ:=(div_lt_iff₀ dp).mp hn
    have tm:(N:ℝ) ≤ n:=by exact_mod_cast late
    nlinarith only [g,mul_le_mul_of_nonneg_right tm dp.le,dp])
  refine ⟨i,fit,ball ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_lt];constructor <;> linarith only [L,R,width,small,dp]

theorem vertex_comparison {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (n i j:ℕ) (si:i ≤ 2^n) (sj:j ≤ 2^n):
    (5*(vertex n i).2 < 12*(vertex n i).1 ∧ 7*(vertex n j).1 < 3*(vertex n j).2 ∧
     2^n*(vertex n i).1 < i*(vertex n i).2 ∧ j*(vertex n j).2 < 2^n*(vertex n j).1) ↔
    (5/12 < point n i ∧ point n j < 3/7 ∧ point n i < f (point n i) ∧ f (point n j) < point n j):=by
  rw [(mesh_value hf si).2,(mesh_value hf sj).2]
  have dp (v:ℕ):0 < ((vertex n v).2:ℝ):=by exact_mod_cast positive n v
  unfold point
  rw [div_lt_div_iff₀ (by norm_num : (0:ℝ)<12) (dp i),div_lt_div_iff₀ (dp j) (by norm_num : (0:ℝ)<7),
    div_lt_div_iff₀ (dp i) (by positivity : 0 < (2:ℝ)^n),div_lt_div_iff₀ (by positivity : 0 < (2:ℝ)^n) (dp j)]
  norm_cast
  constructor <;> rintro ⟨a,b,c,d⟩ <;> exact ⟨by simpa only [Nat.mul_comm] using a,by simpa only [Nat.mul_comm] using b,by simpa only [Nat.mul_comm] using c,by simpa only [Nat.mul_comm] using d⟩

theorem row_iff_graph {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):reversedRow ↔ reversedGraph f:=by
  constructor
  · rintro ⟨n,i,j,ij,sz,cert⟩
    obtain ⟨lo,hi,p,q⟩:=(vertex_comparison hf n i j (by omega) sz).mp cert
    have cmp:=point_order ij.le sz
    have neq:point n i≠point n j:=by rintro eq;rw [eq] at p;exact (not_lt_of_ge p.le) q
    exact ⟨_,_,lo,cmp.lt_of_ne neq,hi,p,q⟩
  · rintro ⟨a,b,al,ab,br,fa,fb⟩
    let c:=(a+b)/2
    have ac:a < c:=by dsimp [c];linarith
    have cb:c < b:=by dsimp [c];linarith
    have inside (t:ℝ) (l:5/12 < t) (r:t < 3/7):ContinuousAt f t:=hf.1.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
    have A:{t:ℝ | t∈Ioo (5/12) c ∧ t < f t}∈𝓝 a:=Filter.inter_mem (Ioo_mem_nhds al ac)
      (continuousAt_id.eventually_lt (inside a al (ab.trans br)) fa)
    have B:{t:ℝ | t∈Ioo c (3/7) ∧ f t < t}∈𝓝 b:=Filter.inter_mem (Ioo_mem_nhds cb br)
      ((inside b (al.trans ab) br).eventually_lt continuousAt_id fb)
    obtain ⟨N,lo⟩:=row_at hf (show a∈Icc (0:ℝ) 1 by constructor <;> linarith) A
    obtain ⟨M,hi⟩:=row_at hf (show b∈Icc (0:ℝ) 1 by constructor <;> linarith) B
    let n:=max N M
    obtain ⟨i,fi,⟨li,ic⟩,p⟩:=lo n (le_max_left ..)
    obtain ⟨j,fj,⟨cj,jr⟩,q⟩:=hi n (le_max_right ..)
    have ij:i < j:=by
      by_contra! order_
      exact (not_lt_of_ge (point_order order_ fi.le)) (ic.trans cj)
    exact ⟨n,i,j,ij,fj.le,(vertex_comparison hf n i j fi.le fj.le).mpr ⟨li,jr,p,q⟩⟩

theorem nine_of_reversed_row {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (row:reversedRow):hasNine f:=by
  obtain ⟨a,b,l,lt,r,fa,fb⟩:=(row_iff_graph hf).mp row
  exact MinkowskiSeparation.Bisection.nine_reverse hf l lt r fa fb

#print axioms row_iff_graph
#print axioms nine_of_reversed_row
end MinkowskiSeparation.MixedGrowth.Chords
