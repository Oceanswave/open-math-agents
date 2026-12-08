import FinitePeakSwaps
import CenteredWordBounds
open private MinkowskiLocalSlopes.Mesh.Orbit.narrow from DyadicFiber
namespace MinkowskiSeparation.MixedGrowth.Chords.Swap
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Jump Set
open scoped Topology

theorem matrix_as_short (s:ℕ→Bool) (n k:ℕ) :
    digitsMatrix s n k=short k (block s n k) := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [digitsMatrix,short,block,ih]
    let t:=block s n k
    cases bit_:s (n+k) <;> simp only [Bool.false_eq_true,if_false,if_true,Nat.add_zero]
    · rw [show 2*block s n k/2=block s n k by omega,show 2*block s n k%2=0 by omega];rfl
    · rw [show (2*block s n k+1)/2=block s n k by omega,show (2*block s n k+1)%2=1 by omega];rfl

noncomputable def normalized (w:Word) (u v:ℝ):ℝ :=
  ((w.b:ℝ)*u+w.d*v)/(((w.a:ℝ)*u+w.c*v)+((w.b:ℝ)*u+w.d*v))

theorem normalized_in_cell (bits:ℕ→Bool) (n k:ℕ) {u v:ℝ} (up:0 < u) (vp:0 < v) :
    let w:=digitsMatrix bits n k
    let j:=block bits n k
    normalized w u v∈Icc (point k j) (point k (j+1)) := by
  let w:=digitsMatrix bits n k
  let j:=block bits n k
  have fit:j<2^k:=block_lt ..
  have eq:mesh k j=w.act root:=by
    rw [show w=short k j from matrix_as_short ..]
    simpa [mesh_zero] using (MinkowskiSeparation.CenterGrowth.mesh_word 0 0 k j fit)
  have bp:0 < (mesh k j).b:=positive ..
  have dp:0 < (mesh k j).d:=positive ..
  have det: (mesh k j).b*(mesh k j).c=(mesh k j).a*(mesh k j).d+1:=oriented k j fit
  have inside:=ray_in_box bp dp det (show 0≤ v/u by positivity)
  change ray (mesh k j) (v/u)∈Icc (point k j) (point k (j+1)) at inside
  have same:ray (mesh k j) (v/u)=normalized w u v:=by
    rw [eq]
    unfold ray Chart.frac normalized
    simp only [Word.act,root,Nat.zero_mul,Nat.one_mul,Nat.zero_add,Nat.cast_add,mul_one]
    field_simp [up.ne']
    <;> ring
  change normalized w u v∈_
  rwa [←same]

theorem normalized_close (bits:ℕ→Bool) (n k:ℕ) {u v x y:ℝ} (up:0 < u) (vp:0 < v) (xp:0 < x) (yp:0 < y) :
    let w:=digitsMatrix bits n k
    |normalized w u v-normalized w x y|≤1/((k:ℝ)+1) := by
  obtain ⟨a,b⟩:=normalized_in_cell bits n k up vp
  obtain ⟨c,d⟩:=normalized_in_cell bits n k xp yp
  have size:=MinkowskiLocalSlopes.Mesh.Orbit.narrow k _ (block_lt bits n k)
  dsimp only at *
  rw [abs_le];constructor <;> linarith only [a,b,c,d,size]

theorem catches_strict (bits:ℕ→Bool) (n:ℕ) {t:ℝ}
    (member:∀ k:ℕ,∃ u v:ℝ,0 < u ∧ 0 < v ∧ normalized (digitsMatrix bits n k) u v=t)
    {g:ℝ→ℝ} (cont:ContinuousAt g t) (pos:0 < g t) :
    ∃ k:ℕ,∀ u v:ℝ,0 < u → 0 < v → 0 < g (normalized (digitsMatrix bits n k) u v) := by
  obtain ⟨δ,dp,ball⟩:=Metric.continuousAt_iff.mp cont (g t) pos
  obtain ⟨k,hk⟩:=exists_nat_gt (1/δ)
  have small:1/((k:ℝ)+1)< δ:=(div_lt_iff₀ (by positivity)).mpr (by
    have d:1 < (k:ℝ)*δ:=(div_lt_iff₀ dp).mp hk
    nlinarith only [d,dp])
  refine ⟨k,?_⟩
  obtain ⟨x,y,xp,yp,hit⟩:=member k
  intro u v up vp
  have near:=normalized_close bits n k up vp xp yp
  dsimp only at near
  rw [hit] at near
  have d:=ball (x:=normalized (digitsMatrix bits n k) u v) (by simpa [Real.dist_eq] using near.trans_lt small)
  rw [Real.dist_eq,abs_lt] at d;linarith only [d.1]

#print axioms normalized_close
#print axioms catches_strict
end MinkowskiSeparation.MixedGrowth.Chords.Swap

